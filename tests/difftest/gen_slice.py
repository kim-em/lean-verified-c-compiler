# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Seed-reproducible random generator of first-slice C programs.

PLAN.md, *Testing* item 1, for milestone 3. With the default features
the programs use only the first slice (PLAN.md, *Milestones*, 3, as
VerifiedCCSpec/Frontend/Slice.lean decides it): `int`, pointers to `int`,
one-dimensional `int` arrays, functions, `if`/`else`, `while`, globals,
compound assignment, `++`/`--`, pointer arithmetic and comparison, and
direct calls of named functions, including calls into the environment
and calls back from it into named functions of the unit. They never use
`for`, `do`, `break`, `continue`, `switch`, `goto`, any type other than
`int`, `int *`, `int [N]` and `void` (as a return type), function
pointers, casts, pointer subtraction, string, character or floating
literals, or varargs. (The opt-in feature `fnptr` adds function pointers:
the lexical check refuses them all, and the real slice check refuses a
function-pointer parameter, `dt_apply`'s, until fn-ptr F3b, and admits
function-pointer locals called indirectly since F3a; `loops` adds `do`,
`for`, `break` and `continue`, `switch` adds `switch` statements,
`goto` adds labels and `goto`, `bits` GCC's byte swaps and bit
counts, `memcpy` `__builtin_memcpy` of a literal size, `const` `const`
and `restrict` qualifiers, `voidptr` conversions through `void *` and
casts to `int *`, and `strinit` `char` and `unsigned char` arrays
initialised from string literals and `sizeof` of a literal, all in the first slice since
milestone 4.)

Every program is free of undefined behaviour and has a unique
observation (its standard output and exit status), by construction:
  - signed arithmetic that can overflow goes through guarded helpers
    (`dt_add`, `dt_mul`, ...) defined in the program itself, or is applied
    to operands masked to a range where it cannot overflow;
  - division and shifts have guarded or constant operands;
  - every variable is initialised at its declaration;
  - pointers only ever point to live `int` objects: a pointer variable
    never holds the address of an object whose lifetime is shorter than
    its own scope, global pointers only hold addresses of globals, and
    functions return only addresses of globals;
  - array indices go through `dt_idx`, which is always in bounds;
  - every call other than the pure helpers is a whole statement, so no
    expression has two side effects whose order is unspecified;
  - every loop (`while`, and with loops `do` and `for`, and with goto a
    backward `goto`) counts down a dedicated counter that nothing else
    can write, decremented before any `continue` can run, and every generated function decrements a global budget
    on entry and returns at once when it is exhausted, so recursion
    (direct, mutual, or through callbacks from the runtime) terminates;
    main gives every top-level call a fresh budget, so each called
    function runs its body, not only its exhaustion return.

The external functions (`dt_out`, `dt_mix`, ...) are defined by
tests/difftest/rt.c, which is always compiled by gcc.

The output is a function of (GENERATOR_VERSION, seed, features, size)
only. Bump GENERATOR_VERSION whenever a change alters the output for
some seed, so that recorded seed ranges stay meaningful.

Usage: python3 -I gen_slice.py --seed N [--features LIST] [--size S]
  LIST is a comma-separated list of +name / -name changes to the
  default feature set (see FEATURES); S is small, medium or large.
"""

import argparse
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_ints  # noqa: E402

GENERATOR_VERSION = 8

INT_MAX = 2147483647
INT_MIN = -2147483648

# Feature name -> (default on?, description).
FEATURES = {
    "fnptr": (False, "pointers to functions of type int (*)(int, int) (outside the lexical first slice; the real intake admits them since fn-ptr F3a, but not a function-pointer parameter such as dt_apply's until F3b)"),
    "callback": (True, "calls from the environment back into the unit's named dt_unit_cb"),
    "ptrinit": (True, "global pointers initialised with addresses"),
    "void": (True, "functions returning void"),
    "ptrret": (True, "functions returning int * (always the address of a global)"),
    "ternary": (True, "the conditional operator ?:"),
    "bitwise": (True, "& | ^ ~ on int"),
    "shift": (True, "<< and >> on int (guarded or masked operands)"),
    "rawarith": (True, "+ - * / % applied directly to range-limited operands"),
    "manyargs": (False, "functions and calls with more than six arguments, some on the stack (in the slice since stack parameters)"),
    "static": (True, "static functions and globals (internal linkage)"),
    "nested": (True, "declarations in nested blocks"),
    "arrays": (True, "one-dimensional int arrays, indexing and pointer + int"),
    "compound": (True, "compound assignment += -= &= |= ^="),
    "incdec": (True, "++ and -- on int"),
    "loops": (False, "do-while and for loops, break and continue (each loop still counts down its own counter, decremented before break or continue can run)"),
    "switch": (False, "switch statements with case and default labels, fall through and break (each label's statements in a block of their own, so no jump passes an initialised declaration)"),
    "goto": (False, "labels and goto: a backward goto that counts down its own counter, its label on a block, and a forward goto out of a block into the start of a sibling block, also with locals in the shared outer block and on both sides (no jump passes an initialised declaration or goes back over one in a block it stays in)"),
    "bits": (False, "GCC's byte swaps and bit counts (__builtin_bswap16/32/64, clz, ctz, popcount and their l and ll forms) on int operands, a clz or ctz operand made nonzero by an | (in the first slice since milestone 4)"),
    "memcpy": (False, "__builtin_memcpy of a literal size between distinct int variables (4 bytes), distinct int arrays (a multiple of 4 within both), or any two pointers (0 bytes), as a statement or the left operand of a comma (in the first slice since milestone 4)"),
    "strinit": (False, "char and unsigned char arrays initialised from string literals (char s[] = \"ab\", char s[N] = \"ab\" with N from the literal's length: the null dropped, the null fitting exactly, or the rest zero-filled; octal and hex escapes), read through dt_idx in generated expressions and by constant subscripts in the observations, and sizeof of a string literal (in the first slice since milestone 4)"),
    "voidptr": (False, "int objects reached through void *: a void * initialised with an int's address, converted back implicitly or by a cast to int *, read or stored through (in the first slice since milestone 4, the void-pointer step)"),
    "const": (False, "const and restrict: const int globals, locals and parameters (read only), pointers to const int and int *const locals, reads through const int * and const int *restrict parameters, and the qualification conversion of int * to const int * (C17 6.3.2.3p2; in the slice since milestone 4, qualifiers)"),
    "ints": (False, "functions over every integer type but _Bool (gen_ints.py): promotions, conversions, suffixed constants, sizeof, narrow parameters and results, pointer arithmetic with any index type"),
}

SIZES = {
    # functions, statements per block, max block depth, expression depth
    "small": (3, 4, 2, 2),
    "medium": (6, 6, 3, 3),
    "large": (10, 8, 3, 4),
}

INT_MIN_SRC = "(-2147483647 - 1)"


def parse_features(spec):
    on = {k for k, (d, _) in FEATURES.items() if d}
    if spec:
        for item in spec.split(","):
            item = item.strip()
            if not item:
                continue
            if item[0] not in "+-" or item[1:] not in FEATURES:
                raise ValueError(f"bad feature change {item!r}; known: {', '.join(sorted(FEATURES))}")
            (on.add if item[0] == "+" else on.discard)(item[1:])
    return frozenset(on)


def feature_string(feats):
    """A canonical spelling of a feature set, relative to the default."""
    out = []
    for k in sorted(FEATURES):
        d = FEATURES[k][0]
        if (k in feats) != d:
            out.append(("+" if k in feats else "-") + k)
    return ",".join(out)


# Lifetimes of pointees, for the pointer discipline. GLOBAL objects live
# for the whole run; CALLER objects (pointees of pointer parameters) live
# for the whole call; a local at block depth d lives while that block runs.
GLOBAL = -2
CALLER = -1


class Var:
    def __init__(self, name, kind, depth, lifetime=None, assignable=True, addressable=True):
        self.name = name
        self.kind = kind            # "int", "ptr", "cptr", "fnptr", "arr", "str" (a string-initialised array, +strinit)
        self.depth = depth          # GLOBAL for globals, else block depth
        # For "ptr": the longest pointee lifetime it may hold (an upper
        # bound on the depth of the pointee's block).
        self.lifetime = lifetime
        self.assignable = assignable
        self.addressable = addressable
        self.size = 0               # for arrays


class Func:
    def __init__(self, name, params, ret, static, cparams=None):
        self.name = name
        self.params = params        # list of "int" / "ptr"
        self.ret = ret              # "int", "void", "ptr"
        self.static = static
        # With const: which parameters are declared const (an int
        # parameter `const int`, a pointer one `int *const`).
        self.cparams = cparams or [False] * len(params)

    def is_cb(self):
        return self.ret == "int" and self.params == ["int", "int"]


EXTERNALS = """\
int dt_out(int v);
int dt_mix(int a, int b);
int dt_mix8(int a, int b, int c, int d, int e, int f, int g, int h);
int dt_load(int *p);
void dt_store(int *p, int v);
void dt_touch(void);
int dt_finish(void);
int dt_call_unit(int a, int b);
extern int dt_shared;
"""

EXTERNALS_FNPTR = "int dt_apply(int (*f)(int, int), int a, int b);\n"

HELPERS = f"""\
static int dt_add(int a, int b) {{
  if (b > 0) {{
    if (a > {INT_MAX} - b) {{ return a; }}
  }} else {{
    if (a < {INT_MIN_SRC} - b) {{ return a; }}
  }}
  return a + b;
}}
static int dt_sub(int a, int b) {{
  if (b < 0) {{
    if (a > {INT_MAX} + b) {{ return a; }}
  }} else {{
    if (a < {INT_MIN_SRC} + b) {{ return a; }}
  }}
  return a - b;
}}
static int dt_mul(int a, int b) {{
  if (a > 0) {{
    if (b > 0) {{
      if (a > {INT_MAX} / b) {{ return a; }}
    }} else {{
      if (b < {INT_MIN_SRC} / a) {{ return a; }}
    }}
  }} else {{
    if (b > 0) {{
      if (a < {INT_MIN_SRC} / b) {{ return a; }}
    }} else {{
      if (a != 0 && b < {INT_MAX} / a) {{ return a; }}
    }}
  }}
  return a * b;
}}
static int dt_div(int a, int b) {{
  if (b == 0 || (a == {INT_MIN_SRC} && b == -1)) {{ return a; }}
  return a / b;
}}
static int dt_mod(int a, int b) {{
  if (b == 0 || (a == {INT_MIN_SRC} && b == -1)) {{ return a; }}
  return a % b;
}}
static int dt_neg(int a) {{
  if (a == {INT_MIN_SRC}) {{ return a; }}
  return -a;
}}
"""

HELPERS_SHIFT = f"""\
static int dt_shl(int a, int b) {{
  if (b < 0 || b > 30 || a < 0 || a > ({INT_MAX} >> b)) {{ return a; }}
  return a << b;
}}
static int dt_shr(int a, int b) {{
  if (b < 0 || b > 31) {{ return a; }}
  return a >> b;
}}
"""

HELPERS_CONST = """\
static int dt_cread(const int *p) {
  return *p;
}
static int dt_csum(const int *restrict a, const int *restrict b) {
  return dt_add(*a, *b);
}
"""

HELPERS_ARRAYS = """\
static int dt_idx(int i, int n) {
  if (i < 0) { i = -(i + 1); }
  return i % n;
}
"""


# The most byte swaps and bit counts (feature bits) in one unit. Each
# lowers to a tree of up to 64 terms, and the checked link of a large
# unit with 29 of them (seed 27, +bits,+loops,+switch) took over 125 s,
# beyond the 120 s budget (issue #92).
BITS_CAP = 16


class Gen:
    def __init__(self, seed, feats, size):
        self.r = random.Random(seed)
        self.seed = seed
        self.f = feats
        self.nfuncs, self.nstmts, self.maxdepth, self.edepth = SIZES[size]
        self.size = size
        self.globals = []
        self.funcs = []
        self.lines = []
        self.counter = 0
        self.cur = None             # current Func
        self.scopes = []            # list of lists of Var
        self.loopdepth = 0          # loops around the current statement
        self.loopvars = set()
        self.bits_left = BITS_CAP   # byte swaps and bit counts still allowed

    # ---- helpers ----
    def fresh(self, prefix):
        self.counter += 1
        return f"{prefix}{self.counter}"

    def p(self, prob):
        return self.r.random() < prob

    def has(self, feat):
        return feat in self.f

    def literal(self):
        r = self.r
        c = r.randrange(10)
        if c < 4:
            return str(r.randrange(0, 10))
        if c < 6:
            return str(r.randrange(10, 1000))
        if c == 6:
            return str(r.randrange(1000, INT_MAX))
        if c == 7:
            return "(-" + str(r.randrange(1, 1000)) + ")"
        if c == 8:
            return r.choice([str(INT_MAX), INT_MIN_SRC, "(-1)", "(-2147483647)", "0x7fff", "0xffff"])
        return "(-" + str(r.randrange(1000, INT_MAX)) + ")"

    def visible(self, kind):
        out = [v for v in self.globals if v.kind == kind]
        for sc in self.scopes:
            out.extend(v for v in sc if v.kind == kind)
        return out

    # ---- expressions ----
    def int_leaf(self):
        vs = self.visible("int")
        c = self.r.randrange(10)
        if c < 4 or not vs:
            if c >= 7 and self.visible("ptr"):
                return "*" + self.r.choice(self.visible("ptr")).name
            return self.literal()
        if c < 9:
            return self.r.choice(vs).name
        ps = self.visible("ptr")
        if ps:
            return "(*" + self.r.choice(ps).name + ")"
        return self.r.choice(vs).name

    def int_expr(self, d=None):
        if d is None:
            d = self.edepth
        r = self.r
        if d <= 0 or self.p(0.25):
            return self.int_leaf()
        e = lambda: self.int_expr(d - 1)
        choices = ["helper", "helper", "cmp", "logic", "not", "neg"]
        if self.has("bitwise"):
            choices += ["bit", "bnot"]
        if self.has("shift"):
            choices += ["shift"]
        if self.has("rawarith"):
            choices += ["raw", "raw"]
        if self.has("ternary"):
            choices += ["cond"]
        # Rarer than the other operators: each lowers to a tree of up to
        # 64 terms (Compile/BitOps.lean), so a program full of them is
        # slow to link with the image check; at most BITS_CAP per unit.
        if self.has("bits") and self.bits_left > 0 and self.p(0.15):
            choices += ["bits"]
        if self.visible("ptr"):
            choices += ["peq"]
        if self.has("arrays") and self.visible("arr"):
            choices += ["index", "index"]
        if self.has("strinit"):
            choices += ["ssize"] + (["sindex", "sindex"] if self.visible("str") else [])
        if self.has("const") and (self.ptr_sources(None) or self.visible("cptr")):
            choices += ["cread"]
        k = r.choice(choices)
        if k == "helper":
            h = r.choice(["dt_add", "dt_sub", "dt_mul", "dt_div", "dt_mod"])
            return f"{h}({e()}, {e()})"
        if k == "cmp":
            op = r.choice(["<", "<=", ">", ">=", "==", "!="])
            return f"({e()} {op} {e()})"
        if k == "logic":
            op = r.choice(["&&", "||"])
            return f"({e()} {op} {e()})"
        if k == "not":
            return f"(!{e()})"
        if k == "neg":
            return f"dt_neg({e()})"
        if k == "bit":
            op = r.choice(["&", "|", "^"])
            return f"({e()} {op} {e()})"
        if k == "bnot":
            return f"(~{e()})"
        if k == "shift":
            c = r.randrange(4)
            if c == 0:
                return f"dt_shl({e()}, {e()})"
            if c == 1:
                return f"dt_shr({e()}, {e()})"
            if c == 2:
                return f"(({e()} & 1023) << {r.randrange(0, 21)})"
            return f"({e()} >> {r.randrange(0, 32)})"
        if k == "raw":
            c = r.randrange(5)
            if c == 0:
                return f"(({e()} & 1023) + ({e()} & 1023))"
            if c == 1:
                return f"(({e()} & 65535) - ({e()} & 65535))"
            if c == 2:
                return f"(({e()} & 255) * ({e()} & 4095))"
            dv = r.choice(["2", "3", "7", "10", "1000", "(-5)", "(-1000)", "65536"])
            op = "/" if c == 3 else "%"
            return f"({e()} {op} {dv})"
        if k == "cond":
            return f"({e()} ? {e()} : {e()})"
        if k == "bits":
            self.bits_left -= 1
            # The operand converts to the builtin's unsigned type; clz and
            # ctz of zero are undefined, so their operand has a bit set.
            # A byte swap's unsigned result is shifted into a smaller
            # range; it may make the enclosing arithmetic unsigned, which
            # wraps (no undefined behaviour).
            c = r.randrange(8)
            x = e()
            if c == 0:
                return f"__builtin_popcount({x})"
            if c == 1:
                return f"__builtin_{r.choice(['popcountl', 'popcountll'])}({x})"
            if c == 2:
                return f"__builtin_clz({x} | 1)"
            if c == 3:
                return f"__builtin_{r.choice(['clzl', 'clzll'])}({x} | 1)"
            if c == 4:
                return f"__builtin_ctz({x} | 0x40000000)"
            if c == 5:
                return f"__builtin_{r.choice(['ctzl', 'ctzll'])}({x} | 0x40000000)"
            if c == 6:
                return f"__builtin_bswap16({x})"
            return r.choice([f"(__builtin_bswap32({x}) >> 1)", f"(__builtin_bswap64({x}) >> 40)"])
        if k == "cread":
            # A read through a pointer to const int: a const int * local,
            # or a pointer to int converted to one (C17 6.3.2.3p2) as an
            # argument, a cast or both operands of dt_csum.
            cps = self.visible("cptr")
            srcs = self.ptr_sources(None)
            c = r.randrange(4)
            if cps and (c == 0 or not srcs):
                return "*" + r.choice(cps).name
            if c == 1:
                return f"dt_cread({r.choice(srcs)[0]})"
            if c == 2:
                return f"(*(const int *){r.choice(srcs)[0]})"
            return f"dt_csum({r.choice(srcs)[0]}, {r.choice(srcs)[0]})"
        if k == "peq":
            op = r.choice(["==", "!="])
            return f"({self.ptr_expr(None)[0]} {op} {self.ptr_expr(None)[0]})"
        if k == "index":
            a = r.choice(self.visible("arr"))
            return f"{a.name}[dt_idx({e()}, {a.size})]"
        if k == "sindex":
            a = r.choice(self.visible("str"))
            return f"{a.name}[dt_idx({e()}, {a.size})]"
        if k == "ssize":
            # sizeof of a literal: its units and the null (6.5.3.4p4),
            # a size_t converted to int by the helper's parameter.
            return f"dt_add(sizeof {self.str_lit()[0]}, {e()})"
        raise AssertionError(k)

    def ptr_sources(self, maxlife):
        """(expression, lifetime) pairs for valid pointers to int whose
        pointee lifetime is acceptable (<= maxlife, or any if None)."""
        out = []
        for v in self.globals:
            if v.kind == "int" and v.addressable:
                out.append(("&" + v.name, GLOBAL))
            elif v.kind == "ptr":
                out.append((v.name, GLOBAL))
            elif v.kind == "arr":
                out.append((f"&{v.name}[{self.r.randrange(v.size)}]", GLOBAL))
                out.append((f"({v.name} + {self.r.randrange(v.size)})", GLOBAL))
        for sc in self.scopes:
            for v in sc:
                if v.kind == "int" and v.addressable:
                    out.append(("&" + v.name, max(v.depth, 0)))
                elif v.kind == "ptr":
                    out.append((v.name, v.lifetime))
                elif v.kind == "arr":
                    out.append((f"&{v.name}[{self.r.randrange(v.size)}]", v.depth))
                    out.append((f"({v.name} + {self.r.randrange(v.size)})", v.depth))
        if maxlife is not None:
            out = [(e, l) for (e, l) in out if l <= maxlife]
        return out

    def ptr_expr(self, maxlife):
        srcs = self.ptr_sources(maxlife)
        if not srcs:
            return None
        if self.has("ternary") and self.p(0.1) and len(srcs) > 1:
            (a, la), (b, lb) = self.r.choice(srcs), self.r.choice(srcs)
            return (f"({self.int_expr(1)} ? {a} : {b})", max(la, lb))
        return self.r.choice(srcs)

    # ---- statements ----
    def int_lvalues(self):
        out = [v.name for v in self.visible("int") if v.assignable]
        out += ["*" + v.name for v in self.visible("ptr")]
        if self.has("arrays"):
            out += [f"{a.name}[dt_idx({self.int_expr(1)}, {a.size})]" for a in self.visible("arr")]
        return out

    def callable_funcs(self):
        return [f for f in self.funcs if f is not self.cur or self.p(0.5)]

    def call_args(self, params):
        args = []
        for t in params:
            if t == "int":
                args.append(self.int_expr(max(1, self.edepth - 1)))
            else:
                pe = self.ptr_expr(None)
                if pe is None:
                    return None
                args.append(pe[0])
        return args

    def stmt_call(self, ind):
        r = self.r
        # The target of a call's result is a plain variable: the call may
        # change a pointer or index variable, and the evaluation of `*p` or
        # `a[i]` on the left is not sequenced with respect to the call.
        lv = [v.name for v in self.visible("int") if v.assignable]
        tgt = r.choice(lv) if lv else None
        opts = ["fn", "fn", "fn", "out", "mix", "touch"]
        if self.has("manyargs"):
            opts.append("mix8")
        if self.visible("ptr") or self.ptr_sources(None):
            opts += ["load", "store"]
        if self.has("fnptr"):
            opts += ["apply", "fp"]
        if self.has("callback"):
            opts += ["callback"]
        k = r.choice(opts)
        if k == "fn":
            fs = [f for f in self.callable_funcs()]
            if not fs:
                k = "out"
            else:
                f = r.choice(fs)
                args = self.call_args(f.params)
                if args is None:
                    return self.stmt_call(ind)
                call = f"{f.name}({', '.join(args)})"
                if f.ret == "int" and tgt and self.p(0.8):
                    return [f"{ind}{tgt} = {call};"]
                if f.ret == "ptr":
                    pvs = [v for v in self.visible("ptr") if v.assignable]
                    if pvs and self.p(0.6):
                        return [f"{ind}{r.choice(pvs).name} = {call};"]
                    if tgt and self.p(0.6):
                        return [f"{ind}{tgt} = *{call};"]
                return [f"{ind}{call};"]
        if k == "out":
            return [f"{ind}{tgt + ' = ' if tgt and self.p(0.3) else ''}dt_out({self.int_expr()});"]
        if k == "mix":
            if tgt:
                return [f"{ind}{tgt} = dt_mix({self.int_expr()}, {self.int_expr()});"]
            return [f"{ind}dt_out(dt_mix(1, 2));"]
        if k == "mix8":
            args = ", ".join(self.int_expr(1) for _ in range(8))
            return [f"{ind}{tgt + ' = ' if tgt else ''}dt_mix8({args});"]
        if k == "touch":
            return [f"{ind}dt_touch();"]
        if k == "load":
            pe = self.ptr_expr(None)
            if pe and tgt:
                return [f"{ind}{tgt} = dt_load({pe[0]});"]
            return [f"{ind}dt_touch();"]
        if k == "store":
            pe = self.ptr_expr(None)
            if pe:
                return [f"{ind}dt_store({pe[0]}, {self.int_expr()});"]
            return [f"{ind}dt_touch();"]
        if k == "callback":
            # rt.c's dt_call_unit calls the unit's dt_unit_cb (a named
            # function, no function pointer) twice.
            if tgt:
                return [f"{ind}{tgt} = dt_call_unit({self.int_expr()}, {self.int_expr()});"]
            return [f"{ind}dt_touch();"]
        if k == "apply":
            cbs = [f for f in self.funcs if f.is_cb()]
            if cbs and tgt:
                return [f"{ind}{tgt} = dt_apply({r.choice(cbs).name}, {self.int_expr()}, {self.int_expr()});"]
            return [f"{ind}dt_touch();"]
        if k == "fp":
            fps = self.visible("fnptr")
            if fps and tgt:
                return [f"{ind}{tgt} = {r.choice(fps).name}({self.int_expr()}, {self.int_expr()});"]
            cbs = [f for f in self.funcs if f.is_cb()]
            if fps and cbs:
                return [f"{ind}{r.choice(fps).name} = {r.choice(cbs).name};"]
            return [f"{ind}dt_touch();"]
        raise AssertionError(k)

    def decl(self, ind, depth):
        r = self.r
        opts = ["int", "int", "int", "ptr"]
        if self.has("fnptr") and any(f.is_cb() for f in self.funcs):
            opts.append("fnptr")
        if self.has("arrays"):
            opts.append("arr")
        if self.has("strinit"):
            opts.append("str")
        if self.has("const"):
            opts += ["cint", "cptr", "ptrc"]
        k = r.choice(opts)
        if k == "str":
            # Observed at once: the stored units, the null and the zero
            # fill where present, are passed to `dt_out`, which folds every value into
            # the checksum and prints the first 4,000 (docs/TESTING.md).
            d = self.str_decl(depth)
            v = self.scopes[-1][-1]
            return [ind + d] + [f"{ind}dt_out({v.name}[{j}]);" for j in self.observed(v)]
        if k in ("cptr", "ptrc"):
            pe = self.ptr_expr(depth)
            if pe is None:
                k = "int"
            elif k == "cptr":
                # A pointer to const int: read only through (`cread`).
                name = self.fresh("q")
                self.scopes[-1].append(Var(name, "cptr", depth, lifetime=depth))
                return [f"{ind}const int *{name} = {pe[0]};"]
            else:
                # A const pointer to int: written through, never assigned.
                name = self.fresh("p")
                self.scopes[-1].append(Var(name, "ptr", depth, lifetime=depth, assignable=False))
                return [f"{ind}int *const {name} = {pe[0]};"]
        if k == "cint":
            name = self.fresh("v")
            line = f"{ind}const int {name} = {self.int_expr()};"
            self.scopes[-1].append(Var(name, "int", depth, assignable=False, addressable=False))
            return [line]
        if k == "ptr":
            pe = self.ptr_expr(depth)
            if pe is None:
                k = "int"
            else:
                name = self.fresh("p")
                v = Var(name, "ptr", depth, lifetime=depth)
                self.scopes[-1].append(v)
                return [f"{ind}int *{name} = {pe[0]};"]
        if k == "fnptr":
            name = self.fresh("fp")
            cb = r.choice([f for f in self.funcs if f.is_cb()])
            self.scopes[-1].append(Var(name, "fnptr", depth))
            return [f"{ind}int (*{name})(int, int) = {cb.name};"]
        if k == "arr":
            name = self.fresh("a")
            n = r.randrange(1, 6)
            v = Var(name, "arr", depth)
            v.size = n
            init = ", ".join(self.int_expr(1) for _ in range(r.randrange(1, n + 1)))
            self.scopes[-1].append(v)
            return [f"{ind}int {name}[{n}] = {{{init}}};"]
        name = self.fresh("v")
        line = f"{ind}int {name} = {self.int_expr()};"
        self.scopes[-1].append(Var(name, "int", depth))
        return [line]

    def observed(self, v):
        """The elements of array `v` the observations pass to `dt_out`: all of
        them up to 16, else the first and last eight."""
        return list(range(v.size)) if v.size <= 16 else list(range(8)) + list(range(v.size - 8, v.size))

    def str_lit(self):
        """A string literal and its units without the null: letters,
        digits, spaces, and octal escapes of three digits or hex escapes
        of two, each hex escape followed by `""`: the first quote closes
        the string-literal token containing the escape and the second opens the next adjacent literal
        (`"\\x41""F"`; at the run's end that next literal is empty;
        6.4.5p5), so that a hex digit after it is not part of it."""
        r = self.r
        src, units = [], []
        for _ in range(r.randrange(0, 12)):
            c = r.randrange(10)
            if c < 6:
                ch = r.choice("abcdefghijklmnopqrstuvwxyz0123456789 XYZ")
                src.append(ch)
                units.append(ord(ch))
            elif c < 8:
                v = r.randrange(1, 256)
                src.append(f"\\{v:03o}")
                units.append(v)
            else:
                v = r.randrange(1, 256)
                src.append(f"\\x{v:02x}\"\"")
                units.append(v)
        return '"' + "".join(src) + '"', units

    def str_decl(self, depth):
        """A char or unsigned char array initialised from a literal: its
        size from the literal (`[]`, the null included), exactly the
        literal without the null (the null dropped, C17 6.7.9p14), or
        larger: one more (the null fits exactly) or more still (the rest
        zero-filled, 6.7.9p21)."""
        r = self.r
        lit, units = self.str_lit()
        name = self.fresh("s")
        ty = r.choice(["char", "unsigned char"])
        c = r.randrange(3)
        if c == 0 or not units:
            n, dim = len(units) + 1, ""
        elif c == 1:
            n = len(units)
            dim = str(n)
        else:
            n = len(units) + r.randrange(1, 6)
            dim = str(n)
        v = Var(name, "str", depth, assignable=False, addressable=False)
        v.size = n
        (self.globals if depth == GLOBAL else self.scopes[-1]).append(v)
        return f"{ty} {name}[{dim}] = {lit};"

    def stmt_memcpy(self, ind):
        """A copy whose ranges are disjoint and in bounds: 4 bytes between
        two distinct int variables (the destination assignable), a
        multiple of 4 bytes within both of two distinct int arrays, or 0
        bytes between any two pointers to live int objects. Its value is
        discarded: a statement, or the left operand of a comma."""
        r = self.r
        dsts = [v.name for v in self.visible("int") if v.assignable and v.addressable]
        srcs = [v.name for v in self.visible("int") if v.addressable]
        arrs = self.visible("arr") if self.has("arrays") else []
        c = r.randrange(3)
        if c == 0 and len(arrs) >= 2:
            a, b = r.sample(arrs, 2)
            call = f"__builtin_memcpy({a.name}, {b.name}, {4 * r.randrange(1, min(a.size, b.size) + 1)})"
        elif c == 1 and dsts and len(set(srcs)) >= 2:
            d = r.choice(dsts)
            call = f"__builtin_memcpy(&{d}, &{r.choice([x for x in srcs if x != d])}, 4)"
        else:
            pe = self.ptr_expr(None)
            qe = self.ptr_expr(None)
            if pe is None or qe is None:
                return self.stmt_call(ind)
            call = f"__builtin_memcpy({pe[0]}, {qe[0]}, 0)"
        if self.p(0.3):
            return [f"{ind}({call}, 0);"]
        return [f"{ind}{call};"]

    def stmt_voidptr(self, ind):
        """An int object read or stored through void *: its address
        converted to void * (implicitly, or by a cast in the operand) and
        back to int * (implicitly, or by a cast), each pointer pointing to
        a live, correctly typed int (C17 6.3.2.3p1: the round trip compares
        equal to the original). Without nested declarations (-nested), only
        the variants that declare nothing."""
        r = self.r
        dsts = [v.name for v in self.visible("int") if v.assignable and v.addressable]
        srcs = [v.name for v in self.visible("int") if v.addressable]
        if not dsts or not srcs:
            return self.stmt_call(ind)
        d, s = r.choice(dsts), r.choice(srcs)
        if not self.has("nested"):
            if r.randrange(2) == 0:
                return [f"{ind}{d} = *(int *)(void *)&{s};"]
            return [f"{ind}*(int *)(void *)&{d} = {self.int_expr()};"]
        vp, ip = self.fresh("vp"), self.fresh("ip")
        c = r.randrange(3)
        if c == 0:
            return [f"{ind}{{ void *{vp} = &{s}; int *{ip} = {vp}; {d} = *{ip}; }}"]
        if c == 1:
            return [f"{ind}{d} = *(int *)(void *)&{s};"]
        return [f"{ind}{{ void *{vp} = &{d}; *(int *){vp} = {self.int_expr()}; }}"]

    def stmt(self, ind, depth):
        r = self.r
        opts = ["assign", "assign", "assign", "call", "call", "call", "decl"]
        if depth < self.maxdepth:
            opts += ["if", "if", "while"]
            if self.has("nested"):
                opts.append("block")
        if [v for v in self.visible("ptr") if v.assignable]:
            opts.append("passign")
        if self.cur is not None and self.cur.name != "main" and depth > 0 and self.p(0.3):
            opts.append("ret")
        if self.has("compound") or self.has("incdec"):
            opts.append("cassign")
        if self.has("loops") and self.loopdepth > 0:
            opts.append("jump")
        if self.has("switch") and depth < self.maxdepth:
            opts.append("switch")
        if self.has("goto") and depth < self.maxdepth:
            opts.append("goto")
        if self.has("memcpy"):
            opts.append("memcpy")
        if self.has("voidptr"):
            opts.append("voidptr")
        k = r.choice(opts)
        if k == "memcpy":
            return self.stmt_memcpy(ind)
        if k == "voidptr":
            return self.stmt_voidptr(ind)
        if k == "assign":
            lv = self.int_lvalues()
            if not lv:
                return self.stmt_call(ind)
            return [f"{ind}{r.choice(lv)} = {self.int_expr()};"]
        if k == "cassign":
            names = [v.name for v in self.visible("int") if v.assignable]
            if not names:
                return self.stmt_call(ind)
            n = r.choice(names)
            if self.has("incdec") and self.p(0.5):
                # n is masked first, so the step cannot overflow.
                return [f"{ind}{n} = {n} & 65535;", f"{ind}{r.choice(['++', '--'])}{n};" if self.p(0.5)
                        else f"{ind}{n}{r.choice(['++', '--'])};"]
            if self.has("compound"):
                op = r.choice(["+=", "-=", "&=", "|=", "^="])
                if op in ("+=", "-="):
                    return [f"{ind}{n} = {n} & 65535;", f"{ind}{n} {op} ({self.int_expr()} & 65535);"]
                return [f"{ind}{n} {op} {self.int_expr()};"]
            return self.stmt_call(ind)
        if k == "passign":
            pv = r.choice([v for v in self.visible("ptr") if v.assignable])
            pe = self.ptr_expr(pv.lifetime if pv.depth != GLOBAL else GLOBAL)
            if pe is None:
                return self.stmt_call(ind)
            return [f"{ind}{pv.name} = {pe[0]};"]
        if k == "call":
            return self.stmt_call(ind)
        if k == "decl":
            if depth > 0 and not self.has("nested"):
                return self.stmt_call(ind)
            return self.decl(ind, depth)
        if k == "ret":
            if self.cur.ret == "void":
                return [f"{ind}return;"]
            return [f"{ind}return {self.ret_expr()};"]
        if k == "if":
            out = [f"{ind}if ({self.int_expr()}) {{"]
            out += self.block(ind + "  ", depth + 1)
            if self.p(0.5):
                out.append(f"{ind}}} else {{")
                out += self.block(ind + "  ", depth + 1)
            out.append(f"{ind}}}")
            return out
        if k == "while":
            lc = self.fresh("lc")
            cnt = r.randrange(1, 9 if depth == 0 else 5)
            out = [f"{ind}{{", f"{ind}  int {lc} = {cnt};"]
            # The counter is readable but neither assignable nor addressable.
            self.scopes.append([Var(lc, "int", depth + 1, assignable=False, addressable=False)])
            cond = f"{lc} > 0"
            if self.p(0.4):
                cond += f" && {self.int_expr(1)}"
            form = r.choice(["while", "do", "for", "forstep", "forever"]) if self.has("loops") else "while"
            self.loopdepth += 1
            if form == "while":
                out.append(f"{ind}  while ({cond}) {{")
                out.append(f"{ind}    {lc} = {lc} - 1;")
                out += self.block(ind + "    ", depth + 2)
                out.append(f"{ind}  }}")
            elif form == "do":
                # The body runs at least once: the counter starts at least 1.
                out.append(f"{ind}  do {{")
                out.append(f"{ind}    {lc} = {lc} - 1;")
                out += self.block(ind + "    ", depth + 2)
                out.append(f"{ind}  }} while ({cond});")
            elif form == "for":
                out.append(f"{ind}  for (; {cond};) {{")
                out.append(f"{ind}    {lc} = {lc} - 1;")
                out += self.block(ind + "    ", depth + 2)
                out.append(f"{ind}  }}")
            elif form == "forstep":
                # The step is the decrement, so continue still counts down.
                out.append(f"{ind}  for (; {cond}; {lc} = {lc} - 1) {{")
                out += self.block(ind + "    ", depth + 2)
                out.append(f"{ind}  }}")
            else:
                out.append(f"{ind}  for (;;) {{")
                out.append(f"{ind}    if (!({cond})) {{")
                out.append(f"{ind}      break;")
                out.append(f"{ind}    }}")
                out.append(f"{ind}    {lc} = {lc} - 1;")
                out += self.block(ind + "    ", depth + 2)
                out.append(f"{ind}  }}")
            self.loopdepth -= 1
            out.append(f"{ind}}}")
            self.scopes.pop()
            return out
        if k == "jump":
            return [f"{ind}if ({self.int_expr(1)}) {{", f"{ind}  {r.choice(['break', 'continue'])};", f"{ind}}}"]
        if k == "block":
            return [f"{ind}{{"] + self.block(ind + "  ", depth + 1) + [f"{ind}}}"]
        if k == "switch":
            # Distinct small case values, so that the controlling
            # expression (any int) sometimes matches; each label's
            # statements are a block, so the body declares nothing a jump
            # to a label could pass; a clause ends in break or falls
            # through to the next. A clause holds at most two statements:
            # with up to four clauses of full blocks, the programs grew
            # past the delivery path's timeout (the linked-image check's
            # cost grows with branches times code size).
            vals = r.sample(range(-3, 6), r.randrange(1, 4))
            labels = [f"case {v}" for v in vals]
            if self.p(0.6):
                labels.insert(r.randrange(len(labels) + 1), "default")
            ce = self.int_expr()
            if self.p(0.7):
                ce = f"(({ce}) & 7) - 2"
            out = [f"{ind}switch ({ce}) {{"]
            for lab in labels:
                out.append(f"{ind}{lab}: {{")
                out += self.block(ind + "  ", depth + 1, 2)
                out.append(f"{ind}}}")
                if self.p(0.6):
                    out.append(f"{ind}  break;")
            out.append(f"{ind}}}")
            return out
        if k == "goto":
            lab = self.fresh("L")
            if self.p(0.5):
                # Backward: the label is on a block, after the counter's
                # initialisation, so the jump back passes no declaration
                # of the block it stays in (the body's are in the
                # labelled block, which it leaves); the counter is
                # decremented first, as a loop's is.
                gc = self.fresh("gc")
                out = [f"{ind}{{", f"{ind}  int {gc} = {r.randrange(1, 5)};"]
                self.scopes.append([Var(gc, "int", depth + 1, assignable=False, addressable=False)])
                out.append(f"{ind}{lab}: {{")
                out.append(f"{ind}    {gc} = {gc} - 1;")
                out += self.block(ind + "    ", depth + 2, 2)
                out.append(f"{ind}  }}")
                cond = f"{gc} > 0"
                if self.p(0.4):
                    cond += f" && {self.int_expr(1)}"
                out += [f"{ind}  if ({cond}) {{", f"{ind}    goto {lab};", f"{ind}  }}", f"{ind}}}"]
                self.scopes.pop()
                return out
            if self.has("nested") and self.p(0.5):
                # Forward between sibling blocks with locals on both
                # sides (issue #78), so only with nested declarations
                # (issue #87): the shared outer block's object is kept,
                # the first block's end their lifetimes with the jump out
                # of it, and the second block's begin theirs on entry to
                # it, by the jump (C17 6.2.4p6); their initialisers run
                # after the label, at their declarations, which follow
                # it.
                out = [f"{ind}{{"]
                self.scopes.append([])
                out += self.decl(ind + "  ", depth + 1)
                out.append(f"{ind}  {{")
                self.scopes.append([])
                out += self.decl(ind + "    ", depth + 2)
                out += [f"{ind}    if ({self.int_expr(1)}) {{", f"{ind}      goto {lab};", f"{ind}    }}"]
                out += self.block(ind + "    ", depth + 2, 2)
                self.scopes.pop()
                out += [f"{ind}  }}", f"{ind}  {{", f"{ind}  {lab}: ;"]
                self.scopes.append([])
                out += self.decl(ind + "    ", depth + 2)
                out += self.block(ind + "    ", depth + 2, 2)
                self.scopes.pop()
                out += [f"{ind}  }}", f"{ind}}}"]
                self.scopes.pop()
                return out
            # Forward, between sibling blocks: out of the first (from a
            # block inside it) to the start of the second, before any of
            # its declarations.
            out = [f"{ind}{{", f"{ind}  {{", f"{ind}    if ({self.int_expr(1)}) {{", f"{ind}      goto {lab};",
                   f"{ind}    }}"]
            out += self.block(ind + "    ", depth + 2, 2)
            out += [f"{ind}  }}", f"{ind}  {{", f"{ind}  {lab}: ;"]
            out += self.block(ind + "    ", depth + 2, 2)
            out += [f"{ind}  }}", f"{ind}}}"]
            return out
        raise AssertionError(k)

    def block(self, ind, depth, most=None):
        self.scopes.append([])
        out = []
        n = self.r.randrange(1, min(self.nstmts, most or self.nstmts) + 1)
        for _ in range(n):
            out += self.stmt(ind, depth)
            if out[-1].lstrip().startswith("return"):
                break               # no dead code after a return
        self.scopes.pop()
        return out

    def ret_expr(self):
        if self.cur.ret == "int":
            return self.int_expr()
        pe = self.ptr_expr(GLOBAL)
        return pe[0]

    # ---- top level ----
    def gen_globals(self):
        r = self.r
        out = []
        ng = r.randrange(2, 6)
        for _ in range(ng):
            name = self.fresh("g")
            st = "static " if self.has("static") and self.p(0.3) else ""
            if self.has("const") and self.p(0.3):
                # A const global: read only, in .rodata; not addressable,
                # since the generator's pointers are int *.
                out.append(f"{st}const int {name} = {self.literal()};")
                self.globals.append(Var(name, "int", GLOBAL, assignable=False, addressable=False))
                continue
            if self.p(0.3):
                out.append(f"{st}int {name};")
            else:
                out.append(f"{st}int {name} = {self.literal()};")
            self.globals.append(Var(name, "int", GLOBAL))
        if self.has("arrays"):
            for _ in range(r.randrange(1, 3)):
                name = self.fresh("ga")
                n = r.randrange(1, 7)
                v = Var(name, "arr", GLOBAL)
                v.size = n
                init = ", ".join(self.literal() for _ in range(r.randrange(0, n + 1)))
                out.append(f"int {name}[{n}]" + (f" = {{{init}}};" if init else ";"))
                self.globals.append(v)
        if self.has("strinit"):
            for _ in range(r.randrange(1, 3)):
                d = self.str_decl(GLOBAL)
                out.append(("static " if self.has("static") and self.p(0.3) else "") + d)
        if self.has("ptrinit"):
            for _ in range(r.randrange(0, 3)):
                name = self.fresh("gp")
                # An address constant: never another pointer variable.
                srcs = [s for s in self.ptr_sources(GLOBAL) if s[0].startswith(("&", "("))]
                if not srcs:
                    # With const every int global may be const, so not
                    # addressable, and with -arrays there is no array.
                    break
                pe = self.r.choice(srcs)
                out.append(f"int *{name} = {pe[0]};")
                self.globals.append(Var(name, "ptr", GLOBAL, lifetime=GLOBAL))
        # rt.c's dt_touch reads and writes this exported global.
        out.append(f"int dt_unit_global = {self.literal()};")
        self.globals.append(Var("dt_unit_global", "int", GLOBAL))
        self.globals.append(Var("dt_shared", "int", GLOBAL))
        return out

    def gen_signatures(self):
        r = self.r
        for i in range(self.nfuncs):
            name = f"f{i}"
            if (self.has("fnptr") or self.has("callback")) and i == 0:
                params, ret = ["int", "int"], "int"
            else:
                maxp = 9 if self.has("manyargs") else 6
                params = [r.choice(["int", "int", "int", "ptr"]) for _ in range(r.randrange(0, maxp))]
                ret = "int"
                if self.has("void") and self.p(0.15):
                    ret = "void"
                elif self.has("ptrret") and self.p(0.15):
                    ret = "ptr"
            st = self.has("static") and self.p(0.3)
            cps = [self.p(0.3) for _ in params] if self.has("const") else None
            self.funcs.append(Func(name, params, ret, st, cps))

    def sig(self, f):
        ps = []
        for j, t in enumerate(f.params):
            c = f.cparams[j]
            ps.append(("const int" if c else "int") + f" x{j}" if t == "int" else
                      ("int *const" if c else "int *") + f" x{j}")
        plist = ", ".join(ps) if ps else "void"
        rt = {"int": "int ", "void": "void ", "ptr": "int *"}[f.ret]
        return f"{'static ' if f.static else ''}{rt}{f.name}({plist})"

    def gen_func(self, f):
        self.cur = f
        self.scopes = [[]]
        for j, t in enumerate(f.params):
            c = f.cparams[j]
            if t == "int":
                self.scopes[0].append(Var(f"x{j}", "int", 0, assignable=not c, addressable=not c))
            else:
                self.scopes[0].append(Var(f"x{j}", "ptr", 0, lifetime=CALLER, assignable=not c))
        out = [self.sig(f) + " {"]
        early = "" if f.ret == "void" else " " + (self.literal() if f.ret == "int" else self.ptr_expr(GLOBAL)[0])
        out.append(f"  if (dt_budget <= 0) {{ return{early}; }}")
        out.append("  dt_budget = dt_budget - 1;")
        out += self.block("  ", 0)
        if f.ret != "void":
            out.append(f"  return {self.ret_expr()};")
        out.append("}")
        self.scopes = []
        self.cur = None
        return out

    def gen_main(self):
        self.cur = Func("main", [], "int", False)
        self.scopes = [[]]
        out = ["int main(void) {"]
        for _ in range(self.r.randrange(2, 5)):
            out += self.decl("  ", 0)
        # Call every function at least once, each with a fresh budget,
        # then some random statements (with a fresh budget too).
        for f in self.funcs:
            out.append("  dt_budget = 500;")
            args = self.call_args(f.params)
            call = f"{f.name}({', '.join(args)})"
            if f.ret == "int":
                out.append(f"  dt_out({call});")
            elif f.ret == "ptr":
                out.append(f"  dt_out(*{call});")
            else:
                out.append(f"  {call};")
        out.append("  dt_budget = 500;")
        out += self.block("  ", 0)
        for v in self.globals:
            if v.kind == "int":
                out.append(f"  dt_out({v.name});")
            elif v.kind == "ptr":
                out.append(f"  dt_out(*{v.name});")
            elif v.kind in ("arr", "str"):
                for j in self.observed(v):
                    out.append(f"  dt_out({v.name}[{j}]);")
        for sc in self.scopes:
            for v in sc:
                if v.kind == "int":
                    out.append(f"  dt_out({v.name});")
        out.append("  return dt_finish();")
        out.append("}")
        self.cur = None
        return out

    def generate(self):
        head = [
            f"/* Generated by tests/difftest/gen_slice.py (original work, Apache-2.0):",
            f"   generator version {GENERATOR_VERSION}, seed {self.seed}, size {self.size},"
            f" features \"{feature_string(self.f)}\". */",
        ]
        ext = EXTERNALS + (EXTERNALS_FNPTR if self.has("fnptr") else "")
        helpers = HELPERS + (HELPERS_SHIFT if self.has("shift") else "") + \
            (HELPERS_ARRAYS if self.has("arrays") or self.has("strinit") else "") + \
            (HELPERS_CONST if self.has("const") else "")
        self.gen_signatures()
        globs = self.gen_globals()
        body = []
        for f in self.funcs:
            body += self.gen_func(f)
        # rt.c's dt_call_unit calls back into the unit through this named
        # function, which every unit defines.
        cb = ["int dt_unit_cb(int a, int b) {"]
        if self.funcs and self.funcs[0].is_cb():
            cb += ["  int r = 0;", f"  r = {self.funcs[0].name}(a, b);", "  return r;"]
        else:
            cb += ["  return dt_mix(a, b);"]
        body += cb + ["}"]
        mainf = self.gen_main()
        if self.has("ints"):
            # Drawn last, so that the rest of the program is the same
            # with and without the feature.
            ilines, ifns = gen_ints.generate(random.Random(self.r.getrandbits(64)), self.size)
            body = ilines + body
            mainf = mainf[:-2] + [f"  {f}();" for f in ifns] + mainf[-2:]
        protos = [self.sig(f) + ";" for f in self.funcs] + ["int dt_unit_cb(int a, int b);"]
        lines = head + ext.splitlines() + ["static int dt_budget = 500;"] + globs + \
            helpers.splitlines() + protos + body + mainf
        return "\n".join(lines) + "\n"


def generate(seed, features=None, size="medium"):
    feats = features if isinstance(features, frozenset) else parse_features(features or "")
    return Gen(seed, feats, size).generate()


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--features", default="")
    ap.add_argument("--size", default="medium", choices=sorted(SIZES))
    ap.add_argument("--list-features", action="store_true")
    a = ap.parse_args(argv)
    if a.list_features:
        for k, (d, desc) in sorted(FEATURES.items()):
            print(f"{'+' if d else '-'}{k}\t{desc}")
        return 0
    sys.stdout.write(generate(a.seed, a.features, a.size))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
