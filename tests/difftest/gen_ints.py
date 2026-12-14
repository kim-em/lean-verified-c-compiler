# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Integer-types part of the difftest generator (gen_slice1.py, feature
`ints`): functions over every integer type of the intake (_Bool, char,
signed char, unsigned char, short, unsigned short, int, unsigned, long,
unsigned long, long long, unsigned long long), with the integer
promotions, the usual arithmetic conversions, conversions on assignment,
argument passing and return, casts, suffixed constants, sizeof, shifts,
division, compound assignment, ++/--, and pointer arithmetic with
indices of every integer type over arrays of every integer type.
A `_Bool` is never the target of a compound assignment or ++/--, nor a
helper's parameter type (both outside the intake, docs/C-SEMANTICS.md
"Known restrictions"); it is everywhere else (locals, results, casts,
arrays, loop-body assignments).

The generator models C17's integer semantics on LP64 (6.3.1.1, 6.3.1.3,
6.3.1.8, 6.4.4.1, 6.5.5, 6.5.7; GCC's modulo reduction for an
out-of-range conversion to a signed type, docs/PROFILE.md) and
evaluates every expression as it generates it, so that it never emits
an operation with undefined behaviour: an operation that would overflow
a signed type, divide by zero or overflow a quotient, shift out of
range or shift a negative value left is replaced by `^` (which never
has undefined behaviour) or by its operands cast to an unsigned type.
Loops are simulated in full and dropped if some iteration would have
undefined behaviour. Helper functions are generated per call site with
the argument values known, so every call is checked too.

Every generated value reaches the output through `dt_out` (rt.c),
64-bit ones as two halves.
"""

import random

# name -> (size in bytes, signed, rank)
TYPES = {
    "_Bool": (1, False, 0),
    "char": (1, True, 1), "signed char": (1, True, 1), "unsigned char": (1, False, 1),
    "short": (2, True, 2), "unsigned short": (2, False, 2),
    "int": (4, True, 3), "unsigned": (4, False, 3),
    "long": (8, True, 4), "unsigned long": (8, False, 4),
    "long long": (8, True, 5), "unsigned long long": (8, False, 5),
}
NAMES = list(TYPES)
UNSIGNED_OF = {"_Bool": "unsigned char", "char": "unsigned char", "signed char": "unsigned char", "unsigned char": "unsigned char",
               "short": "unsigned short", "unsigned short": "unsigned short", "int": "unsigned",
               "unsigned": "unsigned", "long": "unsigned long", "unsigned long": "unsigned long",
               "long long": "unsigned long long", "unsigned long long": "unsigned long long"}


# Self-check (tests/difftest/quick.sh): re-evaluate every generated
# expression from its text.
CHECK = False


class UB(Exception):
    pass


def bits(t):
    return 8 * TYPES[t][0]


def signed(t):
    return TYPES[t][1]


def lo(t):
    return -(1 << (bits(t) - 1)) if signed(t) else 0


def hi(t):
    if t == "_Bool":
        return 1
    return (1 << (bits(t) - 1)) - 1 if signed(t) else (1 << bits(t)) - 1


def conv(v, t):
    """C17 6.3.1.3: modulo 2^N (implementation-defined for a signed
    target; GCC's choice); 6.3.1.2 for _Bool: 0 iff the value is 0."""
    if t == "_Bool":
        return int(v != 0)
    n = bits(t)
    v &= (1 << n) - 1
    if signed(t) and v >= 1 << (n - 1):
        v -= 1 << n
    return v


def promote(t):
    """6.3.1.1p2: every type of rank below int has all values in int."""
    return "int" if TYPES[t][2] < 3 else t


def common(a, b):
    """6.3.1.8p1, the usual arithmetic conversions."""
    a, b = promote(a), promote(b)
    if a == b:
        return a
    if signed(a) == signed(b):
        return a if TYPES[a][2] >= TYPES[b][2] else b
    u, s = (a, b) if not signed(a) else (b, a)
    if TYPES[u][2] >= TYPES[s][2]:
        return u
    if bits(s) > bits(u):
        return s
    return UNSIGNED_OF[s]


def const_type(v, hexa, suffix):
    """6.4.4.1p5: the type of an integer constant."""
    u = "u" in suffix
    nl = suffix.count("l")
    if not u:
        cands = (["int"] if nl == 0 else []) + (["long"] if nl <= 1 else []) + ["long long"]
        if hexa:
            cands = []
            for s in (["int"] if nl == 0 else []) + (["long"] if nl <= 1 else []) + ["long long"]:
                cands += [s, UNSIGNED_OF[s]]
    else:
        cands = (["unsigned"] if nl == 0 else []) + (["unsigned long"] if nl <= 1 else []) + ["unsigned long long"]
    for c in cands:
        if v <= hi(c):
            return c
    return None


class Expr:
    """A generated expression: its C text, type and value."""

    def __init__(self, text, ty, val):
        self.text, self.ty, self.val = text, ty, val


def binop(op, a, b):
    """The value and type of `a op b`, or UB."""
    if op in ("<<", ">>"):
        t = promote(a.ty)
        n = b.val
        if n < 0 or n >= bits(t):
            raise UB
        if op == "<<":
            if signed(t):
                if a.val < 0 or (a.val << n) > hi(t):
                    raise UB
                return t, a.val << n
            return t, conv(a.val << n, t)
        return t, a.val >> n
    if op in ("<", "<=", ">", ">=", "==", "!="):
        t = common(a.ty, b.ty)
        x, y = conv(a.val, t), conv(b.val, t)
        r = {"<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y, "==": x == y, "!=": x != y}[op]
        return "int", int(r)
    t = common(a.ty, b.ty)
    x, y = conv(a.val, t), conv(b.val, t)
    if op == "+":
        r = x + y
    elif op == "-":
        r = x - y
    elif op == "*":
        r = x * y
    elif op in ("/", "%"):
        if y == 0:
            raise UB
        q = abs(x) // abs(y)
        if (x < 0) != (y < 0):
            q = -q
        if signed(t) and q > hi(t):
            raise UB
        r = q if op == "/" else x - q * y
    elif op == "&":
        r = x & y
    elif op == "|":
        r = x | y
    elif op == "^":
        r = x ^ y
    else:
        raise ValueError(op)
    if signed(t) and not lo(t) <= r <= hi(t):
        raise UB
    return t, conv(r, t)


class IntsGen:
    def __init__(self, r, size):
        self.r = r
        self.n = {"small": 2, "medium": 4, "large": 8}[size]
        self.names = 0
        self.out_fns = []
        self.helpers = []
        self.globals = []

    def fresh(self, p):
        self.names += 1
        return f"{p}{self.names}"

    def ty(self):
        return self.r.choice(NAMES)

    def ty_nobool(self):
        """A type for helper parameters and for indices (which may be
        larger than 1)."""
        return self.r.choice(NAMES[1:])

    def value(self, t):
        r = self.r
        c = r.randrange(6)
        if c == 0:
            return r.choice([lo(t), hi(t), 0, 1, conv(-1, t)])
        if c < 3:
            return conv(r.randrange(-300, 300), t)
        return r.randrange(lo(t), hi(t) + 1)

    def literal(self, t, v):
        """C text of a value of type t: a constant of a type at least as
        wide, converted by a cast where needed."""
        r = self.r
        if v < 0:
            m = -v
            neg = True
        else:
            m = v
            neg = False
        hexa = r.random() < 0.3
        suffix = r.choice(["", "", "u", "l", "ul", "ll", "ull", "U", "L", "LL", "uLL"])
        if neg and "u" in suffix.lower():
            suffix = ""
        ct = const_type(m, hexa, suffix.lower())
        if ct is None:
            hexa, suffix = True, "ull"
            ct = "unsigned long long"
        body = (hex(m) if hexa else str(m)) + suffix
        if neg:
            # -m in ct: m fits ct; -m is representable in ct when ct is
            # signed and m <= hi(ct) (always, as m <= -lo(t) - 1 ... except
            # the minimum): write the minimum as (-max - 1).
            if signed(ct) and m == -lo(ct):
                body = f"(-{hi(ct)}{suffix} - 1)"
                text = body
            else:
                text = f"(-{body})"
            val = conv(-m, ct)
        else:
            text, val = body, m
        e = Expr(text, ct, val)
        if conv(val, t) != v or ct != t:
            return Expr(f"(({t}){e.text})", t, conv(val, t))
        return e

    # -- expressions --
    def leaf(self, env, want=None):
        r = self.r
        vs = [v for v in env if want is None or env[v][0] == want]
        if vs and r.random() < 0.7:
            v = r.choice(vs)
            t, val = env[v]
            if t.startswith("arr:"):
                return self.leaf_noarr(env, want)
            return Expr(v, t, val)
        t = want or self.ty()
        if r.random() < 0.1 and want is None:
            st = self.ty()
            return Expr(f"sizeof({st})" if r.random() < 0.5 else f"sizeof ({st})", "unsigned long", TYPES[st][0])
        return self.literal(t, self.value(t))

    def leaf_noarr(self, env, want):
        t = want or self.ty()
        return self.literal(t, self.value(t))

    def scalars(self, env):
        return {k: v for k, v in env.items() if not v[0].startswith("arr:")}

    def expr(self, env, d):
        e = self.expr0(self.scalars(env), d)
        if CHECK:
            got = Parser(e.text, self.scalars(env)).parse()
            assert got == (e.ty, e.val), (e.text, e.ty, e.val, got)
        return e

    def expr0(self, env, d):
        r = self.r
        if d <= 0 or r.random() < 0.25:
            return self.leaf(env)
        c = r.randrange(10)
        if c == 0:
            a = self.expr(env, d - 1)
            t = self.ty()
            return Expr(f"(({t}){a.text})", t, conv(a.val, t))
        if c == 1:
            a = self.expr(env, d - 1)
            op = r.choice(["-", "~", "!", "+"])
            t = promote(a.ty)
            if op == "!":
                return Expr(f"(!{a.text})", "int", int(a.val == 0))
            if op == "~":
                return Expr(f"(~{a.text})", t, conv(~a.val, t))
            if op == "+":
                return Expr(f"(+{a.text})", t, a.val)
            v = -a.val
            if signed(t) and not lo(t) <= v <= hi(t):
                return Expr(f"(-(({UNSIGNED_OF[t]}){a.text}))", UNSIGNED_OF[t], conv(v, UNSIGNED_OF[t]))
            return Expr(f"(-{a.text})", t, conv(v, t))
        if c == 2:
            a = self.expr(env, d - 1)
            b = self.expr(env, d - 1)
            op = r.choice(["&&", "||"])
            v = int((a.val != 0) and (b.val != 0)) if op == "&&" else int((a.val != 0) or (b.val != 0))
            # The right operand is evaluated only when needed; its value
            # is known either way and has no undefined behaviour.
            return Expr(f"({a.text} {op} {b.text})", "int", v)
        if c == 3:
            a = self.expr(env, d - 1)
            b = self.expr(env, d - 1)
            k = self.expr(env, d - 1)
            t = common(a.ty, b.ty)
            v = conv(a.val if k.val else b.val, t)
            return Expr(f"({k.text} ? {a.text} : {b.text})", t, v)
        a = self.expr(env, d - 1)
        op = r.choice(["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "<", "<=", ">", ">=", "==", "!="])
        if op in ("<<", ">>"):
            t = promote(a.ty)
            if r.random() < 0.6:
                b = self.literal(self.ty(), r.randrange(0, bits(t)))
            else:
                b0 = self.expr(env, d - 1)
                bt = b0.ty
                # A masked amount: b & (w - 1) is in [0, w).
                m = bits(t) - 1
                b = Expr(f"({b0.text} & {m})", common(bt, "int"), conv(b0.val, common(bt, "int")) & m)
            try:
                rt, v = binop(op, a, b)
                return Expr(f"({a.text} {op} {b.text})", rt, v)
            except UB:
                ut = UNSIGNED_OF[t]
                ua = Expr(f"(({ut}){a.text})", ut, conv(a.val, ut))
                rt, v = binop(op, ua, b)
                return Expr(f"({ua.text} {op} {b.text})", rt, v)
        b = self.expr(env, d - 1)
        try:
            rt, v = binop(op, a, b)
            return Expr(f"({a.text} {op} {b.text})", rt, v)
        except UB:
            t = common(a.ty, b.ty)
            ut = UNSIGNED_OF[t]
            if op in ("+", "-", "*") and r.random() < 0.7:
                ua = Expr(f"(({ut}){a.text})", ut, conv(a.val, ut))
                rt, v = binop(op, ua, b)
                return Expr(f"({ua.text} {op} {b.text})", rt, v)
            rt, v = binop("^", a, b)
            return Expr(f"({a.text} ^ {b.text})", rt, v)

    # -- statements --
    def emit_out(self, out, ind, text, ty):
        if bits(ty) == 64:
            out.append(f"{ind}dt_out((int)({text} >> 32));")
            out.append(f"{ind}dt_out((int){text});")
        else:
            out.append(f"{ind}dt_out({text});")

    def assign_stmt(self, env, d):
        """One assignment-like statement on a variable: the text and the
        new value, or None."""
        r = self.r
        sc = self.scalars(env)
        if not sc:
            return None
        v = r.choice(sorted(sc))
        t, x = sc[v]
        c = 0 if t == "_Bool" else r.randrange(4)
        if c == 0:
            e = self.expr(env, d)
            return f"{v} = {e.text};", v, conv(e.val, t)
        if c == 1:
            op = r.choice(["++", "--"])
            pre = r.random() < 0.5
            pt = promote(t)
            nv = x + (1 if op == "++" else -1)
            if signed(pt) and not lo(pt) <= nv <= hi(pt):
                return None
            return (f"{op}{v};" if pre else f"{v}{op};"), v, conv(nv, t)
        op = r.choice(["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="])
        e = self.expr(env, d - 1)
        if op in ("<<=", ">>="):
            m = bits(promote(t)) - 1
            e = Expr(f"({e.text} & {m})", common(e.ty, "int"), conv(e.val, common(e.ty, "int")) & m)
        try:
            _, nv = binop(op[:-1], Expr(v, t, x), e)
        except UB:
            return None
        return f"{v} {op} {e.text};", v, conv(nv, t)

    def block(self, env, ind, d, out):
        r = self.r
        for _ in range(r.randrange(2, 6)):
            c = r.randrange(8)
            if c < 3:
                s = self.assign_stmt(env, 2)
                if s:
                    text, v, nv = s
                    out.append(ind + text)
                    env[v] = (env[v][0], nv)
            elif c == 3:
                t = self.ty()
                v = self.fresh("i")
                e = self.expr(env, 2)
                out.append(f"{ind}{t} {v} = {e.text};")
                env[v] = (t, conv(e.val, t))
            elif c == 4 and d > 0:
                k = self.expr(env, 2)
                out.append(f"{ind}if ({k.text}) {{")
                e1 = dict(env)
                e2 = dict(env)
                o1, o2 = [], []
                self.block(e1, ind + "  ", d - 1, o1)
                self.block(e2, ind + "  ", d - 1, o2)
                out += o1 + [f"{ind}}} else {{"] + o2 + [f"{ind}}}"]
                taken = e1 if k.val else e2
                for v in env:
                    env[v] = taken[v]
            elif c == 5 and d > 0:
                self.loop(env, ind, d, out)
            elif c == 6:
                self.call(env, ind, out)
            else:
                self.array(env, ind, out)
            sc = self.scalars(env)
            if sc and r.random() < 0.5:
                v = r.choice(sorted(sc))
                self.emit_out(out, ind, v, sc[v][0])

    def loop(self, env, ind, d, out):
        """A counted loop, simulated: the body's statements are generated
        against the first iteration and re-evaluated on every one; if some
        iteration would be undefined, the loop is not emitted."""
        r = self.r
        ct = r.choice(["unsigned char", "short", "int", "unsigned", "long", "unsigned long long"])
        cv = self.fresh("n")
        n = r.randrange(1, 6)
        sc = self.scalars(env)
        if not sc:
            return
        stmts = []
        for _ in range(r.randrange(1, 4)):
            v = r.choice(sorted(sc))
            t = sc[v][0]
            op = "=" if t == "_Bool" else r.choice(["+=", "-=", "^=", "*=", "|=", "="])
            k = self.expr(env, 1)
            stmts.append((v, t, op, k))
        # Simulate: every operand is a constant or a variable; evaluate the
        # texts in the model by re-generation-free evaluation.
        state = dict(sc)
        texts = []
        for v, t, op, k in stmts:
            texts.append(f"{ind}  {v} {op} {k.text};")
        try:
            for _ in range(n):
                for v, t, op, k in stmts:
                    kv = self.reeval(k.text, state)
                    if kv is None:
                        return
                    kty, kval = kv
                    if op == "=":
                        nv = conv(kval, t)
                    else:
                        _, nv = binop(op[:-1], Expr(v, t, state[v][1]), Expr("", kty, kval))
                        nv = conv(nv, t)
                    state[v] = (t, nv)
        except UB:
            return
        out.append(f"{ind}{ct} {cv} = {n};")
        out.append(f"{ind}while ({cv} > 0) {{")
        out += texts
        out.append(f"{ind}  {cv} = {cv} - 1;")
        out.append(f"{ind}}}")
        for v in state:
            env[v] = state[v]
        env[cv] = (ct, 0)

    def reeval(self, text, state):
        """Re-evaluate a generated expression's text under a new state, by
        parsing the (fully parenthesised) text the generator emits."""
        p = Parser(text, state)
        try:
            e = p.parse()
        except UB:
            raise
        except Exception:
            return None
        return e

    def call(self, env, ind, out):
        """A call of a fresh helper with narrow and wide parameters and
        result: the helper's body is an expression over its parameters,
        evaluated with the arguments' values."""
        r = self.r
        n = r.randrange(1, 6)
        pts = [self.ty_nobool() for _ in range(n)]
        rt = self.ty()
        args = [self.expr(self.scalars(env), 1) for _ in range(n)]
        penv = {f"p{j}": (pts[j], conv(args[j].val, pts[j])) for j in range(n)}
        body = self.expr(penv, 3)
        name = self.fresh("dt_h")
        ps = ", ".join(f"{pts[j]} p{j}" for j in range(n))
        self.helpers.append(f"static {rt} {name}({ps}) {{ return {body.text}; }}")
        t = self.ty()
        v = self.fresh("c")
        out.append(f"{ind}{t} {v} = {name}({', '.join(a.text for a in args)});")
        env[v] = (t, conv(conv(body.val, rt), t))

    def array(self, env, ind, out):
        """An array of some integer type, written and read through
        pointer arithmetic with indices of other integer types."""
        r = self.r
        et = self.ty()
        n = r.randrange(2, 6)
        a = self.fresh("a")
        vals = [self.value(et) for _ in range(n)]
        out.append(f"{ind}{et} {a}[{n}];")
        for j, v in enumerate(vals):
            it = self.ty_nobool()
            out.append(f"{ind}{a}[{self.literal(it, j).text}] = {self.literal(et, v).text};")
        p = self.fresh("q")
        k = r.randrange(0, n)
        it = self.ty_nobool()
        if r.random() < 0.5:
            out.append(f"{ind}{et} *{p} = {a} + {self.literal(it, k).text};")
        else:
            out.append(f"{ind}{et} *{p} = &{a}[{n - 1}];")
            out.append(f"{ind}{p} -= {self.literal(it, n - 1 - k).text};")
        j = r.randrange(0, n)
        jt = self.ty_nobool()
        off = j - k
        if off >= 0:
            rd = f"*({p} + {self.literal(jt, off).text})"
        else:
            rd = f"*({p} - {self.literal(jt, -off).text})"
        t = self.ty()
        v = self.fresh("e")
        out.append(f"{ind}{t} {v} = {rd};")
        env[v] = (t, conv(vals[j], t))
        if r.random() < 0.5 and et != "_Bool":
            out.append(f"{ind}{p}[0] += {self.literal('int', 3).text};")
            pt = promote(et)
            nv = vals[k] + 3
            if signed(pt) and nv > hi(pt):
                out.pop()
            else:
                vals[k] = conv(nv, et)
        for jj in range(n):
            self.emit_out(out, ind, f"{a}[{jj}]", et)

    def generate(self):
        """The C text of the integer functions (helpers first) and the
        names of the functions main calls."""
        fns = []
        for i in range(self.n):
            name = self.fresh("dt_ints")
            body = []
            env = {}
            for _ in range(self.r.randrange(2, 5)):
                t = self.ty()
                v = self.fresh("v")
                val = self.value(t)
                body.append(f"  {t} {v} = {self.literal(t, val).text};")
                env[v] = (t, val)
            self.block(env, "  ", 2, body)
            for v, (t, val) in sorted(env.items()):
                self.emit_out(body, "  ", v, t)
            fns.append([f"static void {name}(void) {{"] + body + ["}"])
            self.out_fns.append(name)
        lines = list(self.helpers)
        for f in fns:
            lines += f
        return lines, self.out_fns


class Parser:
    """A parser and evaluator for the generator's own expression texts
    (fully parenthesised; casts, sizeof, constants with suffixes,
    variables), used to re-evaluate loop bodies on later iterations."""

    def __init__(self, text, state):
        import re
        self.toks = re.findall(r"0[xX][0-9a-fA-F]+[uUlL]*|[0-9]+[uUlL]*|[A-Za-z_][A-Za-z_0-9]*|<<|>>|<=|>=|==|!=|&&|\|\||[-+*/%&|^~!<>()?:]",
                               text)
        self.i = 0
        self.state = state

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, t=None):
        x = self.toks[self.i]
        if t is not None and x != t:
            raise ValueError(x)
        self.i += 1
        return x

    def parse(self):
        e = self.prim()
        if self.peek() is not None:
            raise ValueError("trailing")
        return e

    def typename(self):
        words = []
        while self.peek() in TYPES_WORDS:
            words.append(self.take())
        t = " ".join(words)
        if t not in TYPES:
            raise ValueError(t)
        return t

    def prim(self):
        x = self.peek()
        if x == "(":
            if self.toks[self.i + 1] in TYPES_WORDS:
                self.take("(")
                t = self.typename()
                self.take(")")
                a = self.prim()
                return t, conv(a[1], t)
            self.take("(")
            e = self.inner()
            self.take(")")
            return e
        if x == "sizeof":
            self.take()
            self.take("(")
            t = self.typename()
            self.take(")")
            return "unsigned long", TYPES[t][0]
        self.take()
        if x[0].isdigit():
            s = x.rstrip("uUlL")
            suf = x[len(s):].lower()
            hexa = s.lower().startswith("0x")
            m = int(s, 16) if hexa else int(s)
            return const_type(m, hexa, suf), m
        return self.state[x]

    def inner(self):
        if self.peek() in ("-", "~", "!", "+"):
            op = self.take()
            a = self.prim()
            if self.peek() == "-":
                # (-MAX - 1)
                self.take("-")
                b = self.prim()
                return binop("-", Expr("", *neg(a)), Expr("", *b))
            t = promote(a[0])
            if op == "!":
                return "int", int(a[1] == 0)
            if op == "~":
                return t, conv(~a[1], t)
            if op == "+":
                return t, a[1]
            v = -a[1]
            if signed(t) and not lo(t) <= v <= hi(t):
                raise UB
            return t, conv(v, t)
        a = self.prim()
        if self.peek() == ")":
            return a
        op = self.take()
        if op == "?":
            b = self.prim()
            self.take(":")
            c = self.prim()
            t = common(b[0], c[0])
            return t, conv(b[1] if a[1] else c[1], t)
        b = self.prim()
        if op == "&&":
            return "int", int(a[1] != 0 and b[1] != 0)
        if op == "||":
            return "int", int(a[1] != 0 or b[1] != 0)
        return binop(op, Expr("", *a), Expr("", *b))


TYPES_WORDS = ("_Bool", "unsigned", "signed", "char", "short", "int", "long")


def neg(a):
    t = promote(a[0])
    return t, conv(-a[1], t)


def generate(r, size):
    return IntsGen(r, size).generate()


if __name__ == "__main__":
    import sys
    CHECK = True
    lines, fns = generate(random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0), "medium")
    print("int dt_out(int v);")
    print("\n".join(lines))
    print("int main(void) {")
    for f in fns:
        print(f"  {f}();")
    print("  return 0;\n}")
