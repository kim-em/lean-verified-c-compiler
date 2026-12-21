# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
r"""A lexical check that a C file stays inside the first slice
(docs/TESTING.md, *Slice restriction*): the only keywords are int, void,
if, else, while, do, for, break, continue, switch, case, default, goto, return,
static and extern; there are no string,
character or floating literals, no integer suffixes, no preprocessing
directives, no casts, no `...`, no `.` or `->`, and (unless allowed) no
function-pointer declarators `( * name ) (`.

This is only an approximation: the authority on slice membership is the
first-slice check itself, `lean-cc -fsyntax-only` (docs/TESTING.md, *The
slice check*), which the harnesses use whenever it is available. What a
lexical check cannot see (pointer subtraction, operand types, calls
through function-typed values) is excluded by construction in the
generators' default features (with `+fnptr`, gen_slice.py emits calls
through function pointers, which `--allow fnptr` admits here and the
real check judges).

Usage: python3 -I check_slice.py [--allow fnptr,ints,bits,memcpy,const,voidptr,strinit] FILE...
  ints allows the integer types, casts to them (not casts to pointer
  types or void), sizeof and integer suffixes (the integer-types slice,
  gen_ints.py). bits allows GCC's byte-swap and bit-count builtins
  (BIT_BUILTINS, in the first slice since milestone 4), memcpy
  __builtin_memcpy (in the first slice since milestone 4), const the
  qualifiers const and restrict, and casts to a pointer to const int
  (`(const int *)`, a qualification conversion; the qualifiers slice of
  milestone 4), voidptr the casts (int *) and
  (void *) (the void-pointer step). strinit allows the forms gen_slice.py's `strinit`
  feature writes, matched trivially, token by token (`strinit_ok`): a
  declaration `[static] char NAME[] = LIT;` or `[static] char NAME[N] =
  LIT;` (`unsigned char` too in both) after `;`, `{` or `}` or at the file's start,
  N a positive decimal constant of at most four digits, no leading zero,
  at least the literal's number of decoded code units (explicit zero
  units included, the appended null not), `static` only at file scope,
  a file-scope `NAME[]` only as `declarators` allows;
  and `sizeof LIT` opening a call's arguments in a function body (whose outermost brace follows a header,
  one the generator writes, see `fn_header`): the token prefix
  `NAME ( sizeof LIT ,` (`dt_add(sizeof LIT, ...)`). Only a unit within
  the allowlist gets the strinit allowance (see `PLAIN_BYTES`,
  `headers_ok`, `nested_def`, `block_fn_decl` and `ALT_SPELLING`). The check does not parse: a
  sequence of these tokens gcc rejects may pass it; agreement needs
  difftest's reference gcc compile to succeed, so such a program is
  classified invalid or cut-compile-fail in a generated run (see
  `difftest.classify`; for reduction see
  `difftest.Config.lexical_unreducible`); it never counts as agreement. LIT is
  a run of adjacent literals, each of letters, digits, spaces and
  three-digit octal escapes up to `\377`, and an optional final
  two-digit hex escape. Any other
  string literal, and `char`, `unsigned` or `sizeof` anywhere else
  (without ints), is refused: the check over-refuses rather than parse
  C (docs/TESTING.md, *Slice restriction*).
Exit status 0 iff every file passes; each violation is printed.
"""

import re
import sys

# The strinit allowance is an allowlist (the ruling on #226): a unit gets
# it only if every byte is printable ASCII, a newline or a tab
# (`PLAIN_BYTES`), every function header and parameter list is one the
# generator writes (`headers_ok`, `nested_def`, `block_fn_decl`), and no spelling the token
# walk does not model appears anywhere, comments and literals included:
# a line splice (C17 5.1.1.2p1 phase 2, a backslash then a newline; gcc
# also splices with spaces or tabs between them), a digraph (6.4.6p3) or a
# trigraph (5.2.1.1) (`ALT_SPELLING`).
PLAIN_BYTES = re.compile(r"[\x20-\x7e\n\t]*")
ALT_SPELLING = re.compile(r"\\[ \t]*\n|<%|%>|<:|:>|%:|\?\?[=(/)'<!>-]")

ALLOWED_KEYWORDS = {"int", "void", "if", "else", "while", "do", "for", "break", "continue",
                    "switch", "case", "default", "goto", "return", "static", "extern"}
C_KEYWORDS = {
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
    "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
    "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
    "union", "unsigned", "void", "volatile", "while", "_Alignas", "_Alignof", "_Atomic", "_Bool",
    "_Complex", "_Generic", "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
    "asm", "typeof", "bool", "true", "false", "nullptr", "constexpr", "alignas", "alignof",
    "static_assert", "thread_local", "typeof_unqual", "_BitInt", "_Decimal32", "_Decimal64",
    "_Decimal128",
}

TOKEN = re.compile(r"""
    (?P<ws>\s+)
  | (?P<comment>/\*.*?\*/|//[^\n]*)
  | (?P<strlit>"(?:[A-Za-z0-9 ]|\\[0-3][0-7]{2})*(?:\\x[0-9a-fA-F]{2})?")
  | (?P<str>"|')
  | (?P<num>\.?[0-9][0-9a-zA-Z_.]*(?:[eEpP][+-][0-9a-zA-Z_.]*)*)
  | (?P<id>[A-Za-z_][A-Za-z_0-9]*)
  | (?P<punct>\.\.\.|<<=|>>=|->|\+\+|--|[-+*/%&|^]=|<<|>>|<=|>=|==|!=|&&|\|\||[][(){};,?:~!<>=+\-*/%&|^.#])
""", re.X | re.S)

# With --allow bits: GCC's byte swaps and bit counts.
BIT_BUILTINS = {"__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64"} | {
    f"__builtin_{op}{sfx}" for op in ("clz", "ctz", "popcount") for sfx in ("", "l", "ll")}

INT_LIT = re.compile(r"^(0[xX][0-9a-fA-F]+|[1-9][0-9]*|0[0-7]*)$")
# With --allow ints: the integer types, casts to them, sizeof and
# suffixed constants (the integer-types slice).
INT_KEYWORDS = {"_Bool", "char", "short", "long", "signed", "unsigned", "sizeof"}
# The keywords that may end the declaration specifiers before a declarator.
DECL_KEYWORDS = (INT_KEYWORDS - {"sizeof"}) | {"int", "void", "const", "volatile", "static"}
INT_LIT_SUFFIX = re.compile(r"^(0[xX][0-9a-fA-F]+|[1-9][0-9]*|0[0-7]*)([uU](l|L|ll|LL)?|(l|L|ll|LL)[uU]?)?$")


def tokens(text):
    pos = 0
    line = 1
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            yield line, "bad", text[pos]
            pos += 1
            continue
        kind = m.lastgroup
        val = m.group()
        if kind not in ("ws", "comment"):
            yield line, kind, val
        line += val.count("\n")
        pos = m.end()


def fnptr_name(toks, j):
    """After `( *`: the rest of a declarator, then `) (`. The declarator may
    carry qualifiers, parentheses and array suffixes (`int (*const p)(void)`,
    `int (*const (p))(void)`, `int (*const p[1])(void)`, any array bound,
    `p[1 + 1]`, skipped balanced), and parentheses around it all
    (`int ((*const p))(int n)`), and a parameter list after the name
    (`int (*const factory(void))(void)`, skipped balanced); it holds a
    name and only declarator tokens, or is abstract (`int (*const)(void)`,
    a parameter's)."""
    wrap = 0
    while j - 3 - wrap >= 0 and toks[j - 3 - wrap][2] == "(":
        wrap += 1
    # Only in a declaration: the outermost wrapper follows the declaration
    # specifiers or a `*`, not a control keyword or a call
    # (`if ((*p)) (p = 0);`).
    while wrap and not (j - 3 - wrap >= 0 and toks[j - 3 - wrap][2] in DECL_KEYWORDS | {"*", "restrict"}):
        wrap -= 1
    depth = 1
    named = False
    while j < len(toks):
        kind, val = toks[j][1], toks[j][2]
        if val == "[":
            nest = 1
            while nest and j + 1 < len(toks):
                j += 1
                nest += {"[": 1, "]": -1}.get(toks[j][2], 0)
            if nest:
                return False
        elif val == "(" and named:
            nest = 1
            while nest and j + 1 < len(toks):
                j += 1
                nest += {"(": 1, ")": -1}.get(toks[j][2], 0)
            if nest:
                return False
        elif val == "(":
            depth += 1
        elif val == ")":
            depth -= 1
            if depth == 0:
                k = j + 1
                while k < len(toks) and toks[k][2] == ")" and k - j <= wrap:
                    k += 1
                return [t[2] for t in toks[k:k + 1]] == ["("]
        elif kind == "id" and val not in C_KEYWORDS:
            named = True
        elif not (val in ("*", "const", "volatile", "restrict") or kind == "num"):
            return False
        j += 1
    return False


def literal_is_zero(val):
    """Whether an integer literal token denotes 0, its suffix dropped, or
    `None` if the token is not an integer literal (`.5`, `08`: the main
    loop reports it). The digits are inspected, not converted, so a long
    literal costs nothing."""
    if not INT_LIT_SUFFIX.match(val):
        return None
    digits = re.match(r"^(0[xX][0-9a-fA-F]+|[0-9]+)", val).group()
    return set(digits[2:] if digits[:2] in ("0x", "0X") else digits) == {"0"}


def is_name(tok):
    return tok[1] == "id" and tok[2] not in C_KEYWORDS


def cast_operand_ok(toks, j):
    """The operand of a `(const int *)` cast, by an allowlist of shapes,
    since a lexical check cannot type an expression: an integer literal
    (under parentheses and signs) whose value is 0, the parentheses
    closing right after it; or one of the pointer shapes the generator
    writes, `p`, `&x`, `&a[n]` and `(a + n)`. Everything else is refused,
    syntactically integer-valued operands (`(!0)`, `(p != 0)`, `(0 + 1)`)
    included, and so, conservatively, are `(1 - 1)`, a null pointer
    constant the intake takes, and other pointer expressions."""
    def ends(e):
        # The operand ends at `e`: no postfix operator follows (`(0)[p]`
        # is `p[0]`, an integer, C17 6.5.2.1p2).
        return e >= len(toks) or toks[e][2] not in ("(", "[", ".", "->", "++", "--")
    k = j
    opened = 0
    while k < len(toks) and toks[k][2] in ("(", "-", "+"):
        opened += toks[k][2] == "("
        k += 1
    if k < len(toks) and toks[k][1] == "num":
        return literal_is_zero(toks[k][2]) is True and [t[2] for t in toks[k + 1:k + 1 + opened]] == [")"] * opened \
            and ends(k + 1 + opened)
    t = toks[j:j + 6]
    vals = [x[2] for x in t]
    # `p`, not a call or a subscript (whose value is an integer).
    if t and is_name(t[0]):
        return ends(j + 1)
    # `&x`, `&x[n]`.
    if vals[:1] == ["&"] and len(t) > 1 and is_name(t[1]):
        if vals[2:3] != ["["]:
            return ends(j + 2)
        return len(t) > 4 and t[3][1] in ("num", "id") and vals[4] == "]" and ends(j + 5)
    # `(a + n)`.
    return len(t) >= 5 and vals[0] == "(" and is_name(t[1]) and vals[2] == "+" and t[3][1] == "num" \
        and vals[4] == ")" and ends(j + 5)


def lit_run(toks, i):
    """The index after the run of adjacent `strlit` tokens at `i`, and the
    number of its code units without the null: one per character and
    per escape."""
    units = 0
    while i < len(toks) and toks[i][1] == "strlit":
        v = toks[i][2][1:-1]
        units += len(v) - 3 * v.count("\\")
        i += 1
    return i, units


def match_open(toks, k):
    """The index of the `(` matching the `)` at toks[k], or -1."""
    n = 0
    while k >= 0:
        n += {")": 1, "(": -1}.get(toks[k][2], 0)
        if n == 0:
            return k
        k -= 1
    return -1


# The specifiers a nested definition's declarator may follow or its
# old-style parameter declarations start with (see `nested_def`,
# `block_fn_decl`, `declarator_comma` and `declarators`; the base check's
# `DECL_KEYWORDS` is unchanged).
NESTED_SPECIFIERS = {"int", "char", "void", "unsigned", "signed", "short", "long", "_Bool", "float",
                     "double", "struct", "union", "enum", "const", "volatile", "restrict", "register",
                     "static", "extern", "auto", "typedef", "inline", "_Atomic", "_Alignas",
                     "_Thread_local", "_Noreturn", "__attribute__",
                     # GNU type spellings that are not `__` keywords.
                     "_Float16", "_Float32", "_Float32x", "_Float64", "_Float64x", "_Float128",
                     "_Float128x", "_Decimal32", "_Decimal64", "_Decimal128", "_Complex",
                     "_Imaginary", "typeof"}


CONTROL_KEYWORDS = {"if", "while", "for", "switch"}


def nested_def(toks, depth):
    """Whether a function body may hold a nested definition (GNU C),
    conservatively, by what comes before a brace or a declaration inside
    braces. A `{` there must follow a control statement's `)` (`if`,
    `while`, `for`, `switch`) or a compound literal's `(type)`, or any
    token but `)` and `]`; a specifier or a name after a `)` or `]` must
    follow a control statement's or a cast's `)`. Anything else, a
    declarator however grouped (`int h(void) {`, `int *(h(void)) {`,
    `int (*h(void))[2] {`) or an old-style parameter list (`h(x) int x;`),
    counts as one."""
    def group_ok(k):
        # The `)` at k ends a control statement's condition or a type name.
        o = match_open(toks, k)
        if o < 1:
            return False
        before = toks[o - 1]
        if before[2] in CONTROL_KEYWORDS:
            return True
        # A type name's `(` is an operand's start, never a declarator's
        # (after a name, `)`, `]` or a specifier: `h(void)`).
        return toks[o + 1][2] in NESTED_SPECIFIERS and not (is_name(before) or before[2] in (")", "]")
                                                           or before[2] in NESTED_SPECIFIERS)
    for k in range(1, len(toks)):
        if not depth[k]:
            continue
        t, prev = toks[k][2], toks[k - 1][2]
        if t == "{" or t in NESTED_SPECIFIERS or is_name(toks[k]):
            if prev == "]" or prev == ")" and not group_ok(k - 1):
                return True
    return False


# The generator's function signatures, as whole shapes (gen_slice.py
# `sig` and its helper blocks, gen_ints.py's `call`): a parameter is the
# token sequence before its name.
BASE_PARAMS = {("int",), ("const", "int"), ("int", "*"), ("int", "*", "const")}
INT_PARAMS = {("int",), ("char",), ("short",), ("long",), ("long", "long"), ("signed", "char"), ("unsigned",),
              ("unsigned", "char"), ("unsigned", "short"), ("unsigned", "long"), ("unsigned", "long", "long")}
INT_RETS = INT_PARAMS | {("_Bool",)}


def sig_ok(static, ret, params, defn):
    """Whether `[static] ret NAME (params)` is a signature the generator
    writes, in a definition if `defn` and a declaration otherwise:
    `params` is a list of the token sequences before each name, or None
    for `(void)`. The shapes: `[static] int|void|int * NAME` with up to
    eight `BASE_PARAMS` (gen_slice's functions, externals and helpers,
    declared or defined); and, in definitions only, `static T NAME` with
    one to five `INT_PARAMS`, `T` in `INT_RETS` (gen_ints's helpers),
    `static int NAME(const int *)` and
    `static int NAME(const int *restrict, const int *restrict)`
    (HELPERS_CONST)."""
    ps = params or []
    if ret in {("int",), ("void",), ("int", "*")} and len(ps) <= 8 and all(q in BASE_PARAMS for q in ps):
        return True
    if not defn:
        return False
    if static and ret in INT_RETS and 1 <= len(ps) <= 5 and all(q in INT_PARAMS for q in ps):
        return True
    return static and ret == ("int",) and ps in ([("const", "int", "*")],
                                                [("const", "int", "*", "restrict")] * 2)


def header_sig(toks, o, c, defn):
    """Whether the declarator `NAME ( ... )`, its `(` at toks[o] and `)` at
    toks[c], with what precedes it back to `;`, `}` or the file's start,
    is a signature of `sig_ok` (in a definition if `defn`)."""
    if o < 1 or not is_name(toks[o - 1]):
        return False
    r, j = [], o - 2
    while j >= 0 and toks[j][2] not in (";", "}"):
        r.insert(0, toks[j][2])
        j -= 1
    static = bool(r) and r[0] == "static"
    if static:
        r = r[1:]
    vals, ptoks = [t[2] for t in toks[o + 1:c]], toks[o + 1:c]
    if vals == ["void"]:
        return sig_ok(static, tuple(r), None, defn)
    params, start = [], 0
    for i in range(len(vals) + 1):
        if i < len(vals) and vals[i] != ",":
            continue
        q, qt = vals[start:i], ptoks[start:i]
        start = i + 1
        if len(q) < 2 or not is_name(qt[-1]):
            return False
        params.append(tuple(q[:-1]))
    return bool(params) and sig_ok(static, tuple(r), params, defn)


# The generator's prototype of the runtime's function-pointer helper
# (gen_slice.py's EXTERNALS_FNPTR), token by token: under the fnptr
# allowance `headers_ok` takes it whole.
DT_APPLY_DECL = ["int", "dt_apply", "(", "int", "(", "*", "f", ")", "(", "int", ",", "int", ")", ",",
                 "int", "a", ",", "int", "b", ")", ";"]


def fnptr_declarator(toks, j):
    """Whether toks[j:] starts `( * NAME ) ( int , int )`, the declarator
    of the generator's function-pointer locals (`int (*fp3)(int, int) =
    f0;`): the index of its last token, or None."""
    v = [t[2] for t in toks[j:j + 9]]
    if len(v) == 9 and v[:2] == ["(", "*"] and is_name(toks[j + 2]) and v[3:] == [")", "(", "int", ",", "int", ")"]:
        return j + 8
    return None


def headers_ok(toks, depth, fnptr=False):
    """Whether every function declarator at file scope (outside an
    initialiser) is one the generator writes, `RET NAME ( PARAMS )`
    followed by `;` or `{` (see `header_sig` and `sig_ok`), or, under the
    fnptr allowance, `DT_APPLY_DECL`, and every file-scope `{` outside an
    initialiser opens such a definition's body."""
    in_init = False
    skip = -1
    for k, t in enumerate(toks):
        if depth[k] or k < skip:
            continue
        v = t[2]
        if fnptr and v == "int" and (k == 0 or toks[k - 1][2] in (";", "}")) \
                and [x[2] for x in toks[k:k + len(DT_APPLY_DECL)]] == DT_APPLY_DECL:
            skip = k + len(DT_APPLY_DECL)
            continue
        if v == "=":
            in_init = True
        elif v == ";":
            in_init = False
        elif in_init:
            # A later declarator after an initialiser (`int n = 0, f(int);`)
            # is not the generator's.
            if v == ",":
                return False
            continue
        elif v == "(":
            c = k
            n = 0
            while c < len(toks):
                n += {"(": 1, ")": -1}.get(toks[c][2], 0)
                if n == 0:
                    break
                c += 1
            if c >= len(toks) - 1 or toks[c + 1][2] not in (";", "{") \
                    or not header_sig(toks, k, c, toks[c + 1][2] == "{"):
                return False
        elif v == "{" and not fn_header(toks, k):
            return False
    return True


def block_fn_decl(toks, depth, fnptr=False):
    """Whether a function body may declare a function (the generator
    writes its prototypes at file scope only): a GNU statement expression
    (`({`) anywhere, or, in a block item that starts with a specifier
    (after `;`, `{`, `}` or a label's `:`), a `(` at the item's own level
    outside an initialiser, the item read to its `;` across any braces
    of its initialisers. Under the fnptr allowance a function-pointer
    local's declarator (`fnptr_declarator`) is not a function's."""
    n = len(toks)
    for k in range(n - 1):
        if toks[k][2] == "(" and toks[k + 1][2] == "{":
            return True
    for k in range(n):
        if not depth[k] or toks[k][2] not in NESTED_SPECIFIERS \
                or not (k == 0 or toks[k - 1][2] in (";", "{", "}", ":")):
            continue
        d, pl, init, j = depth[k], 0, False, k
        while j < n and depth[j] >= d:
            v = toks[j][2]
            if depth[j] == d:
                if v in ("(", "["):
                    if v == "(" and pl == 0 and not init:
                        e = fnptr_declarator(toks, j) if fnptr else None
                        if e is None:
                            return True
                        j = e + 1
                        continue
                    pl += 1
                elif v in (")", "]"):
                    pl -= 1
                elif pl == 0 and v == "=":
                    init = True
                elif pl == 0 and v == ",":
                    init = False
                elif pl == 0 and v == ";":
                    break
            j += 1
    return False


def fn_header(toks, k):
    """Whether the `{` at toks[k] opens a function body: it follows a
    header the generator writes (see `header_sig`)."""
    if k == 0 or toks[k - 1][2] != ")":
        return False
    return header_sig(toks, match_open(toks, k - 1), k - 1, True)


def block_brace(toks, o):
    """Whether the `{` at toks[o] opens a block: it follows `else`, `do`,
    `;`, `}`, `:` or the file's start, or the `)` of a header or of a
    control statement's condition; not an initialiser's or a compound
    literal's (`(int){0}`) brace."""
    if o == 0 or toks[o - 1][2] in ("else", "do", ";", "}", ":"):
        return True
    if toks[o - 1][2] != ")":
        return False
    c = match_open(toks, o - 1)
    return c >= 1 and (is_name(toks[c - 1]) or toks[c - 1][2] == ")" or toks[c - 1][2] in CONTROL_KEYWORDS)


def declarator_comma(toks, j):
    """Whether the `,` at toks[j] separates declarators: it is outside
    any parentheses, brackets, initialiser braces and compound literals
    of its block item (read back to `;` or a block's `{` or `}`, see
    `block_brace`), and a specifier precedes it there."""
    lvl, i = 0, j - 1
    while i >= 0:
        v = toks[i][2]
        if v in (")", "]"):
            lvl += 1
        elif v in ("(", "["):
            if lvl == 0:
                return False
            lvl -= 1
        elif v == "}":
            o, n = i, 0
            while o >= 0:
                n += {"}": 1, "{": -1}.get(toks[o][2], 0)
                if n == 0:
                    break
                o -= 1
            if o < 0 or block_brace(toks, o):
                break
            i = o
        elif v == "{" and lvl == 0:
            if not block_brace(toks, i):
                return False
            break
        elif v == ";" and lvl == 0:
            break
        elif lvl == 0 and v in NESTED_SPECIFIERS:
            return True
        i -= 1
    return False


def declarators(toks):
    """The names at a declarator's position, by name: before each, past
    any `(` and `*`, a specifier or a `,` that separates declarators
    (see `declarator_comma`), and no enclosing `(` that follows a name
    or `)` (a parameter list's or a call's)."""
    out, stack = {}, []
    for j, t in enumerate(toks):
        v = t[2]
        if v == "(":
            stack.append(j >= 1 and (is_name(toks[j - 1]) or toks[j - 1][2] == ")"))
        elif v == ")" and stack:
            stack.pop()
        elif is_name(t) and not any(stack):
            i = j - 1
            while i >= 0 and toks[i][2] in ("(", "*"):
                i -= 1
            if i >= 0 and (toks[i][2] in NESTED_SPECIFIERS or toks[i][2] == "," and declarator_comma(toks, i)):
                out.setdefault(v, []).append(j)
    return out


def strinit_ok(toks, depth, body):
    """The indices of the tokens of the `strinit` forms (see the module
    docstring), matched token by token: the indices `check` exempts from
    its keyword and literal checks for strinit (other allowances, ints
    say, exempt their own); every other string or character
    literal, and every
    other `char`, `unsigned` or `sizeof`, stays refused."""
    ok = set()
    decls = declarators(toks)
    i = 0
    while i < len(toks):
        if toks[i][1] != "strlit":
            i += 1
            continue
        e, units = lit_run(toks, i)
        # `NAME ( sizeof LIT ,` in a function body (an automatic array's
        # brace list included): the first argument of a call
        # (`dt_add(sizeof "ab", e)`).
        if i >= 3 and body[i] and toks[i - 1][2] == "sizeof" and toks[i - 2][2] == "(" and is_name(toks[i - 3]) \
                and e < len(toks) and toks[e][2] == ",":
            ok.update(range(i - 1, e))
            i = e
            continue
        # `NAME [ ] = LIT ;` or `NAME [ N ] = LIT ;`.
        v = [t[2] for t in toks[max(0, i - 4):i]]
        k = n = None
        if v[-3:] == ["[", "]", "="]:
            k = i - 4
        elif len(v) == 4 and v[0] == "[" and v[2:] == ["]", "="] and re.fullmatch(r"[1-9][0-9]{0,3}", v[1]):
            k, n = i - 5, int(v[1])
        if k is not None and k >= 1 and is_name(toks[k]) and e < len(toks) and toks[e][2] == ";" \
                and (n is None or n >= units) \
                and not (n is None and depth[k] == 0 and decls.get(toks[k][2], [k]) != [k]):
            # The specifiers: `char` or `unsigned char`, after `static`
            # at file scope only, at the start of a block item or a
            # file-scope declaration.
            j = k - 1
            spec = [j]
            if toks[j][2] == "char" and j >= 1 and toks[j - 1][2] == "unsigned":
                j -= 1
                spec.append(j)
            if toks[k - 1][2] == "char":
                if j >= 1 and toks[j - 1][2] == "static" and depth[j - 1] == 0:
                    j -= 1
                if j == 0 or toks[j - 1][2] in (";", "{", "}"):
                    ok.update(spec)
                    ok.update(range(i, e))
        i = e
    return ok


def check(text, allow=()):
    # The byte allowlist reads the text as given; the rest reads lines as
    # universal newlines do (as the file readers did before).
    plain = PLAIN_BYTES.fullmatch(text) is not None
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    errs = []
    ints = "ints" in allow
    allowed = ALLOWED_KEYWORDS | (INT_KEYWORDS if ints else set()) | (BIT_BUILTINS if "bits" in allow else set()) | \
        ({"__builtin_memcpy"} if "memcpy" in allow else set()) | \
        ({"const", "restrict"} if "const" in allow else set())
    lit = INT_LIT_SUFFIX if ints else INT_LIT
    toks = list(tokens(text))
    strinit = set()
    if "strinit" in allow and plain and not ALT_SPELLING.search(text):
        # The brace depth before each token (0 at file scope), and whether
        # the token is in a function body: its outermost brace follows a
        # header the generator writes (see `fn_header`), not a compound
        # literal's `(type)` or a file-scope initialiser's `=`.
        depth, body, d, fn = [], [], 0, False
        for k, t in enumerate(toks):
            depth.append(d)
            body.append(d > 0 and fn)
            if t[2] == "{":
                if d == 0:
                    fn = fn_header(toks, k)
                d += 1
            elif t[2] == "}" and d:
                d -= 1
        # Every header the generator's (file scope), and none nested (GNU
        # C, which would take its enclosing function's header).
        fp = "fnptr" in allow
        if headers_ok(toks, depth, fp) and not nested_def(toks, depth) and not block_fn_decl(toks, depth, fp):
            strinit = strinit_ok(toks, depth, body)
    for i, (ln, kind, val) in enumerate(toks):
        if i in strinit:
            continue
        if kind == "bad":
            errs.append((ln, f"unexpected character {val!r}"))
        elif kind in ("str", "strlit"):
            errs.append((ln, "string or character literal"))
        elif kind == "num" and not lit.match(val):
            errs.append((ln, f"not a plain int literal: {val}"))
        elif kind == "id" and (val in C_KEYWORDS or val.startswith("__")) and val not in allowed:
            errs.append((ln, f"keyword or extension outside the slice: {val}"))
        elif kind == "punct":
            if val in ("...", "->", ".", "#"):
                errs.append((ln, f"punctuator outside the slice: {val}"))
            elif val == "(" and "fnptr" not in allow and [t[2] for t in toks[i + 1:i + 2]] == ["*"] \
                    and not (i and toks[i - 1][2] in ("if", "while", "for", "switch")) \
                    and fnptr_name(toks, i + 2):
                errs.append((ln, "function-pointer declarator"))
            elif val == "(":
                # A cast: "(" type-name ")" where an expression is expected,
                # i.e. not after an identifier (a call or declarator) or ")"
                # (a function-pointer declarator), nor, with ints, after
                # sizeof (whose operand may be a type name). Without ints
                # every cast is outside; with ints a cast to an integer type
                # is in, and a cast to a pointer or to void is still out:
                # a feature-specific approximation, since the real intake
                # admits many pointer conversions but refuses an identity
                # pointer cast, and `*(int *)&u` of an `int u` is one, so a
                # candidate with it must not pass as in-slice.
                prev = toks[i - 1] if i else None
                names = ("int", "void") + (tuple(INT_KEYWORDS - {"sizeof"}) if ints else ())
                # A ")" before "(" ends a function-pointer declarator (its
                # parameter list follows) only when its parenthesised group
                # starts with "*" (`int (*g)(int)`); after a cast
                # (`(_Bool)(int *)&u`) or a control statement's condition
                # (`if (c) (_Bool *)c;`) the "(" is in an expression (PR #53
                # reviews 1 to 3).
                if prev and prev[2] == ")":
                    depth, k = 0, i - 1
                    while k >= 0:
                        if toks[k][2] == ")":
                            depth += 1
                        elif toks[k][2] == "(":
                            depth -= 1
                            if depth == 0:
                                break
                        k -= 1
                    # A condition of a control statement (`if (*p + 1)
                    # (int *)p;`, PR #53 review 3) is no declarator, even
                    # when it starts with "*".
                    control = k >= 1 and toks[k - 1][2] in ("if", "while", "for", "switch")
                    # A parenthesised declarator name (in any number of
                    # parentheses) after a type keyword, or after the `*`s
                    # (and qualifiers) that follow one, is a declarator too:
                    # `int (f)(void);` (PR #53 review 4), `int ((f))(void);`
                    # and `int *(f)(void);` (issue #62).
                    inner = toks[k + 1:i - 1] if k >= 0 else []
                    while len(inner) >= 3 and inner[0][2] == "(" and inner[-1][2] == ")":
                        inner = inner[1:-1]
                    b = k - 1
                    while b >= 0 and toks[b][2] in ("*", "const", "volatile", "restrict"):
                        b -= 1
                    named = (k >= 1 and len(inner) == 1 and inner[0][1] == "id"
                             and inner[0][2] not in C_KEYWORDS and b >= 0 and toks[b][2] in DECL_KEYWORDS)
                    if control or not (k >= 0 and k + 1 < i - 1 and toks[k + 1][2] == "*" or named):
                        prev = None
                # With const, the qualifiers are part of the type name, on the
                # base type and after each `*`.
                quals = ("const", "restrict") if "const" in allow else ()
                j = i + 1
                base = []
                while j < len(toks) and (toks[j][2] in names or toks[j][2] in quals):
                    base.append(toks[j][2])
                    j += 1
                # The abstract declarator: `*`s and qualifiers, under
                # parentheses too (`(const void (*))p` is `(const void *)p`),
                # and after a `*` array suffixes (`(const int (*)[1])p`,
                # a pointer to an array).
                stars = 0
                depth = 0
                while any(b in names for b in base) and j < len(toks) and (
                        toks[j][2] in ("*", "(") + quals or toks[j][2] == ")" and depth > 0
                        or toks[j][2] == "[" and stars):
                    if toks[j][2] == "[":
                        nest = 1
                        while nest and j + 1 < len(toks):
                            j += 1
                            nest += {"[": 1, "]": -1}.get(toks[j][2], 0)
                    stars += toks[j][2] == "*"
                    depth += {"(": 1, ")": -1}.get(toks[j][2], 0)
                    j += 1
                if any(b in names for b in base) and j < len(toks) and toks[j][2] == ")" and not (
                        prev and (prev[1] == "id" and prev[2] not in C_KEYWORDS or prev[2] == ")"
                                  or (ints and prev[2] == "sizeof"))):
                    # The one pointer cast in the slice the generator writes:
                    # to `const int *`, a qualification conversion of an
                    # `int *` (C17 6.3.2.3p2).
                    # Of an integer literal only when its value is 0, a null
                    # pointer constant however spelt (`0x0`, `(0)`, `-0`;
                    # C17 6.3.2.3p3); `(const int *)(1)` or `-1` is an
                    # integer-to-pointer conversion.
                    if quals and stars == 1 and sorted(base) == ["const", "int"] and toks[j - 1][2] == "*" \
                            and cast_operand_ok(toks, j + 1):
                        pass
                    elif "voidptr" in allow and stars == 1 and base in (["int"], ["void"]) and toks[j - 1][2] == "*":
                        # Any operand but a standalone integer literal other
                        # than 0 (under parentheses and signs, the operand
                        # ending at it): an integer-to-pointer conversion,
                        # which this lexical check refuses (the intake takes
                        # some since #440). A lexical check cannot type
                        # other operands (`(void *)(1 + &a[0])` is pointer
                        # arithmetic).
                        k = j + 1
                        opened = 0
                        while k < len(toks) and toks[k][2] in ("(", "-", "+"):
                            opened += toks[k][2] == "("
                            k += 1
                        e = k + 1 + opened
                        # A malformed or floating token (`(void *)1.0`) is
                        # reported by the token check, not as an integer.
                        if k < len(toks) and toks[k][1] == "num" and literal_is_zero(toks[k][2]) is False \
                                and [t[2] for t in toks[k + 1:e]] == [")"] * opened \
                                and (e >= len(toks) or toks[e][2] not in ("(", "[", ".", "->", "++", "--")):
                            errs.append((ln, "cast of a nonzero integer constant to a pointer type"))
                    elif not ints:
                        errs.append((ln, "cast"))
                    elif stars or "void" in base:
                        errs.append((ln, "cast to a pointer or void type"))
    return errs


def main(argv):
    allow = ()
    files = []
    k = 0
    while k < len(argv):
        if argv[k] == "--allow":
            allow = tuple(argv[k + 1].split(","))
            k += 2
        else:
            files.append(argv[k])
            k += 1
    bad = 0
    for f in files:
        # newline="": the byte allowlist sees the file's own line endings;
        # an undecodable byte becomes U+FFFD, which withholds the strinit
        # allowance (see `PLAIN_BYTES`).
        with open(f, newline="", errors="replace") as fh:
            for ln, msg in check(fh.read(), allow):
                print(f"{f}:{ln}: {msg}")
                bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
