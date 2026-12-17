# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""A lexical check that a C file stays inside the first slice
(docs/TESTING.md, *Slice restriction*): the only keywords are int, void,
if, else, while, do, for, break, continue, switch, case, default, goto, return,
static and extern; there are no string,
character or floating literals, no integer suffixes, no preprocessing
directives (nor digraphs), no casts or array compound literals (but a
GNU whole initialiser `int a[2] = (int[2]){1, 2};` of the declarator's
own type), no `...`, no `.` or `->`, and (unless allowed) no
function-pointer declarators `( * name ) (`.

This is only an approximation: the authority on slice membership is the
first-slice check itself, `lean-cc -fsyntax-only` (docs/TESTING.md, *The
slice check*), which the harnesses use whenever it is available. What a
lexical check cannot see (pointer subtraction, operand types, calls
through function-typed values) is excluded by construction in the
generators.

Usage: python3 -I check_slice.py [--allow fnptr,ints,bits,memcpy,const,strinit] FILE...
  ints allows the integer types, casts to them (not casts to pointer
  types or void), sizeof and integer suffixes (the integer-types slice,
  gen_ints.py). bits allows GCC's byte-swap and bit-count builtins
  (BIT_BUILTINS, in the first slice since milestone 4), memcpy
  __builtin_memcpy (in the first slice since milestone 4), const the
  qualifiers const and restrict, and casts to a pointer to const int
  (`(const int *)`, a qualification conversion; the qualifiers slice of
  milestone 4), strinit string
  literals (not character literals) and the keywords char, signed,
  unsigned and sizeof (char arrays initialised from a literal and sizeof of one, in the
  first slice since milestone 4; a literal anywhere else is refused).
Exit status 0 iff every file passes; each violation is printed.
"""

import re
import sys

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
  | (?P<str>"(?:[^"\\\n]|\\.)*"|')
  | (?P<num>\.?[0-9][0-9a-zA-Z_.]*(?:[eEpP][+-][0-9a-zA-Z_.]*)*)
  | (?P<id>[A-Za-z_][A-Za-z_0-9]*)
  | (?P<punct>\.\.\.|<<=|>>=|%:%:|%:|<:|:>|<%|%>|->|\+\+|--|[-+*/%&|^]=|<<|>>|<=|>=|==|!=|&&|\|\||[][(){};,?:~!<>=+\-*/%&|^.#])
""", re.X | re.S)

# The digraphs (C17 6.4.6p3): `%:` is `#`, so it may start a preprocessing
# directive (refused like `#`), and the bracket spellings are refused too
# (the generators never emit them).
DIGRAPHS = {"%:%:", "%:", "<:", ":>", "<%", "%>"}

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
    """The tokens of `text`, each with the physical line it starts on.
    Translation phase 2 (C17 5.1.1.2) comes first: a backslash-newline is
    spliced away before tokenization. Phase 1's trigraphs are not
    modelled (the harness's programs are GNU C, where they are off)."""
    lines = None
    if "\\\n" in text:
        lines, out, k, ln = [], [], 0, 1
        while k < len(text):
            if text.startswith("\\\n", k):
                k += 2
                ln += 1
            else:
                out.append(text[k])
                lines.append(ln)
                if text[k] == "\n":
                    ln += 1
                k += 1
        text = "".join(out)
    # Without splices the physical line is counted token by token.
    ln = 1
    pos = 0
    while pos < len(text):
        line = lines[pos] if lines is not None else ln
        m = TOKEN.match(text, pos)
        if not m:
            yield line, "bad", text[pos]
            ln += text[pos] == "\n"
            pos += 1
            continue
        kind = m.lastgroup
        val = m.group()
        if kind not in ("ws", "comment"):
            yield line, kind, val
        if lines is None:
            ln += val.count("\n")
        pos = m.end()


def str_units(lit):
    """The code units of a character string literal `"..."` without its
    null, in UTF-8 (the target's encoding): an octal escape (one to three
    digits) or a hex escape of a value up to 255 and a simple escape
    (C17 6.4.4.4) count one each, a universal character name `\\u`/`\\U`
    and any other character the length of its UTF-8 encoding. None for an
    escape lean-cc rejects: a value above 255 (`const.escape-out-of-range`),
    an unknown escape, or a malformed universal character name (not
    exactly 4 or 8 hex digits, above U+10FFFF, a surrogate, or below
    U+00A0 other than `$`, `@` and the grave accent, 6.4.3p2). The
    literal comes from `tokens`, whose text is already spliced."""
    body, n, i = lit[1:-1], 0, 0
    while i < len(body):
        if body[i] == "\\" and i + 1 < len(body):
            i += 1
            if body[i] in "01234567":
                k, v = 0, 0
                while k < 3 and i < len(body) and body[i] in "01234567":
                    v = 8 * v + int(body[i])
                    i += 1
                    k += 1
                if v > 255:
                    return None
                n += 1
            elif body[i] == "x":
                i += 1
                h = i
                while i < len(body) and body[i] in "0123456789abcdefABCDEF":
                    i += 1
                if i == h or int(body[h:i].lstrip("0") or "0", 16) > 255:
                    return None
                n += 1
            elif body[i] in "uU":
                d = 4 if body[i] == "u" else 8
                hexd = body[i + 1:i + 1 + d]
                if len(hexd) != d or any(c not in "0123456789abcdefABCDEF" for c in hexd):
                    return None
                cp = int(hexd, 16)
                if cp > 0x10FFFF or 0xD800 <= cp <= 0xDFFF or (cp < 0xA0 and cp not in (0x24, 0x40, 0x60)):
                    return None
                n += len(chr(cp).encode("utf-8"))
                i += 1 + d
            elif body[i] in "'\"?\\abfnrtveE":
                # `\e` and `\E` (ESC) too: lean-cc's default dialect is GNU C.
                i += 1
                n += 1
            else:
                return None
        else:
            n += len(body[i].encode("utf-8", "surrogatepass"))
            i += 1
    return n


# The declaration specifiers of a `char` array the fallback admits, in any
# order (C17 6.7.2p2): exactly one `char`, at most one of `signed` and
# `unsigned`, at most one storage class (6.7.1p2), and the qualifier the
# slice has.
CHAR_SPECS = {"char", "signed", "unsigned", "static", "extern", "const"}


def char_specs(toks, lo, hi, block):
    """Whether `toks[lo:hi]`, a run of `CHAR_SPECS` tokens, specifies a
    character type: one `char`, at most one sign, at most one storage
    class (`static` or `extern`, C17 6.7.1p2), and a storage class only
    at file scope (`block[k]`: the number of braces open at token `k`).
    The real intake refuses a block-scope `static` array (`names.symbol`),
    and a block-scope `extern` may have no initialiser (C17 6.7.9p5)."""
    vals = [t[2] for t in toks[lo:hi]]
    return vals.count("char") == 1 and vals.count("signed") + vals.count("unsigned") <= 1 \
        and vals.count("static") + vals.count("extern") <= 1 \
        and not (block is not None and block[lo] > 0 and ("static" in vals or "extern" in vals))


def int_value(text):
    """The value of an integer constant token (any radix and suffix), or
    None when it is malformed or has more digits than any object size
    needs (which also keeps Python's int conversion in bounds)."""
    m = INT_LIT_SUFFIX.match(text)
    if not m:
        return None
    v = m.group(1)
    base, digits = (16, v[2:]) if v[:2] in ("0x", "0X") else (8, v[1:]) if v[0] == "0" else (10, v)
    digits = digits.lstrip("0") or "0"
    if len(digits) > {10: 20, 16: 16, 8: 22}[base]:
        return None
    # A constant beyond the target's widest type (2^64 - 1, 6.4.4.1p6) is
    # refused (const.too-large), so it has no value here either.
    n = int(digits, base)
    return n if n < 2 ** 64 else None


def char_decl(toks, d, starts=None, block=None):
    """Whether token `d`, just before a declarator's name, ends the
    declaration specifiers of a character type (`char`, `unsigned char`,
    `char unsigned`, possibly `static`, `extern` or `const`, in any
    order), directly or as a later declarator after `,` of such a
    declaration (`char a[] = "a", b[] = "b";`, also after `char *p,`, and
    in a `for` clause): the name directly follows, so the declarator has
    no `*`. `starts` caches, per such `,`, where its declaration begins
    (None for a comma operator), so that a declaration of many
    declarators is walked once."""
    if toks[d][2] in CHAR_SPECS:
        k = d
        while k >= 0 and toks[k][2] in CHAR_SPECS:
            k -= 1
        # Another type specifier or qualifier before the run (`int char`,
        # `volatile char`) is no boundary: refused (C17 6.7.2p2).
        if k >= 0 and toks[k][1] == "id":
            return False
        return char_specs(toks, k + 1, d + 1, block)
    if toks[d][2] != ",":
        return False
    if starts is None:
        starts = {}
    # `colons` counts the `:`s seen (scanning backwards) at the
    # declaration's level that no `?` has matched yet: a `?` without one
    # means the comma is in a conditional's middle operand, an operator.
    k, depth, colons = d - 1, 0, 0
    while k >= 0:
        v = toks[k][2]
        # A cached comma's declaration start holds here only when no
        # `:` of this scan is pending (`char x = c ? 0, a[1] : 1, s[] =
        # "a";`: the comma in `? 0, a[1] :` is an operator, ours is not).
        if v == "," and depth == 0 and colons == 0 and k in starts:
            k = starts[k]
            break
        if v in (")", "]"):
            depth += 1
        elif v == "}":
            if depth == 0:
                # A `}` at the declaration's level ends a braced
                # initialiser `= {...}` of an earlier declarator, or else a
                # block (a function body or a compound statement) that
                # precedes the declaration.
                j, n = k - 1, 1
                while j >= 0 and n:
                    n += {"}": 1, "{": -1}.get(toks[j][2], 0)
                    j -= 1
                if j >= 0 and toks[j][2] == ")":
                    # A compound literal `(char){1}` in an earlier
                    # declarator's initialiser (`= (char){1}`, `= sizeof
                    # (char){1}`, `= 1 + (char){1}`): skip its parenthesised
                    # type name too. Before a block, the parentheses follow
                    # `if`, `while`, `for`, `switch` or a function's name.
                    p, n = j - 1, 1
                    while p >= 0 and n:
                        n += {")": 1, "(": -1}.get(toks[p][2], 0)
                        p -= 1
                    if p >= 0 and (toks[p][2] == "sizeof" or toks[p][1] == "punct"
                                   and toks[p][2] not in (")", "]", "}", ";", "{")):
                        k = p
                        continue
                    break
                if j < 0 or toks[j][2] != "=":
                    break
                k = j
                continue
            depth += 1
        elif v in ("(", "["):
            depth -= 1
            if depth < 0:
                if v == "(" and k and toks[k - 1][2] == "for":
                    # The first clause of a `for`: a declaration may start here.
                    break
                # Inside parentheses: a comma operator, not a declarator.
                starts[d] = None
                return False
        elif v == "{":
            if depth == 0:
                break
            depth -= 1
        elif v == ";" and depth == 0:
            break
        elif v == ":" and depth == 0:
            colons += 1
        elif v == "?" and depth == 0:
            if colons == 0:
                # A comma inside a conditional's middle operand is an operator.
                starts[d] = None
                return False
            colons -= 1
        k -= 1
    starts[d] = k
    if k is None:
        return False
    # The verdict on the declaration's specifiers, cached by where it
    # begins (a tuple key, apart from the commas' integer keys).
    if ("specs", k) not in starts:
        j = k + 1
        while j < d and toks[j][2] in CHAR_SPECS:
            j += 1
        # The run must end at the first declarator, not at another
        # specifier (`char int a, b[] = "b"`).
        starts[("specs", k)] = k + 1 < j and toks[j][2] not in C_KEYWORDS and char_specs(toks, k + 1, j, block)
    return starts[("specs", k)]


def str_bound_ok(toks, i):
    """Whether the number at `i` is a suffixed bound (`[2U]`) of an array
    initialised from a string literal, `[N] = "..."` or `[N] = {"..."`:
    an integer constant `str_context_ok` checks by value, so its suffix
    is allowed with strinit alone."""
    v = [t[2] for t in toks[i - 1:i + 3]]
    nxt = toks[i + 3] if i + 3 < len(toks) else None
    nxt2 = toks[i + 4] if i + 4 < len(toks) else None
    return i >= 1 and v[:3] == ["[", toks[i][2], "]"] and len(v) == 4 and v[3] == "=" \
        and INT_LIT_SUFFIX.match(toks[i][2]) is not None and nxt is not None \
        and (nxt[1] == "str" or nxt[2] == "{" and nxt2 is not None and nxt2[1] == "str")


def str_context_ok(toks, i, starts=None, block=None):
    """With strinit: a string literal (or a run of adjacent ones) is in the
    slice only as an array's initialiser, `] = "..."` or `] = {"..."`, or
    as the operand of `sizeof`; the real intake refuses it as an
    expression anywhere else (`slice.string`, `slice.expr`)."""
    j = i
    while j > 0 and toks[j - 1][1] == "str":
        j -= 1
    e = i
    while e + 1 < len(toks) and toks[e + 1][1] == "str":
        e += 1
    prev = [t[2] for t in toks[max(0, j - 3):j]]
    after = toks[e + 1][2] if e + 1 < len(toks) else None
    # The operand of `sizeof`, in any number of parentheses (`sizeof (("ab"))`).
    p = 0
    while j - 1 - p >= 0 and e + 1 + p < len(toks) and toks[j - 1 - p][2] == "(" and toks[e + 1 + p][2] == ")":
        p += 1
    if j - 1 - p >= 0 and toks[j - 1 - p][2] == "sizeof":
        # A postfix `++`, `--` or call applies to the array itself
        # (`sizeof ("x")++`, expr.not-modifiable); a subscript is allowed.
        q = e + 1 + p
        if q < len(toks) and toks[q][2] in ("++", "--", "("):
            return False
        if q < len(toks) and toks[q][2] == "[":
            # Only an integer constant index is classified: an index of any
            # other type may be a pointer, which 6.5.2.1p1 forbids with the
            # array (`sizeof "x"[s]`, `s` an array), so the subscript is
            # refused unless it is one integer constant token.
            if not (q + 2 < len(toks) and toks[q + 2][2] == "]"
                    and int_value(toks[q + 1][2]) is not None):
                return False
            # One subscript gives a `char`: at most one `++` or `--` may
            # follow (`sizeof "x"[0][0]`, `sizeof "x"[0]()` and `sizeof
            # "x"[0]++++` are refused).
            q = skip_group(toks, q)
            if q < len(toks) and toks[q][2] in ("++", "--"):
                # One: its result is a value, not an lvalue (6.5.2.4p1).
                q += 1
            if q < len(toks) and toks[q][2] in ("[", "(", "++", "--"):
                return False
        return all(str_units(t[2]) is not None for t in toks[j:e + 1])
    # The run of literals is the whole initialiser: `] = "..." ;` (or `,`),
    # `] = {"..."}` (or `{"...",}`); not `{"hi"[0]}`, an element indexing
    # a literal, nor `{"a", "b"}`.
    after2 = toks[e + 2][2] if e + 2 < len(toks) else None
    # The token after the list's `}`, which must end the declarator too
    # (`;` or `,`; not `{"x"}[0]`).
    close = e + 1 if after == "}" else e + 2
    end = toks[close + 1][2] if close + 1 < len(toks) else None
    if prev[-2:] == ["]", "="] and after in (";", ","):
        k = j - 2
    elif prev == ["]", "=", "{"] and (after == "}" or (after == "," and after2 == "}")) and end in (";", ","):
        k = j - 3
    else:
        return False
    # The `]` must end the declarator `char NAME[...]` (or `unsigned char`,
    # `signed char`): not `char *a[1] = {"hi"}` (an array of pointers) or
    # an assignment `p[0] = "hi"`.
    # The bound is absent or one integer token, so the matching `[` is one
    # or two tokens before this `]` (not an unrelated earlier `[`, as in
    # `p[({ char s[] = "a"; sizeof s - 2; })] = "x"`).
    if toks[k - 1][2] == "[":
        k -= 1
    elif k >= 2 and toks[k - 1][1] == "num" and toks[k - 2][2] == "[":
        k -= 2
    else:
        return False
    if not (k >= 2 and is_name(toks[k - 1]) and char_decl(toks, k - 2, starts, block)):
        return False
    # A literal longer than the array by more than its null is a
    # constraint violation (C17 6.7.9p2), which lean-cc rejects
    # (init.string-too-long) and GCC only warns about.
    us = [str_units(t[2]) for t in toks[j:e + 1]]
    if None in us:
        return False
    if toks[k + 1][2] == "]":
        return True
    # A bound other than one integer constant is not evaluated here.
    if not (toks[k + 1][1] == "num" and toks[k + 2][2] == "]"):
        return False
    n = int_value(toks[k + 1][2])
    if n is None:
        # Malformed, or beyond any object size.
        return False
    # A positive bound (6.7.6.2p1; lean-cc refuses `[0]`, slice.type)
    # below the limit for its storage (one-byte elements): at file scope
    # the slice's object-size limit, 2^62 bytes (Frontend/Bounds.lean,
    # bounds.size, `checkGlobal`); in a block the frontend's, 2^63
    # (decl.array-too-large).
    limit = 2 ** 63 if block is not None and block[k] > 0 else 2 ** 62
    return 0 < n < limit and sum(us) <= n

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


def decl_comma(toks, d, starts, block):
    """Whether the `,` at `d` separates declarators of one declaration
    (`char a[] = "a", b[n];`), not operands: its declaration, found as
    `char_decl` finds it, starts with a declaration keyword."""
    char_decl(toks, d, starts, block)
    k = starts.get(d)
    return k is not None and k + 1 < d and toks[k + 1][2] in DECL_KEYWORDS | {"extern"}


def type_key(words):
    """The type and qualifiers that type-specifier keywords spell, in any
    order and spelling (C17 6.7.2p2): `signed int`, `int signed` and `int`
    are one type, `long int` is `long`; `char`, `signed char` and
    `unsigned char` stay three."""
    # A repeated qualifier is one (6.7.3p5).
    quals = sorted({w for w in words if w in ("const", "volatile", "restrict")})
    t = [w for w in words if w not in ("const", "volatile", "restrict")]
    if "char" not in t:
        t = [w for w in t if w != "signed"]
        if any(w in ("short", "long", "unsigned") for w in t):
            t = [w for w in t if w != "int"]
        if not t:
            t = ["int"]
    return tuple(sorted(t)), tuple(quals)


def decl_specs(toks, d, starts, block):
    """The declaration specifiers before a declarator whose name follows
    token `d`: the run of keywords ending at `d`, or, when `d` is a `,`
    between declarators (`int a = 0, b = (int){1};`), the run that starts
    the declaration. None when `d` ends no declaration specifiers."""
    if toks[d][2] == ",":
        if not decl_comma(toks, d, starts, block):
            return None
        k = starts[d] + 1
        e = k
        while e < d and toks[e][2] in DECL_KEYWORDS | {"extern"}:
            e += 1
        return [t[2] for t in toks[k:e]]
    if toks[d][2] not in DECL_KEYWORDS:
        return None
    k = d
    while k >= 0 and toks[k][2] in DECL_KEYWORDS | {"extern"}:
        k -= 1
    return [t[2] for t in toks[k + 1:d + 1]]


def list_elements(toks, brace):
    """The number of top-level elements of the brace list at `brace`, or
    None when it has a designator (which may change the count)."""
    # Count the list's elements at its top level.
    # A comma in a conditional's middle operand (`{0 ? 3, 4 : 5}`)
    # separates no elements: `pend` counts the `?`s awaiting their `:`.
    k, depth, count, last, pend = brace, 0, 0, None, 0
    while k < len(toks):
        v = toks[k][2]
        if depth == 1 and v == "?":
            pend += 1
        elif depth == 1 and v == ":" and pend:
            pend -= 1
        if v in ("{", "(", "["):
            if v == "[" and depth == 1 and last in ("{", ","):
                return None
            depth += 1
        elif v in ("}", ")", "]"):
            depth -= 1
            if depth == 0:
                break
        elif depth == 1 and v == "," and not pend:
            count += 1
        elif depth == 1 and v == "." and last in ("{", ","):
            return None
        if depth == 1 and v not in ("{", ","):
            last = "x"
        elif depth == 1:
            last = v
        k += 1
    return count + (last not in ("{", ","))


def same_bound(toks, lb, rb, suffix, brace):
    """Whether the compound literal's array suffix (`suffix`, its braces
    at `brace`) gives the type of the declarator's bound `toks[lb:rb + 1]`:
    equal values (`[02]` and `[2]`), or none in the literal and as many
    elements in its list as the declarator's bound (`int a[2] =
    (int[]){3, 4};`), without designators. A declarator without a bound
    is refused."""
    vals = [t[2] for t in suffix]
    if not (len(vals) in (2, 3) and vals[0] == "[" and vals[-1] == "]"):
        return False
    lit = int_value(vals[1]) if len(vals) == 3 and suffix[1][1] == "num" else None
    if len(vals) == 3 and lit is None:
        return False
    if lb == rb - 1:
        # The declarator's bound stays unknown: the pinned frontend does not
        # complete it from the compound literal (decl.incomplete-object).
        return False
    dec = int_value(toks[lb + 1][2])
    if lit is not None and lit != dec:
        return False
    elements = list_elements(toks, brace)
    if elements is None:
        return False
    # A list longer than the bound is init.excess; a shorter one with a
    # bound is zero-filled.
    return elements <= dec if lit is not None else elements == dec


def array_declarator(toks, i, starts, block):
    """Whether the `[` at `i` follows a declarator's name: the name (in
    any parentheses, `(b)[n]`) after `*`s, `(`s and qualifiers (`*b[n]`,
    `(*b)[n]`), all after a declaration keyword or a `,` between
    declarators (`decl_comma`). After an operand (`2 * a[i]`, `g(1,
    a[i])`, `x = (a)[i]`) it is a subscript."""
    p = i - 1
    # Over earlier suffixes and closing parentheses: `(*p[2])[n]`.
    while p >= 0 and toks[p][2] in (")", "]"):
        if toks[p][2] == "]":
            n = 1
            while p > 0 and n:
                p -= 1
                n += {"]": 1, "[": -1}.get(toks[p][2], 0)
        p -= 1
    if p >= 0 and not is_name(toks[p]):
        # An abstract declarator (`int f(int n, char [n]);`, `char *[n]`):
        # the suffix follows the specifiers, `*`s or parentheses directly.
        while p >= 0 and toks[p][2] in ("*", "(", "const", "volatile", "restrict"):
            p -= 1
        return p >= 0 and toks[p][2] in DECL_KEYWORDS and toks[p + 1][2] != "("
    if p < 1:
        return False
    p -= 1
    while p >= 0 and toks[p][2] in ("*", "(", "const", "volatile", "restrict"):
        p -= 1
    return p >= 0 and (toks[p][2] in DECL_KEYWORDS or toks[p][2] == "," and decl_comma(toks, p, starts, block))


def skip_group(toks, k):
    """The index after the bracketed group opening at `k`."""
    n = 0
    while k < len(toks):
        n += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(toks[k][2], 0)
        k += 1
        if n == 0:
            break
    return k


def skip_unary(toks, k):
    """The index after the unary expression starting at `k`: prefix
    operators, then a name, a constant or a parenthesised group, then
    postfix subscripts, calls, `++` and `--`."""
    while k < len(toks) and toks[k][2] in ("*", "&", "-", "+", "!", "~", "++", "--", "sizeof"):
        k += 1
    if k < len(toks) and toks[k][2] == "(":
        k = skip_group(toks, k)
        if k < len(toks) and toks[k][2] == "{":
            # A compound literal `(int){n}`.
            k = skip_group(toks, k)
    elif k < len(toks) and toks[k][1] == "str":
        # Adjacent literals are one (translation phase 6).
        while k < len(toks) and toks[k][1] == "str":
            k += 1
    else:
        k += 1
    while k < len(toks) and toks[k][2] in ("[", "(", "++", "--"):
        k = skip_group(toks, k) if toks[k][2] in ("[", "(") else k + 1
    return k


def vla_bound(toks, i):
    """Whether the bound of the `[` at `i` makes a variable-length array
    (profile.vla): it names a variable (`char a[n]`, `int f(int n, int
    a[n])`; a name under `sizeof`, `char a[sizeof b]`, is allowed, any
    other is taken as a variable, conservatively), or evaluates an
    operator no integer constant expression has (`a[(1, 2)]`)."""
    if i + 2 < len(toks) and toks[i + 1][2] == "*" and toks[i + 2][2] == "]":
        # `[*]`: a variable-length array of unspecified size (6.7.6.2p4).
        return True
    k, n = i + 1, 1
    while k < len(toks):
        v = toks[k][2]
        if v == "sizeof":
            # Its operand (`sizeof x`, `sizeof(x)`, `sizeof *p`, `sizeof
            # b[i]`) is not evaluated.
            k = skip_unary(toks, k + 1)
            continue
        n += {"[": 1, "]": -1}.get(v, 0)
        if n == 0:
            break
        # A name outside sizeof is taken as a variable.
        if is_name(toks[k]):
            return True
        k += 1
    bound = toks[i + 1:k]
    if any(t[1] == "str" for t in bound):
        # A bound on a string literal's size is classified only as the
        # whole bound `sizeof "..."` (adjacent literals, parentheses
        # allowed), at least 1. Arithmetic on it has size_t's conversions,
        # which are not modelled, and may give 0 or wrap (`[sizeof "x" -
        # 2]`, an empty array outside the slice, slice.type), so it is
        # refused, conservatively, as if variable.
        def bare(b):
            # Without the parentheses that enclose all of `b`, matched in
            # one pass (linear in the nesting depth).
            match, stack = {}, []
            for x, t in enumerate(b):
                if t[2] == "(":
                    stack.append(x)
                elif t[2] == ")" and stack:
                    match[stack.pop()] = x
            lo, hi = 0, len(b)
            while hi - lo >= 2 and b[lo][2] == "(" and match.get(lo) == hi - 1:
                lo, hi = lo + 1, hi - 1
            return b[lo:hi]
        b = bare(bound)
        if not (b and b[0][2] == "sizeof"):
            return True
        lits = bare(b[1:])
        return not (lits and all(t[1] == "str" and t[2].startswith('"') and str_units(t[2]) is not None
                                 for t in lits))
    if not any(t[2] in NON_ICE_OPS or is_assign_op(t[2]) for t in bound):
        return False
    # An operator no integer constant expression has (6.6p3: comma,
    # assignment, increment, decrement) is allowed only where it is not
    # evaluated (`[1 ? 2 : (1, 1)]`): evaluate the bound to find out.
    try:
        ConstExpr(bound).parse()
    except (NotConstant, RecursionError):
        # Deeply nested beyond the parser's recursion: a variable bound,
        # conservatively, rather than an aborted check.
        return True
    return False


NON_ICE_OPS = (",", "++", "--")


def is_assign_op(v):
    return v.endswith("=") and v not in ("==", "!=", "<=", ">=")


class NotConstant(Exception):
    """The tokens are no integer constant expression (C17 6.6p3, p6)."""


class ConstExpr:
    """A parser and evaluator of an integer constant expression of
    constants, operators, parentheses and `sizeof` operands (an unknown
    positive value, None), tracking which subexpressions are evaluated
    (the arms of `?:`, the right of `&&` and `||`). An evaluated comma,
    assignment, increment or decrement, a malformed expression or a
    division by zero raises NotConstant."""

    BINARY = [("||",), ("&&",), ("|",), ("^",), ("&",), ("==", "!="), ("<", ">", "<=", ">="),
              ("<<", ">>"), ("+", "-"), ("*", "/", "%")]

    def __init__(self, toks):
        self.toks = toks
        self.t = [x[2] for x in toks]
        self.kinds = [x[1] for x in toks]
        self.k = 0

    def peek(self):
        return self.t[self.k] if self.k < len(self.t) else None

    def take(self, v=None):
        if self.k >= len(self.t) or v is not None and self.t[self.k] != v:
            raise NotConstant()
        self.k += 1
        return self.t[self.k - 1]

    def parse(self):
        v = self.expr(True)
        if self.k != len(self.t):
            raise NotConstant()
        return v

    def expr(self, ev):
        v = self.assign(ev)
        while self.peek() == ",":
            if ev:
                raise NotConstant()
            self.take()
            v = self.assign(ev)
        return v

    def assign(self, ev):
        v = self.cond(ev)
        if self.peek() is not None and is_assign_op(self.peek()):
            if ev:
                raise NotConstant()
            self.take()
            v = self.assign(ev)
        return v

    def cond(self, ev):
        c = self.binary(0, ev)
        if self.peek() != "?":
            return c
        self.take()
        a = self.expr(ev and c != 0)
        self.take(":")
        b = self.cond(ev and (c is None or c == 0))
        # The usual arithmetic conversions apply to both arms (6.5.15p5):
        # with an arm of unknown type or value (`1 ? -1 : sizeof "x"`, a
        # size_t), the selected arm's value may convert, so it is unknown.
        if c is None or a is None or b is None:
            return None
        return a if c else b

    def binary(self, level, ev):
        if level == len(self.BINARY):
            return self.unary(ev)
        v = self.binary(level + 1, ev)
        while self.peek() in self.BINARY[level]:
            op = self.take()
            short = op == "&&" and v == 0 or op == "||" and v not in (0, None)
            w = self.binary(level + 1, ev and not short)
            # A short-circuited `&&` is 0, `||` 1, whatever its right.
            v = (0 if op == "&&" else 1) if short else self.small(self.apply(op, v, w, ev))
        return v

    @staticmethod
    def small(v):
        """`v`, or unknown (None) outside `int`'s range: the types and
        conversions of C arithmetic (unsigned wrapping, `long`) are not
        modelled, so such a value may not be the program's."""
        return v if v is None or -2 ** 31 <= v < 2 ** 31 else None

    @staticmethod
    def apply(op, v, w, ev):
        if v is None or w is None:
            # Unknown, evaluated or not: an unevaluated operand's type still
            # takes part in the conversions (`1 ? -1 : (sizeof "x" + 0)`,
            # 6.5.15p5), so its unknown type is kept.
            return None
        if not ev:
            return 0
        if op in ("/", "%"):
            # Not modelled (C truncates, and may overflow): unknown.
            return None
        return {"||": lambda: int(bool(v or w)), "&&": lambda: int(bool(v and w)), "|": lambda: v | w,
                "^": lambda: v ^ w, "&": lambda: v & w, "==": lambda: int(v == w), "!=": lambda: int(v != w),
                "<": lambda: int(v < w), ">": lambda: int(v > w), "<=": lambda: int(v <= w),
                ">=": lambda: int(v >= w), "<<": lambda: v << min(w, 64) if w >= 0 else 0,
                ">>": lambda: v >> min(w, 64) if w >= 0 else 0, "+": lambda: v + w, "-": lambda: v - w,
                "*": lambda: v * w}[op]()

    def unary(self, ev):
        v = self.peek()
        if v in ("++", "--"):
            if ev:
                raise NotConstant()
            self.take()
            return self.unary(ev)
        if v in ("+", "-", "!", "~"):
            self.take()
            x = self.unary(ev)
            if x is None:
                return None
            return self.small({"+": x, "-": -x, "!": int(not x), "~": ~x}[v])
        if v == "sizeof":
            self.k = skip_unary(self.toks, self.k + 1)
            return None
        if v == "(":
            self.take()
            x = self.expr(ev)
            self.take(")")
            return self.postfix(x, ev)
        if self.k < len(self.t) and self.kinds[self.k] == "num":
            self.take()
            x = int_value(v)
            if x is None:
                raise NotConstant()
            # A suffixed or out-of-range constant has another type: unknown.
            return self.postfix(self.small(x) if INT_LIT.match(v) else None, ev)
        raise NotConstant()

    def postfix(self, x, ev):
        if self.peek() in ("++", "--"):
            if ev:
                raise NotConstant()
            self.take()
        return x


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


def check(text, allow=()):
    errs = []
    ints = "ints" in allow
    strinit = "strinit" in allow
    allowed = ALLOWED_KEYWORDS | (INT_KEYWORDS if ints else set()) | \
        ({"char", "signed", "unsigned", "sizeof"} if strinit else set()) | (BIT_BUILTINS if "bits" in allow else set()) | \
        ({"__builtin_memcpy"} if "memcpy" in allow else set()) | \
        ({"const", "restrict"} if "const" in allow else set())
    lit = INT_LIT_SUFFIX if ints else INT_LIT
    toks = list(tokens(text))
    # Each run of adjacent literals is checked once (`str_context_ok`
    # walks and counts the whole run), keyed by its first token.
    runs, starts = {}, {}
    # The braces open at each token: positive inside a function body.
    block, open_ = [], 0
    for t in toks:
        block.append(open_)
        open_ += {"{": 1, "}": -1}.get(t[2], 0)
    start = []
    for k, t in enumerate(toks):
        start.append(start[k - 1] if k and t[1] == "str" and toks[k - 1][1] == "str" else k)

    def run_ok(i):
        j = start[i]
        if j not in runs:
            runs[j] = str_context_ok(toks, j, starts, block)
        return runs[j]
    for i, (ln, kind, val) in enumerate(toks):
        if kind == "bad":
            errs.append((ln, f"unexpected character {val!r}"))
        elif kind == "str" and not (strinit and val.startswith('"') and run_ok(i)):
            errs.append((ln, "string or character literal" + (" outside an array initialiser or sizeof" if strinit else "")))
        elif kind == "num" and not lit.match(val) and not (strinit and str_bound_ok(toks, i)):
            errs.append((ln, f"not a plain int literal: {val}"))
        elif kind == "id" and (val in C_KEYWORDS or val.startswith("__")) and val not in allowed:
            errs.append((ln, f"keyword or extension outside the slice: {val}"))
        elif kind == "punct":
            if val in ("...", "->", ".", "#") or val in DIGRAPHS:
                errs.append((ln, f"punctuator outside the slice: {val}"))
            elif val == "(" and i + 1 < len(toks) and toks[i + 1][2] == "{":
                # A GNU statement expression `({ ... })`: the real intake
                # refuses it (slice.expr), declarations inside included.
                errs.append((ln, "statement expression"))
            elif val == "[" and array_declarator(toks, i, starts, block) and vla_bound(toks, i):
                errs.append((ln, "variable-length array declarator"))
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
                # is in, and a cast to a pointer or to void is still out
                # (the real intake rejects pointer conversions, so a
                # candidate with `*(int *)&u` must not pass as in-slice).
                prev = toks[i - 1] if i else None
                # With strinit (and not ints), char, signed and unsigned are
                # recognised as type names so that a cast to them is still
                # refused.
                names = ("int", "void") + (tuple(INT_KEYWORDS - {"sizeof"}) if ints else
                                           ("char", "signed", "unsigned") if strinit else ())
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
                # An array suffix with no `*` before it makes an array type:
                # a compound literal `(char[2]){0}` or a cast to an array.
                arr = False
                # Under `sizeof`, an array bound other than one integer
                # constant makes a variable-length array type
                # (`sizeof(char[n])`, profile.vla) or an incomplete one
                # (`sizeof(char[])`), both refused.
                vla = empty = False
                grouped = False
                arr_bound, arr_unknown = None, False
                # The array suffixes with no `*` before them: more than one
                # makes a multidimensional array, outside the slice.
                dims = 0
                # Every array suffix, after a `*` or not.
                brackets = 0
                while any(b in names for b in base) and j < len(toks) and (
                        toks[j][2] in ("*", "(") + quals or toks[j][2] == ")" and depth > 0
                        or toks[j][2] == "["):
                    if toks[j][2] == "(":
                        grouped = True
                    if toks[j][2] == "[":
                        dims += not stars
                        brackets += 1
                        if not arr and not stars:
                            # The array's own bound, for a compound literal:
                            # a constant, none (`[]`, completed by the list),
                            # or one this check cannot evaluate (`[1+1]`).
                            if j + 1 < len(toks) and toks[j + 1][2] == "]":
                                arr_bound = None
                            elif j + 2 < len(toks) and toks[j + 1][1] == "num" and toks[j + 2][2] == "]":
                                arr_bound = int_value(toks[j + 1][2])
                                arr_unknown = arr_bound is None
                            else:
                                arr_unknown = True
                        arr = arr or not stars
                        # A bound naming a variable, or an empty one of the
                        # operand's own array type (`char[]`; not `int
                        # (*)[]`, a complete pointer type).
                        if vla_bound(toks, j):
                            vla = True
                        elif j + 1 < len(toks) and toks[j + 1][2] == "]" and not (grouped and depth == 0):
                            # Inside the group the array is the operand's
                            # (`char (*[])[2]`, an array of pointers).
                            empty = True
                        nest = 1
                        while nest and j + 1 < len(toks):
                            j += 1
                            nest += {"[": 1, "]": -1}.get(toks[j][2], 0)
                    stars += toks[j][2] == "*"
                    depth += {"(": 1, ")": -1}.get(toks[j][2], 0)
                    j += 1
                # An empty bound is completed by a compound literal's list
                # (`sizeof (int[]){1, 2}`, 6.5.2.5p4), not by a bare type.
                if (vla or empty and not (j + 1 < len(toks) and toks[j + 1][2] == "{")) \
                        and prev and prev[2] == "sizeof" and j < len(toks) and toks[j][2] == ")":
                    errs.append((ln, "variable-length or incomplete array type"))
                if brackets and (stars or grouped) and prev and prev[2] == "sizeof" and j + 1 < len(toks) \
                        and toks[j][2] == ")" and toks[j + 1][2] == "{":
                    # An array suffix with a `*` or a group in the type name
                    # (`(char *[2][2]){{0}}`, `(char *[1]){0, 0}`, `(char
                    # (*)[2]){0}`): not classified, so refused; none is a
                    # generator form.
                    errs.append((ln, "compound literal of an unclassified array type"))
                if arr and prev and prev[2] == "sizeof" and j + 1 < len(toks) and toks[j][2] == ")" \
                        and toks[j + 1][2] == "{":
                    # An array compound literal under sizeof still meets the
                    # initialiser constraints (`sizeof (char[2]){1, 2, 3}`,
                    # init.excess): a list that fits, without designators.
                    elems = list_elements(toks, j + 1)
                    # Only a one-dimensional array is modelled: `(char[1][1]){{1}}`
                    # is a multidimensional object (slice.type).
                    # A nested list (`(char[1]){{1, 2}}`, two initialisers
                    # of a scalar, init.excess, 6.7.9p11) is not checked,
                    # so refused.
                    nested = any(t[2] == "{" for t in toks[j + 2:skip_group(toks, j + 1)])
                    if elems is None or nested or arr_unknown or dims > 1 \
                            or arr_bound is not None and elems > arr_bound:
                        errs.append((ln, "compound literal list beyond its array"))
                if any(b in names for b in base) and j < len(toks) and toks[j][2] == ")" and not (
                        prev and (prev[1] == "id" and prev[2] not in C_KEYWORDS or prev[2] == ")"
                                  or ((ints or strinit) and prev[2] == "sizeof"))):
                    # A compound literal `(T){...}` is in the real intake
                    # only as a declarator's whole initialiser (GNU C: the
                    # frontend takes it as the brace list; `int x =
                    # (int){1};`, `int a[2] = (int[2]){3, 4};`) or under
                    # `sizeof` (excluded above); anywhere else, as an
                    # expression, it is refused (slice.expr), as is a cast
                    # to an array type.
                    q, n = j + 1, 0
                    clit = q < len(toks) and toks[q][2] == "{"
                    if clit:
                        while q < len(toks):
                            n += {"{": 1, "}": -1}.get(toks[q][2], 0)
                            if n == 0:
                                break
                            q += 1
                    whole = clit and n == 0 and q + 1 < len(toks) and toks[q + 1][2] in (";", ",") \
                        and i >= 3 and toks[i - 1][2] == "="
                    if arr:
                        # An array's initialiser (`] = (int[2]){...}`), not a
                        # pointer's (`char *p = (char[2]){1, 2};`, where the
                        # array decays).
                        # The `]` must end a declarator `NAME[bound]` right
                        # after the specifiers, not a subscript (`p[0] =
                        # (char[2]){65, 0};`, an assignment).
                        rb = i - 2
                        lb = rb - 1 if toks[rb - 1][2] == "[" else rb - 2
                        decl = toks[rb][2] == "]" and lb >= 2 and toks[lb][2] == "[" \
                            and (lb == rb - 1 or toks[rb - 1][1] == "num") \
                            and is_name(toks[lb - 1]) and decl_specs(toks, lb - 2, starts, block) is not None
                        # And the types must agree (GNU C asks compatible
                        # array types; `char a[2] = (unsigned char[2]){1, 2};`
                        # is init.array): the same type keywords and
                        # qualifiers (`(const char[2])` initialises only a
                        # `const char` array), and the same bound or none in
                        # the declarator.
                        if decl:
                            specs = decl_specs(toks, lb - 2, starts, block)
                            kinds = sorted(v for v in specs if v not in ("static", "extern"))
                            suffix = toks[i + 1 + len(base):j]
                            # A block-scope static or extern array is refused
                            # however it is initialised (names.symbol).
                            decl = type_key(kinds) == type_key(base) \
                                and not (block[i] > 0 and ("static" in specs or "extern" in specs)) \
                                and same_bound(toks, lb, rb, suffix, j + 1)
                        if not (whole and decl):
                            errs.append((ln, "compound literal or cast to an array type"))
                    elif clit and ints and not (whole and is_name(toks[i - 2])
                                                and decl_specs(toks, i - 3, starts, block) is not None):
                        # A scalar one outside a declarator's initialiser:
                        # `1 + (int){1}`, `x = (int){1};`.
                        errs.append((ln, "compound literal"))
                    # The one pointer cast in the slice the generator writes:
                    # to `const int *`, a qualification conversion of an
                    # `int *` (C17 6.3.2.3p2).
                    # Of an integer literal only when its value is 0, a null
                    # pointer constant however spelt (`0x0`, `(0)`, `-0`;
                    # C17 6.3.2.3p3); `(const int *)(1)` or `-1` is an
                    # integer-to-pointer conversion.
                    elif quals and stars == 1 and sorted(base) == ["const", "int"] and toks[j - 1][2] == "*" \
                            and cast_operand_ok(toks, j + 1):
                        pass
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
        with open(f) as fh:
            for ln, msg in check(fh.read(), allow):
                print(f"{f}:{ln}: {msg}")
                bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
