"""Unit tests of scripts/mutation_check.py's helpers (run by tests/run.sh):
the named tests' ranges from the ilean (decl_range, test_ranges,
classify; end to end through `lean -i` and `lean -o` on fixtures that
import Lean and other fixture modules: the pinned `lean` must be on PATH,
or those checks FAIL), the environment checks (env_report, env_errors,
env_recheck, quotation_errors), the private scratch
copies (copy_private, copy_file), sharding (shard_of), the scope of
the mutations (trusted), that every hunk applies (hunk_errors) and that a
stop signal removes the scratch directories and ends the children (#779). The
merge-path section at the end builds the project's named test modules
(`lake build`, restoring their artifacts) to check every registered
mutation. Prints one PASS/FAIL line per
test; exits non-zero if any fails.
Usage: python3 -I tests/mutation_check_test.py"""
import contextlib
import io
import os
import shutil
import signal
import sys
import tempfile

if sys.version_info < (3, 11):  # lib_roots reads lakefile.toml with tomllib (docs/TOOLCHAIN.md)
    print(f"FAIL mutation-check: Python 3.11 or later is needed (tomllib), not {sys.version.split()[0]}")
    print("mutation-check: 1 results")  # a finished run of one failing check (tests/run.sh's trailer)
    sys.exit(1)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import mutation_check as mc  # noqa: E402
if os.environ.get("VCC_MC_STOP_CHILD"):  # the run the stop check below stops: SIGTERM handled, inherited or not,
    signal.signal(signal.SIGTERM, signal.SIG_DFL)  # its children's grace shorter than the stopping harness's
    mc.STOP_GRACE = 2
mc.install_stop_handlers()  # a stop signal removes the scratch directory below (#779)

fails = 0


nresults = 0  # the results printed, for the completion trailer tests/run.sh checks (#649)


def check(name, ok):
    global fails, nresults
    nresults += 1
    # One line: a diagnostic's later lines would be read as results.
    print(("PASS " if ok else "FAIL ") + "mutation-check: " + " ".join(name.split("\n")))
    if not ok:
        fails += 1


work = mc.scratch_dir("vcc-mutation-test-")  # removed below, or at exit (#779)
try:
    # --- Ranges from the ilean (#417): synthetic trees, no Lean needed.
    import json  # noqa: E402
    import re  # noqa: E402
    import subprocess  # noqa: E402
    ABSENT = object()

    def tree(name, src, decls, version=6, module=None, defined=(), refs=None, imports=()):
        """A tree WORK/NAME with T/X.lean holding SRC and the ilean of T.X
        (VERSION ABSENT: no version key; DECLS None: no `decls`; IMPORTS
        ABSENT: no `directImports`), whose `references` define DEFINED
        besides DECLS's names."""
        base = os.path.join(work, name)
        os.makedirs(os.path.join(base, "T"), exist_ok=True)
        with open(os.path.join(base, "T", "X.lean"), "w", encoding="utf-8", newline="") as f:
            f.write(src)
        il = mc.ilean_path(base, "T/X.lean")
        os.makedirs(os.path.dirname(il), exist_ok=True)
        if refs is None:
            refs = []
            for n in list(decls or {}) + list(defined):
                refs += [[0, module or "T.X", n], {"definition": [0, 0, 0, 1], "usages": []}]
            refs += [[0, "Init.Core", "True"], {"definition": None, "usages": []}]
        data = {"module": module or "T.X"}
        if imports is not ABSENT:
            data["directImports"] = list(imports) if imports is not None else None
        if refs is not ABSENT:
            data["references"] = refs
        if version is not ABSENT:
            data["version"] = version
        if decls is not None:
            data["decls"] = decls
        with open(il, "w", encoding="utf-8") as f:
            json.dump(data, f)
        return base

    def rng(base, name="t", tfile="T/X.lean"):
        """decl_range's range, or its refusal."""
        try:
            return mc.decl_range(base, tfile, name)
        except mc.SpanError as e:
            return "refused: " + str(e)

    src = "theorem t : True := trivial\nnamespace N\ntheorem u : True := trivial\nend N\n"
    T0, U0 = [0, 0, 0, 27, 0, 8, 0, 9], [2, 0, 2, 27, 2, 8, 2, 9]
    check("ilean_path: a module's ilean under .lake/build/lib/lean",
          mc.ilean_path("B", "T/X.lean") == os.path.join("B", ".lake", "build", "lib", "lean", "T", "X.ilean")
          and mc.ilean_path("B", "tests/lean/VoidPtrTests.lean")
          == os.path.join("B", ".lake", "build", "lib", "lean", "VoidPtrTests.ilean"))
    b = tree("r1", src, {"t": T0, "N.u": U0})
    check("decl_range: 1-based lines, 0-based columns, the end excluded", rng(b) == ((1, 0), (1, 27)))
    check("decl_range: no recorded name is None", rng(b, "v") is None)
    check("decl_range: a name in a namespace is found by its last components",
          rng(b, "u") == ((3, 0), (3, 27)) and rng(b, "N.u") == ((3, 0), (3, 27)))
    check("decl_range: a name is not a suffix of a longer component",
          rng(b, "N.uu") is None
          and rng(tree("r1b", "theorem ut : True := trivial\n", {"ut": [0, 0, 0, 28, 0, 8, 0, 10]}), "t") is None)
    check("decl_range: a name spelled with «» is refused, not missed",
          "spell it as Lean prints it" in str(rng(b, "«t»")))
    b5 = tree("guil", "theorem «A.t» : True := trivial\n", {"«A.t»": [0, 0, 0, 31, 0, 8, 0, 13]})
    check("decl_range: a name holding a stray `»` (r9's `t»` against «A.t») is refused, not matched",
          "spell it as Lean prints it" in str(rng(b5, "t»")))
    check("decl_range: `t` is no suffix of the one component «A.t»",
          rng(b5, "t") is None)
    b5 = tree("nan", "theorem t : True := trivial\n", {"t": T0})
    with open(mc.ilean_path(b5, "T/X.lean"), encoding="utf-8") as f:
        nan = f.read()
    for c in ("NaN", "Infinity", "-Infinity"):
        with open(mc.ilean_path(b5, "T/X.lean"), "w", encoding="utf-8") as f:
            f.write(nan[:-1] + f', "extra": {c}}}')
        check(f"decl_range: an ilean holding {c} (not JSON) is refused", "refused" in str(rng(b5)))
    e = rng(tree("escb", "theorem «x»t : True := trivial\n", {"t": [0, 0, 0, 30, 0, 11, 0, 12]}))
    check("decl_range: a name right after a `»` (another token) is not taken as stale (it is refused: no keyword "
          "right before it)", isinstance(e, str) and "stale" not in e and "is not a declaration's head" in e)
    check("decl_range: `_root_` alone, or `_root_.`, names no declaration",
          "names no declaration" in str(rng(b, "_root_")) and "names no declaration" in str(rng(b, "_root_.")))
    check("decl_range: a name spelled `_root_.X` is exactly X",
          rng(b, "_root_.t") == ((1, 0), (1, 27)) and rng(b, "_root_.u") is None
          and rng(b, "_root_.N.u") == ((3, 0), (3, 27)))
    b = tree("exact", "theorem A.t : True := trivial\nnamespace B.A\ntheorem t : True := trivial\nend B.A\n",
             {"A.t": [0, 0, 0, 29, 0, 8, 0, 11], "B.A.t": [2, 0, 2, 27, 2, 8, 2, 9]})
    check("decl_range: `_root_.A.t` selects A.t beside B.A.t, while `A.t` and `t` are ambiguous",
          rng(b, "_root_.A.t") == ((1, 0), (1, 29)) and rng(b, "_root_.B.A.t") == ((3, 0), (3, 27))
          and "declared more than once (A.t, B.A.t)" in str(rng(b, "A.t"))
          and "declared more than once (A.t, B.A.t)" in str(rng(b, "t")))
    b = tree("exactp", "private theorem A.t : True := trivial\n", {"_private.T.X.0.A.t": [0, 0, 0, 37, 0, 16, 0, 19]})
    check("decl_range: `_root_.A.t` selects a private A.t", rng(b, "_root_.A.t") == ((1, 0), (1, 37)))
    b = tree("ctor", "inductive S where\n  | t\ntheorem t : True := trivial\n",
             {"S": [0, 0, 1, 5, 0, 10, 0, 11], "t": [2, 0, 2, 27, 2, 8, 2, 9]},
             refs=[[0, "T.X", "S.t"], {"definition": [1, 4, 1, 5, "S"], "usages": []},
                   [0, "T.X", "t"], {"definition": [2, 8, 2, 9], "usages": []}])
    check("decl_range: a constructor (a reference naming its parent, no range) is no candidate",
          rng(b) == ((3, 0), (3, 27)))
    b = tree("ctor2", "inductive S where\n  | t\ntheorem t : True := trivial\n",
             {"S.t": [1, 4, 1, 5, 1, 4, 1, 5], "t": [2, 0, 2, 27, 2, 8, 2, 9]},
             refs=[[0, "T.X", "S"], {"definition": [0, 10, 0, 11], "usages": []},
                   [0, "T.X", "S.t"], {"definition": [1, 4, 1, 5, "S"], "usages": []},
                   [0, "T.X", "t"], {"definition": [2, 8, 2, 9], "usages": []}])
    check("decl_range: a constructor with a range of its own, naming its parent, is no candidate",
          rng(b) == ((3, 0), (3, 27)))
    b = tree("mutpar", "theorem u : True := trivial\ntheorem t : True := trivial\n",
             {"u": [0, 0, 0, 27, 0, 8, 0, 9], "t": [1, 0, 1, 27, 1, 8, 1, 9]},
             refs=[[0, "T.X", "u"], {"definition": [0, 8, 0, 9], "usages": []},
                   [0, "T.X", "t"], {"definition": [1, 8, 1, 9, "u"], "usages": []}])
    check("decl_range: a declaration whose parent's range does not hold it (a `mutual` block's) is a candidate",
          rng(b) == ((2, 0), (2, 27)))
    b = tree("eqspan", "structure L where\n  x : Nat\n", {"L": [0, 0, 1, 9, 0, 10, 0, 11], "L.data": [0, 0, 1, 9, 0, 10, 0, 11]},
             refs=[[0, "T.X", "L"], {"definition": [0, 10, 0, 11], "usages": []},
                   [0, "T.X", "L.data"], {"definition": [0, 10, 0, 11], "usages": []}])
    check("decl_range: a declaration sharing its range with a generated one (Lean.Level and Level.data) is found",
          rng(b, "L") == ((1, 0), (2, 9)))
    b = tree("imp", "theorem t : True := trivial\n", {"t": [0, 0, 0, 27, 0, 8, 0, 9]},
             imports=[["Init", False, False, False]])
    check("decl_range: an ilean with a well-formed import is read", rng(b) == ((1, 0), (1, 27)))
    check("decl_range: a defined name with no recorded range is None (no recorded range)",
          rng(tree("noref", src, {"N.u": U0}, defined=["t"])) is None)
    b = tree("root", "theorem _root_.t : True := trivial\n", {"t": [0, 0, 0, 34, 0, 8, 0, 16]})
    check("decl_range: a declaration spelled with `_root_.` in its source is found", rng(b) == ((1, 0), (1, 34)))
    b = tree("univ", "theorem t.{u} : True := trivial\n", {"t": [0, 0, 0, 31, 0, 8, 0, 9]})
    check("decl_range: a name followed by its universes is found", rng(b) == ((1, 0), (1, 31)))
    b = tree("auxsel", "macro_rules\n  | `(x) => `(1)\ntheorem t : True := trivial\n",
             {"_aux_T_X___macroRules_x_1": [0, 0, 1, 16, 0, 0, 1, 16], "_aux_T_X___macroRules_y_1": [0, 0, 0, 11, 0, 0, 1, 16],
              "t": [2, 0, 2, 27, 2, 8, 2, 9]})
    check("decl_range: another declaration's name recorded outside its range (a `macro_rules` auxiliary) is no error",
          rng(b) == ((3, 0), (3, 27)))
    b = tree("esc2", "theorem «N».t : True := trivial\n", {"N.t": [0, 0, 0, 31, 0, 8, 0, 13]})
    check("decl_range: a qualified name whose namespace component the source escapes is found",
          rng(b) == ((1, 0), (1, 31)))
    b = tree("r2", src, {"_private.T.X.0.t": T0})
    check("decl_range: a private name is found", rng(b) == ((1, 0), (1, 27)))
    b = tree("r3", "namespace A\ntheorem t : True := trivial\nend A\nnamespace B\ntheorem t : True := trivial\nend B\n",
             {"A.t": [1, 0, 1, 27, 1, 8, 1, 9], "B.t": [4, 0, 4, 27, 4, 8, 4, 9]})
    e = str(rng(b))
    check("decl_range: a name declared twice is refused, naming both",
          e.startswith("refused: t is declared more than once") and "A.t" in e and "B.t" in e)
    b = tree("nest", "def roObj : Nat := go\nwhere go : Nat := 0\ntheorem t : True := trivial\n",
             {"roObj": [0, 0, 1, 19, 0, 4, 0, 9], "roObj.go": [1, 6, 1, 19, 1, 6, 1, 8],
              "t": [2, 0, 2, 27, 2, 8, 2, 9]})
    check("decl_range: a `where` helper inside another declaration is no candidate",
          rng(b, "go") is None and rng(b) == ((3, 0), (3, 27)))
    check("decl_range: a declaration holding a `where` helper is found", rng(b, "roObj") == ((1, 0), (2, 19)))
    b = tree("selfpar", "namespace A\ntheorem t : True := trivial\nend A\nnamespace B\ntheorem t : True := trivial\nend B\n",
             {"A.t": [1, 0, 1, 27, 1, 8, 1, 9]},
             refs=[[0, "T.X", "A.t"], {"definition": [1, 8, 1, 9], "usages": []},
                   [0, "T.X", "B.t"], {"definition": [4, 8, 4, 9, "B.t"], "usages": []}])
    check("decl_range: a reference naming itself as its parent is a candidate (here a duplicate)",
          str(rng(b)).startswith("refused: t is declared more than once"))
    b = tree("abut", "theorem t : True := (True.intro)theorem u : True := trivial\n",
             {"t": [0, 0, 0, 32, 0, 8, 0, 9], "u": [0, 32, 0, 59, 0, 40, 0, 41]})
    check("decl_range: a declaration starting at the test's end does not cross it",
          rng(b) == ((1, 0), (1, 32)) and rng(b, "u") == ((1, 32), (1, 59)))
    b = tree("r4", "theorem 𝔸 : True := trivial theorem t : True := trivial\n", {"t": [0, 29, 0, 56, 0, 37, 0, 38]})
    check("decl_range: UTF-16 columns become code-point columns (an astral character before)",
          rng(b) == ((1, 28), (1, 55)))
    b = tree("r5", "def q := \"a\rb\"\r\ntheorem t : True := trivial\r\n", {"t": [1, 0, 1, 27, 1, 8, 1, 9]})
    check("decl_range: Lean's lines (CRLF one break, a lone CR none)", rng(b) == ((2, 0), (2, 27)))
    b = tree("r6", "def q := \"a\rb\" theorem t : True := trivial\n", {"t": [0, 15, 0, 42, 0, 23, 0, 24]})
    check("decl_range: a lone CR before the test on its line counts as a column", rng(b) == ((1, 15), (1, 42)))
    one = "theorem t : True := trivial\n"
    for src, at in [("def c : Char := 'a'theorem t : True := trivial\n", 19),
                    ("theorem p : True := «q»theorem t : True := trivial\n", 23)]:
        col = src.index(" t ") + 1
        r = rng(tree("kwprev", src, {"t": [0, at, 0, len(src) - 1, 0, col, 0, col + 1]}))
        check(f"decl_range: a declaration right after a `'` or `»` ending the previous command is accepted (r16's P2: "
              f"{src[at - 3:at + 9]!r})", r == ((1, at), (1, len(src) - 1)))
    for src in ("theorem t : True := trivial\n", "private  theorem t : True := trivial\n", "theorem\t t := 0\n",
                "@[simp] def t : Nat := 0\n", "noncomputable instance t : Inhabited Nat := ⟨0⟩\n"):
        col = src.index(" t ") + 1
        r = rng(tree("kw", src, {"t": [0, 0, 0, len(src) - 1, 0, col, 0, col + 1]}))
        check(f"decl_range: a name after a declaration keyword is accepted ({src.split(' t ')[0]!r})",
              r == ((1, 0), (1, len(src) - 1)))
    for src, sel in [("/-- doc -/\n@[simp, aesop safe [constructors]] private theorem\n  t : True := trivial\n",
                      (2, 2)), ("instance (priority := low) t : Inhabited Nat := ⟨0⟩\n", (0, 27))]:
        ls = src.split("\n")
        r = rng(tree("head", src, {"t": [0, 0, len(ls) - 2, len(ls[-2]), sel[0], sel[1], sel[0], sel[1] + 1]}))
        check(f"decl_range: a head with a doc comment, nested attributes, a modifier and a priority, over lines, is "
              f"accepted ({src[:20]!r})", r == ((1, 0), (len(ls) - 1, len(ls[-2]))))
    for label, b, want in [
            ("a declaration a command macro emits (r13's P1: its range is the invocation's, shared with what else "
             "it emits)", tree("mac", "checkPair t other True.intro Gate.ok\n", {"t": [0, 0, 0, 36, 0, 10, 0, 11]}),
             "is not a declaration's head"),
            ("a declaration a macro emits, after an earlier command's keyword on its line (r14's P1-3)",
             tree("mac3", "theorem s : True := trivial checkPair t o\n", {"t": [0, 28, 0, 41, 0, 38, 0, 39]}),
             "is not a declaration's head"),
            ("a declaration a macro emits, after a keyword in a comment (r14's P1-3)",
             tree("mac4", "checkPair /- theorem p -/ t o\n", {"t": [0, 0, 0, 29, 0, 26, 0, 27]}),
             "is not a declaration's head"),
            ("a declaration a macro emits after a literal keyword it takes (r17's P1)",
             tree("mac5", "checkPair theorem t o\n", {"t": [0, 0, 0, 21, 0, 18, 0, 19]}),
             "is not a declaration's head"),
            ("a declaration a macro named like a keyword emits", tree("mac2", "mk_theorem t\n",
                                                                      {"t": [0, 0, 0, 12, 0, 11, 0, 12]}),
             "is not a declaration's head"),
            ("a missing ilean", os.path.join(work, "nowhere"), "cannot be read"),
            ("an ilean of another version", tree("v5", one, {"t": T0}, version=5), "has ilean version 5, not 6"),
            ("an ilean without a version", tree("v0", one, {"t": T0}, version=ABSENT),
             "has ilean version 'absent', not 6"),
            ("an ilean with a null version", tree("vn", one, {"t": T0}, version=None), "version None, not 6"),
            ("another module's ilean", tree("mod", one, {"t": T0}, module="T.Y"), "not T.X"),
            ("an ilean without `decls`", tree("nod", one, None), "has no declaration ranges"),
            ("a four-field record", tree("f4", one, {"t": [0, 0, 0, 27]}), "is malformed"),
            ("a record with a string field", tree("fs", one, {"t": [0, 0, 0, 27, "x", 8, 0, 9]}), "is malformed"),
            ("a record with a negative field", tree("fn", one, {"t": [0, 0, 0, 27, 0, -1, 0, 9]}), "is malformed"),
            ("a record with a Boolean field", tree("fb", one, {"t": [0, 0, 0, 27, 0, True, 0, 9]}), "is malformed"),
            ("an empty name range", tree("fsel", one, {"t": [0, 0, 0, 27, 0, 8, 0, 8]}), "is malformed"),
            ("a name range outside the test's declaration", tree("fout", "theorem u : True := trivial\n" + one,
             {"u": [0, 0, 0, 27, 0, 8, 0, 9], "t": [0, 0, 1, 0, 1, 8, 1, 9]}), "recorded outside its declaration"),
            ("a stale ilean whose escaped name the source now qualifies",
             tree("escq", "theorem N.«t» : True := trivial\n", {"t": [0, 0, 0, 31, 0, 10, 0, 13]}), "a stale ilean"),
            ("a stale ilean whose escaped name the source now continues",
             tree("escc", "theorem «t».u : True := trivial\n", {"t": [0, 0, 0, 31, 0, 8, 0, 11]}), "a stale ilean"),
            ("a stale ilean whose name the source now declares at the root",
             tree("rootst", "theorem _root_.t : True := trivial\n", {"FooBar.t": [0, 0, 0, 34, 0, 8, 0, 16]}),
             "a stale ilean"),
            ("an ilean version that is a float", tree("vf", one, {"t": T0}, version=6.0), "version 6.0, not 6"),
            ("an ilean version that is a Boolean", tree("vb", one, {"t": T0}, version=True), "version True, not 6"),
            ("another declaration's record past the source",
             tree("fpast", one, {"t": T0, "u": [0, 70, 0, 99, 0, 72, 0, 73]}), "does not fit"),
            ("a duplicate whose other declaration has no recorded range",
             tree("dupref", one, {"t": T0}, defined=["N.t"]), "t is declared more than once (N.t, t)"),
            ("a stale ilean whose name is a prefix of the source's",
             tree("pre", "theorem t' : True := trivial\n", {"t": [0, 0, 0, 28, 0, 8, 0, 9]}), "a stale ilean"),
            ("a stale ilean whose name a letter-like symbol continues in the source",
             tree("ll", "theorem t℀ : True := trivial\n", {"t": [0, 0, 0, 28, 0, 8, 0, 9]}), "a stale ilean"),
            ("a range crossing another declaration's",
             tree("cross", "theorem u : True := trivial\n" + one,
                  {"u": [0, 0, 0, 27, 0, 8, 0, 9], "t": [0, 20, 1, 27, 1, 8, 1, 9]}), "crosses that of u"),
            ("an ilean without `references`", tree("nor", one, {"t": T0}, refs=ABSENT), "no `references`"),
            ("`references` that is no list", tree("rd", one, {"t": T0}, refs={}), "no `references`"),
            ("`references` of odd length", tree("ro", one, {"t": T0}, refs=[[0, "T.X", "t"]]), "no `references`"),
            ("a reference entry that is no triple", tree("r3x", one, {"t": T0}, refs=[3, 7]), "is malformed"),
            ("a reference entry with no information", tree("rn", one, {"t": T0}, refs=[[0, "T.X", "N.t"], None]),
             "is malformed"),
            ("a reference whose name is a list",
             tree("rl", one, {"t": T0}, refs=[[0, "T.X", ["t"]], {"definition": [0, 0, 0, 1], "usages": []}]),
             "is malformed"),
            ("a reference with a Boolean tag",
             tree("rb", one, {"t": T0}, refs=[[False, "T.X", "N.t"], {"definition": [0, 0, 0, 1], "usages": []}]),
             "is malformed"),
            ("a reference with an empty definition",
             tree("re", one, {"t": T0}, refs=[[0, "T.X", "N.t"], {"definition": [], "usages": []}]),
             "is malformed"),
            ("a reference with a negative definition coordinate",
             tree("rneg", one, {"t": T0}, refs=[[0, "T.X", "N.t"], {"definition": [0, -1, 0, 1], "usages": []}]),
             "is malformed"),
            ("a reference whose usages are no list",
             tree("ru", one, {"t": T0}, refs=[[0, "T.X", "N.t"], {"definition": [0, 0, 0, 1], "usages": None}]),
             "is malformed"),
            ("a stale ilean whose name a Coptic letter continues in the source",
             tree("cop", "theorem t϶ : True := trivial\n", {"t": [0, 0, 0, 28, 0, 8, 0, 9]}), "a stale ilean"),
            ("a stale ilean whose name a Coptic letter precedes in the source",
             tree("cop2", "theorem ϶t : True := trivial\n", {"t": [0, 0, 0, 28, 0, 9, 0, 10]}), "a stale ilean"),
            ("a reference with a tag other than 0 or 1",
             tree("rt2", one, {"t": T0}, refs=[[2, "T.X", "N.t"], {"definition": [0, 0, 0, 1], "usages": []}]),
             "is malformed"),
            ("an ilean without `directImports`", tree("di0", one, {"t": T0}, imports=ABSENT), "no `directImports`"),
            ("an ilean whose `directImports` is null", tree("din", one, {"t": T0}, imports=None),
             "no `directImports`"),
            ("an ilean with a malformed import", tree("dim", one, {"t": T0}, imports=[None]), "no `directImports`"),
            ("an ilean with an import of the wrong shape",
             tree("dim2", one, {"t": T0}, imports=[["Init", False, False]]), "no `directImports`"),
            ("a reference naming a parent the module does not define (hiding a duplicate)",
             tree("badpar", "theorem t : True := trivial\nnamespace N\ndef t := 0\nend N\n", {"t": T0},
                  refs=[[0, "T.X", "t"], {"definition": [0, 8, 0, 9], "usages": []},
                        [0, "T.X", "N.t"], {"definition": [2, 4, 2, 5, "N.typo"], "usages": []}]),
             "which T.X does not define"),
            ("a reference key recorded twice",
             tree("dupkey", one, {"t": T0}, refs=[[0, "T.X", "t"], {"definition": [0, 8, 0, 9], "usages": []},
                                                  [0, "T.X", "t"], {"definition": None, "usages": []}]),
             "recorded twice"),
            ("a reference without a `definition` member (hiding a duplicate)",
             tree("rnd", one, {"t": T0}, refs=[[0, "T.X", "t"], {"definition": [0, 8, 0, 9], "usages": []},
                                               [0, "T.X", "N.t"], {"usages": []}]), "is malformed"),
            ("a reference definition ending before it starts, with a made-up parent (hiding a duplicate)",
             tree("rrev", one, {"t": T0}, refs=[[0, "T.X", "t"], {"definition": [0, 8, 0, 9], "usages": []},
                                                [0, "T.X", "N.t"], {"definition": [0, 10, 0, 3, "madeUp"],
                                                                    "usages": []}]), "does not fit"),
            ("a reference definition past the file's end",
             tree("rpast", one, {"t": T0}, refs=[[0, "T.X", "N.t"], {"definition": [999, 10, 999, 12],
                                                                     "usages": []}]), "does not fit"),
            ("a reference usage past the file's end",
             tree("rupast", one, {"t": T0}, refs=[[0, "T.X", "t"], {"definition": [0, 8, 0, 9],
                                                                    "usages": [[999, 10, 999, 12]]}]), "does not fit"),
            ("a reference usage inside a surrogate pair",
             tree("rusur", "theorem t : 𝔸 := trivial\n", {"t": [0, 0, 0, 25, 0, 8, 0, 9]},
                  refs=[[0, "T.X", "t"], {"definition": [0, 8, 0, 9], "usages": [[0, 13, 0, 14]]}]),
             "does not fit"),
            ("a reference usage ending inside a surrogate pair",
             tree("rusur2", "theorem t : 𝔸 := trivial\n", {"t": [0, 0, 0, 25, 0, 8, 0, 9]},
                  refs=[[0, "T.X", "t"], {"definition": [0, 8, 0, 9], "usages": [[0, 12, 0, 13]]}]),
             "does not fit"),
            ("a stale ilean whose qualified name the source spells as one escaped component",
             tree("esc1", "theorem «N.t» : True := trivial\n", {"N.t": [0, 0, 0, 31, 0, 8, 0, 13]}),
             "a stale ilean"),
            ("a reference with a usage that is no location",
             tree("run", one, {"t": T0}, refs=[[0, "T.X", "t"], {"definition": [0, 8, 0, 9], "usages": [None]}]),
             "is malformed"),
            ("a stale ilean whose name ends the source's",
             tree("suf", "theorem xt : True := trivial\n", {"t": [0, 0, 0, 28, 0, 9, 0, 10]}), "a stale ilean"),
            ("an empty range", tree("fe", one, {"t": [0, 0, 0, 0, 0, 8, 0, 9]}), "is malformed"),
            ("a malformed record of another declaration", tree("fo", one, {"t": T0, "u": []}),
             "the record of u is malformed"),
            ("a range past the file's end", tree("past", one, {"t": [0, 0, 5, 0, 0, 8, 0, 9]}), "past the end"),
            ("a name position that does not spell the name (a stale ilean)",
             tree("stale", one, {"t": [0, 0, 0, 27, 0, 0, 0, 7]}), "a stale ilean"),
            ("a column inside a surrogate pair",
             tree("mid", "theorem 𝔸 : True := trivial\n", {"t": [0, 0, 0, 28, 0, 8, 0, 9]}),
             "not a character boundary")]:
        e = rng(b)
        check(f"decl_range: {label} is refused", isinstance(e, str) and want in e)
    b = tree("junk", one, {"t": T0})
    with open(mc.ilean_path(b, "T/X.lean"), "w", encoding="utf-8") as f:
        f.write("{not json")
    check("decl_range: an ilean that is not JSON is refused", "cannot be read" in rng(b))
    with open(mc.ilean_path(b, "T/X.lean"), "wb") as f:
        f.write(b"\xff")
    check("decl_range: an ilean that is not UTF-8 is refused", "cannot be read" in rng(b))
    with open(mc.ilean_path(b, "T/X.lean"), "w", encoding="utf-8") as f:
        f.write("[" * 200000 + "]" * 200000)
    check("decl_range: an ilean nested past Python's recursion limit is refused (r11's P3)", "cannot be read" in rng(b))
    for order, label in [('"t": [], "t": [0, 0, 0, 27, 0, 8, 0, 9]', "a malformed one first"),
                         ('"t": [0, 0, 0, 27, 0, 8, 0, 9], "t": []', "a malformed one last")]:
        with open(mc.ilean_path(b, "T/X.lean"), "w", encoding="utf-8") as f:
            f.write('{"version": 6, "module": "T.X", "directImports": [], "references": [], "decls": {%s}}' % order)
        check(f"decl_range: an ilean repeating a declaration's member is refused ({label})",
              "cannot be read" in rng(b) and "repeated" in rng(b))
    b = tree("ok", one, {"t": T0})
    ranges, bad = mc.test_ranges(b, [dict(id="a", file="F.lean", hunks=[], test=("T/X.lean", "t")),
                                     dict(id="b", file="F.lean", hunks=[], test=("T/X.lean", "gone")),
                                     dict(id="c", file="F.lean", hunks=[], test=("T/Gone.lean", "t"))])
    check("test_ranges: the found range, a missing name and a missing ilean",
          ranges == {("T/X.lean", "t"): ((1, 0), (1, 27))} and len(bad) == 2
          and any("no recorded range for gone in T/X.lean" in x for x in bad)
          and any(x.startswith("T/Gone.lean: ") and "cannot be read" in x for x in bad))
    with open(mc.ilean_path(b, "T/Bin.lean"), "w", encoding="utf-8") as f:
        json.dump({"version": 6, "directImports": [], "module": "T.Bin", "decls": {"t": T0}, "references": []}, f)
    with open(os.path.join(b, "T", "Bin.lean"), "wb") as f:
        f.write(b"\xff\n")
    _, bad = mc.test_ranges(b, [dict(id="x", file="F.lean", hunks=[], test=("T/Bin.lean", "t"))])
    check("test_ranges: a test file that is not UTF-8 (its ilean fine) is a setup error, not a traceback",
          len(bad) == 1 and "T/Bin.lean" in bad[0] and "cannot be read" in bad[0])
    with open(mc.ilean_path(b, "T/NoSrc.lean"), "w", encoding="utf-8") as f:
        json.dump({"version": 6, "directImports": [], "module": "T.NoSrc", "decls": {"t": T0}, "references": []}, f)
    _, bad = mc.test_ranges(b, [dict(id="y", file="F.lean", hunks=[], test=("T/NoSrc.lean", "t"))])
    check("test_ranges: a test file missing beside its ilean is a setup error, not a traceback",
          len(bad) == 1 and "T/NoSrc.lean" in bad[0] and "cannot be read" in bad[0])

    # A mutation of its named test's own file is refused before the build,
    # wherever its hunks are: even a line-preserving edit on earlier lines
    # can move the test's extent (r5's unclosed string).
    def same(src, hunks, file="T/X.lean"):
        b = tree("same", src, {})
        e = mc.setup_errors(b, [dict(id="s", file=file, hunks=hunks, test=("T/X.lean", "t"))], built=False)
        return [x for x in e if "changes its named test's own file" in x]
    r5 = 'def gate : String := "ok"\ntheorem t : ("]" : String) = "]" := rfl\n'
    for label, src, hunks in [
            ("an unclosed string on an earlier line (r5's input)", r5, [('"ok"', '"ok')]),
            ("a hunk at the next declaration that continues the test (r4's input)",
             "theorem t : True := by\n  trivial\ndef later : Nat := 0\n", [("def later", "  exact True.intro\ndef later")]),
            ("a line-preserving hunk on an earlier line", r5, [('"ok"', '"no"')])]:
        e = same(src, hunks)
        check(f"setup_errors: a mutation of its test's own file is refused: {label}",
              e == ["s changes its named test's own file T/X.lean: name a test in another file"])
    check("setup_errors: a mutation of another file is not refused as same-file", same(r5, [("x", "y")], "F.lean") == [])
    check("the mutation list has no mutation of its named test's own file",
          [m["id"] for m in mc.MUTATIONS if m["file"] == m["test"][0]] == [])
    for f in ("VerifiedCCSpec/C/Pointer-Rules.lean", "VerifiedCCSpec/C/Pointer.Rules.lean",
              ".lake/packages/P/A/Bad-Name.lean"):
        e = mc.setup_errors(ROOT, [dict(id="esc", file=f, hunks=[], test=("VerifiedCC/C/SemTests.lean", "t"))],
                            built=False)
        check(f"setup_errors: a mutated file whose module Lean would escape ({f}) is refused (r24's P2)",
              any("whose module's components are all plain identifiers" in x for x in e))
    check("module_components: escaped components are unescaped",
          mc.module_components("VerifiedCC.C.«Pointer-RulesTactics»") == ["VerifiedCC", "C", "Pointer-RulesTactics"]
          and mc.module_components("A.«B.C».D") == ["A", "B.C", "D"])

    # --- What a test is parsed with (env_errors, env_recheck): code that
    #     a parser, macro, elaborator or initializer in the mutated module,
    #     or in a module of the repository between it and the test, runs,
    #     may not reach the mutated module (r9's P1-4: a parser in B that
    #     reads A's definition); a KILLED mutant counts only if those
    #     modules' records are the baseline's.
    envt = os.path.join(work, "envt")
    for f in ("M.lean", "Mid.lean", "Side.lean", "tests/lean/Tst.lean"):
        os.makedirs(os.path.dirname(os.path.join(envt, f)), exist_ok=True)
        with open(os.path.join(envt, f), "w", encoding="utf-8") as fh:
            fh.write("\n")

    def rec(imports, reach=None, entries=(), consts=(), flags=None, parsers=(), commands=()):
        """A module's record: REACH maps a root to the modules it reaches (its hash 0)."""
        return dict(imports=list(imports), import_flags=list(flags if flags is not None else
                                                             [f"{i} exported=false all=false meta=false"
                                                              for i in imports]),
                    entries=list(entries), syntax_constants=list(consts), parsers=list(parsers),
                    commands=list(commands), roots=list(reach or {}),
                    reach={r: {"modules": list(v), "hash": "0"} for r, v in (reach or {}).items()})

    def errs(rep, muts):
        """env_errors on REP as the report of each mutation's test."""
        return mc.env_errors(envt, {mc.module_of(m["test"][0]): rep for m in muts}, muts)

    def report(mid_reach=None, m_reach=None, side_reach=None, pkg_reach=None):
        return {"Init": rec([]), "Pkg": rec(["Init"], pkg_reach), "M": rec(["Init", "Pkg"], m_reach),
                "Mid": rec(["M"], mid_reach), "Side": rec(["Init"], side_reach), "Tst": rec(["Mid", "Side"])}
    em = dict(id="e", file="M.lean", hunks=[], test=("tests/lean/Tst.lean", "t"))
    check("env_errors: no parser, macro or elaborator code reaching the mutated module: not refused",
          errs(report(mid_reach={"mac": ["Mid"]}, side_reach={"s": ["Side", "M"]}), [em]) == [])
    e = errs(report(mid_reach={"Mid.markTac": ["Mid", "M"]}), [em])
    check("env_errors: a parser in a module between the mutated one and the test, whose code reaches the mutated "
          "module (r9's P1-4), is refused, naming both",
          len(e) == 1 and e[0].startswith("e: Mid.markTac, a parser, macro, elaborator or initializer of Mid, can run "
                                          "code of M, the mutated module, while Tst is parsed"))
    e = errs(report(m_reach={"M.mark": ["M"], "M.init": ["M"]}), [em])
    check("env_errors: syntax of the mutated module itself is refused (it reaches its own module)",
          len(e) == 1 and "M.init, a parser" in e[0] and "(and 1 more)" in e[0])
    e = errs(dict(report(), Tst=rec(["Mid", "Side"], {"Tst.mac": ["Tst"]}, ["macro k Tst.mac"],
                                                     ["Tst.mac"])), [em])
    check("env_errors: a named test's module declaring syntax itself is refused (r10's P1-1 guard), whatever it "
          "reaches", len(e) == 1 and "its named test's module Tst declares syntax" in e[0])
    for label, own in [("an entry only", rec(["Mid", "Side"], entries=["token k"])),
                       ("a syntax constant only (a local one)", rec(["Mid", "Side"], {"Tst.mac": ["Tst"]},
                                                                    consts=["Tst.mac"]))]:
        e = errs(dict(report(), Tst=own), [em])
        check(f"env_errors: a named test's module declaring syntax, {label}, is refused (r13's P2)",
              len(e) == 1 and "its named test's module Tst declares syntax" in e[0])
    check("env_errors: a module the mutated one does not reach the test through (Side) is outside the scope",
          errs(report(side_reach={"s": ["M"]}), [em]) == [])
    check("env_scope: the mutated module and the repository's modules between it and the test, the test included "
          "(Pkg, with no source in the tree, and Side, which does not import M, are not)",
          mc.env_scope(envt, report(), "M", "Tst") == {"M", "Mid", "Tst"})
    with open(os.path.join(envt, "Odd-Mid.lean"), "w", encoding="utf-8") as fh:
        fh.write("\n")
    om = report()
    om["«Odd-Mid»"] = rec(["M"])
    om["Tst"] = rec(["Mid", "Side", "«Odd-Mid»"])
    check("env_scope: a repository module with an escaped name is in the scope (r24's P3: its source is found)",
          "«Odd-Mid»" in mc.env_scope(envt, om, "M", "Tst"))
    sp = report()
    sp["PkMid"] = rec(["M"])  # a package's module between M and the test: no source in the tree
    sp["Tst"] = rec(["Mid", "Side", "PkMid"])
    check("env_scope: a package's module between the mutated one and the test is outside the scope (r13's P2)",
          mc.env_scope(envt, sp, "M", "Tst") == {"M", "Mid", "Tst"})
    e = errs(report(), [dict(em, file="Side2.lean")])
    check("env_errors: a mutated module its test does not import is refused",
          e == ["e: Side2.lean (module Side2) is not imported by its named test's module Tst"])
    pk = dict(report(), Pk=rec(["Init"], {"Pk.mac": ["Pk"]}))
    pk["Mid"] = rec(["M", "Pk"])
    e = errs(pk, [dict(em, file=".lake/packages/P/Pk.lean")])
    check("env_errors: syntax of a mutated package module (not the repository's) reaching itself is refused",
          len(e) == 1 and "Pk.mac, a parser, macro, elaborator or initializer of Pk, can run code of Pk" in e[0])
    check("source_module: a package's file is its library's module", mc.source_module(".lake/packages/P/A/B.lean") == "A.B")
    check("source_module: a repository file under a `packages` directory is the repository's module (r12's P2-4)",
          mc.source_module("VerifiedCCSpec/packages/P/Semantics.lean") == "VerifiedCCSpec.packages.P.Semantics")
    for label, where in [("a sibling import (not importing M)", "Side"), ("a package's module", "Pkg")]:
        cp = report()
        cp[where] = dict(rec(cp[where]["imports"], {f"{where}.p": [where]}, consts=[f"{where}.p"],
                             parsers=[f"{where}.p"]))
        e = errs(cp, [em])
        check(f"env_errors: compiled parser code in {label} of the test's closure, reaching only its own module, is "
              f"refused (r12's P1-1: it may read the mutated module by name)",
              len(e) == 1 and f"{where}.p, compiled parser code of {where}, runs while Tst is parsed" in e[0])
    # Commands added or expanded outside Lean's own modules (r18's P1-1):
    #     ENV_SCRIPT classifies them (`commands`; the fixtures below run it).
    for label, where, refused in [("a sibling import", "Side", True), ("a package's module", "Pkg", True),
                                  ("Lean's own module", "Init", False)]:
        cp = report()
        cp[where] = dict(cp[where], commands=["macro Lean.Parser.Command.check X.m"])
        e = errs(cp, [em])
        check(f"env_errors: a command macro in {label} of the test's closure is "
              f"{'refused' if refused else 'not refused'} (r18's P1-1)",
              (len(e) == 1 and "adds or expands a command (macro Lean.Parser.Command.check X.m)" in e[0])
              if refused else e == [])

    saved_er = mc.env_report
    try:
        base_rep = report(mid_reach={"mac": ["Mid"]})
        base_rep["Tst"] = rec(["Side", "Mid", "Side"])  # the header's order, a duplicate kept (r12's P1-2)
        seen_env, msgs = [], []
        for label, now, want in [
                ("the same records", report(mid_reach={"mac": ["Mid"]}), None),
                ("a module between them reaching M now", report(mid_reach={"mac": ["Mid", "M"]}), "ENVCHANGED"),
                ("the mutated module adding syntax", dict(report(mid_reach={"mac": ["Mid"]}),
                                                          M=rec(["Init", "Pkg"], {"n": ["M"]}, ["token z"], ["n"])),
                 "ENVCHANGED"),
                ("the test's own record missing (it failed)", {k: v for k, v in report(mid_reach={"mac": ["Mid"]}).items()
                                                               if k != "Tst"}, None),
                ("the mutated module's import becoming public (r10's P1-2)",
                 dict(report(mid_reach={"mac": ["Mid"]}), M=rec(["Init", "Pkg"], flags=["Init exported=false all=false meta=false",
                                                                         "Pkg exported=true all=false meta=false"])),
                 "ENVCHANGED"),
                ("the mutated module's import becoming `all` (r23's P2)",
                 dict(report(mid_reach={"mac": ["Mid"]}), M=rec(["Init", "Pkg"], flags=["Init exported=false all=false meta=false",
                                                                         "Pkg exported=false all=true meta=false"])),
                 "ENVCHANGED"),
                ("the mutated module's import becoming `meta` (r23's P2)",
                 dict(report(mid_reach={"mac": ["Mid"]}), M=rec(["Init", "Pkg"], flags=["Init exported=false all=false meta=false",
                                                                         "Pkg exported=false all=false meta=true"])),
                 "ENVCHANGED"),
                ("a reached constant's value changed, no reference (r10's P1-1)",
                 dict(report(), Mid=dict(rec(["M"], {"mac": ["Mid"]}), reach={"mac": {"modules": ["Mid"], "hash": "1"}})),
                 "ENVCHANGED")]:
            mc.env_report = lambda base, mods, mode="test", now=now: seen_env.append((list(mods), mode)) or now
            r = mc.env_recheck(envt, em, {"Tst": base_rep})
            msgs.append(r and r[1])
            check(f"env_recheck: {label}: {want or 'counts'}", (r and r[0]) == want)
        check("env_recheck: imports the test's imports in its header's order, duplicates kept (the test failed, so "
              "it has no .olean; r12's P1-2)", seen_env[0] == (["Side", "Mid", "Side"], "imports"))
        check("env_recheck: the reason names the module and the fields that differ (r12's P3: a flag-only change)",
              msgs[4] is not None and "M (import_flags)" in msgs[4] and "added, removed or altered" in msgs[4])

        # Only the order of the constant lists differs (r21's P1: the
        #     .olean's constant table is a hash map's order, which an
        #     unrelated declaration can change): no difference.
        two = rec(["M"], {"Mid.a": ["Mid"], "Mid.b": ["Mid"]}, consts=["Mid.a", "Mid.b"], parsers=["Mid.a", "Mid.b"])
        owt = dict(two, syntax_constants=["Mid.b", "Mid.a"], roots=["Mid.b", "Mid.a"], parsers=["Mid.b", "Mid.a"])
        base_o = dict(base_rep, Mid=two)
        mc.env_report = lambda base, mods, mode="test": dict(base_o, Mid=owt)
        check("env_recheck: syntax constants, parsers and roots in another order are the same record (r21's P1, "
              "r25's P3)",
              mc.env_recheck(envt, em, {"Tst": base_o}) is None)
        mc.env_report = lambda base, mods, mode="test": dict(base_o, Mid=dict(owt, entries=["token b", "token a"]))
        base_o["Mid"] = dict(two, entries=["token a", "token b"])
        r = mc.env_recheck(envt, em, {"Tst": base_o})
        check("env_recheck: entries in another order differ (their order is Lean's registration order)",
              r is not None and r[0] == "ENVCHANGED" and "Mid (entries)" in r[1])

        def env_fail(base, mods, mode="test"):
            raise mc.EnvError("no olean")
        mc.env_report = env_fail
        check("env_recheck: a report that fails is ENVFAIL",
              mc.env_recheck(envt, em, {"Tst": base_rep}) == ("ENVFAIL", "no olean"))
    finally:
        mc.env_report = saved_er

    # env_report: the script's report is checked before it is used; it
    # runs with a TMPDIR of its own, at most ENV_SLOTS at once.
    saved_run = mc.run
    import threading  # noqa: E402
    import time as _time  # noqa: E402
    try:
        for label, text in [
                ("not JSON", "{"), ("NaN", '{"modules": {"X": NaN}}'), ("a repeated member", ('{"modules": {"X": %s}, "modules": {"X": %s}}' % (json.dumps(rec([])), json.dumps(rec([]))),
                                     "is repeated")), ("nested past the recursion limit", "[" * 200000 + "]" * 200000),
                ("another member", ('{"modules": {"X": %s}, "x": "y"}' % json.dumps(rec([])), "one member, `modules`")),
                ("a malformed record", '{"modules": {"X": {"imports": []}}}'),
                ("a record whose imports are a number", json.dumps({"modules": {"X": dict(rec([]), imports=5)}})),
                ("a record whose import flags are numbers",
                 (json.dumps({"modules": {"X": dict(rec(["Init"]), import_flags=[1]), "Init": rec([])}}), "is malformed")),
                ("an import with no record", json.dumps({"modules": {"X": rec(["Y"])}})),
                ("a syntax constant with no reach (r10's P2-6)", json.dumps({"modules": {"X": rec([], consts=["X.p"])}})),
                ("a reach naming an unknown module (r10's P2-6)",
                 json.dumps({"modules": {"X": rec([], {"X.p": ["Typo"]}, consts=["X.p"])}})),
                ("the asked module missing", json.dumps({"modules": {}})),
                ("an import with no flags (r12's P3)", json.dumps({"modules": {"X": dict(rec(["Init"]), import_flags=[]),
                                                                              "Init": rec([])}})),
                ("an import's flags naming another module",
                 json.dumps({"modules": {"X": dict(rec(["Init"]), import_flags=["Std exported=false all=false meta=false"]),
                                         "Init": rec([])}})),
                ("a root with no reach (r12's P3: a handler an entry names)",
                 json.dumps({"modules": {"X": dict(rec([]), entries=["parser term X.p false 1000 [p]"], roots=["X.p"])}})),
                ("an import's flags missing `all` and `meta` (r16's P3)",
                 (json.dumps({"modules": {"X": dict(rec(["Init"]), import_flags=["Init exported=false"]),
                                          "Init": rec([])}}), "does not give each import its flags")),
                ("a reach hash of 4301 digits (r17's P3: Python's int limit)",
                 (json.dumps({"modules": {"X": dict(rec([], {"X.p": ["X"]}, consts=["X.p"]),
                                                    reach={"X.p": {"modules": ["X"], "hash": "9" * 4301}})}}),
                  "is malformed")),
                ("a repeated syntax constant (r23's P3)",
                 (json.dumps({"modules": {"X": dict(rec([], {"X.p": ["X"]}, consts=["X.p"]),
                                                    syntax_constants=["X.p", "X.p"])}}),
                  "repeats a name")),
                ("a repeated parser (r25's P3)",
                 (json.dumps({"modules": {"X": dict(rec([], {"X.p": ["X"]}, consts=["X.p"]),
                                                    parsers=["X.p", "X.p"])}}),
                  "repeats a name")),
                ("a reach hash that is no number (r16's P3)",
                 (json.dumps({"modules": {"X": dict(rec([], {"X.p": ["X"]}, consts=["X.p"]),
                                                    reach={"X.p": {"modules": ["X"], "hash": "missing"}})}}),
                  "is malformed")),
                ("a parser that is no syntax constant", json.dumps({"modules": {"X": dict(rec([]), parsers=["X.p"])}})),
                ("a core module with roots",
                 json.dumps({"modules": {"X": rec(["Lean.A"]), "Lean.A": rec([], {"Lean.A.p": ["Lean.A"]})}}))]:
            text, want = text if isinstance(text, tuple) else (text, "")

            def fake(cmd, cwd, tmpdir=None, text=text):
                with open(cmd[6], "w", encoding="utf-8") as fh:
                    fh.write(text)
                return 0, ""
            mc.run = fake
            try:
                mc.env_report(envt, ["X"])
                ok = False
            except mc.EnvError as e:
                ok = want in str(e)
            check(f"env_report: a report that is {label} is refused{f' ({want})' if want else ''}", ok)
        runs = []

        def fake_ok(cmd, cwd, tmpdir=None):
            runs.append((cmd, tmpdir, os.path.dirname(cmd[6]) == tmpdir))
            with open(cmd[6], "w", encoding="utf-8") as fh:
                json.dump({"modules": {"X": rec([])}}, fh)
            return 0, ""
        mc.run = fake_ok
        r = mc.env_report(envt, ["X", "X"])
        check("env_report: runs `lake env lean --run` on the script, its output in a TMPDIR of its own, removed after",
              r == {"X": rec([])} and runs[0][0][:5] == ["lake", "env", "lean", "--run", mc.ENV_SCRIPT]
              and runs[0][0][5] == "test" and runs[0][0][7:] == ["X"] and runs[0][2] and not os.path.exists(runs[0][1]))
        order = []

        def fake_order(cmd, cwd, tmpdir=None):
            order.append(cmd[5:6] + cmd[7:])
            with open(cmd[6], "w", encoding="utf-8") as fh:
                json.dump({"modules": {"X": rec([]), "A": rec([])}}, fh)
            return 0, ""
        mc.run = fake_order
        mc.env_report(envt, ["X", "A", "X"], mode="imports")
        mc.env_report(envt, ["X", "A", "X"])
        check("env_report: a test's imports are passed in their order, duplicates kept (r12's P1-2); test modules "
              "sorted", order == [["imports", "X", "A", "X"], ["test", "A", "X"]])
        mc.run = lambda cmd, cwd, tmpdir=None: (1, "boom")
        try:
            mc.env_report(envt, ["X"])
            ok = False
        except mc.EnvError as e:
            ok = "exit 1" in str(e) and "boom" in str(e)
        check("env_report: a script that fails is refused, with its output", ok)

        def no_start(cmd, cwd, tmpdir=None):
            raise FileNotFoundError(2, "No such file or directory", "lake")
        mc.run = no_start
        try:
            mc.env_report(envt, ["X"])
            ok = False
        except mc.EnvError as e:
            ok = "could not be started" in str(e)
        check("env_report: a script that cannot be started is an EnvError (r10's P2-7)", ok)
        saved_mk = mc.tempfile.mkdtemp
        mc.tempfile.mkdtemp = lambda **kw: (_ for _ in ()).throw(OSError(28, "No space left on device"))
        try:
            mc.env_report(envt, ["X"])
            ok = False
        except mc.EnvError as e:
            ok = "No space left" in str(e)
        finally:
            mc.tempfile.mkdtemp = saved_mk
        check("env_report: no scratch directory is an EnvError (r10's P2-7)", ok)
        # Where scratch goes. tempfile's own default is a directory of work's
        # (tempfile.tempdir, its cache), and SCRATCH_DEFAULT another, so a
        # scratch_dir that ignored scratch_root would land in the wrong one.
        saved_env = {v: os.environ.pop(v) for v in ("TMPDIR", "TEMP", "TMP") if v in os.environ}
        saved_td, saved_def = tempfile.tempdir, mc.SCRATCH_DEFAULT
        tf_default, disk = os.path.join(work, "tempfile-default"), os.path.join(work, "disk")
        given, ro, plain = os.path.join(work, "given"), os.path.join(work, "read-only"), os.path.join(work, "plain")
        unsearchable = os.path.join(work, "unsearchable")
        for dd in (tf_default, disk, given, ro, unsearchable):
            os.makedirs(dd)
        with open(plain, "w", encoding="utf-8") as fh:
            fh.write("not a directory\n")
        os.chmod(ro, 0o555)
        os.chmod(unsearchable, 0o600)

        def lands(env, default):
            """(scratch_root(), the parent of a new scratch dir, whether that
            dir was a directory before remove_scratch and is gone after it),
            with only ENV of the three variables set and SCRATCH_DEFAULT =
            DEFAULT."""
            for v in ("TMPDIR", "TEMP", "TMP"):
                os.environ.pop(v, None)
            os.environ.update(env)
            mc.SCRATCH_DEFAULT = default
            tempfile.tempdir = tf_default
            root = mc.scratch_root()
            d = mc.scratch_dir("vcc-mutation-root-test-")
            made = os.path.isdir(d)
            mc.remove_scratch(d)
            return root, os.path.dirname(d), made and not os.path.exists(d)
        try:
            cases = [("unset", {}, disk, (disk, disk, True)),
                     ("all empty", {"TMPDIR": "", "TEMP": "", "TMP": ""}, disk, (disk, disk, True)),
                     ("unset, the default missing", {}, os.path.join(work, "none"), (None, tf_default, True)),
                     ("unset, the default a regular file", {}, plain, (None, tf_default, True)),
                     ("TMPDIR empty, TEMP set", {"TMPDIR": "", "TEMP": given}, disk, (None, tf_default, True))]
            # The live permission cases, where this process's credentials honour
            # the mode bits (CAP_DAC_OVERRIDE, root or not, bypasses them).
            if not os.access(ro, os.W_OK):
                cases += [("unset, the default not writable", {}, ro, (None, tf_default, True))]
            if not os.access(unsearchable, os.X_OK):
                cases += [("unset, the default not searchable", {}, unsearchable, (None, tf_default, True))]
            # tempfile's own choice (its cache, here) decides, not the variable's value.
            cases += [(v + " set", {v: given}, disk, (None, tf_default, True)) for v in ("TMPDIR", "TEMP", "TMP")]
            bad = [label for label, env, default, want in cases if lands(env, default) != want]
            # The access asked for, whatever the credentials: write and search,
            # by effective ids where the platform can.
            asked_acc, saved_access = [], mc.os.access

            def stub_access(path, mode, **kw):
                asked_acc.append((path, mode, kw))
                return True
            mc.os.access = stub_access
            try:
                mc.SCRATCH_DEFAULT = disk
                for v in ("TMPDIR", "TEMP", "TMP"):
                    os.environ.pop(v, None)
                mc.scratch_root()  # a platform without effective-id checks
                os.supports_effective_ids.add(stub_access)
                try:
                    mc.scratch_root()  # one with them
                finally:
                    os.supports_effective_ids.discard(stub_access)
            finally:
                mc.os.access = saved_access
            if asked_acc != [(disk, os.W_OK | os.X_OK, {"effective_ids": False}),
                             (disk, os.W_OK | os.X_OK, {"effective_ids": True})]:
                bad.append(f"the access asked: {asked_acc}")
            # A relative mkdtemp result (TMPDIR=. on Python 3.11): absolute,
            # usable from another directory, and removed.
            saved_cwd = os.getcwd()
            os.chdir(work)
            try:
                mc.SCRATCH_DEFAULT = "disk"
                d = mc.scratch_dir("vcc-mutation-rel-test-")
            finally:
                os.chdir(saved_cwd)
            ok_rel = os.path.isabs(d) and os.path.dirname(d) == os.path.join(work, "disk") and os.path.isdir(d)
            mc.remove_scratch(d)
            if not (ok_rel and not os.path.exists(d)):
                bad.append(f"a relative scratch root gave {d}")
        finally:
            os.chmod(ro, 0o755)
            os.chmod(unsearchable, 0o755)
            for v in ("TMPDIR", "TEMP", "TMP"):
                os.environ.pop(v, None)
            os.environ.update(saved_env)
            tempfile.tempdir, mc.SCRATCH_DEFAULT = saved_td, saved_def
        check("scratch_dir: with none of TMPDIR, TEMP and TMP non-empty, scratch goes to SCRATCH_DEFAULT (/var/tmp) "
              "if that is a writable and searchable directory, otherwise to tempfile's choice; with any of them non-empty, to "
              "tempfile's choice"
              + (": wrong for " + ", ".join(bad) if bad else ""), not bad and mc.SCRATCH_DEFAULT == "/var/tmp")
        # Every process the checker starts is given TMPDIR by child_env.
        # Statically (launches), over a closed world: mutation_check.py may
        # import only the modules of IMPORTS, each by its own name (none of
        # them starts a process but subprocess and os), and from-import only
        # FROM_IMPORTS; a new import fails this check by design until it is
        # reviewed and added here. Each subprocess launch must be a call
        # `subprocess.NAME(..., env=child_env(...))` (getoutput and
        # getstatusoutput take no env: refused); os's exec, spawn, fork,
        # system and popen families, the module itself bound or passed on
        # (getattr(os, ...)), and dynamic code (__import__, __builtins__,
        # eval, exec, compile) are refused. Planted controls check both
        # verdicts. Dynamically, what run's child sees with the run's
        # directory injected into _CHILD_TMP, and child_env's choice with
        # none.
        import ast
        IMPORTS = {"atexit", "contextlib", "fcntl", "json", "os", "re", "shutil", "signal", "stat", "subprocess", "sys",
                   "tempfile", "threading", "time", "tomllib"}
        FROM_IMPORTS = {("concurrent.futures", "ThreadPoolExecutor")}
        SUB = {"Popen", "run", "call", "check_call", "check_output"}
        OS = {"system", "popen", "fork", "forkpty", "posix_spawn", "posix_spawnp", "startfile"}
        DYNAMIC = {"__import__", "__builtins__", "eval", "exec", "compile"}

        def launches(src):
            """(routed, refused): line numbers of SRC's child_env-routed
            subprocess launches, and of everything the guard refuses."""
            tree = ast.parse(src)
            parent = {id(c): n for n in ast.walk(tree) for c in ast.iter_child_nodes(n)}
            routed, refused = [], []
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    if any(a.name not in IMPORTS or a.asname for a in node.names):
                        refused.append(node.lineno)
                elif isinstance(node, ast.ImportFrom):
                    if any((node.module, a.name) not in FROM_IMPORTS or a.asname for a in node.names) or node.level:
                        refused.append(node.lineno)
                elif isinstance(node, ast.Name) and node.id in DYNAMIC:
                    refused.append(node.lineno)
                elif isinstance(node, ast.Name) and node.id in ("subprocess", "os") and not (
                        isinstance(parent.get(id(node)), ast.Attribute) and parent[id(node)].value is node):
                    refused.append(node.lineno)  # the module itself, passed on or bound (getattr(os, ...))
                elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
                    recv = node.value.id
                    if recv == "subprocess" and node.attr in SUB:
                        up = parent.get(id(node))
                        env = [k.value for k in up.keywords if k.arg == "env"] if isinstance(up, ast.Call) and up.func is node else []
                        ok = env and isinstance(env[0], ast.Call) and isinstance(env[0].func, ast.Name) and env[0].func.id == "child_env"
                        (routed if ok else refused).append(node.lineno)
                    elif (recv == "subprocess" and node.attr in ("getoutput", "getstatusoutput")) or (
                            recv == "os" and (node.attr in OS or node.attr.startswith(("exec", "spawn")))):
                        refused.append(node.lineno)
            return routed, refused
        with open(os.path.join(ROOT, "scripts", "mutation_check.py"), encoding="utf-8") as fh:
            routed, refused = launches(fh.read())
        bad_ctl = {  # each control: its source, and exactly the lines the guard must refuse
            "a launch function imported under another name": ("from subprocess import run as rp\nrp(['x'])\n", [1]),
            "the module under another name": ("import subprocess as sp\nsp.run(['x'])\n", [1]),
            "an allowed module under another name": ("import os as o\n", [1]),
            "an allowed from-import under another name": ("from concurrent.futures import ThreadPoolExecutor as T\n", [1]),
            "a launch function bound to a name": ("spawn = subprocess.run\nspawn(['x'], env=child_env())\n", [1]),
            "a launch without child_env": ("subprocess.run(['x'], env=dict(os.environ))\n", [1]),
            "a launch with child_env's result changed": ("subprocess.Popen(['x'], env=env)\n", [1]),
            "getoutput, which takes no env": ("subprocess.getoutput('x', env=child_env())\n", [1]),
            "asyncio": ("import asyncio\n", [1]),
            "multiprocessing": ("import multiprocessing\nmultiprocessing.Process(target=f).start()\n", [1]),
            "a process pool": ("from concurrent.futures import ProcessPoolExecutor\nProcessPoolExecutor().submit(f)\n", [1]),
            "posix": ("import posix\nposix.posix_spawn('x', [], {})\n", [1]),
            "platform (it runs file and uname)": ("import platform\nplatform.architecture()\n", [1]),
            "os.system": ("os.system('x')\n", [1]),
            "os.execv": ("os.execv('x', [])\n", [1]),
            "os.popen": ("os.popen('x')\n", [1]),
            "an os launch imported": ("from os import posix_spawn\n", [1]),
            "getattr on the module": ("getattr(subprocess, 'run')(['x'])\n", [1]),
            "a dynamic import": ("__import__('subprocess').run(['x'])\n", [1]),
            "a dynamic import from builtins": ("from builtins import __import__ as imp\nimp('subprocess')\n", [1]),
            "eval": ("eval('1')\n", [1]),
        }
        ok_ctl = "import subprocess\nimport os\nimport tempfile\nfrom concurrent.futures import ThreadPoolExecutor\n" \
                 "subprocess.run(['x'], env=child_env(None))\nsubprocess.Popen(['x'], env=child_env(e, d))\n" \
                 "x = subprocess.PIPE\nos.path.join('a')\nos.environ.get('TMPDIR')\n"
        missed = [k for k, (src, want) in bad_ctl.items() if sorted(set(launches(src)[1])) != want]
        ok_r, ok_x = launches(ok_ctl)
        check("child_env: every subprocess launch of mutation_check.py passes env=child_env(...), and nothing else "
              "starts a process" + (f": lines {refused}" if refused else "")
              + (f"; the guard misses {', '.join(missed)}" if missed else "")
              + (f"; the guard refuses the allowed control's lines {ok_x}" if ok_x else ""),
              routed and not refused and not missed and len(ok_r) == 2 and not ok_x)
        saved_env = {v: os.environ.pop(v) for v in ("TMPDIR", "TEMP", "TMP") if v in os.environ}
        saved_td, saved_def, saved_ct = tempfile.tempdir, mc.SCRATCH_DEFAULT, list(mc._CHILD_TMP)
        own = os.path.join(work, "child-tmp")
        os.makedirs(own, exist_ok=True)
        try:
            mc.SCRATCH_DEFAULT, tempfile.tempdir = disk, tf_default
            mc._CHILD_TMP.clear()
            before = mc.child_env()["TMPDIR"]
            seen0 = saved_run(["sh", "-c", 'printf %s "$TMPDIR"'], work)  # run's own fallback, before registration
            mc._CHILD_TMP.append(own)
            seen = saved_run(["sh", "-c", 'printf %s "$TMPDIR"'], work)
            gv = saved_run(["sh", "-c", 'printf %s "$TMPDIR"'], work, tmpdir=given)
            mc._CHILD_TMP.clear()
            os.environ["TMPDIR"] = given
            tempfile.tempdir = None  # tempfile caches its choice
            caller = mc.child_env()["TMPDIR"]
            seen1 = saved_run(["sh", "-c", 'printf %s "$TMPDIR"'], work)
            tempfile.tempdir = "."  # tempfile's choice relative (TMPDIR=. on 3.11): absolute for a child elsewhere
            rel = mc.child_env()["TMPDIR"]
        finally:
            for v in ("TMPDIR", "TEMP", "TMP"):
                os.environ.pop(v, None)
            os.environ.update(saved_env)
            tempfile.tempdir, mc.SCRATCH_DEFAULT = saved_td, saved_def
            mc._CHILD_TMP[:] = saved_ct
        check("child_env: a child's TMPDIR is SCRATCH_DEFAULT before main's directory for it exists, that directory after, "
              "run's tmpdir when given, and the caller's TMPDIR's choice when set, made absolute",
              (before, seen0, seen, gv, caller, seen1) == (disk, (0, disk), (0, own), (0, given), given, (0, given))
              and rel == os.path.join(os.getcwd(), "."))  # made absolute, its components kept
        per = {"A": {"modules": {"A": rec(["I"]), "I": rec([]), "N": rec([])}},
               "B": {"modules": {"B": rec(["I"]), "I": rec([])}}}
        asked = []

        def per_test(cmd, cwd, tmpdir=None):
            asked.append(cmd[7:])
            with open(cmd[6], "w", encoding="utf-8") as fh:
                json.dump(per[cmd[7]], fh)
            return 0, ""
        mc.run = per_test
        r = mc.env_reports(envt, ["B", "A", "A"])
        check("env_reports: one report per test module (r10's P2-3: two tests may declare the same name), kept apart",
              sorted(asked) == [["A"], ["B"]] and sorted(r) == ["A", "B"] and sorted(r["A"]) == ["A", "I", "N"]
              and sorted(r["B"]) == ["B", "I"])
        per["B"]["modules"]["I"] = rec(["N"])
        per["B"]["modules"]["N"] = rec([])
        r = mc.env_reports(envt, ["A", "B"])
        check("env_reports: a module reported differently for two tests is kept in each (r12's P2-3)",
              r["A"]["I"] == rec([]) and r["B"]["I"] == rec(["N"]))
        live, peak, lock, two = [0], [0], threading.Lock(), threading.Event()

        def slow(cmd, cwd, tmpdir=None):
            with lock:
                live[0] += 1
                peak[0] = max(peak[0], live[0])
                if live[0] >= 2:
                    two.set()
            two.wait(10)  # the first holds its slot until a second runs beside it
            _time.sleep(0.02)
            with lock:
                live[0] -= 1
            return fake_ok(cmd, cwd, tmpdir)
        mc.run = slow
        with mc.ThreadPoolExecutor(max_workers=10) as ex:
            futs = [ex.submit(mc.env_report, envt, ["X"]) for _ in range(10)]
        res = []
        for f in futs:
            try:
                res.append(f.result())
            except Exception as e:  # a worker's failure fails the check
                res.append(e)
        check(f"env_report: at most 4 run at once, whatever -j is, and all ten report (peak {peak[0]}; r20's P3)",
              two.is_set() and 1 < peak[0] <= 4 and all(isinstance(x, dict) for x in res))
    finally:
        mc.run = saved_run

    # eval_errors: code evaluated while a file is built (`#eval`,
    # `run_cmd`, ...) only where EVAL_EXEMPT lists it.
    evt = os.path.join(work, "evt")
    os.makedirs(evt, exist_ok=True)
    with open(os.path.join(evt, "E.lean"), "w", encoding="utf-8") as fh:
        fh.write("def a := 1\n#eval a\nrun_cmd pure ()\n-- run_meta in a comment counts too\n")
    saved_ex = mc.EVAL_EXEMPT
    try:
        mc.EVAL_EXEMPT = {("E.lean", "#eval a"): "prints", ("E.lean", "#eval b"): "gone"}
        e = mc.eval_errors(evt, ["E.lean", ".lake/packages/P/Q.lean", "notes.md"])
        check("eval_errors: an unlisted `run_cmd`, and `run_meta` even in a comment (raw substrings), are refused, "
              "a listed `#eval` is not, and a listing matching no line is reported",
              len(e) == 3 and e[0].startswith("E.lean:3 evaluates code") and e[1].startswith("E.lean:4 evaluates code")
              and e[2].startswith("EVAL_EXEMPT lists E.lean ('#eval b'), which holds no such line"))
    finally:
        mc.EVAL_EXEMPT = saved_ex
    # Each word on its own, unlisted (r25's P2-4), and an unlisted `#eval`
    #     beside a listed one.
    with open(os.path.join(evt, "W.lean"), "w", encoding="utf-8") as fh:
        fh.write("def a := 1\nrun_cmd pure ()\nrun_elab pure ()\nrun_meta pure ()\n#eval a\n#eval a + 1\n")
    mc.EVAL_EXEMPT = {("W.lean", "#eval a"): "prints"}
    try:
        e = mc.eval_errors(evt, ["W.lean"])
    finally:
        mc.EVAL_EXEMPT = saved_ex
    check("eval_errors: each of run_cmd, run_elab, run_meta and an unlisted #eval is refused on its own line, the "
          "listed #eval is not (r25's P2-4)",
          [x.split(" ")[0] for x in e] == ["W.lean:2", "W.lean:3", "W.lean:4", "W.lean:6"])
    # An entry is keyed by the line's exact text, not its number: the line
    #     still matches after lines are added above it; a deleted line, or
    #     one whose text changed (a suffix, an indent), matches nothing; a
    #     second copy of it makes the entry match twice, and neither copy
    #     is exempt.
    mc.EVAL_EXEMPT = {("M.lean", "#eval a"): "prints"}
    try:
        with open(os.path.join(evt, "M.lean"), "w", encoding="utf-8") as fh:
            fh.write("def a := 1\n#eval a\n")
        e_at = mc.eval_errors(evt, ["M.lean"])
        with open(os.path.join(evt, "M.lean"), "w", encoding="utf-8") as fh:
            fh.write("def a := 1\n\n-- added\ndef b := 2\n\n#eval a\n")
        e_moved = mc.eval_errors(evt, ["M.lean"])
        with open(os.path.join(evt, "M.lean"), "w", encoding="utf-8") as fh:
            fh.write("def a := 1\n")
        e_gone = mc.eval_errors(evt, ["M.lean"])
        with open(os.path.join(evt, "M.lean"), "w", encoding="utf-8") as fh:
            fh.write("def a := 1\n#eval a -- now\n  #eval a\n")
        e_changed = mc.eval_errors(evt, ["M.lean"])
        with open(os.path.join(evt, "M.lean"), "w", encoding="utf-8") as fh:
            fh.write("def a := 1\n#eval a\ndef b := 2\n#eval a\n")
        e_dup = mc.eval_errors(evt, ["M.lean"])
    finally:
        mc.EVAL_EXEMPT = saved_ex
    check("eval_errors: a listed line still matches after lines are added above it (no line number to bump)",
          e_at == [] and e_moved == [])
    check("eval_errors: a listed line that is deleted is reported (the entry matches nothing)",
          e_gone == ["EVAL_EXEMPT lists M.lean ('#eval a'), which holds no such line"])
    check("eval_errors: a listed line whose text changed (a suffix, an indent) is refused, and the entry reported",
          [x.split(" ")[0] for x in e_changed] == ["M.lean:2", "M.lean:3", "EVAL_EXEMPT"]
          and e_changed[2].endswith("which holds no such line"))
    check("eval_errors: a listed line that appears twice in its file is reported, naming both lines",
          len(e_dup) == 1 and e_dup[0].startswith("EVAL_EXEMPT lists M.lean ('#eval a'), which matches 2 lines")
          and "M.lean:2, M.lean:4" in e_dup[0])
    with open(os.path.join(evt, "Bad.lean"), "wb") as fh:
        fh.write(b"def x := 1 -- \xff\n")
    mc.EVAL_EXEMPT = {}
    try:
        e = mc.eval_errors(evt, ["Bad.lean", "Gone.lean"])
    finally:
        mc.EVAL_EXEMPT = saved_ex
    check("eval_errors: a file that is not UTF-8, or no longer there, is reported, not raised (r11's P2-4)",
          len(e) == 2 and e[0].startswith("Bad.lean cannot be read") and e[1].startswith("Gone.lean cannot be read"))

    # check(): a KILLED mutant is rechecked (env_recheck), and counts only
    # if that passes; another result is not rechecked.
    ckw = os.path.join(work, "ckw")
    os.makedirs(os.path.join(ckw, "base", "T"), exist_ok=True)
    with open(os.path.join(ckw, "base", "T", "F.lean"), "w", encoding="utf-8") as fh:
        fh.write("def f := 1\n")
    saved_ck = (mc.run, mc.env_recheck)
    try:
        for label, out, recheck, want in [
                ("KILLED, the recheck passing", "error: T/H.lean:1:5: x\n", None, "KILLED"),
                ("KILLED, the recheck finding a change", "error: T/H.lean:1:5: x\n", ("ENVCHANGED", "T.F"), "ENVCHANGED"),
                ("ELSEWHERE, not rechecked", "error: T/G.lean:1:5: x\n", ("ENVCHANGED", "T.F"), "ELSEWHERE")]:
            rechecked = []
            mc.run = lambda cmd, cwd, tmpdir=None, out=out: (1, out)
            seen_ck = []

            def fake_recheck(scratch, m, mods, r=recheck):
                # the mutant's own copy, with its hunk applied (r25's P2-1)
                try:
                    with open(os.path.join(scratch, "T", "F.lean"), encoding="utf-8") as fh:
                        text = fh.read()
                except OSError:
                    text = None
                seen_ck.append((os.path.realpath(scratch) != os.path.realpath(os.path.join(ckw, "base")),
                                text, m["id"]))
                rechecked.append(mods)
                return r
            mc.env_recheck = fake_recheck
            r = mc.check(os.path.join(ckw, "base"), ckw, dict(id="c", file="T/F.lean", hunks=[("f := 1", "f := 2")],
                                                              test=("T/H.lean", "t")), False, False,
                         ((1, 0), (2, 0)), {"rep": 1})
            check(f"check: {label}: {want}", r[1] == want and rechecked == ([{"rep": 1}] if want != "ELSEWHERE" else []))
            if want != "ELSEWHERE":
                check(f"check: {label}: the recheck reads the mutant's copy, not the baseline (r25's P2-1)",
                      seen_ck == [(True, "def f := 2\n", "c")])
    finally:
        mc.run, mc.env_recheck = saved_ck

    # apply changes no byte outside its hunks (no newline translation), and
    # refuses a file holding a CR, unchanged; hunk_errors refuses it too.
    crf = os.path.join(work, "cr.lean")
    raw = b'def q : String := "a\xe2\x9f\xa8"\ndef n : Nat := 0\ndef z := 1\n'
    with open(crf, "wb") as f:
        f.write(raw)
    applied = mc.apply(crf, [("Nat := 0", "Nat := 1")])
    with open(crf, "rb") as f:
        got = f.read()
    check("apply: the bytes outside the hunk are unchanged",
          applied is None and got == raw.replace(b"Nat := 0", b"Nat := 1"))
    for label, raw in [("a lone CR", b'def q : String := "a\rb"\ndef n : Nat := 0\n'),
                       ("CRLF line ends", b"def q := 1\r\ndef n : Nat := 0\r\n")]:
        with open(crf, "wb") as f:
            f.write(raw)
        applied = mc.apply(crf, [("Nat := 0", "Nat := 1")])
        with open(crf, "rb") as f:
            got = f.read()
        e = mc.hunk_errors(work, [dict(id="c", file="cr.lean", hunks=[("Nat := 0", "Nat := 1")])])
        check(f"apply, hunk_errors: a file holding {label} is refused, unchanged",
              applied is not None and applied.startswith(crf + " holds a CR: hunks are written with LF")
              and got == raw and len(e) == 1 and e[0].startswith("c: cr.lean holds a CR: hunks are written with LF"))

    # classify: by position inside the half-open range; another file
    # never counts.
    m = dict(test=("T/X.lean", "t"))
    r = ((2, 4), (3, 10))
    for out, want, label in [
            ("error: T/X.lean:2:4: e\n", "KILLED", "an error at the range's start"),
            ("error: ./T/X.lean:3:9: e\n", "KILLED", "an error at the range's last column (a ./ path)"),
            ("error: T/X.lean:3:10: e\n", "ELSEWHERE", "an error at the range's end (excluded: a command there)"),
            ("error: T/X.lean:2:3: e\n", "ELSEWHERE", "an error before the start on its line"),
            ("error: T/X.lean:4:0: e\n", "ELSEWHERE", "an error on a later line"),
            ("error: T/Y.lean:2:5: e\n", "ELSEWHERE", "an error at the same place in another file"),
            ("error: U/T/X.lean:2:5: e\n", "ELSEWHERE", "an error in another file with the same tail"),
            ("error: T/Y.lean:2:5: e\nerror: T/X.lean:2:5: e\n", "KILLED",
             "errors in another file and inside the range"),
            ("warning: T/X.lean:2:5: w\n", "ELSEWHERE", "a warning inside the range")]:
        st, _ = mc.classify(r, m, 1, out)
        check(f"classify: {label} is {want}", st == want)
    st, _ = mc.classify(r, m, 0, "")
    check("classify: no error is SURVIVED", st == "SURVIVED")
    st, _ = mc.classify(r, m, 0, "warning: T/X.lean:2:5: w\n")
    check("classify: a warning in a build that passes is SURVIVED", st == "SURVIVED")

    # --- End to end: Lean writes the ileans (`lean -R ROOT -i`) of files
    #     holding the forms the line heuristic misread (#410, #417), and
    #     its messages' positions fall in the right ranges. Needs the
    #     pinned toolchain on PATH, no build (the fixtures import at most
    #     Lean itself).
    lenv = dict(os.environ, TMPDIR=work)  # lean leaves a file in TMPDIR per run
    with open(os.path.join(ROOT, "lean-toolchain"), encoding="utf-8") as f:
        pin = f.read().strip().rsplit(":v", 1)[-1]
    have_lean = shutil.which("lean") is not None
    ver = subprocess.run(["lean", "--version"], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
                         env=lenv).stdout if have_lean else ""
    have_lean = have_lean and f"version {pin}," in ver
    check(f"end to end: `lean` on PATH is lean-toolchain's {pin} (these tests run it, through elan, with no "
          f"build; without it they fail; found: {ver.strip() or 'no lean'})", have_lean)

    def lean_run(args, ok=True):
        """Run the pinned lean; if its status is not the expected one (OK:
        success), print the command and its output once."""
        if not have_lean:
            return subprocess.CompletedProcess(args, 127, "", "lean not on PATH")
        p = subprocess.run(["lean"] + args, cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace", env=lenv)
        if (p.returncode == 0) != ok:
            print(f"lean {' '.join(args)} exited {p.returncode}:\n{p.stdout}{p.stderr}")
        return p

    # --- End to end, scripts/mutation_env.lean on built fixtures (r9's
    #     P1-4): B registers a tactic whose elaborator reads A's markName,
    #     C a macro that only quotes, and D, the test, imports C.
    envl = os.path.join(work, "envlean")
    os.makedirs(os.path.join(envl, "out"))
    envsrc = {"A": 'def markName : String := "mark"\n',
              "B": 'import Lean\nimport A\nopen Lean Elab Tactic\nelab "mk" : tactic => do\n'
                   '  unless markName == "mark" do throwError "renamed"\n',
              "C": 'import Lean\nimport B\nmacro "q" : tactic => `(tactic| done)\ninitialize pure ()\n'
                   'syntax (name := chooseBodyK) "chooseBody" : doElem\nopen Lean Elab Do in\n'
                   '@[doElem_elab chooseBodyK] def chooseBodyImpl : DoElab := fun _ _ => do\n'
                   '  unless markName == "mark" do throwError "disabled"\n  throwError "unused"\n',
              "D": "import C\ntheorem t : True := by trivial\n"}
    eenv = dict(lenv, LEAN_PATH=os.path.join(envl, "out"))
    built = have_lean
    for n, text in envsrc.items():
        with open(os.path.join(envl, n + ".lean"), "w", encoding="utf-8") as fh:
            fh.write(text)
        if built:
            p = subprocess.run(["lean", "-R", envl, "-o", os.path.join(envl, "out", n + ".olean"),
                                os.path.join(envl, n + ".lean")], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace", env=eenv)
            built = p.returncode == 0
            if not built:
                print(p.stdout + p.stderr)
    erep = {}
    if built:
        p = subprocess.run(["lean", "--run", mc.ENV_SCRIPT, "test", os.path.join(envl, "r.json"), "D"], cwd=ROOT,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", env=eenv)
        if p.returncode == 0:
            with open(os.path.join(envl, "r.json"), encoding="utf-8") as fh:
                erep = json.load(fh)["modules"]
        else:
            print(p.stdout + p.stderr)
    b_roots = erep.get("B", {}).get("reach", {})
    check("mutation_env.lean: B's elaborator reaches A (the definition it reads); its parser only B",
          any(set(v["modules"]) == {"A", "B"} for v in b_roots.values())
          and b_roots.get("tacticMk", {}).get("modules") == ["B"])
    check("mutation_env.lean: B's entries are its kind, its parser with its first token, and its elaborator",
          erep.get("B", {}).get("entries", [None])[:2] == ["kind tacticMk", "parser tactic tacticMk true 1000 [mk]"]
          and len(erep["B"]["entries"]) == 3 and erep["B"]["entries"][2].startswith("tactic tacticMk "))
    c_reach = {k: sorted(v["modules"]) for k, v in erep.get("C", {}).get("reach", {}).items()}
    check("mutation_env.lean: C's doElem elaborator reaches A (r10's P2-4), its quoting macro, syntax and "
          "initializer C only; A and D add nothing",
          len(c_reach) == 5 and c_reach.get("chooseBodyImpl") == ["A", "C"]
          and all(v == ["C"] for k, v in c_reach.items() if k != "chooseBodyImpl")
          and "doElem_elab chooseBodyK chooseBodyImpl" in erep["C"]["entries"]
          and any(e.startswith("init ") for e in erep["C"]["entries"])
          and {k: v for k, v in erep["A"].items() if k != "import_flags"}
          == dict(imports=["Init", "Init"], entries=[], syntax_constants=[], parsers=[], commands=[], roots=[],
                  reach={})
          and erep["D"]["entries"] == [] and erep["D"]["reach"] == {})
    ea = mc.env_errors(envl, {"D": erep}, [dict(id="a", file="A.lean", hunks=[], test=("D.lean", "t")),
                                    dict(id="c", file="C.lean", hunks=[], test=("D.lean", "t"))]) if erep else None
    check("mutation_env.lean, env_errors: a mutation of A (r9's P1-4) is refused for B's elaborator, one of C for "
          "its own macro",
          ea is not None and len(ea) == 2 and ea[0].startswith("a: _aux_B___elabRules_tacticMk_1, a parser, macro, "
                                                               "elaborator or initializer of B, can run code of A")
          and ea[1].startswith("c: ") and "of C, can run code of C" in ea[1])

    # --- End to end, a real recheck (r10's P1-1 in a module between):
    #     P's parser is chosen by a tactic reading G's `tok`, so its value
    #     names nothing of G (the baseline refuses it all the same, as
    #     compiled parser code: r12's P1-1); the
    #     mutant's P (tok false) has another parser, with the same entries
    #     (another precedence), which only the hash shows: the recheck sees
    #     it (ENVCHANGED), while a rebuild of the unchanged G gives the
    #     baseline's records (env_recheck, called directly, finds no
    #     difference; setup refuses this test, so no mutant of it runs).
    env2 = os.path.join(work, "envlean2")
    src2 = {"P": "import Lean\nimport G\nopen Lean Parser\n@[term_parser] def pivotSuffix : TrailingParser := by\n"
                 "  first\n  | (guard_expr G.tok =~ true; exact trailingNode `pivotSuffix 100 100 (symbol \"pivot\"))\n"
                 "  | exact trailingNode `pivotSuffix 100 90 (symbol \"pivot\")\n",
            "T": "import P\ntheorem t : True := trivial\n"}
    built2 = have_lean
    for out, tok in (("b1", "true"), ("b2", "true"), ("mut", "false")):
        os.makedirs(os.path.join(env2, out), exist_ok=True)
        for n, text in [("G", f"def G.tok : Bool := {tok}\n")] + list(src2.items()):
            with open(os.path.join(env2, n + ".lean"), "w", encoding="utf-8") as fh:
                fh.write(text)
            if built2:
                p = subprocess.run(["lean", "-R", env2, "-o", os.path.join(env2, out, n + ".olean"),
                                    os.path.join(env2, n + ".lean")], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
                                   env=dict(lenv, LEAN_PATH=os.path.join(env2, out)))
                built2 = p.returncode == 0
                if not built2:
                    print(p.stdout + p.stderr)
    with open(os.path.join(env2, "G.lean"), "w", encoding="utf-8") as fh:
        fh.write("def G.tok : Bool := true\n")
    lp = {}
    saved_run2 = mc.run

    def lean_env(cmd, cwd, tmpdir=None):  # `lake env lean --run SCRIPT OUT M...` on the fixture's build lp["dir"]
        p = subprocess.run(["lean", "--run", os.path.join(ROOT, mc.ENV_SCRIPT)] + cmd[5:], cwd=ROOT,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", env=dict(lenv, LEAN_PATH=os.path.join(env2, lp["dir"])))
        return p.returncode, p.stdout + p.stderr
    gm = dict(id="g", file="G.lean", hunks=[], test=("T.lean", "t"))
    res2 = None
    if built2:
        try:
            mc.run = lean_env
            lp["dir"] = "b1"
            base2 = mc.env_reports(env2, ["T"])
            res2 = [mc.env_errors(env2, base2, [gm])]
            for d in ("b2", "mut"):
                lp["dir"] = d
                res2.append(mc.env_recheck(env2, gm, base2))
        except mc.EnvError as e:
            print(e)
        finally:
            mc.run = saved_run2
    check("end to end: a compiled parser in the test's closure is refused on the baseline (r12's P1-1); "
          "env_recheck, called directly, finds no difference in a rebuild of the same sources, and ENVCHANGED for "
          "the mutant's other parser (same entries, another value)",
          res2 is not None and len(res2[0]) == 1 and "pivotSuffix, compiled parser code of P" in res2[0][0]
          and res2[1] is None and res2[2] is not None and res2[2][0] == "ENVCHANGED"
          and res2[2][1].startswith("the records of P (reach) differ"))  # only the hash: r24's P3
    # The import flags (what an importer that is itself a `module` file
    #     receives; a plain file sees the whole closure whatever they
    #     say): `public import K` and `import K` in a `module`
    #     file differ in the report (r10's P1-2: the private one hides K's
    #     syntax from M's importers).
    env3 = os.path.join(work, "envlean3")
    flags3 = []
    for out, head in (("pub", "public import K"), ("priv", "import K"), ("all", "import all K"),
                      ("meta", "meta import K")):
        os.makedirs(os.path.join(env3, out), exist_ok=True)
        for n, text in (("K", "module\npublic def k : Nat := 1\n"), ("M", f"module\n{head}\n")):
            with open(os.path.join(env3, n + ".lean"), "w", encoding="utf-8") as fh:
                fh.write(text)
            if have_lean:
                subprocess.run(["lean", "-R", env3, "-o", os.path.join(env3, out, n + ".olean"),
                                os.path.join(env3, n + ".lean")], cwd=ROOT, capture_output=True,
                               env=dict(lenv, LEAN_PATH=os.path.join(env3, out)))
        if have_lean:
            subprocess.run(["lean", "--run", mc.ENV_SCRIPT, "imports", os.path.join(env3, out + ".json"), "M"], cwd=ROOT,
                           capture_output=True, env=dict(lenv, LEAN_PATH=os.path.join(env3, out)))
        try:
            with open(os.path.join(env3, out + ".json"), encoding="utf-8") as fh:
                flags3.append([f for f in json.load(fh)["modules"]["M"]["import_flags"] if f.startswith("K ")])
        except (OSError, ValueError, KeyError):
            flags3.append(None)
    check("mutation_env.lean: an import's flags are recorded (`public import K` exported, `import K` not, "
          "`import all K` all, `meta import K` meta: r23's P2s)",
          flags3 == [["K exported=true all=false meta=false"], ["K exported=false all=false meta=false"],
                     ["K exported=false all=true meta=false"], ["K exported=false all=false meta=true"]])
    # A test module that is a `module` file is refused (r11's P1-1 and
    #     P2-1): Lean elaborates T over what A and B export, so K, behind
    #     A's private import, is hidden and T builds; importing T's closure
    #     whole, as for a file that is not a module, would clash K's name
    #     with B's.
    env4 = os.path.join(work, "envlean4")
    os.makedirs(os.path.join(env4, "out"))
    built4 = have_lean
    for n, text in (("K", "module\npublic def fixturePrivateFlag : Nat := 0\n"), ("A", "module\nimport K\n"),
                    ("B", "module\npublic def fixturePrivateFlag : Bool := true\n"),
                    ("T", "module\nimport A\nimport B\ntheorem t : fixturePrivateFlag = fixturePrivateFlag := rfl\n")):
        with open(os.path.join(env4, n + ".lean"), "w", encoding="utf-8") as fh:
            fh.write(text)
        if built4:
            p = subprocess.run(["lean", "-R", env4, "-o", os.path.join(env4, "out", n + ".olean"),
                                os.path.join(env4, n + ".lean")], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
                               env=dict(lenv, LEAN_PATH=os.path.join(env4, "out")))
            built4 = p.returncode == 0
            if not built4:
                print(p.stdout + p.stderr)
    p4 = subprocess.run(["lean", "--run", mc.ENV_SCRIPT, "test", os.path.join(env4, "r.json"), "T"], cwd=ROOT,
                        capture_output=True, text=True, encoding="utf-8", errors="replace", env=dict(lenv, LEAN_PATH=os.path.join(env4, "out"))) \
        if built4 else None
    check("mutation_env.lean: a test module that is a `module` file is refused, before its closure is imported "
          "(r11's P1-1, P2-1)", p4 is not None and p4.returncode != 0 and "is a `module` file" in p4.stderr + p4.stdout
          and "already contains" not in p4.stderr + p4.stdout and not os.path.exists(os.path.join(env4, "r.json")))

    # Two test modules declaring `t` with different types (r11's P2-2):
    #     Lake builds them apart, and env_reports reports them apart, while
    #     one environment importing both is refused.
    env5 = os.path.join(work, "envlean5")
    os.makedirs(os.path.join(env5, "out"))
    built5 = have_lean
    for n, text in (("T1", "theorem t : True := trivial\n"), ("T2", "theorem t : (0 : Nat) = 0 := rfl\n")):
        with open(os.path.join(env5, n + ".lean"), "w", encoding="utf-8") as fh:
            fh.write(text)
        if built5:
            p = subprocess.run(["lean", "-R", env5, "-o", os.path.join(env5, "out", n + ".olean"),
                                os.path.join(env5, n + ".lean")], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace", env=lenv)
            built5 = p.returncode == 0
            if not built5:
                print(p.stdout + p.stderr)

    def lean_env5(cmd, cwd, tmpdir=None):
        p = subprocess.run(["lean", "--run", os.path.join(ROOT, mc.ENV_SCRIPT)] + cmd[5:], cwd=ROOT,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", env=dict(lenv, LEAN_PATH=os.path.join(env5, "out")))
        return p.returncode, p.stdout + p.stderr
    saved_run5, apart5, together5 = mc.run, None, None
    if built5:
        mc.run = lean_env5
        try:
            apart5 = mc.env_reports(env5, ["T1", "T2"])
        except mc.EnvError as e:
            apart5 = str(e)
        try:
            mc.env_report(env5, ["T1", "T2"])
            together5 = "accepted"
        except mc.EnvError as e:
            together5 = str(e)
        mc.run = saved_run5
    check("env_reports: two test modules declaring `t` with different types are reported apart (r11's P2-2), "
          "one report of both is refused", isinstance(apart5, dict) and sorted(apart5) == ["T1", "T2"]
          and "T1" in apart5["T1"] and "T2" in apart5["T2"]
          and together5 not in (None, "accepted"))

    # Commands added or expanded by a test's closure (r18's P1-1, r19's
    #     P2-4): a command macro whose syntax starts with `theorem ` (H6),
    #     a `macro_rules` for Lean's built-in `#check` (H6c) and a command
    #     elaborator (H6d) are refused; a `macro_rules` for the built-in
    #     term `show ... from` and a scoped tactic macro in a namespace
    #     whose name holds a space (H6b) are not.
    env6 = os.path.join(work, "envlean6")
    os.makedirs(os.path.join(env6, "out"))
    m6 = "def okFlag : Bool := true\n"
    srcs6 = [("H6", "import Lean\nopen Lean\n"
                    "macro \"theorem \" a:ident \" paired_with \" b:ident \" provided \" p:term:max flag:term:max "
                    ": command => do\n"
                    "  let d1 ← `(command| theorem $a : True := $p)\n"
                    "  let d2 ← `(command| theorem $b : $flag = true := by rfl)\n"
                    "  return ⟨mkNullNode #[d1.raw, d2.raw]⟩\n"),
             ("H6b", "import Lean\nmacro_rules | `(show True from $p) => `($p)\n"
                     "namespace «grammar tools»\nscoped macro \"step_t\" : tactic => `(tactic| trivial)\n"
                     "end «grammar tools»\n"),
             ("H6c", "import Lean\nmacro_rules | `(#check $e) => `(#check ($e))\n"),
             ("H6f", "import Lean\nopen Lean Elab Command\nelab_rules : command | `(#check $_e) => pure ()\n"),
             ("H6g", "import Lean\nopen Lean Parser\ndef leadP : Parser := ident\n"),
             ("H6h", "import Lean\nsyntax (name := probeCommand) \"#probe_command\" : command\n"),
             ("H6e", "import Lean\nmacro_rules | `(424242) => `(0)\nmacro_rules | `(b\"x\") => `(ByteArray.empty)\n"
                     "local syntax (name := fixtureZeroTerm) \"fixtureZero\" : term\n"
                     "macro_rules | `(fixtureZero) => `(0)\ndef helperZero : Nat := fixtureZero\n"),
             ("H6d", "import Lean\nopen Lean Elab Command\nelab \"noop_cmd\" : command => pure ()\n"),
             ("M6", m6),
             ("T6", "import H6\nimport M6\ntheorem named paired_with other provided True.intro okFlag\n"),
             ("T6b", "import H6b\nimport M6\ntheorem named : True := show True from trivial\n"),
             ("T6c", "import H6c\nimport M6\ntheorem named : True := trivial\n"),
             ("T6d", "import H6d\nimport M6\ntheorem named : True := trivial\n"),
             ("T6e", "import H6e\nimport M6\ntheorem named : okFlag = true := rfl\n"),
             ("T6f", "import H6f\nimport M6\ntheorem named : True := trivial\n"),
             ("T6g", "import H6g\nimport M6\ntheorem named : True := trivial\n"),
             ("T6h", "import H6h\nimport M6\ntheorem named : True := trivial\n")]

    def build6(srcs):
        for n, text in srcs:
            with open(os.path.join(env6, n + ".lean"), "w", encoding="utf-8") as fh:
                fh.write(text)
            p = subprocess.run(["lean", "-R", env6, "-o", os.path.join(env6, "out", n + ".olean"),
                                os.path.join(env6, n + ".lean")], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
                               env=dict(lenv, LEAN_PATH=os.path.join(env6, "out")))
            if p.returncode != 0:
                print(p.stdout + p.stderr)
                return False
        return True
    built6 = have_lean and build6(srcs6)

    def lean_env6(cmd, cwd, tmpdir=None):
        p = subprocess.run(["lean", "--run", os.path.join(ROOT, mc.ENV_SCRIPT)] + cmd[5:], cwd=ROOT,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", env=dict(lenv, LEAN_PATH=os.path.join(env6, "out")))
        return p.returncode, p.stdout + p.stderr
    errs6, reps6 = None, None
    if built6:
        saved_run6 = mc.run
        mc.run = lean_env6
        try:
            reps6 = mc.env_reports(env6, ["T6", "T6b", "T6c", "T6d", "T6e", "T6f", "T6g", "T6h"])
            errs6 = {t: mc.env_errors(env6, reps6, [dict(id="m6", file="M6.lean", hunks=[], test=(t + ".lean", "named"))])
                     for t in ("T6", "T6b", "T6c", "T6d", "T6e", "T6f", "T6g", "T6h")}
        except mc.EnvError as e:
            errs6 = str(e)
        finally:
            mc.run = saved_run6
    for t, what, want in [("T6", "H6, a command macro that starts with `theorem ` (r18's P1-1)", "adds or expands a command"),
                          ("T6b", "H6b, a `macro_rules` for the built-in term `show` and a scoped tactic macro in "
                                  "`«grammar tools»` (r19's P2-4, P3-8)", None),
                          ("T6c", "H6c, a `macro_rules` for the built-in `#check`",
                           "adds or expands a command (macro Lean.Parser.Command.check"),
                          ("T6d", "H6d, a command elaborator with its own command parser", "adds or expands a command"),
                          ("T6e", "H6e, `macro_rules` for a numeral (its node kind `num`; r21's P2), a byte string "
                                  "and a helper's `local syntax` (r22's P2s)", None),
                          ("T6f", "H6f, only a command elaborator, for the built-in `#check` (r23's P2)",
                           "adds or expands a command (command_elab Lean.Parser.Command.check"),
                          ("T6g", "H6g, a compiled leading `Parser` only (r23's P3)",
                           "leadP, compiled parser code of H6g"),
                          ("T6h", "H6h, a `command` parser only, no macro or elaborator (r25's P2-3)",
                           "adds or expands a command (parser command probeCommand")]:
        e = errs6.get(t) if isinstance(errs6, dict) else None
        check(f"env_errors: a test whose closure holds {what} is {'refused' if want else 'not refused'}",
              e is not None and ((len(e) == 1 and want in e[0]) if want else e == []))
    check("env_report: the leading compiled parser is a syntax constant and a parser of H6g (r23's P3)",
          isinstance(reps6, dict) and "leadP" in reps6["T6g"]["H6g"]["parsers"]
          and "leadP" in reps6["T6g"]["H6g"]["syntax_constants"])

    # A dynamic quotation in a named test's file (r18's P1-2, r19's P1-1
    #     to P1-3, r20's P1-1 to P1-3): what its parser's name resolves to
    #     can change with a declaration alone, so the file is refused.
    qdir = os.path.join(work, "quot")
    os.makedirs(qdir)
    for n, text in [("Plain", "theorem t : True := trivial -- a `(x) in a comment is a static quotation\n"),
                    ("Dyn", "open Lean\ndef q : MacroM Syntax := `(num| 1)\n"),
                    ("Spaced", "def q := 0\n/- `( Outer.wideName | x) -/\n"),
                    ("Cat", "open Lean\ndef q : MacroM Syntax := `(term| 1)\n"),
                    ("Cm1", "def q := 0\n-- `(/- note -/ num| 1)\n"),
                    ("Cm2", "def q := 0\n-- `(num /- note -/| 1)\n"),
                    ("Cm3", "def q := 0\n-- `(num --x\n| 1)\n"),
                    ("Esc", "def q := 0\n-- `(«foo bar»| 1)\n"),
                    ("Nest1", "def q := 0\n-- `(/- outer /- inner -/ tail -/ num| 1)\n"),
                    ("Nest2", "def q := 0\n-- `(num /- outer /- inner -/ tail -/| 1)\n"),
                    ("Neg", "def q := `(a - b) -- `(x) | y\n"),
                    ("Neg2", "def quoted := `( /- first -/ 0)\n\ndef helper : Nat → Nat :=\n  /- second -/\n"
                             "  fun | 0 => 0 | _ => 1\n"),
                    ("Cr", "def q := \"a\rb\"\n-- `(num| 1)\n")]:
        with open(os.path.join(qdir, n + ".lean"), "w", encoding="utf-8") as fh:
            fh.write(text)
    check("quotation_errors: a file with no dynamic quotation (a static one, `(x), aside) is not refused",
          mc.quotation_errors(qdir, "Plain.lean") == [])
    e = mc.quotation_errors(qdir, "Dyn.lean")
    check("quotation_errors: a dynamic quotation is refused, naming it and its line",
          len(e) == 1 and "holds a dynamic quotation (`(num|, line 2)" in e[0])
    check("quotation_errors: one in a comment, with spaces and a dotted name, is refused too",
          len(mc.quotation_errors(qdir, "Spaced.lean")) == 1)
    check("quotation_errors: a category's quotation is refused too", len(mc.quotation_errors(qdir, "Cat.lean")) == 1)
    for n in ("Cm1", "Cm2", "Cm3", "Esc", "Nest1", "Nest2"):
        check(f"quotation_errors: a quotation head with a comment or an escaped name ({n}) is refused (r21's P3)",
              len(mc.quotation_errors(qdir, n + ".lean")) == 1)
    check("quotation_errors: static quotations and a `|` later on the line are not refused",
          mc.quotation_errors(qdir, "Neg.lean") == [] and mc.quotation_errors(qdir, "Neg2.lean") == [])
    check("quotation_errors: the line after a lone CR is Lean's (r21's P3)",
          "line 2)" in "".join(mc.quotation_errors(qdir, "Cr.lean")))
    check("quotation_errors: a file that cannot be read is refused",
          "cannot be read" in "".join(mc.quotation_errors(qdir, "Missing.lean")))
    check("quotation_errors: no registered named test's file holds a dynamic quotation",
          [x for f in sorted({m["test"][0] for m in mc.MUTATIONS}) for x in mc.quotation_errors(ROOT, f)] == [])

    e2e = os.path.join(work, "e2e")
    os.makedirs(os.path.join(e2e, "T"))
    fixture = (
        "structure S where\n"                                   # 1  #410: fields, column-0 deriving
        "  x : Nat\n"
        "  y : Nat := 0\n"
        "deriving Repr, BEq\n"
        "structure S2 where\n"                                  # 5  #410: indented deriving, split
        "  x : Nat\n"
        "  deriving Repr,\n"
        "    BEq\n"
        "def f : Nat → Nat\n"                                   # 9  #410: indented termination_by
        "  | 0 => 0\n"
        "  | n + 1 => f n\n"
        "  termination_by n => n\n"
        "theorem t3 : True := trivial theorem t4 : True := trivial\n"  # 13 same-line commands
        "def s5 : String := \"a\n"                              # 14 the string variant of #410 item 2
        "\" theorem t6 : True := trivial\n"
        "def s7 : String := s!\"{'\"'}\" /- note\n"            # 16 #411 r21: '\"' in an interpolation
        "-/ theorem t8 : True := trivial\n"
        "theorem t9 («--help» : Nat) : True := trivial /- note\n"  # 18 `--` in «»
        "  -/ theorem t10 : True := trivial\n"
        "def r11 : String := r#\"x\"# theorem t12 : True := trivial\n"  # 20 a raw string
        "private theorem p13 : True := trivial\n"
        "namespace N\n"
        "theorem t14 : True := trivial\n"
        "end N\n"
        "theorem 𝔸 : True := trivial theorem t15 : (2 : Nat) = 2 := rfl\n"  # 25 an astral character
        "theorem t16 : True := (True.intro)#guard true\n"  # 26 a command right after the range's end
        "theorem 𝔸𝔹 : True := (True.intro)#guard 1 = 1\n"  # 27 the same after astral characters
        "@[simp]\n"                                             # 28 a leading attribute on its own line
        "private theorem t28 : (0 : Nat) + 0 = 0 := rfl\n"
        "theorem «line\n"                                       # 30 an escaped namespace over two lines
        "break».t30 : True := trivial\n"
        "theorem«t31» : True := trivial\n"                      # 32 `«` right after the keyword
        "theorem t32«x» : Nat.succ «x» ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)\n"  # 33 `«` right after
        "theorem «t33»x : Nat.succ x ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)\n")  # 34 a name right after `»`
    with open(os.path.join(e2e, "T", "E.lean"), "w", encoding="utf-8") as f:
        f.write(fixture)
    il = mc.ilean_path(e2e, "T/E.lean")
    os.makedirs(os.path.dirname(il))
    p = lean_run(["-R", e2e, "-i", il, os.path.join(e2e, "T", "E.lean")])
    check("end to end: lean writes the fixture's ilean", p.returncode == 0 and os.path.exists(il))
    want = {"S": ((1, 0), (4, 18)), "S2": ((5, 0), (8, 7)), "f": ((9, 0), (12, 23)),
            "t3": ((13, 0), (13, 28)), "t4": ((13, 29), (13, 57)), "s5": ((14, 0), (15, 1)),
            "t6": ((15, 2), (15, 30)), "s7": ((16, 0), (16, 28)), "t8": ((17, 3), (17, 31)),
            "t9": ((18, 0), (18, 45)), "t10": ((19, 5), (19, 34)), "r11": ((20, 0), (20, 26)),
            "t12": ((20, 27), (20, 56)), "p13": ((21, 0), (21, 37)), "t14": ((23, 0), (23, 29)),
            "𝔸": ((25, 0), (25, 27)), "t15": ((25, 28), (25, 62)), "t16": ((26, 0), (26, 34)),
            "𝔸𝔹": ((27, 0), (27, 33)), "t28": ((28, 0), (29, 46)),
            "t30": ((30, 0), (31, 28)), "t31": ((32, 0), (32, 30)), "t32": ((33, 0), (33, 69)),
            "t33": ((34, 0), (34, 67))}
    if p.returncode == 0:
        got = {n: rng(e2e, n, "T/E.lean") for n in want}
        for n in want:
            check(f"end to end: the range of {n}", got[n] == want[n])
    # The same layout with errors in t6, t15, both `#guard`s (where t16's
    # and 𝔸𝔹's ranges end) and t28's attribute, on the lines where s5, 𝔸,
    # t16 and 𝔸𝔹 end: Lean's messages (as Lake prints them) count for t6,
    # t15 and t28 only.
    badsrc = (fixture.replace('" theorem t6 : True := trivial', '" theorem t6 : True := (rfl : 1 = 2)')
              .replace("theorem t15 : (2 : Nat) = 2 := rfl", "theorem t15 : (2 : Nat) = 3 := rfl")
              .replace("#guard true", "#guard false").replace("#guard 1 = 1", "#guard 1 = 2")
              .replace("@[simp]\n", "@[simp, nosuchattr]\n"))
    with open(os.path.join(e2e, "Bad.lean"), "w", encoding="utf-8") as f:
        f.write(badsrc)
    q = lean_run([os.path.join(e2e, "Bad.lean")], ok=False)
    out = "".join(f"error: T/E.lean:{g.group(1)}:{g.group(2)}: x\n" for g in
                  (re.match(r".*?Bad\.lean:(\d+):(\d+): error", ln) for ln in q.stdout.split("\n")) if g)
    check("end to end: the erroneous copy has errors on lines 15, 25 and 28 (the attribute), and at 26:34 "
          "and 27:33 (code points)",
          q.returncode != 0 and ":15:" in out and ":25:" in out and ":26:34:" in out and ":27:33:" in out
          and ":28:" in out)
    usable = p.returncode == 0 and all(isinstance(got[n], tuple) for n in ("s5", "t6", "𝔸", "t15", "t16", "𝔸𝔹", "t28"))
    check("end to end: the classified tests' ranges are usable", usable)
    if usable:
        res = {n: mc.classify(got[n], dict(test=("T/E.lean", n)), 1, out)[0]
               for n in ("s5", "t6", "𝔸", "t15", "t16", "𝔸𝔹", "t28")}
        check("end to end: the errors are t6's, t15's and t28's (on its attribute's line), not s5's, 𝔸's, "
              "t16's or 𝔸𝔹's",
              res == {"s5": "ELSEWHERE", "t6": "KILLED", "𝔸": "ELSEWHERE", "t15": "KILLED", "t16": "ELSEWHERE",
                      "𝔸𝔹": "ELSEWHERE", "t28": "KILLED"})
    # #410's declaration heads, in a `module` file (where a declaration
    # not `public` is private).
    with open(os.path.join(e2e, "T", "M.lean"), "w", encoding="utf-8") as f:
        f.write("module\n\npublic theorem m1 : True := trivial\npublic section\ntheorem m2 : True := trivial\nend\n"
                "public meta def m3 : Nat := 0\n/-- note -/ theorem m4 : True := trivial\n"
                "class inductive m5 : Prop where\n  | a\nclass abbrev m6 := Inhabited Nat\n"
                "coinductive m7 : Prop where\n  | mk : m7 → m7\n"
                "def m8 (n : Nat) : Nat := if h : n = 0 then 0 else m8 (n - 1)\n  decreasing_by omega\n")
    il = mc.ilean_path(e2e, "T/M.lean")
    p = lean_run(["-R", e2e, "-i", il, os.path.join(e2e, "T", "M.lean")])
    want = {"m1": ((3, 0), (3, 35)), "m2": ((5, 0), (5, 28)), "m3": ((7, 0), (7, 29)), "m4": ((8, 0), (8, 40)),
            "m5": ((9, 0), (10, 5)), "m6": ((11, 0), (11, 32)), "m7": ((12, 0), (13, 16)), "m8": ((14, 0), (15, 21))}
    for n, label in [("m1", "`public theorem`"), ("m2", "a theorem in a `public section`"),
                     ("m3", "`public meta def`"), ("m4", "a doc comment on the theorem's line"),
                     ("m5", "`class inductive`"), ("m6", "`class abbrev`"), ("m7", "`coinductive`"),
                     ("m8", "an indented `decreasing_by`")]:
        check(f"end to end (#410): the range of {label}",
              p.returncode == 0 and rng(e2e, n, "T/M.lean") == want[n])

    # #417's quotation and declared-syntax forms (importing Lean itself):
    # a command quotation over two lines holding a `deriving` command, a
    # declared token with a quote before a trailing comment, a raw string
    # in an interpolation.
    with open(os.path.join(e2e, "T", "Q.lean"), "w", encoding="utf-8") as f:
        f.write("import Lean\nopen Lean in\ndef q1 : MacroM Syntax := `(command|\n"
                "  deriving noncomputable instance Repr for Nat)\n"
                "local syntax \"@q\\\"\" : term\nmacro_rules | `(@q\") => `(0)\n"
                "def q2 : Nat := @q\" /- note\n-/ theorem q3 : True := trivial\n"
                "def q4 : String := s!\"{r#\"}\"#}\" theorem q5 : True := trivial\n"
                "register_option q6 : Bool := { defValue := true }\n"
                "syntax:2 stx:2 \" <||> \" stx:1 : stx\n"  # 11 one `macro_rules` over two kinds, whose
                "syntax:2 stx:2 \" <|||> \" stx:1 : stx\n"  #    auxiliaries' name ranges are the whole command
                "macro_rules\n"
                "  | `(stx| $p₁ <||> $p₂) => `(stx| orelse($p₁, $p₂))\n"
                "  | `(stx| $p₁ <|||> $p₂) => `(stx| orelse($p₂, $p₁))\n"
                "theorem q9 : True := trivial\n")
    il = mc.ilean_path(e2e, "T/Q.lean")
    p = lean_run(["-R", e2e, "-i", il, os.path.join(e2e, "T", "Q.lean")])
    want = {"q1": ((3, 0), (4, 47)), "q2": ((7, 0), (7, 19)), "q3": ((8, 3), (8, 31)),
            "q4": ((9, 0), (9, 31)), "q5": ((9, 32), (9, 60)),
            "q6": ((10, 0), (10, 49)),  # sharing its range with its generated initializer
            "q9": ((16, 0), (16, 28))}
    for n in want:
        check(f"end to end (#417): the range of {n}", p.returncode == 0 and rng(e2e, n, "T/Q.lean") == want[n])
    # A declaration right after a character literal ending the previous
    #     command, on one line (r16's P2): Lean's own range, accepted.
    with open(os.path.join(e2e, "T", "Ch.lean"), "w", encoding="utf-8") as f:
        f.write("def c : Char := 'a'theorem t1 : True := trivial\n")
    ilc = mc.ilean_path(e2e, "T/Ch.lean")
    pc = lean_run(["-R", e2e, "-i", ilc, os.path.join(e2e, "T", "Ch.lean")])
    check("end to end: a theorem right after a character literal on its line is found (r16's P2)",
          pc.returncode == 0 and rng(e2e, "t1", "T/Ch.lean") == ((1, 19), (1, 47)))
    # A command macro emitting two theorems (r13's P1): Lean gives both the
    #     invocation's range, so an error in `other` would count for
    #     `named`; the named test is refused.
    with open(os.path.join(e2e, "T", "Hm.lean"), "w", encoding="utf-8") as f:
        f.write("import Lean\nopen Lean\nmacro \"checkPair \" a:ident b:ident pa:term:max flag:term:max : command => do\n"
                "  let c1 \u2190 `(command| theorem $a : True := $pa)\n"
                "  let c2 \u2190 `(command| theorem $b : $flag = true := by rfl)\n"
                "  return \u27e8mkNullNode #[c1.raw, c2.raw]\u27e9\n"
                "macro \"checkPairK \" \"theorem \" a:ident b:ident pa:term:max flag:term:max : command => do\n"
                "  let c1 \u2190 `(command| theorem $a : True := $pa)\n"
                "  let c2 \u2190 `(command| theorem $b : $flag = true := by rfl)\n"
                "  return \u27e8mkNullNode #[c1.raw, c2.raw]\u27e9\n")
    with open(os.path.join(e2e, "T", "Hu.lean"), "w", encoding="utf-8") as f:
        f.write("import T.Hm\ndef okFlag : Bool := true\ncheckPair named other True.intro okFlag\n"
                "checkPairK theorem named2 other2 True.intro okFlag\n")
    hm_ok = lean_run(["-R", e2e, "-o", os.path.join(e2e, "T", "Hm.olean"), os.path.join(e2e, "T", "Hm.lean")]).returncode == 0
    ilu = mc.ilean_path(e2e, "T/Hu.lean")
    os.makedirs(os.path.dirname(ilu), exist_ok=True)
    pu = subprocess.run(["lean", "-R", e2e, "-i", ilu, os.path.join(e2e, "T", "Hu.lean")], cwd=ROOT,
                        capture_output=True, text=True, encoding="utf-8", errors="replace", env=dict(lenv, LEAN_PATH=e2e)) if hm_ok else None
    if pu is not None and pu.returncode != 0:
        print(pu.stdout + pu.stderr)
    check("end to end: a theorem a command macro emits, sharing the invocation's range with another (r13's P1), is "
          "refused as a named test", pu is not None and pu.returncode == 0
          and "is not a declaration's head" in str(rng(e2e, "named", "T/Hu.lean"))
          and "is not a declaration's head" in str(rng(e2e, "named2", "T/Hu.lean")))

    # --- Private copies: a symlinked `.lake/build` (e.g. a shared cache)
    #     is copied through, so writing into the copy leaves it intact.
    shared = os.path.join(work, "shared-build")
    os.makedirs(shared)
    with open(os.path.join(shared, "x.olean"), "w") as f:
        f.write("shared")
    src_lake = os.path.join(work, "src", ".lake")
    os.makedirs(src_lake)
    os.symlink(shared, os.path.join(src_lake, "build"))
    dst = os.path.join(work, "dst", ".lake")
    mc.copy_private(src_lake, dst)
    b = os.path.join(dst, "build")
    check("a symlinked .lake/build is copied as a real directory",
          os.path.isdir(b) and not os.path.islink(b)
          and open(os.path.join(b, "x.olean")).read() == "shared")
    with open(os.path.join(b, "x.olean"), "w") as f:
        f.write("mutant")
    with open(os.path.join(b, "new.olean"), "w") as f:
        f.write("mutant")
    check("writes to the copy's build do not reach the shared build",
          open(os.path.join(shared, "x.olean")).read() == "shared"
          and sorted(os.listdir(shared)) == ["x.olean"])
    # The per-mutant copy of a copy is private too.
    mc.copy_private(os.path.join(work, "dst"), os.path.join(work, "dst2"))
    check("a copy of the baseline has no symlink",
          not any(os.path.islink(os.path.join(d, n))
                  for d, ds, fs in os.walk(os.path.join(work, "dst2")) for n in ds + fs))
    # A dangling symlink is refused with a clear error.
    os.symlink(os.path.join(work, "nowhere"), os.path.join(src_lake, "dangling"))
    try:
        mc.copy_private(src_lake, os.path.join(work, "dst3"))
        check("a dangling symlink is refused", False)
    except mc.CopyError as e:
        check("a dangling symlink is refused", "dangling or cyclic symlink" in str(e))
    # --- Module names: a test of the `Tests` library (srcDir tests/lean)
    #     is built by its module name, without the source directory.
    check("module_of: a VerifiedCC file", mc.module_of("VerifiedCC/C/SemTests.lean") == "VerifiedCC.C.SemTests")
    check("module_of: a Tests file", mc.module_of("tests/lean/IntakeTests.lean") == "IntakeTests")
    # --- Sharding: shards I/N for I = 1..N partition the list, in order,
    #     and a malformed shard is refused.
    ms = [dict(id=str(k)) for k in range(23)]
    parts = [mc.shard_of(ms, (i, 5)) for i in range(1, 6)]
    check("shards partition the list",
          sorted((m["id"] for p in parts for m in p), key=int) == [m["id"] for m in ms])
    check("shard I/N holds the indices I-1 modulo N",
          [m["id"] for m in parts[1]] == ["1", "6", "11", "16", "21"])
    check("shard 1/1 is the whole list", mc.shard_of(ms, (1, 1)) == ms)
    check("no shard is the whole list", mc.shard_of(ms, None) == ms)
    check("parse_shard: 2/40", mc.parse_shard("2/40") == (2, 40))
    check("parse_shard: malformed shards refused",
          all(mc.parse_shard(a) is None for a in ["0/4", "5/4", "1/0", "1", "a/b", "1/4x", ""]))
    check("the shards of the real list together hold it",
          sum(len(mc.shard_of(mc.MUTATIONS, (i, 8))) for i in range(1, 9)) == len(mc.MUTATIONS))
    # --- Scope: every mutation changes trusted code.
    out = [m["id"] for m in mc.MUTATIONS if not mc.trusted(m["file"])]
    check("every mutation's file is trusted code (scripts/mutation_trim.py removes the others)"
          + (": " + ", ".join(out[:5]) if out else ""), not out)
    # --- copy_file: the copy (a reflink where the filesystem has them) is
    #     a file of its own, with the source's contents and mode.
    a = os.path.join(work, "cf-a")
    with open(a, "w") as f:
        f.write("source")
    os.chmod(a, 0o640)
    b = mc.copy_file(a, os.path.join(work, "cf-b"))
    with open(b, "a") as f:
        f.write(" changed")
    check("copy_file: same contents and mode, writes not shared",
          open(a).read() == "source" and open(b).read() == "source changed"
          and (os.stat(b).st_mode & 0o777) == 0o640 and not os.path.islink(b))
    # Both branches of copy_file, forced: the reflink (FICLONE) when the
    # ioctl succeeds, with no plain copy; the plain copy when it fails.
    calls = []
    real_ioctl, real_copyfile = mc.fcntl.ioctl, mc.shutil.copyfile
    try:
        c = os.path.join(work, "cf-c")

        def clone(fd, req, arg):
            # FICLONE is _IOW(0x94, 9, int); it is issued on the
            # destination, with the source's descriptor as its argument.
            dst_st, src_st = os.fstat(fd), os.fstat(arg)
            calls.append(("ioctl", req == (1 << 30) | (4 << 16) | (0x94 << 8) | 9,
                          (dst_st.st_ino, dst_st.st_dev) == (os.stat(c).st_ino, os.stat(c).st_dev),
                          (src_st.st_ino, src_st.st_dev) == (os.stat(a).st_ino, os.stat(a).st_dev)))
        mc.fcntl.ioctl = clone
        mc.shutil.copyfile = lambda s, d: calls.append(("copyfile",))
        mc.copy_file(a, c)
        check("copy_file: FICLONE on the destination from the source, no plain copy",
              calls == [("ioctl", True, True, True)])
        calls.clear()
        # The real clone, the plain copy disabled, where reflinks exist.
        mc.fcntl.ioctl = real_ioctl
        mc.shutil.copyfile = lambda s, d: (_ for _ in ()).throw(AssertionError("plain copy"))
        try:
            e = mc.copy_file(a, os.path.join(work, "cf-e"))
            check("copy_file: a real reflink has the source's contents", open(e).read() == "source")
        except AssertionError:
            check("copy_file: a real reflink (none on this filesystem, so not exercised)", True)

        def refuse(fd, req, arg):
            calls.append(("ioctl", req))
            raise OSError(95, "Operation not supported")
        mc.fcntl.ioctl = refuse
        mc.shutil.copyfile = real_copyfile
        d = mc.copy_file(a, os.path.join(work, "cf-d"))
        check("copy_file: a plain copy when FICLONE fails",
              calls == [("ioctl", mc.FICLONE)] and open(d).read() == "source")
    finally:
        mc.fcntl.ioctl, mc.shutil.copyfile = real_ioctl, real_copyfile
    # A named pipe in the tree is refused at once (open would block on it).
    fsrc = os.path.join(work, "fifo-src")
    os.makedirs(fsrc)
    os.mkfifo(os.path.join(fsrc, "pipe"))
    try:
        mc.copy_private(fsrc, os.path.join(work, "fifo-dst"))
        check("a named pipe in the copied tree is refused", False)
    except mc.CopyError as e:
        check("a named pipe in the copied tree is refused", "not a regular file" in str(e))
    # --- Scope by exact path: a test file beside a trusted file is not trusted.
    check("trusted: ImageCheck.lean, not ImageCheckTests.lean or ImageFast.lean",
          mc.trusted("VerifiedCC/Target/ImageCheck.lean")
          and not mc.trusted("VerifiedCC/Target/ImageCheckTests.lean")
          and not mc.trusted("VerifiedCC/Target/ImageFast.lean")
          and mc.trusted("VerifiedCCSpec/C/Step.lean") and mc.trusted("Driver/Build.lean") and not mc.trusted("Driver.lean")
          and not mc.trusted("VerifiedCC/IR/Lc/Lower.lean") and not mc.trusted("tests/lean/DriverTests.lean"))
    # --- scripts/mutation_trim.py: the document's rows and sections.
    import mutation_trim as mt  # noqa: E402
    doc = "\n".join([
        "# T", "", "## Mutations and results", "",
        "| Mutation | File |", "|---|---|", "| `keep-a` | Spec |", "| `gone-a` | Driver |", "",
        "### Gone only", "", "Prose of `gone-b`.", "",
        "| Mutation | File |", "|---|---|", "| `gone-b` | Driver |", "",
        "### Mixed", "", "About `keep-b`.", "",
        "| Mutation | File |", "|---|---|", "| `keep-b` | Spec |", "| `gone-c` | Driver |", "",
        "### Unrelated", "", "A note naming no mutation.", ""])
    new, _ = mt.trim_doc(doc, {"gone-a", "gone-b", "gone-c"}, {"keep-a", "keep-b"})
    check("trim_doc: a deleted mutation's row under *Mutations and results* goes", "gone-a" not in new)
    check("trim_doc: a section of deleted mutations only goes", "### Gone only" not in new and "gone-b" not in new)
    check("trim_doc: a mixed section keeps its kept rows", "### Mixed" in new and "keep-b" in new and "gone-c" not in new)
    check("trim_doc: a section naming no mutation stays", "### Unrelated" in new and "A note naming no mutation." in new)
    # --- scripts/mutation_trim.py: the script's entries and comments.
    src = "\n".join([
        'DRV_X = "VerifiedCC/IR/X.lean"', "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),', "]", "",
        "# A maintenance note standing alone.", "",
        "# The driver's block.", "MUTATIONS += [",
        '    dict(id="g", what="", file=DRV_X, hunks=[], test=("t", "t")),', "]", ""])
    new, dropped = mt.trim_script(src)
    check("trim_script: the untrusted entry, its empty block and its constant go",
          dropped == ["g"] and 'id="g"' not in new and "The driver's block." not in new
          and "VerifiedCC/IR/X.lean" not in new and 'id="k"' in new)
    check("trim_script: a comment that stood alone before the run stays",
          "# A maintenance note standing alone." in new)
    shared = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")), '
        'dict(id="g", what="", file="VerifiedCC/IR/X.lean", hunks=[], test=("t", "t")),', "]", ""])
    try:
        mt.trim_script(shared)
        check("trim_script: entries sharing a line are refused", False)
    except mt.TrimError as e:
        check("trim_script: entries sharing a line are refused", "shares its lines" in str(e))
    lastb = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),',
        '    dict(id="g", what="", file="VerifiedCC/IR/X.lean", hunks=[], test=("t", "t"))]', ""])
    try:
        mt.trim_script(lastb)
        check("trim_script: an entry sharing the closing bracket is refused", False)
    except mt.TrimError as e:
        check("trim_script: an entry sharing the closing bracket is refused", "shares its lines" in str(e))
    uni = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="λ", file="VerifiedCCSpec/S.lean",',
        '         hunks=[("fun x ↦ x", "fun x ↦ λ")], test=("t", "t")),',
        '    dict(id="g", what="", file="VerifiedCC/IR/X.lean", hunks=[], test=("t", "t")),', "]", ""])
    new, dropped = mt.trim_script(uni)
    check("trim_script: an entry with non-ASCII text on its last line owns its lines",
          dropped == ["g"] and 'hunks=[("fun x ↦ x", "fun x ↦ λ")]' in new)
    blanks = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean",',
        '         hunks=[("""a\n\n\n\n\nb""", "c")], test=("t", "t")),', "]", "",
        "MUTATIONS += [",
        '    dict(id="g", what="", file="VerifiedCC/IR/X.lean", hunks=[], test=("t", "t")),', "]", "", "", "", ""])
    new, _ = mt.trim_script(blanks)
    check("trim_script: blank lines inside a kept hunk's string are kept, byte for byte",
          '"""a\n\n\n\n\nb"""' in new)
    shared_const = "\n".join([
        'OTHER = 1; DRV_Y = "VerifiedCC/IR/Y.lean"', "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),',
        '    dict(id="g", what="", file=DRV_Y, hunks=[], test=("t", "t")),', "]", ""])
    new, _ = mt.trim_script(shared_const)
    check("trim_script: a constant sharing its line with other code is left, the other code kept",
          "OTHER = 1" in new)
    multi_const = "\n".join([
        "DRV_Z = (", '    "VerifiedCC/IR/Z.lean")', "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),',
        '    dict(id="g", what="", file=DRV_Z, hunks=[], test=("t", "t")),', "]", ""])
    new, _ = mt.trim_script(multi_const)
    check("trim_script: a constant on several lines is removed whole", "DRV_Z" not in new and "VerifiedCC/IR/Z" not in new)
    note = "\n".join([
        "## Mutations and results", "", "Intro naming `keep-a` and `gone-a`.", "",
        "## Sec", "", "About `keep-b`.", "",
        "A note naming no mutation.", "", "| Mutation | File |", "|---|---|", "| `gone-b` | Driver |", ""])
    new, mixed = mt.trim_doc(note, {"gone-a", "gone-b"}, {"keep-a", "keep-b"})
    check("trim_doc: an unrelated note above an emptied table stays, and is reported",
          "A note naming no mutation." in new and "gone-b" not in new
          and any(not ids for _, ids in mixed))
    check("trim_doc: a deleted mutation named under *Mutations and results* is reported",
          ("## Mutations and results", ["gone-a"]) in mixed)
    check("trusted: a path with .. is not trusted",
          not mc.trusted("VerifiedCCSpec/../VerifiedCC/IR/Lc/Lower.lean") and not mc.trusted("Driver/../tests/lean/DriverTests.lean") and not mc.trusted("/VerifiedCCSpec/X.lean")
          and not mc.trusted("Driver/../Driver/Build.lean") and not mc.trusted("Driver/./Build.lean")
          and not mc.trusted("Driver//Build.lean"))
    check("mutation_trim: an unknown option is refused before anything is read or written",
          mt.main(["--dryrun"]) == 2 and mt.main(["--help"]) == 0)
    nested = "\n".join([
        "## Mutations and results", "",
        "## Parent", "", "| Mutation | File |", "|---|---|", "| `gone-p` | Driver |", "",
        "### Child", "", "| Mutation | File |", "|---|---|", "| `keep-c` | Spec |", "",
        "## Next", "", "About `keep-n`.", ""])
    new, _ = mt.trim_doc(nested, {"gone-p"}, {"keep-c", "keep-n"})
    nested2 = nested.replace("## Parent", "## Parent of `gone-p`")
    new2, mixed2 = mt.trim_doc(nested2, {"gone-p"}, {"keep-c", "keep-n"})
    check("trim_doc: a kept parent heading naming a deleted mutation is reported",
          any(h.startswith("## Parent") and ids == ["gone-p"] for h, ids in mixed2))
    fence = "\n".join([
        "## Mutations and results", "", "## Sec", "", "About `keep-a`.", "", "```",
        "## Description of `gone-a`", "| `gone-a` | x |", "```", "", "After the fence.", ""])
    new3, _ = mt.trim_doc(fence, {"gone-a"}, {"keep-a"})
    check("trim_doc: headings and rows in fenced code are not sections or rows",
          new3.count("```") == 2 and "## Description of `gone-a`" in new3 and "After the fence." in new3)
    fence2 = "\n".join([
        "## Mutations and results", "", "## Prose only", "", "Some prose naming no kept mutation.", "",
        "```", "| `gone-a` | x |", "```", ""])
    new4, _ = mt.trim_doc(fence2, {"gone-a"}, {"keep-a"})
    check("trim_doc: a deleted mutation named only in fenced code does not drop the section",
          "## Prose only" in new4 and "Some prose" in new4)
    fence3 = "\n".join([
        "## Mutations and results", "", "## Sec", "", "About `keep-a`.", "", "````markdown",
        "```", "| `gone-a` | x |", "```", "````", ""])
    new5, _ = mt.trim_doc(fence3, {"gone-a"}, {"keep-a"})
    check("trim_doc: a shorter fence inside a longer one does not close it",
          "| `gone-a` | x |" in new5 and new5.count("````") == 2)
    alias = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),',
        '    dict(id="g", what="", file=REMOVED_ALIAS, hunks=[], test=("t", "t")),', "]", ""])
    new6, dropped6 = mt.trim_script(alias)
    check("trim_script: an entry naming a path alias no longer defined is removed (the script then runs)",
          dropped6 == ["g"] and "REMOVED_ALIAS" not in new6)
    sharedb = "\n".join([
        "MUTATIONS = [",
        '    dict(id="k", what="", file="VerifiedCCSpec/S.lean", hunks=[], test=("t", "t")),', "]",
        "MUTATIONS += [",
        '    dict(id="g", what="", file="VerifiedCC/IR/X.lean", hunks=[], test=("t", "t")),', "]; OTHER = 42", ""])
    try:
        mt.trim_script(sharedb)
        check("trim_script: an emptied block sharing its closing line is refused", False)
    except mt.TrimError as e:
        check("trim_script: an emptied block sharing its closing line is refused", "shares its lines" in str(e))
    check("trim_doc: a dropped section's heading stays above a kept subsection",
          "## Parent" in new and "gone-p" not in new
          and new.index("## Parent") < new.index("### Child") < new.index("## Next"))
    # --- The CLI applies --shard to the whole list, then the identifiers.
    import subprocess  # noqa: E402

    def listed(*args):
        r = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "scripts", "mutation_check.py"), "--list", *args],
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=120)
        return [ln.split()[0] for ln in r.stdout.splitlines() if ln.strip()], r.returncode
    ids3, rc = listed("--shard", "2/3")
    check("--list --shard 2/3 lists the indices 1 modulo 3",
          rc == 0 and ids3 == [m["id"] for m in mc.MUTATIONS[1::3]])
    pick = [mc.MUTATIONS[1]["id"], mc.MUTATIONS[2]["id"]]
    ids, rc = listed("--shard", "2/3", *pick)
    check("--list --shard with identifiers: those of the shard only",
          rc == 0 and ids == [pick[0]])
    _, rc = listed("--shard", "4/3")
    check("--shard 4/3 is refused", rc != 0)
    # --- Lake runs without the shared artifact cache: every lake command
    #     goes through `run`, whose environment sets LAKE_ARTIFACT_CACHE=false.
    seen = []
    real_popen = mc.subprocess.Popen

    class _P:
        pid, returncode, stdout = 0, 0, None

        def communicate(self, timeout=None):
            return "", None

        def poll(self):
            return 0

        def wait(self, timeout=None):
            return 0

    def no_group(*a):
        raise ProcessLookupError(3, "No such process")
    real_killpg = mc.os.killpg
    try:
        mc.subprocess.Popen = lambda cmd, **kw: seen.append((cmd, kw.get("env"), kw.get("start_new_session"))) or _P()
        mc.os.killpg = no_group  # the fake's pid 0 is no group to signal or wait for, even if a stop comes now
        mc.run(["lake", "build", "X"], work)
        mc.run(["git", "status"], work)
    finally:
        mc.subprocess.Popen = real_popen
        mc.os.killpg = real_killpg
    check("run: a command runs in a session of its own, so a stop signal ends its process group (#779)",
          [x[2] for x in seen] == [True, True])
    check("run: a lake command runs with LAKE_ARTIFACT_CACHE=false",
          seen[0][1] is not None and seen[0][1].get("LAKE_ARTIFACT_CACHE") == "false"
          and seen[0][1].get("PATH") == os.environ.get("PATH"))
    check("run: another command keeps the caller's environment, with TMPDIR set (child_env)",
          seen[1][1] is not None and bool(seen[1][1].get("TMPDIR"))
          and {k: v for k, v in seen[1][1].items() if k != "TMPDIR"} == {k: v for k, v in os.environ.items() if k != "TMPDIR"})
    with open(os.path.join(ROOT, "scripts", "mutation_check.py"), encoding="utf-8") as f:
        msrc = f.read()
    import ast  # noqa: E402

    def lead(a):
        """The list an argument starts with: itself, or the leftmost operand
        of a concatenation (`["lake", "build"] + mods`)."""
        while isinstance(a, ast.BinOp):
            a = a.left
        return a

    def is_lake(a):
        a = lead(a)
        return (isinstance(a, ast.List) and a.elts and isinstance(a.elts[0], ast.Constant)
                and a.elts[0].value == "lake")

    def lake_calls(src):
        """Each call in SRC with a command list starting with "lake",
        positional (first) or as `args=`, alone or concatenated, inline or
        through a name some assignment in SRC binds to such a list (any
        scope: a name bound so anywhere counts): the called expression's
        source (`run`, `subprocess.run`)."""
        tree = ast.parse(src)
        names = {t.id for n in ast.walk(tree) if isinstance(n, ast.Assign) and is_lake(n.value)
                 for t in n.targets if isinstance(t, ast.Name)}

        def cmd(a):
            a = lead(a)
            return is_lake(a) or (isinstance(a, ast.Name) and a.id in names)
        return [ast.unparse(n.func) for n in ast.walk(tree)
                if isinstance(n, ast.Call) and ((n.args and cmd(n.args[0]))
                                                or any(k.arg == "args" and cmd(k.value) for k in n.keywords))]
    calls_src = lake_calls(msrc)
    check("run: every lake command of mutation_check.py goes through run (by its syntax tree: r18's pre-existing "
          "P2)", calls_src and set(calls_src) == {"run"})
    check("run: a direct subprocess.run of lake is seen by the check",
          lake_calls('subprocess.run(["lake", "build"], cwd=b)\nrun(["lake", "env"], b)\n'
                     'subprocess.run(["lake", "build"] + mods + more, cwd=b)\n'
                     'subprocess.run(args=["lake", "env"])\n'
                     'cmd = ["lake", "build", "X"]\nsubprocess.run(cmd)\n')
          == ["subprocess.run", "run", "subprocess.run", "subprocess.run", "subprocess.run"])
    check("run: the check sees mutation_check.py's four lake calls, the concatenated ones included (r19's P2-5)",
          len(calls_src) == 4)

    def subprocess_sites(src):
        """Each direct `subprocess.*` call in SRC: the function holding it,
        and the first element of its command if that is a string literal."""
        out = []
        for f in ast.walk(ast.parse(src)):
            if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for n in ast.walk(f):
                    if (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                            and isinstance(n.func.value, ast.Name) and n.func.value.id == "subprocess"):
                        a = lead(n.args[0]) if n.args else None
                        first = (a.elts[0].value if isinstance(a, ast.List) and a.elts
                                 and isinstance(a.elts[0], ast.Constant) else None)
                        out.append((f.name, first))
        return out
    sites = subprocess_sites(msrc)
    check("run: every direct subprocess call of mutation_check.py is `run`'s own or a literal `git` command, so "
          "no other one can run lake, however its command is built (r25's P2-5)",
          sites and all(fn == "run" or first == "git" for fn, first in sites))
    check("run: the subprocess boundary check sees a lake command built from a constant or an annotated name",
          not all(fn == "run" or first == "git" for fn, first in subprocess_sites(
              'LAKE = "lake"\ndef f():\n    subprocess.run([LAKE, "build"])\n'
              'def g():\n    cmd: list[str] = ["lake", "build"]\n    subprocess.run(cmd)\n')))

    # --- A stop signal is a normal exit (#779): the scratch directories go,
    #     the children's process groups are sent SIGTERM (SIGKILL after the
    #     grace), no call starts after it. A run of main() in a child
    #     Python (stop_child.py, its MODE below), whose mutants' checks (or
    #     environment reports, or baseline build) run shell children (`sh`
    #     and a `sleep` it starts), stopped while they run.
    stop_script = os.path.join(work, "stop_child.py")
    with open(stop_script, "w", encoding="utf-8") as f:
        f.write('''import atexit, os, shutil, signal, sys, time
sys.path.insert(0, sys.argv[1])
import mutation_check as mc
files, mode = sys.argv[2], sys.argv[3]
for s in mc.STOP_SIGNALS:  # whatever this process inherited (nohup, a background job)
    signal.signal(s, signal.SIG_DFL)
if mode == "ign":  # started ignoring SIGHUP (nohup): that one stays ignored
    signal.signal(signal.SIGHUP, signal.SIG_IGN)
    mc.install_stop_handlers()
    print(signal.getsignal(signal.SIGHUP) is signal.SIG_IGN, signal.getsignal(signal.SIGTERM) is mc._on_stop,
          signal.getsignal(signal.SIGINT) is mc._on_stop)
    sys.exit(0)
mc.STOP_GRACE = 1
n = 5 if mode == "env" else 2 if mode == "join" else 3
if mode == "join":  # a marker from inside the pool's shutdown, before its wait
    class TPE(mc.ThreadPoolExecutor):
        def shutdown(self, *a, **kw):
            enter("shutdown")
            return super().shutdown(*a, **kw)
    mc.ThreadPoolExecutor = TPE
mc.MUTATIONS = [dict(id=f"s{i}", file="T/F.lean", hunks=[], test=(f"T/H{i}.lean", "t"), what="") for i in range(n)]
mc.make_copy = lambda dest: os.makedirs(dest)
mc.setup_errors = lambda *a, **k: []
mc.drop_test_metadata = lambda *a: None
mc.test_ranges = lambda base, muts: ({m["test"]: None for m in muts}, [])
mc.env_errors = lambda *a: []
real_run = mc.run
# A shell recording its pid and its sleep's, and, on SIGTERM, its pid again
# in the TERM file; under "trap" it and its sleep ignore SIGTERM; under
# "base" it writes more than a pipe holds as it cleans up.
on_term = {"trap": "trap '' TERM; ", "twice": "trap '' TERM; ",
           "base": 'trap \\'head -c 300000 /dev/zero; sleep 0.3; echo $$ >> "$1"; exit 143\\' TERM; '}.get(
    mode, 'trap \\'echo $$ >> "$1"; exit 143\\' TERM; ')
def shell(cwd):
    if mode == "orphan":  # the leader exits on SIGTERM; its sleep ignores it, its output pipe closed
        return real_run(["sh", "-c", "(trap '' TERM; exec sleep 120 >/dev/null 2>&1 </dev/null) & "
                         'echo "$! $$" >> "$0"; trap \\'echo $$ >> "$1"; exit 143\\' TERM; wait',
                         files + ".pids", files + ".terms"], cwd)
    return real_run(["sh", "-c", on_term + 'sleep 120 & echo $! >> "$0"; echo $$ >> "$0"; wait',
                     files + ".pids", files + ".terms"], cwd)
def enter(what):
    with open(files + ".entered", "a") as f:
        f.write(what + "\\n")
mc.run = (lambda cmd, cwd, tmpdir=None: shell(cwd)) if mode == "base" else (lambda cmd, cwd, tmpdir=None: (0, ""))
if mode == "env":  # the real env_reports pool, each report a shell
    mc.env_report = lambda base, mods, mode="test": enter(mods[0]) or shell(base) and {}
else:
    mc.env_reports = lambda *a: {}
def check(base, work, m, *a):
    enter(m["id"])
    if mode == "join" and m["id"] == "s0":  # fails once s1 runs: main waits for s1 in the pool's shutdown
        while len(open(files + ".pids").read().split()) < 2 if os.path.exists(files + ".pids") else True:
            time.sleep(0.02)
        raise OSError("s0 fails")
    if mode not in ("rm", "exit"):
        shell(work)
    if mode == "join":  # after its child ends, it still writes into the scratch directory
        time.sleep(0.3)
        os.makedirs(os.path.join(work, "late-" + m["id"]))
        enter(m["id"] + "-done")  # the run waited for it
    return m, "KILLED", "", 0
mc.check = check
if mode in ("rm", "join"):  # only main's own removal: none at exit
    atexit.unregister(mc._remove_left_scratch)
if mode == "rm":  # the stop signal comes inside the scratch directory's removal
    real_rmtree, sent = shutil.rmtree, []
    def rmtree(path, **kw):
        if not sent:
            sent.append(1)
            os.kill(os.getpid(), signal.SIGTERM)
            time.sleep(0.2)  # the handler runs here
        real_rmtree(path, **kw)
        with open(files + ".removed", "a") as f:
            f.write(path + "\\n")
    mc.shutil.rmtree = rmtree
if mode == "exit":  # the stop signal skips main's removal (at the entry to its finally): removed at exit
    real_remove = mc.remove_scratch
    def remove_scratch(d):
        mc.remove_scratch = real_remove
        os.kill(os.getpid(), signal.SIGTERM)
        time.sleep(0.2)  # the handler raises here
    mc.remove_scratch = remove_scratch
mc.install_stop_handlers()
sys.exit(mc.exit_status(mc.main, ["-j", "2"] + (["--keep"] if mode == "keep" else [])
                        + [m["id"] for m in mc.MUTATIONS]))
''')

    def gone(pid):
        """PID has exited: no such process, or a zombie its new parent has
        not reaped yet (procfs's state, if procfs is there)."""
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return True
        except PermissionError:
            return False
        try:
            with open(f"/proc/{pid}/stat", encoding="utf-8") as f:
                return f.read().rsplit(")", 1)[1].split()[0] == "Z"
        except (OSError, IndexError):
            return False

    def lines(path):
        try:
            with open(path, encoding="utf-8") as f:
                return f.read().split()
        except FileNotFoundError:
            return []

    def stop_wait(p, timeout=60):
        """P's output once it exits; after TIMEOUT seconds its process group
        (it leads a session of its own) is killed, and what it wrote in
        10 more seconds returned."""
        try:
            if p.stdout is None or p.stdout.closed:
                p.wait(timeout)
                return ""
            return p.communicate(timeout=timeout)[0]
        except subprocess.TimeoutExpired:
            with contextlib.suppress(ProcessLookupError, PermissionError):
                os.killpg(p.pid, signal.SIGKILL)
            with contextlib.suppress(subprocess.TimeoutExpired, ValueError):
                return p.communicate(timeout=10)[0] or ""
            return ""

    import time as _stime  # noqa: E402
    # MODE: the shells handle SIGTERM ("", and for each signal), ignore it
    # ("trap"), the stop comes inside main's removal ("rm"), skips it
    # ("exit"), comes during the baseline's build ("base"), with the
    # output's reader gone ("pipe"), in the environment reports' pool
    # ("env"), during the pool's wait after a mutant failed ("join").
    # The shells to wait for (two pids each) before the signal.
    # Also: a second signal during the grace ("twice"), a group whose
    # leader is gone but not its sleep ("orphan"), `--keep` ("keep").
    shells = {"": 2, "trap": 2, "base": 1, "pipe": 2, "env": 4, "join": 1, "rm": 0, "exit": 0, "twice": 2,
              "orphan": 2, "keep": 2}

    def sweep(pids):
        """PIDS, given 10 s to exit; those left are killed (a failing run's
        children are not left behind by the test either)."""
        t_end = _stime.monotonic() + 10
        while not all(gone(p) for p in pids) and _stime.monotonic() < t_end:
            _stime.sleep(0.05)
        left = [p for p in pids if not gone(p)]
        for p in left:
            with contextlib.suppress(ProcessLookupError):
                os.kill(p, signal.SIGKILL)
        return left
    if not os.environ.get("VCC_MC_STOP_CHILD"):  # not in the run stopped below, which must not start its own
        for sig, mode in [(signal.SIGTERM, ""), (signal.SIGHUP, ""), (signal.SIGINT, ""), (signal.SIGTERM, "trap"),
                          (signal.SIGTERM, "rm"), (signal.SIGTERM, "exit"), (signal.SIGTERM, "base"),
                          (signal.SIGTERM, "pipe"), (signal.SIGTERM, "env"), (signal.SIGTERM, "join"),
                          (signal.SIGTERM, "twice"), (signal.SIGTERM, "orphan"), (signal.SIGTERM, "keep")]:
            stmp = tempfile.mkdtemp(dir=work, prefix="stop-tmp-")
            files = os.path.join(work, f"stop-{int(sig)}-{mode}")
            npids, alive_mid, t_gone = 2 * shells[mode], None, None
            # In a session of its own, tracked (mc.child): a stop of this
            # harness stops the fixture too, which ends its own children
            # (and the sweep below runs whatever happens).
            try:
              with mc.child(lambda: subprocess.Popen(
                    [sys.executable, "-I", stop_script, os.path.join(ROOT, "scripts"), files, mode],
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace",
                    env=dict(os.environ, TMPDIR=stmp), start_new_session=True)) as cp:
                t_end = _stime.monotonic() + 60
                while (len(lines(files + ".pids")) < npids or (mode == "join" and "shutdown" not in
                       lines(files + ".entered"))) and cp.poll() is None and _stime.monotonic() < t_end:
                    _stime.sleep(0.05)
                started = len(lines(files + ".pids")) == npids
                if mode == "pipe":  # its output is still buffered: the flush at exit fails
                    cp.stdout.close()
                t_sig = _stime.monotonic()
                if npids:
                    cp.send_signal(sig)
                if mode in ("trap", "twice", "orphan"):  # the TERM-ignoring sleeps: alive halfway through the grace
                    ignoring = [int(p) for p in lines(files + ".pids")]
                    if mode == "orphan":  # each shell writes its sleep's pid, then its own, in one line
                        ignoring = ignoring[0::2]
                    _stime.sleep(0.5)
                    alive_mid = all(not gone(p) for p in ignoring)
                    if mode == "twice":
                        cp.send_signal(signal.SIGINT)
                    t_end = _stime.monotonic() + 10
                    while not all(gone(p) for p in ignoring) and _stime.monotonic() < t_end:
                        _stime.sleep(0.02)
                    t_gone = _stime.monotonic() - t_sig
                sout = stop_wait(cp)
                took = _stime.monotonic() - t_sig
            finally:
                left = sweep([int(x) for x in lines(files + ".pids")])
            scratch = sorted(os.listdir(stmp))
            entered, terms = lines(files + ".entered"), lines(files + ".terms")
            seen = (f"exit {cp.returncode}, scratch left {scratch}, children left {left}, entered {entered}, "
                    f"shells sent SIGTERM {len(terms)}, {took:.1f}s{'' if started else '; not started: ' + sout[-500:]}")
            ok = started and cp.returncode == 128 + sig and scratch == [] and left == []
            grace = alive_mid and t_gone is not None and 0.9 <= t_gone < 5  # killed at the 1 s deadline
            if mode == "keep":
                kept = [e for e in scratch if e.startswith("vcc-mutation-")]
                check(f"stop: SIGTERM of a `--keep` run: exit 143, the children ended, the scratch directory kept "
                      f"({seen})", started and cp.returncode == 143 and left == [] and len(kept) == 1
                      and len(terms) == 2)
                for e in kept:
                    shutil.rmtree(os.path.join(stmp, e), ignore_errors=True)
            elif mode == "twice":
                check(f"stop: a second signal (SIGINT) during the grace is ignored: exit 143, the children ended "
                      f"at the deadline, the scratch directory removed ({seen})",
                      ok and len(entered) == 2 and grace and terms == [])
            elif mode == "orphan":
                check(f"stop: a group whose leader exits on SIGTERM, its output pipe closed, but whose sleep "
                      f"ignores SIGTERM: the sleep has the rest of the grace, then is killed; exit 143 ({seen})",
                      ok and len(entered) == 2 and grace and len(terms) == 2)
            elif mode == "rm":
                check(f"stop: SIGTERM inside the scratch directory's removal: the removal finishes, then exit 143 "
                      f"({seen}, removals {lines(files + '.removed')})",
                      ok and len(lines(files + ".removed")) >= 1 and "mutants killed" in sout)
            elif mode == "exit":
                check(f"stop: SIGTERM that skips main's removal of the scratch directory: removed at exit, exit 143 "
                      f"({seen})", ok and "mutants killed" in sout)
            elif mode == "base":
                check(f"stop: SIGTERM during the baseline's build (in the main thread): its group gets the grace to "
                      f"clean up, its output read meanwhile, no mutant starts, the scratch directory removed, exit "
                      f"143 ({seen})", ok and entered == [] and len(terms) == 1)
            elif mode == "pipe":
                check(f"stop: SIGTERM with the reader of the output gone: still exit 143, the scratch directory "
                      f"removed ({seen})", ok and len(entered) == 2 and len(terms) == 2)
            elif mode == "env":
                check(f"stop: SIGTERM while four of five environment reports run: no fifth starts, no mutant, "
                      f"exit 143, the scratch directory removed ({seen})",
                      ok and len(entered) == 4 and all(e.startswith("T.") for e in entered) and len(terms) == 4)
            elif mode == "join":
                check(f"stop: SIGTERM while the pool waits for a mutant after another failed: raised after the "
                      f"wait, so the mutant finishes and the scratch directory, written to after its child ends, is "
                      f"removed; exit 143 ({seen})", ok and sorted(entered) == ["s0", "s1", "s1-done", "shutdown"])
            else:
                how = ("the children ignoring SIGTERM, alive halfway through the 1 s grace, gone at its end"
                       if mode else "each shell sent SIGTERM")
                check(f"stop: {signal.Signals(sig).name} while two of three mutants run: exit {128 + sig}, the "
                      f"scratch directory removed, the children ended ({how}), the third mutant never started "
                      f"({seen})",
                      ok and len(entered) == 2 and "mutants killed" not in sout
                      and ((terms == [] and grace) if mode else len(terms) == 2))
        shutdowns = []
        real_tpe = mc.ThreadPoolExecutor

        class _TPE(real_tpe):
            def shutdown(self, *a, **kw):
                shutdowns.append(kw)
                return super().shutdown(*a, **kw)
        try:
            mc.ThreadPoolExecutor = _TPE
            try:
                mc.pool_map(lambda x: 1 // x, [0, 1], 1)
                raised = False
            except ZeroDivisionError:
                raised = True
        finally:
            mc.ThreadPoolExecutor = real_tpe
        check("stop: pool_map's exception cancels the calls not started and waits for the running ones",
              raised and shutdowns == [dict(wait=True, cancel_futures=True)])
        try:
            r = subprocess.run([sys.executable, "-I", stop_script, os.path.join(ROOT, "scripts"), "-", "ign"],
                               capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=60)
            ign = r.returncode == 0 and r.stdout.split() == ["True", "True", "True"]
        except subprocess.TimeoutExpired:
            ign = False
        check("stop: a signal the process was started to ignore (nohup's SIGHUP) stays ignored, the others handled",
              ign)
        # The command-line entry point installs the handlers.
        mains = [n for n in ast.parse(msrc).body if isinstance(n, ast.If) and "__main__" in ast.unparse(n.test)]
        check("stop: mutation_check.py's `__main__` installs the stop handlers before main",
              len(mains) == 1 and ast.unparse(mains[0].body[0]) == "install_stop_handlers()")

        def untracked_lake(src):
            """The lake commands SRC spawns (a call of subprocess.*, os.* or
            mc.* with a command lake_calls would see: positional or `args=`,
            inline or through a name bound to one) neither through mc.run nor
            by a subprocess.Popen with start_new_session=True in the body of
            the factory lambda of an mc.child a `with` enters; and the
            number of the latter."""
            tree = ast.parse(src)
            names = {t.id for n in ast.walk(tree) if isinstance(n, ast.Assign) and is_lake(n.value)
                     for t in n.targets if isinstance(t, ast.Name)}

            def cmd(a):
                a = lead(a)
                return is_lake(a) or (isinstance(a, ast.Name) and a.id in names)
            tracked = {id(n) for w in ast.walk(tree) if isinstance(w, (ast.With, ast.AsyncWith)) for it in w.items
                       if isinstance(it.context_expr, ast.Call) and ast.unparse(it.context_expr.func) == "mc.child"
                       and it.context_expr.args and isinstance(it.context_expr.args[0], ast.Lambda)
                       for n in ast.walk(it.context_expr.args[0].body)}
            bad, good = [], 0
            for n in ast.walk(tree):
                if not (isinstance(n, ast.Call) and ast.unparse(n.func).startswith(("subprocess.", "os.", "mc."))
                        and ((n.args and cmd(n.args[0])) or any(k.arg == "args" and cmd(k.value) for k in n.keywords))):
                    continue
                if ast.unparse(n.func) == "mc.run":
                    continue
                if (ast.unparse(n.func) == "subprocess.Popen" and id(n) in tracked
                        and any(k.arg == "start_new_session" and ast.unparse(k.value) == "True" for k in n.keywords)):
                    good += 1
                else:
                    bad.append(ast.unparse(n))
            return bad, good
        with open(os.path.abspath(__file__), encoding="utf-8") as f:
            hbad, hgood = untracked_lake(f.read())
        check(f"stop: every lake command of this harness goes through mc.run, or mc.child with start_new_session "
              f"(the merge-path build among them; {hgood} so, untracked: {hbad})", hbad == [] and hgood >= 1)
        check("stop: the harness's lake check sees an untracked `args=`, a bound name, and a Popen started before "
              "mc.child (a lambda's default), and passes a tracked one",
              all(untracked_lake(c)[0] for c in (
                  'subprocess.run(args=["lake", "build"])\n',
                  'cmd = ["lake", "build"]\nsubprocess.run(cmd)\n',
                  'with mc.child(lambda p=subprocess.Popen(["lake"], start_new_session=True): p) as x:\n    pass\n',
                  'with mc.child(lambda: subprocess.Popen(["lake"])) as x:\n    pass\n'))
              and untracked_lake('with mc.child(lambda: subprocess.Popen(["lake", "build"], '
                                 'start_new_session=True)) as p:\n    pass\n') == ([], 1))
        # This harness itself, stopped once its scratch directory exists:
        # the directory goes and no completion trailer is printed.
        htmp = tempfile.mkdtemp(dir=work, prefix="stop-tmp-")
        with mc.child(lambda: subprocess.Popen(
                [sys.executable, "-I", os.path.abspath(__file__)], cwd=ROOT, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace",
                env=dict(os.environ, TMPDIR=htmp, VCC_MC_STOP_CHILD="1"), start_new_session=True)) as hp:
            t_end = _stime.monotonic() + 60

            def hscratch():
                return [e for e in os.listdir(htmp) if e.startswith("vcc-mutation-test-")]
            while not hscratch() and hp.poll() is None and _stime.monotonic() < t_end:
                _stime.sleep(0.05)
            hstarted = bool(hscratch())
            _stime.sleep(0.5)  # partway through its checks
            hp.send_signal(signal.SIGTERM)
            hout = stop_wait(hp)
        hleft = sorted(os.listdir(htmp))
        check(f"stop: this harness, sent SIGTERM partway, exits 143, its scratch directory removed, no completion "
              f"trailer (exit {hp.returncode}, scratch left {hleft})",
              hstarted and hp.returncode == 143 and hleft == [] and not re.search(r"^mutation-check: \d+ results$",
                                                                                 hout, re.M))

    # --- hunk_errors: every hunk applies, in turn, exactly once.
    hdir = os.path.join(work, "hunks")
    os.makedirs(hdir, exist_ok=True)
    with open(os.path.join(hdir, "lakefile.toml"), "w", encoding="utf-8") as f:
        f.write('name = "h"\n[[lean_lib]]\nname = "T"\n')
    os.makedirs(os.path.join(hdir, "T"), exist_ok=True)
    with open(os.path.join(hdir, "T", "H.lean"), "w", encoding="utf-8") as f:
        f.write("def a := 1\ndef b := 2\ndef b' := 2\n")

    def hm(i, *hunks, file="T/H.lean"):
        return dict(id=i, file=file, hunks=list(hunks), test=("T/H.lean", "t"))
    fresh = hm("fresh", ("def a := 1", "def a := 0"))
    stale = hm("stale", ("def a := 7", "def a := 0"))
    dup = hm("dup", (":= 2", ":= 3"))
    seq = hm("seq", ("def a := 1", "def a := 5"), ("def a := 5", "def a := 6"))
    gone = hm("gone", ("def a := 1", "def a := 0"), ("def a := 1", "def a := 2"))
    nofile = hm("nofile", ("x", "y"), file="T/None.lean")
    pkg = hm("pkg", ("x", "y"), file=".lake/packages/P/X.lean")
    os.makedirs(os.path.join(hdir, ".lake", "packages", "Q"), exist_ok=True)
    pkgq = hm("pkgq", ("x", "y"), file=".lake/packages/Q/Gone.lean")
    errs = mc.hunk_errors(hdir, [fresh, stale, dup, seq, gone, nofile, pkg, pkgq])
    check("hunk_errors: a hunk that occurs once applies", not any(e.startswith("fresh:") for e in errs))
    check("hunk_errors: a stale hunk (no occurrence) is reported",
          any(e.startswith("stale:") and "occurs 0 times" in e for e in errs))
    check("hunk_errors: an ambiguous hunk (two occurrences) is reported",
          any(e.startswith("dup:") and "occurs 2 times" in e for e in errs))
    check("hunk_errors: hunks apply in turn, a later one to the earlier's result",
          not any(e.startswith("seq:") for e in errs) and any(e.startswith("gone:") for e in errs))
    with open(os.path.join(hdir, "T", "O.lean"), "w", encoding="utf-8") as f:
        f.write("def aaa := 1\n")
    with open(os.path.join(hdir, "T", "Z.lean"), "w", encoding="utf-8") as f:
        pass
    over = [hm("over", ("aa", "b"), file="T/O.lean"), hm("empty", ("", 'notation "z" => 0\n'), file="T/Z.lean")]
    oerrs = mc.hunk_errors(hdir, over)
    check("hunk_errors: overlapping occurrences count (`aa` starts twice in `aaa`), as in apply",
          any(e.startswith("over:") and "occurs 2 times" in e for e in oerrs)
          and "occurs 2 times" in mc.apply(os.path.join(hdir, "T", "O.lean"), [("aa", "b")]))
    check("hunk_errors: a hunk replacing the empty text (r9: once in an empty file) is refused, as by apply",
          any(e.startswith("empty:") and "replaces the empty text" in e for e in oerrs)
          and "empty text" in mc.apply(os.path.join(hdir, "T", "Z.lean"), [("", "x")])
          and os.path.getsize(os.path.join(hdir, "T", "Z.lean")) == 0)
    check("occurrences: counts overlapping starts", [mc.occurrences(*a) for a in [("aaa", "aa"), ("abab", "ab"), ("x", "y")]]
          == [2, 2, 0])
    libs = [(".", [["T"], ["Main"]]), ("tests/lean", [["DriverTests"]]), ("fixtures", [["Regression"]])]
    for tf, want in [("fixtures/Regression/Checks.lean", "only the source directories `.` and tests/lean"),("T/Smoke-Test.lean", "not all plain identifiers"), ("T/My Test.lean", "not all plain identifiers"),
                     ("tests/lean/Smoke.lean", "in no library of lakefile.toml"), ("U/X.lean", "in no library"),
                     ("T/A/B.lean", None), ("tests/lean/DriverTests.lean", None), ("MainX.lean", "in no library")]:
        e = mc.test_module_error(tf, libs)
        check(f"test_module_error: {tf}: {want or 'a module Lake builds'}", e is None if want is None else want in (e or ""))
    globt = os.path.join(work, "globt")
    os.makedirs(globt, exist_ok=True)
    with open(os.path.join(globt, "lakefile.toml"), "w", encoding="utf-8") as f:
        f.write('name = "g"\n[[lean_lib]]\nname = "T"\nglobs = ["T.Other"]\n')
    e = mc.setup_errors(globt, [dict(id="gl", file="T/F.lean", hunks=[], test=("T/Test.lean", "t"))], built=False)
    check("setup_errors: a library with `globs` (r10's P2-8; none of the repository's has them) is a setup error",
          any("sets `globs`, which this check does not support" in x for x in e))
    sharet = os.path.join(work, "sharet")
    os.makedirs(os.path.join(sharet, ".lake", "packages", "Front", ".lake", "build", "lib", "lean", "LeanX"),
                exist_ok=True)
    os.makedirs(os.path.join(sharet, ".lake", "packages", "Src", "LeanX"), exist_ok=True)  # sources only: no matter
    os.makedirs(os.path.join(sharet, "LeanX"), exist_ok=True)
    with open(os.path.join(sharet, "lakefile.toml"), "w", encoding="utf-8") as f:
        f.write('name = "s"\n[[lean_lib]]\nname = "LeanX"\n')
    with open(os.path.join(sharet, "LeanX", "Test.lean"), "w", encoding="utf-8") as f:
        f.write("theorem t : True := trivial\n")
    e = mc.setup_errors(sharet, [dict(id="sh", file="LeanX/F.lean", hunks=[], test=("LeanX/Test.lean", "t"))],
                        built=False)
    check("setup_errors: a named test whose module's first component is also a package's is a setup error "
          "(r12's P2-6)", any("as the package Front's modules do" in x for x in e) and not any("Src" in x for x in e))
    e = mc.setup_errors(sharet, [dict(id="sh", file="LeanX/F.lean", hunks=[], test=("LeanX/Test.lean", "t"))],
                        built=True)
    check("setup_errors: the package-prefix check runs after the build too (r16's P3: the build may make the output)",
          any("as the package Front's modules do" in x for x in e))
    sharet2 = os.path.join(work, "sharet2")
    os.makedirs(os.path.join(sharet2, ".lake", "packages", "Src", "LeanX"), exist_ok=True)  # sources only
    os.makedirs(os.path.join(sharet2, "LeanX"), exist_ok=True)
    shutil.copy(os.path.join(sharet, "lakefile.toml"), os.path.join(sharet2, "lakefile.toml"))
    for n in ("Test", "F"):
        with open(os.path.join(sharet2, "LeanX", n + ".lean"), "w", encoding="utf-8") as f:
            f.write("theorem t : True := trivial\n" if n == "Test" else "def f := 1\n")
    e = mc.setup_errors(sharet2, [dict(id="sh", file="LeanX/F.lean", hunks=[("def f := 1", "def f := 2")],
                                      test=("LeanX/Test.lean", "t"))], built=False)
    check("setup_errors: a package holding only sources under the test module's first component is accepted "
          f"(r14's P2: no build output there){'' if not e else ': ' + '; '.join(e)}", e == [])
    pre = mc.setup_errors(ROOT, mc.MUTATIONS, built=False)
    check(f"setup_errors: every registered mutation passes the checks before the build (r13's P2: Kraken's unbuilt "
          f"Main.lean is no package module){'' if not pre else ': ' + '; '.join(pre[:5])}", pre == [])
    libt = os.path.join(work, "libt")
    os.makedirs(libt, exist_ok=True)
    with open(os.path.join(libt, "lakefile.toml"), "w", encoding="utf-8") as f:
        f.write('name = "l"\n[[lean_lib]]\nname = "Main"\n[[lean_lib]]\nname = "Tests"\nsrcDir = "tests/lean"\n'
                'roots = ["DriverTests", "A.B"]\n[[lean_lib]]\nname = "Lib"\nsrcDir = "./src/"\n')
    check("lib_roots: each library's source directory (`.` by default) and roots (its name by default)",
          mc.lib_roots(libt) == [(".", [["Main"]]), ("tests/lean", [["DriverTests"], ["A", "B"]]),
                                 ("src", [["Lib"]])])
    rlibs = mc.lib_roots(ROOT)
    check("lib_roots: the repository's VerifiedCC library, and a library from tests/lean holding DriverTests",
          (".", [["VerifiedCC"]]) in rlibs and any(d == "tests/lean" and ["DriverTests"] in r for d, r in rlibs))
    # The fixture libraries (lakefile.toml, issue #1109): each library with
    # `needs` is a default target, since no default target imports its
    # modules, and the five that hold the readers are there.
    import tomllib  # Python 3.11
    with open(os.path.join(ROOT, "lakefile.toml"), "rb") as f:
        lconf = tomllib.load(f)
    fixture_libs = {lib["name"] for lib in lconf.get("lean_lib", []) if lib.get("needs")}
    check("lakefile: every library with `needs` (a fixture library) is a default target, and the five readers' are there",
          fixture_libs <= set(lconf.get("defaultTargets", []))
          and {"IntakeFixtureTests", "AcceptFixtureTests", "LinkImageFixtureTests", "DriverFixtureTests",
               "FrozenKernelFixtureTests"} <= fixture_libs)
    check("hunk_errors: a missing file is reported, one of an uninstalled package skipped",
          any(e.startswith("nofile:") for e in errs) and not any(e.startswith("pkg:") for e in errs))
    check("hunk_errors: a missing file of an installed package is reported",
          any(e.startswith("pkgq:") for e in errs))
    # A package's hunks wait for the baseline build, which checks the
    # package out at the manifest's pin; the others are checked before it.
    with open(os.path.join(hdir, ".lake", "packages", "Q", "Y.lean"), "w", encoding="utf-8") as f:
        f.write("def old := 1\n")
    pinned = hm("pinned", ("def new := 1", "def new := 2"), file=".lake/packages/Q/Y.lean")
    pre = mc.setup_errors(hdir, [stale, pinned], built=False)
    post = mc.setup_errors(hdir, [stale, pinned], built=True)
    check("setup_errors: a package's hunk is not checked before the build, the others are",
          any(e.startswith("stale:") for e in pre) and not any(e.startswith("pinned:") for e in pre))
    check("setup_errors: a package's hunk is checked after the build, only it",
          any(e.startswith("pinned:") for e in post) and not any(e.startswith("stale:") for e in post))
    shutil.rmtree(os.path.join(hdir, ".lake", "packages", "Q"))
    post = mc.setup_errors(hdir, [pinned], built=True)
    check("setup_errors: after the build, a package's missing target is reported though the package is absent",
          any(e.startswith("pinned:") and "no file" in e for e in post))

    # --- pinned_source: a package's files at its pin. In a checkout a
    #     missing file is reported, and so is every failed lookup; only a
    #     package with no checkout is skipped.
    import subprocess  # noqa: E402
    head_before = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True, encoding="utf-8", errors="replace",
                                 env=mc.git_env())
    # The fixture's Git ignores the user's and the system's configuration
    # (a signing or hook setting there must not break the suite).
    # SHA-1 fixtures and the files ref backend, whatever the defaults (a
    # Git without either setting ignores it).
    genv = dict(mc.git_env(), GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_SYSTEM=os.devnull, GIT_CONFIG_NOSYSTEM="1",
                GIT_DEFAULT_HASH="sha1", GIT_DEFAULT_REF_FORMAT="files")
    pk = os.path.join(hdir, ".lake", "packages")
    prepo = os.path.join(pk, "R")
    os.makedirs(prepo)
    gcfg = ["-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null"]

    def g(repo, *args):
        return subprocess.run(["git", "-C", repo, *gcfg, *args], check=True, env=genv, capture_output=True,
                              text=True).stdout.strip()
    subprocess.run(["git", "init", "-q", prepo], check=True, env=genv)
    with open(os.path.join(prepo, "A.lean"), "w", encoding="utf-8", newline="") as f:
        f.write("def pinned := 1 -- \u27e8\u27e9\ndef two := 2\n")
    with open(os.path.join(prepo, "Cr.lean"), "w", encoding="utf-8", newline="") as f:
        f.write("def c := 1\r\n")
    with open(os.path.join(prepo, "Lost.lean"), "w", encoding="utf-8") as f:
        f.write("def lost := 1\n")
    os.makedirs(os.path.join(prepo, "Dir"))
    with open(os.path.join(prepo, "Dir", "In.lean"), "w", encoding="utf-8") as f:
        f.write("def inner := 1\n")
    os.symlink("A.lean", os.path.join(prepo, "Link.lean"))
    g(prepo, "-c", "core.autocrlf=false", "add", "A.lean", "Cr.lean", "Lost.lean", "Dir/In.lean", "Link.lean")
    g(prepo, "commit", "-q", "-m", "pin")
    rev = g(prepo, "rev-parse", "HEAD")
    lost = g(prepo, "rev-parse", f"{rev}:Lost.lean")
    # The checkout moves past the pin (HEAD is another commit), and one
    # pinned blob is lost.
    with open(os.path.join(prepo, "A.lean"), "w", encoding="utf-8") as f:
        f.write("def later := 1\n")
    g(prepo, "commit", "-q", "-am", "later")
    os.remove(os.path.join(prepo, ".git", "objects", lost[:2], lost[2:]))
    # A checkout without the pinned commit; a package directory that is no
    # Git checkout (Git must not look in an enclosing repository).
    subprocess.run(["git", "init", "-q", os.path.join(pk, "W")], check=True, env=genv)
    os.makedirs(os.path.join(pk, "N"))
    # A checkout whose .git is a file (--separate-git-dir), at the pin.
    subprocess.run(["git", "init", "-q", "--separate-git-dir", os.path.join(work, "sgit"), os.path.join(pk, "S")],
                   check=True, env=genv)
    with open(os.path.join(pk, "S", "A.lean"), "w", encoding="utf-8") as f:
        f.write("def sep := 1\n")
    g(os.path.join(pk, "S"), "add", "A.lean")
    g(os.path.join(pk, "S"), "commit", "-q", "-m", "pin")
    srev0 = g(os.path.join(pk, "S"), "rev-parse", "HEAD")
    # A target that is a directory in the tree, and one that is no UTF-8.
    os.makedirs(os.path.join(hdir, "T", "D.lean"))
    with open(os.path.join(hdir, "T", "B.lean"), "wb") as f:
        f.write(b"def b := \xff\n")
    # Symbolic links in the repository's tree, followed as the scratch
    # copy follows them: a linked file, and a file under a linked
    # directory; a regular file where a package checkout should be.
    os.symlink("H.lean", os.path.join(hdir, "T", "L.lean"))
    os.makedirs(os.path.join(work, "real"))
    with open(os.path.join(work, "real", "In.lean"), "w", encoding="utf-8") as f:
        f.write("def via := 1\n")
    os.symlink(os.path.join(work, "real"), os.path.join(hdir, "LD"))
    with open(os.path.join(pk, "F"), "w", encoding="utf-8") as f:
        f.write("")
    os.mkfifo(os.path.join(hdir, "T", "P.lean"))

    def pm(i, f, *hunks):
        return hm(i, *(hunks or [("x", "y")]), file=f)
    cases = [pm("at-pin", ".lake/packages/R/A.lean", ("def pinned := 1 -- \u27e8\u27e9\ndef two := 2\n", "")),
             pm("drifted", ".lake/packages/R/A.lean", ("def later := 1", "def later := 2")),
             pm("crpin", ".lake/packages/R/Cr.lean", ("def c := 1", "def c := 2")),
             pm("renamed", ".lake/packages/R/Gone.lean"), pm("dirent", ".lake/packages/R/Dir"),
             pm("lost", ".lake/packages/R/Lost.lean"), pm("link", ".lake/packages/R/Link.lean"),
             pm("nocommit", ".lake/packages/W/X.lean"), pm("nogit", ".lake/packages/N/X.lean"),
             pm("unbuilt", ".lake/packages/U/X.lean"), pm("stray", ".lake/packages/V/X.lean"),
             pm("treelink", "T/L.lean"), pm("sepgit", ".lake/packages/S/A.lean", ("def sep := 1", "")),
             pm("treedir", "T/D.lean"), pm("treebytes", "T/B.lean"), pm("after", "T/H.lean", ("def a := 7", "")),
             pm("viadir", "LD/In.lean", ("def via := 1", "")), pm("fifo", "T/P.lean"),
             pm("filepkg", ".lake/packages/F/X.lean")]
    sk, unp = {}, set()
    pins = {"R": rev, "U": "0" * 40, "W": "0" * 40, "N": rev, "S": srev0, "F": rev}
    errs = mc.hunk_errors(hdir, cases, source=mc.pinned_source(pins, sk, unp))

    def err(i, text=""):
        return any(e.startswith(i + ":") and text in e for e in errs)
    check("read_file: links are followed, as the scratch copy follows them (a file, a directory)",
          err("treelink", "occurs 0") and not err("viadir"))
    check("read_file: a directory, a FIFO or a non-UTF-8 target is reported, and the sweep goes on",
          err("treedir", "not a regular file") and err("fifo", "not a regular file")
          and err("treebytes", "cannot be read") and err("after", "occurs 0"))
    check("pinned_source: a package the manifest does not pin is reported", unp == {"V"})
    # With a Git too old to be kept from fetching, a checkout is still
    # validated before its blobs are skipped.
    real_ok = mc.git_no_fetch_ok
    try:
        mc.git_no_fetch_ok = lambda: False
        osk = {}
        os.makedirs(os.path.join(pk, "E", ".git"))
        # A checkout whose packed-refs Git rejects.
        prc = os.path.join(pk, "PR")
        # A packed-refs file (genv: the files ref backend). Ambiguity
        # warnings are off in its configuration; the probe turns them on.
        subprocess.run(["git", "init", "-q", prc], check=True, env=genv)
        g(prc, "config", "core.warnAmbiguousRefs", "false")
        g(prc, "commit", "-q", "--allow-empty", "-m", "pin")
        prrev = g(prc, "rev-parse", "HEAD")
        g(prc, "pack-refs", "--all")
        with open(os.path.join(prc, ".git", "packed-refs"), "w", encoding="utf-8") as f:
            f.write("garbage-line\n")
        # Every Git call on this path is a metadata probe with exactly these
        # arguments; a pin that is no full object ID of the checkout's
        # format (an expression, the other format's length, a JSON number)
        # is refused before any probe resolves it. Upper-case digits are a
        # full object ID.
        calls = []
        real_run = mc.subprocess.run

        def logged_run(cmd, *a, **k):
            calls.append(list(cmd))
            return real_run(cmd, *a, **k)

        def probes(pin, pkg="R", want="Git older"):
            del calls[:]
            osk.clear()
            mc.subprocess.run = logged_run
            try:
                errs = mc.hunk_errors(hdir, [pm("old-pin", f".lake/packages/{pkg}/A.lean")],
                                      source=mc.pinned_source(dict(pins, **{pkg: pin}), osk, set()))
            finally:
                mc.subprocess.run = real_run
            gitdir = os.path.join(pk, pkg, ".git")
            fmt = ["git", "--no-replace-objects", "--git-dir", gitdir, "rev-parse", "--show-object-format"]
            verify = ["git", "--no-replace-objects", "--git-dir", gitdir, "-c", "core.warnAmbiguousRefs=true",
                      "rev-parse", "--verify", pin]
            if want == "Git older":
                # Skipped, read as empty (the merge-path sweep drops it).
                return (calls == [fmt, verify] and all("occurs 0 times" in e for e in errs)
                        and "Git older" in osk.get(f".lake/packages/{pkg}/A.lean", ""))
            return calls == [fmt] and not osk and any(e.startswith("old-pin:") and want in e for e in errs)
        pin_refused = (probes("HEAD:Dir", want="not a full sha1 object ID")
                       and probes("a" * 64, want="not a full sha1 object ID")
                       and probes(123, want="not a full sha1 object ID")
                       and probes(rev.upper()))
        # A SHA-256 checkout, on a Git that can make one: its 64-digit pin
        # is accepted, a 40-digit one refused.
        s256 = os.path.join(pk, "S256")
        if subprocess.run(["git", "init", "-q", "--object-format=sha256", s256], env=genv,
                          capture_output=True).returncode == 0:
            g(s256, "commit", "-q", "--allow-empty", "-m", "pin")
            r256 = g(s256, "rev-parse", "HEAD")
            pin_refused = (pin_refused and len(r256) == 64 and probes(r256, "S256")
                           and probes(rev, "S256", want="not a full sha256 object ID"))
        osk.clear()
        oerrs = mc.hunk_errors(hdir, [pm("old-nogit", ".lake/packages/N/X.lean"),
                                      pm("old-broken", ".lake/packages/E/X.lean"),
                                      pm("old-refs", ".lake/packages/PR/X.lean"),
                                      pm("old-r", ".lake/packages/R/A.lean")],
                               source=mc.pinned_source(dict(pins, E=rev, PR=prrev), osk, set()))
    finally:
        mc.git_no_fetch_ok = real_ok
    check("pinned_source: with an old Git, a pin that is no full object ID of the checkout's format is refused "
          "(upper-case digits and SHA-256 accepted; only the two metadata probes run)", pin_refused)
    check("pinned_source: with an old Git, no .git, a broken one or corrupt packed-refs still fails, a checkout is skipped",
          any(e.startswith("old-nogit:") and "not a Git checkout" in e for e in oerrs)
          and any(e.startswith("old-broken:") and "rev-parse" in e for e in oerrs)
          and any(e.startswith("old-refs:") and "packed-refs" in e for e in oerrs)
          and "Git older" in osk.get(".lake/packages/R/A.lean", ""))
    if mc.git_no_fetch_ok():
        check("pinned_source: a hunk is checked at the pin (UTF-8 read as the tree is), not at HEAD",
              not err("at-pin") and err("drifted"))
        check("pinned_source: a file holding a CR at the pin is refused, as in the tree", err("crpin", "holds a CR"))
        check("pinned_source: a file the pin does not have, or has as a directory, is reported",
              err("renamed", "no file") and err("dirent", "no file"))
        check("pinned_source: a lost object, an absent commit and a non-checkout are reported with the reason",
              err("lost", "git cat-file") and err("nocommit", "git ls-tree") and err("nogit", "not a Git checkout"))
        check("pinned_source: a symbolic link at the pin is refused", err("link", "symbolic link"))
        check("pinned_source: a checkout whose .git is a file is read", not err("sepgit"))
        check("pinned_source: a regular file where the checkout should be is reported", err("filepkg", "not a directory"))
        check("pinned_source: only a package with no checkout is skipped, with that reason",
              sk == {".lake/packages/U/X.lean": "no package checkout"})
        # A partial clone: the lookup of a blob it lacks fetches nothing
        # from its promisor remote, and fails.
        src = os.path.join(work, "src")
        subprocess.run(["git", "init", "-q", src], check=True, env=genv)
        with open(os.path.join(src, "A.lean"), "w", encoding="utf-8") as f:
            f.write("def a := 1\n")
        g(src, "add", "A.lean")
        g(src, "commit", "-q", "-m", "pin")
        srev = g(src, "rev-parse", "HEAD")
        origin = os.path.join(work, "origin")
        subprocess.run(["git", "init", "-q", "--bare", origin], check=True, env=genv)
        g(src, "push", "-q", origin, f"{srev}:refs/heads/main")
        g(origin, "config", "uploadpack.allowFilter", "true")
        os.makedirs(os.path.join(work, "pc", ".lake", "packages"))
        part = os.path.join(work, "pc", ".lake", "packages", "P")
        subprocess.run(["git", "clone", "-q", "--no-checkout", "--filter=blob:none", "file://" + origin, part],
                       check=True, env=genv, capture_output=True)
        ablob = g(part, "rev-parse", f"{srev}:A.lean")
        perrs = mc.hunk_errors(os.path.join(work, "pc"), [pm("partial", ".lake/packages/P/A.lean")],
                               source=mc.pinned_source({"P": srev}, {}, set()))
        still = subprocess.run(["git", "-C", part, "cat-file", "-e", ablob], env=genv, capture_output=True)
        check("pinned_source: a partial clone's missing blob is not fetched, and is reported",
              any(e.startswith("partial:") for e in perrs) and still.returncode != 0)
    else:
        check("pinned_source: with a Git older than 2.45 no package file is read (it could fetch), and said so",
              "Git older" in sk.get(".lake/packages/R/A.lean", ""))
    # The repository's files the scratch copy holds: a file under a
    # tracked link to a directory is not one of them, so it is missing
    # for the merge-path check as for the run.
    trepo = os.path.join(work, "trepo")
    os.makedirs(os.path.join(trepo, "real"))
    with open(os.path.join(trepo, "real", "In.lean"), "w", encoding="utf-8") as f:
        f.write("def via := 1\n")
    os.symlink("real", os.path.join(trepo, "LD"))
    with open(os.path.join(trepo, "c\rr.lean"), "w", encoding="utf-8") as f:
        f.write("def cr := 1\n")
    subprocess.run(["git", "init", "-q", trepo], check=True, env=genv)
    g(trepo, "add", "real/In.lean", "LD", "c\rr.lean")
    tlist = mc.copied_files(trepo, env=genv)
    check("copied_files: a path with a carriage return is listed exactly", "c\rr.lean" in tlist)
    # An archive extracted in an ignored directory of a checkout is no
    # checkout of its own: its files are read as they are.
    inner = os.path.join(trepo, "ign")
    os.makedirs(inner)
    with open(os.path.join(trepo, ".gitignore"), "w", encoding="utf-8") as f:
        f.write("ign/\n")
    check("copied_files: a tree inside another checkout, not its top, is no checkout (None)",
          mc.copied_files(inner, env=genv) is None and mc.copied_files(trepo, env=genv) is not None)
    terrs = mc.hunk_errors(trepo, [pm("linked-dir", "LD/In.lean", ("def via := 1", "")),
                                   pm("real", "real/In.lean", ("def via := 1", ""))],
                           source=mc.pinned_source({}, {}, set(), copied=mc.copied_files(trepo, env=genv)))
    check("pinned_source: with the copied files, a file under a tracked directory link is missing, as in the run",
          any(e.startswith("linked-dir:") and "no file" in e for e in terrs)
          and not any(e.startswith("real:") for e in terrs))
    # A checkout whose files Git cannot list (a corrupt index) stops,
    # rather than falling back to the files as they are.
    with open(os.path.join(trepo, ".git", "index"), "wb") as f:
        f.write(b"corrupt")
    try:
        mc.copied_files(trepo, env=genv)
        corrupt_stops = False
    except SystemExit as e:
        if isinstance(e, mc.Stopped):  # a stop signal's, not the check's
            raise
        corrupt_stops = True
    check("copied_files: a checkout whose index is corrupt stops the check", corrupt_stops)
    # So does one whose configuration Git rejects (it cannot even be
    # inspected), rather than being taken for an archive.
    bad = os.path.join(work, "badcfg")
    subprocess.run(["git", "init", "-q", bad], check=True, env=genv)
    with open(os.path.join(bad, ".git", "config"), "w", encoding="utf-8") as f:
        f.write("[core\n")
    try:
        mc.copied_files(bad, env=genv)
        badcfg_stops = False
    except SystemExit as e:
        if isinstance(e, mc.Stopped):  # a stop signal's, not the check's
            raise
        badcfg_stops = True
    check("copied_files: a checkout Git cannot inspect (malformed configuration) stops the check", badcfg_stops)
    # A nested tree whose .git is broken (an empty directory, a dangling
    # link) inside a healthy checkout: Git would list the enclosing
    # checkout; the check stops instead.
    outer = os.path.join(work, "outer")
    subprocess.run(["git", "init", "-q", outer], check=True, env=genv)
    with open(os.path.join(outer, "O.lean"), "w", encoding="utf-8") as f:
        f.write("-- outer\n")
    nested_stops = mc.copied_files(outer, env=genv) == ["O.lean"]
    nested = os.path.join(outer, "nested")
    os.makedirs(os.path.join(nested, ".git"))
    nested2 = os.path.join(outer, "nested2")
    os.makedirs(nested2)
    os.symlink(os.path.join(outer, "missing-gitdir"), os.path.join(nested2, ".git"))
    for n in (nested, nested2):
        try:
            mc.copied_files(n, env=genv)
            nested_stops = False
        except SystemExit as e:
            if isinstance(e, mc.Stopped):  # a stop signal's, not the check's
                raise
            pass
    check("copied_files: a nested tree with a broken .git (empty directory, dangling link) stops the check",
          nested_stops)
    # A worktree set by GIT_DIR and GIT_WORK_TREE, with no .git of its own,
    # is a checkout, listed by Git.
    ext_wt = os.path.join(work, "extwt")
    os.makedirs(ext_wt)
    with open(os.path.join(ext_wt, "W.lean"), "w", encoding="utf-8") as f:
        f.write("-- w\n")
    ext_gd = os.path.join(work, "ext.git")
    subprocess.run(["git", "init", "-q", "--bare", ext_gd], check=True, env=genv)
    xenv = dict(genv, GIT_DIR=ext_gd, GIT_WORK_TREE=ext_wt)
    check("copied_files: a worktree set by GIT_DIR and GIT_WORK_TREE is listed",
          mc.copied_files(ext_wt, env=xenv) == ["W.lean"])
    with open(os.path.join(ext_gd, "config"), "w", encoding="utf-8") as f:
        f.write("[core\n")
    try:
        mc.copied_files(ext_wt, env=xenv)
        ext_stops = False
    except SystemExit as e:
        if isinstance(e, mc.Stopped):  # a stop signal's, not the check's
            raise
        ext_stops = True
    try:
        mc.copied_files(ext_wt, env=dict(genv, GIT_DIR=""))
        ext_stops = False
    except SystemExit as e:
        if isinstance(e, mc.Stopped):  # a stop signal's, not the check's
            raise
        pass
    # GIT_WORK_TREE alone, naming the enclosing checkout: no archive.
    plain = os.path.join(outer, "plain")
    os.makedirs(plain)
    try:
        mc.copied_files(plain, env=dict(genv, GIT_WORK_TREE=outer))
        ext_stops = False
    except SystemExit as e:
        if isinstance(e, mc.Stopped):  # a stop signal's, not the check's
            raise
        pass
    check("copied_files: a worktree set by GIT_DIR and GIT_WORK_TREE whose Git directory is malformed, "
          "an empty GIT_DIR, or GIT_WORK_TREE naming another tree, stops the check", ext_stops)
    # A checkout whose directory name ends in a newline is a checkout.
    nl = os.path.join(work, "nl\n")
    subprocess.run(["git", "init", "-q", nl], check=True, env=genv)
    with open(os.path.join(nl, "N.lean"), "w", encoding="utf-8") as f:
        f.write("def n := 1\n")
    g(nl, "add", "N.lean")
    check("copied_files: a checkout whose path ends in a newline is listed", mc.copied_files(nl, env=genv) == ["N.lean"])
    # A package directory that cannot be reached is reported, not skipped.
    locked = os.path.join(work, "locked")
    os.makedirs(os.path.join(locked, ".lake", "packages", "L"))
    os.chmod(os.path.join(locked, ".lake", "packages"), 0)
    try:
        lerrs = mc.hunk_errors(locked, [pm("locked", ".lake/packages/L/X.lean")],
                               source=mc.pinned_source({"L": rev}, lsk := {}, set()))
        if os.geteuid() != 0:
            check("pinned_source: an unreachable package checkout is reported, not skipped",
                  any(e.startswith("locked:") and "cannot be reached" in e for e in lerrs) and lsk == {})
    finally:
        os.chmod(os.path.join(locked, ".lake", "packages"), 0o755)
    head_after = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True, encoding="utf-8", errors="replace",
                                env=mc.git_env())
    check("pinned_source: the fixtures leave the repository's HEAD as it was",
          head_after.returncode == head_before.returncode and head_after.stdout == head_before.stdout)

    # drop_test_metadata unlinks each named test module's ilean, ilean
    # hash and trace in a copy (read-only ones too, as cache hardlinks
    # would be) and refuses the source checkout.
    META = (".ilean", ".ilean.hash", ".trace")

    def metadata(base, *tfiles):
        return [mc.ilean_path(base, t)[:-len(".ilean")] + ext for t in tfiles for ext in META]
    dm = os.path.join(work, "dm")
    for path in metadata(dm, "T/H.lean", "T/G.lean"):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write("{}")
        os.chmod(path, 0o444)
    mc.drop_test_metadata(dm, [dict(test=("T/H.lean", "t")), dict(test=("T/G.lean", "v"))])
    check("drop_test_metadata: unlinks every named module's ilean, ilean hash and trace, read-only ones too",
          not any(os.path.exists(p) for p in metadata(dm, "T/H.lean", "T/G.lean")))
    fake_root = os.path.join(work, "checkout")  # stands in for the source checkout, with sentinels
    il = mc.ilean_path(fake_root, "T/H.lean")
    os.makedirs(os.path.dirname(il))
    for ext in (".ilean", ".trace"):
        with open(il[:-len(".ilean")] + ext, "w", encoding="utf-8") as f:
            f.write("{}")
    saved_root, mc.ROOT = mc.ROOT, fake_root
    try:
        mc.drop_test_metadata(os.path.join(fake_root, "T", ".."), [dict(test=("T/H.lean", "t"))])
        refused = False
    except mc.CopyError:
        refused = True
    finally:
        mc.ROOT = saved_root
    check("drop_test_metadata: refuses the source checkout, leaving its files",
          refused and os.path.exists(il) and os.path.exists(il[:-len(".ilean")] + ".trace"))

    # --- The driver: a package's hunks are checked after the baseline
    #     build (a stub, which checks the package out at its pin, here
    #     rewriting the target), and a stale one stops the run (status 2)
    #     before any mutant.
    dtree = os.path.join(work, "dtree")
    os.makedirs(os.path.join(dtree, "T"))
    os.makedirs(os.path.join(dtree, ".lake", "packages", "D"))
    with open(os.path.join(dtree, "T", "H.lean"), "w", encoding="utf-8") as f:
        f.write("theorem t : True := trivial\ntheorem u : True := trivial\n")
    with open(os.path.join(dtree, "T", "G.lean"), "w", encoding="utf-8") as f:
        f.write("\ntheorem t : True := trivial\n")  # T.H's `t` again, on another line
    with open(os.path.join(dtree, "T", "F.lean"), "w", encoding="utf-8") as f:
        f.write("def f := 1\n")
    with open(os.path.join(dtree, ".lake", "packages", "D", "X.lean"), "w", encoding="utf-8") as f:
        f.write("def before := 1\n")
    with open(os.path.join(dtree, "lakefile.toml"), "w", encoding="utf-8") as f:
        f.write('name = "d"\n[[lean_lib]]\nname = "T"\n')
    calls = []
    saved = (mc.make_copy, mc.run, mc.check, mc.MUTATIONS)

    builds, stub = [], dict(rc=0, ilean=True, reach={})
    for path in metadata(dtree, "T/H.lean", "T/G.lean"):  # an earlier build's, which the baseline must not read
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write("{}")

    def fake_run(cmd, cwd, tmpdir=None):
        calls.append(cmd[:2])
        if cmd[:2] == ["lake", "env"]:  # env_report: T.H and T.G import T.F, which imports the package's X
            r = {"X": [], "T.F": ["X"], "T.H": ["T.F"], "T.G": ["T.F"]}
            with open(cmd[6], "w", encoding="utf-8") as f:
                json.dump({"modules": {m: dict(imports=i, import_flags=[f"{x} exported=false all=false meta=false" for x in i],
                                               entries=[],
                                               syntax_constants=[], parsers=[], commands=[],
                                               roots=list(stub["reach"].get(m, {})),
                                               reach={k: {"modules": v, "hash": "0"}
                                                      for k, v in stub["reach"].get(m, {}).items()})
                                       for m, i in r.items()}}, f)
            return 0, ""
        if cmd[:2] == ["lake", "build"]:
            builds.append((cmd, [os.path.relpath(p, cwd) for p in metadata(cwd, "T/H.lean", "T/G.lean")
                                 if os.path.exists(p)]))
            if stub["rc"] or not stub["ilean"]:
                return stub["rc"], "stub"
            with open(os.path.join(cwd, ".lake", "packages", "D", "X.lean"), "w", encoding="utf-8") as f:
                f.write("def pinned := 1\n")
            for mod, decls in [("T.H", {"t": [0, 0, 0, 27, 0, 8, 0, 9], "u": [1, 0, 1, 27, 1, 8, 1, 9]}),
                               ("T.G", {"t": [1, 0, 1, 27, 1, 8, 1, 9]})]:
                if mod in cmd:  # what building the module writes
                    il = mc.ilean_path(cwd, mod.replace(".", "/") + ".lean")
                    os.makedirs(os.path.dirname(il), exist_ok=True)
                    with open(il, "w", encoding="utf-8") as f:
                        json.dump({"version": 6, "directImports": [], "module": mod, "references": [], "decls": decls}, f)
        return 0, ""
    try:
        mc.make_copy = lambda dest: shutil.copytree(dtree, dest, symlinks=True)
        mc.run = fake_run
        mc.check = lambda *a: calls.append(["mutant"]) or (a[2], "KILLED", "", 0)
        calls.clear()
        mc.MUTATIONS = [dict(id="r", file="T/F.lean", hunks=[("def gone", "")], test=("T/H.lean", "t"), what="")]
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = mc.main(["r"])
        check("main: a stale repository hunk stops the run before the baseline build (status 2), naming it",
              rc == 2 and ["lake", "build"] not in calls and ["mutant"] not in calls
              and "setup error: r: hunk occurs 0 times in T/F.lean" in err.getvalue())
        calls.clear()
        dropped = []
        saved_drop = mc.drop_test_metadata
        mc.drop_test_metadata = lambda *a: dropped.append(1)
        mc.MUTATIONS = [dict(id="sf", file="T/H.lean", hunks=[("theorem u", "theorem u")], test=("T/H.lean", "t"),
                             what="")]
        err = io.StringIO()
        try:
            with contextlib.redirect_stderr(err):
                rc = mc.main(["sf"])
        finally:
            mc.drop_test_metadata = saved_drop
        check("main: a mutation of its named test's own file stops the run before metadata removal and the "
              "baseline build (status 2), naming it",
              rc == 2 and ["lake", "build"] not in calls and dropped == []
              and "setup error: sf changes its named test's own file T/H.lean" in err.getvalue())
        calls.clear()
        saved_sd, saved_mk = mc.scratch_dir, mc.make_copy
        refusals = []
        for rid in sorted(mc.RESERVED_IDS):
            began = []
            mc.scratch_dir = lambda *a, **k: began.append("scratch") or saved_sd(*a, **k)
            mc.make_copy = lambda dest: began.append("copy")
            mc.MUTATIONS = [dict(id=rid, file="T/F.lean", hunks=[("def f", "def f")], test=("T/H.lean", "t"), what="")]
            try:
                mc.main([rid])
                refused = ""
            except mc.Stopped:
                raise  # a stop, not the refusal
            except SystemExit as e:
                refused = str(e.code)
            finally:
                mc.scratch_dir, mc.make_copy = saved_sd, saved_mk
            refusals.append(f"may not be named {rid}" in refused and calls == [] and began == [])
        check("main: a mutation named like the run's own scratch (" + ", ".join(sorted(mc.RESERVED_IDS)) + ") is refused "
              "before any scratch, copy or command", refusals == [True] * len(mc.RESERVED_IDS) and mc.RESERVED_IDS == {"base", "tmp"})
        calls.clear()
        stub["ilean"] = False
        mc.MUTATIONS = [dict(id="g", file="T/F.lean", hunks=[("def f", "def f")], test=("T/H.lean", "t"), what="")]
        err = io.StringIO()
        seen_ct, works = [], []
        mc.run = lambda *a, **k: seen_ct.append([(d, os.path.isdir(d)) for d in mc._CHILD_TMP]) or fake_run(*a, **k)
        mc.scratch_dir = lambda *a, **k: works.append(saved_sd(*a, **k)) or works[-1]
        mc.make_copy = lambda dest: seen_ct.append([(d, os.path.isdir(d)) for d in mc._CHILD_TMP]) or saved_mk(dest)
        try:
            with contextlib.redirect_stderr(err):
                rc = mc.main(["g"])
        finally:
            mc.run, mc.scratch_dir, mc.make_copy = fake_run, saved_sd, saved_mk
        want_ct = [(os.path.join(works[0], "tmp"), True)] if len(works) == 1 else None
        check("main: the baseline copy and every command it runs see exactly its work/tmp registered (and made) for "
              "children's TMPDIR, cleared on return",
              len(seen_ct) >= 2 and all(c == want_ct for c in seen_ct) and mc._CHILD_TMP == [])
        check("main: a named test whose ilean is missing after a baseline build that passes stops the run, "
              "before any mutant (status 2), saying which",
              rc == 2 and ["lake", "build"] in calls and ["mutant"] not in calls
              and "setup error: T/H.lean: " in err.getvalue() and "H.ilean cannot be read" in err.getvalue())
        calls.clear()
        saved_drop = mc.drop_test_metadata

        def bad_drop(base, muts):
            raise PermissionError(13, "Permission denied", "x.ilean")
        mc.drop_test_metadata = bad_drop
        err = io.StringIO()
        try:
            with contextlib.redirect_stderr(err):
                rc = mc.main(["g"])
        finally:
            mc.drop_test_metadata = saved_drop
        check("main: an earlier ilean that cannot be removed stops the run before the baseline build (status 2), "
              "saying why",
              rc == 2 and ["lake", "build"] not in calls
              and "cannot remove a named test's earlier ilean or trace" in err.getvalue()
              and "Permission denied" in err.getvalue() and "x.ilean" in err.getvalue())
        stub.update(rc=1, ilean=True)
        calls.clear()
        ranges_called = []
        saved_tr = mc.test_ranges
        mc.test_ranges = lambda *a: ranges_called.append(1) or saved_tr(*a)
        try:
            rc = mc.main(["g"])
        finally:
            mc.test_ranges = saved_tr
        check("main: a failed baseline build stops the run (status 1), before the ranges and any mutant",
              rc == 1 and ranges_called == [] and ["mutant"] not in calls)
        stub["rc"] = 0
        calls.clear()
        builds.clear()
        ranges_called.clear()
        os.makedirs(os.path.join(dtree, "tests", "lean", "T"), exist_ok=True)
        shutil.copy(os.path.join(dtree, "T", "H.lean"), os.path.join(dtree, "tests", "lean", "T", "H.lean"))
        err = io.StringIO()
        calls.clear()
        mc.MUTATIONS = [dict(id="both", file="T/F.lean", hunks=[("def f", "def f")], test=("T/H.lean", "t"), what="")]
        with contextlib.redirect_stderr(err):
            rc = mc.main(["both"])
        check("main: a named test file whose module has another source (under tests/lean/) stops the run before "
              "the baseline build (status 2), naming both",
              rc == 2 and ["lake", "build"] not in calls
              and "T/H.lean and tests/lean/T/H.lean are both sources of the module T.H" in err.getvalue())
        shutil.rmtree(os.path.join(dtree, "tests"))
        for tpath in ("T/Gone.lean", "T.H.lean", "T/H.txt"):  # missing; another module's alias; no .lean
            if tpath != "T/Gone.lean":  # these exist: only their names are wrong
                with open(os.path.join(dtree, tpath), "w", encoding="utf-8") as f:
                    f.write("theorem t : True := trivial\n")
            calls.clear()
            builds.clear()
            ranges_called.clear()
            mc.MUTATIONS = [dict(id="gone", file="T/F.lean", hunks=[("def f", "def f")], test=(tpath, "t"),
                                 what="")]
            err = io.StringIO()
            mc.test_ranges = lambda *a: ranges_called.append(1) or saved_tr(*a)
            try:
                with contextlib.redirect_stderr(err):
                    rc = mc.main(["gone"])
            finally:
                mc.test_ranges = saved_tr
            check(f"main: a named test file {tpath} that is no existing `.lean` source of its module stops the run "
                  f"before the baseline build (status 2), naming it",
                  rc == 2 and builds == [] and ["mutant"] not in calls and ranges_called == []
                  and f"the named test file {tpath} is not an existing `.lean` source" in err.getvalue())
        calls.clear()
        err = io.StringIO()
        mc.MUTATIONS = [dict(id="alias", file="T/./H.lean", hunks=[("theorem u", "theorem u")],
                             test=("T/H.lean", "t"), what="")]
        with contextlib.redirect_stderr(err):
            rc = mc.main(["alias"])
        check("setup_errors: a named test's path not in normal form is a setup error, naming it",
              any("the path T/./H.lean is not in normal form" in e for e in mc.setup_errors(
                  dtree, [dict(id="a2", file="T/F.lean", hunks=[], test=("T/./H.lean", "t"))], built=False)))
        for bad_path in ("../dtree/T/H.lean", "T//H.lean", "T/H.lean/", "/T/H.lean"):
            check(f"setup_errors: the mutation path {bad_path} is a setup error",
                  any(f"the path {bad_path} is not in normal form" in e for e in mc.setup_errors(
                      dtree, [dict(id="a3", file=bad_path, hunks=[], test=("T/H.lean", "t"))], built=False)))
        check("main: a mutation path not in normal form stops the run before the baseline build (status 2), "
              "naming it",
              rc == 2 and ["lake", "build"] not in calls and "the path T/./H.lean is not in normal form" in err.getvalue())
        calls.clear()
        mc.MUTATIONS = [dict(id="n", file="T/F.lean", hunks=[("def f", "def f")], test=("T/H.lean", "gone"),
                             what="")]
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = mc.main(["n"])
        check("main: a named test missing from its file stops the run after the baseline build (status 2), "
              "naming it",
              rc == 2 and ["lake", "build"] in calls and ["mutant"] not in calls
              and "setup error: no recorded range for gone in T/H.lean's ilean" in err.getvalue())
        calls.clear()
        builds.clear()
        seen = []
        seen_reps = []

        def fake_check(*a):
            seen.append((a[2]["id"], a[5]))
            t = mc.module_of(a[2]["test"][0])
            # the baseline's reports reach the worker, its test's among them (r25's P2-2)
            seen_reps.append(isinstance(a[6], dict) and t in a[6] and t in a[6][t])
            return a[2], "KILLED", "", 0
        mc.check = fake_check
        mc.MUTATIONS = [dict(id="k1", file="T/F.lean", hunks=[("def f", "def f")], test=("T/H.lean", "t"), what=""),
                        dict(id="k2", file="T/F.lean", hunks=[("def f", "def f")], test=("T/H.lean", "u"), what=""),
                        dict(id="k3", file="T/F.lean", hunks=[("def f", "def f")], test=("T/G.lean", "t"), what="")]
        rc = mc.main(["k1", "k2", "k3"])
        check("main: the baseline builds every test module, each one's earlier ilean, ilean hash and trace "
              "removed first, and each mutant gets its own test's range (by file and name: two files' `t`)",
              rc == 0 and builds == [(["lake", "build", "T.G", "T.H"], [])]
              and sorted(seen) == [("k1", ((1, 0), (1, 27))), ("k2", ((2, 0), (2, 27))), ("k3", ((2, 0), (2, 27)))])
        check("main: each worker gets the baseline's reports, with its own test's (r25's P2-2)",
              len(seen_reps) == 3 and all(seen_reps))
        mc.check = lambda *a: calls.append(["mutant"]) or (a[2], "KILLED", "", 0)
        for hunk, want in [("def pinned := 1", 0), ("def before := 1", 2)]:
            calls.clear()
            mc.MUTATIONS = [dict(id="d", file=".lake/packages/D/X.lean", hunks=[(hunk, "")], test=("T/H.lean", "t"),
                                 what="")]
            rc = mc.main(["d"])
            check(f"main: a package hunk {'at' if want == 0 else 'off'} the pin the build checks out "
                  f"{'runs' if want == 0 else 'stops the run after the build, before any mutant (status 2)'}",
                  rc == want and ["lake", "build"] in calls
                  and (["mutant"] in calls) == (want == 0))
        # A parser in T.F whose code reaches the package's mutated X: refused
        # after the baseline build (env_report), before any mutant.
        calls.clear()
        stub["reach"] = {"T.F": {"T.F.markTac": ["T.F", "X"]}}
        mc.MUTATIONS = [dict(id="d", file=".lake/packages/D/X.lean", hunks=[("def pinned := 1", "")],
                             test=("T/H.lean", "t"), what="")]
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = mc.main(["d"])
        check("main: a parser between the mutated module and the test that reaches it stops the run after the "
              "baseline build (status 2), before any mutant, naming both",
              rc == 2 and calls.index(["lake", "build"]) < calls.index(["lake", "env"]) and ["mutant"] not in calls
              and "setup error: d: T.F.markTac, a parser, macro, elaborator or initializer of T.F, can run code of X"
              in err.getvalue())
        stub["reach"] = {}
        calls.clear()
        os.makedirs(os.path.join(dtree, "U"), exist_ok=True)
        with open(os.path.join(dtree, "U", "H.lean"), "w", encoding="utf-8") as f:
            f.write("theorem t : True := trivial\n")
        mc.MUTATIONS = [dict(id="u", file="T/F.lean", hunks=[("def f", "def f")], test=("U/H.lean", "t"), what="")]
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = mc.main(["u"])
        check("main: a named test file in no library of lakefile.toml stops the run before the baseline build "
              "(status 2), naming it",
              rc == 2 and ["lake", "build"] not in calls
              and "the named test file U/H.lean is in no library of lakefile.toml" in err.getvalue())
    finally:
        mc.make_copy, mc.run, mc.check, mc.MUTATIONS = saved

    # --- Every mutation's hunks apply: the repository's files as checked
    #     out, a package's at the manifest's pin (its Git blob, whatever
    #     revision the package's checkout is at now), so that the check
    #     needs no Lean build; a package with no checkout, or every
    #     package with a Git too old to be kept from fetching, is skipped,
    #     and the reason said; any other failed lookup fails.
    import json  # noqa: E402
    with open(os.path.join(ROOT, "lake-manifest.json"), encoding="utf-8") as f:
        pins = {p["name"]: p.get("rev") for p in json.load(f)["packages"]}
    skipped, unpinned = {}, set()
    # Without a Git checkout (an extracted archive), the repository's files
    # are read as they are, and said so.
    rcopied = mc.copied_files(ROOT)
    drift = mc.hunk_errors(ROOT, mc.MUTATIONS, source=mc.pinned_source(pins, skipped, unpinned, copied=rcopied))
    skipped_ids = {m["id"] for m in mc.MUTATIONS if m["file"] in skipped}
    drift = [e for e in drift if e.split(":", 1)[0] not in skipped_ids]  # read as empty: not checked
    for e in drift:
        check("hunk_errors: a hunk does not apply: " + e, False)
    for n in sorted(unpinned):
        check(f"hunk_errors: a mutation names the package {n}, which lake-manifest.json does not pin", False)
    npkg = sum(1 for m in mc.MUTATIONS if mc.in_package(m["file"]))
    check(f"hunk_errors: every mutation's hunks apply ({len(mc.MUTATIONS)} mutations, {npkg} in packages at their "
          f"pins; files skipped: {', '.join(f'{f} ({r})' for f, r in sorted(skipped.items())) or 'none'}"
          f"{'; no Git checkout, so the files as they are, not the scratch copy' if rcopied is None else ''})",
          drift == [] and not unpinned)

    # --- No root-package `.lean` file evaluates code while it is built,
    #     but EVAL_EXEMPT's (env_errors's static reach cannot see it).
    evbad = mc.eval_errors(ROOT, rcopied if rcopied is not None else
                           [os.path.relpath(os.path.join(d, f), ROOT) for d, _, fs in os.walk(ROOT)
                            if not os.path.relpath(d, ROOT).split(os.sep)[0] in (".lake", ".git") for f in fs])
    check(f"eval_errors: no line of a `.lean` file holds {', '.join(mc.EVAL_WORDS)} (raw substrings; `run_tac` is "
          f"not checked, #507) but the {len(mc.EVAL_EXEMPT)} listed in EVAL_EXEMPT", evbad == [])
    for e in evbad:
        check("eval_errors: " + e, False)

    # --- Every registered mutation passes env_errors on the built tree:
    #     no parser, macro, elaborator or initializer between its module
    #     and its test reaches its module. Needs the build (tests/run.sh
    #     runs after `lake build`); with Lake's artifact cache the modules'
    #     .olean files are restored into .lake/build first (Lake's own
    #     hard links), since `lean --run` finds modules there.
    tmods = sorted({mc.module_of(m["test"][0]) for m in mc.MUTATIONS})
    import time  # noqa: E402
    t_env = time.time()
    try:
        # In a session of its own (mc.child), so a stop signal ends `lake` and the `lean` it starts (#779).
        with mc.child(lambda: subprocess.Popen(["lake", "build", *tmods], cwd=ROOT, stdout=subprocess.PIPE,
                                               stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace",
                                               env=dict(os.environ, LAKE_RESTORE_ARTIFACTS="true", TMPDIR=work),
                                               start_new_session=True)) as rb:
            rb_out, _ = rb.communicate()
        rb_rc = rb.returncode
    except OSError as e:  # r11's P2-6
        rb_rc, rb_out = None, f"`lake` could not be started: {e}"
    check(f"env_errors: the {len(tmods)} test modules are built, their .olean files in .lake/build"
          f"{'' if rb_rc == 0 else ': ' + rb_out[-2000:]}", rb_rc == 0)
    envrep = {}
    if rb_rc != 0:  # r12's P3: the modules on disk may be an older build's
        envbad = ["not checked: the test modules could not be built"]
    else:
        try:
            reps = mc.env_reports(ROOT, tmods)
            envbad = mc.env_errors(ROOT, reps, mc.MUTATIONS)
            envrep = {m: r for rep in reps.values() for m, r in rep.items()}
        except mc.EnvError as e:
            envbad = [str(e)]
    nroots = sum(len(r["reach"]) for m, r in envrep.items() if mc.root_module(ROOT, m))
    check(f"env_errors: no registered mutation's module is reached by parser, macro, elaborator or initializer "
          f"code between it and its test ({len(mc.MUTATIONS)} mutations, {len(envrep)} modules, {nroots} such "
          f"constants in the repository's; {time.time() - t_env:.0f}s)", envbad == [])
    for e in envbad[:50]:
        check("env_errors: " + e, False)
    # Every registered named test has one range in the restored build (r23's
    #     P3: a stale name is otherwise found only by a mutation run).
    rbad = ["not checked: the test modules could not be built"] if rb_rc != 0 else mc.test_ranges(ROOT, mc.MUTATIONS)[1]
    check(f"test_ranges: every registered named test has one range in the build", rbad == [])
    for e in rbad[:50]:
        check("test_ranges: " + e, False)
finally:
    mc.remove_scratch(work)



def finish():
    print(f"mutation-check: {nresults} results")
    return 1 if fails else 0


sys.exit(mc.exit_status(finish))  # a stop by the time the output is flushed: 128 plus its number (#779)
