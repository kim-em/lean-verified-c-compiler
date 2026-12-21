"""The scanner of scripts/check-novol-sites.sh (which documents the policy).

Lexes each file with scripts/audit_source.py's `strip` (nested block
comments, line comments, ordinary, interpolated and raw strings, character
literals, «quoted» identifiers and `name literals are removed, newlines
kept), then reports, outside ALLOWED, every forbidden token in what is left:

  * an identifier beginning `NoVolMem` or `noVolMem_` (qualified or not:
    `IR.NoVolMem`, `noVolMem_loadV`), but not one merely containing it
    (`myNoVolMem`);
  * the identifier `novol_init_of`, exactly (`novol_init_of'` is another);
  * a `.novol` field token, whatever its receiver (`hinv.novol`,
    `(hinv).novol`, `hinv |>.novol`, `hinv'.novol`, `InvAt.novol`), with
    Lean's identifier boundary after it (`h.novol'` and `h.novol?` are other
    fields), except when the name component before it is exactly
    `SettingAt` (`SettingAt.novol hS`, `Lower.SettingAt.novol hS`): that
    field is the programs' objects' no-volatile fact, not the memory's.

Usage: python3 -I scripts/novol_sites.py BASE LIST
LIST holds NUL-terminated paths relative to BASE. Exit 0 if no file has a
forbidden token, 1 if one has, 2 if a file cannot be read or LIST is empty.
"""
import importlib.util
import os
import re
import sys

_here = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("audit_source", os.path.join(_here, "audit_source.py"))
audit_source = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(audit_source)

ALLOWED = {
    "VerifiedCC/IR/Instr/Sem.lean",          # the definition of NoVolMem
    "VerifiedCC/Proof/Lower/NoVol.lean",     # steps keep it
    "VerifiedCC/Proof/Lower/VolFree.lean",   # the startup memory has it
    "VerifiedCC/Proof/Lower/StmtAt.lean",    # the initial state's InvAt
    "VerifiedCC/Proof/Lower/Rel.lean",       # InvAt, and the sites' facts from it
    "VerifiedCC/Proof/Lower/InvStep.lean",   # InvAt along C's steps
    "VerifiedCC/Proof/Lower/SimEnv.lean",    # InvAt across the environment's steps
    "VerifiedCC/Proof/Lower/SimRet.lean",    # InvAt across returns
}

_B = r"[\w'!?]"  # characters of a Lean identifier component
TOKENS = [
    re.compile(rf"(?<!{_B})(?:NoVolMem|noVolMem_){_B}*"),
    re.compile(rf"(?<!{_B})novol_init_of(?!{_B})"),
    re.compile(rf"\.novol(?!{_B})"),
]
# The one exempt spelling: `.novol` right after the component `SettingAt`.
EXEMPT = re.compile(rf"(?<!{_B})SettingAt(?=\.novol(?!{_B}))")


def scan(src):
    code = audit_source.strip(src)
    exempt = {m.end() for m in EXEMPT.finditer(code)}
    hits = []
    for tok in TOKENS:
        for m in tok.finditer(code):
            if tok is TOKENS[2] and m.start() in exempt:
                continue
            hits.append((code.count("\n", 0, m.start()) + 1, m.group(0)))
    return sorted(hits)


def main(base, listfile):
    try:
        with open(listfile, "rb") as f:
            raw = f.read()
    except OSError as e:
        print(f"check-novol-sites: cannot read the file list: {e}", file=sys.stderr)
        return 2
    files = [p.decode("utf-8") for p in raw.split(b"\0") if p]
    if not files:
        print("check-novol-sites: no Lean files to check", file=sys.stderr)
        return 2
    bad = 0
    for f in files:
        if f in ALLOWED:
            continue
        try:
            with open(os.path.join(base, f), encoding="utf-8") as h:
                src = h.read()
        except OSError as e:
            print(f"check-novol-sites: cannot read {f}: {e}", file=sys.stderr)
            return 2
        for ln, tok in scan(src):
            print(f"check-novol-sites: {f}:{ln}: `{tok}` outside the invariant's files; "
                  "use VolAccAt or LocalNoVol (VolAccess.lean)", file=sys.stderr)
            bad = 1
    if bad == 0:
        print(f"check-novol-sites: {len(files)} files, no NoVolMem*, noVolMem_*, novol_init_of "
              "or .novol token (but SettingAt.novol) outside the allowlist")
    return bad


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("usage: novol_sites.py BASE LIST", file=sys.stderr)
        sys.exit(2)
    sys.exit(main(sys.argv[1], sys.argv[2]))
