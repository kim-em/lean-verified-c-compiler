# Sourced by the proof-hygiene scripts: reads scripts/main-theorems.txt
# (or the list named by `mt_list`, as statement-deps.sh does for
# scripts/main-statements.txt)
# into `mt_modules` (comma-separated, distinct, in order) and `mt_names`
# (an array of fully qualified theorem names). Exits 2 on a malformed line,
# or a list scripts/list_grammar.py refuses.
# With `mt_stmt=1` (scripts/main-proved.txt) each line is
# `MODULE NAME STATEMENT`, and `mt_stmts` holds the statements, in order.
mt_list=${mt_list:-scripts/main-theorems.txt}
mt_stmt=${mt_stmt:-0}
[ -r "$mt_list" ] || { echo "cannot read $mt_list" >&2; exit 2; }
# The lists' one grammar first (scripts/list_grammar.py, beside this
# file, which the tracker's readers import): fields separated by spaces
# and tabs, no other whitespace or control character on any line (a CRLF
# line end, a non-breaking space), and no name listed twice. A list it
# accepts is one the loop below splits as it does.
python3 -I "$(dirname -- "${BASH_SOURCE[0]}")/list_grammar.py" "$mt_list" "$([ "$mt_stmt" = 1 ] && echo 3 || echo 2)" \
  || { echo "$mt_list: not of the lists' grammar (scripts/list_grammar.py)" >&2; exit 2; }
mt_names=(); mt_mods=(); mt_stmts=()
# `|| [ -n ... ]`: a last line without a newline is read too (`read` fails
# at end of file even when it has set the fields).
while read -r mt_m mt_n mt_s mt_rest || [ -n "$mt_m" ]; do
  case "$mt_m" in ''|'#'*) continue ;; esac
  if [ "$mt_stmt" = 1 ]; then
    if [ -z "$mt_s" ] || [ -n "$mt_rest" ]; then
      echo "$mt_list: malformed line: $mt_m $mt_n $mt_s $mt_rest" >&2; exit 2
    fi
    mt_stmts+=("$mt_s")
  elif [ -z "$mt_n" ] || [ -n "$mt_s" ]; then
    echo "$mt_list: malformed line: $mt_m $mt_n $mt_s $mt_rest" >&2; exit 2
  fi
  mt_names+=("$mt_n")
  case " ${mt_mods[*]} " in *" $mt_m "*) ;; *) mt_mods+=("$mt_m") ;; esac
done < "$mt_list"
mt_modules=$(IFS=,; echo "${mt_mods[*]}")
