# Sourced by the proof-hygiene scripts: reads scripts/main-theorems.txt
# (or the list named by `mt_list`, as statement-deps.sh does for
# scripts/main-statements.txt)
# into `mt_modules` (comma-separated, distinct, in order) and `mt_names`
# (an array of fully qualified theorem names). Exits 2 on a malformed line.
mt_list=${mt_list:-scripts/main-theorems.txt}
[ -r "$mt_list" ] || { echo "cannot read $mt_list" >&2; exit 2; }
mt_names=(); mt_mods=()
# `|| [ -n ... ]`: a last line without a newline is read too (`read` fails
# at end of file even when it has set the fields).
while read -r mt_m mt_n mt_rest || [ -n "$mt_m" ]; do
  case "$mt_m" in ''|'#'*) continue ;; esac
  if [ -z "$mt_n" ] || [ -n "$mt_rest" ]; then
    echo "$mt_list: malformed line: $mt_m $mt_n $mt_rest" >&2; exit 2
  fi
  mt_names+=("$mt_n")
  case " ${mt_mods[*]} " in *" $mt_m "*) ;; *) mt_mods+=("$mt_m") ;; esac
done < "$mt_list"
mt_modules=$(IFS=,; echo "${mt_mods[*]}")
