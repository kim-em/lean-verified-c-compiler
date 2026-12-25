#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# bench/fetch.sh: fetch the third-party benchmark inputs recorded in
# tests/MANIFEST into the ignored cache directory, at their pinned
# revisions, and verify every sha256 checksum. Refuses (exit 1) on any
# mismatch. Nothing fetched is ever committed.
#
# Usage: bench/fetch.sh [--verify-only] [--kind=bench|tool] [--] [record ...]
#   With no records, processes every record of kind "bench" in
#   tests/MANIFEST (the benchmark inputs). Records of kind "tool"
#   (Cerberus's licence files, the c-testsuite corpus) are processed
#   only when named.
#   --verify-only: no network, and nothing written in the cache (which may
#   be read-only; scratch goes to $TMPDIR): only check what is already in
#   it.
#   --kind=K: refuse unless every named record is of kind K (bench/run.sh
#   verifies the records its workloads use with --verify-only --kind=bench).
#   With no records, --kind=bench is the default selection and --kind=tool
#   is refused (tool records are named).
#
# Environment: BENCH_CACHE (default: <repo>/.cache/bench)
#   BENCH_MANIFEST (default: <repo>/tests/MANIFEST; the tests use a small
#   offline manifest)
#   GITHUB_TOKEN (optional; the tracker and nightly workflows set it on
#   the fetch steps that fetch such files): a file pinned at a commit on
#   raw.githubusercontent.com, at a URL of the form
#   https://raw.githubusercontent.com/OWNER/REPO/SHA/PATH with SHA 40
#   lowercase hex digits and every name in OWNER, REPO and PATH made of
#   letters, digits, "_", "." and "-" and none of them "." or ".." (every
#   pin in tests/MANIFEST is), is then fetched through the GitHub API's
#   contents endpoint with the token, which is not subject to raw's
#   unauthenticated rate limit (HTTP 429). Any other URL (a percent-encoded
#   name or a branch, say) is fetched as it is, unauthenticated. The
#   Authorization header goes to curl on its standard input (curl -q, so no
#   curl configuration file of the host's is read either), never in its
#   arguments, and curl runs without GITHUB_TOKEN in its environment; the
#   token is never printed, and shell tracing (set -x) is turned off while
#   it is handled. The checksum is verified the same way either way.
#
# Retries: a file fetched as it is is retried by curl --retry, with
# exponential backoff (honouring Retry-After), on what this curl counts as
# transient (HTTP 408, 429, 500, 502, 503 and 504, and more in newer
# versions, and timeouts). A file fetched through the API is retried by
# this script, which reads each response before the next attempt: a 403 or
# 429 that GitHub marks as a rate limit (a Retry-After, or
# x-ratelimit-remaining: 0) waits for the latest of 60 s, its Retry-After
# (seconds or an HTTP date) and, with no requests remaining, its
# x-ratelimit-reset; HTTP 408, 429, 500, 502, 503 and 504, a timeout and a
# failed connection wait 1, 2, 4, ... up to 120 s; anything else (another
# 403, a 404) fails at once. Every attempt gives up when it cannot connect
# within 30 s or stalls (under 1 KB/s for 60 s). Either way no new attempt
# starts more than 15 minutes after a file's first; an attempt that is
# still transferring then is not cut short.
#
# Every record directory $BENCH_CACHE/<record> must be a real directory,
# not a symlink (refused); $BENCH_CACHE itself may be a symlink.
#
# Safety: downloads go to a fresh temporary directory and are moved into
# place only after their checksum matches. Archives are listed first and
# refused if any member is absolute, contains "..", or is not a regular
# file or directory; they are then extracted into a fresh directory, on
# every run, and the cached tree must match that extraction exactly: with
# --verify-only a tree that differs (or is missing) is refused; otherwise it
# is replaced by the fresh extraction of the verified archives (nothing is
# downloaded again for it). No fetched file is ever executed or
# interpreted by this script.
#
# Concurrency: a fetch that may write (no --verify-only) holds the lock
# file $BENCH_CACHE/.lock.<record> (flock, exclusive) while it processes
# that record, so fetches sharing a cache do not replace one record's
# files at once. --verify-only holds the same lock shared, where the lock
# file exists, so that no fetch replaces an archive or the tree while it
# is checked (it waits for a fetch that holds it); where the file is
# absent it checks unlocked and is refused if the file appeared meanwhile
# (a fetch makes it before it writes anything), so its verdict is never
# one of a record changed while it was checked.
# A lock file must be a regular file (any other object there is refused).
# The cache must be on a local file system (a fetch takes its exclusive
# lock through a read-only descriptor, which NFS's emulation of flock
# refuses) that has hard links (a lock file is published by ln, so that two fetches never
# make two; exFAT, say, has none).

set -euo pipefail

# The archivers read options from the environment: GNU tar TAR_OPTIONS,
# gzip (which tar -z runs) GZIP, unzip UNZIP and UNZIPOPT, and its
# zipinfo mode (unzip -Z) ZIPINFO and ZIPINFOOPT; patched unzips also
# read UNZIP_DISABLE_ZIPBOMB_DETECTION, which turns their check for
# overlapping members off. An inherited one could change what is listed
# or extracted (TAR_OPTIONS=--exclude=FILE leaves a member that no select
# line names out of the tree, with every checksum still matching), so
# none is honoured here (#1610). Only .tar.gz, .tgz and .zip are unpacked
# (process_record refuses any other), so the variables of xz, bzip2 and
# zstd (XZ_DEFAULTS, XZ_OPT, BZIP, BZIP2, ZSTD_CLEVEL) reach no
# decompressor; a new format must unset those of the tool it runs. PIGZ
# is pigz's, where pigz stands in for gzip. POSIXLY_CORRECT changes GNU
# tools' option parsing: chmod then stops reading options at its first
# operand (make_lock's `chmod 644 -- FILE` names a file "--"), and
# getfacl refuses -s (#1610). Every tar and unzip listing and extraction
# runs under LC_ALL=C (below), since the caller's locale chooses how they
# turn a member's name into the bytes of a file name: GNU tar converts a
# pax (UTF-8) name to an ISO-8859-1 locale's single bytes, and a
# Unicode-enabled Info-ZIP unzip (such as this repository's hosts' 6.0)
# converts a CP437 name not marked UTF-8 under a UTF-8 locale; under C
# both write the archive's bytes as the file name in these two cases
# (tests/bench-smoke.sh's pax and CP437 fixtures). (What a listing shows
# may still differ from those bytes: GNU tar escapes a non-printable byte
# in it. The listings are read only for the type column and for "/", "."
# and ".." components, which no escape hides.)
unset TAR_OPTIONS GZIP PIGZ UNZIP UNZIPOPT ZIPINFO ZIPINFOOPT UNZIP_DISABLE_ZIPBOMB_DETECTION POSIXLY_CORRECT

repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
manifest=${BENCH_MANIFEST:-"$repo/tests/MANIFEST"}
cache=${BENCH_CACHE:-"$repo/.cache/bench"}
verify_only=0
need_kind=
want=()

opts=1
for a in "$@"; do
  if ((opts)); then
    case "$a" in
      --) opts=0; continue ;;
      --verify-only) verify_only=1; continue ;;
      --kind=bench|--kind=tool) need_kind=${a#--kind=}; continue ;;
      -h|--help) sed -n '2,${/^#/!q;p}' "${BASH_SOURCE[0]}"; exit 0 ;;
      -*) echo "fetch.sh: unknown option $a" >&2; exit 2 ;;
    esac
  fi
  want+=("$a")
done
# Tool records are processed only when named (checked before anything is
# read or made).
if ((${#want[@]} == 0)) && [[ "$need_kind" == tool ]]; then
  echo "fetch.sh: error: --kind=tool needs the tool records named (refusing to select them all)" >&2; exit 1
fi

die() { echo "fetch.sh: error: $*" >&2; exit 1; }

# scrub DIR: remove the scratch directory DIR. An archive may hold
# directories its owner cannot read, search or write, which rm -rf could
# not empty, so each such directory is first given u+rwx, before find
# descends into it (-exec ... \;, run as each is reached); find does not
# follow a symlink in DIR (-P), and -type d is never true of one.
scrub() {
  local d=$1
  [[ -e "$d" || -L "$d" ]] || return 0
  [[ "$d" == /* ]] || d=./$d   # (never taken for an option)
  find -P "$d" -type d ! -perm -u+rwx -exec chmod u+rwx -- {} \; 2> /dev/null || true
  rm -rf -- "$d"
}

safe_rel() { # a relative path with no empty, "." or ".." components
  local p=$1
  [[ -n "$p" && "$p" != /* && "$p" != *//* ]] || return 1
  local IFS=/ c
  for c in $p; do [[ "$c" != ".." && "$c" != "." && -n "$c" ]] || return 1; done
  return 0
}

sha_of() { sha256sum -- "$1" | cut -c1-64; }

# same_exec_bits FRESH CACHED SCRATCH: whether the same regular files of
# the two trees (whose names and contents diff -rq has found equal) are
# executable by their owner. diff compares no mode; an executable that
# lost its execute bit would otherwise pass, and stay (#1610). A
# difference is written to SCRATCH/diff; a listing or a comparison that
# fails is a refusal. (A relative tree is given to find as ./TREE, so
# that a cache path beginning with "-" is not read as an expression.)
same_exec_bits() {
  local d k=fresh rc
  for d in "$1" "$2"; do
    [[ "$d" == /* ]] || d=./$d
    find "$d" -type f -perm -u+x -printf '%P\0' | LC_ALL=C sort -z > "$3/x.$k" \
      || die "cannot list the files executable by their owner in $d"
    k=cached
  done
  rc=0; cmp -s -- "$3/x.fresh" "$3/x.cached" || rc=$?
  case $rc in
    0) return 0 ;;
    1) echo "the files executable by their owner differ between $1 and $2" >> "$3/diff"; return 1 ;;
    *) die "cannot compare the lists of files executable by their owner in $1 and $2 (cmp exited with status $rc)" ;;
  esac
}

check_sha() { # file expected
  local got; got=$(sha_of "$1")
  [[ "$got" == "$2" ]] || die "checksum mismatch for $1: expected $2, got $got (refusing)"
}

# gh_api_url URL: for a raw.githubusercontent.com URL pinned at a commit,
# the same file's GitHub API contents URL (fails for any other URL).
gh_api_url() {
  [[ "$1" =~ ^https://raw\.githubusercontent\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+)/([0-9a-f]{40})/([A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*)$ ]] || return 1
  safe_rel "${BASH_REMATCH[1]}/${BASH_REMATCH[2]}/${BASH_REMATCH[4]}" || return 1
  printf 'https://api.github.com/repos/%s/%s/contents/%s?ref=%s\n' \
    "${BASH_REMATCH[1]}" "${BASH_REMATCH[2]}" "${BASH_REMATCH[4]}" "${BASH_REMATCH[3]}"
}

# api_retry_wait HEADERS CURL-STATUS ATTEMPT: after a failed attempt
# through the API, the seconds to wait before the next (see Retries
# above), from the last response in curl's header dump HEADERS; fails if
# the failure is not one to retry.
api_retry_wait() {
  local st= ra= rem= rst= line name val now w=0 t
  if [[ -f "$1" ]]; then
    while IFS= read -r line; do
      line=${line%$'\r'}
      if [[ "$line" =~ ^HTTP/[0-9.]+[[:space:]]+([0-9]{3}) ]]; then st=${BASH_REMATCH[1]}; ra= rem= rst=; continue; fi
      [[ "$line" == *:* ]] || continue
      name=${line%%:*}; val=${line#*:}
      val=${val#"${val%%[![:space:]]*}"}; val=${val%"${val##*[![:space:]]}"}
      case "${name,,}" in
        retry-after) ra=$val ;; x-ratelimit-remaining) rem=$val ;; x-ratelimit-reset) rst=$val ;;
      esac
    done < "$1"
  fi
  now=$(date +%s)
  if [[ "$st" == 403 || "$st" == 429 ]] && [[ -n "$ra" || "$rem" == 0 ]]; then
    w=60
    if [[ "$ra" =~ ^[0-9]+$ ]]; then ((10#$ra > w)) && w=$((10#$ra))
    elif [[ -n "$ra" ]] && t=$(date -d "$ra" +%s 2> /dev/null); then ((t - now > w)) && w=$((t - now))
    fi
    if [[ "$rem" == 0 && "$rst" =~ ^[0-9]+$ ]] && ((rst - now > w)); then w=$((rst - now)); fi
  elif [[ "$st" =~ ^(408|429|500|502|503|504)$ ]] || [[ "$2" =~ ^(6|7|28|35|52|55|56)$ ]]; then
    w=$(( 1 << ($3 < 7 ? $3 : 7) )); ((w > 120)) && w=120
  else
    return 1
  fi
  echo "$w"
}

download() { # url dest-abs expected-sha
  local url=$1 dest=$2 sha=$3
  case "$url" in https://*) ;; *) die "refusing non-https URL $url" ;; esac
  if [[ -f "$dest" ]] && [[ "$(sha_of "$dest")" == "$sha" ]]; then return 0; fi
  ((verify_only)) && die "missing or corrupt in cache (run without --verify-only): $dest"
  local tmp; tmp=$(mktemp -d "$cache/.tmp.XXXXXX")
  local -a get=(env -u GITHUB_TOKEN curl -q --proto '=https' --tlsv1.2 -fsSL --connect-timeout 30
                --speed-limit 1024 --speed-time 60 -D "$tmp/headers" -o "$tmp/file")
  # The token's scope: no shell trace of its expansions.
  local xt=0; case $- in *x*) xt=1; set +x ;; esac
  local api tok=${GITHUB_TOKEN:-} deadline=$((SECONDS + 900)) n=0 rc w
  if [[ -n "$tok" ]] && api=$(gh_api_url "$url"); then
    # A token that could not be written into curl's config as is: refused
    # rather than sent mangled or unauthenticated.
    [[ "$tok" =~ ^[A-Za-z0-9_.-]+$ ]] || { rm -rf -- "$tmp"; die "GITHUB_TOKEN has characters a token does not have"; }
    echo "  fetch $url (through the GitHub API, authenticated)"
    while :; do
      rc=0; rm -f -- "$tmp/headers"
      printf 'header = "Authorization: Bearer %s"\n' "$tok" \
        | "${get[@]}" -K - -H 'Accept: application/vnd.github.raw+json' -H 'X-GitHub-Api-Version: 2022-11-28' -- "$api" || rc=$?
      ((rc == 0)) && break
      n=$((n + 1))
      w=$(api_retry_wait "$tmp/headers" "$rc" "$((n - 1))") && ((SECONDS + w < deadline)) \
        || { rm -rf -- "$tmp"; die "download failed: $url (through $api; curl exit $rc)"; }
      echo "  attempt $n failed (curl exit $rc); retrying in ${w}s"
      sleep "$w"
    done
  else
    echo "  fetch $url"
    "${get[@]}" --retry 8 --retry-max-time 900 -- "$url" || { rm -rf -- "$tmp"; die "download failed: $url"; }
  fi
  tok=
  ((xt)) && set -x
  local got; got=$(sha_of "$tmp/file")
  if [[ "$got" != "$sha" ]]; then
    rm -rf -- "$tmp"
    die "checksum mismatch for $url: expected $sha, got $got (refusing)"
  fi
  # (-T: DEST is the target path itself, so a directory there makes the
  # move fail rather than receive the file. Either failure removes the
  # scratch first.)
  mkdir -p -- "$(dirname "$dest")" && mv -f -T -- "$tmp/file" "$dest" \
    || { rm -rf -- "$tmp"; die "cannot install $url at $dest"; }
  rm -rf -- "$tmp"
}

# Each of the four listing loops below reads its listing through a
# process substitution, whose status is not the loop's: a listing that
# fails may have shown only some of the members, so its status is taken
# after the loop (wait on $!, the substitution; bash 4.4 or later, and an
# earlier bash's error is a refusal too), and a failure refuses the
# archive (#1577). In the zip mode listing, pipefail (inherited by the
# substitution) makes a failure of unzip or of sed the pipeline's. (The
# lister may print no error of its own: the refusal names it and its
# status.)
list_safe_tar() { # archive: fail unless every member is a safe regular file/dir
  local line
  LC_ALL=C tar -tvzf "$1" >/dev/null || die "cannot list $1"
  while IFS= read -r line; do
    case "${line:0:1}" in -|d) ;; *) die "refusing $1: member is not a regular file or directory: $line" ;; esac
  done < <(LC_ALL=C tar -tvzf "$1")
  wait "$!" || die "cannot list $1: tar -tvzf exited with status $?"
  while IFS= read -r line; do
    safe_rel "${line%/}" || die "refusing $1: unsafe member path '$line'"
  done < <(LC_ALL=C tar -tzf "$1")
  wait "$!" || die "cannot list $1: tar -tzf exited with status $?"
}

list_safe_zip() { # archive [name shown]: as list_safe_tar
  local line n=${2:-$1}
  while IFS= read -r line; do
    safe_rel "${line%/}" || die "refusing $n: unsafe member path '$line'"
  done < <(LC_ALL=C unzip -Z1 "$1")
  wait "$!" || die "cannot list $n: unzip -Z1 exited with status $?"
  # Symlinks in zip files show as 'l' in the mode column of zipinfo.
  while IFS= read -r line; do
    case "${line:0:1}" in -|d) ;; *) die "refusing $n: member is not a regular file or directory: $line" ;; esac
  done < <(LC_ALL=C unzip -Z -l "$1" | sed -n '/^[-dl?]/p')
  wait "$!" || die "cannot list $n: the mode listing (unzip -Z -l | sed) exited with status $?"
}

# canon VAR PATH: VAR set to PATH resolved (realpath -m, symlinks
# followed), exactly, whatever newlines its names end in (a variable, not
# a command substitution's output, which would lose trailing ones).
canon() { local p; p=$(realpath -m -- "$2" && echo .) || return 1; p=${p%.}; printf -v "$1" '%s' "${p%$'\n'}"; }

# verify_scratch_ok: --verify-only's scratch ($TMPDIR) is outside the
# cache, each resolved, so that nothing is written in the cache; checked
# when an archive needs extracting (a record without one writes nothing).
# Sets vscratch to TMPDIR resolved (absolute, so that a name starting
# with a dash is never taken for an option).
verify_scratch_ok() {
  local c s id a
  local inside="TMPDIR (${TMPDIR:-/tmp}) is inside the cache $cache, which --verify-only does not write (set TMPDIR elsewhere)"
  canon c "$cache" && canon s "${TMPDIR:-/tmp}" || die "cannot resolve the cache $cache or TMPDIR ${TMPDIR:-/tmp}"
  # (realpath -m resolves a path through a file, FILE/.., that cannot be
  # traversed: the directory itself must be one.)
  [[ -d "${TMPDIR:-/tmp}/." ]] || die "TMPDIR ${TMPDIR:-/tmp} is not a directory"
  [[ "$c" != / && "$s" != "$c" && "$s" != "$c"/* ]] || die "$inside"
  # The cache seen at another path too (a bind mount of it): no existing
  # ancestor of TMPDIR is the cache's directory itself. (A bind mount of
  # one of the cache's subdirectories is not seen; nor is it supported.)
  id=$(stat -c %d:%i -- "$c") || die "cannot read the cache $cache"
  a=$s
  while :; do
    [[ -e "$a" && "$(stat -c %d:%i -- "$a")" == "$id" ]] && die "$inside"
    [[ "$a" == / ]] && break
    a=${a%/*}; a=${a:-/}
  done
  vscratch=$s
}

process_record() { # name; its fields are rec_fields' "key<TAB>value" lines
  local name=$1 key val line
  local -a fetches=() unpacks=() selects=()
  for line in "${rec_fields[@]}"; do
    IFS=$'\t' read -r key val < <(printf '%s\n' "$line")
    case "$key" in
      fetch) fetches+=("$val") ;;
      unpack) unpacks+=("$val") ;;
      select) selects+=("$val") ;;
    esac
  done
  echo "[$name]"
  local dir="$cache/$name"
  # A record's directory must be a real directory in the cache, never a
  # symlink (twenty-third review): the scan below for unlisted files does
  # not follow a symlinked record root, so a stray file in its target
  # would go unseen. bench/run.py attributes a file reached through, or
  # lying inside the target of, such a link to the record, so using it is
  # refused here.
  [[ -L "$dir" ]] && die "$name: record directory $dir is a symlink (refusing; replace it with a real directory)"
  if ((verify_only)); then
    [[ -d "$dir" ]] || die "$name: not in the cache: $dir (run without --verify-only to fetch it)"
  else
    mkdir -p -- "$dir"
  fi
  local f sha dest url e
  # (Each fetch line's checksum syntax and dest were checked before any
  # record was processed: check_fetch_lines, below. download checks the
  # URL's scheme and the file's contents.)
  for f in "${fetches[@]}"; do
    read -r sha dest url < <(printf '%s\n' "$f")
    download "$url" "$dir/$dest" "$sha"
  done
  if ((${#unpacks[@]})); then
    # Extract every archive afresh into a temporary directory, on every
    # run. The archives' checksums were verified above, so the fresh tree
    # is the reference: --verify-only refuses unless the cached tree is
    # identical to it (no file changed, added or removed); otherwise the
    # cached tree is replaced by the fresh one. Every extracted file a
    # harness uses is therefore checked, not only the selected ones. With
    # --verify-only the scratch is outside the cache, which is not written
    # (it may be read-only); otherwise it is in the cache, so that the tree
    # is moved into place within one file system (when the record's
    # directory is on the cache's: a record mounted apart is copied).
    local tmp za zl
    # (A missing tree is refused first: it needs no scratch to compare.)
    if ((verify_only)) && [[ ! -e "$dir/unpacked" && ! -L "$dir/unpacked" ]]; then
      die "$name: unpacked tree missing (run without --verify-only to extract it)"
    fi
    if ((verify_only)); then verify_scratch_ok; tmp=$(mktemp -d -- "$vscratch/vcc-fetch.XXXXXX")
    else tmp=$(mktemp -d "$cache/.tmp.XXXXXX"); fi
    # Until the scratch is removed, an exit (a refusal, or a failed listing
    # or extraction) attempts its removal after its diagnostic is printed:
    # process_record runs in a subshell of its own (the three call sites,
    # below), so the trap is the record's alone, and it is cleared once
    # the scratch is gone.
    trap 'scrub "$tmp"' EXIT
    mkdir "$tmp/unpacked"
    for f in "${unpacks[@]}"; do
      safe_rel "$f" || die "$name: unsafe unpack '$f'"
      case "$f" in
        *.tar.gz|*.tgz)
          list_safe_tar "$dir/$f"
          LC_ALL=C tar -xzf "$dir/$f" -C "$tmp/unpacked" --no-same-owner --no-same-permissions ;;
        *.zip)
          # Info-ZIP reads its archive operand as a wildcard pattern first
          # (no escape turns that off), falling back to the literal name
          # only where nothing matches: given pkg[1].zip, where pkg1.zip
          # is present, it opens pkg1.zip, a different file of the
          # record. So it is given a
          # symbolic link of a fixed name in the scratch, to the verified
          # archive by its absolute path (and never a name beginning with
          # "-").
          za=$dir/$f; [[ "$za" == /* ]] || za=$PWD/$za
          zl=$tmp/archive.zip; [[ "$zl" == /* ]] || zl=./$zl
          rm -f -- "$zl"
          ln -s -- "$za" "$zl" || die "$name: cannot link $f into the scratch"
          list_safe_zip "$zl" "$dir/$f"
          LC_ALL=C unzip -q -o "$zl" -d "$tmp/unpacked" \
            || die "$name: cannot extract $dir/$f (unzip exited with status $?)" ;;
        *) die "$name: don't know how to unpack $f" ;;
      esac
    done
    # (unpacked's type as seen once, before the comparison. diff -rq runs
    # under C: a diffutils before 3.4 compares names by the locale's
    # collation, which may equate two different names.)
    local ut=missing
    if [[ -d "$dir/unpacked" ]]; then ut=dir; elif [[ -e "$dir/unpacked" || -L "$dir/unpacked" ]]; then ut=other; fi
    if [[ "$ut" == dir ]] && LC_ALL=C diff -rq --no-dereference -- "$tmp/unpacked" "$dir/unpacked" >"$tmp/diff" 2>&1 \
       && same_exec_bits "$tmp/unpacked" "$dir/unpacked" "$tmp"; then
      scrub "$tmp"
    elif ((verify_only)); then
      if [[ "$ut" == dir ]]; then
        head -n 5 "$tmp/diff" >&2
        die "$name: unpacked tree differs from its verified archives (run without --verify-only to re-extract)"
      fi
      [[ "$ut" == other ]] && die "$name: $dir/unpacked is not a directory (run without --verify-only to extract the tree)"
      die "$name: unpacked tree missing (run without --verify-only to extract it)"
    else
      # (Under the record's lock, below: no other fetch replaces it
      # meanwhile. mv -T takes unpacked as the destination itself, so the
      # tree is never moved into a directory there.)
      echo "  unpack ${unpacks[*]}"
      rm -rf -- "$dir/unpacked"
      mv -T -- "$tmp/unpacked" "$dir/unpacked"
      scrub "$tmp"
    fi
    trap - EXIT
  fi
  # Nothing else may be in the record's directory: the compiler is given
  # these directories (-I, and a source file's own directory), so a stray
  # file such as a stale header could shadow a verified one.
  local -A allowed=()
  local e
  for f in "${fetches[@]}"; do
    read -r sha dest url < <(printf '%s\n' "$f")
    allowed["$dest"]=f
    e=$dest
    while [[ "$e" == */* ]]; do e=${e%/*}; allowed["$e"]=d; done
  done
  ((${#unpacks[@]})) && allowed[unpacked]=d
  # The scan's find starts in the caller's directory (no record is
  # entered). Its -path operand is a pattern, so the record's path is
  # escaped in it (each backslash, '*', '?' and '['): unescaped, a cache
  # path with '[' or '*' in it would miss unpacked, or prune another
  # directory whose path the pattern matches, its files unseen (#1580).
  # (A relative path is given as ./PATH, so that one starting with '-'
  # is never an option.)
  local sdir=$dir pat bs='\'
  [[ "$sdir" == /* ]] || sdir=./$sdir
  pat=${sdir//"$bs"/"$bs$bs"}; pat=${pat//'*'/"$bs*"}; pat=${pat//'?'/"$bs?"}; pat=${pat//'['/"$bs["}
  while IFS= read -r -d '' e; do
    e=${e#"$sdir/"}
    case "${allowed[$e]:-}" in
      f) [[ -f "$dir/$e" && ! -L "$dir/$e" ]] || die "$name: $e is not a regular file" ;;
      d) [[ -d "$dir/$e" && ! -L "$dir/$e" ]] || die "$name: $e is not a directory" ;;
      *) die "$name: unexpected file in the cache: $dir/$e (not in tests/MANIFEST; remove it)" ;;
    esac
  done < <(find "$sdir" -mindepth 1 -path "$pat/unpacked" -prune -print0 -o -print0)
  # A find that fails (a directory it cannot read or search, the record's
  # own included, or a read error) may have listed only part of the
  # directory, and the loop above sees no error: the status of a process
  # substitution is not the loop's. So its status is taken here (wait on
  # $!, the substitution; bash 4.4 or later, and an earlier bash's error
  # is a refusal too), and a failure refuses the record (#1488).
  wait "$!" || die "$name: find could not list the record directory $dir (status $?), so a file not in $manifest may be hidden in it"
  for f in "${selects[@]}"; do
    read -r sha dest < <(printf '%s\n' "$f")
    safe_rel "$dest" || die "$name: unsafe select '$dest'"
    [[ -f "$dir/unpacked/$dest" ]] || die "$name: selected file missing: $dest"
    check_sha "$dir/unpacked/$dest" "$sha"
  done
  # (An unlocked --verify-only, after its last read of the record's files
  # and before its verdict: see the record loop.)
  if [[ -n "$unlocked_lock" && ( -e "$unlocked_lock" || -L "$unlocked_lock" ) ]]; then
    die "$name: a fetch that may write it started while it was checked (run again)"
  fi
  echo "  ok: ${#fetches[@]} fetched, ${#unpacks[@]} unpacked trees and ${#selects[@]} selected files verified"
}

[[ -f "$manifest" ]] || die "no manifest at $manifest"
# --verify-only writes nothing in the cache, so it must already exist.
# (A fetch makes it after every selected record's fetch lines are
# checked, below.)
if ((verify_only)); then
  [[ -d "$cache" ]] || die "no cache at $cache (run without --verify-only to fetch into it)"
fi

# make_lock LOCK: the lock file made if absent, readable to all (whatever
# this user's umask or the cache's default ACL), so that another user who
# may write the record can take its lock: the ACL entries the scratch
# file inherits are removed (where setfacl is installed: with no setfacl
# and a default ACL naming users, the lock may stay unreadable to them;
# where getfacl fails, or shows an entry left, the lock is not published) and its
# mode set, and then it is linked to LOCK. ln, unlike a rename, never replaces
# a lock another fetch made meanwhile, which stays the lock.
acl_none() { # file: getfacl (where installed) succeeds and shows no extended entry on it
  command -v getfacl > /dev/null || return 0
  local a
  a=$(getfacl -s -- "$1" 2> /dev/null) || return 1
  [[ -z "$a" ]]
}
make_lock() {
  local t ok=0
  [[ -e "$1" ]] && return 0
  t=$(mktemp -- "$cache/.tmp.XXXXXX") || die "cannot make the lock file $1"
  # (Where the file system has no ACLs, setfacl fails, and there is none
  # to remove.)
  if command -v setfacl > /dev/null; then setfacl -b -- "$t" 2> /dev/null || true; fi
  if chmod 644 -- "$t" && acl_none "$t" \
     && { ln -T -- "$t" "$1" 2> /dev/null || [[ -e "$1" ]]; }; then ok=1; fi
  rm -f -- "$t"
  ((ok)) || die "cannot make the lock file $1"
}

# Parse the manifest into records: "name<TAB>key<TAB>value" lines.
parsed=$(awk '
  /^[[:space:]]*#/ || /^[[:space:]]*$/ { next }
  /^\[[a-z0-9-]+\][[:space:]]*$/ { gsub(/[][[:space:]]/, ""); rec = $0; next }
  {
    if (rec == "") { print "ERR\tline " NR ": field outside a record"; exit }
    i = index($0, ": ")
    if (i == 0) { print "ERR\tline " NR ": expected key: value"; exit }
    printf "%s\t%s\t%s\n", rec, substr($0, 1, i - 1), substr($0, i + 2)
  }' "$manifest")
# (The parsed manifest is read through pipes, never a here-string, which
# bash may write to a temporary file in $TMPDIR: --verify-only's TMPDIR
# is checked only when an archive needs extracting.)
parsed_out() { printf '%s\n' "$parsed"; }
perr=$(parsed_out | awk -F'\t' '$1 == "ERR" { print $2 }')
[[ -z "$perr" ]] || die "tests/MANIFEST: $perr"

# (Each record list is read through a process substitution; its status,
# pipefail's, is taken after it, as in list_safe_tar: a producer that
# fails may have listed only some of the records, #1577.)
mapfile -t records < <(parsed_out | cut -f1 | awk '!seen[$0]++')
wait "$!" || die "$manifest: cannot list its records (the listing exited with status $?)"
# Every record has exactly one kind, bench or tool.
declare -A kind_of=()
for r in "${records[@]}"; do
  k=$(awk -F'\t' -v r="$r" '$1 == r && $2 == "kind" { print $3 }' < <(parsed_out))
  [[ "$k" == bench || "$k" == tool ]] || die "tests/MANIFEST: record [$r] needs exactly one 'kind: bench' or 'kind: tool'"
  kind_of["$r"]=$k
done
if ((${#want[@]})); then
  for w in "${want[@]}"; do
    [[ -n "${kind_of[$w]:-}" ]] || die "no record [$w] in tests/MANIFEST"
    [[ -z "$need_kind" || "${kind_of[$w]}" == "$need_kind" ]] \
      || die "kind mismatch: record [$w] is 'kind: ${kind_of[$w]}', not 'kind: $need_kind' (refusing)"
  done
  records=("${want[@]}")
else
  mapfile -t records < <(parsed_out | awk -F'\t' '$2 == "kind" && $3 == "bench" { print $1 }')
  wait "$!" || die "$manifest: cannot list its bench records (the listing exited with status $?)"
fi

# A fetch that may write a record holds that record's lock, the file
# $BENCH_CACHE/.lock.<record>, exclusively for all of it: two fetches that
# may write, sharing a cache, do not download, replace or check one record
# at once. --verify-only writes nothing in the cache (no lock, no
# directory, its scratch outside it), so its cache may be read-only: it
# holds the lock shared where the lock file exists (taken through a
# read-only descriptor, as a fetch's is), so a fetch replaces nothing of
# the record while it checks it; where the file is absent it checks
# unlocked, and then refuses the record if the file has appeared (a fetch
# makes it before it writes anything, and no fetch removes it), since a
# fetch may have replaced the record's files while they were checked
# (process_record checks that last, before it prints the record's ok
# line). A lock path holding anything but a regular file (a FIFO, whose
# opening would wait for a writer; a dangling symlink) is refused, in
# both modes.
# A record's fields are read in full first, and the reading's status
# taken (as the record lists are, above), before process_record runs: a
# producer that failed after writing them all would otherwise fail the
# pipeline only after the record's ok line was printed (#1610).
unlocked_lock=
rec_fields=()
read_fields() { # RECORD: its fields into rec_fields, the listing's status checked
  mapfile -t rec_fields < <(parsed_out | awk -F'\t' -v r="$1" '$1 == r { print $2 "\t" $3 }')
  wait "$!" || die "$1: cannot list its fields (the listing exited with status $?)"
}
# check_fetch_lines RECORD: every fetch line of rec_fields names its own
# file (#1610): a checksum, and a dest that is a safe relative path
# (safe_rel: no empty, "." or ".." component, no "//", no leading "/"),
# with no trailing "/", not under unpacked/, named by no other line, and
# neither inside another's file nor a directory of another's path. Two
# lines naming one file with different checksums would each be verified
# in turn, the second replacing the first, so a fetch would print success
# for a cache that fails the first pin. Dests are compared as bytes,
# which name one file each only where the file system distinguishes
# names by their bytes (case-sensitive, and no Unicode normalisation, as
# ext4, xfs and btrfs do): the cache must be on such a file system.
check_fetch_lines() {
  local name=$1 line key val sha dest url e
  local -A dests=()
  for line in "${rec_fields[@]}"; do
    IFS=$'\t' read -r key val < <(printf '%s\n' "$line")
    [[ "$key" == fetch ]] || continue
    read -r sha dest url < <(printf '%s\n' "$val")
    [[ "$sha" =~ ^[0-9a-f]{64}$ ]] || die "$name: bad sha256 '$sha'"
    safe_rel "$dest" && [[ "$dest" != */ ]] || die "$name: unsafe dest '$dest'"
    [[ "$dest" != unpacked && "$dest" != unpacked/* ]] || die "$name: dest may not be under unpacked/"
    case "${dests[$dest]:-}" in
      f) die "$name: two fetch lines name $dest (refusing)" ;;
      d) die "$name: fetch line $dest is a directory of another's path (refusing)" ;;
    esac
    dests["$dest"]=f
    e=$dest
    while [[ "$e" == */* ]]; do
      e=${e%/*}
      [[ "${dests[$e]:-}" != f ]] || die "$name: fetch line $dest is inside $e, another's file (refusing)"
      dests["$e"]=d
    done
  done
}
# Every selected record's fetch lines are checked before any is
# processed, and before the cache is made or a lock taken.
for r in "${records[@]}"; do
  read_fields "$r"
  check_fetch_lines "$r"
done
# Then a fetch makes the cache (also where no record is selected, so
# that --verify-only finds it).
if ! ((verify_only)); then mkdir -p -- "$cache" || die "cannot make the cache $cache"; fi
lock_ok() { # LOCK RECORD: die unless LOCK, where anything is there, is a regular file
  if [[ (-e "$1" || -L "$1") && ! -f "$1" ]]; then die "$2: the lock file $1 is not a regular file"; fi
}
for r in "${records[@]}"; do
  lk="$cache/.lock.$r"
  read_fields "$r"
  if ((verify_only)); then
    lock_ok "$lk" "$r"
    if [[ -e "$lk" ]]; then
      unlocked_lock=
      (exec 3< "$lk" || die "$r: cannot read the lock file $lk"
       flock -s 3 || die "$r: cannot take the lock file $lk"
       process_record "$r")
    else
      unlocked_lock=$lk
      (process_record "$r")
    fi
  else
    # (Read-only, as scripts/pipefail-lint.sh's subset has it: a local file
    # system's flock takes an exclusive lock through any descriptor, but
    # on NFS, whose flock is a byte-range lock, it would need a writable
    # one. The cache is on a local file system.)
    # Made only if absent (another user's lock may not be writable to this
    # one, who only reads it; two fetches may make it at once).
    mkdir -p -- "$cache" || die "cannot make the cache $cache"
    lock_ok "$lk" "$r"
    make_lock "$lk"
    (flock 3 && process_record "$r") 3< "$lk"
  fi
done
echo "fetch.sh: all checksums verified"
