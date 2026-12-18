#!/usr/bin/env bash
# A gcc for tests/link-image.sh (issue #244; original work, Apache-2.0):
# on its first run, replaces the file $SWAP_TO with a copy of $SWAP_FROM
# (by a rename, as a build that publishes atomically would), then runs
# the real gcc, $REAL_GCC. lean-cc --check-image runs gcc while it
# replays the image's records, so the image changes under the check.
if [ ! -e "$SWAP_FLAG" ]; then
  cp "$SWAP_FROM" "$SWAP_TO.new" && mv "$SWAP_TO.new" "$SWAP_TO" && : > "$SWAP_FLAG"
fi
exec "$REAL_GCC" "$@"
