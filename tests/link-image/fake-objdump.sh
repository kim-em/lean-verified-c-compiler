#!/usr/bin/env bash
# A wrong independent disassembler for tests/link-image.sh: objdump's
# listing edited by the sed script in $FAKE_OBJDUMP_SED.
objdump "$@" | sed -e "$FAKE_OBJDUMP_SED"
