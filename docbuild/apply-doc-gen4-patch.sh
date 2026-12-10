#!/usr/bin/env bash
# Applies doc-gen4-docinfo.patch to the doc-gen4 that lake-manifest.json pins (tag v4.33.1), which Lake keeps in
# ../.lake/packages/doc-gen4. Run it once before `lake build RayTracing:docs`; the docs workflow does.
#
#   bash apply-doc-gen4-patch.sh            # applies the patch (does nothing if it is applied)
#   bash apply-doc-gen4-patch.sh --revert   # undoes it (does nothing if it is not applied)
#
# The patch backports the fix of https://github.com/leanprover/doc-gen4/pull/435. In doc-gen4 v4.33.1, each
# module's `docInfo` job blocks a Lake worker thread while it waits for the package's source link. Lean starts
# another worker for every blocked one, so when Lean's core documentation is done and hundreds of these jobs
# become ready at once, Lake starts far more doc-gen4 processes than there are threads (LEAN_NUM_THREADS does not
# limit them) and a 16 GB GitHub runner fails with "resource exhausted (error code: 12, cannot allocate memory)".
# With the patch, the job waits for the source link as a Lake dependency instead, and Lake runs one doc-gen4
# process per thread. Generated pages and source links are unchanged.
#
# Afterwards Lake warns that doc-gen4 "has local changes": that is the patch. Undo it with --revert before
# `lake update doc-gen4` moves doc-gen4 to another version: git does not check out another version over the
# patched lakefile.lean, so the update fails. doc-gen4 has the fix from v4.37.0-rc1 on: when docbuild moves to
# such a version, delete this script, the patch and the workflow step that runs it.
set -euo pipefail
cd "$(dirname "$0")"
patch="$PWD/doc-gen4-docinfo.patch"
pkg=../.lake/packages/doc-gen4

case "${1:-}" in
  "")
    # Lake clones doc-gen4 and its dependencies at the pinned revisions if they are missing.
    lake env true
    if git -C "$pkg" apply --reverse --check "$patch" 2>/dev/null; then
      echo "doc-gen4: the patch is already applied"
    else
      git -C "$pkg" apply "$patch"
      echo "doc-gen4: applied $(basename "$patch")"
    fi
    ;;
  --revert)
    if [ -d "$pkg" ] && git -C "$pkg" apply --reverse --check "$patch" 2>/dev/null; then
      git -C "$pkg" apply --reverse "$patch"
      echo "doc-gen4: reverted $(basename "$patch")"
    else
      echo "doc-gen4: the patch is not applied"
    fi
    ;;
  *)
    echo "usage: bash $(basename "$0") [--revert]" >&2
    exit 2
    ;;
esac
if [ -d "$pkg" ]; then
  git -C "$pkg" diff --stat
fi
