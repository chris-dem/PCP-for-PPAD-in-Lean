# Agent guide

Lean 4 math library (no executable). Modules go in `PcpForPpadFormalizationAndCleanup/` and must be
imported from `PcpForPpadFormalizationAndCleanup.lean` to be built. `autoImplicit` is off.

- Build everything: `lake build`
- Check one file: `lake env lean path/to/File.lean`
- Keep `paper/original/`, `paper/latex/` and `paper/PCP-for-PPAD-readable.pdf` unchanged.
  Use only `paper/final/` and `paper/PCP-for-PPAD-final.pdf` for the natural-language proof.
- Give every Lean theorem a `` Paper: `<label>` `` docstring line. Keep assumptions explicit.
  Describe the result and changes in the Final Version and update `paper/final/proof-ledger.json`.
  Run `paper/final/build.sh`, adding `--sync-declarations` when tagged declarations change.
  Then run `lake build`, `lake env lean tests/Phase0.lean` and `paper/final/build.sh --check`.
  See ROADMAP.md for the build tools, status conventions and remaining proof obligations.

## Dependencies: read this before running any `lake` command other than the two above

mathlib (~7 GB once built) and cslib are **shared with the other projects in `../`** through Lake's
artifact cache. Full explanation: `../README.md`.

Current pins (same as every other v4.37.0 project in `../`): Lean `v4.37.0`, mathlib `v4.37.0`
(`b19a33d`), cslib `v4.37.0` (`563b555`).

`allowNonModules = true` in `lakefile.toml` must stay while our files lack a `module` header.
mathlib sets `requiresModuleSystem`, and without the option Lake repeats one warning per import
path, which can grow to gigabytes of build log.

**Never:**
- delete anything (files, `.lake/` folders, caches, toolchains) without asking the user first.
- run `lake exe cache get` or VS Code's "Fetch Mathlib Build Cache". They unpack a private,
  unshared 7 GB copy.
- run `lake update` unless the user asked to change versions.
- edit files inside `.lake/`. They are read-only hard links into the cache. If something there
  looks broken, tell the user and ask before deleting anything.
- add `path = "..."` dependencies, or require batteries/aesop/Qq/proofwidgets/... directly (they come
  with mathlib).
- let a build keep compiling `Mathlib.*` or `Cslib.*` files. Stop it: the versions are out of sync.

**The cache only works if these are set** (they are in `~/.zshrc`):

```zsh
echo $LAKE_ARTIFACT_CACHE $LAKE_RESTORE_ARTIFACTS $MATHLIB_NO_CACHE_ON_UPDATE   # expect: true true 1
```

If they are empty, `export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true MATHLIB_NO_CACHE_ON_UPDATE=1`
before running lake.

## Rebuild (fresh clone, or `.lake` missing)

If `.lake` exists but seems broken, ask the user whether to delete it. Don't delete it yourself.

1. Optional, avoids re-downloading dependency sources from GitHub: clone them from a sibling project
   pinned to the same commits. Skip this step if no such sibling exists. Lake then clones the
   sources from GitHub in step 2, which is only source code (mathlib ~0.5 GB), not builds.

   ```zsh
   src=../dsa-analysis/.lake/packages   # any ../ project whose lake-manifest.json has the same commits
   mkdir -p .lake/packages
   python3 -c "import json; [print(p['name'], p['url'], p['rev']) for p in json.load(open('lake-manifest.json'))['packages']]" |
   while read name url rev; do
     [ -d ".lake/packages/$name" ] && continue
     { git clone -q --no-checkout "$src/$name" ".lake/packages/$name" &&
       git -C ".lake/packages/$name" remote set-url origin "$url" &&
       git -C ".lake/packages/$name" -c advice.detachedHead=false checkout -q "$rev"; } ||
       echo "skipped $name (Lake will fetch it from GitHub)"
   done
   ```

2. Restore the builds from the cache. `--no-build` can't download or compile anything:

   ```zsh
   lake build --no-build Mathlib   # ~25 s, ends with "All targets up-to-date"
   lake build --no-build Cslib
   ```

3. `lake build`

If step 2 fails, the cache doesn't hold these exact versions. **Don't download anything.** Compare
the manifests (`../README.md`, section "Checking versions match") and report to the user.

`lake-get` (a zsh function in `~/.zshrc`) runs the same check, but when the check fails it
**downloads** with `lake exe cache get`. Use it only when a new version is intended.

## Update (changing the mathlib or cslib version)

Only do this when the user asks. It's a decision for the whole workspace: all `../` projects
should move together. Follow "Upgrading the shared version" in `../README.md`. In short:

1. Pick a tag that exists for **both** mathlib and cslib, and use the same tag for both.
2. Set `rev` for both in `lakefile.toml`, and set `lean-toolchain` to `leanprover/lean4:<tag>`.
3. Ask the user whether to delete the old builds (`rm -rf .lake/build .lake/packages/*/.lake`).
   This only lets the old version's cache be freed later, and the update works without it.
   Run it only if they agree.
4. `lake update && lake-get && lake build`
5. Fix any breakage in our files, then update the project table in `../README.md`.

**Adding another library:** pin it with `rev` (a tag or commit, not a branch) and put it *above*
the mathlib require, because mathlib stays last. Then run `lake update <name>`. Check with
`git diff lake-manifest.json` that the mathlib and batteries commits didn't move.
