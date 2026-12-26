# Verification Record

This repository packages the self-contained Lean 4.36.0 source closure for
[`HalfFilled.neel_distribution`](../Solution.lean) (proving
[`HalfFilled.Target`](../Challenge.lean)) together with the bundled `XY/`,
`XXZ/`, `Hubbard/` (including the 118 generated numerical certificate modules
under `Hubbard/Trial/`), and `Spec.lean` libraries.

## Toolchain and Source Closure

- **Lean version**: `4.36.0` (`lean-toolchain`, SHA-256 `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Mathlib version**: `v4.36.0` (`lake-manifest.json`, SHA-256 `2282d3f3a90e8c6da39d20965a62abfdb3a2b012a7f6b9f942f259f3bb2c5ffc`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean module count**: **3,098** `.lean` files total:
  - `Challenge.lean` (298 lines, 15,582 bytes; Mathlib-only independent specification with one intentional `sorry` placeholder at line 298)
  - `Solution.lean` (9 lines, 238 bytes; imports `Hubbard.Final` and proves `HalfFilled.neel_distribution` with zero `sorry`)
  - `Spec.lean` (1 file)
  - `Hubbard/` (922 files, including 118 generated numerical certificate files under `Hubbard/Trial/`)
  - `XY/` (35 files)
  - `XXZ/` (2,138 files, including the certified spin-1/2 isotropic cluster inputs)
- **Lean source digests**:
  - All 3,098 `.lean` files manifest SHA-256: `8d9f9af094e80a54ca1af58d2ed2125a3742940a5b5091ca32a11911c3013f07`
  - Solution closure (3,097 `.lean` files, excluding `Challenge.lean`) manifest SHA-256: `323b79cca5f01bbc4b6a879ddbca815e1421e4a9678486f4867d215fe23b85d5`
  - Package extraction inventory SHA-256 (matching the 3,106-file extraction manifest of `Hubbard.Final`): `1765ed48b1b67d770ed1ab060cd40c38ee08ab5442fceb588930d754f9cea009`

All `.lean` source files, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and `comparator.json` are preserved byte for byte from the verified extraction closure.

## Standalone Stock Lean 4.36.0 Kernel Replay (2026-12-26 UTC)

The standalone `Solution` package (all **3,096** upstream proof source modules
matched byte for byte against the extraction inventory `1765ed48b1b67d77...`,
plus the standalone entry `Solution.lean`) was built and replayed on x86-64
Linux using Lean 4.36.0 and its stock `leanchecker`. Archived machine records
are included in [`docs/verification/standalone-audit.json`](verification/standalone-audit.json)
and [`docs/verification/standalone-axioms.txt`](verification/standalone-axioms.txt):

1. **Standalone `lake build Solution`**:
   - Resumed build completed cleanly (`exit = 0`, `oom_kill = 0`) in **5,795.51 s**
     wall time (cgroup peak 76.53 GiB; single-process peak RSS 22.32 GiB),
     compiling all 3,097 local modules (2,463 before resume + 634 after resume
     with identical Lean sources and build inputs).
   - Lean verified directly that `HalfFilled.neel_distribution` has type
     `HalfFilled.Target` and `Hubbard.Problem.complete` has type
     `Hubbard.Problem.Complete`.
2. **Standalone axiom audit ([`standalone-axioms.txt`](verification/standalone-axioms.txt))**:
   - All **6** audited declarations (`HalfFilled.neel_distribution`,
     `Hubbard.Interface.solution`, `Hubbard.Problem.complete`,
     `Hubbard.Problem.unique_minimum`,
     `Hubbard.Problem.Simultaneous.surface_moments`, and
     `Hubbard.SpinWords.local_words`) depend exclusively on Lean's three
     standard axioms: `[propext, Classical.choice, Quot.sound]`.
3. **Stock `leanchecker` external `--fresh` replay**:
   - All **11,542** external dependency modules (**34,626** `.olean` parts,
     rooted at the 80 direct external imports) were replayed from an empty
     kernel environment (`--fresh`) in **2,026.88 s** (`exit = 0`,
     `oom_kill = 0`, peak RSS 9.10 GiB), with all external `.olean` hashes
     verified unchanged throughout.
4. **Stock `leanchecker` local module replay and declaration inventory**:
   - All **3,097** local modules (**9,291** `.olean` parts) were replayed in
     their import environments with zero missing or duplicated modules and zero
     diagnostics (total CPU time 65,601.31 s, peak single-check RSS 26.00 GiB).
   - Combined `Solution` reachability closure: **14,639 modules** and **62,646**
     distinct import edges (`closure` SHA-256 `61b6e5a5bae8a89e...`).
   - Local module headers contain **101,330** declarations including **54,569**
     theorems, **0** custom axioms, and **0** unsafe or partial theorems (the
     117 non-theorem helpers skipped by Lean's `Replay.lean` consist of 112
     `._unsafe_rec` partial and 5 `._impl` unsafe definitions).

## Prior Development-Closure Verification Logs

Archived transcripts from the full x86-64 Linux development-tree build (which
used the same 3,096 proof source modules inside a broader development graph)
are also retained under [`docs/verification/`](verification/):

1. **Development-tree Lean build ([`final-build.txt`](verification/final-build.txt))**:
   - `lake build +Hubbard.Final` completed with exit code `0` across **24,441 jobs**;
     follow-up `lake --no-build build +Hubbard.Final +Check` reported **24,451 jobs**
     up to date.
2. **Development-tree axiom audit ([`final-axioms.txt`](verification/final-axioms.txt))**:
   - All **14** audited top-level declarations depend exclusively on
     `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`,
     zero custom `axiom`, and zero `native_decide`.
3. **External `con-ron` replay on development closure ([`coverage-478.txt`](verification/coverage-478.txt))**:
   - Independent checker `con-ron --verified` (binary SHA-256
     `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`) accepted
     a cumulative acyclic dependency graph of **14,649 modules** and **75,457**
     import edges (14,100 base modules including the generated radius
     certificates plus 549 additional Hubbard proof modules), rechecking all
     source and `.olean` hashes.

## Reproducing Locally

Because the generated `Hubbard/Trial/` and `XXZ/` numerical proof terms are
bundled directly as Lean sources, no parent repository, Python generator, or
external witness archive is needed to rebuild the proof. Reserve substantial
memory (at least 80 GB RAM for compiling `Hubbard.Trial.*`) and disk space for
the Mathlib cache and `.olean` outputs:

```sh
lake exe cache get
LEAN_NUM_THREADS=4 lake build Solution
printf '%s\n' \
  'import Solution' \
  '#print axioms HalfFilled.neel_distribution' \
  '#print axioms Hubbard.SpinWords.local_words' \
  '#print axioms Hubbard.Problem.complete' \
  | lake env lean --stdin
```

Do not import `Challenge` and `Solution` into the same Lean environment, since
both declare `HalfFilled.neel_distribution`. Compiling `Challenge` alone emits
the single expected warning for the placeholder `sorry` at
[`Challenge.lean`](../Challenge.lean#L297-L298).

## Scope and Disclaimers

- The Lean 4.36.0 kernel and stock `leanchecker` directly check every numerical
  inequality underlying $R^2 \ge 81/10000$; no floating-point calculation or
  external solver verdict is trusted as an axiom.
- The standalone stock `leanchecker` replay applies `--fresh` to the 11,542
  external modules and per-module replay to the 3,097 local modules; it does
  not claim a single-process `--fresh Solution` run or acceptance by an
  external proof registry (including Palomar Registry).
- No independent human peer review or source-author endorsement is claimed.
