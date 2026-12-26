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

## Archived x86-64 Linux Verification Evidence

The complete `Hubbard.Final` proof closure was built and audited on x86-64 Linux
under Lean 4.36.0 and Mathlib `v4.36.0`. Archived transcripts are included under
[`docs/verification/`](verification/):

1. **Standard Lean kernel build ([`final-build.txt`](verification/final-build.txt))**:
   - `lake build +Hubbard.Final` completed with exit code `0` across **24,441 jobs**.
   - Follow-up `lake --no-build build +Hubbard.Final +Check` reported all targets up to date across **24,451 jobs**.
   - Peak RAM during compilation of the generated isotropic radius certificates (`Hubbard.Trial.*`) was 76.8 GB.
2. **Axiom audit ([`final-axioms.txt`](verification/final-axioms.txt))**:
   - All **14** audited top-level declarations (`Hubbard.Interface.{large,tail,interval,area_eq,finite_claim,scalars,moments,mixed,laws,solution}`, `Hubbard.Problem.{complete,unique_minimum,Simultaneous.surface_moments}`, and `Hubbard.SpinWords.local_words`) depend exclusively on Lean's three standard axioms:
     `[propext, Classical.choice, Quot.sound]`.
   - Zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide` appear anywhere in the `Solution` closure.
3. **Independent external kernel replay ([`coverage-478.txt`](verification/coverage-478.txt))**:
   - Checked with `con-ron --verified` (binary SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de`).
   - Accepted a cumulative acyclic dependency graph of **14,649 modules** and **75,457 import edges** (14,100 verified base modules including the generated radius certificates plus 549 additional Hubbard proof modules), with all source and `.olean` hashes rechecked.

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

- The Lean kernel and `con-ron` directly check every numerical inequality
  underlying $R^2 \ge 81/10000$; no floating-point calculation or external
  solver verdict is trusted as an axiom.
- No independent human peer review, source-author endorsement, or external
  registry acceptance (including Palomar Registry acceptance) is claimed.
