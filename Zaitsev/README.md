# Lean formalization of Zaitsev (1998), "Multidimensional version of the results of Komlós, Major and Tusnády for vectors with finite exponential moments"

A. Yu. Zaitsev, ESAIM: Probability and Statistics 2 (1998), 41–108.

## What is proved

The formalization covers 49 numbered statements of the paper and unnumbered claims ("one can easily verify…").
Each one is stated in Lean 4 and proved, with no hypotheses beyond those of the paper. Highlights:

- **Theorem 1.3** (the multidimensional KMT inequality, `Zaitsev.thm_1_3`);
- **Corollary 1.4** (strong approximation with error `O(log n)` a.s., `Zaitsev.cor_1_4`);
- **Theorems 1.5, 1.6, 6.4 and 9.1**;
- **all lemmas of §§2–9**.

Lemmas 2.14 and 2.15 are quoted in the paper from Zaitsev (1996b, Sib. Math. J. 37, Lemmas 6.1 and 7.1). They
are proved here too, as `Zaitsev.Z96.lemma214` and `Zaitsev.Z96.lemma215` in `Proofs/Z96/`. That required
formalising the needed parts of 1996b (Lemmas 1.1–1.4, 2.1, 3.1, 4.1, 5.1, 6.1, 7.1).

- There is no `sorry`, `admit`, `axiom` or `native_decide` in the Lean code.
- Each of the 49 theorems depends only on `propext`, `Classical.choice` and `Quot.sound`.
- Each of the 49 theorems appears exactly once, with its docstring, `FAITHFULNESS NOTE`s and proof, under its
  final name `Zaitsev.X`. It is declared as `theorem _root_.Zaitsev.X` inside a helper namespace.
- Helper lemmas live in `Zaitsev.Proved.*` (proofs for the 1998 paper) and `Zaitsev.Z96.*` (1996b).

The 49 names, with paper references, are listed in `tools_zaitsev/theorem_names.txt`. They are, in paper order:

- **§1:** `thm_1_3`, `claim_1_4a`, `cor_1_4`, `thm_1_5`, `thm_1_6`, `remark_1_7`, `claim_1_2a`.
- **§2:** `classA_mono`, `classA_conv`, `gaussian_mem_classA`, `classA_zero_iff`, `eq_2_2`, `remark_2_3`,
  `lemma_2_4`, `lemma_2_5`, `cor_2_6`, `lemma_2_7`, `lemma_2_8`, `remark_2_9`, `lemma_2_11`.
- **§3:** `lemma_3_1`–`lemma_3_3`.
- **§4:** `lemma_4_1`–`lemma_4_3`.
- **§5:** `claim_5_0`, `eq_5_12`, `lemma_5_1`, `cor_5_3`, `remark_5_4`.
- **§6:** `lemma_6_1`, `lemma_6_2`, `claim_6_14`, `thm_6_4`, `lemma_6_5`, `claim_6_61`.
- **§7:** `remark_7_1`, `lemma_7_2`.
- **§8:** `claim_8_0`, `eq_8_9`, `eq_8_14`, `lemma_8_1`–`lemma_8_3`, `eq_8_98_8_100`.
- **§9:** `thm_9_1`, `lemma_9_2`, `lemma_9_3`.

## Build and verify

The project uses Lean 4.36.0 and Mathlib v4.36.0.

```
lake exe cache get                     # prebuilt Mathlib
lake build Zaitsev                     # all modules (slow, memory hungry)
lake env lean tools_zaitsev/verify.lean
grep -rnw --include=*.lean 'sorry\|admit\|axiom\|native_decide' Zaitsev Zaitsev.lean   # no output
```

`verify.lean` does the following:

- checks that the 49 theorems `Zaitsev.X` exist and are theorems;
- checks that each depends only on the three standard axioms;
- checks that no duplicate copies `Zaitsev.Proved.X` or `Zaitsev.Main.X` exist;
- writes the types to `Zaitsev/types_after.txt`.

`Zaitsev/types_before.txt` holds the types of the same theorems, dumped before the final restructuring; the two
files are identical. On success, `verify.lean` reports: `49 theorems checked, 0 problems; axiom sets:
[([propext, Classical.choice, Quot.sound], 49)]`.

## File map (`Zaitsev/`)

| File | Contents |
|---|---|
| `Defs.lean` | Definitions only: `Vec`, `enorm2`, `ClassA`, `PairR`, `ClassAstar`, `IsGaussianLaw`, couplings, `Delta`, the dyadic scheme, `S8Data`, … |
| `Imported.lean` | `Imported.Lemma214`, `Imported.Lemma215`: the statements of 1996b Lemmas 6.1/7.1, as `Prop`s. They are proved in `Proofs/Z96/Lemma61b.lean` and `Proofs/Z96/Lemma71b.lean`. |
| `Proofs/ClassA.lean` | §2 class `A_d(τ)` facts (a)–(c), (2.2), Remark 2.3, Lemmas 2.4–2.8, Cor 2.6, Remark 2.9. |
| `Proofs/Laplace.lean` | Claim 1.2a. |
| `Proofs/Easy.lean` | Remarks 1.7, 5.4, 7.1; Lemmas 2.11, 5.1, 6.1, 9.3; Cor 5.3; (5.12); (8.9); (8.14). |
| `Proofs/Cor14.lean` | Claim 1.4a; Cor 1.4 from Thm 1.3. |
| `Proofs/Quantile.lean` | Claim 5.0: the dyadic quantile scheme yields the right laws. |
| `Proofs/Z96/*.lean` | Zaitsev (1996b): Gaussian toolkit (`GaussA`), Fourier inversion and tilting (`FourierB`), Lemma 1.1/1.3 (`ClassC`), Lemma 1.2 (`Saddle`), Lemma 1.4 (`Lemma14`), `A*` stability (`AstarF`), Lemmas 2.1/3.1 (`LocalCLT`), 4.1, 5.1, 6.1 (`Lemma61`, `Lemma61b`: `Z96.lemma214`), 7.1 (`Lemma71`, `Lemma71b`: `Z96.lemma215`). |
| `Proofs/Sec3.lean`, `Proofs/Sec4.lean` | Lemmas 3.1–3.3 and 4.1–4.3. |
| `Proofs/Sec6a.lean`–`Sec6h.lean` | Lemma 6.2, (6.14), Lemma 6.5, (6.61), Theorem 6.4. |
| `Proofs/Sec7.lean`–`Sec7e.lean` | Lemma 7.2. |
| `Proofs/Sec8a.lean`–`Sec8e.lean` | Claim 8.0, Lemmas 8.1–8.3, (8.98)–(8.100), Theorem 1.5. |
| `Proofs/Sec9.lean`, `Proofs/Sec9b.lean` | Thm 9.1 → Thms 1.6, 1.3 (Berkes–Philipp gluing); Lemma 9.2. |
| `Proofs/Final.lean` | Theorems 9.1, 1.6, 1.3 and Corollary 1.4 (assembly). |
| `Counterexamples.lean` | Lean disproofs of three first formal statements (see Corrections). |
| `All.lean` | Imports everything; `Zaitsev.lean` imports only `All`. |
| `NOTES.md` | Modelling choices, corrections, constants (consolidated notes). |
| `docs/` | Blueprints, planning documents, the original per-file notes, the paper text. |
| `sources/` | Zaitsev (1996b) PDF and text (the 1998 paper PDF is in the repository root `source/` of the standalone copy). |

Outside `Zaitsev/`: `tools_zaitsev/verify.lean` (verification), `tools_zaitsev/usage.lean` (computes declarations
unused by the 49 theorems), `tools_zaitsev/build.sh` + `order.py` (compile modules one at a time in dependency
order with `lake env lean -o`; it calls a serialising wrapper `lc.sh` via an absolute path from the original machine, adjust before reuse), `tools_zaitsev/theorem_names.txt` (name, file:line, paper label).

## Modelling choices (summary; details in `NOTES.md`)

- **Norms.** `Vec d = Fin d → ℝ`. Mathlib's `‖·‖` is the paper's max norm `|·|`, and the paper's Euclidean norm
  is `enorm2`.
- **Couplings.** "Construct on a probability space independent `X_k` and Gaussian `Y_k`" is a coupling
  measure `μ` on pairs with product marginals (`Measure.pi`, or `Measure.infinitePi` for sequences).
- **Exponential moments** use the lower Lebesgue integral `∫⁻`, so that non-integrability cannot make a bound
  vacuous.
- **Constants.** Absolute constants are `∃`-quantified before `d, n, τ, λ`. In §§6–8 they come after the fixed
  law `H : SmoothH`.
- **Lemmas 2.14/2.15** are specialised to covariance `σ² I` (the only case used), with `τ > 0`. In them, the
  paper's dimension `d` is Lean's `d + 1`.
- **Dyadic scheme (§5).** The conditional distribution functions are only determined a.e. So the pointwise
  estimates (Lemmas 6.5, 7.2, 8.1, (6.61)) hold `∀ᵐ y`, for every admissible version (`IsCDFSystem`).
- **Added side conditions:** `1 ≤ d` (where the paper tacitly assumes it), `1 ≤ p` in Lemma 7.2, and `0 < τ`
  in Lemma 2.11.

## Corrections found (details and Lean names in `NOTES.md`)

- **Remark 2.9 needs `0 ≤ τ ∨ 0 < m`.** For `m = 0`, `τ < 0` the literal statement is false; this is proved
  in Lean (`Counterexample.ClassA_remark_2_9_false`).
- **The Gaussian law needs a PSD quadratic `Q`.** With "`G` has characteristic function `exp(i⟨t,m⟩ − Q(t)/2)`"
  for an arbitrary `Q`, the three-point law `⅔δ₀ + ⅙δ₁ + ⅙δ₋₁` qualifies. But its Laplace transform vanishes,
  so it lies in no `A_d(τ)`. This disproves the uncorrected fact (c) and `classA_zero_iff`
  (`Counterexample.ClassA_gaussian_mem_classA_false`, `…_classA_zero_iff_false`). The final statements require
  `Q t = ⟨t, S t⟩` with `S` positive semi-definite.
- **Lemma 7.2 proof gap.** The source level `G'_i(v_i)` must lie in `(0,1)`, which holds only a.e. Outside
  that set the quantile is a junk value. The paper's (7.26) argument is circular and was replaced.
- **Gaussian tail bound.** The tail estimate has the factor `τ d^{3/2}/σ`, not `τ d/σ` (as written in the
  blueprint restatement of 1996b (14)).
- **1996b Lemma 1.1 (12)–(13).** These are false with absolute constants on the whole range `‖h‖τ < 1`. They are
  proved for `‖h‖τ ≤ 1/2`, plus sharp versions for `‖h‖τ < 1`; every application has `‖h‖τ ≤ c/d`.
- **1996b Lemma 3.1, `d = 1`.** The proof uses `‖t‖τ < 1/2`, which fails on `{‖t‖τ < 1/d}` when `d = 1`. Fixed by
  parametrised Fourier regions `{κ ≤ ‖t‖τd}` with `κ ≤ 1/2`.
- **The same gap in 1996b Lemma 5.1(10).** Here it is closed by `L51_tail`, which covers the annulus
  `1/2 ≤ ‖t‖(2τ)d < 1`, so the paper's hypothesis `A*(τ,2,2)` is kept.
- **Typos in 1996b:**
  - 5.1(3): `D^{-1/2}` should be `D^{1/2}`;
  - 6.1(30)–(31): `(D')^{1/2}` should be `(D')^{-1/2}`;
  - 5.1(32): wrong equation references;
  - the reference [21] should be [22].
- **Typos in the 1998 paper:**
  - p. 103: "Lemma 9.2" should be Lemma 9.3;
  - (9.26): the sum should start at `j = 2`;
  - (6.9) is garbled.
- **Lemma 2.11, `B = 0`:** the Lean value is 0, where the paper's is `+∞`.
- **Steps the paper only sketches, reconstructed here:** Claim (6.61); Lemma 9.2 (`A_d(c₇₀)` part); (6.14)
  (mixtures, for the specific mixture used); Cor 1.4 (needs Claim 1.4a, normalisation of singular covariance,
  and doubly-exponential blocking).

## Constants

All constants are explicit, though not optimised. For example, Lemma 2.14 has `c₁ = 1/1000`, …, `c₆ = 1/20000`,
and (2.16) holds with the paper's constant 2.88. See `NOTES.md`.
