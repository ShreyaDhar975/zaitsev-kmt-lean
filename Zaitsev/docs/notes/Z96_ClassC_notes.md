# WP-C notes — `Zaitsev/Proofs/Z96/ClassC.lean` (namespace `Zaitsev.Z96`)

**Status:** complete, compiles cleanly (no sorry). `#print axioms` (checked on a copy):
only `propext, Classical.choice, Quot.sound`. No `.olean` built yet (compiled with `lake env lean`).

Imports only `Zaitsev.Proofs.ClassA`; reuses `Proved.ClassA_d12`, `ClassA_eq_2_4` (=(7)),
`ClassA_line_deriv`, `ClassA_logL_unique`, etc. Helpers are prefixed `ClassC_`.

## Definitions (quadratic-form only, no determinants / `D^{±1/2}`)

- `ClassC_covBil F u v := (covQuad F (u+v) − covQuad F (u−v))/4`  (= `⟨Du,v⟩`).
  `ClassC_covBil_self`, `ClassC_covBil_symm`, `ClassC_covQuad_par` (parallelogram),
  `ClassC_covQuad_smul`, `ClassC_covQuad_cont` (continuity of `covQuad (conj F h)`).
  Bridge: `ClassC_T2_real`: `∇²φ(h)[u,v] = covBil (conj F h) u v` (real `h`, `‖h‖τ<1`).
- `ClassC_gaussMass Q := ∫ exp(−Q t/2) dt` (Lebesgue on `Vec d`). For `Q = ⟨D·,·⟩` this is
  `(2π)^d · G_d(D)` with WP-A's `G_d`; converting is a constant factor.
- `ClassC_lamMin d Q := sInf (Q '' {‖v‖ = 1})` (`= σ²`, Rayleigh minimum).

## Results

| paper | Lean | form |
|---|---|---|
| I5 | `ClassC_seg_ftc`, `ClassC_seg_taylor2`, `ClassC_seg_bound1`, `ClassC_seg_bound2`, `ClassC_cline_deriv`, `ClassC_taylor1` | general analytic `φ` on `U`, complex `z₀, w`, any order `n` (covers real and `it` directions) |
| 1.1(8) | `lemma_1_1_8` (covBil), `lemma_1_1_8_deriv` (`∇²φ`) | `‖h‖τ<1`, exact constant 1 |
| 1.1(9) | `lemma_1_1_9` | `E ξ = 0`, `‖h‖τ<1`: `|E⟨ξ̄(h),u⟩ − ⟨Dh,u⟩| ≤ ½‖h‖τ√⟨Du,u⟩√⟨Dh,h⟩` |
| 1.1(12) | `lemma_1_1_12_sharp` (`‖h‖τ<1`), `lemma_1_1_12` (`‖h‖τ≤1/2`) | see below |
| 1.1(13) | `lemma_1_1_13_sq` (`‖h‖τ<1`), `lemma_1_1_13` (`‖h‖τ≤1/2`), `lemma_1_1_13_pt` | see below |
| 1.3 | `lemma_1_3` (complex `w`), `lemma_1_3_real`, `lemma_1_3_gen` | see below |
| Rem 1.1 | `remark_1_1` | `‖h₁‖τ<1` (only `h₁` restricted) |
| — | `ClassC_bound3` | (1.3) holds for **every** `φ` with `IsLogLaplace τ F φ` |

All main statements take an arbitrary `φ` with `IsLogLaplace τ F φ` where derivatives appear.

## Statement fixes / choices

- **(12)** (G2: false near `‖h‖τ→1` with absolute `c`). Restated without determinants:
  - sharp, `ε=‖h‖τ<1`: `√(1−ε)^d G(D(h)) ≤ G(D) ≤ √(1+ε)^d G(D(h))`;
  - safe range `ε ≤ 1/2`: `e^{−dε/2} G(D) ≤ G(D(h)) ≤ e^{dε} G(D)` (i.e. `c = 1`).
  If `exp(−⟨Dt,t⟩/2)` is not integrable (degenerate `D`), both masses are `0` and the statements
  hold trivially (proved, not assumed).
- **(13)** squared form for `ε<1`: `(1−ε)σ² ≤ σ(h)² ≤ (1+ε)σ²`; for `ε ≤ 1/2`:
  `e^{−ε}σ ≤ σ(h) ≤ e^{ε/2}σ` with `σ = √lamMin`. For `d = 0` both sides are `0`.
- **Lemma 1.3** proved with `≤` (not `<`), for complex `z` with `‖z‖τ < 1/2`, complex `w`,
  real `u, v` (the class-A bound (1.3) is only available for real `u, v`). The general form
  `‖d_w d_u d_v²φ(z)‖·(1−‖z‖τ) ≤ ‖w‖τ‖u‖τ⟨Dv,v⟩` holds for all `‖z‖τ<1`.
  The argument order is `iteratedFDeriv ℂ 4 φ z ![w, u, v, v]` (`w` first).
- **(9)**: `⟨Dh,u⟩` is `ClassC_covBil F h u`; mean via `∫ dot u x ∂(conj F h)`.
