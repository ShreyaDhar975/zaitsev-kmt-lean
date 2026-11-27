# WP-G notes — `Zaitsev/Proofs/Z96/LocalCLT.lean` (namespace `Zaitsev.Z96`, prefix `LC_`)

**Status:** complete. Compiles with no errors and no warnings. No `sorry`. 936 lines.
`#print axioms` (checked from a separate file that imports the module) for `LC_lemma_2_1`,
`LC_lemma_2_1_deriv`, `LC_lemma_3_1`, `LC_T1_21`, `LC_T1_31`, `LC_integrable_of_tail`,
`LC_tail_of_lintegral`, `LC_norm_charFun_le`: only `propext, Classical.choice, Quot.sound`.
The `.olean`/`.ilean` are built under `.lake/build/lib/lean/Zaitsev/Proofs/Z96/`; `Lemma14.olean` was built too.

Imports `GaussA`, `FourierB`, `Lemma14`. Does **not** import `AstarF` (WP-F): the lemmas take the
tail bounds as plain hypotheses. Use the bridges below to feed them from `AF_Astar`.

## Conventions
* `Q = covQuad F` stands for `⟨Dt,t⟩`, `G(D) = gaNorm Q`, and `⟨D⁻¹v,v⟩ = gaQInv Q v`.
* `σ` is any Rayleigh lower bound `σ²‖t‖² ≤ Q t`. The paper takes `σ² = λ_min`. `IsPDQuad Q` is derived
  from it (`LC_isPDQuad`).
* The region is `LC_T2 d τ κ = {t | κ ≤ ‖t‖τd}` (G3). `AF_region d τ ρ` is `LC_T2 d τ (1/ρ)` up to
  rewriting. `T₁` is the complement.
* Tail hypotheses are in Bochner form `((2π)^d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖f t‖ ≤ B`, together with
  `Integrable (charFunV F)`.
* Densities: any `p` with `IsContDensity F p`. It is identified with `FB_densV` by uniqueness.

## Results

| paper | Lean | statement |
|---|---|---|
| (2.9) | `LC_exp_sub_le` | `‖e^{z₁}−e^{z₂}‖ ≤ ‖z₁−z₂‖ max(‖e^{z₁}‖,‖e^{z₂}‖)` |
| (1.11), any mean | `LC_norm_charFun_le` | `ClassA`, `‖t‖τ<1` ⇒ `‖F̂(t)‖ ≤ exp(−½Q(t)(1−‖t‖τ/3))` (via centring) |
| (2.10)–(2.11) | `LC_T1_21` | `‖t‖τd<1`: `‖F̂(t) − e^{i⟨t,EF⟩}e^{−Q/2}‖ ≤ 14 x₀ e^{−(1−1/(2d))Q/2}`, `x₀ = τd√d/σ` |
| 2.1 (2) | `LC_lemma_2_1` | see below |
| 2.1 (4) | `LC_lemma_2_1_deriv` | see below |
| (3.4) | `LC_pair_cov_le` | `ε² ≤ ½` ⇒ `Q₁+Q₂ ≤ 4Q_k` |
| (3.5)–(3.6) | `LC_T1_31` | `‖t‖τd<½`: `‖F̂₁−F̂₂‖ ≤ 1152 d(ε²+dτ²/σ²) Σ_k e^{−(1−1/(2d))Q_k/2}` |
| 3.1 (2) | `LC_lemma_3_1` | see below |

* **`LC_lemma_2_1`.** Hypotheses: `ClassA d τ F`, `0<d`, `0<τ`, `0<σ`, `0<κ≤1`, `hlow`, `F̂ ∈ L¹`,
  tail `≤ B`, and `x₀ ≤ κ/2`. Conclusion:
  `|p x − G(Q) e^{−gaQInv Q (x − meanV F)/2}| ≤ B + (20 + 4/κ) x₀ G(Q)`.
  * The mean is **arbitrary**. The Gaussian is `N(EF, D)`.
  * With the paper's `B = x₀G` this is `c₁ = 21 + 4/κ`, and `c₂ = κ/2`.
* **`LC_lemma_2_1_deriv`.** Hypotheses: `ClassA`, `0<d`, `0<σ`, `κ ≤ 1`, `hlow`, `F̂ ∈ L¹`,
  `⟨t,v⟩F̂ ∈ L¹`, and the tail of `‖⟨t,v⟩F̂‖` is `≤ B'`. If
  `HasDerivAt (fun s => p (x + s•v)) D 0`, then `|D| ≤ B' + √3 √(gaQInv Q v) G(Q)`.
  * No smallness of `x₀` is needed.
  * With the paper's `B' = √(gaQInv Q v) G` this gives the paper's constant `4`.
* **`LC_lemma_3_1`.** Hypotheses: `PairR d τ ε F₁ F₂`, `0<d`, `0≤ε`, `ε²≤½`, `0<σ`, `κ≤½`, equal means
  `∀u, ∫⟨u,x⟩dF₁ = ∫⟨u,x⟩dF₂`, common `hlow`, `F̂_k ∈ L¹`, tails `≤ B_k`. Conclusion:
  `|p₁ x − p₂ x| ≤ B₁+B₂ + 1700 d(ε²+dτ²/σ²)(G(Q₁)+G(Q₂))`.

## Restatements / deviations
* **G3 fix.** The regions use `κ`.
  * 2.1 needs `κ ≤ 1`, because on `T₁` it uses `‖t‖τ < 1/d`.
  * 3.1 needs `κ ≤ ½`, because on `T₁` it uses `‖t‖τ < 1/2`, which (1.23) = `lemma_1_4_23` requires.
  * The tails are assumed on `{κ ≤ ‖t‖τd}`.
* **σ in 3.1.** The paper uses `σ² = max_k σ_k²`. Here `σ` is a **common** lower bound for both `Q_k`,
  i.e. `σ ≤ min σ_k`. This is weaker than the paper by at most a factor 3 in `σ²`, because (3.4) gives
  `σ_min² ≥ σ_max²/3`.
* **3.1 right-hand side.** The paper's `max_k G(D_k)` is replaced by `G(Q₁)+G(Q₂)`, which is at most twice it.
  The paper's tail RHS `τ²d²/(σ_k²…)` is replaced by arbitrary `B_k`.
* `ε ≤ 1/√2` is written as `ε² ≤ 1/2`.
* 2.1 requires `0 < τ` (for `GA_tail'`); 2.1(4) and 3.1 only use `0 ≤ τ`, which comes from `ClassA`.
  `0 < d` is assumed throughout.
* Constants are explicit: 14, 20, `4/κ`, `√3`, 1152, 1700.
* Means: 2.1 handles an arbitrary mean through `LC_charFun_centre`, which gives
  `F̂(t) = e^{i⟨t,EF⟩}·(centred law)^(t)`, together with `LC_centre_meanZero`. 3.1 only needs `|F̂_k|`.

## Bridges and helpers for consumers (WP-H, WP-I)
* `LC_integrable_of_tail`: a finite lintegral on `T₂`, plus a bound `M` on `T₁`, plus AE-measurability,
  give `Integrable f`.
  * Use it with `f = charFunV`, `M = 1`.
  * Use it with `f = ⟨t,v⟩F̂`, `M = ‖v‖κ/(τd)`.
* `LC_tail_of_lintegral`: `∫⁻_s ‖f‖ₑ ≤ ofReal((2π)^d X)` (the `AF_Astar` form) gives
  `(2π)^{-d}∫_s ‖f‖ ≤ X`.
* `LC_isPDQuad`, `LC_memLp`, `LC_covQuad_add_const`, `LC_centre_meanZero`, `LC_charFun_centre`,
  `LC_eq_1_11`, `LC_gauss_inv` (Gaussian density = inversion of `LC_gch`), `LC_dens_diff_le`
  (`|p−q| ≤ (2π)^{-d}∫|F̂−ĝ|`), `LC_moment_scale`, `LC_gaNorm_scale_le`, `LC_bern`, and `LC_qinv_pos`.
