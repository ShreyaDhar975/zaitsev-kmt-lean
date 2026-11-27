# WP-A notes (`Zaitsev/Proofs/Z96/GaussA.lean`, namespace `Zaitsev.Z96`)

Imports only `Zaitsev.Defs`. Helper names are prefixed `GA_`; definitions are `gaQF`, `gaNorm`,
`gaQInv`, `IsPDQuad`, `gaCovMat`, `GA_f`, `GA_mulVecEquiv`.

## Conventions
* A covariance is given as a quadratic form `Q : Vec d → ℝ` (e.g. `covQuad F`).
  `IsPDQuad Q` means `Q t = gaQF D t = ⟨D t, t⟩` for some `D.PosDef`.
* `gaNorm Q = ((2π)^d)⁻¹ * ∫ exp(-Q t/2)` is `G_d(D)`. It equals `(2π)^{-d/2}(det D)^{-1/2}`, but no
  determinant appears in any statement.
* `gaQInv Q x = ⨆ u, (2⟨u,x⟩ - Q u)` stands for `⟨D⁻¹x, x⟩` (`GA_qinv_eq`: `= gaQF D⁻¹ x`).
* The minimal eigenvalue is always a hypothesis `∀ t, σ² ‖t‖₂² ≤ Q t` (Rayleigh form).
  `GA_exists_lower` gives some `σ > 0` for any `IsPDQuad Q`.
  `GA_covMat_posDef` gives PD of `cov F` from such a bound.

## Restatements / deviations from blueprint §2.0 I2–I3
* **I2(a) scaling.** Proved as the two-sided bound `e^{-dε}G(Q) ≤ G(Q') ≤ e^{dε}G(Q)` for
  `0 ≤ ε ≤ 1/2` (`GA_scaling`), and in θ form (`GA_scaling_theta`, |θ| ≤ 1). `Q` only needs
  2-homogeneity and an integrable `e^{-Q/2}`. `Q'` only needs measurability.
* **I2(b) Fourier transform.** Stated with `e^{-i⟨t,x⟩}` (`GA_fourier`) and with `e^{+i⟨t,x⟩}`
  (`GA_fourier'`). Proved via a symmetric square root `X` of `D` (CFC) and the linear change of
  variables `Real.map_matrix_volume_pi_eq_smul_volume_pi`. `|det X|` only appears in internal
  lemmas.
* **I2(d) tail (2.14).** The blueprint's `c·(τd/σ)` should read `c·(τd^{3/2}/σ)`, as in 1996b (14).
  With region constant κ, `x := τ d √d / σ ≤ κ/2` and `Q ≥ σ²‖·‖²`:
  `(2π)^{-d}∫_{‖t‖τd ≥ κ} e^{-Q/2} ≤ 8 (x/κ)² G(Q) ≤ (4/κ) x G(Q)` (`GA_tail`, `GA_tail'`).
  There is also a general version for any radius r: the bound is `2^{d/2}e^{-σ²r²/4}G(Q)` (`GA_tail_gen`).
* **I2(e).** `GA_gaNorm_scalar` gives `G(σ²‖·‖²) = (√(2π)^d σ^d)⁻¹`. `GA_gaNorm_scalar'` gives the
  `ClassAstar` form `((2π)^{d/2} σ^d)⁻¹`.
* **κ_dd.** Stated for any vector `x` (`GA_kappa`): `(1+ε)⁻¹|x|²/σ² ≤ ⟨Q'⁻¹x,x⟩ ≤ (1-ε)⁻¹|x|²/σ²`.
  For a unit vector `x` (e.g. `e_d`) and `ε ≤ 1/2`: `|κ_dd − σ⁻²| ≤ 2εσ⁻²` (`GA_kappa_abs`).
* **Polarization.** Stated for linear maps `B A : E →ₗ E →ₗ ℝ` with explicit symmetry
  hypotheses (`GA_polar`).
* **Block factorisation (I2(e)).** `GA_gaNorm_block`: for `Q(t) = Q₁(Fin.init t) + Q₂(t_last)`,
  `G_{d+1}(Q) = G_d(Q₁)·(2π)⁻¹∫e^{-Q₂/2}`. `GA_int_1d` gives `∫ e^{-cr²/2} = √(2π/c)`.
* **Covariance matrix.** `gaCovMat F` has entries `covEntry`. `GA_covQuad_eq` shows
  `covQuad F v = gaQF (gaCovMat F) v` under `MemLp (·ᵢ) 2 F`.
* `GA_enorm2_le`: `‖x‖₂ ≤ √d · |x|_∞`.

## Status
The file compiles with no `sorry`. `#print axioms` on the main results shows only
`propext, Classical.choice, Quot.sound`. All I2 and I3 items of the blueprint are done.
Not done, because the formulation above makes them unnecessary:
* an explicit `det` formula for `gaNorm`;
* eigenvalue API (`lamMin`). Rayleigh bounds are hypotheses, and `GA_exists_lower` gives existence.

Integrability facts for consumers: `GA_integrable`, `GA_moment_integrable`, `GA_integrable_smul`.
