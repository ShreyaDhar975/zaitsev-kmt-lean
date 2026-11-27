# WP1 (class A_d) notes — `Zaitsev/Proofs/ClassA.lean`

## Proved, with exactly the types in the current `Statements.lean`

These are checked by `example : type_of% @Zaitsev.Proved.X = type_of% @Zaitsev.X := rfl`:

- `classA_mono`
- `classA_conv`
- `gaussian_mem_classA` (corrected statement)
- `classA_zero_iff` (corrected statement)
- `eq_2_2`
- `remark_2_3`
- `lemma_2_4`
- `lemma_2_5`
- `cor_2_6`
- `lemma_2_7`
- `lemma_2_8`
- `remark_2_9` (corrected statement)

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`.

How the Gaussian statements are proved:

- `S = X·X` with `Xᵀ = X`, from the continuous functional calculus (`ClassA_psd_factor`).
- `stdGauss d ∈ A_d(0)` with `φ(z) = Σ zᵢ²/2` (`ClassA_stdGauss`).
- The affine image `X·ξ + m` is in `A_d(0)` by Lemma 2.5, and its characteristic function is computed in `ClassA_affGauss_charFun`.
- Uniqueness from characteristic functions goes through `EuclideanSpace` and `Measure.ext_of_charFun` (`ClassA_ext_charFunV`).
- The direction `→` of `classA_zero_iff` uses `S = (covEntry F i j)`, shown positive semidefinite in `ClassA_covMat_spec`.

## History: the original statements were false (lemmas kept in the file)

- `ClassA_remark_2_9_false`: the old `remark_2_9`, without `0 ≤ τ ∨ 0 < m`, fails at `m = 0`, `τ = -1`.
- `ClassA_gaussian_mem_classA_false` and `ClassA_classA_zero_iff_false`: the old statements, without a quadratic `Q`, are refuted by the law ⅔δ₀ + ⅙δ₁ + ⅙δ₋₁ (`ClassA_ce`).

## Not proved: `claim_1_2a`

### Blocking sub-lemma (missing from Mathlib, and not built here)

> **Multivariable analyticity of the Laplace transform.** For a probability law `F` on `Vec d` with bounded support, `z ↦ ∫ exp(∑ zᵢ xᵢ) dF` is `AnalyticOnNhd ℂ` on all of `Fin d → ℂ`.

Mathlib has no Osgood/Hartogs theorem (differentiable ⇒ analytic in several variables) and no analyticity results for parametric integrals. I searched for both.

Planned proof of the sub-lemma (not formalised):

- Build an explicit `FormalMultilinearSeries`: `p n = (n!)⁻¹ • ∫ (mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap (fun _ => ℓ_x) dF`, a Bochner integral in the space of continuous multilinear maps.
- Prove `‖p n‖ ≤ Cⁿ/n!`, which gives infinite radius.
- Prove `HasFPowerSeriesOnBall L p 0 ⊤` using `integral_tsum` / dominated convergence.

### What would remain after that (feasible with the tools in this file)

1. **Definition of `φ`.** Put `φ = Complex.log ∘ L` with constant `c = 4`. Then `|⟨z, x⟩| ≤ cnorm2 z · τ < 1/4` on the support, so `|L − 1| < 1/2`, so `L` stays in the slit plane.
2. **Third-derivative formula.**
   - By `ClassA_line_deriv`, `D³φ(z)[u,v,v] = d/ds|₀ D²φ(z+su)[v,v]`.
   - `D²φ(z')[v,v] = A₂/A₀ − (A₁/A₀)²` with `A_k(z') = ∫ ⟨v,x⟩ᵏ e^{⟨z',x⟩} dF`. This is a 1-D differentiation under the integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), done as in `ClassA_d123`.
   - This gives `D³φ(z)[u,v,v] = E_z[(U − E_z U)(V − E_z V)²]`, where `E_z` is the complex-tilted mean.
3. **The estimate.** Show `|E_z[(U−b)(V−a)²]| ≤ C‖u‖τ Var_F⟨v,ξ⟩`, using `|A₀| ≥ 1/2`, `|U − b| ≤ 2e^{1/4}‖u‖τ` and `|a − E_F V| ≤ C·√Var`.

Estimated size: roughly 400–600 further lines.
## Clash with another file

Resolved: `Easy.lean` no longer defines `classA_mono`, and no declaration name is now shared between `ClassA.lean` and `Easy.lean`.

## Main helper lemmas (reusable)

- `ClassA_int_exp`, `ClassA_int_sq`, `ClassA_int_dot`: integrability from `IsLogLaplace`.
- `ClassA_convV_eq`: `convV F G = (F.prod G).map (+)`.
- `ClassA_covQuad_convV`, `ClassA_covQuad_map`.
- `ClassA_opNorm2_le`, `ClassA_AT_le`, `ClassA_Lc_cnorm2`: operator-norm facts.
- `ClassA_map_affine`, `ClassA_pairR_map`, `ClassA_pairR_conv`, `ClassA_sumLaw`, `ClassA_pairR_sumLaw`.
- `ClassA_line_deriv`: derivative along real lines of `iteratedFDeriv`.
- `ClassA_logL_unique`: uniqueness of the analytic logarithm on the ball.
- `ClassA_d12`: `∇φ(h)·u = E⟨u,ξ̄(h)⟩` and `∇²φ(h)[u,u] = covQuad (conj F h) u`.
- `ClassA_d123`: the first three cumulants at `0`.
- `ClassA_eq_2_4`: (2.4).
- `ClassA_conj_mem`: Lemma 2.4 b).
