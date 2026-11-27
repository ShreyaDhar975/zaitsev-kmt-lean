# WP-B notes (`Zaitsev/Proofs/Z96/FourierB.lean`)

Status: **compiles, no sorry, no new axioms** (checked with `#print axioms` on a copy: only
`propext, Classical.choice, Quot.sound`). 783 lines. Imports `Zaitsev.Proofs.ClassA` only.

## Delivered (namespace `Zaitsev.Z96`, prefix `FB_`)

### I1: Fourier inversion for measures
Hypotheses everywhere: `[IsFiniteMeasure μ]`, `hi : Integrable (charFunV μ)`. Probability is not needed.
* `FB_densV μ : Vec d → ℝ` (the density) and
  `FB_isContDensity : IsContDensity μ (FB_densV μ)`, i.e. continuous, `≥ 0`, `μ = vol.withDensity`.
* `FB_densV_formula`: `↑(FB_densV μ x) = ((2π)^d)⁻¹ * ∫ t, cexp (-(I * dot t x)) * charFunV μ t`.
* `FB_densV_le`: `FB_densV μ x ≤ ((2π)^d)⁻¹ * ∫ ‖charFunV μ t‖`.
* uniqueness: `FB_isContDensity_unique : IsContDensity μ p → IsContDensity μ q → p = q`, and
  `FB_isContDensity_formula`: any continuous density satisfies the inversion formula.
  General form: `FB_dens_unique` (any open-positive σ-finite measure).
* C¹ along `v`, with extra hypothesis `hv : Integrable (fun t => (dot t v : ℂ) * charFunV μ t)`:
  `FB_densV_hasDerivAt_line : HasDerivAt (fun s => FB_densV μ (x + s • v)) (FB_dDens μ v (x + s₀ • v)) s₀`,
  `FB_dDens_cont : Continuous (FB_dDens μ v)`,
  `FB_dDensC_eq`: `↑(FB_dDens μ v x) = ((2π)^d)⁻¹ * ∫ (-(I*⟨t,v⟩)) e^{-i⟨t,x⟩} μ̂(t) dt` (`FB_dDensC`).
* Core on a general finite-dim inner product space `V` with Mathlib `charFun`/`𝓕`:
  `FB_eq_withDensity`, `FB_p_cont`, `FB_p_nonneg`, `FB_p_int`, `FB_pC_eq`, with `FB_p μ = Re 𝓕(μ̂(2π·))`.
* Bridge: `FB_e d := MeasurableEquiv.toLp 2 (Fin d → ℝ)`, `FB_e_mp` (volume preserving),
  `FB_inner_e`, `FB_charFun_map : charFun (μ.map (FB_e d)) (FB_e d s) = charFunV μ s`,
  `FB_int_transfer`.

### I4: tilting calculus
* (1.3) `FB_conj_density : IsContDensity F p → IsContDensity (conj F h) (fun x => e^{⟨h,x⟩} p x / ∫ e^{⟨h,y⟩} dF)`,
  plus `FB_Z_density : ∫ e^{⟨h,y⟩} dF = ∫ e^{⟨h,y⟩} p y dy`.
* `FB_charFun_conj`: for `IsLogLaplace τ F φ`, `‖h‖τ < 1`, `‖h+it‖τ < 1`:
  `charFunV (conj F h) t = cexp (φ (h + i t) - φ h)`.
* Remark 1.1: `FB_conj_conj : conj (conj F h₁) h₂ = conj F (h₁ + h₂)` (needs `e^{⟨h₁,x⟩} ∈ L¹(F)`).
* (6.12): `FB_marg_conj : margInit (conj F (Fin.snoc h' 0)) = conj (margInit F) h'`.
  Generic: `FB_tilted_map : (μ.map T).tilted f = (μ.tilted (f ∘ T)).map T`.
* Translation by any `a`, for example centring `a = -meanV (conj F h)`:
  `FB_conj_map_add`, `FB_charFunV_map_add`, `FB_classA_add_const` (`ClassA d τ`),
  `FB_classAstar_add_const` (`ClassAstar d τ δ ρ σ`), `FB_pairR_add_const` (`PairR d τ 0`, common shift),
  `FB_covEntry_add_const`. Side lemmas: `FB_classA_mono`, `FB_pairR_mono` (monotone in τ), `FB_opNorm2_one_le`.

## Blueprint corrections and restatements
* I1 holds for finite measures (no probability needed). The blueprint's "p real" is built in:
  `FB_densV` is real by definition, and the complex inversion integral is proved to equal it.
* "C¹" is delivered as a directional statement: `HasDerivAt` along every line `x + s v`, with a
  continuous derivative. Full Fréchet `C¹` would need `hv` for a basis of directions; it was not needed.
* The proof route differs from the blueprint sketch: it uses no Schwartz functions or bumps, and
  needs no separate nonnegativity argument.
  - Gaussian damping gives `∫ e^{-‖w‖²/c} 𝐞(-⟪w,x⟫) g(w) dw = ∫ K_c(y-x) dμ(y) ≥ 0`, with
    `g = μ̂(2π·)`. This uses Fubini and `fourier_gaussian_innerProductSpace'`.
  - The mass identity is `∫ e^{-‖x‖²/c} p → μ(V)`, proved with `integral_fourierIntegral_smul_eq_flip`
    and `tendsto_integral_gaussian_smul'`. Fatou then gives `p ∈ L¹`.
  - Mathlib's `Integrable.fourierInv_fourier_eq` then gives `charFun (p·Leb) = charFun μ`, and
    `Measure.ext_of_charFun` concludes.
* Translation invariance of `R_d(τ,ε)` is proved only for `ε = 0`, the only case used, via the
  existing `ClassA_pairR_map`.

## Remaining items (not done in WP-B)
1. The (6.9)–(6.11) bookkeeping `E e^{⟨h,ξ⟩−⟨h,x⟩}` is not formalised beyond `FB_Z_density` and
   `FB_conj_density`. Its exact form should be fixed when WP-J states what it needs.
2. Full Fréchet differentiability / `ContDiff ℝ 1` of the density is not formalised. If WP-L (G12)
   needs it, combine `FB_densV_hasDerivAt_line` over the basis vectors.
3. `E ξ̄(h) = ∇φ(h)` and `cov ξ̄(h) = ∇²φ(h)` were not redone; they are already `Zaitsev.Proved.ClassA_d12`.
4. Translation invariance of the **general-D** `A*` predicate belongs to WP-F. The proof pattern is
   `FB_classAstar_add_const`, which only uses `‖charFunV (conj (F.map (·+a)) h) t‖ = ‖charFunV (conj F h) t‖`
   (`FB_norm_charFun_conj_map_add`) and `FB_covEntry_add_const`.
