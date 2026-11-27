# Sec9b notes: Lemma 9.2 (`Zaitsev/Proofs/Sec9b.lean`)

## Status

`Zaitsev.Proved.lemma_9_2` is proved with exactly the type of `Zaitsev.lemma_9_2`
(checked in the file by `example : type_of% … = type_of% … := rfl`).

- No `sorry`, no `axiom`. `#print axioms Zaitsev.Proved.lemma_9_2` (run on a copy): `[propext, Classical.choice, Quot.sound]`. The file compiles with only deprecation/style warnings; no olean was built (`lake env lean` only).
- Imports `Zaitsev.Proofs.Sec6b` (hence `Laplace`, `ClassA`, `Sec6a`) and `Zaitsev.Proofs.Easy`.
- All helpers are prefixed `Z9b_`.
- Constants: `c₆₉ = 600`, `c₇₀ = max (16κ) (48κ³)` with `κ = 16·24·K`, `K = 3(6 + 2e⁴⁰)`.
  These are absolute (huge, but that is irrelevant for the statement).

## Faithfulness

No discrepancy found: the statement as typed (max norm `‖·‖` on `Vec d`, `StdSummand d 1 F`,
`SameMom123`, `ClassA d c₇₀ G`) is true and proved as stated.

## Construction (simpler than the paper's (9.21)–(9.34))

Let `R = 40(1 + log d)`, `w(x) = 1` if `‖x‖ ≤ R` and `w(x) = d‖x‖/R` otherwise,
`s = ∫ w³ dF`, `c = s^{1/3}`, `ρ = w³/s`, `ν = ρ·F` (a probability measure),
`Y(x) = (c/w(x))·x`. Then pointwise `ρ Y⊗Y⊗Y = x⊗x⊗x` and `ρ Y⊗Y = w x⊗x / c`.

- **Single layer instead of the infinite layer mixture.** Outside the box the point is rescaled
  to max norm `cR/d` and Euclidean norm `≤ cR/√d ≤ 160` (using `1 + log d ≤ 2√d`).
- **Tails.** From `ZEasy_mgf_bound` (Taylor form of (2.5)): `E e^{|x_i|/2} ≤ 6`, so
  `E e^{‖x‖/2} ≤ 6d` and `∫_{‖x‖>R} ‖x‖³ dF ≤ 2304 d e^{-R/4} ≤ d⁻⁴`.
  Hence `s ≤ 1 + 1/d` and `e := ∫ (w-1)‖x‖₂² dF ≤ 1/d`.
- **`γ` depends on `F`.** `γ = 1/(1 + e + 1/d)`; then `D₁ = (γ/c) M` with
  `M = ∫ w x xᵀ dF` satisfies `0 ≤ I - D₁` and `(I - D₁)_{kk} ≤ 5/d`.
- **Covariance correction without a product measure.** Let `X = (I - D₁)^{1/2}`
  (`ClassA_psd_factor`) and `V_k = √d X e_k`, so `‖V_k‖₂ ≤ √5` and `(1/d)Σ_k V_k V_kᵀ = I - D₁`.
- **`G` is a finite mixture.** `G = Σ_{k,σ,β} (p_β/2d) · ν ∘ (x ↦ a_β Y(x) + σ V_k)⁻¹`, where
  `(a_β, p_β)` is Yurinskii's two-point law with parameter `γ` (the Lemma 9.3 identities are
  re-proved by `linear_combination`). Every moment of `G` is then `∫ ρ·(finite sum) dF`, and the
  finite sums collapse by pointwise algebra (`Z9b_G_mean`, `Z9b_G_cov`, `Z9b_G_third`).
- **Support.** `‖a_β Y + σ V_k‖ ≤ 6·2R + 3 ≤ 15R = 600(1 + log d)`.

## `L(G) ∈ A_d(c₇₀)`: the criterion `Z9b_crit`

If `G` is a probability law with bounded support, mean `0`, `cov = I`, and
`∫ e^{a|⟨t,x⟩|} dG ≤ K` for all `‖t‖₂ ≤ 1`, then `G ∈ A_d(max(16κ, 48κ³))`, `κ = 16K/a`.

- `cLaplace G` is entire (`ZL_A0_analytic` + `ZL_lap_eq`, bounded support).
- On `‖z‖ < a/(16K)`: `|L(z) - 1| ≤ ∫ (e^{|⟨Re z,x⟩| + |⟨Im z,x⟩|} - 1) dG ≤ 1/4`
  (`Z9b_lap_close`). So `φ = log L` is analytic with `|φ| ≤ 1/2`.
- Three one-variable Cauchy estimates (`Z9b_cauchy3`, built on `Z6b_cauchy_dir`) give
  `|d_u d_v² φ(z)| ≤ 32κ³ ‖u‖‖v‖² = 32κ³ ‖u‖ covQuad G v`.

For `G` from the construction, `a = 1/24` and `K = 3(6 + 2e⁴⁰)` (`Z9b_G_exp`). Inside the box
this uses `E_F e^{|⟨t,x⟩|/2} ≤ 6`; outside, the rescaled points have Euclidean norm `≤ 160`.
