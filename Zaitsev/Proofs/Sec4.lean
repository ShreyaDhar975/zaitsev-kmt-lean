import Zaitsev.Imported
import Zaitsev.Proofs.Z96.Lemma71b

/-!
# Zaitsev (1998), Section 4: Lemmas 4.2, 4.3, 4.1 (WP4)

Proofs of `Zaitsev.lemma_4_2`, `Zaitsev.lemma_4_3`, `Zaitsev.lemma_4_1` from Lemmas 2.14/2.15
(helpers take `Imported.Lemma214` / `Imported.Lemma215` as hypotheses; the final theorems
instantiate them with `Zaitsev.Z96.lemma214` / `Zaitsev.Z96.lemma215`).

Helper names use the prefix `Z4_`.

Proof strategy for Lemma 4.2 (slightly simplified w.r.t. the paper): instead of inverse
functions `g_±⁻¹` we substitute `u = y ∓ β(y)` directly in the *comparison* integral
(`intervalIntegral.integral_comp_mul_deriv`), and compare the integrands pointwise using the
log-concavity bound (2.24) through a mean value argument.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-! ## Abstract real analysis -/

/-- If `f' ≤ -m` on `[a, c]` then `f c ≤ f a - m (c - a)`. -/
theorem Z4_mvt (f : ℝ → ℝ) {a c m : ℝ} (hac : a ≤ c)
    (hd : ∀ x ∈ Icc a c, ∃ D, HasDerivAt f D x ∧ D ≤ -m) : f c ≤ f a - m * (c - a) := by
  have hdiff : ∀ x ∈ Icc a c, DifferentiableAt ℝ (fun x => f x + m * x) x := by
    intro x hx
    obtain ⟨D, hD, -⟩ := hd x hx
    exact hD.differentiableAt.add ((hasDerivAt_id' x).const_mul m).differentiableAt
  have hanti : AntitoneOn (fun x => f x + m * x) (Icc a c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a c)
    · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hdiff x (Ioo_subset_Icc_self hx)).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨D, hD, hDm⟩ := hd x (Ioo_subset_Icc_self hx)
      have : HasDerivAt (fun x => f x + m * x) (D + m * 1) x :=
        hD.add ((hasDerivAt_id' x).const_mul m)
      rw [this.deriv]; linarith
  have := hanti ⟨le_refl a, hac⟩ ⟨hac, le_refl c⟩ hac
  simp only at this
  linarith

theorem Z4_ii_le_Ioi {v : ℝ → ℝ} (hv0 : ∀ y, 0 ≤ v y) (a c : ℝ) (hvi : IntegrableOn v (Ioi a)) :
    ∫ u in a..c, v u ≤ ∫ u in Ioi a, v u := by
  by_cases h : a ≤ c
  · rw [intervalIntegral.integral_of_le h]
    exact setIntegral_mono_set hvi (ae_of_all _ hv0)
      (ae_of_all _ (fun x (hx : x ∈ Ioc a c) => (Ioc_subset_Ioi_self hx : x ∈ Ioi a)))
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (le_of_lt (not_le.mp h))]
    have h1 : 0 ≤ ∫ u in Ioc c a, v u := setIntegral_nonneg measurableSet_Ioc (fun x _ => hv0 x)
    have h2 : 0 ≤ ∫ u in Ioi a, v u := setIntegral_nonneg measurableSet_Ioi (fun x _ => hv0 x)
    linarith

theorem Z4_ii_mono {v : ℝ → ℝ} (hv0 : ∀ y, 0 ≤ v y) (hvc : Continuous v) {a₁ a₂ b b₂ : ℝ}
    (h1 : a₁ ≤ a₂) (h2 : b ≤ b₂) (h3 : a₁ ≤ b₂) :
    ∫ u in a₂..b, v u ≤ ∫ u in a₁..b₂, v u := by
  by_cases h : a₂ ≤ b
  · exact intervalIntegral.integral_mono_interval h1 h h2 (ae_of_all _ hv0)
      (hvc.intervalIntegrable _ _)
  · rw [intervalIntegral.integral_symm]
    have h4 : 0 ≤ ∫ u in b..a₂, v u :=
      intervalIntegral.integral_nonneg (le_of_lt (not_le.mp h)) (fun x _ => hv0 x)
    have h5 : 0 ≤ ∫ u in a₁..b₂, v u := intervalIntegral.integral_nonneg h3 (fun x _ => hv0 x)
    linarith

theorem Z4_ii_ge_const {v : ℝ → ℝ} (hvc : Continuous v) {a c m : ℝ} (hac : a ≤ c)
    (hm : ∀ x ∈ Icc a c, m ≤ v x) : (c - a) * m ≤ ∫ u in a..c, v u := by
  have := intervalIntegral.integral_mono_on (μ := volume) hac intervalIntegrable_const
    (hvc.intervalIntegrable a c) hm
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

theorem Z4_ii_le_const {v : ℝ → ℝ} (hvc : Continuous v) {a c m : ℝ} (hac : a ≤ c)
    (hm : ∀ x ∈ Icc a c, v x ≤ m) : ∫ u in a..c, v u ≤ (c - a) * m := by
  have := intervalIntegral.integral_mono_on (μ := volume) hac (hvc.intervalIntegrable a c)
    intervalIntegrable_const hm
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

/-! ## Core comparison argument of Lemma 4.2 (one side) -/

theorem Z4_core {σ z b B : ℝ} {v₁ v₂ β β' E : ℝ → ℝ} (hσ : 0 < σ) (hz : 10 * σ ≤ z)
    (hzb : z ≤ b) (hbB : 9 * b / 8 ≤ B) (hv₁c : Continuous v₁) (hv₂c : Continuous v₂)
    (hpos : ∀ y ∈ Icc (8 * σ) B, 0 < v₁ y ∧ 0 < v₂ y ∧ |Real.log (v₁ y / v₂ y)| ≤ E y)
    (hder : ∀ y ∈ Icc (8 * σ) B,
      ∃ D, HasDerivAt (fun x => Real.log (v₁ x)) D y ∧ D ≤ -(y / (8 * σ ^ 2)))
    (hβd : ∀ y, HasDerivAt β (β' y) y) (hβ'c : Continuous β')
    (hβ : ∀ y ∈ Icc z b, 0 ≤ β y ∧ β y ≤ y / 8 ∧ 0 ≤ β' y ∧ β' y ≤ 1 / 2 ∧
      E y + 2 * β' y ≤ 7 * y * β y / (64 * σ ^ 2)) :
    (∫ y in z..b, v₂ y) ≤ ∫ u in (z - β z)..(b - β b), v₁ u ∧
    (∫ u in (z + β z)..(b + β b), v₁ u) ≤ ∫ y in z..b, v₂ y := by
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun y => (hβd y).continuousAt
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hb0 : 0 < b := by linarith
  -- pointwise comparison for the upper bound
  have pwU : ∀ y ∈ Icc z b, v₂ y ≤ v₁ (y - β y) * (1 - β' y) := by
    intro y hy
    obtain ⟨h0, h8, h0', h12, hE⟩ := hβ y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hy8 : y ∈ Icc (8 * σ) B := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨p1, p2, hl⟩ := hpos y hy8
    have hmem : ∀ x ∈ Icc (y - β y) y, x ∈ Icc (8 * σ) B := fun x hx =>
      ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have hmvt := Z4_mvt (fun x => Real.log (v₁ x)) (a := y - β y) (c := y)
      (m := 7 * y / (64 * σ ^ 2)) (by linarith) (fun x hx => by
        obtain ⟨D, hD, hDle⟩ := hder x (hmem x hx)
        refine ⟨D, hD, ?_⟩
        have h78 : 7 * y / 8 ≤ x := by linarith [hx.1]
        have : 7 * y / (64 * σ ^ 2) ≤ x / (8 * σ ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith)
    have hl2 : Real.log (v₂ y) - Real.log (v₁ y) ≤ E y := by
      rw [Real.log_div p1.ne' p2.ne'] at hl
      linarith [neg_abs_le (Real.log (v₁ y) - Real.log (v₂ y))]
    have key : Real.log (v₂ y) + 2 * β' y ≤ Real.log (v₁ (y - β y)) := by
      have : 7 * y / (64 * σ ^ 2) * (y - (y - β y)) = 7 * y * β y / (64 * σ ^ 2) := by ring
      linarith
    have hv1pos : 0 < v₁ (y - β y) := (hpos _ (hmem _ ⟨le_refl _, by linarith⟩)).1
    have h3 : v₂ y * Real.exp (2 * β' y) ≤ v₁ (y - β y) := by
      calc v₂ y * Real.exp (2 * β' y) = Real.exp (Real.log (v₂ y) + 2 * β' y) := by
            rw [Real.exp_add, Real.exp_log p2]
        _ ≤ Real.exp (Real.log (v₁ (y - β y))) := Real.exp_le_exp.2 key
        _ = v₁ (y - β y) := Real.exp_log hv1pos
    have h4 : 1 ≤ Real.exp (2 * β' y) * (1 - β' y) := by
      have := Real.add_one_le_exp (2 * β' y); nlinarith
    calc v₂ y ≤ v₂ y * (Real.exp (2 * β' y) * (1 - β' y)) := le_mul_of_one_le_right p2.le h4
      _ = (v₂ y * Real.exp (2 * β' y)) * (1 - β' y) := by ring
      _ ≤ v₁ (y - β y) * (1 - β' y) := mul_le_mul_of_nonneg_right h3 (by linarith)
  -- pointwise comparison for the lower bound
  have pwL : ∀ y ∈ Icc z b, v₁ (y + β y) * (1 + β' y) ≤ v₂ y := by
    intro y hy
    obtain ⟨h0, h8, h0', h12, hE⟩ := hβ y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have hy8 : y ∈ Icc (8 * σ) B := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨p1, p2, hl⟩ := hpos y hy8
    have hmem : ∀ x ∈ Icc y (y + β y), x ∈ Icc (8 * σ) B := fun x hx =>
      ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have hmvt := Z4_mvt (fun x => Real.log (v₁ x)) (a := y) (c := y + β y)
      (m := y / (8 * σ ^ 2)) (by linarith) (fun x hx => by
        obtain ⟨D, hD, hDle⟩ := hder x (hmem x hx)
        refine ⟨D, hD, ?_⟩
        have : y / (8 * σ ^ 2) ≤ x / (8 * σ ^ 2) :=
          div_le_div_of_nonneg_right hx.1 (by positivity)
        linarith)
    have hl1 : Real.log (v₁ y) - Real.log (v₂ y) ≤ E y := by
      rw [Real.log_div p1.ne' p2.ne'] at hl
      linarith [le_abs_self (Real.log (v₁ y) - Real.log (v₂ y))]
    have hyb : 0 ≤ y * β y := by positivity
    have key : Real.log (v₁ (y + β y)) + β' y ≤ Real.log (v₂ y) := by
      have e1 : y / (8 * σ ^ 2) * (y + β y - y) = 8 * (y * β y) / (64 * σ ^ 2) := by
        field_simp; ring
      have e2 : 7 * y * β y / (64 * σ ^ 2) ≤ 8 * (y * β y) / (64 * σ ^ 2) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    have hv1pos : 0 < v₁ (y + β y) := (hpos _ (hmem _ ⟨by linarith, le_refl _⟩)).1
    have h3 : v₁ (y + β y) * Real.exp (β' y) ≤ v₂ y := by
      calc v₁ (y + β y) * Real.exp (β' y) = Real.exp (Real.log (v₁ (y + β y)) + β' y) := by
            rw [Real.exp_add, Real.exp_log hv1pos]
        _ ≤ Real.exp (Real.log (v₂ y)) := Real.exp_le_exp.2 key
        _ = v₂ y := Real.exp_log p2
    have h4 : 1 + β' y ≤ Real.exp (β' y) := by linarith [Real.add_one_le_exp (β' y)]
    calc v₁ (y + β y) * (1 + β' y) ≤ v₁ (y + β y) * Real.exp (β' y) :=
          mul_le_mul_of_nonneg_left h4 hv1pos.le
      _ ≤ v₂ y := h3
  constructor
  · have hU := intervalIntegral.integral_mono_on (μ := volume) hzb (hv₂c.intervalIntegrable _ _)
      ((show Continuous (fun y => v₁ (y - β y) * (1 - β' y)) by fun_prop).intervalIntegrable _ _)
      pwU
    have hcv := intervalIntegral.integral_comp_mul_deriv (a := z) (b := b)
      (f := fun y => y - β y) (f' := fun y => 1 - β' y) (g := v₁)
      (fun x _ => (hasDerivAt_id' x).sub (hβd x)) (continuous_const.sub hβ'c).continuousOn hv₁c
    exact hU.trans hcv.le
  · have hL := intervalIntegral.integral_mono_on (μ := volume) hzb
      ((show Continuous (fun y => v₁ (y + β y) * (1 + β' y)) by fun_prop).intervalIntegrable _ _)
      (hv₂c.intervalIntegrable _ _) pwL
    have hcv := intervalIntegral.integral_comp_mul_deriv (a := z) (b := b)
      (f := fun y => y + β y) (f' := fun y => 1 + β' y) (g := v₁)
      (fun x _ => (hasDerivAt_id' x).add (hβd x)) (continuous_const.add hβ'c).continuousOn hv₁c
    exact hcv.symm.le.trans hL

/-- One side of Lemma 4.2 in the form of the statement. -/
theorem Z4_side {σ z b B : ℝ} {v₁ v₂ β β' E : ℝ → ℝ} (hσ : 0 < σ) (hz : 10 * σ ≤ z)
    (hzb : z ≤ b) (hbB : 9 * b / 8 ≤ B) (hv₁c : Continuous v₁) (hv₂c : Continuous v₂)
    (hv₁0 : ∀ y, 0 ≤ v₁ y) (hv₁i : Integrable v₁)
    (hpos : ∀ y ∈ Icc (8 * σ) B, 0 < v₁ y ∧ 0 < v₂ y ∧ |Real.log (v₁ y / v₂ y)| ≤ E y)
    (hder : ∀ y ∈ Icc (8 * σ) B,
      ∃ D, HasDerivAt (fun x => Real.log (v₁ x)) D y ∧ D ≤ -(y / (8 * σ ^ 2)))
    (hβd : ∀ y, HasDerivAt β (β' y) y) (hβ'c : Continuous β')
    (hβ : ∀ y ∈ Icc z b, 0 ≤ β y ∧ β y ≤ y / 8 ∧ 0 ≤ β' y ∧ β' y ≤ 1 / 2 ∧
      E y + 2 * β' y ≤ 7 * y * β y / (64 * σ ^ 2))
    (hm1 : β z ≤ β (5 * z / 4)) (hm2 : β z ≤ β b) :
    (∫ u in (z + β (5 * z / 4))..b, v₁ u) ≤ ∫ y in z..b, v₂ y ∧
      (∫ y in z..b, v₂ y) ≤ ∫ u in Ioi (z - β z), v₁ u := by
  obtain ⟨hU, hL⟩ := Z4_core hσ hz hzb hbB hv₁c hv₂c hpos hder hβd hβ'c hβ
  have hb0 : 0 ≤ β b := (hβ b ⟨hzb, le_refl b⟩).1
  constructor
  · refine le_trans ?_ hL
    exact Z4_ii_mono hv₁0 hv₁c (by linarith) (by linarith) (by linarith)
  · exact hU.trans (Z4_ii_le_Ioi hv₁0 _ _ hv₁i.integrableOn)

/-! ## Algebra for Lemma 4.2 -/

theorem Z4_alg1 {k τ σ D δ y : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ) (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hy : 10 * σ ≤ y) :
    k * (τ ^ 2 / σ ^ 2) * (D ^ 2 + δ * (D + y ^ 2 / σ ^ 2) + y ^ 4 / σ ^ 4) +
        2 * (64 * k * τ ^ 2 / σ * (δ / σ + 3 * y ^ 2 / σ ^ 3)) ≤
      7 * y * (64 * k * τ ^ 2 / σ * (D ^ 2 + D * δ + y * (δ / σ + y ^ 2 / σ ^ 3))) /
        (64 * σ ^ 2) := by
  obtain ⟨u, rfl⟩ : ∃ u, y = u * σ := ⟨y / σ, by field_simp⟩
  have hu : 10 ≤ u := by nlinarith
  have e1 : k * (τ ^ 2 / σ ^ 2) * (D ^ 2 + δ * (D + (u * σ) ^ 2 / σ ^ 2) + (u * σ) ^ 4 / σ ^ 4) +
        2 * (64 * k * τ ^ 2 / σ * (δ / σ + 3 * (u * σ) ^ 2 / σ ^ 3)) =
      k * τ ^ 2 / σ ^ 2 * (D ^ 2 + δ * (D + u ^ 2) + u ^ 4 + 128 * (δ + 3 * u ^ 2)) := by
    field_simp; ring
  have e2 : 7 * (u * σ) * (64 * k * τ ^ 2 / σ * (D ^ 2 + D * δ + u * σ * (δ / σ +
        (u * σ) ^ 2 / σ ^ 3))) / (64 * σ ^ 2) =
      k * τ ^ 2 / σ ^ 2 * (7 * u * (D ^ 2 + D * δ + u * δ + u ^ 3)) := by
    field_simp; ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hD0 : 0 ≤ D := by linarith
  have a1 : 0 ≤ D ^ 2 * (7 * u - 1) := mul_nonneg (sq_nonneg D) (by linarith)
  have a2 : 0 ≤ D * δ * (7 * u - 1) := mul_nonneg (mul_nonneg hD0 hδ) (by linarith)
  have a3 : 0 ≤ δ * (6 * u ^ 2 - 128) := mul_nonneg hδ (by nlinarith)
  have a4 : 0 ≤ u ^ 2 * (6 * u ^ 2 - 384) := mul_nonneg (sq_nonneg u) (by nlinarith)
  nlinarith

theorem Z4_alg2 {c₈ τ σ D δ y c₅ q c₇ : ℝ} (hc₈ : 0 ≤ c₈) (hσ : 0 < σ) (hτ : 0 < τ)
    (hD : 1 ≤ D) (hδ : 0 ≤ δ) (hy : 10 * σ ≤ y) (h5 : τ * D ≤ c₅ * σ)
    (hq : τ ^ 2 * D * δ ≤ q * σ ^ 2) (h7 : τ * y * D ≤ c₇ * σ ^ 2)
    (hs1 : c₈ * (c₅ ^ 2 + 2 * q + c₇ ^ 2) ≤ 1 / 8) (hs2 : c₈ * (q + 3 * c₇ ^ 2) ≤ 1 / 2) :
    c₈ * τ ^ 2 / σ * (D ^ 2 + D * δ + y * (δ / σ + y ^ 2 / σ ^ 3)) ≤ y / 8 ∧
      c₈ * τ ^ 2 / σ * (δ / σ + 3 * y ^ 2 / σ ^ 3) ≤ 1 / 2 := by
  obtain ⟨X, rfl⟩ : ∃ X, τ = X * σ := ⟨τ / σ, by field_simp⟩
  obtain ⟨u, rfl⟩ : ∃ u, y = u * σ := ⟨y / σ, by field_simp⟩
  have hX : 0 < X := pos_of_mul_pos_left hτ hσ.le
  have hu : 10 ≤ u := by nlinarith
  have hD0 : 0 ≤ D := by linarith
  have g5 : X * D ≤ c₅ := by nlinarith
  have gq : X ^ 2 * D * δ ≤ q := by
    have : X ^ 2 * D * δ * σ ^ 2 ≤ q * σ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have g7 : X * u * D ≤ c₇ := by
    have : X * u * D * σ ^ 2 ≤ c₇ * σ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hXD : 0 ≤ X * D := by positivity
  have hXuD : 0 ≤ X * u * D := by nlinarith
  have q0 : 0 ≤ q := le_trans (by positivity) gq
  have b1 : X ^ 2 * D ^ 2 ≤ c₅ ^ 2 := by
    have := mul_le_mul g5 g5 hXD (le_trans hXD g5); nlinarith
  have b2 : X ^ 2 * δ ≤ q := by
    have : X ^ 2 * δ ≤ X ^ 2 * D * δ := by
      have : 0 ≤ X ^ 2 * δ := by positivity
      nlinarith
    linarith
  have b3 : X ^ 2 * u ^ 2 ≤ c₇ ^ 2 := by
    have h1 := mul_le_mul g7 g7 hXuD (le_trans hXuD g7)
    have h2 : X ^ 2 * u ^ 2 ≤ (X * u * D) * (X * u * D) := by
      have : 0 ≤ X ^ 2 * u ^ 2 := by positivity
      have hD2 : 1 ≤ D ^ 2 := by nlinarith
      calc X ^ 2 * u ^ 2 = X ^ 2 * u ^ 2 * 1 := by ring
        _ ≤ X ^ 2 * u ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hD2 this
        _ = _ := by ring
    nlinarith
  have e1 : c₈ * (X * σ) ^ 2 / σ * (D ^ 2 + D * δ + u * σ * (δ / σ + (u * σ) ^ 2 / σ ^ 3)) =
      σ * (c₈ * (X ^ 2 * D ^ 2 + X ^ 2 * D * δ + u * (X ^ 2 * δ) + u * (X ^ 2 * u ^ 2))) := by
    field_simp; ring
  have e2 : c₈ * (X * σ) ^ 2 / σ * (δ / σ + 3 * (u * σ) ^ 2 / σ ^ 3) =
      c₈ * (X ^ 2 * δ + 3 * (X ^ 2 * u ^ 2)) := by
    field_simp
  rw [e1, e2]
  constructor
  · have : c₈ * (X ^ 2 * D ^ 2 + X ^ 2 * D * δ + u * (X ^ 2 * δ) + u * (X ^ 2 * u ^ 2)) ≤
        u * (c₈ * (c₅ ^ 2 + 2 * q + c₇ ^ 2)) := by
      have k1 : X ^ 2 * D ^ 2 + X ^ 2 * D * δ ≤ u * (c₅ ^ 2 + q) := by
        have h0 : 0 ≤ (u - 1) * (c₅ ^ 2 + q) := mul_nonneg (by linarith) (by positivity)
        linarith
      have k2 : u * (X ^ 2 * δ) ≤ u * q := mul_le_mul_of_nonneg_left b2 (by linarith)
      have k3 : u * (X ^ 2 * u ^ 2) ≤ u * c₇ ^ 2 := mul_le_mul_of_nonneg_left b3 (by linarith)
      have : X ^ 2 * D ^ 2 + X ^ 2 * D * δ + u * (X ^ 2 * δ) + u * (X ^ 2 * u ^ 2) ≤
          u * (c₅ ^ 2 + 2 * q + c₇ ^ 2) := by linarith
      calc _ ≤ c₈ * (u * (c₅ ^ 2 + 2 * q + c₇ ^ 2)) := mul_le_mul_of_nonneg_left this hc₈
        _ = _ := by ring
    have h2 : u * (c₈ * (c₅ ^ 2 + 2 * q + c₇ ^ 2)) ≤ u * (1 / 8) :=
      mul_le_mul_of_nonneg_left hs1 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (this.trans h2) hσ.le
    linarith
  · have : c₈ * (X ^ 2 * δ + 3 * (X ^ 2 * u ^ 2)) ≤ c₈ * (q + 3 * c₇ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hc₈
    linarith

theorem Z4_beta_deriv (c P A S : ℝ) (y : ℝ) :
    HasDerivAt (fun u => c * (A + u * (P + u ^ 2 / S))) (c * (P + 3 * y ^ 2 / S)) y := by
  have h : HasDerivAt (fun u : ℝ => u * (P + u ^ 2 / S)) (1 * (P + y ^ 2 / S) + y * ((2 * y) / S)) y := by
    apply (hasDerivAt_id' y).mul
    have := ((hasDerivAt_pow 2 y).div_const S).const_add P
    convert this using 1; push_cast; ring
  have := (h.const_add A).const_mul c
  convert this using 1; ring

theorem Z4_beta_mono {c P A S u w : ℝ} (hc : 0 ≤ c) (hP : 0 ≤ P) (hS : 0 ≤ S) (hu : 0 ≤ u)
    (huw : u ≤ w) : c * (A + u * (P + u ^ 2 / S)) ≤ c * (A + w * (P + w ^ 2 / S)) := by
  have hw : 0 ≤ w := hu.trans huw
  gcongr

/-! ## Norm bounds -/

theorem Z4_enorm2_le {d : ℕ} (x : Vec d) : enorm2 x ≤ Real.sqrt d * ‖x‖ := by
  unfold enorm2
  have : ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have h1 : |x i| ≤ ‖x‖ := by
      have := norm_le_pi_norm x i
      rwa [Real.norm_eq_abs] at this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt (∑ _i : Fin d, ‖x‖ ^ 2) := Real.sqrt_le_sqrt this
    _ = Real.sqrt d * ‖x‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem Z4_rpow32 {D : ℝ} (hD : 0 < D) : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hD, Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem Z4_le_rpow32 {D : ℝ} (hD : 1 ≤ D) : D ≤ D ^ ((3 : ℝ) / 2) := by
  calc D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
    _ ≤ D ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hD (by norm_num)

/-- `‖x‖ ≤ c σ² / (D^{3/2} τ)` (max norm) gives `τ D ‖x‖₂ ≤ c σ²`. -/
theorem Z4_e2bound {d : ℕ} {τ σ c : ℝ} (hτ : 0 < τ) (x : Vec d)
    (hx : ‖x‖ ≤ c * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    τ * ((d : ℝ) + 1) * enorm2 x ≤ c * σ ^ 2 := by
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [Z4_rpow32 hD] at hx
  have hsD : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.2 hD
  have h1 : enorm2 x ≤ Real.sqrt ((d : ℝ) + 1) * ‖x‖ :=
    (Z4_enorm2_le x).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg _))
  have h2 : ‖x‖ * (((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1) * τ) ≤ c * σ ^ 2 := by
    rwa [le_div_iff₀ (by positivity)] at hx
  calc τ * ((d : ℝ) + 1) * enorm2 x ≤ τ * ((d : ℝ) + 1) * (Real.sqrt ((d : ℝ) + 1) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖x‖ * (((d : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1) * τ) := by ring
    _ ≤ c * σ ^ 2 := h2

theorem Z4_enorm2_nonneg {d : ℕ} (x : Vec d) : 0 ≤ enorm2 x := Real.sqrt_nonneg _

/-- size facts for `Γ`, `Λ`, `δ`. -/
theorem Z4_sizes {d : ℕ} {τ σ c₅ c₆ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hc₆ : 0 ≤ c₆) (x₁ x₂ : Vec d)
    (hτD : τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₅ * σ)
    (hx₁ : ‖x₁‖ ≤ c₆ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ))
    (hx₂ : ‖x₂‖ ≤ c₆ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    τ * ((d : ℝ) + 1) ≤ c₅ * σ ∧
      0 ≤ (max (enorm2 x₁) (enorm2 x₂) / σ) ^ 2 + σ / τ * (enorm2 (x₁ - x₂) / σ) ∧
      τ ^ 2 * ((d : ℝ) + 1) * ((max (enorm2 x₁) (enorm2 x₂) / σ) ^ 2 +
        σ / τ * (enorm2 (x₁ - x₂) / σ)) ≤ (c₆ ^ 2 + 2 * c₆) * σ ^ 2 := by
  set D : ℝ := (d : ℝ) + 1 with hDdef
  have hD1 : 1 ≤ D := by simp [hDdef]
  have hD0 : 0 < D := by linarith
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Z4_le_rpow32 hD1) hτ.le) hτD,
    add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg hσ.le hτ.le)
      (div_nonneg (Z4_enorm2_nonneg _) hσ.le)), ?_⟩
  have hx12 : ‖x₁ - x₂‖ ≤ (2 * c₆) * σ ^ 2 / (D ^ ((3 : ℝ) / 2) * τ) := by
    have := norm_sub_le x₁ x₂
    have e : (2 * c₆) * σ ^ 2 / (D ^ ((3 : ℝ) / 2) * τ) =
      c₆ * σ ^ 2 / (D ^ ((3 : ℝ) / 2) * τ) + c₆ * σ ^ 2 / (D ^ ((3 : ℝ) / 2) * τ) := by ring
    linarith
  have e1 := Z4_e2bound hτ x₁ hx₁
  have e2 := Z4_e2bound hτ x₂ hx₂
  have e3 := Z4_e2bound hτ (x₁ - x₂) hx12
  rw [← hDdef] at e1 e2 e3
  set M := max (enorm2 x₁) (enorm2 x₂)
  set L := enorm2 (x₁ - x₂)
  have hM : τ * D * M ≤ c₆ * σ ^ 2 := by
    rcases max_cases (enorm2 x₁) (enorm2 x₂) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [show M = _ from h] <;>
      assumption
  have hM0 : 0 ≤ M := le_max_of_le_left (Z4_enorm2_nonneg _)
  have hL0 : 0 ≤ L := Z4_enorm2_nonneg _
  have e : τ ^ 2 * D * ((M / σ) ^ 2 + σ / τ * (L / σ)) =
      (τ * D * M) * (τ * M) / σ ^ 2 + τ * D * L := by
    field_simp
  rw [e]
  have k1 : (τ * D * M) * (τ * M) ≤ (c₆ * σ ^ 2) * (c₆ * σ ^ 2) := by
    have hτM : τ * M ≤ τ * D * M := by
      have : 0 ≤ τ * M := by positivity
      nlinarith
    exact mul_le_mul hM (hτM.trans hM) (by positivity) (by positivity)
  have k2 : (τ * D * M) * (τ * M) / σ ^ 2 ≤ c₆ ^ 2 * σ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

/-! ## Facts about `condDensShift` -/

theorem Z4_v_nonneg {d : ℕ} {τ : ℝ} {F : Measure (Vec (d + 1))} {p : Vec (d + 1) → ℝ}
    (hp : IsContDensity F p) (x' : Vec d) (w : ℝ) : 0 ≤ condDensShift τ F p x' w :=
  div_nonneg (hp.2.1 _) (integral_nonneg fun w => hp.2.1 _)

theorem Z4_v_cont {d : ℕ} {τ : ℝ} {F : Measure (Vec (d + 1))} {p : Vec (d + 1) → ℝ}
    (hp : IsContDensity F p) (x' : Vec d) : Continuous (condDensShift τ F p x') := by
  unfold condDensShift
  exact (hp.1.comp (continuous_const.finSnoc (continuous_id.add continuous_const))).div_const _

/-- a conditional density which is positive somewhere is integrable with total mass `1`. -/
theorem Z4_v_int {d : ℕ} {τ : ℝ} {F : Measure (Vec (d + 1))} {p : Vec (d + 1) → ℝ}
    (x' : Vec d) (hpos : ∃ w, 0 < condDensShift τ F p x' w) :
    Integrable (condDensShift τ F p x') ∧ ∫ w, condDensShift τ F p x' w = 1 := by
  obtain ⟨w, hw⟩ := hpos
  set g : ℝ → ℝ := fun w => p (Fin.snoc (α := fun _ => ℝ) x' w) with hg
  have hm : margDens p x' ≠ 0 := by
    intro h; simp [condDensShift, h] at hw
  have hgi : Integrable g := by
    by_contra hni; exact hm (integral_undef hni)
  have e : condDensShift τ F p x' = fun w => g (w + y0 τ F x') / margDens p x' := rfl
  rw [e]
  constructor
  · exact (hgi.comp_add_right _).div_const _
  · rw [integral_div, integral_add_right_eq_self g]
    exact div_self hm

/-! ## Lemma 4.2 -/

theorem Z4_sq_le {c ε : ℝ} (h0 : 0 ≤ c) (h : c ≤ ε) (h1 : ε ≤ 1) : c ^ 2 ≤ ε := by
  nlinarith

/-- **Lemma 4.2** (p. 59), (4.3)–(4.6). -/
theorem _root_.Zaitsev.lemma_4_2 :
    ∃ c₅ c₆ c₇ c₈ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ 0 < c₇ ∧ 0 < c₈ ∧
      ∀ (d : ℕ) (τ σ : ℝ) (F₁ F₂ : Measure (Vec (d + 1))), Hyp215 d τ σ F₁ F₂ →
        τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₅ * σ →
        ∀ p₁ p₂, IsContDensity F₁ p₁ → IsContDensity F₂ p₂ →
        ∀ x₁ x₂ : Vec d,
          ‖x₁‖ ≤ c₆ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          ‖x₂‖ ≤ c₆ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          let Λ := enorm2 (x₁ - x₂) / σ
          let Γ := max (enorm2 x₁) (enorm2 x₂) / σ
          let δ := Γ ^ 2 + σ / τ * Λ
          let b := c₇ * σ ^ 2 / (((d : ℝ) + 1) * τ)
          let β : ℝ → ℝ := fun u => c₈ * τ ^ 2 / σ * (((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * δ +
            u * (δ / σ + u ^ 2 / σ ^ 3))
          let v₁ := condDensShift τ F₁ p₁ x₁
          let v₂ := condDensShift τ F₂ p₂ x₂
          ∀ z : ℝ, 10 * σ ≤ z → z ≤ b →
            ((∫ u in (z + β (5 * z / 4))..b, v₁ u) ≤ ∫ y in z..b, v₂ y ∧
              (∫ y in z..b, v₂ y) ≤ ∫ u in Set.Ioi (z - β z), v₁ u) ∧
            ((∫ u in (-b)..(-z - β (5 * z / 4)), v₁ u) ≤ ∫ y in (-b)..(-z), v₂ y ∧
              (∫ y in (-b)..(-z), v₂ y) ≤ ∫ u in Set.Iic (-z + β z), v₁ u) ∧
            β z ≤ z / 8 := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  obtain ⟨k7, k8, k9, k10, k11, hk7, hk8, hk9, hk10, hk11, H⟩ := h215
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 64 * (64 * k11) * ε ≤ 1 :=
    ⟨min 1 (1 / (64 * (64 * k11))), lt_min one_pos (by positivity), min_le_left _ _, by
      have : min 1 (1 / (64 * (64 * k11))) ≤ 1 / (64 * (64 * k11)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this; linarith⟩
  refine ⟨min k7 ε, min k8 ε, min (8 * k10 / 9) ε, 64 * k11, lt_min hk7 hε0, lt_min hk8 hε0,
    lt_min (by positivity) hε0, by positivity, ?_⟩
  intro d τ σ F₁ F₂ hH hτD p₁ p₂ hp₁ hp₂ x₁ x₂ hx₁ hx₂ Λ Γ δ b β v₁ v₂ z hz hzb
  have hτ : 0 < τ := hH.2.1.1
  have hσ : 0 < σ := hH.2.1.2.1.2.1
  have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by simp
  have hD0 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hD32 : 0 < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  have hτk7 : τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ k7 * σ :=
    hτD.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hσ.le)
  have hxk : ∀ x : Vec d, ‖x‖ ≤ min k8 ε * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      ‖x‖ ≤ k8 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) := fun x hx =>
    hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg σ)) (by positivity))
  obtain ⟨-, h23, h24⟩ := H d τ σ F₁ F₂ hH hτk7 p₁ p₂ hp₁ hp₂ x₁ x₂ (hxk x₁ hx₁) (hxk x₂ hx₂)
  obtain ⟨hτD1, hδ0, hδq⟩ := Z4_sizes hτ hσ (le_of_lt (lt_min hk8 hε0)) x₁ x₂ hτD hx₁ hx₂
  have hδ : 0 ≤ δ := hδ0
  have hδq' : τ ^ 2 * ((d : ℝ) + 1) * δ ≤ ((min k8 ε) ^ 2 + 2 * min k8 ε) * σ ^ 2 := hδq
  set B : ℝ := k10 * σ ^ 2 / (((d : ℝ) + 1) * τ) with hB
  have hbdef : b = min (8 * k10 / 9) ε * σ ^ 2 / (((d : ℝ) + 1) * τ) := rfl
  have hK : 0 < σ ^ 2 / (((d : ℝ) + 1) * τ) := by positivity
  have hbB : 9 * b / 8 ≤ B := by
    have e1 : 9 * b / 8 = (9 * min (8 * k10 / 9) ε / 8) * (σ ^ 2 / (((d : ℝ) + 1) * τ)) := by
      rw [hbdef]; ring
    have e2 : B = k10 * (σ ^ 2 / (((d : ℝ) + 1) * τ)) := by rw [hB]; ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hK.le
    have := min_le_left (8 * k10 / 9) ε
    linarith
  have hv₁i := Z4_v_int (τ := τ) (F := F₁) (p := p₁) x₁ ⟨0, (h23 0 (by simp; positivity)).1⟩
  have hv₂i := Z4_v_int (τ := τ) (F := F₂) (p := p₂) x₂ ⟨0, (h23 0 (by simp; positivity)).2.1⟩
  have hv₁c : Continuous v₁ := Z4_v_cont hp₁ x₁
  have hv₂c : Continuous v₂ := Z4_v_cont hp₂ x₂
  have hv₁0 : ∀ y, 0 ≤ v₁ y := Z4_v_nonneg hp₁ x₁
  -- the functions `β'`, `E`
  set β' : ℝ → ℝ := fun y => 64 * k11 * τ ^ 2 / σ * (δ / σ + 3 * y ^ 2 / σ ^ 3) with hβ'
  set E : ℝ → ℝ := fun y => k11 * (τ ^ 2 / σ ^ 2) * (((d : ℝ) + 1) ^ 2 +
    δ * (((d : ℝ) + 1) + y ^ 2 / σ ^ 2) + y ^ 4 / σ ^ 4) with hE
  have hβd : ∀ y, HasDerivAt β (β' y) y := fun y => Z4_beta_deriv _ _ _ _ y
  have hβ'c : Continuous β' := by rw [hβ']; fun_prop
  have hc5 : min k7 ε ≤ ε := min_le_right _ _
  have hc6 : min k8 ε ≤ ε := min_le_right _ _
  have hc7 : min (8 * k10 / 9) ε ≤ ε := min_le_right _ _
  have hc5' : 0 ≤ min k7 ε := (lt_min hk7 hε0).le
  have hc6' : 0 ≤ min k8 ε := (lt_min hk8 hε0).le
  have hc7' : 0 ≤ min (8 * k10 / 9) ε := (lt_min (by positivity) hε0).le
  have hs1 : 64 * k11 * ((min k7 ε) ^ 2 + 2 * ((min k8 ε) ^ 2 + 2 * min k8 ε) +
      (min (8 * k10 / 9) ε) ^ 2) ≤ 1 / 8 := by
    have a1 : (min k7 ε) ^ 2 ≤ ε := Z4_sq_le (by positivity) (min_le_right _ _) hε1
    have a2 : (min k8 ε) ^ 2 ≤ ε := Z4_sq_le (by positivity) (min_le_right _ _) hε1
    have a3 : (min (8 * k10 / 9) ε) ^ 2 ≤ ε := Z4_sq_le (by positivity) (min_le_right _ _) hε1
    have : (min k7 ε) ^ 2 + 2 * ((min k8 ε) ^ 2 + 2 * min k8 ε) +
      (min (8 * k10 / 9) ε) ^ 2 ≤ 8 * ε := by linarith
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 64 * k11)
    linarith
  have hs2 : 64 * k11 * (((min k8 ε) ^ 2 + 2 * min k8 ε) + 3 * (min (8 * k10 / 9) ε) ^ 2) ≤
      1 / 2 := by
    have a2 : (min k8 ε) ^ 2 ≤ ε := Z4_sq_le (by positivity) (min_le_right _ _) hε1
    have a3 : (min (8 * k10 / 9) ε) ^ 2 ≤ ε := Z4_sq_le (by positivity) (min_le_right _ _) hε1
    have : ((min k8 ε) ^ 2 + 2 * min k8 ε) + 3 * (min (8 * k10 / 9) ε) ^ 2 ≤ 6 * ε := by
      linarith
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 64 * k11)
    linarith
  have hβ : ∀ y ∈ Icc z b, 0 ≤ β y ∧ β y ≤ y / 8 ∧ 0 ≤ β' y ∧ β' y ≤ 1 / 2 ∧
      E y + 2 * β' y ≤ 7 * y * β y / (64 * σ ^ 2) := by
    intro y hy
    have hy10 : 10 * σ ≤ y := le_trans hz hy.1
    have hy0 : 0 ≤ y := by linarith
    have h7 : τ * y * ((d : ℝ) + 1) ≤ min (8 * k10 / 9) ε * σ ^ 2 := by
      have := hy.2
      rw [hbdef, le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨g1, g2⟩ := Z4_alg2 (c₈ := 64 * k11) (by positivity) hσ hτ hD1 hδ hy10 hτD1 hδq' h7
      hs1 hs2
    refine ⟨?_, g1, ?_, g2, Z4_alg1 hk11.le hσ hD1 hδ hy10⟩
    · show 0 ≤ 64 * k11 * τ ^ 2 / σ * (((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * δ +
        y * (δ / σ + y ^ 2 / σ ^ 3))
      have : 0 ≤ δ / σ + y ^ 2 / σ ^ 3 := add_nonneg (div_nonneg hδ hσ.le) (by positivity)
      have : 0 ≤ ((d : ℝ) + 1) * δ := mul_nonneg hD0.le hδ
      positivity
    · show 0 ≤ 64 * k11 * τ ^ 2 / σ * (δ / σ + 3 * y ^ 2 / σ ^ 3)
      have : 0 ≤ δ / σ + 3 * y ^ 2 / σ ^ 3 := add_nonneg (div_nonneg hδ hσ.le) (by positivity)
      positivity
  have hz0 : 0 ≤ z := by linarith
  have hm1 : β z ≤ β (5 * z / 4) :=
    Z4_beta_mono (by positivity) (div_nonneg hδ hσ.le) (by positivity) hz0 (by linarith)
  have hm2 : β z ≤ β b := Z4_beta_mono (by positivity) (div_nonneg hδ hσ.le) (by positivity) hz0 hzb
  -- positive side
  have hpos : ∀ y ∈ Icc (8 * σ) B, 0 < v₁ y ∧ 0 < v₂ y ∧ |Real.log (v₁ y / v₂ y)| ≤ E y := by
    intro y hy
    have hyB : |y| ≤ B := by rw [abs_of_nonneg (by linarith [hy.1])]; exact hy.2
    exact h23 y hyB
  have hder : ∀ y ∈ Icc (8 * σ) B,
      ∃ D, HasDerivAt (fun x => Real.log (v₁ x)) D y ∧ D ≤ -(y / (8 * σ ^ 2)) := fun y hy =>
    (h24 y hy.1 hy.2 v₁ (Set.mem_insert _ _)).1
  have P := Z4_side hσ hz hzb hbB hv₁c hv₂c hv₁0 hv₁i.1 hpos hder hβd hβ'c hβ hm1 hm2
  -- negative side
  have hposN : ∀ y ∈ Icc (8 * σ) B, 0 < v₁ (-y) ∧ 0 < v₂ (-y) ∧
      |Real.log (v₁ (-y) / v₂ (-y))| ≤ E y := by
    intro y hy
    have hyB : |-y| ≤ B := by rw [abs_neg, abs_of_nonneg (by linarith [hy.1])]; exact hy.2
    have h := h23 (-y) hyB
    rw [neg_sq, show (-y) ^ 4 = y ^ 4 by ring] at h
    exact h
  have hderN : ∀ y ∈ Icc (8 * σ) B,
      ∃ D, HasDerivAt (fun x => Real.log (v₁ (-x))) D y ∧ D ≤ -(y / (8 * σ ^ 2)) := by
    intro y hy
    obtain ⟨D, hD, hDle⟩ := (h24 y hy.1 hy.2 v₁ (Set.mem_insert _ _)).2
    refine ⟨-D, ?_, by linarith⟩
    have h := hD.comp y (hasDerivAt_neg' y)
    rw [mul_neg_one] at h
    exact h
  have N := Z4_side (v₁ := fun y => v₁ (-y)) (v₂ := fun y => v₂ (-y)) hσ hz hzb hbB
    (hv₁c.comp continuous_neg) (hv₂c.comp continuous_neg) (fun y => hv₁0 _) hv₁i.1.comp_neg
    hposN hderN hβd hβ'c hβ hm1 hm2
  beta_reduce at N
  obtain ⟨N1, N2⟩ := N
  rw [intervalIntegral.integral_comp_neg (f := v₁), intervalIntegral.integral_comp_neg (f := v₂),
    neg_add'] at N1
  rw [intervalIntegral.integral_comp_neg (f := v₂), integral_comp_neg_Ioi (f := v₁),
    show -(z - β z) = -z + β z by ring] at N2
  exact ⟨P, ⟨N1, N2⟩, (hβ z ⟨le_refl _, hzb⟩).2.1⟩

/-! ## Tools for Lemma 4.3 -/

theorem Z4_xmono {d : ℕ} {τ σ c c' : ℝ} (hτ : 0 < τ) (hcc : c ≤ c') (x : Vec d)
    (hx : ‖x‖ ≤ c * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    ‖x‖ ≤ c' * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
  hx.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (sq_nonneg σ))
    (by positivity))

theorem Z4_tau_mono {d : ℕ} {τ σ c c' : ℝ} (hσ : 0 < σ) (hcc : c ≤ c')
    (h : τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c * σ) :
    τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c' * σ :=
  h.trans (mul_le_mul_of_nonneg_right hcc hσ.le)

theorem Z4_beta_ge {c τ σ D δ u : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hu : 0 ≤ u) :
    c * (D * τ) ^ 2 / σ ≤ c * τ ^ 2 / σ * (D ^ 2 + D * δ + u * (δ / σ + u ^ 2 / σ ^ 3)) := by
  have h1 : 0 ≤ D * δ + u * (δ / σ + u ^ 2 / σ ^ 3) := by
    have : 0 ≤ δ / σ + u ^ 2 / σ ^ 3 := add_nonneg (div_nonneg hδ hσ.le) (by positivity)
    positivity
  have e : c * (D * τ) ^ 2 / σ = c * τ ^ 2 / σ * D ^ 2 := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem Z4_sqrt2pi : 2 * Real.sqrt (2 * Real.pi) ≤ 6 := by
  have h : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    linarith [Real.pi_lt_d2]
  linarith

theorem Z4_sqrt2pi' : 2 ≤ Real.sqrt (2 * Real.pi) := by
  have h : Real.sqrt (2 ^ 2) ≤ Real.sqrt (2 * Real.pi) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  rwa [Real.sqrt_sq (by norm_num)] at h

/-- lower bound for an integral over a chunk, from the Gaussian lower envelope (2.18). -/
theorem Z4_chunk {v : ℝ → ℝ} {σ z R a c ℓ : ℝ} (hσ : 0 < σ) (hvc : Continuous v)
    (henv : ∀ w, |w| ≤ R → 1 / (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / σ ^ 2)) ≤
      v w)
    (hac : a ≤ c) (hrange : ∀ w ∈ Icc a c, |w| ≤ 3 * z / 2) (hR : 3 * z / 2 ≤ R)
    (hℓ : ℓ ≤ c - a) (hℓ0 : 0 ≤ ℓ) :
    ℓ * (Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) / (6 * σ)) ≤ ∫ u in a..c, v u := by
  have hm : ∀ w ∈ Icc a c, Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) / (6 * σ) ≤ v w := by
    intro w hw
    have hw' := hrange w hw
    refine le_trans ?_ (henv w (hw'.trans hR))
    have hsq : w ^ 2 ≤ (3 * z / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw' 2
    have h1 : Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) ≤ Real.exp (-(w ^ 2 / σ ^ 2)) := by
      apply Real.exp_le_exp.2
      have : w ^ 2 / σ ^ 2 ≤ 9 / 4 * (z ^ 2 / σ ^ 2) := by
        rw [show 9 / 4 * (z ^ 2 / σ ^ 2) = (3 * z / 2) ^ 2 / σ ^ 2 by ring]
        exact div_le_div_of_nonneg_right hsq (by positivity)
      linarith
    have h2 : 1 / (6 * σ) ≤ 1 / (2 * Real.sqrt (2 * Real.pi) * σ) := by
      apply one_div_le_one_div_of_le (by have := Z4_sqrt2pi'; positivity)
      exact mul_le_mul_of_nonneg_right Z4_sqrt2pi hσ.le
    calc Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) / (6 * σ) =
        1 / (6 * σ) * Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) := by ring
      _ ≤ 1 / (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / σ ^ 2)) :=
        mul_le_mul h2 h1 (by positivity) (by have := Z4_sqrt2pi'; positivity)
  have := Z4_ii_ge_const hvc hac hm
  have h0 : 0 ≤ Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) / (6 * σ) := by positivity
  nlinarith

theorem Z4_tail {v : ℝ → ℝ} {A a b : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hvi : IntegrableOn v (Ioi b))
    (hv : ∀ y ∈ Ioi b, v y ≤ A * Real.exp ((-a) * y)) :
    ∫ y in Ioi b, v y ≤ A * (Real.exp ((-a) * b) / a) := by
  have hi : IntegrableOn (fun y => A * Real.exp ((-a) * y)) (Ioi b) :=
    (exp_neg_integrableOn_Ioi b ha).const_mul A
  calc ∫ y in Ioi b, v y ≤ ∫ y in Ioi b, A * Real.exp ((-a) * y) :=
        setIntegral_mono_on hvi hi measurableSet_Ioi hv
    _ = A * (Real.exp ((-a) * b) / a) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
      congr 1
      rw [neg_div_neg_eq]

theorem Z4_min_bound {σ t a6 e7 c₁₇ y : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hc : c₁₇ ≤ e7 / 4)
    (hc' : c₁₇ ≤ a6) (hc0 : 0 ≤ c₁₇) (he7 : 0 < e7) (hy : e7 * σ ^ 2 / t < y) :
    c₁₇ / t * y ≤ min (y ^ 2 / (4 * σ ^ 2)) (a6 * |y| / t) := by
  have hy0 : 0 < y := lt_trans (by positivity) hy
  have hyt : e7 * σ ^ 2 < y * t := by rwa [div_lt_iff₀ ht] at hy
  apply le_min
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ ht (by positivity)]
    have : c₁₇ * (4 * σ ^ 2) ≤ e7 * σ ^ 2 := by nlinarith
    nlinarith
  · rw [abs_of_pos hy0, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hy0.le) ht.le

theorem Z4_num_core {a5 c₁₇ e8 κ c₁₁ s E1 u : ℝ} (ha5 : 0 < a5) (hc17 : 0 < c₁₇)
    (he8 : 0 < e8) (hκp : 0 < κ) (hc11 : 0 < c₁₁) (hs : 0 < s) (hE1p : 0 < E1)
    (hu : u = κ * s ^ 2) (hE1u : E1 * (1 + u) ≤ 1) (hs1 : 1 ≤ c₁₁ * s)
    (hc : c₁₁ * (6 * a5) ≤ c₁₇ * e8 * κ) : a5 * E1 * 6 * s < e8 * c₁₇ := by
  have k1 : 6 * a5 ≤ c₁₇ * e8 * κ * s := by
    calc 6 * a5 = 6 * a5 * 1 := by ring
      _ ≤ 6 * a5 * (c₁₁ * s) := mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = (c₁₁ * (6 * a5)) * s := by ring
      _ ≤ (c₁₇ * e8 * κ) * s := mul_le_mul_of_nonneg_right hc hs.le
  have k2 : a5 * 6 * s ≤ e8 * c₁₇ * u := by
    calc a5 * 6 * s = s * (6 * a5) := by ring
      _ ≤ s * (c₁₇ * e8 * κ * s) := mul_le_mul_of_nonneg_left k1 hs.le
      _ = e8 * c₁₇ * u := by rw [hu]; ring
  have hp : 0 < e8 * c₁₇ := by positivity
  calc a5 * E1 * 6 * s = (a5 * 6 * s) * E1 := by ring
    _ ≤ (e8 * c₁₇ * u) * E1 := mul_le_mul_of_nonneg_right k2 hE1p.le
    _ < (e8 * c₁₇ * u) * E1 + e8 * c₁₇ * E1 := by
        have : 0 < e8 * c₁₇ * E1 := by positivity
        linarith
    _ = e8 * c₁₇ * (E1 * (1 + u)) := by ring
    _ ≤ e8 * c₁₇ * 1 := mul_le_mul_of_nonneg_left hE1u hp.le
    _ = e8 * c₁₇ := by ring

theorem Z4_tail_num {a5 c₁₇ e7 e8 κ c₁₃ c₁₁ σ t z : ℝ} (ha5 : 0 < a5) (hc17 : 0 < c₁₇)
    (he8 : 0 < e8) (hκp : 0 < κ) (hc11 : 0 < c₁₁) (hσ : 0 < σ) (ht : 0 < t)
    (hκ : c₁₇ * e7 = 2 * κ) (h13 : 9 / 4 * c₁₃ ^ 2 ≤ κ) (hc13 : 0 ≤ c₁₃) (hz0 : 0 ≤ z)
    (hz : z ≤ c₁₃ * σ ^ 2 / t) (htc : t ≤ c₁₁ * σ) (hc : c₁₁ * (6 * a5) ≤ c₁₇ * e8 * κ) :
    a5 / σ * (Real.exp ((-(c₁₇ / t)) * (e7 * σ ^ 2 / t)) / (c₁₇ / t)) <
      e8 * t ^ 2 / σ * (Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) / (6 * σ)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ t = σ / s := ⟨σ / t, by positivity, by field_simp⟩
  have e1 : (-(c₁₇ / (σ / s))) * (e7 * σ ^ 2 / (σ / s)) = -(2 * κ * s ^ 2) := by
    rw [← hκ]; field_simp
  rw [e1]
  obtain ⟨u, hu⟩ : ∃ u, u = κ * s ^ 2 := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = Real.exp (-u) := ⟨_, rfl⟩
  have hE1p : 0 < E1 := by rw [hE1]; exact Real.exp_pos _
  have e2 : Real.exp (-(2 * κ * s ^ 2)) = E1 * E1 := by
    rw [hE1, ← Real.exp_add]; congr 1; rw [hu]; ring
  have hzs : z ≤ c₁₃ * σ * s := by
    rw [show c₁₃ * σ ^ 2 / (σ / s) = c₁₃ * σ * s by field_simp] at hz; exact hz
  have h3 : E1 ≤ Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) := by
    rw [hE1]
    apply Real.exp_le_exp.2
    have hz2 : z ^ 2 ≤ (c₁₃ * σ * s) ^ 2 := pow_le_pow_left₀ hz0 hzs 2
    have : z ^ 2 / σ ^ 2 ≤ c₁₃ ^ 2 * s ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc z ^ 2 ≤ (c₁₃ * σ * s) ^ 2 := hz2
        _ = c₁₃ ^ 2 * s ^ 2 * σ ^ 2 := by ring
    have : 9 / 4 * (z ^ 2 / σ ^ 2) ≤ u := by
      rw [hu]
      calc 9 / 4 * (z ^ 2 / σ ^ 2) ≤ 9 / 4 * (c₁₃ ^ 2 * s ^ 2) :=
            mul_le_mul_of_nonneg_left this (by norm_num)
        _ = (9 / 4 * c₁₃ ^ 2) * s ^ 2 := by ring
        _ ≤ κ * s ^ 2 := mul_le_mul_of_nonneg_right h13 (by positivity)
    linarith
  have hs1 : 1 ≤ c₁₁ * s := by
    have h1 : σ / s * s ≤ c₁₁ * σ * s := mul_le_mul_of_nonneg_right htc hs.le
    rw [div_mul_cancel₀ _ hs.ne'] at h1
    have : σ * 1 ≤ σ * (c₁₁ * s) := by linarith
    exact le_of_mul_le_mul_left this hσ
  rw [e2]
  have hE1u : E1 * (1 + u) ≤ 1 := by
    have h := Real.add_one_le_exp u
    have h' : Real.exp u * E1 = 1 := by rw [hE1, ← Real.exp_add]; simp
    calc E1 * (1 + u) ≤ E1 * Real.exp u := mul_le_mul_of_nonneg_left (by linarith) hE1p.le
      _ = 1 := by rw [mul_comm]; exact h'
  have hmain := Z4_num_core ha5 hc17 he8 hκp hc11 hs hE1p hu hE1u hs1 hc
  calc a5 / σ * (E1 * E1 / (c₁₇ / (σ / s))) = a5 / (c₁₇ * s) * (E1 * E1) := by
        field_simp
    _ < e8 / (6 * s ^ 2) * E1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity)
          (by positivity)]
        have hp : 0 < E1 * s := by positivity
        have := mul_lt_mul_of_pos_left hmain hp
        calc a5 * (E1 * E1) * (6 * s ^ 2) = E1 * s * (a5 * E1 * 6 * s) := by ring
          _ < E1 * s * (e8 * c₁₇) := this
          _ = e8 * E1 * (c₁₇ * s) := by ring
    _ = e8 * (σ / s) ^ 2 / σ * (E1 / (6 * σ)) := by field_simp
    _ ≤ e8 * (σ / s) ^ 2 / σ * (Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) / (6 * σ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right h3 (by positivity)

/-- One side of Lemma 4.3, given the corresponding side of Lemma 4.2 and tail/chunk bounds. -/
theorem Z4_43side {v₁ v₂ : ℝ → ℝ} {z b β₁ β₂ m : ℝ} (hv₁0 : ∀ y, 0 ≤ v₁ y)
    (hv₂0 : ∀ y, 0 ≤ v₂ y) (hv₁c : Continuous v₁) (hv₁i : Integrable v₁) (hv₂i : Integrable v₂)
    (hL : ∫ u in (z + β₂)..b, v₁ u ≤ ∫ y in z..b, v₂ y)
    (hU : ∫ y in z..b, v₂ y ≤ ∫ u in Ioi (z - β₁), v₁ u)
    (hT₁ : ∫ y in Ioi b, v₁ y < m) (hT₂ : ∫ y in Ioi b, v₂ y < m)
    (hm₁ : m ≤ ∫ u in (z - 2 * β₁)..(z - β₁), v₁ u)
    (hm₂ : m ≤ ∫ u in (z + β₂)..(z + 2 * β₂), v₁ u) :
    ∫ u in Ioi (z + 2 * β₂), v₁ u < ∫ y in Ioi z, v₂ y ∧
      ∫ y in Ioi z, v₂ y < ∫ u in Ioi (z - 2 * β₁), v₁ u := by
  have e1 := intervalIntegral.integral_interval_add_Ioi (a := z) (b := b) hv₂i.integrableOn
    hv₂i.integrableOn
  have e2 := intervalIntegral.integral_interval_add_Ioi (a := z - 2 * β₁) (b := z - β₁)
    hv₁i.integrableOn hv₁i.integrableOn
  have e3 := intervalIntegral.integral_interval_add_Ioi (a := z + 2 * β₂) (b := b)
    hv₁i.integrableOn hv₁i.integrableOn
  have e4 := intervalIntegral.integral_add_adjacent_intervals (a := z + β₂) (b := z + 2 * β₂)
    (c := b) (μ := volume) (hv₁c.intervalIntegrable _ _) (hv₁c.intervalIntegrable _ _)
  have hT₂0 : 0 ≤ ∫ y in Ioi b, v₂ y := setIntegral_nonneg measurableSet_Ioi (fun y _ => hv₂0 y)
  constructor <;> linarith

/-! ## Lemma 4.3 -/

/-- **Lemma 4.3** (p. 62), (4.31)–(4.34) (the paper's `ν(z)` is `nuf z`). -/
theorem _root_.Zaitsev.lemma_4_3 :
    ∃ c₁₁ c₁₂ c₁₃ c₁₄ : ℝ, 0 < c₁₁ ∧ 0 < c₁₂ ∧ 0 < c₁₃ ∧ 0 < c₁₄ ∧
      ∀ (d : ℕ) (τ σ : ℝ) (F₁ F₂ : Measure (Vec (d + 1))), Hyp215 d τ σ F₁ F₂ →
        τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₁₁ * σ →
        ∀ p₁ p₂, IsContDensity F₁ p₁ → IsContDensity F₂ p₂ →
        ∀ x₁ x₂ : Vec d,
          ‖x₁‖ ≤ c₁₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          ‖x₂‖ ≤ c₁₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          let Λ := enorm2 (x₁ - x₂) / σ
          let Γ := max (enorm2 x₁) (enorm2 x₂) / σ
          let δ := Γ ^ 2 + σ / τ * Λ
          let nuf : ℝ → ℝ := fun u => c₁₄ * τ ^ 2 / σ * (((d : ℝ) + 1) ^ 2 +
            ((d : ℝ) + 1) * δ + u * (δ / σ + u ^ 2 / σ ^ 3))
          let v₁ := condDensShift τ F₁ p₁ x₁
          let v₂ := condDensShift τ F₂ p₂ x₂
          ∀ z : ℝ, 10 * σ ≤ z → z ≤ c₁₃ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
            ((∫ u in Set.Ioi (z + nuf (5 * z / 4)), v₁ u) < ∫ y in Set.Ioi z, v₂ y ∧
              (∫ y in Set.Ioi z, v₂ y) < ∫ u in Set.Ioi (z - nuf z), v₁ u) ∧
            ((∫ u in Set.Iic (-z - nuf (5 * z / 4)), v₁ u) < ∫ y in Set.Iic (-z), v₂ y ∧
              (∫ y in Set.Iic (-z), v₂ y) < ∫ u in Set.Iic (-z + nuf z), v₁ u) ∧
            nuf z ≤ z / 4 := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  obtain ⟨e5, e6, e7, e8, he5, he6, he7, he8, H42⟩ := lemma_4_2
  obtain ⟨a1, a2, a3, a4, a5, a6, ha1, ha2, ha3, ha4, ha5, ha6, H14⟩ := h214
  obtain ⟨c₁₇, hc17def⟩ : ∃ c, c = min (e7 / 4) a6 := ⟨_, rfl⟩
  have hc17p : 0 < c₁₇ := by rw [hc17def]; exact lt_min (by positivity) ha6
  have hc17a : c₁₇ ≤ e7 / 4 := by rw [hc17def]; exact min_le_left _ _
  have hc17b : c₁₇ ≤ a6 := by rw [hc17def]; exact min_le_right _ _
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = c₁₇ * e7 / 2 := ⟨_, rfl⟩
  have hκp : 0 < κ := by rw [hκdef]; positivity
  have hc11p : 0 < min (min e5 a1) (c₁₇ * e8 * κ / (6 * a5)) :=
    lt_min (lt_min he5 ha1) (by positivity)
  have hc13p : 0 < min (min (e7 / 2) (2 * a3 / 3)) (min 1 (4 * κ / 9)) :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos (by positivity))
  refine ⟨min (min e5 a1) (c₁₇ * e8 * κ / (6 * a5)), min e6 a2,
    min (min (e7 / 2) (2 * a3 / 3)) (min 1 (4 * κ / 9)), 2 * e8, hc11p, lt_min he6 ha2,
    hc13p, by positivity, ?_⟩
  intro d τ σ F₁ F₂ hH hτD p₁ p₂ hp₁ hp₂ x₁ x₂ hx₁ hx₂ Λ Γ δ nuf v₁ v₂ z hz hzc
  -- abbreviations of constants
  obtain ⟨c₁₁, hc11def⟩ : ∃ c, c = min (min e5 a1) (c₁₇ * e8 * κ / (6 * a5)) := ⟨_, rfl⟩
  obtain ⟨c₁₃, hc13def⟩ : ∃ c, c = min (min (e7 / 2) (2 * a3 / 3)) (min 1 (4 * κ / 9)) :=
    ⟨_, rfl⟩
  rw [← hc11def] at hτD hc11p
  rw [← hc13def] at hzc hc13p
  have hτ : 0 < τ := hH.2.1.1
  have hσ : 0 < σ := hH.2.1.2.1.2.1
  have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by simp
  have hD0 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have ht : 0 < ((d : ℝ) + 1) * τ := by positivity
  have hc11e5 : c₁₁ ≤ e5 := by rw [hc11def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hc11a1 : c₁₁ ≤ a1 := by rw [hc11def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc11c : c₁₁ * (6 * a5) ≤ c₁₇ * e8 * κ := by
    have : c₁₁ ≤ c₁₇ * e8 * κ / (6 * a5) := by rw [hc11def]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hc13a : c₁₃ ≤ e7 / 2 := by rw [hc13def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hc13b : c₁₃ ≤ 2 * a3 / 3 := by
    rw [hc13def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc13c : c₁₃ ≤ 1 := by rw [hc13def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc13d : c₁₃ ≤ 4 * κ / 9 := by
    rw [hc13def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h13 : 9 / 4 * c₁₃ ^ 2 ≤ κ := by
    have : c₁₃ ^ 2 ≤ c₁₃ := by nlinarith
    linarith
  have hx₁e : ‖x₁‖ ≤ e6 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
    Z4_xmono hτ (min_le_left _ _) x₁ hx₁
  have hx₂e : ‖x₂‖ ≤ e6 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
    Z4_xmono hτ (min_le_left _ _) x₂ hx₂
  have hx₁a : ‖x₁‖ ≤ a2 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
    Z4_xmono hτ (min_le_right _ _) x₁ hx₁
  have hx₂a : ‖x₂‖ ≤ a2 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
    Z4_xmono hτ (min_le_right _ _) x₂ hx₂
  have H42' := H42 d τ σ F₁ F₂ hH (Z4_tau_mono hσ hc11e5 hτD) p₁ p₂ hp₁ hp₂ x₁ x₂ hx₁e hx₂e
  obtain ⟨-, H1⟩ := H14 d τ σ F₁ hH.2.1 (Z4_tau_mono hσ hc11a1 hτD)
  obtain ⟨-, H2⟩ := H14 d τ σ F₂ hH.2.2 (Z4_tau_mono hσ hc11a1 hτD)
  obtain ⟨-, -, henv1, htail1⟩ := H1 p₁ hp₁ x₁ hx₁a
  obtain ⟨-, -, henv2, htail2⟩ := H2 p₂ hp₂ x₂ hx₂a
  -- the function β of Lemma 4.2
  obtain ⟨hτD1, hδ0, -⟩ := Z4_sizes hτ hσ (le_of_lt (lt_min he6 ha2)) x₁ x₂ hτD hx₁ hx₂
  have hδ : 0 ≤ δ := hδ0
  let β : ℝ → ℝ := fun u => e8 * τ ^ 2 / σ * (((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * δ +
    u * (δ / σ + u ^ 2 / σ ^ 3))
  have hν : ∀ u, nuf u = 2 * β u := fun u => by
    show 2 * e8 * τ ^ 2 / σ * _ = 2 * (e8 * τ ^ 2 / σ * _); ring
  -- b
  obtain ⟨b, hbdef⟩ : ∃ b, b = e7 * σ ^ 2 / (((d : ℝ) + 1) * τ) := ⟨_, rfl⟩
  have hK : 0 < σ ^ 2 / (((d : ℝ) + 1) * τ) := by positivity
  have hz0 : 0 ≤ z := by linarith
  have hzc' : z ≤ c₁₃ * (σ ^ 2 / (((d : ℝ) + 1) * τ)) := by rw [← mul_div_assoc]; exact hzc
  have hzb : z ≤ b := by
    rw [hbdef]
    calc z ≤ c₁₃ * (σ ^ 2 / (((d : ℝ) + 1) * τ)) := hzc'
      _ ≤ e7 * (σ ^ 2 / (((d : ℝ) + 1) * τ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hK.le
      _ = e7 * σ ^ 2 / (((d : ℝ) + 1) * τ) := by ring
  have hz5b : 5 * z / 4 ≤ b := by
    rw [hbdef]
    calc 5 * z / 4 ≤ 5 / 4 * c₁₃ * (σ ^ 2 / (((d : ℝ) + 1) * τ)) := by linarith
      _ ≤ e7 * (σ ^ 2 / (((d : ℝ) + 1) * τ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hK.le
      _ = e7 * σ ^ 2 / (((d : ℝ) + 1) * τ) := by ring
  have hb0 : 0 < b := by rw [hbdef]; positivity
  have P : ((∫ u in (z + β (5 * z / 4))..b, v₁ u) ≤ ∫ y in z..b, v₂ y ∧
      (∫ y in z..b, v₂ y) ≤ ∫ u in Set.Ioi (z - β z), v₁ u) ∧
      ((∫ u in (-b)..(-z - β (5 * z / 4)), v₁ u) ≤ ∫ y in (-b)..(-z), v₂ y ∧
      (∫ y in (-b)..(-z), v₂ y) ≤ ∫ u in Set.Iic (-z + β z), v₁ u) ∧ β z ≤ z / 8 := by
    rw [hbdef]; exact H42' z hz (hbdef ▸ hzb)
  have P5 : β (5 * z / 4) ≤ 5 * z / 4 / 8 := by
    exact (H42' (5 * z / 4) (by linarith) (hbdef ▸ hz5b)).2.2
  have hβz := P.2.2
  -- `ℓ ≤ β z ≤ β (5z/4)`
  set t : ℝ := ((d : ℝ) + 1) * τ with htdef
  have hℓ1 : e8 * t ^ 2 / σ ≤ β z := Z4_beta_ge he8.le hσ hD0.le hδ hz0
  have hℓ2 : e8 * t ^ 2 / σ ≤ β (5 * z / 4) := Z4_beta_ge he8.le hσ hD0.le hδ (by linarith)
  have hℓ0 : 0 ≤ e8 * t ^ 2 / σ := by positivity
  -- envelope, integrability, continuity
  have hR : 3 * z / 2 ≤ a3 * σ ^ 2 / t := by
    calc 3 * z / 2 ≤ 3 / 2 * (c₁₃ * (σ ^ 2 / t)) := by linarith
      _ = (3 / 2 * c₁₃) * (σ ^ 2 / t) := by ring
      _ ≤ a3 * (σ ^ 2 / t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = a3 * σ ^ 2 / t := by ring
  have h0R : |(0 : ℝ)| ≤ a3 * σ ^ 2 / t := by simp; positivity
  have hv₁i := Z4_v_int (τ := τ) (F := F₁) (p := p₁) x₁ ⟨0, ((henv1 0 h0R).1).1⟩
  have hv₂i := Z4_v_int (τ := τ) (F := F₂) (p := p₂) x₂ ⟨0, ((henv2 0 h0R).1).1⟩
  have hv₁c : Continuous v₁ := Z4_v_cont hp₁ x₁
  have hv₁0 : ∀ y, 0 ≤ v₁ y := Z4_v_nonneg hp₁ x₁
  have hv₂0 : ∀ y, 0 ≤ v₂ y := Z4_v_nonneg hp₂ x₂
  have henvA : ∀ w, |w| ≤ a3 * σ ^ 2 / t →
      1 / (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / σ ^ 2)) ≤ v₁ w :=
    fun w hw => ((henv1 w hw).2).1
  have henvN : ∀ w, |w| ≤ a3 * σ ^ 2 / t →
      1 / (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / σ ^ 2)) ≤ v₁ (-w) := by
    intro w hw
    have h := ((henv1 (-w) (by rwa [abs_neg])).2).1
    rwa [neg_sq] at h
  -- tails
  have htc : t ≤ c₁₁ * σ := by rw [htdef, mul_comm]; exact hτD1
  have hκe : c₁₇ * e7 = 2 * κ := by rw [hκdef]; ring
  have hnum := Z4_tail_num (e7 := e7) ha5 hc17p he8 hκp hc11p hσ ht hκe h13 hc13p.le hz0
    hzc htc hc11c
  have htailB : ∀ (v : ℝ → ℝ), IntegrableOn v (Ioi b) →
      (∀ y, b < y → v y ≤ a5 / σ * Real.exp (-(min (y ^ 2 / (4 * σ ^ 2)) (a6 * |y| / t)))) →
      ∫ y in Ioi b, v y < e8 * t ^ 2 / σ * (Real.exp (-(9 / 4 * (z ^ 2 / σ ^ 2))) / (6 * σ)) := by
    intro v hvi hv
    refine lt_of_le_of_lt ?_ hnum
    rw [← hbdef]
    apply Z4_tail (by positivity) (by positivity) hvi
    intro y hy
    refine (hv y hy).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.2
    have := Z4_min_bound hσ ht hc17a hc17b hc17p.le he7 (hbdef ▸ hy)
    rw [neg_mul]; linarith
  have hT1 := htailB v₁ hv₁i.1.integrableOn (fun y _ => htail1 y)
  have hT2 := htailB v₂ hv₂i.1.integrableOn (fun y _ => htail2 y)
  have hT1N := htailB (fun y => v₁ (-y)) hv₁i.1.comp_neg.integrableOn (fun y _ => by
    have h := htail1 (-y); rwa [neg_sq, abs_neg] at h)
  have hT2N := htailB (fun y => v₂ (-y)) hv₂i.1.comp_neg.integrableOn (fun y _ => by
    have h := htail2 (-y); rwa [neg_sq, abs_neg] at h)
  -- chunks
  have hβz0 : 0 ≤ β z := le_trans hℓ0 hℓ1
  have hβ50 : 0 ≤ β (5 * z / 4) := le_trans hℓ0 hℓ2
  have rng1 : ∀ w ∈ Icc (z - 2 * β z) (z - β z), |w| ≤ 3 * z / 2 := fun w hw => by
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have rng2 : ∀ w ∈ Icc (z + β (5 * z / 4)) (z + 2 * β (5 * z / 4)), |w| ≤ 3 * z / 2 :=
    fun w hw => by rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hm1 := Z4_chunk hσ hv₁c henvA (by linarith) rng1 hR (by linarith) hℓ0
  have hm2 := Z4_chunk hσ hv₁c henvA (by linarith) rng2 hR (by linarith) hℓ0
  have hm1N := Z4_chunk hσ (hv₁c.comp continuous_neg) henvN (by linarith) rng1 hR
    (by linarith) hℓ0
  have hm2N := Z4_chunk hσ (hv₁c.comp continuous_neg) henvN (by linarith) rng2 hR
    (by linarith) hℓ0
  -- positive side
  have Q := Z4_43side hv₁0 hv₂0 hv₁c hv₁i.1 hv₂i.1 P.1.1 P.1.2 hT1 hT2 hm1 hm2
  -- negative side
  have hLN : ∫ u in (z + β (5 * z / 4))..b, v₁ (-u) ≤ ∫ y in z..b, v₂ (-y) := by
    rw [intervalIntegral.integral_comp_neg (f := v₁), intervalIntegral.integral_comp_neg (f := v₂),
      neg_add']; exact P.2.1.1
  have hUN : ∫ y in z..b, v₂ (-y) ≤ ∫ u in Ioi (z - β z), v₁ (-u) := by
    rw [intervalIntegral.integral_comp_neg (f := v₂), integral_comp_neg_Ioi (f := v₁),
      show -(z - β z) = -z + β z by ring]; exact P.2.1.2
  have QN := Z4_43side (v₁ := fun y => v₁ (-y)) (v₂ := fun y => v₂ (-y)) (fun y => hv₁0 _)
    (fun y => hv₂0 _) (hv₁c.comp continuous_neg) hv₁i.1.comp_neg hv₂i.1.comp_neg hLN hUN
    hT1N hT2N hm1N hm2N
  beta_reduce at QN
  rw [integral_comp_neg_Ioi (f := v₁), integral_comp_neg_Ioi (f := v₂),
    integral_comp_neg_Ioi (f := v₁)] at QN
  rw [hν, hν]
  refine ⟨Q, ?_, by linarith⟩
  rw [show -z - 2 * β (5 * z / 4) = -(z + 2 * β (5 * z / 4)) by ring,
    show -z + 2 * β z = -(z - 2 * β z) by ring]
  exact QN

/-! ## Tools for Lemma 4.1 -/

theorem Z4_Ioi_anti {v : ℝ → ℝ} (hv0 : ∀ y, 0 ≤ v y) (hvi : Integrable v) {a a' : ℝ}
    (h : a ≤ a') : ∫ u in Ioi a', v u ≤ ∫ u in Ioi a, v u :=
  setIntegral_mono_set hvi.integrableOn (ae_of_all _ hv0)
    (ae_of_all _ (fun x (hx : x ∈ Ioi a') => (Ioi_subset_Ioi h hx : x ∈ Ioi a)))

theorem Z4_Iic_mono {v : ℝ → ℝ} (hv0 : ∀ y, 0 ≤ v y) (hvi : Integrable v) {a a' : ℝ}
    (h : a ≤ a') : ∫ u in Iic a, v u ≤ ∫ u in Iic a', v u :=
  setIntegral_mono_set hvi.integrableOn (ae_of_all _ hv0)
    (ae_of_all _ (fun x (hx : x ∈ Iic a) => (Iic_subset_Iic.2 h hx : x ∈ Iic a')))

theorem Z4_Iic_eq {v : ℝ → ℝ} (hvi : Integrable v) (h1 : ∫ u, v u = 1) (a : ℝ) :
    ∫ u in Iic a, v u = 1 - ∫ u in Ioi a, v u := by
  have := intervalIntegral.integral_Iic_add_Ioi (b := a) hvi.integrableOn hvi.integrableOn
  linarith

theorem Z4_ratio {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |Real.log (a / b)| ≤ e)
    (he : e ≤ 1) : |b - a| ≤ 2 * e * a := by
  have hr : b = a * Real.exp (Real.log (b / a)) := by
    rw [Real.exp_log (div_pos hb ha)]; field_simp
  have hl : Real.log (b / a) = -Real.log (a / b) := by rw [← Real.log_inv, inv_div]
  have h1 : |Real.log (b / a)| ≤ 1 := by rw [hl, abs_neg]; linarith
  have h2 := Real.abs_exp_sub_one_le h1
  rw [hl, abs_neg] at h2
  calc |b - a| = a * |Real.exp (Real.log (b / a)) - 1| := by
        conv_lhs => rw [hr]
        rw [show a * Real.exp (Real.log (b / a)) - a = a * (Real.exp (Real.log (b / a)) - 1) by
          ring, abs_mul, abs_of_pos ha]
    _ ≤ a * (2 * |Real.log (a / b)|) := by rw [hl]; exact mul_le_mul_of_nonneg_left h2 ha.le
    _ ≤ a * (2 * e) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    _ = 2 * e * a := by ring

theorem Z4_E_le {k τ σ D δ y : ℝ} (hk : 0 ≤ k) (hσ : 0 < σ) (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hy : |y| ≤ 10 * σ) :
    k * (τ ^ 2 / σ ^ 2) * (D ^ 2 + δ * (D + y ^ 2 / σ ^ 2) + y ^ 4 / σ ^ 4) ≤
      100000 * k * (τ ^ 2 / σ ^ 2 * (D ^ 2 + D * δ)) := by
  have hy2 : y ^ 2 ≤ (10 * σ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hr : y ^ 2 / σ ^ 2 ≤ 100 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hr0 : 0 ≤ y ^ 2 / σ ^ 2 := by positivity
  have e4 : y ^ 4 / σ ^ 4 = (y ^ 2 / σ ^ 2) ^ 2 := by ring
  have h4 : (y ^ 2 / σ ^ 2) ^ 2 ≤ 10000 := by nlinarith
  have hin : D ^ 2 + δ * (D + y ^ 2 / σ ^ 2) + y ^ 4 / σ ^ 4 ≤ 100000 * (D ^ 2 + D * δ) := by
    rw [e4]
    have : δ * (y ^ 2 / σ ^ 2) ≤ δ * 100 := mul_le_mul_of_nonneg_left hr hδ
    have : δ ≤ D * δ := by nlinarith
    have : 1 ≤ D ^ 2 := by nlinarith
    nlinarith
  have := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ k * (τ ^ 2 / σ ^ 2))
  linarith

theorem Z4_nu_small {f τ σ D δ u : ℝ} (hf : 0 ≤ f) (hσ : 0 < σ) (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hu0 : 0 ≤ u) (hu : u ≤ 25 * σ / 2) :
    f * τ ^ 2 / σ * (D ^ 2 + D * δ + u * (δ / σ + u ^ 2 / σ ^ 3)) ≤
      2000 * f * σ * (τ ^ 2 / σ ^ 2 * (D ^ 2 + D * δ)) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, u = ρ * σ := ⟨u / σ, by field_simp⟩
  have hρ0 : 0 ≤ ρ := by
    by_contra h; push_neg at h; nlinarith
  have hρ : ρ ≤ 25 / 2 := by nlinarith
  have e1 : ρ * σ * (δ / σ + (ρ * σ) ^ 2 / σ ^ 3) = ρ * δ + ρ ^ 3 := by field_simp
  have e2 : 2000 * f * σ * (τ ^ 2 / σ ^ 2 * (D ^ 2 + D * δ)) =
      f * τ ^ 2 / σ * (2000 * (D ^ 2 + D * δ)) := by field_simp
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : ρ * δ ≤ 25 / 2 * δ := mul_le_mul_of_nonneg_right hρ hδ
  have : δ ≤ D * δ := by nlinarith
  have : ρ ^ 3 ≤ (25 / 2) ^ 3 := pow_le_pow_left₀ hρ0 hρ 3
  have : 1 ≤ D ^ 2 := by nlinarith
  nlinarith

theorem Z4_phi_ge {c τ σ D δ z : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    c * σ * (τ ^ 2 / σ ^ 2 * (D ^ 2 + D * δ)) ≤
      c * (τ ^ 2 / σ) * (D ^ 2 + δ * (D + |z| / σ) + |z| ^ 3 / σ ^ 3) := by
  have e : c * σ * (τ ^ 2 / σ ^ 2 * (D ^ 2 + D * δ)) = c * (τ ^ 2 / σ) * (D ^ 2 + D * δ) := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : 0 ≤ δ * (|z| / σ) := by positivity
  have : 0 ≤ |z| ^ 3 / σ ^ 3 := by positivity
  nlinarith

theorem Z4_phi_le {c τ σ D δ z : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hz : |z| ≤ 10 * σ) :
    c * (τ ^ 2 / σ) * (D ^ 2 + δ * (D + |z| / σ) + |z| ^ 3 / σ ^ 3) ≤
      1011 * c * σ * (τ ^ 2 / σ ^ 2 * (D ^ 2 + D * δ)) := by
  have e : 1011 * c * σ * (τ ^ 2 / σ ^ 2 * (D ^ 2 + D * δ)) =
      c * (τ ^ 2 / σ) * (1011 * (D ^ 2 + D * δ)) := by field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : |z| / σ ≤ 10 := by rw [div_le_iff₀ hσ]; linarith
  have h0 : 0 ≤ |z| / σ := by positivity
  have e3 : |z| ^ 3 / σ ^ 3 = (|z| / σ) ^ 3 := by ring
  have h3 : (|z| / σ) ^ 3 ≤ 10 ^ 3 := pow_le_pow_left₀ h0 h1 3
  have : δ * (|z| / σ) ≤ δ * 10 := mul_le_mul_of_nonneg_left h1 hδ
  have : δ ≤ D * δ := by nlinarith
  have : 1 ≤ D ^ 2 := by nlinarith
  rw [e3]
  nlinarith

theorem Z4_phi_nu {c f τ σ D δ z u : ℝ} (hf : 0 ≤ f) (hcf : 2 * f ≤ c) (hσ : 0 < σ)
    (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hu0 : 0 ≤ u) (hu : u ≤ 5 * |z| / 4) :
    f * τ ^ 2 / σ * (D ^ 2 + D * δ + u * (δ / σ + u ^ 2 / σ ^ 3)) ≤
      c * (τ ^ 2 / σ) * (D ^ 2 + δ * (D + |z| / σ) + |z| ^ 3 / σ ^ 3) := by
  have hm := Z4_beta_mono (c := f * τ ^ 2 / σ) (A := D ^ 2 + D * δ) (P := δ / σ) (S := σ ^ 3)
    (by positivity) (div_nonneg hδ hσ.le) (by positivity) hu0 hu
  refine hm.trans ?_
  set w := |z| with hw
  have hw0 : 0 ≤ w := abs_nonneg z
  have e : f * τ ^ 2 / σ * (D ^ 2 + D * δ + 5 * w / 4 * (δ / σ + (5 * w / 4) ^ 2 / σ ^ 3)) =
      f * (τ ^ 2 / σ) * (D ^ 2 + D * δ + 5 / 4 * (δ * (w / σ)) + 125 / 64 * (w ^ 3 / σ ^ 3)) := by
    field_simp; ring
  have e' : c * (τ ^ 2 / σ) * (D ^ 2 + δ * (D + w / σ) + w ^ 3 / σ ^ 3) =
      c * (τ ^ 2 / σ) * (D ^ 2 + D * δ + δ * (w / σ) + w ^ 3 / σ ^ 3) := by ring
  rw [e, e']
  have hK : 0 ≤ τ ^ 2 / σ := by positivity
  have hI : 0 ≤ D ^ 2 + D * δ + δ * (w / σ) + w ^ 3 / σ ^ 3 := by positivity
  have h1 : D ^ 2 + D * δ + 5 / 4 * (δ * (w / σ)) + 125 / 64 * (w ^ 3 / σ ^ 3) ≤
      2 * (D ^ 2 + D * δ + δ * (w / σ) + w ^ 3 / σ ^ 3) := by
    have : 0 ≤ δ * (w / σ) := by positivity
    have : 0 ≤ w ^ 3 / σ ^ 3 := by positivity
    have : 0 ≤ D * δ := by positivity
    nlinarith
  calc f * (τ ^ 2 / σ) * (D ^ 2 + D * δ + 5 / 4 * (δ * (w / σ)) + 125 / 64 * (w ^ 3 / σ ^ 3))
      ≤ f * (τ ^ 2 / σ) * (2 * (D ^ 2 + D * δ + δ * (w / σ) + w ^ 3 / σ ^ 3)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * f) * (τ ^ 2 / σ) * (D ^ 2 + D * δ + δ * (w / σ) + w ^ 3 / σ ^ 3) := by ring
    _ ≤ c * (τ ^ 2 / σ) * (D ^ 2 + D * δ + δ * (w / σ) + w ^ 3 / σ ^ 3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcf hK) hI

theorem Z4_sigma_le {σ t c K m : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hm : 0 < m) (h : t ≤ c * σ)
    (hc : c ≤ K / m) : m * σ ≤ K * σ ^ 2 / t := by
  rw [le_div_iff₀ ht]
  have h1 : m * c ≤ K := by rwa [le_div_iff₀ hm, mul_comm] at hc
  calc m * σ * t ≤ m * σ * (c * σ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (m * c) * σ ^ 2 := by ring
    _ ≤ K * σ ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ## Lemma 4.1 -/

set_option maxHeartbeats 1600000 in
/-- **Lemma 4.1** (p. 59), (4.1)–(4.2), `δ = Γ² + σ τ⁻¹ Λ`. -/
theorem _root_.Zaitsev.lemma_4_1 :
    ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (d : ℕ) (τ σ : ℝ) (F₁ F₂ : Measure (Vec (d + 1))), Hyp215 d τ σ F₁ F₂ →
        τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₁ * σ →
        ∀ p₁ p₂, IsContDensity F₁ p₁ → IsContDensity F₂ p₂ →
        ∀ x₁ x₂ : Vec d,
          ‖x₁‖ ≤ c₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          ‖x₂‖ ≤ c₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
        ∀ z : ℝ, |z| ≤ c₃ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
          let Λ := enorm2 (x₁ - x₂) / σ
          let Γ := max (enorm2 x₁) (enorm2 x₂) / σ
          let δ := Γ ^ 2 + σ / τ * Λ
          let ϕ := c₄ * (τ ^ 2 / σ) * (((d : ℝ) + 1) ^ 2 + δ * (((d : ℝ) + 1) + |z| / σ) +
            |z| ^ 3 / σ ^ 3)
          let v₁ := condDensShift τ F₁ p₁ x₁
          let v₂ := condDensShift τ F₂ p₂ x₂
          (∫ y in Set.Iic (z - ϕ), v₁ y) < ∫ y in Set.Iic z, v₂ y ∧
          (∫ y in Set.Iic z, v₂ y) < ∫ y in Set.Iic (z + ϕ), v₁ y := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  obtain ⟨f1, f2, f3, f4, hf1, hf2, hf3, hf4, H43⟩ := lemma_4_3
  obtain ⟨a1, a2, a3, a4, a5, a6, ha1, ha2, ha3, ha4, ha5, ha6, H14⟩ := h214
  obtain ⟨k7, k8, k9, k10, k11, hk7, hk8, hk9, hk10, hk11, H15⟩ := h215
  obtain ⟨c₄, hc4def⟩ : ∃ c, c = 6 * Real.exp 121 * (2000 * f4 + 200000 * k11) := ⟨_, rfl⟩
  have hc4p : 0 < c₄ := by rw [hc4def]; positivity
  have hexp1 : 1 ≤ Real.exp 121 := Real.one_le_exp (by norm_num)
  have hc4f : 2000 * f4 ≤ c₄ := by
    rw [hc4def]
    have : 2000 * f4 ≤ 2000 * f4 + 200000 * k11 := by linarith
    nlinarith
  obtain ⟨η, hηdef⟩ : ∃ η, η = min 1 (1 / (4 * (100000 * k11 + 1011 * c₄))) := ⟨_, rfl⟩
  have hηp : 0 < η := by rw [hηdef]; exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by rw [hηdef]; exact min_le_left _ _
  have hη2 : 4 * η * (100000 * k11 + 1011 * c₄) ≤ 1 := by
    have : η ≤ 1 / (4 * (100000 * k11 + 1011 * c₄)) := by rw [hηdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨c₁, hc1def⟩ : ∃ c, c = min (min (min f1 (f3 / 10)) (min a1 k7))
      (min (min (a3 / 11) (k10 / 10)) η) := ⟨_, rfl⟩
  obtain ⟨c₂, hc2def⟩ : ∃ c, c = min (min f2 a2) (min k8 η) := ⟨_, rfl⟩
  have hc1p : 0 < c₁ := by rw [hc1def]; positivity
  have hc2p : 0 < c₂ := by rw [hc2def]; positivity
  refine ⟨c₁, c₂, f3, c₄, hc1p, hc2p, hf3, hc4p, ?_⟩
  intro d τ σ F₁ F₂ hH hτD p₁ p₂ hp₁ hp₂ x₁ x₂ hx₁ hx₂ z hz Λ Γ δ ϕ v₁ v₂
  have hc1f1 : c₁ ≤ f1 := by rw [hc1def]; simp
  have hc1f3 : c₁ ≤ f3 / 10 := by rw [hc1def]; simp
  have hc1a1 : c₁ ≤ a1 := by rw [hc1def]; simp
  have hc1k7 : c₁ ≤ k7 := by rw [hc1def]; simp
  have hc1a3 : c₁ ≤ a3 / 11 := by rw [hc1def]; simp
  have hc1k10 : c₁ ≤ k10 / 10 := by rw [hc1def]; simp
  have hc1η : c₁ ≤ η := by rw [hc1def]; simp
  have hc2f2 : c₂ ≤ f2 := by rw [hc2def]; simp
  have hc2a2 : c₂ ≤ a2 := by rw [hc2def]; simp
  have hc2k8 : c₂ ≤ k8 := by rw [hc2def]; simp
  have hc2η : c₂ ≤ η := by rw [hc2def]; simp
  have hτ : 0 < τ := hH.2.1.1
  have hσ : 0 < σ := hH.2.1.2.1.2.1
  have hD1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by simp
  have hD0 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  obtain ⟨hτD1, hδ0, hδq⟩ := Z4_sizes hτ hσ hc2p.le x₁ x₂ hτD hx₁ hx₂
  have hδ : 0 ≤ δ := hδ0
  have hδq' : τ ^ 2 * ((d : ℝ) + 1) * δ ≤ (c₂ ^ 2 + 2 * c₂) * σ ^ 2 := hδq
  set t : ℝ := ((d : ℝ) + 1) * τ with htdef
  have ht : 0 < t := by positivity
  have htc : t ≤ c₁ * σ := by rw [htdef, mul_comm]; exact hτD1
  -- applications of the imported lemmas and of Lemma 4.3
  have H43' := H43 d τ σ F₁ F₂ hH (Z4_tau_mono hσ hc1f1 hτD) p₁ p₂ hp₁ hp₂ x₁ x₂
    (Z4_xmono hτ hc2f2 x₁ hx₁) (Z4_xmono hτ hc2f2 x₂ hx₂)
  obtain ⟨-, H1⟩ := H14 d τ σ F₁ hH.2.1 (Z4_tau_mono hσ hc1a1 hτD)
  obtain ⟨-, -, henv1, -⟩ := H1 p₁ hp₁ x₁ (Z4_xmono hτ hc2a2 x₁ hx₁)
  obtain ⟨-, h23, -⟩ := H15 d τ σ F₁ F₂ hH (Z4_tau_mono hσ hc1k7 hτD) p₁ p₂ hp₁ hp₂ x₁ x₂
    (Z4_xmono hτ hc2k8 x₁ hx₁) (Z4_xmono hτ hc2k8 x₂ hx₂)
  clear H43 H14 H15 H1
  have h10k : 10 * σ ≤ k10 * σ ^ 2 / t := Z4_sigma_le hσ ht (by norm_num) htc hc1k10
  have h11a : 11 * σ ≤ a3 * σ ^ 2 / t := Z4_sigma_le hσ ht (by norm_num) htc hc1a3
  have h10f : 10 * σ ≤ f3 * σ ^ 2 / t := Z4_sigma_le hσ ht (by norm_num) htc hc1f3
  have h0k : |(0 : ℝ)| ≤ k10 * σ ^ 2 / t := by rw [abs_zero]; linarith
  have hv₁i : Integrable v₁ ∧ ∫ w, v₁ w = 1 :=
    Z4_v_int (τ := τ) (F := F₁) (p := p₁) x₁ ⟨0, (h23 0 h0k).1⟩
  have hv₂i : Integrable v₂ ∧ ∫ w, v₂ w = 1 :=
    Z4_v_int (τ := τ) (F := F₂) (p := p₂) x₂ ⟨0, (h23 0 h0k).2.1⟩
  have hv₁c : Continuous v₁ := Z4_v_cont hp₁ x₁
  have hv₂c : Continuous v₂ := Z4_v_cont hp₂ x₂
  have hv₁0 : ∀ y, 0 ≤ v₁ y := Z4_v_nonneg hp₁ x₁
  have hv₂0 : ∀ y, 0 ≤ v₂ y := Z4_v_nonneg hp₂ x₂
  let ν : ℝ → ℝ := fun u => f4 * τ ^ 2 / σ * (((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * δ +
    u * (δ / σ + u ^ 2 / σ ^ 3))
  have hc4f' : 2 * f4 ≤ c₄ := by linarith
  rcases le_or_gt (10 * σ) z with hzA | hzA
  · -- case `z ≥ 10 σ`
    have hzabs : |z| = z := abs_of_nonneg (by linarith)
    have hzf : z ≤ f3 * σ ^ 2 / t := by rw [← hzabs]; exact hz
    obtain ⟨Q1, -, -⟩ := H43' z hzA hzf
    have Q1' : ((∫ u in Ioi (z + ν (5 * z / 4)), v₁ u) < ∫ y in Ioi z, v₂ y ∧
        (∫ y in Ioi z, v₂ y) < ∫ u in Ioi (z - ν z), v₁ u) := Q1
    have hn1 : ν (5 * z / 4) ≤ ϕ :=
      Z4_phi_nu hf4.le hc4f' hσ hD0.le hδ (by linarith) (by rw [hzabs])
    have hn2 : ν z ≤ ϕ := Z4_phi_nu hf4.le hc4f' hσ hD0.le hδ (by linarith) (by rw [hzabs]; linarith)
    rw [Z4_Iic_eq hv₁i.1 hv₁i.2 (z - ϕ), Z4_Iic_eq hv₂i.1 hv₂i.2 z,
      Z4_Iic_eq hv₁i.1 hv₁i.2 (z + ϕ)]
    have m1 := Z4_Ioi_anti hv₁0 hv₁i.1 (show z - ϕ ≤ z - ν z by linarith)
    have m2 := Z4_Ioi_anti hv₁0 hv₁i.1 (show z + ν (5 * z / 4) ≤ z + ϕ by linarith)
    constructor <;> linarith [Q1'.1, Q1'.2]
  rcases le_or_gt z (-(10 * σ)) with hzB | hzB
  · -- case `z ≤ -10 σ`
    have hzabs : |z| = -z := abs_of_neg (by linarith)
    have hzf : -z ≤ f3 * σ ^ 2 / t := by rw [← hzabs]; exact hz
    obtain ⟨-, Q2, -⟩ := H43' (-z) (by linarith) hzf
    have Q2' : ((∫ u in Iic (-(-z) - ν (5 * (-z) / 4)), v₁ u) < ∫ y in Iic (-(-z)), v₂ y ∧
        (∫ y in Iic (-(-z)), v₂ y) < ∫ u in Iic (-(-z) + ν (-z)), v₁ u) := Q2
    rw [neg_neg] at Q2'
    have hn1 : ν (5 * (-z) / 4) ≤ ϕ :=
      Z4_phi_nu hf4.le hc4f' hσ hD0.le hδ (by linarith) (by rw [hzabs])
    have hn2 : ν (-z) ≤ ϕ :=
      Z4_phi_nu hf4.le hc4f' hσ hD0.le hδ (by linarith) (by rw [hzabs]; linarith)
    have m1 := Z4_Iic_mono hv₁0 hv₁i.1 (show z - ϕ ≤ z - ν (5 * (-z) / 4) by linarith)
    have m2 := Z4_Iic_mono hv₁0 hv₁i.1 (show z + ν (-z) ≤ z + ϕ by linarith)
    constructor <;> linarith [Q2'.1, Q2'.2]
  -- case `|z| < 10 σ`
  have hzabs : |z| ≤ 10 * σ := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨-, Q3, -⟩ := H43' (10 * σ) le_rfl h10f
  have Q3' : ((∫ u in Iic (-(10 * σ) - ν (5 * (10 * σ) / 4)), v₁ u) <
        ∫ y in Iic (-(10 * σ)), v₂ y ∧
      (∫ y in Iic (-(10 * σ)), v₂ y) < ∫ u in Iic (-(10 * σ) + ν (10 * σ)), v₁ u) := Q3
  clear H43' Q3
  -- sizes
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = τ ^ 2 / σ ^ 2 * (((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * δ) :=
    ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQdef]; have := mul_nonneg hD0.le hδ; positivity
  have hQ : Q ≤ 4 * η := by
    have e : Q = (τ * ((d : ℝ) + 1) / σ) ^ 2 + τ ^ 2 * ((d : ℝ) + 1) * δ / σ ^ 2 := by
      rw [hQdef]; field_simp
    have h1 : τ * ((d : ℝ) + 1) / σ ≤ c₁ := by rw [div_le_iff₀ hσ]; exact hτD1
    have h1' : 0 ≤ τ * ((d : ℝ) + 1) / σ := by positivity
    have h2 : (τ * ((d : ℝ) + 1) / σ) ^ 2 ≤ η := by
      have := pow_le_pow_left₀ h1' h1 2
      have : c₁ ^ 2 ≤ η := Z4_sq_le hc1p.le hc1η hη1
      linarith
    have h3 : τ ^ 2 * ((d : ℝ) + 1) * δ / σ ^ 2 ≤ c₂ ^ 2 + 2 * c₂ := by
      rw [div_le_iff₀ (by positivity)]; exact hδq'
    have : c₂ ^ 2 ≤ η := Z4_sq_le hc2p.le hc2η hη1
    rw [e]; linarith
  obtain ⟨e₀, he₀def⟩ : ∃ e, e = 100000 * k11 * Q := ⟨_, rfl⟩
  have he₀0 : 0 ≤ e₀ := by rw [he₀def]; positivity
  have he₀1 : e₀ ≤ 1 := by
    rw [he₀def]
    have : 100000 * k11 * Q ≤ 100000 * k11 * (4 * η) := mul_le_mul_of_nonneg_left hQ (by positivity)
    have : 0 ≤ 4 * η * (1011 * c₄) := by positivity
    linarith
  have hQc : 1011 * c₄ * Q ≤ 1 := by
    have : 1011 * c₄ * Q ≤ 1011 * c₄ * (4 * η) := mul_le_mul_of_nonneg_left hQ (by positivity)
    have : 0 ≤ 4 * η * (100000 * k11) := by positivity
    linarith
  -- `ν` and `ϕ` bounds
  have hν1 : ν (10 * σ) ≤ 2000 * f4 * σ * Q := by
    rw [hQdef]; exact Z4_nu_small hf4.le hσ hD1 hδ (by positivity) (by linarith)
  have hν2 : ν (5 * (10 * σ) / 4) ≤ 2000 * f4 * σ * Q := by
    rw [hQdef]; exact Z4_nu_small hf4.le hσ hD1 hδ (by positivity) (by linarith)
  have hν10 : 0 ≤ ν (10 * σ) := le_trans (by positivity)
    (Z4_beta_ge (D := (d : ℝ) + 1) (τ := τ) hf4.le hσ hD0.le hδ (by positivity : (0:ℝ) ≤ 10 * σ))
  have hν20 : 0 ≤ ν (5 * (10 * σ) / 4) := le_trans (by positivity)
    (Z4_beta_ge (D := (d : ℝ) + 1) (τ := τ) hf4.le hσ hD0.le hδ
      (by positivity : (0:ℝ) ≤ 5 * (10 * σ) / 4))
  have hϕ1 : c₄ * σ * Q ≤ ϕ := by rw [hQdef]; exact Z4_phi_ge hc4p.le hσ hD0.le hδ
  have hϕ2 : ϕ ≤ 1011 * c₄ * σ * Q := by rw [hQdef]; exact Z4_phi_le hc4p.le hσ hD1 hδ hzabs
  have hϕσ : ϕ ≤ σ := by
    have : 1011 * c₄ * σ * Q = σ * (1011 * c₄ * Q) := by ring
    have := mul_le_mul_of_nonneg_left hQc hσ.le
    linarith
  have hϕ0 : 0 ≤ ϕ := le_trans (by positivity) hϕ1
  clear_value ν ϕ
  have hfQ : 2000 * f4 * Q ≤ 1 := by
    have : 2000 * f4 * Q ≤ 1011 * c₄ * Q := mul_le_mul_of_nonneg_right (by linarith) hQ0
    linarith
  have hfQσ : 2000 * f4 * σ * Q ≤ σ := by
    have := mul_le_mul_of_nonneg_left hfQ hσ.le
    have e : 2000 * f4 * σ * Q = σ * (2000 * f4 * Q) := by ring
    linarith
  have hν1σ : ν (10 * σ) ≤ σ := by linarith
  have hν2σ : ν (5 * (10 * σ) / 4) ≤ σ := by linarith
  -- envelopes
  have henvU : ∀ w, |w| ≤ 11 * σ → v₁ w ≤ 1 / σ := by
    intro w hw
    have h := ((henv1 w (hw.trans h11a)).2).2
    refine h.trans ?_
    have h2 : Real.exp (-(w ^ 2 / (4 * σ ^ 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ w ^ 2 / (4 * σ ^ 2) := by positivity
      linarith
    have h3 : 2 / (Real.sqrt (2 * Real.pi) * σ) ≤ 1 / σ := by
      rw [div_le_div_iff₀ (by have := Z4_sqrt2pi'; positivity) hσ]
      have := mul_le_mul_of_nonneg_right Z4_sqrt2pi' hσ.le
      linarith
    calc 2 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / (4 * σ ^ 2))) ≤
        2 / (Real.sqrt (2 * Real.pi) * σ) * 1 :=
          mul_le_mul_of_nonneg_left h2 (by have := Z4_sqrt2pi'; positivity)
      _ ≤ 1 / σ := by linarith
  have henvA : ∀ w, |w| ≤ a3 * σ ^ 2 / t →
      1 / (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / σ ^ 2)) ≤ v₁ w :=
    fun w hw => ((henv1 w hw).2).1
  obtain ⟨m₀, hm₀def⟩ : ∃ m, m = Real.exp (-(9 / 4 * ((22 * σ / 3) ^ 2 / σ ^ 2))) / (6 * σ) :=
    ⟨_, rfl⟩
  have hm₀ : m₀ = Real.exp (-121) / (6 * σ) := by
    rw [hm₀def]; congr 2; field_simp; norm_num
  have hm₀0 : 0 ≤ m₀ := by rw [hm₀]; positivity
  have hR : 3 * (22 * σ / 3) / 2 ≤ a3 * σ ^ 2 / t := by
    rw [show 3 * (22 * σ / 3) / 2 = 11 * σ by ring]; exact h11a
  -- chunks
  have CH1 : ∫ u in (-(10 * σ))..(-(10 * σ) + ν (10 * σ)), v₁ u ≤ ν (10 * σ) / σ := by
    have := Z4_ii_le_const (m := 1 / σ) hv₁c (show -(10 * σ) ≤ -(10 * σ) + ν (10 * σ) by linarith)
      (fun w hw => henvU w (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩))
    rwa [show (-(10 * σ) + ν (10 * σ) - -(10 * σ)) * (1 / σ) = ν (10 * σ) / σ by ring] at this
  have CH2 : ∫ u in (-(10 * σ) - ν (5 * (10 * σ) / 4))..(-(10 * σ)), v₁ u ≤
      ν (5 * (10 * σ) / 4) / σ := by
    have := Z4_ii_le_const (m := 1 / σ) hv₁c
      (show -(10 * σ) - ν (5 * (10 * σ) / 4) ≤ -(10 * σ) by linarith)
      (fun w hw => henvU w (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩))
    rwa [show (-(10 * σ) - (-(10 * σ) - ν (5 * (10 * σ) / 4))) * (1 / σ) =
      ν (5 * (10 * σ) / 4) / σ by ring] at this
  have rng3 : ∀ w ∈ Icc z (z + ϕ), |w| ≤ 3 * (22 * σ / 3) / 2 := fun w hw => by
    rw [show 3 * (22 * σ / 3) / 2 = 11 * σ by ring]
    exact abs_le.2 ⟨by linarith only [hw.1, hzB, hσ], by linarith only [hw.2, hzA, hϕσ]⟩
  have rng4 : ∀ w ∈ Icc (z - ϕ) z, |w| ≤ 3 * (22 * σ / 3) / 2 := fun w hw => by
    rw [show 3 * (22 * σ / 3) / 2 = 11 * σ by ring]
    exact abs_le.2 ⟨by linarith only [hw.1, hzB, hϕσ], by linarith only [hw.2, hzA, hσ]⟩
  have CH3 : ϕ * m₀ ≤ ∫ u in z..(z + ϕ), v₁ u := by
    rw [hm₀def]
    exact Z4_chunk (z := 22 * σ / 3) (a := z) (c := z + ϕ) (ℓ := ϕ) hσ hv₁c henvA
      (by linarith only [hϕ0]) rng3 hR (le_of_eq (by ring)) hϕ0
  have CH4 : ϕ * m₀ ≤ ∫ u in (z - ϕ)..z, v₁ u := by
    rw [hm₀def]
    exact Z4_chunk (z := 22 * σ / 3) (a := z - ϕ) (c := z) (ℓ := ϕ) hσ hv₁c henvA
      (by linarith only [hϕ0]) rng4 hR (le_of_eq (by ring)) hϕ0
  -- numeric comparison
  have hexp : Real.exp 121 * Real.exp (-121) = 1 := by rw [← Real.exp_add]; simp
  have hNum : (2000 * f4 + 200000 * k11) * Q ≤ ϕ * m₀ := by
    have e : c₄ * σ * Q * m₀ = (2000 * f4 + 200000 * k11) * Q * (Real.exp 121 * Real.exp (-121))
        * (σ / σ) := by rw [hm₀, hc4def]; ring
    rw [hexp, div_self hσ.ne'] at e
    have := mul_le_mul_of_nonneg_right hϕ1 hm₀0
    linarith
  have hν1' : ν (10 * σ) / σ ≤ 2000 * f4 * Q := by
    rw [div_le_iff₀ hσ]; linarith only [hν1]
  have hν2' : ν (5 * (10 * σ) / 4) / σ ≤ 2000 * f4 * Q := by
    rw [div_le_iff₀ hσ]; linarith only [hν2]
  have h2e : 2 * e₀ = 200000 * k11 * Q := by rw [he₀def]; ring
  -- comparison on `[-10σ, z]`
  have pw : ∀ y ∈ Icc (-(10 * σ)) z, |v₂ y - v₁ y| ≤ 2 * e₀ * v₁ y := by
    intro y hy
    have hy' : |y| ≤ 10 * σ := abs_le.2 ⟨by linarith only [hy.1], by linarith only [hy.2, hzA]⟩
    obtain ⟨p1, p2, hl⟩ := h23 y (hy'.trans h10k)
    have hE := Z4_E_le (τ := τ) hk11.le hσ hD1 hδ hy'
    exact Z4_ratio p1 p2 (hl.trans (by rw [he₀def, hQdef]; exact hE)) he₀1
  have hza : -(10 * σ) ≤ z := by linarith only [hzB]
  have J2u : ∫ y in (-(10 * σ))..z, v₂ y ≤ ∫ y in (-(10 * σ))..z, (1 + 2 * e₀) * v₁ y :=
    intervalIntegral.integral_mono_on hza (hv₂c.intervalIntegrable _ _)
      ((continuous_const.mul hv₁c).intervalIntegrable _ _)
      (fun y hy => by have h := (abs_le.1 (pw y hy)).2; linarith only [h])
  have J2l : ∫ y in (-(10 * σ))..z, (1 - 2 * e₀) * v₁ y ≤ ∫ y in (-(10 * σ))..z, v₂ y :=
    intervalIntegral.integral_mono_on hza ((continuous_const.mul hv₁c).intervalIntegrable _ _)
      (hv₂c.intervalIntegrable _ _)
      (fun y hy => by have h := (abs_le.1 (pw y hy)).1; linarith only [h])
  rw [intervalIntegral.integral_const_mul] at J2u J2l
  have J1n : 0 ≤ ∫ y in (-(10 * σ))..z, v₁ y :=
    intervalIntegral.integral_nonneg hza (fun y _ => hv₁0 y)
  have J1le : ∫ y in (-(10 * σ))..z, v₁ y ≤ 1 := by
    rw [intervalIntegral.integral_of_le hza, ← hv₁i.2]
    exact setIntegral_le_integral hv₁i.1 (ae_of_all _ hv₁0)
  have J1e : e₀ * ∫ y in (-(10 * σ))..z, v₁ y ≤ e₀ := by
    have h := mul_le_mul_of_nonneg_left J1le he₀0; linarith only [h]
  -- splitting identities
  have I1 := intervalIntegral.integral_Iic_sub_Iic (a := -(10 * σ)) (b := z)
    hv₂i.1.integrableOn hv₂i.1.integrableOn
  have I2 := intervalIntegral.integral_Iic_sub_Iic (a := -(10 * σ)) (b := -(10 * σ) + ν (10 * σ))
    hv₁i.1.integrableOn hv₁i.1.integrableOn
  have I3 := intervalIntegral.integral_Iic_sub_Iic (a := -(10 * σ)) (b := z)
    hv₁i.1.integrableOn hv₁i.1.integrableOn
  have I4 := intervalIntegral.integral_Iic_sub_Iic (a := z) (b := z + ϕ)
    hv₁i.1.integrableOn hv₁i.1.integrableOn
  have I5 := intervalIntegral.integral_Iic_sub_Iic (a := -(10 * σ) - ν (5 * (10 * σ) / 4))
    (b := -(10 * σ)) hv₁i.1.integrableOn hv₁i.1.integrableOn
  have I6 := intervalIntegral.integral_Iic_sub_Iic (a := z - ϕ) (b := z)
    hv₁i.1.integrableOn hv₁i.1.integrableOn
  clear_value v₁ v₂
  constructor
  · linarith only [Q3'.1, I1, I3, I5, I6, CH2, CH4, J2l, J1e, hNum, hν2', h2e]
  · linarith only [Q3'.2, I1, I2, I3, I4, CH1, CH3, J2u, J1e, hNum, hν1', h2e]

end Zaitsev.Proved
