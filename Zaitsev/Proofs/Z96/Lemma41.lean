import Zaitsev.Proofs.Z96.Saddle
import Zaitsev.Proofs.Z96.AstarF
import Zaitsev.Proofs.Z96.LocalCLT

/-!
# Zaitsev (1996b), WP-H: Lemma 4.1 (non-uniform local CLT by tilting)

`F ∈ A*_d(τ,2,2)` (general covariance, `AF_Astar d τ 2 2 σ F`), `E ξ = 0`, with
`Q = covQuad F` (`⟨Dt,t⟩`), `G = gaNorm Q` (`G_d(D)`), `a² = gaQInv Q x` (`‖D^{-1/2}x‖²`) and
`q(x) = G e^{-a²/2}` the density of `Φ(F)`.  For `200 τ d^{3/2} ≤ σ` and `25 d τ a ≤ σ`:
* (2) `p(x) > 0` and `|log p(x) − log q(x)| ≤ 115 τσ⁻¹ (d^{3/2} + a³)`;
* (3) if `a > 7` and `D` is the derivative of `s ↦ p(x + s x)` at `0`, then `D ≤ −(a²/7) p(x)`.

Proof: saddle point `h̃` (Lemma 1.2, `lemma_1_2`), stability (S) `AF_conj` for `F̄(h̃)`,
Lemma 2.1 (`LC_lemma_2_1`, `LC_lemma_2_1_deriv`) for `F̄(h̃)` at its mean `x`, Lemma 1.1(12)
(`lemma_1_1_12`) for `G(D(h̃))` vs `G(D)`, and the tilted density (1.3) `FB_conj_density`.
Helper names are prefixed `L41_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false

namespace Zaitsev.Z96

variable {d : ℕ}

/-! ## Small helpers -/

theorem L41_charFunV_cont (μ : Measure (Vec d)) [IsFiniteMeasure μ] :
    Continuous (charFunV μ) := by
  have : charFunV μ = fun s => charFun (μ.map (FB_e d)) (FB_e d s) :=
    funext fun s => (FB_charFun_map μ s).symm
  rw [this]; exact continuous_charFun.comp FB_e_cont

theorem L41_norm_charFunV_le (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (t : Vec d) :
    ‖charFunV μ t‖ ≤ 1 := by
  have : IsProbabilityMeasure (μ.map (FB_e d)) :=
    inferInstance
  rw [← FB_charFun_map]; exact norm_charFun_le_one _

theorem L41_abs_dot_le (t v : Vec d) : |dot t v| ≤ enorm2 t * enorm2 v := by
  rw [abs_le]
  constructor
  · have h := ClassA_cs (-t) v
    rw [ClassA_enorm2_neg] at h
    have : ∑ i, (-t) i * v i = -dot t v := by
      simp [dot, Finset.sum_neg_distrib]
    linarith
  · exact ClassA_cs t v

theorem L41_qinv_zero {Q : Vec d → ℝ} (hQ : IsPDQuad Q) : gaQInv Q 0 = 0 := by
  obtain ⟨D, hD, hQD⟩ := hQ
  obtain rfl : Q = gaQF D := funext hQD
  rw [GA_qinv_eq hD]; simp [gaQF, dot]

/-- `|log y| ≤ 2|y − 1|` for `|y − 1| ≤ 1/2`. -/
theorem L41_abs_log_le {y : ℝ} (hy : |y - 1| ≤ 1 / 2) : |Real.log y| ≤ 2 * |y - 1| := by
  have hy0 : 1 / 2 ≤ y := by linarith [neg_abs_le (y - 1)]
  have hpos : 0 < y := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have h3 : -2 * |y - 1| ≤ 1 - y⁻¹ := by
    have e : 1 - y⁻¹ = (y - 1) / y := by field_simp
    rw [e, le_div_iff₀ hpos]
    nlinarith [neg_abs_le (y - 1), mul_nonneg (abs_nonneg (y - 1)) (by linarith : 0 ≤ y - 1 / 2)]
  rw [abs_le]
  constructor <;> linarith [le_abs_self (y - 1), abs_nonneg (y - 1)]

/-- Young-type inequality `c a ≤ c^{3/2} + a³`. -/
theorem L41_young {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) : c * a ≤ c * √c + a ^ 3 := by
  rcases le_total a (√c) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hc, pow_nonneg ha 3]
  · have hs := Real.sq_sqrt hc
    have h2 : c ≤ a ^ 2 := by rw [← hs]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    nlinarith [mul_le_mul_of_nonneg_right h2 ha, mul_nonneg hc (Real.sqrt_nonneg c)]

/-! ## The saddle point -/

/-- Lemma 1.2 repackaged for Lemma 4.1: the saddle point `h` has tilted mean `x`,
`‖h‖τ ≤ 2.4 τσ⁻¹a`, `⟨h,x⟩ ≥ a² − 2.88 τσ⁻¹ a³`, and (1.18). -/
theorem L41_saddle {τ σ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (hm : HasMeanZero F)
    (hd : 0 < d) (hσ : 0 < σ) (hlow : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F u) (x : Vec d)
    (hx : 25 * d * (τ * √(gaQInv (covQuad F) x)) ≤ σ) :
    ∃ h : Vec d, meanV (conj F h) = x ∧
      enorm2 h * τ ≤ 12 / 5 * (τ / σ * √(gaQInv (covQuad F) x)) ∧
      √(gaQInv (covQuad F) x) ^ 2 - 72 / 25 * (τ / σ * √(gaQInv (covQuad F) x)) *
        √(gaQInv (covQuad F) x) ^ 2 ≤ dot h x ∧
      |Real.log (∫ y, Real.exp (dot h y - dot h x) ∂F) + √(gaQInv (covQuad F) x) ^ 2 / 2| ≤
        252 / 25 * τ / σ * √(gaQInv (covQuad F) x) ^ 3 := by
  have e : Sd_dualSq F x = gaQInv (covQuad F) x := rfl
  have hτ := hF.1
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdual := Sd_le_dualSq F x hσ hlow
  have hdot := Sd_dot_le F x hσ hlow
  rw [e] at hdot
  have ha0 : 0 ≤ √(gaQInv (covQuad F) x) := Real.sqrt_nonneg _
  have hx' : 24 / 5 * τ * √(Sd_dualSq F x) ≤ σ := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right hd1 (mul_nonneg hτ ha0)]
  obtain ⟨h, hmean, -, hnorm, hsq, h17, h18⟩ := lemma_1_2 hF hm hσ hlow x hx'
  rw [e] at hsq h17 h18
  set a := √(gaQInv (covQuad F) x) with ha
  refine ⟨h, ?_, ?_, ?_, h18⟩
  · funext i
    have := hmean (Pi.single i 1)
    simpa [dot, Pi.single_apply, meanV] using this
  · have e1 : 12 / 5 * (τ / σ * a) = 12 / 5 * a * τ / σ := by ring
    rw [e1, le_div_iff₀ hσ]; nlinarith [mul_le_mul_of_nonneg_right (hnorm.trans hsq) hτ]
  · obtain ⟨-, hP, φ, hL, -⟩ := hF
    have := hP
    set E := 72 / 25 * τ / σ * a ^ 2 with hE
    have hup : a ^ 2 - 2 * dot h x + covQuad F h ≤ E ^ 2 := by
      have hSa : a ^ 2 = gaQInv (covQuad F) x := Real.sq_sqrt (Sd_dualSq_nonneg F x hσ hlow)
      have : gaQInv (covQuad F) x ≤ E ^ 2 + 2 * dot h x - covQuad F h := by
        refine ciSup_le fun u => ?_
        have hpar := ClassC_covQuad_par hL h (u - h)
        have hb := abs_le.1 (h17 (u - h))
        have hv := Real.sq_sqrt (ClassA_covQuad_nonneg F (u - h))
        have hdu : dot u x = dot h x + dot (u - h) x := by
          rw [← ClassA_dot_add_left, add_sub_cancel]
        have hu : h + (u - h) = u := add_sub_cancel h u
        rw [hu] at hpar
        unfold ClassC_covBil at hb
        rw [hu] at hb
        rw [hdu]
        nlinarith [sq_nonneg (Real.sqrt (covQuad F (u - h)) - E)]
      linarith
    have hr0 := Real.sqrt_nonneg (covQuad F h)
    have hr2 := Real.sq_sqrt (ClassA_covQuad_nonneg F h)
    have hdhx := hdot h
    set r := √(covQuad F h)
    have ht : τ / σ * a ≤ 1 / 25 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hσ]
      nlinarith [mul_le_mul_of_nonneg_right hd1 (mul_nonneg hτ ha0)]
    have hEe : E = 72 / 25 * (τ / σ * a) * a := by rw [hE]; ring
    have hE0 : 0 ≤ E := by rw [hEe]; have := div_nonneg hτ hσ.le; positivity
    have hEa : E ≤ a := by
      rw [hEe]; nlinarith [mul_le_mul_of_nonneg_right ht ha0]
    rw [← hr2] at hup
    have h1 : a - r ≤ E := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (sub_pos.2 hc) (by linarith : 0 < a - r + E)]
    have h3 : (a - E) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : 72 / 25 * (τ / σ * a) * a ^ 2 = a * E := by rw [hEe]; ring
    rw [e2]
    nlinarith [hup, h3]

/-! ## The tilted law at its mean -/

/-- Lemma 2.1 (and 2.1(4)) applied to `F̄(h)` at its mean `x`. -/
theorem L41_tilt {τ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ 2 2 σ F) (hd : 0 < d)
    (hτ : 0 < τ) (hsmall : 200 * (τ * d * √d) ≤ σ) (h x : Vec d)
    (hh : enorm2 h * τ ≤ 1 / 10) (hdh : d * (enorm2 h * τ) ≤ 1) (hmean : meanV (conj F h) = x)
    {p' : Vec d → ℝ} (hp' : IsContDensity (conj F h) p') :
    0 < gaNorm (covQuad (conj F h)) ∧
    |p' x - gaNorm (covQuad (conj F h))| ≤
      56 * (τ * d * √d / σ) * gaNorm (covQuad (conj F h)) ∧
    ∀ D : ℝ, HasDerivAt (fun s : ℝ => p' (x + s • x)) D 0 →
      |D| ≤ 31 / 10 * √(gaQInv (covQuad F) x) * gaNorm (covQuad (conj F h)) := by
  have hPD := AF_isPDQuad hF
  have hC := AF_conj hF (by norm_num) h (by linarith) hdh
  have e2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [e2] at hC
  obtain ⟨hA', hσ', hlow', hb'⟩ := hC
  obtain ⟨hA, hσ, hlow, -⟩ := hF
  have hε0 : 0 ≤ enorm2 h * τ := mul_nonneg (ClassA_enorm2_nonneg h) hτ.le
  set F' := conj F h with hF'
  set σ' := √(1 - enorm2 h * τ) * σ with hσ'def
  have : IsProbabilityMeasure F' := hA'.2.1
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr hd1
  have hσ'ge : 9 / 10 * σ ≤ σ' := by
    have : 9 / 10 ≤ √(1 - enorm2 h * τ) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [hσ'def]; nlinarith
  have hreg : AF_region d (2 * τ) 1 = LC_T2 d (2 * τ) 1 := by
    ext t; simp only [AF_region, LC_T2, Set.mem_ofPred_eq, one_mul]
  obtain ⟨b1, b2⟩ := hb' 0 (by simp [enorm2]) x
  rw [ClassA_conj_zero, hreg] at b1 b2
  have hQ'PD : IsPDQuad (covQuad F') := LC_isPDQuad hA' hσ' hlow'
  have hG'pos : 0 < gaNorm (covQuad F') := GA_gaNorm_pos hQ'PD
  set G' := gaNorm (covQuad F') with hG'
  have hmeas : AEStronglyMeasurable (charFunV F') := (L41_charFunV_cont F').aestronglyMeasurable
  have hi : Integrable (charFunV F') :=
    LC_integrable_of_tail (by positivity) hd hmeas (fun t _ => L41_norm_charFunV_le F' t)
      (b1.trans_lt ENNReal.ofReal_lt_top)
  have hx0 : τ * d * √d / σ ≤ 1 / 200 := by rw [div_le_iff₀ hσ]; linarith
  have hx00 : 0 ≤ τ * d * √d / σ := by positivity
  have hy_le : 2 * τ * d * √d / σ' ≤ 20 / 9 * (τ * d * √d / σ) := by
    calc 2 * τ * d * √d / σ' ≤ 2 * τ * d * √d / (9 / 10 * σ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hσ'ge
      _ = 20 / 9 * (τ * d * √d / σ) := by field_simp; ring
  have hy0 : 0 ≤ 2 * τ * d * √d / σ' := by positivity
  have hy_small : 2 * τ * d * √d / σ' ≤ 1 / 2 := by linarith
  have ht1 := LC_tail_of_lintegral (by positivity) hmeas b1
  have hL := LC_lemma_2_1 hA' hd (by positivity) hσ' one_pos le_rfl hlow' hi ht1 hy_small hp' x
  rw [hmean, sub_self, L41_qinv_zero hQ'PD, neg_zero, zero_div, Real.exp_zero, mul_one] at hL
  have hB : (2 * τ) ^ 2 * (d : ℝ) ^ 2 / σ' ^ 2 ≤ 2 * τ * d * √d / σ' := by
    have h1 : (2 * τ) ^ 2 * (d : ℝ) ^ 2 / σ' ^ 2 = (2 * τ * d / σ') ^ 2 := by ring
    have h2 : 2 * τ * d / σ' ≤ 2 * τ * d * √d / σ' :=
      div_le_div_of_nonneg_right (by nlinarith [mul_pos hτ hdpos]) hσ'.le
    have h3 : 0 ≤ 2 * τ * d / σ' := by positivity
    rw [h1]; nlinarith
  refine ⟨hG'pos, ?_, ?_⟩
  · refine hL.trans ?_
    have := mul_le_mul_of_nonneg_right hB hG'pos.le
    nlinarith [mul_le_mul_of_nonneg_right hy_le hG'pos.le, mul_nonneg hx00 hG'pos.le]
  · intro D hD
    have hdotc : Continuous fun t : Vec d => dot t x := by unfold dot; fun_prop
    have hv : Integrable (fun t => (dot t x : ℂ) * charFunV F' t) := by
      refine LC_integrable_of_tail (M := enorm2 x * (1 / (2 * τ * d))) (by positivity) hd
        ((Complex.continuous_ofReal.comp hdotc).mul (L41_charFunV_cont F')).aestronglyMeasurable
        (fun t ht => ?_) (b2.trans_lt ENNReal.ofReal_lt_top)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := L41_abs_dot_le t x
      have h2 := L41_norm_charFunV_le F' t
      have h3 : enorm2 t ≤ 1 / (2 * τ * d) := by
        rw [le_div_iff₀ (by positivity)]
        have : enorm2 t * (2 * τ * d) = enorm2 t * (2 * τ) * d := by ring
        linarith
      have hx0' := ClassA_enorm2_nonneg x
      calc |dot t x| * ‖charFunV F' t‖ ≤ (enorm2 t * enorm2 x) * 1 :=
            mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg (ClassA_enorm2_nonneg t) hx0')
        _ ≤ enorm2 x * (1 / (2 * τ * d)) := by nlinarith
    have ht2 := LC_tail_of_lintegral (by positivity) hv.aestronglyMeasurable b2
    have hDb := LC_lemma_2_1_deriv hA' hd hσ' (κ := 1) le_rfl hlow' hi x hv ht2 hp' x hD
    rw [div_one] at hDb
    -- compare `⟨D(h)⁻¹x,x⟩` with `⟨D⁻¹x,x⟩`
    have h24 := ClassA_eq_2_4 hA h (by linarith)
    have hQnn : ∀ u, 0 ≤ covQuad F u := ClassA_covQuad_nonneg F
    have hlo : ∀ u, (1 - enorm2 h * τ) * covQuad F u ≤ covQuad F' u := fun u => by
      have := neg_abs_le (covQuad F' u - covQuad F u); have := h24 u; have := hQnn u
      nlinarith
    have hhi : ∀ u, covQuad F' u ≤ (1 + enorm2 h * τ) * covQuad F u := fun u => by
      have := le_abs_self (covQuad F' u - covQuad F u); have := h24 u; have := hQnn u
      nlinarith
    have hLw := (GA_loewner_eps hPD hε0 (by linarith) hlo hhi x).2
    have hq0 : 0 ≤ gaQInv (covQuad F) x := Sd_dualSq_nonneg F x hσ hlow
    have hinv : (1 - enorm2 h * τ)⁻¹ ≤ 10 / 9 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have hsq : √(gaQInv (covQuad F') x) ≤ 10 / 9 * √(gaQInv (covQuad F) x) := by
      calc √(gaQInv (covQuad F') x) ≤ √((10 / 9) ^ 2 * gaQInv (covQuad F) x) := by
            refine Real.sqrt_le_sqrt (hLw.trans ?_)
            exact mul_le_mul_of_nonneg_right (hinv.trans (by norm_num)) hq0
        _ = 10 / 9 * √(gaQInv (covQuad F) x) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have h3 : √3 ≤ 7 / 4 := by
      rw [show (7 / 4 : ℝ) = √((7 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs0 := Real.sqrt_nonneg (gaQInv (covQuad F') x)
    have ha0 := Real.sqrt_nonneg (gaQInv (covQuad F) x)
    have h30 := Real.sqrt_nonneg 3
    calc |D| ≤ (1 + √3) * (√(gaQInv (covQuad F') x) * G') := by linarith
      _ ≤ (11 / 4) * (10 / 9 * √(gaQInv (covQuad F) x) * G') :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hsq hG'pos.le)
            (mul_nonneg hs0 hG'pos.le) (by norm_num)
      _ = 110 / 36 * (√(gaQInv (covQuad F) x) * G') := by ring
      _ ≤ 31 / 10 * (√(gaQInv (covQuad F) x) * G') :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg ha0 hG'pos.le)
      _ = 31 / 10 * √(gaQInv (covQuad F) x) * G' := by ring

/-! ## Lemma 4.1 -/

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.1 of Zaitsev (1996b)**, general covariance, explicit constants.
`F ∈ A*_d(τ,2,2)` w.r.t. `D = cov F` and a Rayleigh lower bound `σ`, `E ξ = 0`, `p` a continuous
density of `F`, `a = ‖D^{-1/2}x‖ = √(gaQInv Q x)`. If `200 τ d^{3/2} ≤ σ` (`c₂ = 1/200`) and
`25 d τ a ≤ σ` (`c₃ = 1/25`), then
* (2) `p(x) > 0` and `|log p(x) − log (G(D) e^{−a²/2})| ≤ 115 τσ⁻¹ (d^{3/2} + a³)`
  (`c₁ = 115`);
* (3) if `a > 7`, the derivative `D` of `s ↦ p(x + s x)` at `0` satisfies `D ≤ −(a²/7) p(x)`,
  i.e. `d_x log p(y)|_{y=x} ≤ −a²/7`. -/
theorem L41_lemma_4_1 {τ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ 2 2 σ F)
    (hm : HasMeanZero F) (hd : 0 < d) (hτ : 0 < τ) (hsmall : 200 * (τ * d * √d) ≤ σ)
    (x : Vec d) (hx : 25 * d * (τ * √(gaQInv (covQuad F) x)) ≤ σ)
    {p : Vec d → ℝ} (hp : IsContDensity F p) :
    0 < p x ∧
    |Real.log (p x) - Real.log (gaNorm (covQuad F) * Real.exp (-gaQInv (covQuad F) x / 2))| ≤
      115 * (τ / σ) * (d * √d + √(gaQInv (covQuad F) x) ^ 3) ∧
    (7 < √(gaQInv (covQuad F) x) → ∀ D : ℝ, HasDerivAt (fun s : ℝ => p (x + s • x)) D 0 →
      D ≤ -(gaQInv (covQuad F) x / 7) * p x) := by
  have hF0 := hF
  obtain ⟨hA, hσ, hlow, -⟩ := hF0
  have hA0 := hA
  obtain ⟨-, hP, φ, hL, -⟩ := hA0
  have := hP
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hsd0 : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  obtain ⟨h, hmean, hε, hhx, h18⟩ := L41_saddle hA hm hd hσ hlow x hx
  have hq0 : 0 ≤ gaQInv (covQuad F) x := Sd_dualSq_nonneg F x hσ hlow
  have hq : √(gaQInv (covQuad F) x) ^ 2 = gaQInv (covQuad F) x := Real.sq_sqrt hq0
  set a := √(gaQInv (covQuad F) x) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hts : 0 ≤ τ / σ := div_nonneg hτ.le hσ.le
  have htd : d * (τ / σ * a) ≤ 1 / 25 := by
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hσ]; linarith
  have ht : τ / σ * a ≤ 1 / 25 := by
    nlinarith [mul_le_mul_of_nonneg_right hd1 (mul_nonneg hts ha0)]
  have hε0 : 0 ≤ enorm2 h * τ := mul_nonneg (ClassA_enorm2_nonneg h) hτ.le
  have hεd : d * (enorm2 h * τ) ≤ 12 / 5 * (d * (τ / σ * a)) := by
    have := mul_le_mul_of_nonneg_left hε hdpos.le; linarith
  have hεd' : d * (enorm2 h * τ) ≤ 12 / 125 := by linarith
  have hε1 : enorm2 h * τ ≤ 1 / 10 := by
    nlinarith [mul_le_mul_of_nonneg_right hd1 hε0]
  have hZ : 0 < ∫ y, Real.exp (dot h y) ∂F :=
    integral_exp_pos (ClassA_int_exp hL h (by linarith))
  set Z := ∫ y, Real.exp (dot h y) ∂F with hZdef
  have hp' := FB_conj_density hp h
  obtain ⟨hG'pos, hp'x, hderiv⟩ := L41_tilt hF hd hτ hsmall h x hε1 (by linarith) hmean hp'
  rw [← hZdef] at hp'x hderiv
  have hG : 0 < gaNorm (covQuad F) := GA_gaNorm_pos (AF_isPDQuad hF)
  set G := gaNorm (covQuad F) with hGdef
  set G' := gaNorm (covQuad (conj F h)) with hG'def
  set c := dot h x with hc
  set x0 := τ * d * √d / σ with hx0def
  have hx0 : x0 ≤ 1 / 200 := by rw [hx0def, div_le_iff₀ hσ]; linarith
  have hx00 : 0 ≤ x0 := by positivity
  have hW : ∫ y, Real.exp (dot h y - c) ∂F = Z / Real.exp c := by
    simp_rw [Real.exp_sub]; rw [integral_div]
  rw [hW] at h18
  have hk : 0 < Real.exp c / Z := div_pos (Real.exp_pos c) hZ
  have hP'eq : Real.exp c * p x / Z = Real.exp c / Z * p x := by ring
  try simp only at hp'x
  rw [hP'eq] at hp'x
  have hP'lo : 18 / 25 * G' ≤ Real.exp c / Z * p x := by
    have := (abs_le.1 hp'x).1
    nlinarith [mul_le_mul_of_nonneg_right hx0 hG'pos.le]
  have hkpx : 0 < Real.exp c / Z * p x := by linarith
  have hpx : 0 < p x := pos_of_mul_pos_right hkpx hk.le
  refine ⟨hpx, ?_, ?_⟩
  · -- (2)
    have hP'pos := hkpx
    have hlogp : Real.log (p x) = Real.log (Real.exp c / Z * p x) + Real.log (Z / Real.exp c) := by
      rw [Real.log_mul hk.ne' hpx.ne', Real.log_div (Real.exp_pos c).ne' hZ.ne',
        Real.log_div hZ.ne' (Real.exp_pos c).ne', Real.log_exp]
      ring
    have hlogq : Real.log (G * Real.exp (-gaQInv (covQuad F) x / 2)) = Real.log G - a ^ 2 / 2 := by
      rw [Real.log_mul hG.ne' (Real.exp_pos _).ne', Real.log_exp, ← hq]; ring
    have hlog1 : |Real.log (Real.exp c / Z * p x) - Real.log G'| ≤ 112 * x0 := by
      rw [← Real.log_div hP'pos.ne' hG'pos.ne']
      have hr : |Real.exp c / Z * p x / G' - 1| ≤ 56 * x0 := by
        rw [div_sub_one hG'pos.ne', abs_div, abs_of_pos hG'pos, div_le_iff₀ hG'pos]
        exact hp'x
      refine (L41_abs_log_le (hr.trans (by linarith))).trans ?_
      linarith
    have h12 := lemma_1_1_12 hA h (by linarith)
    have e1 : G = ((2 * Real.pi) ^ d)⁻¹ * ClassC_gaussMass (covQuad F) := rfl
    have e2 : G' = ((2 * Real.pi) ^ d)⁻¹ * ClassC_gaussMass (covQuad (conj F h)) := rfl
    have hcpos : 0 < ((2 * Real.pi) ^ d)⁻¹ := by positivity
    have hlo : Real.exp (-(d * (enorm2 h * τ)) / 2) * G ≤ G' := by
      rw [e1, e2, mul_left_comm]; exact mul_le_mul_of_nonneg_left h12.1 hcpos.le
    have hhi : G' ≤ Real.exp (d * (enorm2 h * τ)) * G := by
      rw [e1, e2, mul_left_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_left h12.2 hcpos.le
    have hlog2 : |Real.log G' - Real.log G| ≤ d * (enorm2 h * τ) := by
      have hdε : 0 ≤ (d : ℝ) * (enorm2 h * τ) := mul_nonneg hdpos.le hε0
      rw [abs_le]; constructor
      · have := Real.log_le_log (by positivity) hlo
        rw [Real.log_mul (Real.exp_pos _).ne' hG.ne', Real.log_exp] at this
        linarith
      · have := Real.log_le_log hG'pos hhi
        rw [Real.log_mul (Real.exp_pos _).ne' hG.ne', Real.log_exp] at this
        linarith
    have hy := L41_young hdpos.le ha0
    have hεY : d * (enorm2 h * τ) ≤ 12 / 5 * (τ / σ) * (d * √d + a ^ 3) := by
      have hh := mul_le_mul_of_nonneg_left hy hts
      calc d * (enorm2 h * τ) ≤ 12 / 5 * (d * (τ / σ * a)) := hεd
        _ = 12 / 5 * (τ / σ * (d * a)) := by ring
        _ ≤ 12 / 5 * (τ / σ * (d * √d + a ^ 3)) := mul_le_mul_of_nonneg_left hh (by norm_num)
        _ = 12 / 5 * (τ / σ) * (d * √d + a ^ 3) := by ring
    rw [hlogp, hlogq]
    have hsplit : Real.log (Real.exp c / Z * p x) + Real.log (Z / Real.exp c) -
        (Real.log G - a ^ 2 / 2) = (Real.log (Real.exp c / Z * p x) - Real.log G') +
          (Real.log G' - Real.log G) + (Real.log (Z / Real.exp c) + a ^ 2 / 2) := by ring
    rw [hsplit]
    have hx0e : x0 = τ / σ * (d * √d) := by rw [hx0def]; ring
    have e18 : 252 / 25 * τ / σ * a ^ 3 = 252 / 25 * (τ / σ * a ^ 3) := by ring
    have hU : 0 ≤ τ / σ * (d * √d) := by positivity
    have hV : 0 ≤ τ / σ * a ^ 3 := by positivity
    have hrhs : 115 * (τ / σ) * (d * √d + a ^ 3) = 115 * (τ / σ * (d * √d)) +
        115 * (τ / σ * a ^ 3) := by ring
    have hεY' : 12 / 5 * (τ / σ) * (d * √d + a ^ 3) = 12 / 5 * (τ / σ * (d * √d)) +
        12 / 5 * (τ / σ * a ^ 3) := by ring
    calc _ ≤ |Real.log (Real.exp c / Z * p x) - Real.log G'| + |Real.log G' - Real.log G| +
          |Real.log (Z / Real.exp c) + a ^ 2 / 2| := abs_add_three _ _ _
      _ ≤ 112 * x0 + d * (enorm2 h * τ) + 252 / 25 * τ / σ * a ^ 3 :=
          add_le_add (add_le_add hlog1 hlog2) h18
      _ ≤ _ := by
          rw [hrhs]; rw [hεY'] at hεY; rw [e18, hx0e]; linarith only [hεY, hU, hV]
  · -- (3)
    intro ha7 D hD
    have e : ∀ s : ℝ, dot h (x + s • x) = c + s * c := fun s => by
      simp only [hc, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hfun : (fun s : ℝ => (fun y => Real.exp (dot h y) * p y / Z) (x + s • x)) =
        fun s => Real.exp (c + s * c) * p (x + s • x) / Z := funext fun s => by
      beta_reduce; rw [e s]
    have h1 : HasDerivAt (fun s : ℝ => c + s * c) (1 * c) 0 :=
      ((hasDerivAt_id' 0).mul_const c).const_add c
    have hE := ((h1.exp).mul hD).div_const Z
    have hE2 : HasDerivAt (fun s : ℝ => (fun y => Real.exp (dot h y) * p y / Z) (x + s • x))
        ((Real.exp (c + 0 * c) * (1 * c) * p (x + (0 : ℝ) • x) + Real.exp (c + 0 * c) * D) / Z) 0 := by
      rw [hfun]; exact hE
    have hDb := hderiv _ hE2
    simp only [zero_mul, add_zero, one_mul, zero_smul] at hDb
    have h2 : Real.exp c / Z * (c * p x + D) ≤ 31 / 10 * a * G' := by
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hDb)
      ring
    have hG'le : G' ≤ 25 / 18 * (Real.exp c / Z * p x) := by linarith only [hP'lo]
    have h3 : Real.exp c / Z * (c * p x + D) ≤ 31 / 10 * a * (25 / 18 * (Real.exp c / Z * p x)) :=
      h2.trans (mul_le_mul_of_nonneg_left hG'le (by positivity))
    have h4 : c * p x + D ≤ 5 * a * p x := by
      have : Real.exp c / Z * (c * p x + D) ≤ Real.exp c / Z * (5 * a * p x) := by
        calc Real.exp c / Z * (c * p x + D)
            ≤ 31 / 10 * a * (25 / 18 * (Real.exp c / Z * p x)) := h3
          _ = 775 / 180 * (a * (Real.exp c / Z * p x)) := by ring
          _ ≤ 5 * (a * (Real.exp c / Z * p x)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg ha0 hkpx.le)
          _ = Real.exp c / Z * (5 * a * p x) := by ring
      exact le_of_mul_le_mul_left this hk
    have hm := mul_le_mul_of_nonneg_right ht (sq_nonneg a)
    have hc' : 553 / 625 * a ^ 2 ≤ c := by linarith only [hm, hhx]
    have m2 : 7 * a ≤ a ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right ha7.le ha0
    have h6 : 5 * a - c ≤ -(a ^ 2 / 7) := by linarith only [hc', m2, sq_nonneg a]
    rw [← hq]
    have m3 := mul_le_mul_of_nonneg_right h6 hpx.le
    linarith only [m3, h4]

end Zaitsev.Z96
