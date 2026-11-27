import Zaitsev.Proofs.ClassA

/-!
# Zaitsev (1996b), §1: WP-C

I5 (Taylor along segments), Lemma 1.1 (8), (9), (12), (13), Lemma 1.3 and Remark 1.1,
for laws in `A_d(τ)` with **general** covariance, stated through quadratic forms only
(`covQuad`, its polarization `ClassC_covBil`, the Gaussian mass `ClassC_gaussMass` and the
Rayleigh minimum `ClassC_lamMin`); no determinants or square roots of matrices.

Helper lemmas are prefixed `ClassC_`.  See `ClassC_notes.md` for statement changes.
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric

noncomputable section

namespace Zaitsev.Z96

/-! ## Definitions -/

/-- `⟨D u, v⟩` by polarization of the covariance quadratic form. -/
def ClassC_covBil {d : ℕ} (F : Measure (Vec d)) (u v : Vec d) : ℝ :=
  (covQuad F (u + v) - covQuad F (u - v)) / 4

/-- the Gaussian mass `∫ exp(-Q t / 2) dt`; for `Q = ⟨D·,·⟩` this is `(2π)^d G_d(D)`,
i.e. `(2π)^{d/2} (det D)^{-1/2}`. -/
def ClassC_gaussMass {d : ℕ} (Q : Vec d → ℝ) : ℝ := ∫ t, Real.exp (-Q t / 2)

/-! ## Elementary facts -/

theorem ClassC_ofReal_sub {d : ℕ} (a b : Vec d) : ofReal (a - b) = ofReal a - ofReal b := by
  funext i; simp [ofReal]

theorem ClassC_ofReal_smul {d : ℕ} (t : ℝ) (a : Vec d) : ofReal (t • a) = (t : ℂ) • ofReal a := by
  funext i; simp [ofReal]

theorem ClassC_covQuad_smul {d : ℕ} (F : Measure (Vec d)) (t : ℝ) (u : Vec d) :
    covQuad F (t • u) = t ^ 2 * covQuad F u := by
  unfold covQuad
  simp_rw [Proved.ClassA_dot_smul, integral_const_mul, ← mul_sub, mul_pow]
  rw [integral_const_mul]

theorem ClassC_covQuad_zero {d : ℕ} (F : Measure (Vec d)) : covQuad F 0 = 0 := by
  simpa using ClassC_covQuad_smul F 0 0

theorem ClassC_covBil_self {d : ℕ} (F : Measure (Vec d)) (u : Vec d) :
    ClassC_covBil F u u = covQuad F u := by
  unfold ClassC_covBil
  rw [sub_self, ClassC_covQuad_zero, ← two_smul ℝ u, ClassC_covQuad_smul]
  ring

/-! ### Bilinear maps -/

section Bil

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem ClassC_bil_add_left (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ)
    (a a' b : E) : T ![a + a', b] = T ![a, b] + T ![a', b] := by
  have := T.map_update_add ![a, b] 0 a a'
  have e : ∀ y : E, Function.update ![a, b] 0 y = ![y, b] := by
    intro y; funext j; fin_cases j <;> simp
  rwa [e, e, e] at this

theorem ClassC_bil_add_right (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ)
    (a b b' : E) : T ![a, b + b'] = T ![a, b] + T ![a, b'] := by
  have := T.map_update_add ![a, b] 1 b b'
  have e : ∀ y : E, Function.update ![a, b] 1 y = ![a, y] := by
    intro y; funext j; fin_cases j <;> simp
  rwa [e, e, e] at this

theorem ClassC_bil_smul_left (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ)
    (c : ℂ) (a b : E) : T ![c • a, b] = c * T ![a, b] := by
  have := T.map_update_smul ![a, b] 0 c a
  have e : ∀ y : E, Function.update ![a, b] 0 y = ![y, b] := by
    intro y; funext j; fin_cases j <;> simp
  rwa [e, e, smul_eq_mul] at this

theorem ClassC_bil_smul_right (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ)
    (c : ℂ) (a b : E) : T ![a, c • b] = c * T ![a, b] := by
  have := T.map_update_smul ![a, b] 1 c b
  have e : ∀ y : E, Function.update ![a, b] 1 y = ![a, y] := by
    intro y; funext j; fin_cases j <;> simp
  rwa [e, e, smul_eq_mul] at this

theorem ClassC_bil_sub_left (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ)
    (a a' b : E) : T ![a - a', b] = T ![a, b] - T ![a', b] := by
  have := ClassC_bil_add_left T (a - a') a' b
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem ClassC_bil_sub_right (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ)
    (a b b' : E) : T ![a, b - b'] = T ![a, b] - T ![a, b'] := by
  have := ClassC_bil_add_right T a (b - b') b'
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem ClassC_bil_polar (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ)
    (hs : ∀ a b, T ![a, b] = T ![b, a]) (a b : E) :
    4 * T ![a, b] = T ![a + b, a + b] - T ![a - b, a - b] := by
  simp only [ClassC_bil_add_left, ClassC_bil_add_right, ClassC_bil_sub_left,
    ClassC_bil_sub_right, hs b a]
  ring

theorem ClassC_bil_par (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ) (a b : E) :
    T ![a + b, a + b] + T ![a - b, a - b] = 2 * T ![a, a] + 2 * T ![b, b] := by
  simp only [ClassC_bil_add_left, ClassC_bil_add_right, ClassC_bil_sub_left,
    ClassC_bil_sub_right]
  ring

end Bil

theorem ClassC_T2_symm {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {z : Fin d → ℂ} (h : AnalyticAt ℂ φ z)
    (a b : Fin d → ℂ) : iteratedFDeriv ℂ 2 φ z ![a, b] = iteratedFDeriv ℂ 2 φ z ![b, a] := by
  rw [← h.contDiffAt.iteratedFDeriv_comp_perm ![b, a] (Equiv.swap 0 1)]
  congr 1; funext j; fin_cases j <;> rfl

/-- `∇²φ(h)[u,v] = ⟨D(h)u, v⟩` for real `h` in the ball. -/
theorem ClassC_T2_real {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (h u v : Vec d) (hh : enorm2 h * τ < 1) :
    iteratedFDeriv ℂ 2 φ (ofReal h) ![ofReal u, ofReal v] =
      ((ClassC_covBil (conj F h) u v : ℝ) : ℂ) := by
  have han : AnalyticAt ℂ φ (ofReal h) := hL.1 _ (by
    show cnorm2 (ofReal h) * τ < 1; rwa [Proved.ClassA_cnorm2_ofReal])
  have hp := ClassC_bil_polar (iteratedFDeriv ℂ 2 φ (ofReal h)) (ClassC_T2_symm han)
    (ofReal u) (ofReal v)
  rw [← Proved.ClassA_ofReal_add, ← ClassC_ofReal_sub, (Proved.ClassA_d12 hL h _ hh).2,
    (Proved.ClassA_d12 hL h _ hh).2] at hp
  unfold ClassC_covBil
  push_cast
  linear_combination hp / 4

theorem ClassC_T2_zero {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (u v : Vec d) :
    iteratedFDeriv ℂ 2 φ 0 ![ofReal u, ofReal v] = ((ClassC_covBil F u v : ℝ) : ℂ) := by
  have := ClassC_T2_real hL 0 u v (by simp [enorm2])
  rwa [Proved.ClassA_ofReal_zero, Proved.ClassA_conj_zero] at this

/-- parallelogram law for `covQuad`. -/
theorem ClassC_covQuad_par {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (u v : Vec d) :
    covQuad F (u + v) + covQuad F (u - v) = 2 * covQuad F u + 2 * covQuad F v := by
  have := ClassC_bil_par (iteratedFDeriv ℂ 2 φ 0) (ofReal u) (ofReal v)
  rw [← Proved.ClassA_ofReal_add, ← ClassC_ofReal_sub, Proved.ClassA_d2_zero hL,
    Proved.ClassA_d2_zero hL, Proved.ClassA_d2_zero hL, Proved.ClassA_d2_zero hL] at this
  exact_mod_cast this

/-- `covQuad (conj F h)` is a continuous quadratic form (for `‖h‖τ < 1`). -/
theorem ClassC_covQuad_cont {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (h : Vec d) (hh : enorm2 h * τ < 1) :
    Continuous (covQuad (conj F h)) := by
  have e : covQuad (conj F h) =
      fun t => (iteratedFDeriv ℂ 2 φ (ofReal h) ![ofReal t, ofReal t]).re := by
    funext t; rw [(Proved.ClassA_d12 hL h t hh).2, Complex.ofReal_re]
  rw [e]
  have hc : Continuous (fun t : Vec d => ofReal t) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  refine Complex.continuous_re.comp ((iteratedFDeriv ℂ 2 φ (ofReal h)).cont.comp ?_)
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact hc
  · exact hc

theorem ClassC_covQuad_cont0 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) : Continuous (covQuad F) := by
  have := ClassC_covQuad_cont hL 0 (by simp [enorm2])
  rwa [Proved.ClassA_conj_zero] at this

/-! ## Polarization -/

theorem ClassC_amgm {x a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → x ≤ c / 2 * (s * a + b / s)) : x ≤ c * Real.sqrt a * Real.sqrt b := by
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    rw [Real.sqrt_zero, mul_zero, zero_mul]
    by_contra hx
    push Not at hx
    have hs : 0 < c * b / x + 1 := by positivity
    have h1 := h _ hs
    rw [mul_zero, zero_add] at h1
    have h2 : x * (c * b / x + 1) = c * b + x := by field_simp
    have h3 : c / 2 * (b / (c * b / x + 1)) * (c * b / x + 1) = c / 2 * b := by
      field_simp
    have h4 := mul_le_mul_of_nonneg_right h1 hs.le
    rw [h3, h2] at h4
    nlinarith [mul_nonneg hc hb]
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    rw [Real.sqrt_zero, mul_zero]
    by_contra hx
    push Not at hx
    have hs : 0 < x / (c * a + 1) := by positivity
    have h1 := h _ hs
    rw [zero_div, add_zero] at h1
    have h3 : c / 2 * (x / (c * a + 1) * a) * (c * a + 1) = c * a * x / 2 := by
      field_simp
    have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ c * a + 1)
    rw [h3] at h4
    nlinarith [mul_nonneg hc ha]
  · have sa := Real.sqrt_pos.2 ha0
    have sb := Real.sqrt_pos.2 hb0
    have h1 := h (Real.sqrt b / Real.sqrt a) (div_pos sb sa)
    have e1 : Real.sqrt b / Real.sqrt a * a = Real.sqrt a * Real.sqrt b := by
      rw [div_mul_eq_mul_div, div_eq_iff sa.ne']
      linear_combination (-Real.sqrt b) * Real.mul_self_sqrt ha
    have e2 : b / (Real.sqrt b / Real.sqrt a) = Real.sqrt a * Real.sqrt b := by
      rw [div_div_eq_mul_div, div_eq_iff sb.ne']
      linear_combination (-Real.sqrt a) * Real.mul_self_sqrt hb
    rw [e1, e2] at h1
    linarith

/-- polarization: `|B(u,u)| ≤ ε Q(u)` for a symmetric bilinear `B` gives
`|B(u,v)| ≤ ε √(Q u) √(Q v)`. -/
theorem ClassC_polar_bound {d : ℕ}
    (S : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => (Fin d → ℂ)) ℂ)
    (hs : ∀ a b, S ![a, b] = S ![b, a]) (Q : Vec d → ℝ) (hQ0 : ∀ w, 0 ≤ Q w)
    (hQs : ∀ (t : ℝ) w, Q (t • w) = t ^ 2 * Q w)
    (hQp : ∀ u v, Q (u + v) + Q (u - v) = 2 * Q u + 2 * Q v) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ w, ‖S ![ofReal w, ofReal w]‖ ≤ ε * Q w) (u v : Vec d) :
    ‖S ![ofReal u, ofReal v]‖ ≤ ε * Real.sqrt (Q u) * Real.sqrt (Q v) := by
  have step1 : ∀ a b : Vec d, ‖S ![ofReal a, ofReal b]‖ ≤ ε / 2 * (Q a + Q b) := by
    intro a b
    have hp := ClassC_bil_polar S hs (ofReal a) (ofReal b)
    rw [← Proved.ClassA_ofReal_add, ← ClassC_ofReal_sub] at hp
    have : 4 * ‖S ![ofReal a, ofReal b]‖ ≤ ε * Q (a + b) + ε * Q (a - b) := by
      calc 4 * ‖S ![ofReal a, ofReal b]‖ = ‖4 * S ![ofReal a, ofReal b]‖ := by
            rw [norm_mul]; norm_num
        _ ≤ _ := by rw [hp]; exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
    have := hQp a b
    nlinarith
  refine ClassC_amgm (hQ0 u) (hQ0 v) hε fun s hs0 => ?_
  set t := Real.sqrt s with ht
  have htp : 0 < t := Real.sqrt_pos.2 hs0
  have e : S ![ofReal (t • u), ofReal (t⁻¹ • v)] = S ![ofReal u, ofReal v] := by
    rw [ClassC_ofReal_smul, ClassC_ofReal_smul, ClassC_bil_smul_left, ClassC_bil_smul_right,
      ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ htp.ne', Complex.ofReal_one, one_mul]
  have h1 := step1 (t • u) (t⁻¹ • v)
  rw [e, hQs, hQs, Real.sq_sqrt hs0.le, inv_pow, Real.sq_sqrt hs0.le] at h1
  rwa [div_eq_mul_inv (Q v) s, mul_comm (Q v)]

/-! ## Lemma 1.1 (8) -/

/-- **Lemma 1.1 (8)**, derivative form: `|∇²φ(h)[u,v] − ∇²φ(0)[u,v]| ≤ ‖h‖τ √⟨Du,u⟩ √⟨Dv,v⟩`. -/
theorem lemma_1_1_8_deriv {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (h : Vec d) (hh : enorm2 h * τ < 1)
    (u v : Vec d) :
    ‖iteratedFDeriv ℂ 2 φ (ofReal h) ![ofReal u, ofReal v] -
        iteratedFDeriv ℂ 2 φ 0 ![ofReal u, ofReal v]‖ ≤
      enorm2 h * τ * Real.sqrt (covQuad F u) * Real.sqrt (covQuad F v) := by
  have := hF.2.1
  have h24 := Proved.ClassA_eq_2_4 hF h hh
  have han : AnalyticAt ℂ φ (ofReal h) := hL.1 _ (by
    show cnorm2 (ofReal h) * τ < 1; rwa [Proved.ClassA_cnorm2_ofReal])
  have han0 : AnalyticAt ℂ φ 0 := hL.1 0 (Proved.ClassA_zero_mem τ)
  set S := iteratedFDeriv ℂ 2 φ (ofReal h) - iteratedFDeriv ℂ 2 φ 0 with hS
  have hSa : ∀ m, S m = iteratedFDeriv ℂ 2 φ (ofReal h) m - iteratedFDeriv ℂ 2 φ 0 m :=
    fun m => rfl
  have key := ClassC_polar_bound S (fun a b => by rw [hSa, hSa, ClassC_T2_symm han,
      ClassC_T2_symm han0]) (covQuad F) (Proved.ClassA_covQuad_nonneg F)
    (ClassC_covQuad_smul F) (ClassC_covQuad_par hL)
    (mul_nonneg (Proved.ClassA_enorm2_nonneg h) hF.1)
    (fun w => by
      rw [hSa, (Proved.ClassA_d12 hL h w hh).2, Proved.ClassA_d2_zero hL, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      linarith [h24 w]) u v
  rwa [hSa] at key

/-- **Lemma 1.1 (8)**: `⟨D(h)u,v⟩ = ⟨Du,v⟩ + θ‖h‖τ⟨Du,u⟩^{1/2}⟨Dv,v⟩^{1/2}`. -/
theorem lemma_1_1_8 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (h : Vec d)
    (hh : enorm2 h * τ < 1) (u v : Vec d) :
    |ClassC_covBil (conj F h) u v - ClassC_covBil F u v| ≤
      enorm2 h * τ * Real.sqrt (covQuad F u) * Real.sqrt (covQuad F v) := by
  have := hF.2.1
  obtain ⟨φ, hL, -⟩ := hF.2.2
  have := lemma_1_1_8_deriv hF hL h hh u v
  rwa [ClassC_T2_real hL h u v hh, ClassC_T2_zero hL, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at this

/-! ## I5: Taylor formulas along segments -/

/-- derivative along a complex line. -/
theorem ClassC_cline_deriv {d : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (z₀ w : Fin d → ℂ) (n : ℕ) (ms : Fin n → (Fin d → ℂ)) {ζ : ℂ}
    (hζ : z₀ + ζ • w ∈ U) :
    HasDerivAt (fun ξ : ℂ => iteratedFDeriv ℂ n φ (z₀ + ξ • w) ms)
      (iteratedFDeriv ℂ (n + 1) φ (z₀ + ζ • w) (Fin.cons w ms)) ζ := by
  have hD : DifferentiableAt ℂ (iteratedFDeriv ℂ n φ) (z₀ + ζ • w) :=
    ((han.iteratedFDeriv n) _ hζ).differentiableAt
  have hγ : HasDerivAt (fun ξ : ℂ => z₀ + ξ • w) w ζ := by
    simpa using ((hasDerivAt_id ζ).smul_const w).const_add z₀
  have h1 := hD.hasFDerivAt.comp_hasDerivAt ζ hγ
  have h2 := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) ℂ
    ms).hasFDerivAt.comp_hasDerivAt ζ h1
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  exact h2

/-- **I5**, first-order bound. -/
theorem ClassC_seg_bound1 {d : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (z₀ w : Fin d → ℂ) (n : ℕ) (m : Fin n → (Fin d → ℂ))
    (hseg : ∀ s ∈ Set.Icc (0:ℝ) 1, z₀ + (s : ℂ) • w ∈ U) (C : ℝ)
    (hC : ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℂ (n + 1) φ (z₀ + (s : ℂ) • w) (Fin.cons w m)‖ ≤ C) :
    ‖iteratedFDeriv ℂ n φ (z₀ + w) m - iteratedFDeriv ℂ n φ z₀ m‖ ≤ C := by
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => iteratedFDeriv ℂ n φ (z₀ + (t : ℂ) • w) m) (a := 0) (b := 1) (C := C)
    (fun t ht => (Proved.ClassA_line_deriv han z₀ w n m (hseg t ht)).hasDerivWithinAt)
    (fun t ht => hC t (Set.Ico_subset_Icc_self ht)) 1 ⟨zero_le_one, le_rfl⟩
  simpa using this

/-- **I5**, second-order bound. -/
theorem ClassC_seg_bound2 {d : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (z₀ w : Fin d → ℂ) (n : ℕ) (m : Fin n → (Fin d → ℂ))
    (hseg : ∀ s ∈ Set.Icc (0:ℝ) 1, z₀ + (s : ℂ) • w ∈ U) (C : ℝ)
    (hC : ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℂ (n + 2) φ (z₀ + (s : ℂ) • w) (Fin.cons w (Fin.cons w m))‖ ≤ C) :
    ‖iteratedFDeriv ℂ n φ (z₀ + w) m - iteratedFDeriv ℂ n φ z₀ m -
        iteratedFDeriv ℂ (n + 1) φ z₀ (Fin.cons w m)‖ ≤ C / 2 := by
  have hd : ∀ k (mk : Fin k → (Fin d → ℂ)), ∀ s ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => iteratedFDeriv ℂ k φ (z₀ + (t : ℂ) • w) mk)
        (iteratedFDeriv ℂ (k + 1) φ (z₀ + (s : ℂ) • w) (Fin.cons w mk)) s :=
    fun k mk s hs => Proved.ClassA_line_deriv han z₀ w k mk (hseg s hs)
  set g : ℝ → ℂ := fun t => iteratedFDeriv ℂ n φ (z₀ + (t : ℂ) • w) m +
    ((1 - t : ℝ) : ℂ) * iteratedFDeriv ℂ (n + 1) φ (z₀ + (t : ℂ) • w) (Fin.cons w m) -
    iteratedFDeriv ℂ n φ z₀ m - iteratedFDeriv ℂ (n + 1) φ z₀ (Fin.cons w m) with hg
  have hgd : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt g (((1 - s : ℝ) : ℂ) *
      iteratedFDeriv ℂ (n + 2) φ (z₀ + (s : ℂ) • w) (Fin.cons w (Fin.cons w m))) s := by
    intro s hs
    have l : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) s := by
      have := ((hasDerivAt_id s).const_sub 1).ofReal_comp
      simpa using this
    refine ((((hd n m s hs).add (l.mul (hd (n + 1) (Fin.cons w m) s hs))).sub_const
      _).sub_const _).congr_deriv ?_
    push_cast; ring
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := g)
    (B := fun s => C * (s - s ^ 2 / 2)) (B' := fun s => C * (1 - s))
    (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hgd s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [hg])
    (fun s => by
      have := (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).const_mul C)
      convert this using 1; simp; ring)
    (fun s hs => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      have hC0 := hC s (Set.Ico_subset_Icc_self hs)
      have : 0 ≤ 1 - s := by linarith [hs.2]
      nlinarith [norm_nonneg (iteratedFDeriv ℂ (n + 2) φ (z₀ + (s : ℂ) • w)
        (Fin.cons w (Fin.cons w m)))])
    (x := 1) ⟨zero_le_one, le_rfl⟩
  have e : g 1 = iteratedFDeriv ℂ n φ (z₀ + w) m - iteratedFDeriv ℂ n φ z₀ m -
      iteratedFDeriv ℂ (n + 1) φ z₀ (Fin.cons w m) := by simp [hg]
  rw [e] at this
  linarith

/-- a real Taylor bound: `‖f 1 − f 0 − f' 0‖ ≤ K/2` when `‖f' s − f' 0‖ ≤ K s`. -/
theorem ClassC_taylor1 {f f1 : ℝ → ℂ} {K : ℝ}
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f1 s) s)
    (hb : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖f1 s - f1 0‖ ≤ K * s) :
    ‖f 1 - f 0 - f1 0‖ ≤ K / 2 := by
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun s => f s - f 0 - (s : ℂ) * f1 0) (f' := fun s => f1 s - f1 0)
    (B := fun s => K * s ^ 2 / 2) (B' := fun s => K * s)
    (fun s hs => ((hf s hs).continuousAt.sub continuousAt_const).sub
      ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const) |>.continuousWithinAt)
    (fun s hs => by
      have h1 := hf s (Set.Ico_subset_Icc_self hs)
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * f1 0) (f1 0) s := by
        simpa using (hasDerivAt_id s).ofReal_comp.mul_const (f1 0)
      exact ((h1.sub_const (f 0)).sub h2).hasDerivWithinAt)
    (by simp)
    (fun s => by
      convert ((hasDerivAt_pow 2 s).const_mul K).div_const 2 using 1
      norm_num; ring)
    (fun s hs => hb s (Set.Ico_subset_Icc_self hs)) (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa using this

/-! ## Lemma 1.1 (9) -/

/-- **Lemma 1.1 (9)**: `E⟨ξ̄(h),u⟩ = ⟨Dh,u⟩ + ½θ‖h‖τ⟨Du,u⟩^{1/2}⟨Dh,h⟩^{1/2}` (`E ξ = 0`). -/
theorem lemma_1_1_9 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (hm : HasMeanZero F) (h : Vec d) (hh : enorm2 h * τ < 1) (u : Vec d) :
    |∫ x, dot u x ∂(conj F h) - ClassC_covBil F h u| ≤
      enorm2 h * τ / 2 * Real.sqrt (covQuad F u) * Real.sqrt (covQuad F h) := by
  have := hF.2.1
  obtain ⟨φ, hL, -⟩ := hF.2.2
  have hτ := hF.1
  have e : ∀ s : ℝ, (s : ℂ) • ofReal h = ofReal (s • h) := fun s => (ClassC_ofReal_smul s h).symm
  have hw : cnorm2 (ofReal h) * τ < 1 := by rwa [Proved.ClassA_cnorm2_ofReal]
  have hsh : ∀ s ∈ Set.Icc (0:ℝ) 1, enorm2 (s • h) * τ < 1 := by
    intro s hs
    have := Proved.ClassA_seg_mem hw hs
    rwa [e, Proved.ClassA_cnorm2_ofReal] at this
  have key := ClassC_taylor1
    (f := fun s : ℝ => iteratedFDeriv ℂ 1 φ ((s : ℂ) • ofReal h) ![ofReal u])
    (f1 := fun s : ℝ => iteratedFDeriv ℂ 2 φ ((s : ℂ) • ofReal h) ![ofReal h, ofReal u])
    (K := enorm2 h * τ * Real.sqrt (covQuad F h) * Real.sqrt (covQuad F u))
    (fun s hs => Proved.ClassA_line_deriv0 hL.1 (ofReal h) 1 ![ofReal u]
      (Proved.ClassA_seg_mem hw hs))
    (fun s hs => by
      have := lemma_1_1_8_deriv hF hL (s • h) (hsh s hs) h u
      rw [Proved.ClassA_enorm2_smul, abs_of_nonneg hs.1] at this
      simp only [Complex.ofReal_zero, zero_smul, e]
      refine this.trans (le_of_eq ?_); ring)
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul] at key
  rw [(Proved.ClassA_d12 hL h u hh).1, Proved.ClassA_d1_zero hL hm u, ClassC_T2_zero hL,
    sub_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  refine key.trans (le_of_eq ?_); ring

/-! ## Lemma 1.1 (12): Gaussian masses -/

theorem ClassC_exp_neg_two_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    Real.exp (-ε) ≤ Real.sqrt (1 - ε) := by
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0:ℝ) ≤ 2 * ε)
  have hk : 1 ≤ (1 - ε) * Real.exp (2 * ε) := by
    have : 1 ≤ (1 - ε) * (1 + 2 * ε + (2 * ε) ^ 2 / 2) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hq (by linarith))
  rw [← Real.sqrt_sq (Real.exp_pos (-ε)).le]
  refine Real.sqrt_le_sqrt ?_
  rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ) * -ε = -(2 * ε) by push_cast; ring, Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

theorem ClassC_sqrt_le_exp {ε : ℝ} (_h0 : 0 ≤ ε) : Real.sqrt (1 + ε) ≤ Real.exp (ε / 2) := by
  rw [← Real.sqrt_sq (Real.exp_pos (ε / 2)).le]
  refine Real.sqrt_le_sqrt ?_
  rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ) * (ε / 2) = ε by push_cast; ring]
  linarith [Real.add_one_le_exp ε]

/-- scaling comparison of Gaussian masses of comparable quadratic forms. -/
theorem ClassC_gaussMass_cmp {d : ℕ} (Q Q' : Vec d → ℝ) (hQs : ∀ (c : ℝ) t, Q (c • t) = c ^ 2 * Q t)
    (hQc : Continuous Q) (hQ'c : Continuous Q') {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : ∀ t, (1 - ε) * Q t ≤ Q' t) (hhi : ∀ t, Q' t ≤ (1 + ε) * Q t) :
    Real.sqrt (1 - ε) ^ d * ClassC_gaussMass Q' ≤ ClassC_gaussMass Q ∧
    ClassC_gaussMass Q ≤ Real.sqrt (1 + ε) ^ d * ClassC_gaussMass Q' := by
  set f : Vec d → ℝ := fun t => Real.exp (-Q t / 2) with hf
  set f' : Vec d → ℝ := fun t => Real.exp (-Q' t / 2) with hf'
  set a := Real.sqrt (1 + ε) with ha
  set b := Real.sqrt (1 - ε) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have fa : ∀ t, f (a • t) ≤ f' t := by
    intro t
    simp only [hf, hf', hQs, ha, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 + ε)]
    exact Real.exp_le_exp.2 (by linarith [hhi t])
  have fb : ∀ t, f' t ≤ f (b • t) := by
    intro t
    simp only [hf, hf', hQs, hb, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - ε)]
    exact Real.exp_le_exp.2 (by linarith [hlo t])
  have hfin : Module.finrank ℝ (Vec d) = d := Module.finrank_fin_fun ℝ
  have sc : ∀ c : ℝ, 0 < c → ∫ t, f (c • t) = (c ^ d)⁻¹ * ∫ t, f t := by
    intro c hc
    rw [Measure.integral_comp_smul, hfin, abs_of_pos (by positivity), smul_eq_mul]
  have mf' : AEStronglyMeasurable f' volume :=
    (Real.continuous_exp.comp ((hQ'c.neg).div_const 2)).aestronglyMeasurable
  have mfa : ∀ c : ℝ, AEStronglyMeasurable (fun t => f (c • t)) volume := fun c =>
    (Real.continuous_exp.comp (((hQc.comp (continuous_const_smul c)).neg).div_const 2)
      ).aestronglyMeasurable
  have pos : ∀ t, 0 ≤ f t := fun t => (Real.exp_pos _).le
  have pos' : ∀ t, 0 ≤ f' t := fun t => (Real.exp_pos _).le
  unfold ClassC_gaussMass
  change b ^ d * ∫ t, f' t ≤ ∫ t, f t ∧ ∫ t, f t ≤ a ^ d * ∫ t, f' t
  by_cases hi : Integrable f
  · have ia := hi.comp_smul ha0.ne'
    have ib := hi.comp_smul hb0.ne'
    have i' : Integrable f' := ib.mono' mf' (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pos' t)]; exact fb t)
    have l1 := integral_mono ia i' fa
    have l2 := integral_mono i' ib fb
    rw [sc a ha0] at l1
    rw [sc b hb0] at l2
    have pa : 0 < a ^ d := pow_pos ha0 d
    have pb : 0 < b ^ d := pow_pos hb0 d
    constructor
    · have := mul_le_mul_of_nonneg_left l2 pb.le
      rwa [← mul_assoc, mul_inv_cancel₀ pb.ne', one_mul] at this
    · have := mul_le_mul_of_nonneg_left l1 pa.le
      rwa [← mul_assoc, mul_inv_cancel₀ pa.ne', one_mul] at this
  · have ia : ¬ Integrable (fun t => f (a • t)) := by
      intro h'
      exact hi ((integrable_comp_smul_iff volume f ha0.ne').1 h')
    have i' : ¬ Integrable f' := by
      intro h'
      exact ia (h'.mono' (mfa a) (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pos _)]; exact fa t))
    rw [integral_undef hi, integral_undef i']
    exact ⟨by simp, by simp⟩

theorem ClassC_gaussMass_nonneg {d : ℕ} (Q : Vec d → ℝ) : 0 ≤ ClassC_gaussMass Q :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- **Lemma 1.1 (12)**, sharp form, valid for `‖h‖τ < 1`:
`(1−ε)^{d/2} G(D(h)) ≤ G(D) ≤ (1+ε)^{d/2} G(D(h))` with `ε = ‖h‖τ` (`G` = Gaussian mass,
i.e. `(det ·)^{-1/2}` up to `(2π)^{d/2}`). -/
theorem lemma_1_1_12_sharp {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (h : Vec d) (hh : enorm2 h * τ < 1) :
    Real.sqrt (1 - enorm2 h * τ) ^ d * ClassC_gaussMass (covQuad (conj F h)) ≤
        ClassC_gaussMass (covQuad F) ∧
      ClassC_gaussMass (covQuad F) ≤
        Real.sqrt (1 + enorm2 h * τ) ^ d * ClassC_gaussMass (covQuad (conj F h)) := by
  have := hF.2.1
  obtain ⟨φ, hL, -⟩ := hF.2.2
  have h24 := Proved.ClassA_eq_2_4 hF h hh
  refine ClassC_gaussMass_cmp _ _ (ClassC_covQuad_smul F) (ClassC_covQuad_cont0 hL)
    (ClassC_covQuad_cont hL h hh) (mul_nonneg (Proved.ClassA_enorm2_nonneg h) hF.1) hh
    (fun t => ?_) (fun t => ?_)
  · have := h24 t; have := neg_abs_le (covQuad (conj F h) t - covQuad F t)
    nlinarith
  · have := h24 t; have := le_abs_self (covQuad (conj F h) t - covQuad F t)
    nlinarith

/-- **Lemma 1.1 (12)** (`(det D(h))^{1/2} = (det D)^{1/2} e^{cθd‖h‖τ}`), restated for
`‖h‖τ ≤ 1/2` (G2) through Gaussian masses: `e^{-dε/2} G(D) ≤ G(D(h)) ≤ e^{dε} G(D)`. -/
theorem lemma_1_1_12 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (h : Vec d) (hh : enorm2 h * τ ≤ 1 / 2) :
    Real.exp (-(d * (enorm2 h * τ)) / 2) * ClassC_gaussMass (covQuad F) ≤
        ClassC_gaussMass (covQuad (conj F h)) ∧
      ClassC_gaussMass (covQuad (conj F h)) ≤
        Real.exp (d * (enorm2 h * τ)) * ClassC_gaussMass (covQuad F) := by
  set ε := enorm2 h * τ with hε
  have hε0 : 0 ≤ ε := mul_nonneg (Proved.ClassA_enorm2_nonneg h) hF.1
  obtain ⟨l, u⟩ := lemma_1_1_12_sharp hF h (by linarith)
  rw [← hε] at l u
  have G0 := ClassC_gaussMass_nonneg (covQuad F)
  have G1 := ClassC_gaussMass_nonneg (covQuad (conj F h))
  have eb : Real.exp (-ε) ^ d ≤ Real.sqrt (1 - ε) ^ d :=
    pow_le_pow_left₀ (Real.exp_pos _).le (ClassC_exp_neg_two_le hε0 hh) d
  have ea : Real.sqrt (1 + ε) ^ d ≤ Real.exp (ε / 2) ^ d :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (ClassC_sqrt_le_exp hε0) d
  rw [← Real.exp_nat_mul] at eb ea
  constructor
  · have h1 : ClassC_gaussMass (covQuad F) ≤
        Real.exp (d * (ε / 2)) * ClassC_gaussMass (covQuad (conj F h)) :=
      u.trans (mul_le_mul_of_nonneg_right ea G1)
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(d * ε) / 2)).le
    rwa [← mul_assoc (Real.exp _), ← Real.exp_add, show -(↑d * ε) / 2 + ↑d * (ε / 2) = 0 by ring,
      Real.exp_zero, one_mul] at this
  · have h1 : Real.exp (d * -ε) * ClassC_gaussMass (covQuad (conj F h)) ≤
        ClassC_gaussMass (covQuad F) := (mul_le_mul_of_nonneg_right eb G1).trans l
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (d * ε)).le
    rwa [← mul_assoc (Real.exp _), ← Real.exp_add, show ↑d * ε + ↑d * -ε = 0 by ring,
      Real.exp_zero, one_mul] at this

/-! ## Lemma 1.1 (13): minimal eigenvalue -/

/-- pointwise form of (13): `σ²‖v‖² ≤ ⟨Dv,v⟩` for all `v` implies
`(1 − ‖h‖τ) σ²‖v‖² ≤ ⟨D(h)v,v⟩`. -/
theorem lemma_1_1_13_pt {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (h : Vec d) (hh : enorm2 h * τ < 1) {σ2 : ℝ} (hσ : ∀ v, σ2 * enorm2 v ^ 2 ≤ covQuad F v)
    (v : Vec d) : (1 - enorm2 h * τ) * (σ2 * enorm2 v ^ 2) ≤ covQuad (conj F h) v := by
  have h1 := Proved.ClassA_eq_2_4 hF h hh v
  have h2 := neg_abs_le (covQuad (conj F h) v - covQuad F v)
  have h3 := hσ v
  have : 0 ≤ 1 - enorm2 h * τ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 this]

/-! ## Lemma 1.3 -/

/-- the third-derivative bound (1.3) holds for **every** analytic logarithm on the ball. -/
theorem ClassC_bound3 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) {z : Fin d → ℂ} (hz : cnorm2 z * τ < 1)
    (u v : Vec d) :
    ‖iteratedFDeriv ℂ 3 φ z ![ofReal u, ofReal v, ofReal v]‖ ≤ enorm2 u * τ * covQuad F v := by
  obtain ⟨-, -, ψ, hLψ, hb⟩ := hF
  have hev : φ =ᶠ[𝓝 z] ψ :=
    Filter.eventually_of_mem ((Proved.ClassA_ball_open τ).mem_nhds hz)
      (fun y hy => Proved.ClassA_logL_unique hL hLψ hy)
  rw [(hev.iteratedFDeriv ℂ 3).eq_of_nhds]
  exact hb z hz u v

theorem ClassC_cauchy_real {x a b M : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (h : ∀ R : ℝ, 0 < R → R * b < a → x * R ≤ M) : x * a ≤ b * M := by
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    rw [zero_mul]
    by_contra hc
    push Not at hc
    have hx0 : 0 < x := by
      rcases hx.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hc; exact absurd hc (lt_irrefl 0)
      · exact h0
    have := h ((M + 1) / x) (by positivity) (by rw [mul_zero]; exact ha)
    rw [mul_div_cancel₀ _ hx0.ne'] at this
    linarith
  · by_contra hc
    push Not at hc
    -- choose `R = t a / b` with `t < 1` close to `1`
    have hx0 : 0 < x := by
      by_contra h0
      push Not at h0
      have : x = 0 := le_antisymm h0 hx
      rw [this, zero_mul] at hc
      nlinarith [mul_nonneg hb hM]
    set t := (1 + b * M / (x * a)) / 2 with ht
    have hq : b * M / (x * a) < 1 := by rw [div_lt_one (by positivity)]; exact hc
    have hq0 : 0 ≤ b * M / (x * a) := by positivity
    have ht1 : t < 1 := by rw [ht]; linarith
    have ht0 : 0 < t := by rw [ht]; linarith
    have := h (t * a / b) (by positivity) (by
      rw [div_mul_cancel₀ _ hb0.ne']; nlinarith)
    have e : x * (t * a / b) = t * (x * a) / b := by ring
    rw [e, div_le_iff₀ hb0] at this
    have : b * M / (x * a) < t := by rw [ht]; linarith
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith

/-- **Lemma 1.3**, general form: for `‖z‖τ < 1`, real `u, v` and complex `w`,
`|d_w d_u d_v² φ(z)| (1 − ‖z‖τ) ≤ ‖w‖τ ‖u‖τ ⟨Dv,v⟩`. -/
theorem lemma_1_3_gen {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) {z : Fin d → ℂ} (hz : cnorm2 z * τ < 1)
    (w : Fin d → ℂ) (u v : Vec d) :
    ‖iteratedFDeriv ℂ 4 φ z ![w, ofReal u, ofReal v, ofReal v]‖ * (1 - cnorm2 z * τ) ≤
      cnorm2 w * τ * (enorm2 u * τ * covQuad F v) := by
  have hτ := hF.1
  set M := enorm2 u * τ * covQuad F v with hMdef
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (Proved.ClassA_enorm2_nonneg u) hτ)
    (Proved.ClassA_covQuad_nonneg F v)
  refine ClassC_cauchy_real (norm_nonneg _) (by linarith)
    (mul_nonneg (Proved.ClassA_cnorm2_nonneg w) hτ) hM fun R hR hRb => ?_
  set f : ℂ → ℂ := fun ξ => iteratedFDeriv ℂ 3 φ (z + ξ • w) ![ofReal u, ofReal v, ofReal v]
    with hf
  have hmem : ∀ ξ : ℂ, ‖ξ‖ ≤ R → cnorm2 (z + ξ • w) * τ < 1 := by
    intro ξ hξ
    have h1 := Proved.ClassA_cnorm2_add_le z (ξ • w)
    rw [Proved.ClassA_cnorm2_smul] at h1
    have h2 : ‖ξ‖ * cnorm2 w * τ ≤ R * (cnorm2 w * τ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hξ (mul_nonneg (Proved.ClassA_cnorm2_nonneg w) hτ)
    nlinarith [mul_le_mul_of_nonneg_right h1 hτ]
  have hder : ∀ ξ : ℂ, ‖ξ‖ ≤ R → HasDerivAt f
      (iteratedFDeriv ℂ 4 φ (z + ξ • w) ![w, ofReal u, ofReal v, ofReal v]) ξ :=
    fun ξ hξ => ClassC_cline_deriv hL.1 z w 3 ![ofReal u, ofReal v, ofReal v] (hmem ξ hξ)
  have hdc : DiffContOnCl ℂ f (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball 0 hR.ne']
    intro ξ hξ
    rw [mem_closedBall, dist_zero_right] at hξ
    exact (hder ξ hξ).differentiableAt.differentiableWithinAt
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc (C := M) (fun ξ hξ => by
    rw [mem_sphere, dist_zero_right] at hξ
    exact ClassC_bound3 hF hL (hmem ξ hξ.le) u v)
  rw [(hder 0 (by simp [hR.le])).deriv, zero_smul, add_zero] at hC
  rwa [le_div_iff₀ hR] at hC

/-- **Lemma 1.3**: `|d_w d_u d_v² φ(z)| ≤ 2‖w‖τ‖u‖τ⟨Dv,v⟩` for `‖z‖τ < 1/2`
(complex `z, w`; real `u, v`). -/
theorem lemma_1_3 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) {z : Fin d → ℂ} (hz : cnorm2 z * τ < 1 / 2)
    (w : Fin d → ℂ) (u v : Vec d) :
    ‖iteratedFDeriv ℂ 4 φ z ![w, ofReal u, ofReal v, ofReal v]‖ ≤
      2 * (cnorm2 w * τ) * (enorm2 u * τ) * covQuad F v := by
  have hτ := hF.1
  have g := lemma_1_3_gen hF hL (by linarith : cnorm2 z * τ < 1) w u v
  have hM : 0 ≤ cnorm2 w * τ * (enorm2 u * τ * covQuad F v) :=
    mul_nonneg (mul_nonneg (Proved.ClassA_cnorm2_nonneg w) hτ)
      (mul_nonneg (mul_nonneg (Proved.ClassA_enorm2_nonneg u) hτ)
        (Proved.ClassA_covQuad_nonneg F v))
  have hn := norm_nonneg (iteratedFDeriv ℂ 4 φ z ![w, ofReal u, ofReal v, ofReal v])
  nlinarith

/-- **Lemma 1.3**, real direction `w`. -/
theorem lemma_1_3_real {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) {z : Fin d → ℂ} (hz : cnorm2 z * τ < 1 / 2)
    (w u v : Vec d) :
    ‖iteratedFDeriv ℂ 4 φ z ![ofReal w, ofReal u, ofReal v, ofReal v]‖ ≤
      2 * (enorm2 w * τ) * (enorm2 u * τ) * covQuad F v := by
  have := lemma_1_3 hF hL hz (ofReal w) u v
  rwa [Proved.ClassA_cnorm2_ofReal] at this

/-! ## Remark 1.1 -/

/-- **Remark 1.1**: `F̄(h₁)(h₂) = F̄(h₁ + h₂)`. -/
theorem remark_1_1 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (h₁ h₂ : Vec d)
    (hh : enorm2 h₁ * τ < 1) : conj (conj F h₁) h₂ = conj F (h₁ + h₂) := by
  obtain ⟨φ, hL, -⟩ := hF.2.2
  unfold conj
  rw [tilted_tilted (Proved.ClassA_int_exp hL h₁ hh)]
  congr 1
  funext x
  exact (Proved.ClassA_dot_add_left h₁ h₂ x).symm

end Zaitsev.Z96
