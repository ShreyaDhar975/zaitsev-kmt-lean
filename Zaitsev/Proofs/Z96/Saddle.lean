import Zaitsev.Proofs.Z96.ClassC

/-!
# Zaitsev (1996b), §1: WP-D — Lemma 1.2 (saddle point) and uniqueness

General covariance `D` through the quadratic form `covQuad F` only.  The paper's
`‖D^{-1/2}x‖²` is `Sd_dualSq F x = sup_u (2⟨u,x⟩ − ⟨Du,u⟩)`; `‖D^{1/2}h‖ = √⟨Dh,h⟩`;
`σ` is any positive number with `σ²‖u‖² ≤ ⟨Du,u⟩` (e.g. `σ² = λ_min(D)`).
Constants: `2.4 = 12/5`, `4.8 = 24/5`, `2.88 = 72/25`, `10.08 = 252/25`.
Helpers are prefixed `Sd_`.  See `Saddle_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric

noncomputable section

namespace Zaitsev.Z96

/-- `‖D^{-1/2} x‖² = sup_u (2⟨u,x⟩ − ⟨Du,u⟩)` (finite when `D` is nondegenerate). -/
def Sd_dualSq {d : ℕ} (F : Measure (Vec d)) (x : Vec d) : ℝ :=
  ⨆ u : Vec d, (2 * dot u x - covQuad F u)

theorem Sd_bdd {d : ℕ} (F : Measure (Vec d)) (x : Vec d) {σ : ℝ} (hσ : 0 < σ)
    (hσD : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F u) :
    BddAbove (Set.range fun u : Vec d => 2 * dot u x - covQuad F u) := by
  refine ⟨enorm2 x ^ 2 / σ ^ 2, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 : dot u x ≤ enorm2 u * enorm2 x := Proved.ClassA_cs u x
  have h2 := hσD u
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (σ ^ 2 * enorm2 u - enorm2 x), mul_le_mul_of_nonneg_left h1 (sq_nonneg σ),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg σ)]

theorem Sd_le_dualSq {d : ℕ} (F : Measure (Vec d)) (x : Vec d) {σ : ℝ} (hσ : 0 < σ)
    (hσD : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F u) (u : Vec d) :
    2 * dot u x - covQuad F u ≤ Sd_dualSq F x :=
  le_ciSup (Sd_bdd F x hσ hσD) u

theorem Sd_dualSq_nonneg {d : ℕ} (F : Measure (Vec d)) (x : Vec d) {σ : ℝ} (hσ : 0 < σ)
    (hσD : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F u) : 0 ≤ Sd_dualSq F x := by
  have := Sd_le_dualSq F x hσ hσD 0
  simpa [dot, ClassC_covQuad_zero] using this

/-- `⟨u,x⟩ ≤ ‖D^{-1/2}x‖ ⟨Du,u⟩^{1/2}`. -/
theorem Sd_dot_le {d : ℕ} (F : Measure (Vec d)) (x : Vec d) {σ : ℝ} (hσ : 0 < σ)
    (hσD : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F u) (u : Vec d) :
    dot u x ≤ Real.sqrt (Sd_dualSq F x) * Real.sqrt (covQuad F u) := by
  have ha : Real.sqrt (Sd_dualSq F x) ^ 2 = Sd_dualSq F x :=
    Real.sq_sqrt (Sd_dualSq_nonneg F x hσ hσD)
  have hq : Real.sqrt (covQuad F u) ^ 2 = covQuad F u :=
    Real.sq_sqrt (Proved.ClassA_covQuad_nonneg F u)
  have ha0 := Real.sqrt_nonneg (Sd_dualSq F x)
  have hq0 := Real.sqrt_nonneg (covQuad F u)
  generalize Real.sqrt (Sd_dualSq F x) = a at ha ha0 ⊢
  generalize Real.sqrt (covQuad F u) = q at hq hq0 ⊢
  rcases hq0.eq_or_lt with h0 | hpos
  · have h2 := hσD u
    rw [← hq, ← h0] at h2
    have hs2 : 0 < σ ^ 2 := pow_pos hσ 2
    have he : enorm2 u ^ 2 = 0 := le_antisymm (by
      by_contra hc; rw [not_le] at hc; nlinarith [mul_pos hs2 hc]) (sq_nonneg _)
    have : enorm2 u = 0 := (pow_eq_zero_iff two_ne_zero).1 he
    have hu := Proved.ClassA_eq_zero_of_enorm2 this
    subst hu
    simp [dot, ← h0]
  · have h := Sd_le_dualSq F x hσ hσD ((dot u x / q ^ 2) • u)
    rw [Proved.ClassA_dot_smul, ClassC_covQuad_smul, ← hq, ← ha] at h
    have e : 2 * (dot u x / q ^ 2 * dot u x) - (dot u x / q ^ 2) ^ 2 * q ^ 2 =
        dot u x ^ 2 / q ^ 2 := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)] at h
    nlinarith [mul_nonneg ha0 hq0]

/-- `Re φ(h) = log E e^{⟨h,ξ⟩}` on the real ball. -/
theorem Sd_re_phi {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (h : Vec d) (hh : enorm2 h * τ < 1) :
    (φ (ofReal h)).re = Real.log (∫ y, Real.exp (dot h y) ∂F) := by
  have hw : cnorm2 (ofReal h) * τ < 1 := by rwa [Proved.ClassA_cnorm2_ofReal]
  have hexp : Complex.exp (φ (ofReal h)) = ((∫ y, Real.exp (dot h y) ∂F : ℝ) : ℂ) := by
    rw [(hL.2.2 _ hw).2, Proved.ClassA_cLaplace_real]
  have := congrArg (fun z : ℂ => ‖z‖) hexp
  simp only [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at this
  have hZ : 0 < ∫ y, Real.exp (dot h y) ∂F := integral_exp_pos (Proved.ClassA_int_exp hL h hh)
  rw [abs_of_pos hZ] at this
  rw [← this, Real.log_exp]

theorem Sd_enorm2_add_le {d : ℕ} (a b : Vec d) : enorm2 (a + b) ≤ enorm2 a + enorm2 b := by
  rw [← Proved.ClassA_cnorm2_ofReal, ← Proved.ClassA_cnorm2_ofReal a,
    ← Proved.ClassA_cnorm2_ofReal b, Proved.ClassA_ofReal_add]
  exact Proved.ClassA_cnorm2_add_le _ _

/-- the real ball `‖h‖τ < 1` is convex. -/
theorem Sd_ball_convex {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {h₁ h₂ : Vec d}
    (h₁τ : enorm2 h₁ * τ < 1) (h₂τ : enorm2 h₂ * τ < 1) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    enorm2 (h₁ + s • (h₂ - h₁)) * τ < 1 := by
  have e : h₁ + s • (h₂ - h₁) = (1 - s) • h₁ + s • h₂ := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [e]
  have tri := Sd_enorm2_add_le ((1 - s) • h₁) (s • h₂)
  rw [Proved.ClassA_enorm2_smul, Proved.ClassA_enorm2_smul, abs_of_nonneg (by linarith [hs.2]),
    abs_of_nonneg hs.1] at tri
  have m1 : (1 - s) * (enorm2 h₁ * τ) ≤ (1 - s) * max (enorm2 h₁ * τ) (enorm2 h₂ * τ) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [hs.2])
  have m2 : s * (enorm2 h₂ * τ) ≤ s * max (enorm2 h₁ * τ) (enorm2 h₂ * τ) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1
  have hmx : max (enorm2 h₁ * τ) (enorm2 h₂ * τ) < 1 := max_lt h₁τ h₂τ
  nlinarith [mul_le_mul_of_nonneg_right tri hτ]

/-- derivative of `t ↦ Re φ(h + t u)` is `E⟨ξ̄(h + t u), u⟩`. -/
theorem Sd_hasDeriv_re {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (h u : Vec d) (s : ℝ)
    (hs : enorm2 (h + s • u) * τ < 1) :
    HasDerivAt (fun t : ℝ => (φ (ofReal (h + t • u))).re)
      (∫ y, dot u y ∂(conj F (h + s • u))) s := by
  have hmem : ofReal h + (s : ℂ) • ofReal u ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    show cnorm2 _ * τ < 1
    rwa [Proved.ClassA_ofReal_add_smul, Proved.ClassA_cnorm2_ofReal]
  have hd := Proved.ClassA_line_deriv hL.1 (ofReal h) (ofReal u) 0 ![] hmem
  simp only [iteratedFDeriv_zero_apply, Proved.ClassA_ofReal_add_smul] at hd
  have hd' := hd.congr_deriv (Proved.ClassA_d12 hL (h + s • u) u hs).1
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd'
  simpa [Function.comp_def] using this

/-- derivative of `t ↦ E⟨ξ̄(h + t u), u⟩` is `⟨D(h + t u)u, u⟩`. -/
theorem Sd_hasDeriv_mean {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (h u : Vec d) (s : ℝ)
    (hs : enorm2 (h + s • u) * τ < 1) :
    HasDerivAt (fun t : ℝ => (iteratedFDeriv ℂ 1 φ (ofReal (h + t • u)) ![ofReal u]).re)
      (covQuad (conj F (h + s • u)) u) s := by
  have hmem : ofReal h + (s : ℂ) • ofReal u ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    show cnorm2 _ * τ < 1
    rwa [Proved.ClassA_ofReal_add_smul, Proved.ClassA_cnorm2_ofReal]
  have hd := Proved.ClassA_line_deriv hL.1 (ofReal h) (ofReal u) 1 ![ofReal u] hmem
  simp only [Proved.ClassA_ofReal_add_smul] at hd
  have hd' := hd.congr_deriv (Proved.ClassA_d12 hL (h + s • u) u hs).2
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd'
  simpa [Function.comp_def] using this

/-- **Uniqueness of the saddle point** (strict monotonicity of `∇φ` on the real ball):
two points of `{‖h‖τ < 1}` with the same tilted mean coincide, if `D` is nondegenerate. -/
theorem Sd_unique {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (hD : ∀ u, u ≠ 0 → 0 < covQuad F u) {h₁ h₂ : Vec d}
    (h₁τ : enorm2 h₁ * τ < 1) (h₂τ : enorm2 h₂ * τ < 1)
    (hmean : ∀ u, ∫ y, dot u y ∂(conj F h₁) = ∫ y, dot u y ∂(conj F h₂)) : h₁ = h₂ := by
  have hF' := hF
  obtain ⟨hτ, hP, φ, hL, -⟩ := hF'
  by_contra hne
  have hw : h₂ - h₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hseg := fun s (hs : s ∈ Set.Icc (0:ℝ) 1) => Sd_ball_convex hτ h₁τ h₂τ hs
  set g : ℝ → ℝ := fun t =>
    (iteratedFDeriv ℂ 1 φ (ofReal (h₁ + t • (h₂ - h₁))) ![ofReal (h₂ - h₁)]).re with hg
  have hder : ∀ s ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt g (covQuad (conj F (h₁ + s • (h₂ - h₁))) (h₂ - h₁)) s :=
    fun s hs => Sd_hasDeriv_mean hL h₁ (h₂ - h₁) s (hseg s hs)
  have g0 : g 0 = ∫ y, dot (h₂ - h₁) y ∂(conj F h₁) := by
    simp only [hg, zero_smul, add_zero]
    rw [(Proved.ClassA_d12 hL h₁ (h₂ - h₁) h₁τ).1, Complex.ofReal_re]
  have g1 : g 1 = ∫ y, dot (h₂ - h₁) y ∂(conj F h₂) := by
    simp only [hg, one_smul, add_sub_cancel]
    rw [(Proved.ClassA_d12 hL h₂ (h₂ - h₁) h₂τ).1, Complex.ofReal_re]
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope g
    (fun s => covQuad (conj F (h₁ + s • (h₂ - h₁))) (h₂ - h₁)) zero_lt_one
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => hder s (Set.Ioo_subset_Icc_self hs))
  rw [g0, g1, hmean, sub_self, zero_div] at hcd
  have hcI := Set.Ioo_subset_Icc_self hc
  have h24 := Proved.ClassA_eq_2_4 hF _ (hseg c hcI) (h₂ - h₁)
  have hpos := hD _ hw
  have hε0 : 0 ≤ enorm2 (h₁ + c • (h₂ - h₁)) * τ :=
    mul_nonneg (Proved.ClassA_enorm2_nonneg _) hτ
  have := (abs_le.1 h24).1
  nlinarith [mul_lt_mul_of_pos_left (hseg c hcI) hpos]

/-- Existence part of Lemma 1.2: a solution of `∇φ(h) = x` in the ellipsoid
`⟨Dh,h⟩ ≤ (2.4‖D^{-1/2}x‖)²` (minimiser of `φ(h) − ⟨h,x⟩` there, shown to be interior). -/
theorem Sd_core {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (hm : HasMeanZero F)
    {σ : ℝ} (hσ : 0 < σ) (hσD : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F u) (x : Vec d)
    (hx : 24 / 5 * τ * Real.sqrt (Sd_dualSq F x) ≤ σ) :
    ∃ h : Vec d, (∀ u, ∫ y, dot u y ∂(conj F h) = dot u x) ∧
      covQuad F h ≤ (12 / 5 * Real.sqrt (Sd_dualSq F x)) ^ 2 := by
  have hF' := hF
  obtain ⟨hτ, hP, φ, hL, -⟩ := hF'
  have hdot := Sd_dot_le F x hσ hσD
  have ha0 := Real.sqrt_nonneg (Sd_dualSq F x)
  generalize Real.sqrt (Sd_dualSq F x) = a at hdot ha0 hx ⊢
  rcases ha0.eq_or_lt with ha | ha
  · subst ha
    have hx0 : x = 0 := by
      have h1 := hdot x
      rw [zero_mul] at h1
      have h2 : ∑ i, x i ^ 2 ≤ 0 := by simpa [dot, sq] using h1
      funext i
      have h3 := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
        (Finset.mem_univ i)
      have h4 : x i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      simpa using h4
    refine ⟨0, fun u => ?_, ?_⟩
    · rw [Proved.ClassA_conj_zero, Proved.ClassA_mean_dot_zero hL hm, hx0]; simp [dot]
    · rw [ClassC_covQuad_zero]; positivity
  have hR0 : 0 < 12 / 5 * a := by positivity
  have hQc := ClassC_covQuad_cont0 hL
  have hnorm : ∀ h : Vec d, σ * enorm2 h ≤ Real.sqrt (covQuad F h) := fun h =>
    (Real.le_sqrt (mul_nonneg hσ.le (Proved.ClassA_enorm2_nonneg h))
      (Proved.ClassA_covQuad_nonneg F h)).2
      (by rw [mul_pow]; exact hσD h)
  have hKR : ∀ h : Vec d, covQuad F h ≤ (12 / 5 * a) ^ 2 →
      Real.sqrt (covQuad F h) ≤ 12 / 5 * a := fun h hh => by
    rw [← Real.sqrt_sq hR0.le]; exact Real.sqrt_le_sqrt hh
  have hKτ : ∀ h : Vec d, covQuad F h ≤ (12 / 5 * a) ^ 2 → enorm2 h * τ ≤ 1 / 2 :=
    fun h hh => by
      have h1 := (hnorm h).trans (hKR h hh)
      have h2 : σ * (enorm2 h * τ) ≤ σ * (1 / 2) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hτ]
      exact le_of_mul_le_mul_left h2 hσ
  have hKc : IsCompact {h : Vec d | covQuad F h ≤ (12 / 5 * a) ^ 2} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hQc continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 12 / 5 * a / σ)).subset ?_
    intro h hh
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hi : |h i| ≤ enorm2 h := Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun j => h j ^ 2) (fun j _ => sq_nonneg (h j))
        (Finset.mem_univ i))
    rw [Real.norm_eq_abs, le_div_iff₀ hσ]
    nlinarith [(hnorm h).trans (hKR h hh), mul_le_mul_of_nonneg_right hi hσ.le]
  have hc : Continuous (fun t : Vec d => ofReal t) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hdotc : Continuous (fun h : Vec d => dot h x) := by
    unfold dot
    fun_prop
  have hψc : ContinuousOn (fun h : Vec d => (φ (ofReal h)).re - dot h x)
      {h : Vec d | covQuad F h ≤ (12 / 5 * a) ^ 2} := by
    refine ContinuousOn.sub ?_ hdotc.continuousOn
    refine Complex.continuous_re.comp_continuousOn (hL.1.continuousOn.comp hc.continuousOn ?_)
    intro h hh
    show cnorm2 (ofReal h) * τ < 1
    rw [Proved.ClassA_cnorm2_ofReal]; linarith [hKτ h hh]
  have h0K : covQuad F (0 : Vec d) ≤ (12 / 5 * a) ^ 2 := by
    rw [ClassC_covQuad_zero]; positivity
  obtain ⟨hs, hsK, hmin⟩ := hKc.exists_isMinOn ⟨0, h0K⟩ hψc
  have hψb : ∀ y : Vec d, enorm2 y * τ < 1 →
      |(φ (ofReal y)).re - covQuad F y / 2| ≤ covQuad F y / 2 * (enorm2 y * τ / 3) := by
    intro y hy
    rw [Sd_re_phi hL y hy]
    exact (Zaitsev.lemma_2_4 d τ F y hF hm hy).2.1
  have hs1 : enorm2 hs * τ < 1 := by linarith [hKτ hs hsK]
  -- the minimiser is interior (G6: the boundary bound is exactly tight)
  have hint : covQuad F hs < (12 / 5 * a) ^ 2 := by
    by_contra hcon
    have hQe : covQuad F hs = (12 / 5 * a) ^ 2 := le_antisymm hsK (not_lt.1 hcon)
    have hε := hKτ hs hsK
    have hε0 : 0 ≤ enorm2 hs * τ := mul_nonneg (Proved.ClassA_enorm2_nonneg _) hτ
    have b1 := abs_le.1 (hψb hs hs1)
    rw [hQe] at b1
    have b2 := isMinOn_iff.1 hmin 0 h0K
    have hd0 : dot (0 : Vec d) x = 0 := by simp [dot]
    simp only [Proved.ClassA_ofReal_zero, hL.2.1, Complex.zero_re, hd0] at b2
    have b3 := hdot hs
    rw [hQe, Real.sqrt_sq hR0.le] at b3
    have hhalf : covQuad F ((1 / 2 : ℝ) • hs) ≤ (12 / 5 * a) ^ 2 := by
      rw [ClassC_covQuad_smul, hQe]; nlinarith
    have b4 := isMinOn_iff.1 hmin _ hhalf
    simp only [Proved.ClassA_dot_smul] at b4
    have hτh : enorm2 ((1 / 2 : ℝ) • hs) * τ = 1 / 2 * (enorm2 hs * τ) := by
      rw [Proved.ClassA_enorm2_smul, abs_of_pos (by norm_num)]; ring
    have b5 := abs_le.1 (hψb ((1 / 2 : ℝ) • hs) (by rw [hτh]; linarith))
    rw [hτh, ClassC_covQuad_smul, hQe] at b5
    nlinarith [mul_le_mul_of_nonneg_left hε (sq_nonneg (12 / 5 * a)), mul_pos ha ha]
  have hgrad : ∀ u, ∫ y, dot u y ∂(conj F hs) = dot u x := by
    intro u
    have hev : ∀ᶠ t in 𝓝 (0:ℝ), covQuad F (hs + t • u) < (12 / 5 * a) ^ 2 := by
      have hcont : Continuous (fun t : ℝ => covQuad F (hs + t • u)) :=
        hQc.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hint)
    have hloc : IsLocalMin
        (fun t : ℝ => (φ (ofReal (hs + t • u))).re - dot (hs + t • u) x) 0 := by
      filter_upwards [hev] with t ht
      have := isMinOn_iff.1 hmin _ ht.le
      simpa using this
    have hd1 := Sd_hasDeriv_re hL hs u 0 (by simpa using hs1)
    have hd2 : HasDerivAt (fun t : ℝ => dot (hs + t • u) x) (dot u x) 0 := by
      have e : (fun t : ℝ => dot (hs + t • u) x) = fun t => dot hs x + t * dot u x := by
        funext t; rw [Proved.ClassA_dot_add_left, Proved.ClassA_dot_smul]
      rw [e]
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (dot u x)).const_add (dot hs x)
    have := hloc.hasDerivAt_eq_zero (hd1.sub hd2)
    simp only [zero_smul, add_zero] at this
    linarith
  exact ⟨hs, hgrad, hsK⟩

/-- **Lemma 1.2** (Zaitsev 1986, Lemma 3.2), general covariance, quadratic-form version.
`a = √(Sd_dualSq F x)` plays `‖D^{-1/2}x‖`; `√⟨Dh,h⟩` plays `‖D^{1/2}h‖`.
Conclusions: (14) `Eξ̄(h) = x`; (15) `‖h‖τ ≤ 1/2`; (16) `σ‖h‖ ≤ ‖D^{1/2}h‖ ≤ 2.4a`;
(17) `|⟨Dh,u⟩ − ⟨x,u⟩| ≤ 2.88 τσ⁻¹a²⟨Du,u⟩^{1/2}` for all `u`
(i.e. `‖D^{1/2}h − D^{-1/2}x‖ ≤ 2.88τσ⁻¹a²`); (18) `|log E e^{⟨h,ξ⟩−⟨h,x⟩} + a²/2| ≤ 10.08τσ⁻¹a³`. -/
theorem lemma_1_2 {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (hm : HasMeanZero F)
    {σ : ℝ} (hσ : 0 < σ) (hσD : ∀ u, σ ^ 2 * enorm2 u ^ 2 ≤ covQuad F u) (x : Vec d)
    (hx : 24 / 5 * τ * Real.sqrt (Sd_dualSq F x) ≤ σ) :
    ∃ h : Vec d,
      (∀ u, ∫ y, dot u y ∂(conj F h) = dot u x) ∧
      enorm2 h * τ ≤ 1 / 2 ∧
      σ * enorm2 h ≤ Real.sqrt (covQuad F h) ∧
      Real.sqrt (covQuad F h) ≤ 12 / 5 * Real.sqrt (Sd_dualSq F x) ∧
      (∀ u, |ClassC_covBil F h u - dot u x| ≤
        72 / 25 * τ / σ * Real.sqrt (Sd_dualSq F x) ^ 2 * Real.sqrt (covQuad F u)) ∧
      |Real.log (∫ y, Real.exp (dot h y - dot h x) ∂F) + Real.sqrt (Sd_dualSq F x) ^ 2 / 2| ≤
        252 / 25 * τ / σ * Real.sqrt (Sd_dualSq F x) ^ 3 := by
  obtain ⟨h, hmean, hQ⟩ := Sd_core hF hm hσ hσD x hx
  have hF' := hF
  obtain ⟨hτ, hP, φ, hL, -⟩ := hF'
  have hdual := Sd_le_dualSq F x hσ hσD
  have hSa : Real.sqrt (Sd_dualSq F x) ^ 2 = Sd_dualSq F x :=
    Real.sq_sqrt (Sd_dualSq_nonneg F x hσ hσD)
  have ha0 := Real.sqrt_nonneg (Sd_dualSq F x)
  generalize Real.sqrt (Sd_dualSq F x) = a at hx hQ hSa ha0 ⊢
  have hq0 := Real.sqrt_nonneg (covQuad F h)
  have hsq : Real.sqrt (covQuad F h) ≤ 12 / 5 * a := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 12 / 5 * a)]; exact Real.sqrt_le_sqrt hQ
  have hnorm : σ * enorm2 h ≤ Real.sqrt (covQuad F h) :=
    (Real.le_sqrt (mul_nonneg hσ.le (Proved.ClassA_enorm2_nonneg h))
      (Proved.ClassA_covQuad_nonneg F h)).2
      (by rw [mul_pow]; exact hσD h)
  have hε0 : 0 ≤ enorm2 h * τ := mul_nonneg (Proved.ClassA_enorm2_nonneg _) hτ
  have hεb : enorm2 h * τ ≤ 12 / 5 * (τ / σ * a) := by
    have e : 12 / 5 * (τ / σ * a) = 12 / 5 * a * τ / σ := by ring
    rw [e, le_div_iff₀ hσ]; nlinarith [mul_le_mul_of_nonneg_right (hnorm.trans hsq) hτ]
  have hk : τ / σ * a ≤ 5 / 24 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]; linarith
  have h15 : enorm2 h * τ ≤ 1 / 2 := by linarith
  have hh1 : enorm2 h * τ < 1 := by linarith
  have h17 : ∀ u, |ClassC_covBil F h u - dot u x| ≤
      72 / 25 * τ / σ * a ^ 2 * Real.sqrt (covQuad F u) := by
    intro u
    have h9 := lemma_1_1_9 hF hm h hh1 u
    rw [hmean u, abs_sub_comm] at h9
    have hu0 := Real.sqrt_nonneg (covQuad F u)
    refine h9.trans ?_
    have e1 : enorm2 h * τ / 2 * Real.sqrt (covQuad F u) ≤
        12 / 5 * (τ / σ * a) / 2 * Real.sqrt (covQuad F u) :=
      mul_le_mul_of_nonneg_right (by linarith) hu0
    have e2 := mul_le_mul_of_nonneg_right e1 hq0
    have e3 : 12 / 5 * (τ / σ * a) / 2 * Real.sqrt (covQuad F u) * Real.sqrt (covQuad F h) ≤
        12 / 5 * (τ / σ * a) / 2 * Real.sqrt (covQuad F u) * (12 / 5 * a) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    calc _ ≤ _ := e2
      _ ≤ _ := e3
      _ = 72 / 25 * τ / σ * a ^ 2 * Real.sqrt (covQuad F u) := by ring
  refine ⟨h, hmean, h15, hnorm, hsq, h17, ?_⟩
  have hZp : 0 < ∫ y, Real.exp (dot h y) ∂F := integral_exp_pos (Proved.ClassA_int_exp hL h hh1)
  have hlog : Real.log (∫ y, Real.exp (dot h y - dot h x) ∂F) =
      Real.log (∫ y, Real.exp (dot h y) ∂F) - dot h x := by
    simp_rw [Real.exp_sub]
    rw [integral_div, Real.log_div hZp.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hA := abs_le.1 (Zaitsev.lemma_2_4 d τ F h hF hm hh1).2.1
  have hup : a ^ 2 - 2 * dot h x + covQuad F h ≤ (72 / 25 * τ / σ * a ^ 2) ^ 2 := by
    have : Sd_dualSq F x ≤ (72 / 25 * τ / σ * a ^ 2) ^ 2 + 2 * dot h x - covQuad F h := by
      refine ciSup_le fun u => ?_
      have hpar := ClassC_covQuad_par hL h (u - h)
      have hb := abs_le.1 (h17 (u - h))
      have hv := Real.sq_sqrt (Proved.ClassA_covQuad_nonneg F (u - h))
      have hdu : dot u x = dot h x + dot (u - h) x := by
        rw [← Proved.ClassA_dot_add_left, add_sub_cancel]
      have hu : h + (u - h) = u := add_sub_cancel h u
      rw [hu] at hpar
      unfold ClassC_covBil at hb
      rw [hu] at hb
      rw [hdu]
      nlinarith [sq_nonneg (Real.sqrt (covQuad F (u - h)) - 72 / 25 * τ / σ * a ^ 2)]
    linarith
  have hlow : 0 ≤ a ^ 2 - 2 * dot h x + covQuad F h := by linarith [hdual h]
  have hQb : covQuad F h ≤ 144 / 25 * a ^ 2 := by nlinarith [hQ]
  have hQε : covQuad F h * (enorm2 h * τ) ≤ 1728 / 125 * (τ / σ * a ^ 3) := by
    have := mul_le_mul hQb hεb hε0 (by positivity)
    have e : 144 / 25 * a ^ 2 * (12 / 5 * (τ / σ * a)) = 1728 / 125 * (τ / σ * a ^ 3) := by ring
    linarith
  have hka : 0 ≤ τ / σ * a ^ 3 := by positivity
  have hE2 : (72 / 25 * τ / σ * a ^ 2) ^ 2 ≤ (72 / 25) ^ 2 * (5 / 24) * (τ / σ * a ^ 3) := by
    have e : (72 / 25 * τ / σ * a ^ 2) ^ 2 = (72 / 25) ^ 2 * (τ / σ * a) * (τ / σ * a ^ 3) := by
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hk hka]
  have e18 : 252 / 25 * τ / σ * a ^ 3 = 252 / 25 * (τ / σ * a ^ 3) := by ring
  rw [hlog, abs_le, e18]
  constructor <;> nlinarith [hA.1, hA.2, hlow, hup, hQε, hE2, hka]

end Zaitsev.Z96
