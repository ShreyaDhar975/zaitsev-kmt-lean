import Zaitsev.Proofs.Z96.GaussA
import Zaitsev.Proofs.Z96.FourierB
import Zaitsev.Proofs.Z96.Lemma14

/-!
# Zaitsev (1996b), §2–§3: WP-G — uniform local limit estimates (Lemmas 2.1 and 3.1)

Fourier-inversion estimates of the closeness of densities, for a **general** covariance
`D = cov F`, phrased through quadratic forms:
* `Q = covQuad F` (`⟨Dt,t⟩`), `G_d(D) = gaNorm Q`, `⟨D⁻¹v,v⟩ = gaQInv Q v`;
* `σ` is any Rayleigh lower bound `σ²‖t‖² ≤ Q t` (paper: `σ² = λ_min(D)`);
* the Fourier regions are parametrised by a constant `κ`: `T₂ = {t : κ ≤ ‖t‖τd}` (soft spot G3).

Helpers are prefixed `LC_`.  See `LocalCLT_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false

namespace Zaitsev.Z96

variable {d : ℕ}

/-! ## Elementary inequalities -/

/-- `|e^{z₁} − e^{z₂}| ≤ |z₁ − z₂| max{|e^{z₁}|, |e^{z₂}|}` ((2.9) of 1996b). -/
theorem LC_exp_sub_le (z₁ z₂ : ℂ) :
    ‖Complex.exp z₁ - Complex.exp z₂‖ ≤
      ‖z₁ - z₂‖ * max ‖Complex.exp z₁‖ ‖Complex.exp z₂‖ := by
  set M := max z₁.re z₂.re with hM
  have hs : Convex ℝ {w : ℂ | w.re ≤ M} := convex_halfSpace_re_le M
  have h := hs.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp) (C := Real.exp M)
    (fun w _ => Complex.differentiable_exp.differentiableAt)
    (fun w hw => by
      rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_exp.mpr hw)
    (show z₂.re ≤ M from le_max_right _ _) (show z₁.re ≤ M from le_max_left _ _)
  have hE : Real.exp M = max ‖Complex.exp z₁‖ ‖Complex.exp z₂‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, hM]
    exact Real.exp_monotone.map_max
  rw [hE] at h
  linarith [mul_comm ‖z₁ - z₂‖ (max ‖Complex.exp z₁‖ ‖Complex.exp z₂‖)]

/-- `u³ ≤ 2 D^{3/2} e^{u²/D}` for `u ≥ 0`, `D > 0`. -/
theorem LC_cube_le {u D : ℝ} (hu : 0 ≤ u) (hD : 0 < D) :
    u ^ 3 ≤ 2 * (D * √D) * Real.exp (u ^ 2 / D) := by
  have hsD : 0 < √D := Real.sqrt_pos.mpr hD
  set w := u / √D with hw
  have hw0 : 0 ≤ w := div_nonneg hu hsD.le
  have hu' : u = w * √D := by rw [hw]; field_simp
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD.le
  have h2 : u ^ 2 / D = w ^ 2 := by
    rw [hu', mul_pow, hsq]; field_simp
  have h3 : u ^ 3 = w ^ 3 * (D * √D) := by
    rw [hu']; nth_rewrite 2 [← hsq]; ring
  rw [h2, h3]
  have he := Real.quadratic_le_exp_of_nonneg (sq_nonneg w)
  have hDD : 0 < D * √D := by positivity
  have : w ^ 3 ≤ 2 * Real.exp (w ^ 2) := by
    nlinarith [sq_nonneg (w ^ 2 - w), sq_nonneg w, mul_nonneg hw0 (sq_nonneg w)]
  nlinarith

/-- `s ≤ D e^{s/D}` and `s² ≤ 2D² e^{s/D}` for `s ≥ 0`, `D > 0`. -/
theorem LC_lin_le {s D : ℝ} (hD : 0 < D) : s ≤ D * Real.exp (s / D) := by
  have := Real.add_one_le_exp (s / D)
  have h : s = D * (s / D) := by field_simp
  nlinarith

theorem LC_sq_le {s D : ℝ} (hs : 0 ≤ s) (hD : 0 < D) :
    s ^ 2 ≤ 2 * D ^ 2 * Real.exp (s / D) := by
  have := Real.quadratic_le_exp_of_nonneg (div_nonneg hs hD.le)
  have h : s ^ 2 = D ^ 2 * (s / D) ^ 2 := by field_simp
  have h0 : 0 ≤ s / D := div_nonneg hs hD.le
  nlinarith [sq_nonneg (s / D), sq_nonneg D]

/-- Bernoulli: `(1 − a/d)ⁿ ≥ 1 − n a/d` (`0 ≤ a ≤ 2`, `d ≥ 1`). -/
theorem LC_bern {a : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2) (hd : 0 < d) (n : ℕ) :
    1 - n * (a / d) ≤ (1 - a / d) ^ n := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have h1 : -2 ≤ -(a / d) := by
    have : a / d ≤ a := div_le_self ha hd1
    linarith
  have := one_add_mul_le_pow h1 n
  rw [show (1 : ℝ) + -(a / d) = 1 - a / d by ring] at this
  linarith

/-- `G_d(bQ) ≤ c G_d(Q)` when `c⁻² ≤ bᵈ`. -/
theorem LC_gaNorm_scale_le {Q : Vec d → ℝ} (hhom : ∀ (a : ℝ) t, Q (a • t) = a ^ 2 * Q t)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hbc : 1 ≤ c ^ 2 * b ^ d) :
    gaNorm (fun t => b * Q t) ≤ c * gaNorm Q := by
  rw [GA_gaNorm_smul Q hhom hb]
  refine mul_le_mul_of_nonneg_right ?_ (GA_gaNorm_nonneg Q)
  have h : (c * √b ^ d) ^ 2 = c ^ 2 * b ^ d := by
    rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt hb.le]
  have h0 : 0 ≤ c * √b ^ d := by positivity
  have h1 : 1 ≤ c * √b ^ d := by nlinarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [mul_comm c (√b ^ d)]

/-! ## Centring and the bound (1.11) for an arbitrary mean -/

theorem LC_int_coord {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (i : Fin d) :
    Integrable (fun x : Vec d => x i) F := by
  obtain ⟨_, hP, φ, hL, _⟩ := hF
  exact (ClassA_int_dot hL (Pi.single i 1)).congr (Eventually.of_forall fun x => by
    simp [dot, Pi.single_apply])

theorem LC_memLp {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (i : Fin d) :
    MemLp (fun x : Vec d => x i) 2 F := by
  obtain ⟨_, _, φ, hL, _⟩ := hF
  refine (memLp_two_iff_integrable_sq (continuous_apply i).aestronglyMeasurable).mpr ?_
  exact (ClassA_int_sq hL (Pi.single i 1)).congr (Eventually.of_forall fun x => by
    simp [dot, Pi.single_apply])

/-- the covariance of a class-`A` law with a Rayleigh lower bound is positive definite. -/
theorem LC_isPDQuad {τ σ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (hσ : 0 < σ)
    (hlow : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ covQuad F t) : IsPDQuad (covQuad F) := by
  have := hF.2.1
  refine ⟨gaCovMat F, GA_covMat_posDef (LC_memLp hF) hσ (fun v => ?_),
    GA_covQuad_eq (LC_memLp hF)⟩
  rw [← GA_enorm2_sq]; exact hlow v

theorem LC_covQuad_add_const {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (a v : Vec d) :
    covQuad (F.map (· + a)) v = covQuad F v := by
  obtain ⟨_, hP, φ, hL, _⟩ := hF
  have h := ClassA_covQuad_map hL (1 : Matrix (Fin d) (Fin d) ℝ) a v
  simp only [Matrix.one_mulVec] at h
  rw [h]
  congr 1
  funext j
  simp [ClassA_AT, Matrix.one_apply]

theorem LC_centre_meanZero {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) :
    HasMeanZero (F.map (· + -meanV F)) := by
  have := hF.2.1
  intro i
  rw [integral_map (measurable_add_const _).aemeasurable
    (continuous_apply i).aestronglyMeasurable]
  simp only [Pi.add_apply, Pi.neg_apply]
  rw [integral_add (LC_int_coord hF i) (integrable_const _)]
  simp [meanV]

theorem LC_charFun_centre {F : Measure (Vec d)} (t : Vec d) :
    charFunV F t =
      Complex.exp (Complex.I * (dot t (meanV F) : ℂ)) * charFunV (F.map (· + -meanV F)) t := by
  rw [FB_charFunV_map_add, ← mul_assoc, ← Complex.exp_add]
  have : dot t (-meanV F) = -dot t (meanV F) := by simp [dot]
  rw [this]; push_cast
  rw [show Complex.I * (dot t (meanV F) : ℂ) + Complex.I * -(dot t (meanV F) : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul]

/-- (1.11) for the centred law, as a statement about the log-Laplace transform. -/
theorem LC_eq_1_11 {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (t : Vec d)
    (ht : enorm2 t * τ < 1) :
    ∃ z : ℂ, Complex.exp z = charFunV (F.map (· + -meanV F)) t ∧
      ‖z + ((covQuad F t / 2 : ℝ) : ℂ)‖ ≤ covQuad F t / 2 * (enorm2 t * τ / 3) := by
  have hG := FB_classA_add_const hF (-meanV F)
  have hm0 := LC_centre_meanZero hF
  obtain ⟨_, _, φ, hL, _⟩ := id hG
  refine ⟨φ (Complex.I • ofReal t), L14_charFun hL t ht, ?_⟩
  have h := (Zaitsev.lemma_2_4 d τ _ t hG hm0 ht).2.2.1 φ hL
  rw [LC_covQuad_add_const hF] at h
  have e : (Complex.I • ofReal t) = fun i => Complex.I * (t i : ℂ) := by
    funext i; simp [ofReal]
  rwa [e]

/-- `|F̂(t)| ≤ exp(−½⟨Dt,t⟩(1 − ‖t‖τ/3))` for `‖t‖τ < 1` (from (1.11); any mean). -/
theorem LC_norm_charFun_le {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (t : Vec d)
    (ht : enorm2 t * τ < 1) :
    ‖charFunV F t‖ ≤ Real.exp (-(covQuad F t / 2) * (1 - enorm2 t * τ / 3)) := by
  obtain ⟨z, hz, hb⟩ := LC_eq_1_11 hF t ht
  rw [LC_charFun_centre, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← hz,
    Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have h1 : z.re = (z + ((covQuad F t / 2 : ℝ) : ℂ)).re - covQuad F t / 2 := by simp
  have h2 := Complex.re_le_norm (z + ((covQuad F t / 2 : ℝ) : ℂ))
  nlinarith

/-! ## Lemma 2.1: the estimate on `T₁` -/

theorem LC_norm_phase (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal a

theorem LC_norm_phase' (a : ℝ) : ‖Complex.exp (-(Complex.I * (a : ℂ)))‖ = 1 := by
  rw [← Complex.norm_exp_I_mul_ofReal (-a)]; congr 2; push_cast; ring

/-- numerics behind (10)–(11) of 1996b, §2. -/
theorem LC_num21 {Q s τ σ : ℝ} (hQ : 0 ≤ Q) (_hs : 0 ≤ s) (hd : 0 < d) (hsd : s * d ≤ 1)
    (hτ : 0 ≤ τ) (hσ : 0 < σ) (hsQ : s * σ ≤ τ * √Q) :
    Q / 2 * (s / 3) * Real.exp (-(Q / 2) * (1 - s / 3)) ≤
      14 * (τ * d * √d / σ) * Real.exp (-((1 - (1 / 2) / d) * Q) / 2) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set u := √Q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huQ : u ^ 2 = Q := Real.sq_sqrt hQ
  set D : ℝ := 12 * d with hD
  have hDpos : 0 < D := by positivity
  have hcube := LC_cube_le hu0 hDpos
  rw [huQ] at hcube
  -- step 1: exponent
  have e1 : Real.exp (-(Q / 2) * (1 - s / 3)) ≤ Real.exp (-(Q / 2) + Q / (6 * d)) := by
    apply Real.exp_le_exp.mpr
    have : s ≤ 1 / d := by rw [le_div_iff₀ hdpos]; exact hsd
    have h2 : Q * s ≤ Q * (1 / d) := mul_le_mul_of_nonneg_left this hQ
    have h3 : Q / (6 * d) = Q * (1 / d) / 6 := by field_simp
    rw [h3]; nlinarith
  -- step 2: s Q ≤ τ u³ / σ
  have e2 : s * Q ≤ τ * u ^ 3 / σ := by
    rw [le_div_iff₀ hσ, ← huQ]
    have := mul_le_mul_of_nonneg_right hsQ (sq_nonneg u)
    nlinarith
  have hsD : √D = √12 * √d := by rw [hD, Real.sqrt_mul (by norm_num)]
  have h12 : √(12 : ℝ) ≤ 7 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have eexp : Real.exp (Q / D) * Real.exp (-(Q / 2) + Q / (6 * d)) =
      Real.exp (-((1 - (1 / 2) / d) * Q) / 2) := by
    rw [← Real.exp_add]; congr 1; rw [hD]; field_simp; ring
  have hE0 : 0 ≤ Real.exp (-(Q / 2) * (1 - s / 3)) := (Real.exp_pos _).le
  have hE1 : 0 ≤ Real.exp (-(Q / 2) + Q / (6 * d)) := (Real.exp_pos _).le
  have hsd0 : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  calc Q / 2 * (s / 3) * Real.exp (-(Q / 2) * (1 - s / 3))
      = (s * Q) / 6 * Real.exp (-(Q / 2) * (1 - s / 3)) := by ring
    _ ≤ (τ * u ^ 3 / σ) / 6 * Real.exp (-(Q / 2) + Q / (6 * d)) := by
        gcongr
    _ ≤ (τ * (2 * (D * √D) * Real.exp (Q / D)) / σ) / 6 *
          Real.exp (-(Q / 2) + Q / (6 * d)) := by gcongr
    _ = (4 * √12) * (τ * d * √d / σ) *
          (Real.exp (Q / D) * Real.exp (-(Q / 2) + Q / (6 * d))) := by
        rw [hsD, hD]; field_simp; ring
    _ ≤ 14 * (τ * d * √d / σ) * (Real.exp (Q / D) * Real.exp (-(Q / 2) + Q / (6 * d))) := by
        gcongr; linarith
    _ = _ := by rw [eexp]

theorem LC_sigma_le {σ : ℝ} {Q : Vec d → ℝ} (hσ : 0 < σ)
    (hlow : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ Q t) (t : Vec d) : σ * enorm2 t ≤ √(Q t) := by
  have h := Real.sqrt_le_sqrt (hlow t)
  rwa [← mul_pow, Real.sqrt_sq (mul_nonneg hσ.le (ClassA_enorm2_nonneg t))] at h

/-- **(10)–(11) of 1996b, §2**: on `T₁ = {‖t‖τd < 1}`,
`|F̂(t) − Φ̂(t)| ≤ 14 (τ d^{3/2}/σ) exp(−½(1 − 1/(2d))⟨Dt,t⟩)`, `Φ = N(EF, D)`. -/
theorem LC_T1_21 {τ σ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (hd : 0 < d) (hσ : 0 < σ)
    (hlow : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ covQuad F t) (t : Vec d) (ht : enorm2 t * τ * d < 1) :
    ‖charFunV F t - Complex.exp (Complex.I * (dot t (meanV F) : ℂ)) *
        ((Real.exp (-covQuad F t / 2) : ℝ) : ℂ)‖ ≤
      14 * (τ * d * √d / σ) * Real.exp (-((1 - (1 / 2) / d) * covQuad F t) / 2) := by
  have hτ := hF.1
  have hdpos : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set s := enorm2 t * τ with hs
  have hs0 : 0 ≤ s := mul_nonneg (ClassA_enorm2_nonneg t) hτ
  have hs1 : s < 1 := by nlinarith
  set Q := covQuad F t with hQdef
  have hQ : 0 ≤ Q := ClassA_covQuad_nonneg F t
  obtain ⟨z, hz, hb⟩ := LC_eq_1_11 hF t hs1
  rw [LC_charFun_centre, ← hz, ← mul_sub, norm_mul, LC_norm_phase, one_mul,
    Complex.ofReal_exp]
  refine (LC_exp_sub_le _ _).trans ?_
  have hz2 : z - (((-Q / 2 : ℝ)) : ℂ) = z + ((Q / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hz2]
  have hmax : max ‖Complex.exp z‖ ‖Complex.exp (((-Q / 2 : ℝ)) : ℂ)‖ ≤
      Real.exp (-(Q / 2) * (1 - s / 3)) := by
    refine max_le ?_ ?_
    · rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have h1 : z.re = (z + ((Q / 2 : ℝ) : ℂ)).re - Q / 2 := by simp
      have h2 := Complex.re_le_norm (z + ((Q / 2 : ℝ) : ℂ))
      nlinarith
    · rw [Complex.norm_exp, Complex.ofReal_re]
      apply Real.exp_le_exp.mpr
      nlinarith
  calc ‖z + ((Q / 2 : ℝ) : ℂ)‖ * max ‖Complex.exp z‖ ‖Complex.exp (((-Q / 2 : ℝ)) : ℂ)‖
      ≤ Q / 2 * (s / 3) * Real.exp (-(Q / 2) * (1 - s / 3)) :=
        mul_le_mul hb hmax (by positivity) (by positivity)
    _ ≤ _ := LC_num21 hQ hs0 hd (by nlinarith) hτ hσ (by
          have := LC_sigma_le hσ hlow t
          rw [hs]; nlinarith)

/-! ## Lemma 2.1 (2) -/

/-- the Fourier region `T₂ = {t : κ ≤ ‖t‖τd}` (κ-parametrised, soft spot G3). -/
def LC_T2 (d : ℕ) (τ κ : ℝ) : Set (Vec d) := {t : Vec d | κ ≤ enorm2 t * τ * d}

theorem LC_T2_meas (τ κ : ℝ) : MeasurableSet (LC_T2 d τ κ) :=
  measurableSet_le measurable_const
    ((GA_enorm2_continuous.mul continuous_const).mul continuous_const).measurable

theorem LC_int_phase_mul {f : Vec d → ℂ} (hf : Integrable f) (x : Vec d) :
    Integrable (fun t => Complex.exp (-(Complex.I * (dot t x : ℂ))) * f t) := by
  refine hf.norm.mono' ((Continuous.aestronglyMeasurable (by
    unfold dot; fun_prop)).mul hf.1) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, LC_norm_phase', one_mul]

/-- the Gaussian characteristic function `Φ̂(t) = e^{i⟨t,m⟩ − Q(t)/2}` as a function. -/
def LC_gch (Q : Vec d → ℝ) (m : Vec d) (t : Vec d) : ℂ :=
  Complex.exp (Complex.I * (dot t m : ℂ)) * ((Real.exp (-Q t / 2) : ℝ) : ℂ)

theorem LC_norm_gch (Q : Vec d → ℝ) (m t : Vec d) :
    ‖LC_gch Q m t‖ = Real.exp (-Q t / 2) := by
  rw [LC_gch, norm_mul, LC_norm_phase, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem LC_gch_integrable {Q : Vec d → ℝ} (hQ : IsPDQuad Q) (m : Vec d) :
    Integrable (LC_gch Q m) := by
  have hg := GA_integrable hQ
  refine hg.mono' ((Continuous.aestronglyMeasurable (by unfold dot; fun_prop)).mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.1))
    (Eventually.of_forall fun t => ?_)
  rw [LC_norm_gch]

/-- Gaussian density `G(Q) e^{−⟨Q⁻¹(x−m),x−m⟩/2}` by inversion of `LC_gch`. -/
theorem LC_gauss_inv {Q : Vec d → ℝ} (hQ : IsPDQuad Q) (m x : Vec d) :
    ((gaNorm Q * Real.exp (-gaQInv Q (x - m) / 2) : ℝ) : ℂ) =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ t, Complex.exp (-(Complex.I * (dot t x : ℂ))) * LC_gch Q m t := by
  rw [← GA_fourier hQ (x - m)]
  congr 2; funext t
  rw [LC_gch, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have : dot t (x - m) = dot t x - dot t m := by
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [this]; push_cast; ring

/-- `|p(x) − q(x)| ≤ (2π)^{-d} ∫ |F̂ − Φ̂|`. -/
theorem LC_dens_diff_le {F : Measure (Vec d)} [IsFiniteMeasure F] (hi : Integrable (charFunV F))
    {g : Vec d → ℂ} (hg : Integrable g) {q : ℝ} (x : Vec d)
    (hq : (q : ℂ) = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ t, Complex.exp (-(Complex.I * (dot t x : ℂ))) * g t) :
    |FB_densV F x - q| ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ t, ‖charFunV F t - g t‖ := by
  have hp := FB_densV_formula F hi x
  have key : ((FB_densV F x - q : ℝ) : ℂ) = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
      ∫ t, Complex.exp (-(Complex.I * (dot t x : ℂ))) * (charFunV F t - g t) := by
    rw [Complex.ofReal_sub, hp, hq, ← mul_sub, ← integral_sub (LC_int_phase_mul hi x)
      (LC_int_phase_mul hg x)]
    congr 2; funext t; ring
  have h := congrArg norm key
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h
  rw [h]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (le_of_eq (integral_congr_ae (Eventually.of_forall fun t => ?_)))) (by positivity)
  simp only
  rw [norm_mul, LC_norm_phase', one_mul]

theorem LC_sqrt2_le : √(2 : ℝ) ≤ 10 / 7 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- **Lemma 2.1 (2) of 1996b** (general covariance, arbitrary mean, κ-regions).
`F ∈ A_d(τ)`, `σ²‖t‖² ≤ ⟨Dt,t⟩`, `F̂ ∈ L¹`, `x₀ = τd^{3/2}/σ ≤ κ/2`, `0 < κ ≤ 1`, and
`(2π)^{-d}∫_{κ ≤ ‖t‖τd} |F̂| ≤ B`.  Then for the continuous density `p` of `F` and the density
`q(x) = G(D) e^{−⟨D⁻¹(x−EF),x−EF⟩/2}` of `Φ(F) = N(EF, D)`:
`|p(x) − q(x)| ≤ B + (20 + 4/κ) x₀ G(D)`. -/
theorem LC_lemma_2_1 {τ σ κ B : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (hd : 0 < d)
    (hτ : 0 < τ) (hσ : 0 < σ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hlow : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ covQuad F t) (hi : Integrable (charFunV F))
    (htail : ((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖charFunV F t‖ ≤ B)
    (hsmall : τ * d * √d / σ ≤ κ / 2) {p : Vec d → ℝ} (hp : IsContDensity F p) (x : Vec d) :
    |p x - gaNorm (covQuad F) * Real.exp (-gaQInv (covQuad F) (x - meanV F) / 2)| ≤
      B + (20 + 4 / κ) * (τ * d * √d / σ) * gaNorm (covQuad F) := by
  have := hF.2.1
  have hQ := LC_isPDQuad hF hσ hlow
  have hhom := GA_isPDQuad_hom hQ
  have hpe : p = FB_densV F := FB_isContDensity_unique hp (FB_isContDensity F hi)
  subst hpe
  set Q := covQuad F with hQdef
  set m := meanV F
  set x₀ := τ * d * √d / σ with hx₀
  have hx₀0 : 0 ≤ x₀ := by positivity
  set b : ℝ := 1 - (1 / 2) / d with hb
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hbpos : 0 < b := by
    rw [hb]; have : (1 / 2) / (d : ℝ) ≤ 1 / 2 := div_le_self (by norm_num) hd1; linarith
  have hgN : gaNorm (fun t => b * Q t) ≤ √2 * gaNorm Q := by
    refine LC_gaNorm_scale_le hhom hbpos (by positivity) ?_
    have := LC_bern (a := 1 / 2) (by norm_num) (by norm_num) hd d
    rw [Real.sq_sqrt (by norm_num)]
    have e : (d : ℝ) * ((1 / 2) / d) = 1 / 2 := by field_simp
    rw [e] at this; linarith
  have hintK : Integrable (fun t => Real.exp (-(b * Q t) / 2)) :=
    GA_integrable_smul hhom (GA_integrable hQ) hbpos
  have hT2 := LC_T2_meas (d := d) τ κ
  refine (LC_dens_diff_le hi (LC_gch_integrable hQ m) x (LC_gauss_inv hQ m x)).trans ?_
  -- pointwise bound
  set R : Vec d → ℝ := fun t => 14 * x₀ * Real.exp (-(b * Q t) / 2) +
    (LC_T2 d τ κ).indicator (fun t => ‖charFunV F t‖ + Real.exp (-Q t / 2)) t with hR
  have hpt : ∀ t, ‖charFunV F t - LC_gch Q m t‖ ≤ R t := by
    intro t
    by_cases ht : t ∈ LC_T2 d τ κ
    · rw [hR]; simp only
      rw [Set.indicator_of_mem ht]
      have := norm_sub_le (charFunV F t) (LC_gch Q m t)
      rw [LC_norm_gch] at this
      have : 0 ≤ 14 * x₀ * Real.exp (-(b * Q t) / 2) := by positivity
      linarith
    · rw [hR]; simp only
      rw [Set.indicator_of_notMem ht, add_zero]
      have ht' : enorm2 t * τ * d < 1 := by
        simp only [LC_T2, Set.mem_ofPred_eq, not_le] at ht; linarith
      exact LC_T1_21 hF hd hσ hlow t ht'
  have hRint : Integrable R := by
    refine (hintK.const_mul _).add ?_
    exact (hi.norm.add (GA_integrable hQ)).indicator hT2
  have hmono : ∫ t, ‖charFunV F t - LC_gch Q m t‖ ≤ ∫ t, R t :=
    integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hRint
      (Eventually.of_forall hpt)
  have hRval : ∫ t, R t = 14 * x₀ * (∫ t, Real.exp (-(b * Q t) / 2)) +
      ((∫ t in LC_T2 d τ κ, ‖charFunV F t‖) + ∫ t in LC_T2 d τ κ, Real.exp (-Q t / 2)) := by
    have hI1 : Integrable (fun t => 14 * x₀ * Real.exp (-(b * Q t) / 2)) := hintK.const_mul _
    have hI2 : Integrable (fun t => (LC_T2 d τ κ).indicator
        (fun t => ‖charFunV F t‖ + Real.exp (-Q t / 2)) t) :=
      (hi.norm.add (GA_integrable hQ)).indicator hT2
    rw [hR]; beta_reduce
    rw [integral_add hI1 hI2, integral_const_mul, integral_indicator hT2,
      integral_add hi.norm.integrableOn (GA_integrable hQ).integrableOn]
  have hK : ((2 * Real.pi) ^ d)⁻¹ * ∫ t, Real.exp (-(b * Q t) / 2) =
      gaNorm (fun t => b * Q t) := rfl
  have htailG := GA_tail' hhom (GA_integrable hQ) hσ hτ hκ hlow hsmall
  rw [← LC_T2] at htailG
  have hG0 := GA_gaNorm_nonneg Q
  calc ((2 * Real.pi) ^ d)⁻¹ * ∫ t, ‖charFunV F t - LC_gch Q m t‖
      ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ t, R t :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 14 * x₀ * (((2 * Real.pi) ^ d)⁻¹ * ∫ t, Real.exp (-(b * Q t) / 2)) +
        ((((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖charFunV F t‖) +
          ((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, Real.exp (-Q t / 2)) := by
        rw [hRval]; ring
    _ ≤ 14 * x₀ * (√2 * gaNorm Q) + (B + 4 * x₀ / κ * gaNorm Q) := by
        rw [hK]; gcongr
    _ ≤ B + (20 + 4 / κ) * x₀ * gaNorm Q := by
        have := LC_sqrt2_le
        have h1 : 14 * x₀ * (√2 * gaNorm Q) ≤ 20 * x₀ * gaNorm Q := by
          have : 14 * √2 ≤ 20 := by linarith
          have h0 : 0 ≤ x₀ * gaNorm Q := mul_nonneg hx₀0 hG0
          nlinarith
        have h2 : 4 * x₀ / κ * gaNorm Q = 4 / κ * x₀ * gaNorm Q := by ring
        nlinarith

/-! ## Lemma 2.1 (4): the derivative -/

theorem LC_qinv_pos {Q : Vec d → ℝ} (hQ : IsPDQuad Q) {v : Vec d} (hv : v ≠ 0) :
    0 < gaQInv Q v := by
  obtain ⟨D, hD, hQD⟩ := hQ
  have : Q = gaQF D := funext hQD
  subst this
  rw [GA_qinv_eq hD]
  have h := hD.inv
  rw [Matrix.posDef_iff_dotProduct_mulVec] at h
  have e : gaQF D⁻¹ v = star v ⬝ᵥ (D⁻¹).mulVec v := by
    rw [star_trivial, gaQF]; exact dotProduct_comm _ _
  rw [e]; exact h.2 hv

/-- scaled second moment: `∫ ⟨t,v⟩² e^{−bQ(t)/2} = b⁻¹ (√b^d)⁻¹ ∫ ⟨t,v⟩² e^{−Q(t)/2}`. -/
theorem LC_moment_scale {Q : Vec d → ℝ} (hQ : IsPDQuad Q) {b : ℝ} (hb : 0 < b) (v : Vec d) :
    Integrable (fun t => (dot t v) ^ 2 * Real.exp (-(b * Q t) / 2)) ∧
    ∫ t, (dot t v) ^ 2 * Real.exp (-(b * Q t) / 2) =
      b⁻¹ * (√b ^ d)⁻¹ * ∫ t, (dot t v) ^ 2 * Real.exp (-Q t / 2) := by
  have hhom := GA_isPDQuad_hom hQ
  set f : Vec d → ℝ := fun s => (dot s v) ^ 2 * Real.exp (-Q s / 2) with hf
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  have hcomp : ∀ t : Vec d, f (√b • t) = b * ((dot t v) ^ 2 * Real.exp (-(b * Q t) / 2)) := by
    intro t
    simp only [hf, hhom, Real.sq_sqrt hb.le]
    rw [show dot (√b • t) v = √b * dot t v by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    rw [mul_pow, Real.sq_sqrt hb.le]; ring
  have hint : Integrable (fun t : Vec d => f (√b • t)) :=
    (GA_moment_integrable hQ v).comp_smul (μ := (volume : Measure (Vec d))) hsb.ne'
  have heq : (fun t => (dot t v) ^ 2 * Real.exp (-(b * Q t) / 2)) =
      fun t => b⁻¹ * f (√b • t) := by
    funext t; rw [hcomp]; field_simp
  refine ⟨by rw [heq]; exact hint.const_mul _, ?_⟩
  rw [heq, integral_const_mul]
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Vec d))) f (√b)
  simp only [Module.finrank_fin_fun] at h
  rw [h, smul_eq_mul, abs_of_pos (by positivity)]
  ring

/-- `|a| ≤ (a²/λ + λ)/2`. -/
theorem LC_amgm (a : ℝ) {l : ℝ} (hl : 0 < l) : |a| ≤ (a ^ 2 / l + l) / 2 := by
  have h : (|a| - l) ^ 2 ≥ 0 := sq_nonneg _
  have e : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  rw [div_add' _ _ _ hl.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- the `T₁` part of (16): `(2π)^{-d}∫ |⟨t,v⟩| e^{−½(1−1/(3d))Q(t)} ≤ √3 ⟨Q⁻¹v,v⟩^{1/2} G(Q)`,
in the integrated AM–GM form (with the optimal `λ`). -/
theorem LC_T1_deriv_int {Q : Vec d → ℝ} (hQ : IsPDQuad Q) (hd : 0 < d) {v : Vec d}
    (hv : v ≠ 0) :
    ∃ l : ℝ, 0 < l ∧
      Integrable (fun t => ((dot t v) ^ 2 / l + l) / 2 *
        Real.exp (-((1 - (1 / 3) / d) * Q t) / 2)) ∧
      ((2 * Real.pi) ^ d)⁻¹ * ∫ t, ((dot t v) ^ 2 / l + l) / 2 *
        Real.exp (-((1 - (1 / 3) / d) * Q t) / 2) ≤ √3 * √(gaQInv Q v) * gaNorm Q := by
  have hhom := GA_isPDQuad_hom hQ
  set b : ℝ := 1 - (1 / 3) / d with hb
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hbpos : 0 < b := by
    rw [hb]; have : (1 / 3) / (d : ℝ) ≤ 1 / 3 := div_le_self (by norm_num) hd1; linarith
  set I0 := gaQInv Q v with hI0
  have hI0 : 0 < I0 := LC_qinv_pos hQ hv
  set l := √(I0 / b) with hl
  have hlpos : 0 < l := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hmi, hmv⟩ := LC_moment_scale hQ hbpos v
  have hgi : Integrable (fun t => Real.exp (-(b * Q t) / 2)) :=
    GA_integrable_smul hhom (GA_integrable hQ) hbpos
  have hsplit : (fun t => ((dot t v) ^ 2 / l + l) / 2 * Real.exp (-(b * Q t) / 2)) =
      fun t => (2 * l)⁻¹ * ((dot t v) ^ 2 * Real.exp (-(b * Q t) / 2)) +
        (l / 2) * Real.exp (-(b * Q t) / 2) := by
    funext t; field_simp
  have hint : Integrable (fun t => ((dot t v) ^ 2 / l + l) / 2 * Real.exp (-(b * Q t) / 2)) := by
    rw [hsplit]; exact (hmi.const_mul _).add (hgi.const_mul _)
  refine ⟨l, hlpos, hint, ?_⟩
  rw [hsplit, integral_add (hmi.const_mul _) (hgi.const_mul _), integral_const_mul,
    integral_const_mul, hmv]
  have hM2 := GA_moment hQ v
  have hM0 : ((2 * Real.pi) ^ d)⁻¹ * ∫ t, Real.exp (-(b * Q t) / 2) =
      (√b ^ d)⁻¹ * gaNorm Q := by
    rw [← GA_gaNorm_smul Q hhom hbpos]; rfl
  set G := gaNorm Q
  have hG0 : 0 ≤ G := GA_gaNorm_nonneg Q
  set c := (√b ^ d)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have e1 : ((2 * Real.pi) ^ d)⁻¹ * ((2 * l)⁻¹ * (b⁻¹ * c *
        ∫ t, (dot t v) ^ 2 * Real.exp (-Q t / 2)) + l / 2 * ∫ t, Real.exp (-(b * Q t) / 2)) =
      (2 * l)⁻¹ * b⁻¹ * c * (((2 * Real.pi) ^ d)⁻¹ *
        ∫ t, (dot t v) ^ 2 * Real.exp (-Q t / 2)) +
      l / 2 * (((2 * Real.pi) ^ d)⁻¹ * ∫ t, Real.exp (-(b * Q t) / 2)) := by ring
  rw [e1, hM2, hM0]
  -- now: (2l)⁻¹ b⁻¹ c G I0 + l/2 c G = c G l / √... ; with l² = I0/b
  have hl2 : l ^ 2 = I0 / b := Real.sq_sqrt (by positivity)
  have hval : (2 * l)⁻¹ * b⁻¹ * c * (G * I0) + l / 2 * (c * G) = c * G * l := by
    have : I0 = b * l ^ 2 := by rw [hl2]; field_simp
    rw [this]; field_simp; ring
  rw [hval]
  -- c * l = (√b^d)⁻¹ √(I0/b) = (√b^{d+1})⁻¹ √I0 ≤ √3 √I0
  have hcl : c * l = (√b ^ (d + 1))⁻¹ * √I0 := by
    rw [hc, hl, Real.sqrt_div' _ hbpos.le, pow_succ]; field_simp
  have hbd : (√b ^ (d + 1))⁻¹ ≤ √3 := by
    have hB := LC_bern (a := 1 / 3) (by norm_num) (by norm_num) hd (d + 1)
    have e : ((d + 1 : ℕ) : ℝ) * ((1 / 3) / d) = 1 / 3 + (1 / 3) / d := by
      push_cast; field_simp
    rw [e] at hB
    have h3 : (1 / 3) / (d : ℝ) ≤ 1 / 3 := div_le_self (by norm_num) hd1
    have hpow : 1 / 3 ≤ b ^ (d + 1) := by rw [hb]; linarith
    have h : (√3 * √b ^ (d + 1)) ^ 2 = 3 * b ^ (d + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (d + 1) 2, pow_mul, Real.sq_sqrt hbpos.le,
        Real.sq_sqrt (by norm_num)]
    have h0 : 0 ≤ √3 * √b ^ (d + 1) := by positivity
    have h1 : 1 ≤ √3 * √b ^ (d + 1) := by nlinarith
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [mul_comm (√3) (√b ^ (d + 1))]
  calc c * G * l = (c * l) * G := by ring
    _ = (√b ^ (d + 1))⁻¹ * √I0 * G := by rw [hcl]
    _ ≤ √3 * √I0 * G := by gcongr

/-- **Lemma 2.1 (4) of 1996b** (general covariance, κ-regions, no smallness of `τd^{3/2}/σ`
needed).  If `⟨t,v⟩F̂(t) ∈ L¹` and `(2π)^{-d}∫_{κ ≤ ‖t‖τd} |⟨t,v⟩F̂(t)| ≤ B'` (`κ ≤ 1`), then the
derivative `D` of the continuous density along `v` satisfies
`|D| ≤ B' + √3 ⟨D⁻¹v,v⟩^{1/2} G(D)`.  (With the paper's `B' = ⟨D⁻¹v,v⟩^{1/2}G(D)` this is
`≤ (1+√3)⟨D⁻¹v,v⟩^{1/2}G(D) ≤ 4⟨D⁻¹v,v⟩^{1/2}G(D)`.) -/
theorem LC_lemma_2_1_deriv {τ σ κ B' : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    (hd : 0 < d) (hσ : 0 < σ) (hκ1 : κ ≤ 1)
    (hlow : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ covQuad F t) (hi : Integrable (charFunV F))
    (v : Vec d) (hv : Integrable (fun t => (dot t v : ℂ) * charFunV F t))
    (htail : ((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖(dot t v : ℂ) * charFunV F t‖ ≤ B')
    {p : Vec d → ℝ} (hp : IsContDensity F p) (x : Vec d) {D : ℝ}
    (hD : HasDerivAt (fun s : ℝ => p (x + s • v)) D 0) :
    |D| ≤ B' + √3 * √(gaQInv (covQuad F) v) * gaNorm (covQuad F) := by
  have := hF.2.1
  have hτ := hF.1
  have hQ := LC_isPDQuad hF hσ hlow
  have hpe : p = FB_densV F := FB_isContDensity_unique hp (FB_isContDensity F hi)
  subst hpe
  have hD' := FB_densV_hasDerivAt_line F hi v hv x 0
  rw [zero_smul, add_zero] at hD'
  rw [hD.unique hD']
  set Q := covQuad F with hQdef
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hT2 := LC_T2_meas (d := d) τ κ
  -- the inversion bound
  have hinv : |FB_dDens F v x| ≤
      ((2 * Real.pi) ^ d)⁻¹ * ∫ t, ‖(dot t v : ℂ) * charFunV F t‖ := by
    have h := congrArg norm (FB_dDensC_eq F hi v hv x)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [← h, FB_dDensC, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (le_of_eq (integral_congr_ae (Eventually.of_forall fun t => ?_)))) (by positivity)
    simp only
    rw [norm_mul, norm_mul, LC_norm_phase', mul_one, norm_mul, norm_neg, norm_mul,
      Complex.norm_I, one_mul]
  have hB0 : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ *
      ∫ t in LC_T2 d τ κ, ‖(dot t v : ℂ) * charFunV F t‖ :=
    mul_nonneg (by positivity) (integral_nonneg fun t => norm_nonneg _)
  by_cases hv0 : v = 0
  · subst hv0
    have : ∫ t, ‖(dot t 0 : ℂ) * charFunV F t‖ = 0 := by simp [dot]
    rw [this, mul_zero] at hinv
    have := Real.sqrt_nonneg (gaQInv Q 0)
    have := GA_gaNorm_nonneg Q
    have : 0 ≤ √3 * √(gaQInv Q 0) * gaNorm Q := by positivity
    linarith
  obtain ⟨l, hl, hKi, hKb⟩ := LC_T1_deriv_int hQ hd hv0
  set R : Vec d → ℝ := fun t => ((dot t v) ^ 2 / l + l) / 2 *
      Real.exp (-((1 - (1 / 3) / d) * Q t) / 2) +
    (LC_T2 d τ κ).indicator (fun t => ‖(dot t v : ℂ) * charFunV F t‖) t with hR
  have hpt : ∀ t, ‖(dot t v : ℂ) * charFunV F t‖ ≤ R t := by
    intro t
    have hK0 : 0 ≤ ((dot t v) ^ 2 / l + l) / 2 *
        Real.exp (-((1 - (1 / 3) / d) * Q t) / 2) := by positivity
    by_cases ht : t ∈ LC_T2 d τ κ
    · rw [hR]; simp only; rw [Set.indicator_of_mem ht]; linarith
    · rw [hR]; simp only; rw [Set.indicator_of_notMem ht, add_zero]
      have ht' : enorm2 t * τ * d < 1 := by
        simp only [LC_T2, Set.mem_ofPred_eq, not_le] at ht; linarith
      set s := enorm2 t * τ
      have hs0 : 0 ≤ s := mul_nonneg (ClassA_enorm2_nonneg t) hτ
      have hs1 : s < 1 := by nlinarith
      have hn := LC_norm_charFun_le hF t hs1
      have hQ0 : 0 ≤ Q t := ClassA_covQuad_nonneg F t
      have hexp : Real.exp (-(Q t / 2) * (1 - s / 3)) ≤
          Real.exp (-((1 - (1 / 3) / d) * Q t) / 2) := by
        apply Real.exp_le_exp.mpr
        have : s ≤ 1 / d := by rw [le_div_iff₀ hdpos]; linarith
        have h2 : Q t * s ≤ Q t * (1 / d) := mul_le_mul_of_nonneg_left this hQ0
        have h3 : (1 / 3) / (d : ℝ) * Q t = Q t * (1 / d) / 3 := by field_simp
        nlinarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (LC_amgm _ hl) (hn.trans hexp) (norm_nonneg _) (by positivity)
  have hRint : Integrable R := hKi.add (hv.norm.indicator hT2)
  have hmono : ∫ t, ‖(dot t v : ℂ) * charFunV F t‖ ≤ ∫ t, R t :=
    integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hRint
      (Eventually.of_forall hpt)
  have hRval : ∫ t, R t = (∫ t, ((dot t v) ^ 2 / l + l) / 2 *
      Real.exp (-((1 - (1 / 3) / d) * Q t) / 2)) +
      ∫ t in LC_T2 d τ κ, ‖(dot t v : ℂ) * charFunV F t‖ := by
    rw [hR]; beta_reduce
    rw [integral_add hKi (hv.norm.indicator hT2), integral_indicator hT2]
  refine hinv.trans ?_
  calc ((2 * Real.pi) ^ d)⁻¹ * ∫ t, ‖(dot t v : ℂ) * charFunV F t‖
      ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ t, R t := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = ((2 * Real.pi) ^ d)⁻¹ * (∫ t, ((dot t v) ^ 2 / l + l) / 2 *
          Real.exp (-((1 - (1 / 3) / d) * Q t) / 2)) +
        ((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖(dot t v : ℂ) * charFunV F t‖ := by
        rw [hRval]; ring
    _ ≤ √3 * √(gaQInv Q v) * gaNorm Q + B' := add_le_add hKb htail
    _ = _ := by ring

/-! ## Lemma 3.1 -/

/-- (3.4) of 1996b: for `ε² ≤ 1/2`, `D₁ + D₂ ≤ 4 D_k` (as quadratic forms). -/
theorem LC_pair_cov_le {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (hε2 : ε ^ 2 ≤ 1 / 2) (u : Vec d) :
    covQuad F₁ u + covQuad F₂ u ≤ 4 * covQuad F₁ u ∧
      covQuad F₁ u + covQuad F₂ u ≤ 4 * covQuad F₂ u := by
  have := hP.1.2.1
  have := hP.2.1.2.1
  have h := lemma_1_4_19 hP hε 0 (by simp [enorm2]) u
  rw [ClassA_conj_zero, ClassA_conj_zero] at h
  have e : enorm2 (0 : Vec d) = 0 := by simp [enorm2]
  rw [e, zero_mul, mul_zero, add_zero, zero_pow two_ne_zero, add_zero] at h
  have h1 := ClassA_covQuad_nonneg F₁ u
  have h2 := ClassA_covQuad_nonneg F₂ u
  have hQ : 0 ≤ covQuad F₁ u + covQuad F₂ u := by linarith
  have h3 : ε ^ 2 * (covQuad F₁ u + covQuad F₂ u) ≤ 1 / 2 * (covQuad F₁ u + covQuad F₂ u) :=
    mul_le_mul_of_nonneg_right hε2 hQ
  constructor <;> nlinarith [le_abs_self (covQuad F₁ u - covQuad F₂ u),
    neg_abs_le (covQuad F₁ u - covQuad F₂ u)]

/-- numerics behind (3.5)–(3.6) of 1996b. -/
theorem LC_num31 {Q Qk s τ σ ε : ℝ} (hQk : 0 ≤ Qk) (hQ : Q ≤ 4 * Qk) (hs : 0 ≤ s)
    (hd : 0 < d) (hsd : s * d ≤ 1) (hσ : 0 < σ) (_hε : 0 ≤ ε) (hsQ : s * σ ≤ τ * √Qk) :
    (ε + s) ^ 2 / 2 * Q * Real.exp (-(Qk / 2) * (1 - s / 3)) ≤
      1152 * d * (ε ^ 2 + d * τ ^ 2 / σ ^ 2) * Real.exp (-((1 - (1 / 2) / d) * Qk) / 2) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set E := Real.exp (-((1 - (1 / 2) / d) * Qk) / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set D : ℝ := 12 * d with hD
  have hDpos : 0 < D := by positivity
  have e1 : Real.exp (-(Qk / 2) * (1 - s / 3)) ≤ Real.exp (-(Qk / 2) + Qk / (6 * d)) := by
    apply Real.exp_le_exp.mpr
    have : s ≤ 1 / d := by rw [le_div_iff₀ hdpos]; exact hsd
    have h2 : Qk * s ≤ Qk * (1 / d) := mul_le_mul_of_nonneg_left this hQk
    have h3 : Qk / (6 * d) = Qk * (1 / d) / 6 := by field_simp
    rw [h3]; nlinarith
  have eexp : Real.exp (Qk / D) * Real.exp (-(Qk / 2) + Qk / (6 * d)) = E := by
    rw [← Real.exp_add, hE]; congr 1; rw [hD]; field_simp; ring
  have hs2 : s ^ 2 * σ ^ 2 ≤ τ ^ 2 * Qk := by
    have h0 : 0 ≤ s * σ := by positivity
    have := pow_le_pow_left₀ h0 hsQ 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hQk] at this
  have hs2' : s ^ 2 ≤ τ ^ 2 / σ ^ 2 * Qk := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hl := LC_lin_le (s := Qk) hDpos
  have hq := LC_sq_le hQk hDpos
  set X := Real.exp (-(Qk / 2) + Qk / (6 * d))
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hY0 : 0 ≤ Real.exp (Qk / D) := (Real.exp_pos _).le
  have hQ0 : 0 ≤ Q ∨ Q < 0 := le_or_gt 0 Q
  -- (ε+s)²/2 * Q ≤ (ε² + s²) * 4 Qk  (Q may be negative only if harmless)
  have hA : (ε + s) ^ 2 / 2 * Q ≤ 4 * ε ^ 2 * Qk + 4 * (τ ^ 2 / σ ^ 2) * Qk ^ 2 := by
    have hes : (ε + s) ^ 2 / 2 ≤ ε ^ 2 + s ^ 2 := by nlinarith [sq_nonneg (ε - s)]
    have h0 : 0 ≤ (ε + s) ^ 2 / 2 := by positivity
    calc (ε + s) ^ 2 / 2 * Q ≤ (ε + s) ^ 2 / 2 * (4 * Qk) := mul_le_mul_of_nonneg_left hQ h0
      _ ≤ (ε ^ 2 + s ^ 2) * (4 * Qk) := by gcongr
      _ ≤ (ε ^ 2 + τ ^ 2 / σ ^ 2 * Qk) * (4 * Qk) := by gcongr
      _ = _ := by ring
  have hA0 : 0 ≤ 4 * ε ^ 2 * Qk + 4 * (τ ^ 2 / σ ^ 2) * Qk ^ 2 := by positivity
  have hτσ : 0 ≤ τ ^ 2 / σ ^ 2 := by positivity
  calc (ε + s) ^ 2 / 2 * Q * Real.exp (-(Qk / 2) * (1 - s / 3))
      ≤ (4 * ε ^ 2 * Qk + 4 * (τ ^ 2 / σ ^ 2) * Qk ^ 2) * X := by
        rcases le_or_gt 0 ((ε + s) ^ 2 / 2 * Q) with h | h
        · exact mul_le_mul hA e1 (Real.exp_pos _).le hA0
        · have : (ε + s) ^ 2 / 2 * Q * Real.exp (-(Qk / 2) * (1 - s / 3)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h.le (Real.exp_pos _).le
          exact this.trans (mul_nonneg hA0 hX0)
    _ ≤ (4 * ε ^ 2 * (D * Real.exp (Qk / D)) +
          4 * (τ ^ 2 / σ ^ 2) * (2 * D ^ 2 * Real.exp (Qk / D))) * X := by gcongr
    _ = (4 * ε ^ 2 * D + 8 * (τ ^ 2 / σ ^ 2) * D ^ 2) * (Real.exp (Qk / D) * X) := by ring
    _ = (48 * d * ε ^ 2 + 1152 * d * (d * τ ^ 2 / σ ^ 2)) * E := by
        rw [eexp, hD]; ring
    _ ≤ 1152 * d * (ε ^ 2 + d * τ ^ 2 / σ ^ 2) * E := by
        gcongr
        have : 0 ≤ d * ε ^ 2 := by positivity
        nlinarith

/-- (3.5)–(3.6) of 1996b on `T₁ = {‖t‖τd < 1/2}`:
`|F̂₁(t) − F̂₂(t)| ≤ 1152 d (ε² + dτ²/σ²) Σ_k exp(−½(1 − 1/(2d))⟨D_k t,t⟩)`. -/
theorem LC_T1_31 {τ ε σ : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂) (hd : 0 < d)
    (hε : 0 ≤ ε) (hε2 : ε ^ 2 ≤ 1 / 2) (hσ : 0 < σ)
    (hm : ∀ u, ∫ x, dot u x ∂F₁ = ∫ x, dot u x ∂F₂)
    (hlow₁ : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ covQuad F₁ t)
    (hlow₂ : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ covQuad F₂ t)
    (t : Vec d) (ht : enorm2 t * τ * d < 1 / 2) :
    ‖charFunV F₁ t - charFunV F₂ t‖ ≤
      1152 * d * (ε ^ 2 + d * τ ^ 2 / σ ^ 2) *
        (Real.exp (-((1 - (1 / 2) / d) * covQuad F₁ t) / 2) +
          Real.exp (-((1 - (1 / 2) / d) * covQuad F₂ t) / 2)) := by
  have hF₁ := hP.1
  have hF₂ := hP.2.1
  have hτ := hF₁.1
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set s := enorm2 t * τ with hs
  have hs0 : 0 ≤ s := mul_nonneg (ClassA_enorm2_nonneg t) hτ
  have hs12 : s < 1 / 2 := by nlinarith
  have hs1 : s < 1 := by linarith
  have hsd : s * d ≤ 1 := by linarith
  obtain ⟨_, _, φ₁, hL₁, _⟩ := id hF₁
  obtain ⟨_, _, φ₂, hL₂, _⟩ := id hF₂
  have h23 := lemma_1_4_23 hP hε hm hL₁ hL₂ t hs12
  have hc₁ := L14_charFun hL₁ t hs1
  have hc₂ := L14_charFun hL₂ t hs1
  have hn₁ := LC_norm_charFun_le hF₁ t hs1
  have hn₂ := LC_norm_charFun_le hF₂ t hs1
  have hdiff := LC_exp_sub_le (φ₁ (Complex.I • ofReal t)) (φ₂ (Complex.I • ofReal t))
  rw [hc₁, hc₂] at hdiff
  have hmax : max ‖charFunV F₁ t‖ ‖charFunV F₂ t‖ ≤
      Real.exp (-(covQuad F₁ t / 2) * (1 - s / 3)) +
        Real.exp (-(covQuad F₂ t / 2) * (1 - s / 3)) :=
    max_le (hn₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le))
      (hn₂.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
  obtain ⟨hle₁, hle₂⟩ := LC_pair_cov_le hP hε hε2 t
  have hQ1 := ClassA_covQuad_nonneg F₁ t
  have hQ2 := ClassA_covQuad_nonneg F₂ t
  have k₁ := LC_num31 (ε := ε) (τ := τ) hQ1 hle₁ hs0 hd hsd hσ hε (by
    have := LC_sigma_le hσ hlow₁ t; rw [hs]; nlinarith)
  have k₂ := LC_num31 (ε := ε) (τ := τ) hQ2 hle₂ hs0 hd hsd hσ hε (by
    have := LC_sigma_le hσ hlow₂ t; rw [hs]; nlinarith)
  calc ‖charFunV F₁ t - charFunV F₂ t‖
      ≤ (ε + s) ^ 2 / 2 * (covQuad F₁ t + covQuad F₂ t) *
          (Real.exp (-(covQuad F₁ t / 2) * (1 - s / 3)) +
            Real.exp (-(covQuad F₂ t / 2) * (1 - s / 3))) :=
        hdiff.trans (mul_le_mul h23 hmax (by positivity) (by positivity))
    _ = (ε + s) ^ 2 / 2 * (covQuad F₁ t + covQuad F₂ t) *
          Real.exp (-(covQuad F₁ t / 2) * (1 - s / 3)) +
        (ε + s) ^ 2 / 2 * (covQuad F₁ t + covQuad F₂ t) *
          Real.exp (-(covQuad F₂ t / 2) * (1 - s / 3)) := by ring
    _ ≤ _ := by
        rw [mul_add (1152 * (d : ℝ) * (ε ^ 2 + d * τ ^ 2 / σ ^ 2))]; exact add_le_add k₁ k₂

/-- **Lemma 3.1 of 1996b** (general covariances, κ-regions).  `(F₁,F₂) ∈ R_d(τ,ε)`,
`0 ≤ ε`, `ε² ≤ 1/2`, `EF₁ = EF₂`, a common Rayleigh bound `σ²‖t‖² ≤ ⟨D_k t,t⟩`, `F̂_k ∈ L¹`,
`κ ≤ 1/2`, and `(2π)^{-d}∫_{κ ≤ ‖t‖τd}|F̂_k| ≤ B_k`.  Then
`|p₁(x) − p₂(x)| ≤ B₁ + B₂ + 1700 d (ε² + dτ²/σ²)(G(D₁) + G(D₂))`. -/
theorem LC_lemma_3_1 {τ ε σ κ B₁ B₂ : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hd : 0 < d) (hε : 0 ≤ ε) (hε2 : ε ^ 2 ≤ 1 / 2) (hσ : 0 < σ) (hκ1 : κ ≤ 1 / 2)
    (hm : ∀ u, ∫ x, dot u x ∂F₁ = ∫ x, dot u x ∂F₂)
    (hlow₁ : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ covQuad F₁ t)
    (hlow₂ : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ covQuad F₂ t)
    (hi₁ : Integrable (charFunV F₁)) (hi₂ : Integrable (charFunV F₂))
    (htail₁ : ((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖charFunV F₁ t‖ ≤ B₁)
    (htail₂ : ((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖charFunV F₂ t‖ ≤ B₂)
    {p₁ p₂ : Vec d → ℝ} (hp₁ : IsContDensity F₁ p₁) (hp₂ : IsContDensity F₂ p₂) (x : Vec d) :
    |p₁ x - p₂ x| ≤ B₁ + B₂ + 1700 * d * (ε ^ 2 + d * τ ^ 2 / σ ^ 2) *
      (gaNorm (covQuad F₁) + gaNorm (covQuad F₂)) := by
  have hF₁ := hP.1
  have hF₂ := hP.2.1
  have := hF₁.2.1
  have := hF₂.2.1
  have hpe₁ : p₁ = FB_densV F₁ := FB_isContDensity_unique hp₁ (FB_isContDensity F₁ hi₁)
  have hpe₂ : p₂ = FB_densV F₂ := FB_isContDensity_unique hp₂ (FB_isContDensity F₂ hi₂)
  subst hpe₁ hpe₂
  have hQ₁ := LC_isPDQuad hF₁ hσ hlow₁
  have hQ₂ := LC_isPDQuad hF₂ hσ hlow₂
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  set b : ℝ := 1 - (1 / 2) / d with hb
  have hbpos : 0 < b := by
    rw [hb]; have : (1 / 2) / (d : ℝ) ≤ 1 / 2 := div_le_self (by norm_num) hd1; linarith
  have hgN : ∀ {Q : Vec d → ℝ}, IsPDQuad Q → gaNorm (fun t => b * Q t) ≤ √2 * gaNorm Q := by
    intro Q hQ
    refine LC_gaNorm_scale_le (GA_isPDQuad_hom hQ) hbpos (by positivity) ?_
    have := LC_bern (a := 1 / 2) (by norm_num) (by norm_num) hd d
    rw [Real.sq_sqrt (by norm_num)]
    have e : (d : ℝ) * ((1 / 2) / d) = 1 / 2 := by field_simp
    rw [e] at this; linarith
  have hK₁ : Integrable (fun t => Real.exp (-(b * covQuad F₁ t) / 2)) :=
    GA_integrable_smul (GA_isPDQuad_hom hQ₁) (GA_integrable hQ₁) hbpos
  have hK₂ : Integrable (fun t => Real.exp (-(b * covQuad F₂ t) / 2)) :=
    GA_integrable_smul (GA_isPDQuad_hom hQ₂) (GA_integrable hQ₂) hbpos
  have hT2 := LC_T2_meas (d := d) τ κ
  have hq := FB_densV_formula F₂ hi₂ x
  refine (LC_dens_diff_le hi₁ hi₂ x hq).trans ?_
  set A := 1152 * d * (ε ^ 2 + d * τ ^ 2 / σ ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  set R : Vec d → ℝ := fun t => A * (Real.exp (-(b * covQuad F₁ t) / 2) +
      Real.exp (-(b * covQuad F₂ t) / 2)) +
    (LC_T2 d τ κ).indicator (fun t => ‖charFunV F₁ t‖ + ‖charFunV F₂ t‖) t with hR
  have hpt : ∀ t, ‖charFunV F₁ t - charFunV F₂ t‖ ≤ R t := by
    intro t
    have hK0 : 0 ≤ A * (Real.exp (-(b * covQuad F₁ t) / 2) +
        Real.exp (-(b * covQuad F₂ t) / 2)) := by positivity
    by_cases ht : t ∈ LC_T2 d τ κ
    · rw [hR]; simp only; rw [Set.indicator_of_mem ht]
      have := norm_sub_le (charFunV F₁ t) (charFunV F₂ t)
      linarith
    · rw [hR]; simp only; rw [Set.indicator_of_notMem ht, add_zero]
      have ht' : enorm2 t * τ * d < 1 / 2 := by
        simp only [LC_T2, Set.mem_ofPred_eq, not_le] at ht; linarith
      exact LC_T1_31 hP hd hε hε2 hσ hm hlow₁ hlow₂ t ht'
  have hRint : Integrable R :=
    ((hK₁.add hK₂).const_mul _).add ((hi₁.norm.add hi₂.norm).indicator hT2)
  have hmono : ∫ t, ‖charFunV F₁ t - charFunV F₂ t‖ ≤ ∫ t, R t :=
    integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hRint
      (Eventually.of_forall hpt)
  have hRval : ∫ t, R t = A * ((∫ t, Real.exp (-(b * covQuad F₁ t) / 2)) +
      ∫ t, Real.exp (-(b * covQuad F₂ t) / 2)) +
      ((∫ t in LC_T2 d τ κ, ‖charFunV F₁ t‖) + ∫ t in LC_T2 d τ κ, ‖charFunV F₂ t‖) := by
    have hI1 : Integrable (fun t => A * (Real.exp (-(b * covQuad F₁ t) / 2) +
        Real.exp (-(b * covQuad F₂ t) / 2))) := (hK₁.add hK₂).const_mul _
    have hI2 : Integrable (fun t => (LC_T2 d τ κ).indicator
        (fun t => ‖charFunV F₁ t‖ + ‖charFunV F₂ t‖) t) :=
      (hi₁.norm.add hi₂.norm).indicator hT2
    rw [hR]; beta_reduce
    rw [integral_add hI1 hI2, integral_const_mul, integral_add hK₁ hK₂, integral_indicator hT2,
      integral_add hi₁.norm.integrableOn hi₂.norm.integrableOn]
  have hG₁ : ((2 * Real.pi) ^ d)⁻¹ * ∫ t, Real.exp (-(b * covQuad F₁ t) / 2) =
      gaNorm (fun t => b * covQuad F₁ t) := rfl
  have hG₂ : ((2 * Real.pi) ^ d)⁻¹ * ∫ t, Real.exp (-(b * covQuad F₂ t) / 2) =
      gaNorm (fun t => b * covQuad F₂ t) := rfl
  have hn₁ := GA_gaNorm_nonneg (covQuad F₁)
  have hn₂ := GA_gaNorm_nonneg (covQuad F₂)
  calc ((2 * Real.pi) ^ d)⁻¹ * ∫ t, ‖charFunV F₁ t - charFunV F₂ t‖
      ≤ ((2 * Real.pi) ^ d)⁻¹ * ∫ t, R t := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = A * ((((2 * Real.pi) ^ d)⁻¹ * ∫ t, Real.exp (-(b * covQuad F₁ t) / 2)) +
          ((2 * Real.pi) ^ d)⁻¹ * ∫ t, Real.exp (-(b * covQuad F₂ t) / 2)) +
        ((((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖charFunV F₁ t‖) +
          ((2 * Real.pi) ^ d)⁻¹ * ∫ t in LC_T2 d τ κ, ‖charFunV F₂ t‖) := by
        rw [hRval]; ring
    _ ≤ A * (√2 * gaNorm (covQuad F₁) + √2 * gaNorm (covQuad F₂)) + (B₁ + B₂) := by
        rw [hG₁, hG₂]; gcongr <;> [exact hgN hQ₁; exact hgN hQ₂]
    _ ≤ _ := by
        have h2 := LC_sqrt2_le
        have e : A * (√2 * gaNorm (covQuad F₁) + √2 * gaNorm (covQuad F₂)) =
            (1152 * √2) * (d * (ε ^ 2 + d * τ ^ 2 / σ ^ 2)) *
              (gaNorm (covQuad F₁) + gaNorm (covQuad F₂)) := by rw [hA]; ring
        have h0 : 0 ≤ (d * (ε ^ 2 + d * τ ^ 2 / σ ^ 2)) *
            (gaNorm (covQuad F₁) + gaNorm (covQuad F₂)) := by positivity
        have h3 : 1152 * √2 ≤ 1700 := by linarith
        rw [e]
        nlinarith

/-! ## Bridges from `A*`-type (lintegral) tail bounds -/

theorem LC_norm_le_enorm2 (t : Vec d) : ‖t‖ ≤ enorm2 t := by
  refine (pi_norm_le_iff_of_nonneg (ClassA_enorm2_nonneg t)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i))

/-- integrability from a finite tail integral on `T₂` and a bound on the bounded set `T₁`
(e.g. `|F̂| ≤ 1`, or `|⟨t,v⟩F̂(t)| ≤ ‖v‖κ/(τd)`). -/
theorem LC_integrable_of_tail {f : Vec d → ℂ} {τ κ M : ℝ} (hτ : 0 < τ) (hd : 0 < d)
    (hf : AEStronglyMeasurable f) (hM : ∀ t, enorm2 t * τ * d < κ → ‖f t‖ ≤ M)
    (htail : ∫⁻ t in LC_T2 d τ κ, ‖f t‖ₑ < ⊤) : Integrable f := by
  have hs := LC_T2_meas (d := d) τ κ
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : IntegrableOn f (LC_T2 d τ κ) := ⟨hf.restrict, htail⟩
  have hsub : (LC_T2 d τ κ)ᶜ ⊆ Metric.closedBall (0 : Vec d) (κ / (τ * d)) := by
    intro t ht
    simp only [LC_T2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at ht
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (LC_norm_le_enorm2 t).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have : enorm2 t * (τ * d) = enorm2 t * τ * d := by ring
    linarith
  have hfin : volume ((LC_T2 d τ κ)ᶜ) < ⊤ :=
    (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have h2 : IntegrableOn f (LC_T2 d τ κ)ᶜ :=
    IntegrableOn.of_bound hfin hf.restrict M
      (ae_restrict_of_forall_mem hs.compl fun t ht => hM t (by
        simpa [LC_T2] using ht))
  have := h1.union h2
  rwa [Set.union_compl_self, integrableOn_univ] at this

/-- a lintegral tail bound `≤ ofReal((2π)^d X)` (the `A*` form) gives the Bochner form
`(2π)^{-d}∫_{T₂} |f| ≤ X` used in Lemmas 2.1 and 3.1. -/
theorem LC_tail_of_lintegral {f : Vec d → ℂ} {s : Set (Vec d)} {X : ℝ} (hX : 0 ≤ X)
    (hf : AEStronglyMeasurable f)
    (h : ∫⁻ t in s, ‖f t‖ₑ ≤ ENNReal.ofReal ((2 * Real.pi) ^ d * X)) :
    ((2 * Real.pi) ^ d)⁻¹ * ∫ t in s, ‖f t‖ ≤ X := by
  rw [integral_norm_eq_lintegral_eNorm hf.restrict]
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  rw [inv_mul_le_iff₀ hpos]
  exact h2

end Zaitsev.Z96
