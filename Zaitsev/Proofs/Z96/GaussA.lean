import Zaitsev.Defs

/-!
# Zaitsev (1996b), infrastructure WP-A: Gaussian integrals for general covariance (I2)
and the quadratic-form toolkit (I3)

Everything is phrased through quadratic forms `Q : Vec d → ℝ` (e.g. `Q = covQuad F`) and
* `gaNorm Q = (2π)^{-d} ∫ exp(-Q t / 2) dt`            (the normaliser `G_d(D)`),
* `gaQInv Q x = sup_u (2⟨u,x⟩ - Q u)`                    (`⟨D⁻¹x, x⟩`),
* `IsPDQuad Q` : `Q t = ⟨D t, t⟩` for a positive definite matrix `D`.
No determinants or square roots of `D` appear in statements.  Helper names are prefixed `GA_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Real

noncomputable section

namespace Zaitsev.Z96

variable {d : ℕ}

/-! ## Definitions -/

/-- the quadratic form `⟨D t, t⟩` of a matrix. -/
def gaQF (D : Matrix (Fin d) (Fin d) ℝ) (t : Vec d) : ℝ := dot (D.mulVec t) t

/-- the normaliser `G_d(Q) = (2π)^{-d} ∫ exp(-Q t / 2) dt`
(equals `(2π)^{-d/2} (det D)^{-1/2}` when `Q = ⟨D·,·⟩`, `D > 0`). -/
def gaNorm (Q : Vec d → ℝ) : ℝ := ((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-Q t / 2)

/-- the inverse quadratic form through the sup formula: `⟨D⁻¹x,x⟩ = sup_u (2⟨u,x⟩ - ⟨Du,u⟩)`. -/
def gaQInv (Q : Vec d → ℝ) (x : Vec d) : ℝ := ⨆ u : Vec d, (2 * dot u x - Q u)

/-- `Q` is the quadratic form of a positive definite matrix. -/
def IsPDQuad (Q : Vec d → ℝ) : Prop :=
  ∃ D : Matrix (Fin d) (Fin d) ℝ, D.PosDef ∧ ∀ t, Q t = gaQF D t

/-! ## Elementary linear algebra -/

theorem GA_dot_comm (u x : Vec d) : dot u x = dot x u := by
  unfold dot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem GA_dot_mulVec_symm {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.transpose = X) (u t : Vec d) :
    dot (X.mulVec u) t = dot u (X.mulVec t) := by
  have hs : ∀ i j, X j i = X i j := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.transpose_apply] using this
  simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs i j]; ring

open scoped MatrixOrder in
theorem GA_sqrt {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosDef) :
    ∃ X : Matrix (Fin d) (Fin d) ℝ, X.transpose = X ∧ X * X = D ∧ X.det ≠ 0 := by
  classical
  obtain ⟨X, hX, -, hXX⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hD.posSemidef.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hD.posSemidef.nonneg)
  have hT : X.transpose = X := by
    have := hX.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨X, hT, hXX, ?_⟩
  intro h0
  have := hD.det_pos
  rw [← hXX, Matrix.det_mul, h0, zero_mul] at this
  exact lt_irrefl _ this

theorem GA_qf_sq {D X : Matrix (Fin d) (Fin d) ℝ} (hT : X.transpose = X) (hXX : X * X = D)
    (t : Vec d) : gaQF D t = dot (X.mulVec t) (X.mulVec t) := by
  rw [gaQF, ← hXX, ← Matrix.mulVec_mulVec, GA_dot_mulVec_symm hT]

theorem GA_inv_symm {X : Matrix (Fin d) (Fin d) ℝ} (hT : X.transpose = X) :
    (X⁻¹).transpose = X⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hT]

theorem GA_mulVec_inv {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.det ≠ 0) (x : Vec d) :
    X.mulVec (X⁻¹.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX),
    Matrix.one_mulVec]

theorem GA_qf_inv {D X : Matrix (Fin d) (Fin d) ℝ} (hT : X.transpose = X) (hXX : X * X = D)
    (x : Vec d) : gaQF D⁻¹ x = dot (X⁻¹.mulVec x) (X⁻¹.mulVec x) := by
  have : D⁻¹ = X⁻¹ * X⁻¹ := by rw [← hXX, Matrix.mul_inv_rev]
  exact GA_qf_sq (GA_inv_symm hT) this.symm x

/-! ## Linear change of variables -/

/-- the measurable equivalence `t ↦ X t`. -/
def GA_mulVecEquiv (X : Matrix (Fin d) (Fin d) ℝ) (hX : X.det ≠ 0) : Vec d ≃ᵐ Vec d where
  toFun t := X.mulVec t
  invFun s := X⁻¹.mulVec s
  left_inv t := by
    simp only
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX),
      Matrix.one_mulVec]
  right_inv s := GA_mulVec_inv hX s
  measurable_toFun := (Matrix.toLin' X).continuous_of_finiteDimensional.measurable
  measurable_invFun := (Matrix.toLin' X⁻¹).continuous_of_finiteDimensional.measurable

theorem GA_map_mulVec (X : Matrix (Fin d) (Fin d) ℝ) (hX : X.det ≠ 0) :
    Measure.map (fun t : Vec d => X.mulVec t) volume =
      ENNReal.ofReal |X.det|⁻¹ • volume := by
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi hX
  rw [abs_inv] at this
  have e : (fun t : Vec d => X.mulVec t) = ⇑(Matrix.toLin' X) := by
    funext t; simp [Matrix.toLin'_apply]
  rw [e, this]

theorem GA_integral_comp_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Matrix (Fin d) (Fin d) ℝ) (hX : X.det ≠ 0) (g : Vec d → E) :
    ∫ t, g (X.mulVec t) = |X.det|⁻¹ • ∫ s, g s := by
  have h := (GA_mulVecEquiv X hX).measurableEmbedding.integral_map (μ := volume) g
  have h2 : ⇑(GA_mulVecEquiv X hX) = fun t : Vec d => X.mulVec t := rfl
  rw [h2, GA_map_mulVec X hX, integral_smul_measure] at h
  rw [← h, ENNReal.toReal_ofReal (by positivity)]

theorem GA_integrable_comp_mulVec {E : Type*} [NormedAddCommGroup E]
    (X : Matrix (Fin d) (Fin d) ℝ) (hX : X.det ≠ 0) {g : Vec d → E} (hg : Integrable g) :
    Integrable (fun t => g (X.mulVec t)) := by
  have h := (GA_mulVecEquiv X hX).measurableEmbedding.integrable_map_iff (μ := volume) (g := g)
  have h2 : ⇑(GA_mulVecEquiv X hX) = fun t : Vec d => X.mulVec t := rfl
  rw [h2, GA_map_mulVec X hX] at h
  exact h.1 (hg.smul_measure ENNReal.ofReal_ne_top)

/-! ## One-dimensional Gaussian integrals -/

theorem GA_pdf01 (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2; ring

theorem GA_int0 : ∫ r : ℝ, Real.exp (-(1 / 2) * r ^ 2) = √(2 * π) := by
  rw [integral_gaussian]; congr 1; ring

theorem GA_int1 : ∫ r : ℝ, r * Real.exp (-(1 / 2) * r ^ 2) = 0 := by
  have h := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  simp only [GA_pdf01, smul_eq_mul] at h
  have h' : ∫ x : ℝ, (√(2 * π))⁻¹ * (x * Real.exp (-(1 / 2) * x ^ 2)) = 0 := by
    rw [← h]; congr 1; ext x; ring
  rw [integral_const_mul] at h'
  have hne : (√(2 * π))⁻¹ ≠ 0 := by positivity
  exact (mul_eq_zero.mp h').resolve_left hne

theorem GA_int2 : ∫ r : ℝ, r * r * Real.exp (-(1 / 2) * r ^ 2) = √(2 * π) := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal,
    integral_gaussianReal_eq_integral_smul one_ne_zero] at hv
  simp only [GA_pdf01, smul_eq_mul, id, NNReal.coe_one] at hv
  have h' : ∫ x : ℝ, (√(2 * π))⁻¹ * (x * x * Real.exp (-(1 / 2) * x ^ 2)) =
      ∫ x : ℝ, (√(2 * π))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) * x ^ 2 := by
    congr 1; ext x; ring
  rw [hv, integral_const_mul] at h'
  have hpos : 0 < √(2 * π) := by positivity
  calc _ = √(2 * π) * ((√(2 * π))⁻¹ * ∫ r : ℝ, r * r * Real.exp (-(1 / 2) * r ^ 2)) := by
        field_simp
    _ = √(2 * π) := by rw [h', mul_one]

theorem GA_intg0 : Integrable fun r : ℝ => Real.exp (-(1 / 2) * r ^ 2) :=
  integrable_exp_neg_mul_sq (by norm_num)

theorem GA_intg1 : Integrable fun r : ℝ => r * Real.exp (-(1 / 2) * r ^ 2) :=
  integrable_mul_exp_neg_mul_sq (by norm_num)

theorem GA_intg2 : Integrable fun r : ℝ => r * r * Real.exp (-(1 / 2) * r ^ 2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  refine this.congr (ae_of_all _ fun r => ?_)
  simp only
  rw [Real.rpow_two, sq]

/-! ## Standard Gaussian integrals on `Vec d` -/

theorem GA_rpow_half {a : ℝ} (ha : 0 ≤ a) : a ^ ((d : ℝ) / 2) = √a ^ d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]; ring_nf

theorem GA_exp_sum (s : Vec d) :
    Real.exp (-dot s s / 2) = ∏ k, Real.exp (-(1 / 2) * s k ^ 2) := by
  rw [← Real.exp_sum]; congr 1
  simp only [dot]
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem GA_std_int : ∫ s : Vec d, Real.exp (-dot s s / 2) = √(2 * π) ^ d := by
  simp_rw [GA_exp_sum]
  rw [integral_fintype_prod_volume_eq_prod (f := fun _ r => Real.exp (-(1 / 2) * r ^ 2))]
  simp only [GA_int0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem GA_std_integrable : Integrable fun s : Vec d => Real.exp (-dot s s / 2) := by
  simp_rw [GA_exp_sum]
  exact Integrable.fintype_prod (f := fun _ r => Real.exp (-(1 / 2) * r ^ 2))
    (μ := fun _ => volume) (fun _ => GA_intg0)

/-- one-dimensional factors of `s i * s j * exp(-|s|²/2)`. -/
def GA_f (i j k : Fin d) (r : ℝ) : ℝ :=
  (if k = i then r else 1) * (if k = j then r else 1) * Real.exp (-(1 / 2) * r ^ 2)

theorem GA_prod_ij (i j : Fin d) (s : Vec d) :
    s i * s j * Real.exp (-dot s s / 2) = ∏ k, GA_f i j k (s k) := by
  rw [GA_exp_sum]
  simp only [GA_f, Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']

theorem GA_f_int (i j k : Fin d) : Integrable (GA_f i j k) := by
  unfold GA_f
  by_cases hi : k = i <;> by_cases hj : k = j
  · simp only [if_pos hi, if_pos hj]; exact GA_intg2
  · simp only [if_pos hi, if_neg hj, mul_one]; exact GA_intg1
  · simp only [if_neg hi, if_pos hj, one_mul]; exact GA_intg1
  · simp only [if_neg hi, if_neg hj, one_mul]; exact GA_intg0

theorem GA_mom_int (i j : Fin d) :
    Integrable fun s : Vec d => s i * s j * Real.exp (-dot s s / 2) := by
  simp_rw [GA_prod_ij]
  exact Integrable.fintype_prod (μ := fun _ => volume) (fun k => GA_f_int i j k)

theorem GA_mom_ij (i j : Fin d) :
    ∫ s : Vec d, s i * s j * Real.exp (-dot s s / 2) = if i = j then √(2 * π) ^ d else 0 := by
  simp_rw [GA_prod_ij]
  rw [integral_fintype_prod_volume_eq_prod]
  split_ifs with h
  · subst h
    rw [Finset.prod_congr rfl (g := fun _ => √(2 * π))]
    · simp
    intro k _
    by_cases hk : k = i
    · simp only [GA_f, if_pos hk]; exact GA_int2
    · simp only [GA_f, if_neg hk, one_mul]; exact GA_int0
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [GA_f, if_neg h, mul_one]; exact GA_int1

theorem GA_std_mom (w : Vec d) :
    ∫ s : Vec d, (dot s w) ^ 2 * Real.exp (-dot s s / 2) = √(2 * π) ^ d * dot w w := by
  have hexp : ∀ s : Vec d, (dot s w) ^ 2 * Real.exp (-dot s s / 2) =
      ∑ i, ∑ j, (w i * w j) * (s i * s j * Real.exp (-dot s s / 2)) := by
    intro s
    simp only [dot]
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [show (fun s : Vec d => (dot s w) ^ 2 * Real.exp (-dot s s / 2)) = fun s =>
      ∑ i, ∑ j, (w i * w j) * (s i * s j * Real.exp (-dot s s / 2)) from funext hexp]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (GA_mom_int i j).const_mul _]
  have : ∀ i, ∫ s : Vec d, ∑ j, (w i * w j) * (s i * s j * Real.exp (-dot s s / 2)) =
      w i * w i * √(2 * π) ^ d := by
    intro i
    rw [integral_finsetSum _ fun j _ => (GA_mom_int i j).const_mul _]
    simp_rw [integral_const_mul, GA_mom_ij, mul_ite, mul_zero]
    simp
  simp_rw [this]
  simp only [dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem GA_std_ft (y : Vec d) :
    ∫ s : Vec d, Complex.exp (-(Complex.I * (dot s y : ℂ)) - (dot s s : ℂ) / 2) =
      ((√(2 * π) ^ d * Real.exp (-dot y y / 2) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := Fin d) (b := (1 / 2 : ℂ))
    (by norm_num) (fun i => -Complex.I * (y i : ℂ))
  have e1 : ∀ s : Vec d, Complex.exp (-(Complex.I * (dot s y : ℂ)) - (dot s s : ℂ) / 2) =
      Complex.exp (-(1 / 2 : ℂ) * ∑ i, (s i : ℂ) ^ 2 + ∑ i, (-Complex.I * y i) * s i) := by
    intro s; congr 1; simp only [dot]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e1]
  rw [h]
  have e2 : (∑ i, (-Complex.I * (y i : ℂ)) ^ 2) / (4 * (1 / 2)) = ((-dot y y / 2 : ℝ) : ℂ) := by
    have : ∀ i, (-Complex.I * (y i : ℂ)) ^ 2 = -((y i : ℂ) * y i) := fun i => by
      linear_combination ((y i : ℂ)) ^ 2 * Complex.I_sq
    simp only [this, dot]; push_cast
    rw [Finset.sum_neg_distrib]; ring
  have e3 : (π / (1 / 2) : ℂ) ^ ((Fintype.card (Fin d) : ℂ) / 2) = ((√(2 * π) ^ d : ℝ) : ℂ) := by
    rw [Fintype.card_fin]
    have h1 : (π / (1 / 2) : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    have h2 : ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow (by positivity), GA_rpow_half (by positivity)]
  rw [e2, e3, Complex.ofReal_mul, Complex.ofReal_exp]

/-! ## General positive definite `D` (through a symmetric square root `X`) -/

theorem GA_int_X {D X : Matrix (Fin d) (Fin d) ℝ} (hT : X.transpose = X) (hXX : X * X = D)
    (hX : X.det ≠ 0) :
    ∫ t, Real.exp (-gaQF D t / 2) = |X.det|⁻¹ * √(2 * π) ^ d := by
  simp_rw [GA_qf_sq hT hXX]
  rw [GA_integral_comp_mulVec X hX (fun s => Real.exp (-dot s s / 2)), GA_std_int, smul_eq_mul]

theorem GA_integrable_X {D X : Matrix (Fin d) (Fin d) ℝ} (hT : X.transpose = X)
    (hXX : X * X = D) (hX : X.det ≠ 0) :
    Integrable fun t => Real.exp (-gaQF D t / 2) := by
  simp_rw [GA_qf_sq hT hXX]
  exact GA_integrable_comp_mulVec X hX (g := fun s => Real.exp (-dot s s / 2)) GA_std_integrable

theorem GA_dot_shift {X : Matrix (Fin d) (Fin d) ℝ} (hT : X.transpose = X) (hX : X.det ≠ 0)
    (t x : Vec d) : dot t x = dot (X.mulVec t) (X⁻¹.mulVec x) := by
  rw [GA_dot_mulVec_symm hT, GA_mulVec_inv hX]

theorem GA_ft_X {D X : Matrix (Fin d) (Fin d) ℝ} (hT : X.transpose = X) (hXX : X * X = D)
    (hX : X.det ≠ 0) (x : Vec d) :
    ∫ t, Complex.exp (-(Complex.I * (dot t x : ℂ)) - (gaQF D t : ℂ) / 2) =
      ((|X.det|⁻¹ * (√(2 * π) ^ d * Real.exp (-gaQF D⁻¹ x / 2)) : ℝ) : ℂ) := by
  simp_rw [GA_qf_sq hT hXX, GA_dot_shift hT hX _ x]
  rw [GA_integral_comp_mulVec X hX (fun s => Complex.exp (-(Complex.I *
      (dot s (X⁻¹.mulVec x) : ℂ)) - (dot s s : ℂ) / 2)), GA_std_ft, GA_qf_inv hT hXX,
    Complex.real_smul]
  simp only [Complex.ofReal_mul]

theorem GA_mom_X {D X : Matrix (Fin d) (Fin d) ℝ} (hT : X.transpose = X) (hXX : X * X = D)
    (hX : X.det ≠ 0) (v : Vec d) :
    ∫ t, (dot t v) ^ 2 * Real.exp (-gaQF D t / 2) =
      |X.det|⁻¹ * (√(2 * π) ^ d * gaQF D⁻¹ v) := by
  simp_rw [GA_qf_sq hT hXX, GA_dot_shift hT hX _ v]
  rw [GA_integral_comp_mulVec X hX (fun s => (dot s (X⁻¹.mulVec v)) ^ 2 *
      Real.exp (-dot s s / 2)), GA_std_mom, GA_qf_inv hT hXX, smul_eq_mul]

/-! ## The inverse form through the sup formula -/

theorem GA_two_dot_le (a b : Vec d) : 2 * dot a b - dot a a ≤ dot b b := by
  have h : 0 ≤ ∑ i, (a i - b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : ∑ i, (a i - b i) ^ 2 = dot a a - 2 * dot a b + dot b b := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem GA_qinv_le {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosDef) (u x : Vec d) :
    2 * dot u x - gaQF D u ≤ gaQF D⁻¹ x := by
  obtain ⟨X, hT, hXX, hX⟩ := GA_sqrt hD
  rw [GA_qf_sq hT hXX, GA_qf_inv hT hXX, GA_dot_shift hT hX u x]
  exact GA_two_dot_le _ _

theorem GA_qinv_attain {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosDef) (x : Vec d) :
    2 * dot (D⁻¹.mulVec x) x - gaQF D (D⁻¹.mulVec x) = gaQF D⁻¹ x := by
  obtain ⟨X, hT, hXX, hX⟩ := GA_sqrt hD
  have hD' : D⁻¹ = X⁻¹ * X⁻¹ := by rw [← hXX, Matrix.mul_inv_rev]
  have key : X.mulVec (D⁻¹.mulVec x) = X⁻¹.mulVec x := by
    rw [hD', ← Matrix.mulVec_mulVec, GA_mulVec_inv hX]
  rw [GA_qf_sq hT hXX, GA_qf_inv hT hXX, GA_dot_shift hT hX _ x, key]; ring

theorem GA_qinv_bdd {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosDef) (x : Vec d) :
    BddAbove (Set.range fun u : Vec d => 2 * dot u x - gaQF D u) :=
  ⟨gaQF D⁻¹ x, by rintro _ ⟨u, rfl⟩; exact GA_qinv_le hD u x⟩

/-- `⟨D⁻¹x, x⟩ = sup_u (2⟨u,x⟩ - ⟨Du,u⟩)` (I3). -/
theorem GA_qinv_eq {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.PosDef) (x : Vec d) :
    gaQInv (gaQF D) x = gaQF D⁻¹ x := by
  unfold gaQInv
  apply le_antisymm (ciSup_le fun u => GA_qinv_le hD u x)
  rw [← GA_qinv_attain hD x]
  exact le_ciSup (GA_qinv_bdd hD x) _

/-! ## Gaussian integrals for an `IsPDQuad` form (I2) -/

theorem GA_integrable {Q : Vec d → ℝ} (hQ : IsPDQuad Q) :
    Integrable fun t => Real.exp (-Q t / 2) := by
  obtain ⟨D, hD, hQD⟩ := hQ
  obtain ⟨X, hT, hXX, hX⟩ := GA_sqrt hD
  simp_rw [hQD]; exact GA_integrable_X hT hXX hX

theorem GA_gaNorm_pos {Q : Vec d → ℝ} (hQ : IsPDQuad Q) : 0 < gaNorm Q := by
  obtain ⟨D, hD, hQD⟩ := hQ
  obtain ⟨X, hT, hXX, hX⟩ := GA_sqrt hD
  have : Q = gaQF D := funext hQD
  subst this
  rw [gaNorm, GA_int_X hT hXX hX]
  have := abs_pos.mpr hX
  positivity

theorem GA_gaNorm_nonneg (Q : Vec d → ℝ) : 0 ≤ gaNorm Q := by
  unfold gaNorm
  exact mul_nonneg (by positivity) (integral_nonneg fun t => (Real.exp_pos _).le)

/-- **Gaussian Fourier transform** for a general positive definite form (I2(b), (2.12)):
`(2π)^{-d} ∫ e^{-i⟨t,x⟩ - Q(t)/2} dt = G_d(Q) e^{-⟨Q⁻¹x,x⟩/2}`. -/
theorem GA_fourier {Q : Vec d → ℝ} (hQ : IsPDQuad Q) (x : Vec d) :
    ((((2 * π) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ t, Complex.exp (-(Complex.I * (dot t x : ℂ)) - (Q t : ℂ) / 2) =
      ((gaNorm Q * Real.exp (-gaQInv Q x / 2) : ℝ) : ℂ) := by
  obtain ⟨D, hD, hQD⟩ := hQ
  obtain ⟨X, hT, hXX, hX⟩ := GA_sqrt hD
  have : Q = gaQF D := funext hQD
  subst this
  rw [GA_ft_X hT hXX hX, gaNorm, GA_int_X hT hXX hX, GA_qinv_eq hD]
  push_cast; ring

theorem GA_qinv_neg {Q : Vec d → ℝ} (hQ : IsPDQuad Q) (x : Vec d) :
    gaQInv Q (-x) = gaQInv Q x := by
  obtain ⟨D, hD, hQD⟩ := hQ
  have : Q = gaQF D := funext hQD
  subst this
  rw [GA_qinv_eq hD, GA_qinv_eq hD]
  simp [gaQF, Matrix.mulVec_neg, dot]

/-- **(2.15)**: `(2π)^{-d} ∫ ⟨t,v⟩² e^{-Q(t)/2} dt = G_d(Q) ⟨Q⁻¹v,v⟩`. -/
theorem GA_moment {Q : Vec d → ℝ} (hQ : IsPDQuad Q) (v : Vec d) :
    ((2 * π) ^ d)⁻¹ * ∫ t, (dot t v) ^ 2 * Real.exp (-Q t / 2) = gaNorm Q * gaQInv Q v := by
  obtain ⟨D, hD, hQD⟩ := hQ
  obtain ⟨X, hT, hXX, hX⟩ := GA_sqrt hD
  have : Q = gaQF D := funext hQD
  subst this
  rw [GA_mom_X hT hXX hX, gaNorm, GA_int_X hT hXX hX, GA_qinv_eq hD]
  ring

theorem GA_sq_expand (w s : Vec d) :
    (dot s w) ^ 2 * Real.exp (-dot s s / 2) =
      ∑ i, ∑ j, (w i * w j) * (s i * s j * Real.exp (-dot s s / 2)) := by
  simp only [dot]
  rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem GA_std_mom_integrable (w : Vec d) :
    Integrable fun s : Vec d => (dot s w) ^ 2 * Real.exp (-dot s s / 2) := by
  rw [show (fun s : Vec d => (dot s w) ^ 2 * Real.exp (-dot s s / 2)) = fun s =>
      ∑ i, ∑ j, (w i * w j) * (s i * s j * Real.exp (-dot s s / 2)) from
      funext (GA_sq_expand w)]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (GA_mom_int i j).const_mul _

theorem GA_moment_integrable {Q : Vec d → ℝ} (hQ : IsPDQuad Q) (v : Vec d) :
    Integrable fun t => (dot t v) ^ 2 * Real.exp (-Q t / 2) := by
  obtain ⟨D, hD, hQD⟩ := hQ
  obtain ⟨X, hT, hXX, hX⟩ := GA_sqrt hD
  simp_rw [hQD, GA_qf_sq hT hXX, GA_dot_shift hT hX _ v]
  exact GA_integrable_comp_mulVec X hX
    (g := fun s => (dot s (X⁻¹.mulVec v)) ^ 2 * Real.exp (-dot s s / 2))
    (GA_std_mom_integrable _)

/-! ## Scaling of the normaliser (I2(a), (e)) -/

theorem GA_qf_hom (D : Matrix (Fin d) (Fin d) ℝ) (a : ℝ) (t : Vec d) :
    gaQF D (a • t) = a ^ 2 * gaQF D t := by
  simp only [gaQF, Matrix.mulVec_smul, dot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem GA_isPDQuad_hom {Q : Vec d → ℝ} (hQ : IsPDQuad Q) (a : ℝ) (t : Vec d) :
    Q (a • t) = a ^ 2 * Q t := by
  obtain ⟨D, -, hQD⟩ := hQ
  rw [hQD, hQD, GA_qf_hom]

theorem GA_gaNorm_smul (Q : Vec d → ℝ) (hhom : ∀ (a : ℝ) t, Q (a • t) = a ^ 2 * Q t)
    {c : ℝ} (hc : 0 < c) : gaNorm (fun t => c * Q t) = (√c ^ d)⁻¹ * gaNorm Q := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Vec d)))
    (fun t : Vec d => Real.exp (-Q t / 2)) (√c)
  simp only [hhom, Real.sq_sqrt hc.le, Module.finrank_fin_fun] at h
  unfold gaNorm
  rw [h, smul_eq_mul, abs_of_pos (by positivity)]
  ring

theorem GA_integrable_smul {Q : Vec d → ℝ} (hhom : ∀ (a : ℝ) t, Q (a • t) = a ^ 2 * Q t)
    (hint : Integrable fun t => Real.exp (-Q t / 2)) {c : ℝ} (hc : 0 < c) :
    Integrable fun t => Real.exp (-(c * Q t) / 2) := by
  have := hint.comp_smul (μ := (volume : Measure (Vec d))) (R := √c) (by positivity)
  refine this.congr (ae_of_all _ fun t => ?_)
  show Real.exp (-Q (√c • t) / 2) = _
  rw [hhom, Real.sq_sqrt hc.le]

theorem GA_num_lo {ε : ℝ} (hε0 : 0 ≤ ε) : Real.exp (-(d * ε)) ≤ (√(1 + ε) ^ d)⁻¹ := by
  rw [← inv_pow, neg_mul_eq_mul_neg, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ d
  rw [Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  rw [Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add]
  linarith [Real.add_one_le_exp (ε + ε)]

theorem GA_num_hi {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    (√(1 - ε) ^ d)⁻¹ ≤ Real.exp (d * ε) := by
  rw [← inv_pow, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have h1 : 1 ≤ (1 - ε) * Real.exp (2 * ε) := by
    nlinarith [Real.add_one_le_exp (2 * ε)]
  have h2 : Real.exp (-ε) ^ 2 ≤ 1 - ε := by
    rw [sq, ← Real.exp_add]
    calc Real.exp (-ε + -ε) = Real.exp (-ε + -ε) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-ε + -ε) * ((1 - ε) * Real.exp (2 * ε)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (1 - ε) * (Real.exp (-ε + -ε) * Real.exp (2 * ε)) := by ring
      _ = 1 - ε := by rw [← Real.exp_add, show -ε + -ε + 2 * ε = 0 by ring, Real.exp_zero, mul_one]
  have h3 : Real.exp (-ε) ≤ √(1 - ε) := (Real.le_sqrt (Real.exp_pos _).le (by linarith)).mpr h2
  have h4 : 0 < √(1 - ε) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.exp_neg] at h3
  calc (√(1 - ε))⁻¹ ≤ ((Real.exp ε)⁻¹)⁻¹ := inv_anti₀ (by positivity) h3
    _ = Real.exp ε := inv_inv _

/-- **I2(a) scaling**: if `(1-ε)Q ≤ Q' ≤ (1+ε)Q` with `0 ≤ ε ≤ 1/2`, then
`e^{-dε} G(Q) ≤ G(Q') ≤ e^{dε} G(Q)`.  `Q` only needs to be 2-homogeneous with
`e^{-Q/2}` integrable (e.g. `IsPDQuad Q`); `Q'` only needs to be measurable. -/
theorem GA_scaling {Q Q' : Vec d → ℝ} (hhom : ∀ (a : ℝ) t, Q (a • t) = a ^ 2 * Q t)
    (hint : Integrable fun t => Real.exp (-Q t / 2))
    (hm : AEStronglyMeasurable (fun t => Real.exp (-Q' t / 2)))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hlo : ∀ t, (1 - ε) * Q t ≤ Q' t) (hhi : ∀ t, Q' t ≤ (1 + ε) * Q t) :
    Real.exp (-(d * ε)) * gaNorm Q ≤ gaNorm Q' ∧ gaNorm Q' ≤ Real.exp (d * ε) * gaNorm Q := by
  have i1 := GA_integrable_smul hhom hint (c := 1 - ε) (by linarith)
  have i2 := GA_integrable_smul hhom hint (c := 1 + ε) (by linarith)
  have i' : Integrable fun t => Real.exp (-Q' t / 2) := by
    refine i1.mono' hm (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hlo t])
  have m1 : ∫ t, Real.exp (-((1 + ε) * Q t) / 2) ≤ ∫ t, Real.exp (-Q' t / 2) :=
    integral_mono i2 i' fun t => Real.exp_le_exp.mpr (by linarith [hhi t])
  have m2 : ∫ t, Real.exp (-Q' t / 2) ≤ ∫ t, Real.exp (-((1 - ε) * Q t) / 2) :=
    integral_mono i' i1 fun t => Real.exp_le_exp.mpr (by linarith [hlo t])
  have s1 := GA_gaNorm_smul Q hhom (c := 1 + ε) (by linarith)
  have s2 := GA_gaNorm_smul Q hhom (c := 1 - ε) (by linarith)
  have hG := GA_gaNorm_nonneg Q
  have hP : (0 : ℝ) ≤ ((2 * π) ^ d)⁻¹ := by positivity
  simp only [gaNorm] at s1 s2 hG ⊢
  constructor
  · calc Real.exp (-(d * ε)) * (((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-Q t / 2))
        ≤ (√(1 + ε) ^ d)⁻¹ * (((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-Q t / 2)) :=
          mul_le_mul_of_nonneg_right (GA_num_lo hε0) hG
      _ = ((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-((1 + ε) * Q t) / 2) := s1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left m1 hP
  · calc ((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-Q' t / 2)
        ≤ ((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-((1 - ε) * Q t) / 2) :=
          mul_le_mul_of_nonneg_left m2 hP
      _ = (√(1 - ε) ^ d)⁻¹ * (((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-Q t / 2)) := s2
      _ ≤ _ := mul_le_mul_of_nonneg_right (GA_num_hi hε0 hε) hG

theorem GA_dot_hom (a : ℝ) (t : Vec d) : dot (a • t) (a • t) = a ^ 2 * dot t t := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem GA_enorm2_sq (t : Vec d) : enorm2 t ^ 2 = dot t t := by
  rw [enorm2, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => sq _

/-- **I2(e)** `G_d(σ²I) = (2πσ²)^{-d/2}`. -/
theorem GA_gaNorm_scalar {σ : ℝ} (hσ : 0 < σ) :
    gaNorm (fun t : Vec d => σ ^ 2 * dot t t) = (√(2 * π) ^ d * σ ^ d)⁻¹ := by
  rw [GA_gaNorm_smul (fun t => dot t t) GA_dot_hom (by positivity)]
  unfold gaNorm
  rw [GA_std_int, Real.sqrt_sq hσ.le]
  set s := √(2 * π) with hs
  have hs2 : 2 * π = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  rw [hs2]
  have : 0 < s := by positivity
  field_simp
  ring

theorem GA_gaNorm_scalar' {σ : ℝ} (hσ : 0 < σ) :
    gaNorm (fun t : Vec d => σ ^ 2 * enorm2 t ^ 2) =
      ((2 * π) ^ ((d : ℝ) / 2) * σ ^ d)⁻¹ := by
  simp_rw [GA_enorm2_sq]
  rw [GA_gaNorm_scalar hσ, GA_rpow_half (by positivity)]

/-! ## The Gaussian tail (2.14) -/

theorem GA_enorm2_continuous : Continuous fun t : Vec d => enorm2 t := by
  unfold enorm2; fun_prop

/-- general tail: on `{‖t‖ ≥ r}`, `(2π)^{-d} ∫ e^{-Q/2} ≤ 2^{d/2} e^{-σ²r²/4} G(Q)` when
`Q(t) ≥ σ²‖t‖²`. -/
theorem GA_tail_gen {Q : Vec d → ℝ} (hhom : ∀ (a : ℝ) t, Q (a • t) = a ^ 2 * Q t)
    (hint : Integrable fun t => Real.exp (-Q t / 2)) {σ r : ℝ}
    (hlow : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ Q t) (hr : 0 ≤ r) :
    ((2 * π) ^ d)⁻¹ * ∫ t in {t : Vec d | r ≤ enorm2 t}, Real.exp (-Q t / 2) ≤
      √2 ^ d * Real.exp (-(σ ^ 2 * r ^ 2) / 4) * gaNorm Q := by
  have i4 := GA_integrable_smul hhom hint (c := 1 / 2) (by norm_num)
  have hS : MeasurableSet {t : Vec d | r ≤ enorm2 t} :=
    measurableSet_le measurable_const GA_enorm2_continuous.measurable
  set c := Real.exp (-(σ ^ 2 * r ^ 2) / 4) with hc
  have h1 : ∫ t in {t : Vec d | r ≤ enorm2 t}, Real.exp (-Q t / 2) ≤
      ∫ t in {t : Vec d | r ≤ enorm2 t}, c * Real.exp (-(1 / 2 * Q t) / 2) := by
    refine setIntegral_mono_on hint.integrableOn (i4.const_mul _).integrableOn hS fun t ht => ?_
    have ht' : r ≤ enorm2 t := ht
    have hr2 : r ^ 2 ≤ enorm2 t ^ 2 := pow_le_pow_left₀ hr ht' 2
    have : σ ^ 2 * r ^ 2 ≤ Q t :=
      le_trans (mul_le_mul_of_nonneg_left hr2 (sq_nonneg σ)) (hlow t)
    rw [hc, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 : ∫ t in {t : Vec d | r ≤ enorm2 t}, c * Real.exp (-(1 / 2 * Q t) / 2) ≤
      ∫ t, c * Real.exp (-(1 / 2 * Q t) / 2) :=
    setIntegral_le_integral (i4.const_mul _) (ae_of_all _ fun t => by positivity)
  have s := GA_gaNorm_smul Q hhom (c := 1 / 2) (by norm_num)
  have hsq : (√(1 / 2 : ℝ) ^ d)⁻¹ = √2 ^ d := by
    rw [← inv_pow, one_div, Real.sqrt_inv, inv_inv]
  rw [hsq] at s
  simp only [gaNorm] at s ⊢
  have h3 : ∫ t, c * Real.exp (-(1 / 2 * Q t) / 2) = c * ∫ t, Real.exp (-(1 / 2 * Q t) / 2) :=
    integral_const_mul _ _
  have hP : (0 : ℝ) < ((2 * π) ^ d)⁻¹ := by positivity
  calc ((2 * π) ^ d)⁻¹ * ∫ t in {t : Vec d | r ≤ enorm2 t}, Real.exp (-Q t / 2)
      ≤ ((2 * π) ^ d)⁻¹ * (c * ∫ t, Real.exp (-(1 / 2 * Q t) / 2)) :=
        mul_le_mul_of_nonneg_left ((h1.trans h2).trans_eq h3) hP.le
    _ = c * (((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-(1 / 2 * Q t) / 2)) := by ring
    _ = c * (√2 ^ d * (((2 * π) ^ d)⁻¹ * ∫ t, Real.exp (-Q t / 2))) := by rw [s]
    _ = _ := by ring

theorem GA_sqrt_two_le : √2 ≤ Real.exp (1 / 2) := by
  rw [Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add]
  norm_num
  linarith [Real.exp_one_gt_d9]

/-- **(2.14)** with a region constant `κ`: if `Q(t) ≥ σ²‖t‖²` and `x := τ d^{3/2}/σ ≤ κ/2`, then
`(2π)^{-d} ∫_{‖t‖τd ≥ κ} e^{-Q/2} dt ≤ 8 (x/κ)² G(Q)`. -/
theorem GA_tail {Q : Vec d → ℝ} (hhom : ∀ (a : ℝ) t, Q (a • t) = a ^ 2 * Q t)
    (hint : Integrable fun t => Real.exp (-Q t / 2)) {σ τ κ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hκ : 0 < κ) (hlow : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ Q t)
    (hsmall : τ * d * √d / σ ≤ κ / 2) :
    ((2 * π) ^ d)⁻¹ * ∫ t in {t : Vec d | κ ≤ enorm2 t * τ * d}, Real.exp (-Q t / 2) ≤
      8 * (τ * d * √d / σ) ^ 2 / κ ^ 2 * gaNorm Q := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : {t : Vec 0 | κ ≤ enorm2 t * τ * ((0 : ℕ) : ℝ)} = ∅ := by
      ext t; simp only [Nat.cast_zero, mul_zero, Set.mem_setOf_eq, Set.mem_empty_iff_false,
        iff_false, not_le]; exact hκ
    rw [this, Measure.restrict_empty, integral_zero_measure, mul_zero]
    simp
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hτd : 0 < τ * d := by positivity
  have hset : {t : Vec d | κ ≤ enorm2 t * τ * d} = {t : Vec d | κ / (τ * d) ≤ enorm2 t} := by
    ext t; simp only [Set.mem_setOf_eq]; rw [div_le_iff₀ hτd, mul_assoc]
  rw [hset]
  refine (GA_tail_gen hhom hint hlow (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (GA_gaNorm_nonneg Q)
  -- numerics
  set B := σ ^ 2 * κ ^ 2 / (4 * τ ^ 2 * d ^ 3) with hB
  have hBpos : 0 < B := by positivity
  have hsd : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hdpos.le
  have hx2 : (τ * d * √d / σ) ^ 2 = τ ^ 2 * d ^ 3 / σ ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, hsd]; ring
  have hB1 : 1 ≤ B := by
    have h0 : 0 ≤ τ * d * √d / σ := by positivity
    have := pow_le_pow_left₀ h0 hsmall 2
    rw [hx2, div_pow, div_le_iff₀ (by positivity)] at this
    rw [hB, le_div_iff₀ (by positivity)]
    nlinarith
  have hA : -(σ ^ 2 * (κ / (τ * d)) ^ 2) / 4 = -(d * B) := by
    rw [hB]; field_simp
  have hR : 8 * (τ * d * √d / σ) ^ 2 / κ ^ 2 = 2 / B := by
    rw [hx2, hB]; field_simp; ring
  rw [hA, hR]
  have e1 : √2 ^ d ≤ Real.exp (d * (1 / 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) GA_sqrt_two_le d
  have e2 : Real.exp (d * (1 / 2)) * Real.exp (-(d * B)) ≤ Real.exp (-(B / 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have e3 : Real.exp (-(B / 2)) ≤ 2 / B := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp (B / 2)]
  calc √2 ^ d * Real.exp (-(d * B)) ≤ Real.exp (d * (1 / 2)) * Real.exp (-(d * B)) :=
        mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
    _ ≤ _ := e2.trans e3

/-- (2.14) in the form of 1996b: the tail is `≤ (4/κ) x G(Q)`, `x = τd^{3/2}/σ ≤ κ/2`. -/
theorem GA_tail' {Q : Vec d → ℝ} (hhom : ∀ (a : ℝ) t, Q (a • t) = a ^ 2 * Q t)
    (hint : Integrable fun t => Real.exp (-Q t / 2)) {σ τ κ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hκ : 0 < κ) (hlow : ∀ t, σ ^ 2 * enorm2 t ^ 2 ≤ Q t)
    (hsmall : τ * d * √d / σ ≤ κ / 2) :
    ((2 * π) ^ d)⁻¹ * ∫ t in {t : Vec d | κ ≤ enorm2 t * τ * d}, Real.exp (-Q t / 2) ≤
      4 * (τ * d * √d / σ) / κ * gaNorm Q := by
  refine (GA_tail hhom hint hσ hτ hκ hlow hsmall).trans
    (mul_le_mul_of_nonneg_right ?_ (GA_gaNorm_nonneg Q))
  set x := τ * d * √d / σ
  have hx : 0 ≤ x := by positivity
  rw [div_le_div_iff₀ (by positivity) hκ]
  nlinarith [mul_nonneg (mul_nonneg hx hκ.le) (by linarith : (0 : ℝ) ≤ κ - 2 * x)]

/-! ## Loewner comparison of inverse forms, `κ_dd` (I3) -/

theorem GA_scaled_le {Q : Vec d → ℝ} (hhom : ∀ (a : ℝ) t, Q (a • t) = a ^ 2 * Q t) {x : Vec d}
    {M : ℝ} (hle : ∀ u, 2 * dot u x - Q u ≤ M) {c : ℝ} (hc : 0 < c) (u : Vec d) :
    2 * dot u x - c * Q u ≤ c⁻¹ * M := by
  have h := hle (c • u)
  rw [hhom] at h
  have hd : dot (c • u) x = c * dot u x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd] at h
  calc 2 * dot u x - c * Q u = c⁻¹ * (2 * (c * dot u x) - c ^ 2 * Q u) := by
        field_simp
    _ ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)

/-- **Loewner comparison passes to inverses**: `aQ ≤ Q' ≤ bQ` implies
`b⁻¹⟨Q⁻¹x,x⟩ ≤ ⟨Q'⁻¹x,x⟩ ≤ a⁻¹⟨Q⁻¹x,x⟩` (inverses through the sup formula). -/
theorem GA_loewner {Q Q' : Vec d → ℝ} (hQ : IsPDQuad Q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ u, a * Q u ≤ Q' u) (hhi : ∀ u, Q' u ≤ b * Q u) (x : Vec d) :
    b⁻¹ * gaQInv Q x ≤ gaQInv Q' x ∧ gaQInv Q' x ≤ a⁻¹ * gaQInv Q x := by
  obtain ⟨D, hD, hQD⟩ := hQ
  have : Q = gaQF D := funext hQD
  subst this
  rw [GA_qinv_eq hD]
  have hhom := GA_qf_hom D
  have hup : ∀ u, 2 * dot u x - Q' u ≤ a⁻¹ * gaQF D⁻¹ x := fun u =>
    le_trans (by linarith [hlo u]) (GA_scaled_le hhom (GA_qinv_le hD · x) ha u)
  have hbdd : BddAbove (Set.range fun u : Vec d => 2 * dot u x - Q' u) :=
    ⟨_, by rintro _ ⟨u, rfl⟩; exact hup u⟩
  refine ⟨?_, ciSup_le hup⟩
  refine le_ciSup_of_le hbdd (b⁻¹ • D⁻¹.mulVec x) ?_
  have hu := hhi (b⁻¹ • D⁻¹.mulVec x)
  rw [hhom] at hu
  have hd : dot (b⁻¹ • D⁻¹.mulVec x) x = b⁻¹ * dot (D⁻¹.mulVec x) x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hd]
  have hatt := GA_qinv_attain hD x
  have e : b * (b⁻¹ ^ 2 * gaQF D (D⁻¹.mulVec x)) = b⁻¹ * gaQF D (D⁻¹.mulVec x) := by
    field_simp
  rw [← hatt]
  nlinarith

/-- the `(1 ± ε)` form of the Loewner comparison. -/
theorem GA_loewner_eps {Q Q' : Vec d → ℝ} (hQ : IsPDQuad Q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : ∀ u, (1 - ε) * Q u ≤ Q' u) (hhi : ∀ u, Q' u ≤ (1 + ε) * Q u) (x : Vec d) :
    (1 + ε)⁻¹ * gaQInv Q x ≤ gaQInv Q' x ∧ gaQInv Q' x ≤ (1 - ε)⁻¹ * gaQInv Q x :=
  GA_loewner hQ (by linarith) (by linarith) hlo hhi x

theorem GA_qinv_dot (x : Vec d) : gaQInv (fun u => dot u u) x = dot x x := by
  have h1 : (fun u : Vec d => dot u u) = gaQF 1 := by
    funext u; simp [gaQF]
  rw [h1, GA_qinv_eq Matrix.PosDef.one, inv_one]; simp [gaQF]

theorem GA_isPDQuad_dot : IsPDQuad (fun u : Vec d => dot u u) :=
  ⟨1, Matrix.PosDef.one, fun u => by simp [gaQF]⟩

/-- **`κ_dd` bound** (replacement of (6.16)/(7.32)): if `(1-ε)σ²‖u‖² ≤ Q'(u) ≤ (1+ε)σ²‖u‖²`,
then `⟨Q'⁻¹x,x⟩` is within the factors `(1±ε)⁻¹` of `‖x‖²/σ²`. -/
theorem GA_kappa {Q' : Vec d → ℝ} {σ ε : ℝ} (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : ∀ u, (1 - ε) * (σ ^ 2 * dot u u) ≤ Q' u)
    (hhi : ∀ u, Q' u ≤ (1 + ε) * (σ ^ 2 * dot u u)) (x : Vec d) :
    (1 + ε)⁻¹ * (dot x x / σ ^ 2) ≤ gaQInv Q' x ∧
      gaQInv Q' x ≤ (1 - ε)⁻¹ * (dot x x / σ ^ 2) := by
  have h := GA_loewner GA_isPDQuad_dot (a := (1 - ε) * σ ^ 2) (b := (1 + ε) * σ ^ 2)
    (by have : 0 < 1 - ε := by linarith
        positivity) (by positivity)
    (fun u => by have := hlo u; linarith) (fun u => by have := hhi u; linarith) x
  rw [GA_qinv_dot] at h
  constructor
  · calc (1 + ε)⁻¹ * (dot x x / σ ^ 2) = ((1 + ε) * σ ^ 2)⁻¹ * dot x x := by
          field_simp
      _ ≤ _ := h.1
  · calc gaQInv Q' x ≤ ((1 - ε) * σ ^ 2)⁻¹ * dot x x := h.2
      _ = _ := by
          have : 1 - ε ≠ 0 := by linarith
          field_simp

/-- `|κ_dd - σ⁻²| ≤ 2εσ⁻²` for a unit vector and `ε ≤ 1/2`. -/
theorem GA_kappa_abs {Q' : Vec d → ℝ} {σ ε : ℝ} (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hlo : ∀ u, (1 - ε) * (σ ^ 2 * dot u u) ≤ Q' u)
    (hhi : ∀ u, Q' u ≤ (1 + ε) * (σ ^ 2 * dot u u)) {x : Vec d} (hx : dot x x = 1) :
    |gaQInv Q' x - (σ ^ 2)⁻¹| ≤ 2 * ε * (σ ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := GA_kappa hσ hε0 (by linarith) hlo hhi x
  rw [hx, one_div] at h1 h2
  have hs : 0 < (σ ^ 2)⁻¹ := by positivity
  have a1 : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_le_comm₀ (by linarith) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have a2 : 1 - ε ≤ (1 + ε)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) (by linarith), inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith
  rw [abs_le]; constructor
  · nlinarith [mul_le_mul_of_nonneg_right a2 hs.le]
  · nlinarith [mul_le_mul_of_nonneg_right a1 hs.le]

/-! ## Polarization (I3) -/

/-! ## Covariance matrix of a measure (I3) -/

/-- the covariance matrix `cov F`. -/
def gaCovMat {d : ℕ} (F : Measure (Vec d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => covEntry F i j

theorem GA_covQuad_eq {F : Measure (Vec d)} [IsProbabilityMeasure F]
    (hF : ∀ i, MemLp (fun x : Vec d => x i) 2 F) (v : Vec d) :
    covQuad F v = gaQF (gaCovMat F) v := by
  have hint : ∀ i, Integrable (fun x : Vec d => x i) F := fun i => (hF i).integrable one_le_two
  have hm : ∫ y, dot v y ∂F = ∑ i, v i * meanV F i := by
    simp only [dot, meanV]
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hL2 : ∀ i, MemLp (fun x : Vec d => x i - meanV F i) 2 F :=
    fun i => (hF i).sub (memLp_const _)
  have hprod : ∀ i j, Integrable (fun x : Vec d => (x i - meanV F i) * (x j - meanV F j)) F :=
    fun i j => (hL2 i).integrable_mul (hL2 j)
  unfold covQuad
  rw [hm]
  have hexp : ∀ x : Vec d, (dot v x - ∑ i, v i * meanV F i) ^ 2 =
      ∑ i, ∑ j, (v i * v j) * ((x i - meanV F i) * (x j - meanV F j)) := by
    intro x
    have : dot v x - ∑ i, v i * meanV F i = ∑ i, v i * (x i - meanV F i) := by
      simp only [dot, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hprod i j).const_mul _]
  simp only [gaQF, gaCovMat, dot, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hprod i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, covEntry]
  ring

theorem GA_dot_self_pos {x : Vec d} (hx : x ≠ 0) : 0 < dot x x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  unfold dot
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- the covariance matrix is positive definite when its minimal eigenvalue (the infimum of the
Rayleigh quotient) is `≥ σ² > 0`. -/
theorem GA_covMat_posDef {F : Measure (Vec d)} [IsProbabilityMeasure F]
    (hF : ∀ i, MemLp (fun x : Vec d => x i) 2 F) {σ : ℝ} (hσ : 0 < σ)
    (hlow : ∀ v, σ ^ 2 * dot v v ≤ covQuad F v) : (gaCovMat F).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, gaCovMat, covEntry]
    congr 1; ext x; ring
  · have := hlow x
    rw [GA_covQuad_eq hF] at this
    have h2 : star x ⬝ᵥ (gaCovMat F).mulVec x = gaQF (gaCovMat F) x := by
      rw [star_trivial, gaQF]; exact dotProduct_comm _ _
    rw [h2]
    have := GA_dot_self_pos hx
    nlinarith [sq_pos_of_pos hσ]

/-! ## Norms and Rayleigh lower bounds (I3) -/

/-! ## Block-diagonal forms: the normaliser factors (I2(e)) -/

theorem GA_piFinSuccAbove_last (x : Vec (d + 1)) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d) x =
      (x (Fin.last d), Fin.init x) := by
  show (x (Fin.last d), Fin.removeNth (Fin.last d) x) = _
  congr 1
  funext j
  simp [Fin.removeNth, Fin.init]

/-- one-dimensional normaliser: `(2π)⁻¹ ∫ e^{-c r²/2} dr = (2π)⁻¹ √(2π/c)`. -/
theorem GA_int_1d {c : ℝ} (hc : 0 < c) :
    ∫ r : ℝ, Real.exp (-(c * r ^ 2) / 2) = √(2 * π / c) := by
  have := integral_gaussian (c / 2)
  rw [show π / (c / 2) = 2 * π / c by field_simp] at this
  rw [← this]; congr 1; ext r; congr 1; ring

end Zaitsev.Z96
