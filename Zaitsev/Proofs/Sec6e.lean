import Zaitsev.Proofs.Sec6d

/-!
# Zaitsev (1998), Section 6 (part e): Lemma 6.5 b), (6.18), and the assembly of Lemma 6.5

Helpers are prefixed `Z6e_`.  See `Sec6c_notes.md` (Gap 2).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Zaitsev.Proved

/-! ## Step 1a: the pairing map `R` on `Vec j`, `j ≤ d + d` -/

/-- `(R t)_a = t_a + t_{a+d}` if `a + d < j`, `t_{a-d} - t_a` if `d ≤ a`, `t_a` otherwise. -/
def Z6e_Rf (d j : ℕ) (t : Vec j) : Vec j := fun a =>
  if h1 : (a : ℕ) + d < j then t a + t ⟨a + d, h1⟩
  else if h2 : d ≤ (a : ℕ) then t ⟨a - d, by omega⟩ - t a
  else t a

def Z6e_R (d j : ℕ) : Vec j →ₗ[ℝ] Vec j where
  toFun := Z6e_Rf d j
  map_add' x y := by
    funext a; simp only [Z6e_Rf, Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    funext a; simp only [Z6e_Rf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem Z6e_R_apply (d j : ℕ) (t : Vec j) : Z6e_R d j t = Z6e_Rf d j t := rfl

/-- the diagonal of `R ∘ R`. -/
def Z6e_c (d j : ℕ) (a : Fin j) : ℝ :=
  if (a : ℕ) + d < j then 2 else if d ≤ (a : ℕ) then 2 else 1

theorem Z6e_RR {d j : ℕ} (hj : j ≤ d + d) (t : Vec j) (a : Fin j) :
    Z6e_Rf d j (Z6e_Rf d j t) a = Z6e_c d j a * t a := by
  unfold Z6e_c
  by_cases h1 : (a : ℕ) + d < j
  · have h2 : ¬ ((a : ℕ) + d + d < j) := by omega
    have e : (⟨(a : ℕ) + d - d, by omega⟩ : Fin j) = a := Fin.ext (by simp)
    simp only [Z6e_Rf, dif_pos h1, if_pos h1, Fin.val_mk, dif_neg h2,
      dif_pos (show d ≤ (a : ℕ) + d by omega), e]
    ring
  · by_cases h2 : d ≤ (a : ℕ)
    · have h3 : (a : ℕ) - d + d < j := by omega
      have e : (⟨(a : ℕ) - d + d, h3⟩ : Fin j) = a := Fin.ext (by simp; omega)
      simp only [Z6e_Rf, dif_neg h1, if_neg h1, dif_pos h2, if_pos h2, Fin.val_mk, dif_pos h3, e]
      ring
    · simp only [Z6e_Rf, dif_neg h1, if_neg h1, dif_neg h2, if_neg h2]
      ring

theorem Z6e_det {d j : ℕ} (hj : j ≤ d + d) : 1 ≤ |LinearMap.det (Z6e_R d j)| := by
  have hcomp : (Z6e_R d j).comp (Z6e_R d j) = Matrix.toLin' (Matrix.diagonal (Z6e_c d j)) := by
    apply LinearMap.ext; intro t; funext a
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, LinearMap.comp_apply, Z6e_R_apply,
      Z6e_R_apply, Z6e_RR hj]
  have hdet : LinearMap.det (Z6e_R d j) ^ 2 = ∏ a, Z6e_c d j a := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_toLin', Matrix.det_diagonal]
  have hc : 1 ≤ ∏ a, Z6e_c d j a := by
    calc (1:ℝ) = ∏ _a : Fin j, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun a _ => by unfold Z6e_c; split_ifs <;> norm_num)
  rw [← hdet] at hc
  by_contra hlt
  rw [not_le] at hlt
  have : LinearMap.det (Z6e_R d j) ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (LinearMap.det (Z6e_R d j))]
  linarith

theorem Z6e_Rf_lo {d j : ℕ} (t : Vec j) (l : ℕ) (hl : l < d) (h : l < j) :
    Z6e_Rf d j t ⟨l, h⟩ = t ⟨l, h⟩ + (if h' : d + l < j then t ⟨d + l, h'⟩ else 0) := by
  unfold Z6e_Rf
  by_cases h' : d + l < j
  · have e : (⟨l + d, by omega⟩ : Fin j) = ⟨d + l, h'⟩ := Fin.ext (by simp; omega)
    simp only [Fin.val_mk, dif_pos (show l + d < j by omega), dif_pos h', e]
  · simp only [Fin.val_mk, dif_neg (show ¬ (l + d < j) by omega), dif_neg h',
      dif_neg (show ¬ (d ≤ l) by omega), add_zero]

theorem Z6e_Rf_hi {d j : ℕ} (hj : j ≤ d + d) (t : Vec j) (l : ℕ) (h : d + l < j) :
    Z6e_Rf d j t ⟨d + l, h⟩ = t ⟨l, by omega⟩ - t ⟨d + l, h⟩ := by
  unfold Z6e_Rf
  have e : (⟨d + l - d, by omega⟩ : Fin j) = ⟨l, by omega⟩ := Fin.ext (by simp)
  simp only [Fin.val_mk, dif_neg (show ¬ (d + l + d < j) by omega),
    dif_pos (show d ≤ d + l by omega), e]

/-- sums over `Fin j`, `j ≤ d + d`, split into the pairs `(l, d + l)`. -/
theorem Z6e_sum_pair {d j : ℕ} (hj : j ≤ d + d) (g : Fin j → ℝ) :
    ∑ a, g a = ∑ l : Fin d, ((if h : (l : ℕ) < j then g ⟨l, h⟩ else 0) +
      (if h : d + (l : ℕ) < j then g ⟨d + l, h⟩ else 0)) := by
  set G : Fin (d + d) → ℝ := fun x => if h : (x : ℕ) < j then g ⟨x, h⟩ else 0 with hG
  have h1 := Z6c_sum_castLE hj G (fun i hi => by simp only [hG]; rw [dif_neg (by omega)])
  have e1 : ∀ a : Fin j, G (Fin.castLE hj a) = g a := by
    intro a; simp only [hG, Fin.coe_castLE, dif_pos a.isLt]
  simp_rw [e1] at h1
  rw [← h1, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

theorem Z6e_norm_le {d j : ℕ} (hj : j ≤ d + d) (t : Vec j) :
    enorm2 t ≤ enorm2 (Z6e_R d j t) := by
  unfold enorm2
  apply Real.sqrt_le_sqrt
  rw [Z6e_sum_pair hj, Z6e_sum_pair hj]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [Z6e_R_apply]
  by_cases h2 : d + (l : ℕ) < j
  · have h1 : (l : ℕ) < j := by omega
    rw [dif_pos h1, dif_pos h1, dif_pos h2, dif_pos h2, Z6e_Rf_lo t l l.isLt h1, dif_pos h2,
      Z6e_Rf_hi hj t l h2]
    nlinarith [sq_nonneg (t ⟨l, h1⟩), sq_nonneg (t ⟨d + l, h2⟩)]
  · rw [dif_neg h2, dif_neg h2]
    by_cases h1 : (l : ℕ) < j
    · rw [dif_pos h1, dif_pos h1, Z6e_Rf_lo t l l.isLt h1, dif_neg h2]; simp
    · rw [dif_neg h1, dif_neg h1]

theorem Z6e_R_coord_le {d j : ℕ} (h : Vec j) (a : Fin j) :
    |Z6e_R d j h a| ≤ 2 * enorm2 h := by
  rw [Z6e_R_apply]; unfold Z6e_Rf
  have hb : ∀ b : Fin j, |h b| ≤ enorm2 h := fun b => Z6c_abs_le_enorm2 h b
  have h0 := ClassA_enorm2_nonneg h
  split_ifs
  · exact (abs_add_le _ _).trans (by linarith [hb a, hb ⟨(a : ℕ) + d, by omega⟩])
  · exact (abs_sub _ _).trans (by linarith [hb a, hb ⟨(a : ℕ) - d, by omega⟩])
  · linarith [hb a]

/-! ## Step 1b: block coefficients, the joined vector `(U, Ũ)`, mean and covariance -/

def Z6e_pi {d : ℕ} (a : Fin (d + d)) : Fin d :=
  if h : (a : ℕ) < d then ⟨a, h⟩ else ⟨a - d, by omega⟩

/-- `(u, x) ∈ Vec (d + d)`. -/
def Z6e_join {d : ℕ} (u x : Vec d) : Vec (d + d) := fun a =>
  if (a : ℕ) < d then u (Z6e_pi a) else x (Z6e_pi a)

def Z6e_ind (a b i : ℕ) : ℝ := if a ≤ i ∧ i < b then 1 else 0

def Z6e_w (n k i : ℕ) : ℝ := Z6e_ind (k * 2 ^ n) ((k + 1) * 2 ^ n) i

def Z6e_s (n k i : ℕ) : ℝ :=
  Z6e_ind (2 * k * 2 ^ (n - 1)) ((2 * k + 1) * 2 ^ (n - 1)) i -
    Z6e_ind ((2 * k + 1) * 2 ^ (n - 1)) ((2 * k + 1 + 1) * 2 ^ (n - 1)) i

theorem Z6e_bs_eq {d N : ℕ} (x : Fin (2 ^ N) → Vec d) (m l : ℕ) :
    blockSum (ext0 x) m l = ∑ i : Fin (2 ^ N), Z6e_ind (l * 2 ^ m) ((l + 1) * 2 ^ m) i • x i := by
  classical
  rw [ZQ_blockSum_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Z6e_ind; split_ifs <;> simp

theorem Z6e_U_eq {d N : ℕ} (x : Fin (2 ^ N) → Vec d) (n k : ℕ) :
    blockSum (ext0 x) n k = ∑ i : Fin (2 ^ N), Z6e_w n k i • x i := Z6e_bs_eq x n k

theorem Z6e_Ut_eq {d N : ℕ} (x : Fin (2 ^ N) → Vec d) (n k : ℕ) :
    blockDiff (ext0 x) n k = ∑ i : Fin (2 ^ N), Z6e_s n k i • x i := by
  unfold blockDiff Z6e_s
  rw [Z6e_bs_eq, Z6e_bs_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_smul]

theorem Z6e_coef {n k : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    Z6e_w n k i * Z6e_w n k i = Z6e_w n k i ∧ Z6e_s n k i * Z6e_s n k i = Z6e_w n k i ∧
      Z6e_w n k i * Z6e_s n k i = Z6e_s n k i := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  unfold Z6e_w Z6e_s
  simp only [Nat.add_sub_cancel]
  set P := 2 ^ n' with hP
  have e1 : k * 2 ^ (n' + 1) = 2 * k * P := by rw [pow_succ]; ring
  have e2 : (k + 1) * 2 ^ (n' + 1) = 2 * k * P + 2 * P := by rw [pow_succ]; ring
  have e3 : (2 * k + 1) * P = 2 * k * P + P := by ring
  have e4 : (2 * k + 1 + 1) * P = 2 * k * P + 2 * P := by ring
  rw [e1, e2, e3, e4]
  set A := 2 * k * P
  unfold Z6e_ind
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> (try (exfalso; omega)) <;> norm_num

theorem Z6e_count {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 ^ N) :
    ∑ i : Fin (2 ^ N), Z6e_ind a b i = (b : ℝ) - a := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => Z6e_ind a b i)]
  unfold Z6e_ind
  rw [Finset.sum_boole]
  have : (Finset.range (2 ^ N)).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico, Nat.cast_sub hab]

theorem Z6e_sums {N n k : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hk : k < 2 ^ (N - n)) :
    (∑ i : Fin (2 ^ N), Z6e_w n k i) = 2 ^ n ∧ (∑ i : Fin (2 ^ N), Z6e_s n k i) = 0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hN : 2 ^ N = 2 ^ (N - (n' + 1)) * 2 ^ (n' + 1) := by rw [← pow_add]; congr 1; omega
  have hk' : (k + 1) * 2 ^ (n' + 1) ≤ 2 ^ N := by rw [hN]; exact Nat.mul_le_mul_right _ hk
  have hP : 2 ^ (n' + 1) = 2 * 2 ^ n' := by rw [pow_succ]; ring
  unfold Z6e_w Z6e_s
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_sub_distrib]
  have h1 : k * 2 ^ (n' + 1) ≤ (k + 1) * 2 ^ (n' + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * k * 2 ^ n' ≤ (2 * k + 1) * 2 ^ n' := Nat.mul_le_mul_right _ (by omega)
  have h3 : (2 * k + 1) * 2 ^ n' ≤ (2 * k + 1 + 1) * 2 ^ n' := Nat.mul_le_mul_right _ (by omega)
  have e5 : (2 * k + 1 + 1) * 2 ^ n' = (k + 1) * 2 ^ (n' + 1) := by rw [pow_succ]; ring
  rw [Z6e_count h1 hk', Z6e_count h2 (by omega), Z6e_count h3 (by omega)]
  push_cast
  constructor <;> ring

theorem Z6e_mean_cov {d M D : ℕ} (ν : Fin M → Measure (Vec d)) [∀ k, IsProbabilityMeasure (ν k)]
    {τ0 : ℝ} (hA : ∀ k, ClassA d τ0 (ν k)) (hm : ∀ k, HasMeanZero (ν k))
    (hc : ∀ k i i', ∫ x, x i * x i' ∂(ν k) = if i = i' then 1 else 0)
    (c : Fin M → Fin D → ℝ) (π : Fin D → Fin d) :
    HasMeanZero ((Measure.pi ν).map (fun x a => ∑ k, c k a * x k (π a))) ∧
    ∀ a b, covEntry ((Measure.pi ν).map (fun x a => ∑ k, c k a * x k (π a))) a b =
      if π a = π b then ∑ k, c k a * c k b else 0 := by
  set G := (Measure.pi ν).map (fun x a => ∑ k, c k a * x k (π a)) with hG
  have hmeasS : Measurable (fun (x : Fin M → Vec d) (a : Fin D) => ∑ k, c k a * x k (π a)) :=
    measurable_pi_iff.2 fun a => Finset.measurable_sum _ fun k _ =>
      measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply k))
  have hint : ∀ f : Vec D → ℝ, Continuous f →
      ∫ y, f y ∂G = ∫ x, f (fun a => ∑ k, c k a * x k (π a)) ∂(Measure.pi ν) := by
    intro f hf
    rw [hG, integral_map hmeasS.aemeasurable hf.aestronglyMeasurable]
  have hi1 : ∀ k (l : Fin d), Integrable (fun x : Fin M → Vec d => x k l) (Measure.pi ν) :=
    fun k l => Z6c_pi_integrable ν k (f := fun y : Vec d => y l) (measurable_pi_apply _)
      (Z6c_coord_int (hA k) _)
  have hmean : ∀ a : Fin D, ∫ y, y a ∂G = 0 := by
    intro a
    rw [hint _ (continuous_apply a)]
    rw [integral_finsetSum _ fun k _ => (hi1 k (π a)).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_const_mul,
      Z6c_pi_comp ν k (f := fun y : Vec d => y (π a)) (measurable_pi_apply _), hm k, mul_zero]
  refine ⟨hmean, fun a b => ?_⟩
  have hcov : covEntry G a b = ∫ y, y a * y b ∂G := by
    unfold covEntry meanV; rw [hmean a, hmean b]; simp
  rw [hcov, hint (fun y : Vec D => y a * y b) ((continuous_apply a).mul (continuous_apply b))]
  have e : (fun x : Fin M → Vec d => (∑ k, c k a * x k (π a)) * ∑ l, c l b * x l (π b)) =
      fun x => ∑ k, ∑ l, (c k a * c l b) * (x k (π a) * x l (π b)) := by
    funext x; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp only []
  rw [e]
  have hi2 := Z6c_int2 ν hA
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hi2 k l _ _).const_mul _]
  have hterm : ∀ k l : Fin M, ∫ x, x k (π a) * x l (π b) ∂(Measure.pi ν) =
      if k = l then (if π a = π b then 1 else 0) else 0 := by
    intro k l
    by_cases hkl : k = l
    · subst hkl
      rw [Z6c_pi_comp ν k (f := fun y : Vec d => y (π a) * y (π b))
        ((measurable_pi_apply _).mul (measurable_pi_apply _)), hc k]
      simp only [↓reduceIte]
    · rw [Z6c_pi_mul ν hkl (a := fun y : Vec d => y (π a))
        (b := fun y : Vec d => y (π b)) (measurable_pi_apply _) (measurable_pi_apply _), hm k]
      simp [hkl]
  simp_rw [fun k => integral_finsetSum (μ := Measure.pi ν) (Finset.univ : Finset (Fin M))
    (f := fun l x => (c k a * c l b) * (x k (π a) * x l (π b)))
    fun l _ => (hi2 k l _ _).const_mul _, integral_const_mul, hterm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp

/-! ## Step 1c: the pair laws `L(U, Ũ^{<j-d})` on `Vec j`, class membership and moments -/

theorem Z6e_pi_castAdd {d : ℕ} (l : Fin d) : Z6e_pi (Fin.castAdd d l) = l := by
  unfold Z6e_pi; simp [Fin.coe_castAdd, l.isLt]

theorem Z6e_pi_natAdd {d : ℕ} (l : Fin d) : Z6e_pi (Fin.natAdd d l) = l := by
  unfold Z6e_pi; simp [Fin.coe_natAdd]

theorem Z6e_join_castAdd {d : ℕ} (u x : Vec d) (l : Fin d) :
    Z6e_join u x (Fin.castAdd d l) = u l := by
  unfold Z6e_join; rw [if_pos (by simp [l.isLt]), Z6e_pi_castAdd]

theorem Z6e_join_natAdd {d : ℕ} (u x : Vec d) (l : Fin d) :
    Z6e_join u x (Fin.natAdd d l) = x l := by
  unfold Z6e_join; rw [if_neg (by simp), Z6e_pi_natAdd]

theorem Z6e_meas_join {d : ℕ} : Measurable (fun q : Vec d × Vec d => Z6e_join q.1 q.2) := by
  refine measurable_pi_iff.2 fun a => ?_
  unfold Z6e_join
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- `y ↦ (a y, b y)`. -/
def Z6e_liftL (d : ℕ) (a b : ℝ) : Vec d →ₗ[ℝ] Vec (d + d) where
  toFun y := Z6e_join (a • y) (b • y)
  map_add' x y := by
    funext i; simp only [Z6e_join, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  map_smul' c x := by
    funext i; simp only [Z6e_join, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- the adjoint of `Z6e_liftL`. -/
def Z6e_liftT (d : ℕ) (a b : ℝ) (z : Vec (d + d)) : Vec d := fun l =>
  a * z (Fin.castAdd d l) + b * z (Fin.natAdd d l)

theorem Z6e_dot_lift {d : ℕ} (a b : ℝ) (z : Vec (d + d)) (y : Vec d) :
    dot z (Z6e_liftL d a b y) = dot (Z6e_liftT d a b z) y := by
  unfold dot
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Z6e_liftL, LinearMap.coe_mk, AddHom.coe_mk, Z6e_join_castAdd, Z6e_join_natAdd,
    Z6e_liftT, Pi.smul_apply, smul_eq_mul]
  ring

theorem Z6e_sumsq_join {d : ℕ} (u x : Vec d) :
    ∑ a, Z6e_join u x a ^ 2 = ∑ l, u l ^ 2 + ∑ l, x l ^ 2 := by
  rw [Fin.sum_univ_add]; simp only [Z6e_join_castAdd, Z6e_join_natAdd]

theorem Z6e_lift_norm {d : ℕ} {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (y : Vec d) :
    enorm2 (Z6e_liftL d a b y) ≤ Real.sqrt 2 * enorm2 y := by
  unfold enorm2
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  simp only [Z6e_liftL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Z6e_sumsq_join]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h0 : 0 ≤ ∑ l, y l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

theorem Z6e_charFun_lift {d : ℕ} (μ : Measure (Vec d)) (a b : ℝ) (h t : Vec (d + d)) :
    charFunV (conj (μ.map (Z6e_liftL d a b)) h) t =
      charFunV (conj μ (Z6e_liftT d a b h)) (Z6e_liftT d a b t) := by
  have hm : Measurable (Z6e_liftL d a b) := ClassA_linmap_meas _
  rw [Z6c_charFun_eq, Z6c_charFun_eq, Z6c_N_map _ hm, Z6c_Z_map _ hm]
  simp only [Z6c_e, Z6e_dot_lift]
  rfl

theorem Z6e_ind_sq (a b i : ℕ) : Z6e_ind a b i ^ 2 ≤ 1 := by
  unfold Z6e_ind; split_ifs <;> norm_num

theorem Z6e_w_sq {n k : ℕ} (i : ℕ) : Z6e_w n k i ^ 2 ≤ 1 := Z6e_ind_sq _ _ _

theorem Z6e_s_sq {n k : ℕ} (hn : 1 ≤ n) (i : ℕ) : Z6e_s n k i ^ 2 ≤ 1 := by
  rw [sq, (Z6e_coef hn i).2.1]; unfold Z6e_w Z6e_ind; split_ifs <;> norm_num

/-- the joined vector `(U*_{n,k}, Ũ*_{n,k})`. -/
def Z6e_jmap {d N : ℕ} (n k : ℕ) (x : Fin (2 ^ N) → Vec d) : Vec (d + d) :=
  Z6e_join (blockSum (ext0 x) n k) (blockDiff (ext0 x) n k)

theorem Z6e_jmap_lift {d N : ℕ} (n k : ℕ) (x : Fin (2 ^ N) → Vec d) :
    Z6e_jmap n k x = ∑ i : Fin (2 ^ N), Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i) (x i) := by
  funext a
  simp only [Z6e_jmap, Z6e_U_eq, Z6e_Ut_eq, Finset.sum_apply, Z6e_liftL, LinearMap.coe_mk,
    AddHom.coe_mk, Z6e_join]
  split_ifs <;> simp [Finset.sum_apply]

theorem Z6e_jmap_coef {d N : ℕ} (n k : ℕ) (x : Fin (2 ^ N) → Vec d) (a : Fin (d + d)) :
    Z6e_jmap n k x a = ∑ i : Fin (2 ^ N),
      (if (a : ℕ) < d then Z6e_w n k i else Z6e_s n k i) * x i (Z6e_pi a) := by
  rw [Z6e_jmap_lift, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Z6e_liftL, LinearMap.coe_mk, AddHom.coe_mk, Z6e_join, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

theorem Z6e_meas_jmap {d N : ℕ} (n k : ℕ) : Measurable (Z6e_jmap (d := d) (N := N) n k) :=
  Z6e_meas_join.comp ((ZQ_measurable_blockSum n k).prodMk (ZQ_measurable_blockDiff n k))

/-- the law of the first `j` coordinates of `(U*_{n,k}, Ũ*_{n,k})` under `P`. -/
def Z6e_PL {d N : ℕ} (P : Measure (Fin (2 ^ N) → Vec d)) (n k : ℕ) {j : ℕ} (hj : j ≤ d + d) :
    Measure (Vec j) :=
  (P.map (Z6e_jmap n k)).map (fun z => z ∘ Fin.castLE hj)

theorem Z6e_PL_marg {d N : ℕ} (P : Measure (Fin (2 ^ N) → Vec d)) (n k : ℕ) {j : ℕ}
    (hj : j + 1 ≤ d + d) :
    margInit (Z6e_PL P n k hj) = Z6e_PL P n k (Nat.le_of_succ_le hj) := by
  unfold margInit Z6e_PL
  have hinit : Measurable (Fin.init : Vec (j + 1) → Vec j) :=
    measurable_pi_iff.2 fun a => measurable_pi_apply _
  rw [Measure.map_map hinit (Z6c_meas_proj hj)]
  rfl

section PLfacts

variable {d N : ℕ} (ν : Fin (2 ^ N) → Measure (Vec d)) [∀ i, IsProbabilityMeasure (ν i)]

theorem Z6e_PL_sum (n k : ℕ) :
    (Measure.pi ν).map (Z6e_jmap n k) =
      sumLaw (fun i => (ν i).map (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i))) := by
  haveI : ∀ i, IsProbabilityMeasure ((ν i).map (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i))) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (ClassA_linmap_meas _).aemeasurable).2 inferInstance
  unfold sumLaw
  rw [← Measure.pi_map_pi (fun i => (ClassA_linmap_meas _).aemeasurable),
    Measure.map_map ClassA_meas_sum ?_]
  swap
  · exact measurable_pi_iff.2 fun i => (ClassA_linmap_meas _).comp (measurable_pi_apply i)
  congr 1
  funext x
  rw [Z6e_jmap_lift]
  rfl

theorem Z6e_PL_classA {τ0 : ℝ} (hτ0 : 0 ≤ τ0) (hA : ∀ i, ClassA d τ0 (ν i)) {n k : ℕ}
    (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ d + d) :
    ClassA j (Real.sqrt 2 * τ0) (Z6e_PL (Measure.pi ν) n k hj) := by
  unfold Z6e_PL
  rw [Z6e_PL_sum]
  have hS : ClassA (d + d) (Real.sqrt 2 * τ0)
      (sumLaw (fun i => (ν i).map (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i)))) := by
    refine ClassA_sumLaw (by positivity) _ _ fun i => ?_
    exact ClassA_map_lin (hA i) (LinearMap.toMatrix' (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i)))
      (Real.sqrt_nonneg 2)
      (fun y => by rw [LinearMap.toMatrix'_mulVec]; exact Z6e_lift_norm (Z6e_w_sq _) (Z6e_s_sq hn _) y)
      _ (fun y => (LinearMap.toMatrix'_mulVec _ y).symm)
  exact (lemma_2_5 _ _ _ hS).2.2 j (Fin.castLE hj) (Fin.castLE_injective hj)

theorem Z6e_PL_coef (n k : ℕ) {j : ℕ} (hj : j ≤ d + d) :
    Z6e_PL (Measure.pi ν) n k hj = (Measure.pi ν).map (fun x a =>
      ∑ i : Fin (2 ^ N), (if ((Fin.castLE hj a : Fin (d + d)) : ℕ) < d then Z6e_w n k i
        else Z6e_s n k i) *
        x i (Z6e_pi (Fin.castLE hj a))) := by
  unfold Z6e_PL
  rw [Measure.map_map (Z6c_meas_proj hj) (Z6e_meas_jmap n k)]
  congr 1
  funext x a
  exact Z6e_jmap_coef n k x _

theorem Z6e_PL_mean_cov {τ0 : ℝ} (hA : ∀ i, ClassA d τ0 (ν i)) (hm : ∀ i, HasMeanZero (ν i))
    (hc : ∀ k i i', ∫ x, x i * x i' ∂(ν k) = if i = i' then 1 else 0) {n k : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) (hk : k < 2 ^ (N - n)) {j : ℕ} (hj : j ≤ d + d) :
    HasMeanZero (Z6e_PL (Measure.pi ν) n k hj) ∧
      HasCovScalar (Z6e_PL (Measure.pi ν) n k hj) (2 ^ n) := by
  rw [Z6e_PL_coef]
  obtain ⟨hM, hC⟩ := Z6e_mean_cov ν hA hm hc
    (fun i (a : Fin j) => if ((Fin.castLE hj a : Fin (d + d)) : ℕ) < d then Z6e_w n k i
      else Z6e_s n k i) (fun a => Z6e_pi (Fin.castLE hj a))
  refine ⟨hM, fun a b => ?_⟩
  rw [hC]
  obtain ⟨hw, hs⟩ := Z6e_sums hn hnN hk
  have hco := fun i : Fin (2 ^ N) => Z6e_coef (k := k) hn (i : ℕ)
  have hpi : Z6e_pi (Fin.castLE hj a) = Z6e_pi (Fin.castLE hj b) ↔
      ((a : ℕ) = b ∨ (a : ℕ) = b + d ∨ (b : ℕ) = a + d) := by
    unfold Z6e_pi
    simp only [Fin.coe_castLE]
    split_ifs <;> simp only [Fin.mk.injEq] <;> omega
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    split_ifs
    · simp_rw [fun i : Fin (2 ^ N) => (hco i).1]; exact hw
    · simp_rw [fun i : Fin (2 ^ N) => (hco i).2.1]; exact hw
  · have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
    simp only [hab, ↓reduceIte]
    by_cases hp : Z6e_pi (Fin.castLE hj a) = Z6e_pi (Fin.castLE hj b)
    · rw [if_pos hp]
      have := hpi.1 hp
      simp only [Fin.coe_castLE]
      rcases this with h | h | h
      · exact absurd h hab'
      · simp only [show ¬ ((a : ℕ) < d) by omega, show (b : ℕ) < d by omega, ↓reduceIte]
        simp_rw [fun i : Fin (2 ^ N) => mul_comm (Z6e_s n k i) (Z6e_w n k i),
          fun i : Fin (2 ^ N) => (hco i).2.2]; exact hs
      · simp only [show ¬ ((b : ℕ) < d) by omega, show (a : ℕ) < d by omega, ↓reduceIte]
        simp_rw [fun i : Fin (2 ^ N) => (hco i).2.2]; exact hs
    · rw [if_neg hp]

end PLfacts

/-! ## Step 1d: the product bound in the coordinates `R t` and the hypotheses of Lemma 2.14 -/

theorem Z6e_prod_pair {d j : ℕ} (hj : j ≤ d + d) (g : Fin j → ℝ) :
    ∏ a, g a = ∏ l : Fin d, ((if h : (l : ℕ) < j then g ⟨l, h⟩ else 1) *
      (if h : d + (l : ℕ) < j then g ⟨d + l, h⟩ else 1)) := by
  set G : Fin (d + d) → ℝ := fun x => if h : (x : ℕ) < j then g ⟨x, h⟩ else 1 with hG
  have h1 := Z6c_prod_castLE hj G (fun i hi => by simp only [hG]; rw [dif_neg (by omega)])
  have e1 : ∀ a : Fin j, G (Fin.castLE hj a) = g a := by
    intro a; simp only [hG, Fin.coe_castLE, dif_pos a.isLt]
  simp_rw [e1] at h1
  rw [← h1, Fin.prod_univ_add, ← Finset.prod_mul_distrib]
  rfl

theorem Z6e_pad_castAdd {d j : ℕ} (hj : j ≤ d + d) (h : Vec j) (l : Fin d) :
    Z6c_pad hj h (Fin.castAdd d l) = if hl : (l : ℕ) < j then h ⟨l, hl⟩ else 0 := rfl

theorem Z6e_pad_natAdd {d j : ℕ} (hj : j ≤ d + d) (h : Vec j) (l : Fin d) :
    Z6c_pad hj h (Fin.natAdd d l) = if hl : d + (l : ℕ) < j then h ⟨d + l, hl⟩ else 0 := rfl

theorem Z6e_card {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 ^ N) :
    ((Finset.univ : Finset (Fin (2 ^ N))).filter
      (fun i : Fin (2 ^ N) => a ≤ (i : ℕ) ∧ (i : ℕ) < b)).card = b - a := by
  classical
  have h := Z6e_count hab hb
  unfold Z6e_ind at h
  rw [Finset.sum_boole, ← Nat.cast_sub hab] at h
  exact_mod_cast h

theorem Z6e_ws_vals {n k : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (k * 2 ^ n ≤ i ∧ i < k * 2 ^ n + 2 ^ (n - 1) → Z6e_w n k i = 1 ∧ Z6e_s n k i = 1) ∧
    (k * 2 ^ n + 2 ^ (n - 1) ≤ i ∧ i < k * 2 ^ n + 2 * 2 ^ (n - 1) →
      Z6e_w n k i = 1 ∧ Z6e_s n k i = -1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  unfold Z6e_w Z6e_s
  simp only [Nat.add_sub_cancel]
  set P := 2 ^ n' with hP
  have e1 : k * 2 ^ (n' + 1) = 2 * k * P := by rw [pow_succ]; ring
  have e2 : (k + 1) * 2 ^ (n' + 1) = 2 * k * P + 2 * P := by rw [pow_succ]; ring
  have e3 : (2 * k + 1) * P = 2 * k * P + P := by ring
  have e4 : (2 * k + 1 + 1) * P = 2 * k * P + 2 * P := by ring
  rw [e1, e2, e3, e4]
  set A := 2 * k * P
  unfold Z6e_ind
  refine ⟨fun hi => ?_, fun hi => ?_⟩ <;> split_ifs <;> (try (exfalso; omega)) <;> norm_num

theorem Z6e_PL_prod (H : SmoothH) {d N : ℕ} (F : Fin (2 ^ N) → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)] {n k : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N)
    (hk : k < 2 ^ (N - n)) {j : ℕ} (hj : j ≤ d + d) (h t : Vec j) :
    ‖charFunV (conj (Z6e_PL (Measure.pi fun i => Psi H (F i)) n k hj) h) t‖ ≤
      (∏ a, ‖Z6c_Hh H (Z6e_R d j h a) (Z6e_R d j t a)‖) ^ (2 ^ (n - 1)) := by
  classical
  unfold Z6e_PL
  rw [Z6c_charFun_proj, Z6e_PL_sum, Z6c_charFun_sum, norm_prod]
  simp_rw [Z6e_charFun_lift]
  set zh := Z6c_pad hj h with hzh
  set zt := Z6c_pad hj t with hzt
  set f : ℝ → ℝ → ℝ := fun a b =>
    ∏ l, ‖Z6c_Hh H (Z6e_liftT d a b zh l) (Z6e_liftT d a b zt l)‖ with hf
  have hf0 : ∀ a b, 0 ≤ f a b := fun a b => Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hf1 : ∀ a b, f a b ≤ 1 := fun a b =>
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => Z6c_charFun_le_one _ _ _
  have hX : ∀ i : Fin (2 ^ N), ‖charFunV (conj (Psi H (F i))
      (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zh)) (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zt)‖
      ≤ f (Z6e_w n k i) (Z6e_s n k i) := fun i =>
    (Z6c_charFun_psi_le H (F i) _ _).trans (le_of_eq (by rw [Z6c_charFun_klaw, norm_prod]))
  set A := k * 2 ^ n with hA
  set P := 2 ^ (n - 1) with hP
  have h2P : 2 ^ n = 2 * P := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [hP, Nat.add_sub_cancel, pow_succ]; ring
  have hN : 2 ^ N = 2 ^ (N - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
  have hk' : A + 2 * P ≤ 2 ^ N := by
    rw [← h2P, hA, hN, show k * 2 ^ n + 2 ^ n = (k + 1) * 2 ^ n by ring]
    exact Nat.mul_le_mul_right _ hk
  set Y : Fin (2 ^ N) → ℝ := fun i =>
    (if A ≤ (i : ℕ) ∧ (i : ℕ) < A + P then f 1 1 else 1) *
      (if A + P ≤ (i : ℕ) ∧ (i : ℕ) < A + 2 * P then f 1 (-1) else 1) with hY
  have hXY : ∀ i : Fin (2 ^ N), f (Z6e_w n k i) (Z6e_s n k i) ≤ Y i := by
    intro i
    obtain ⟨v1, v2⟩ := Z6e_ws_vals (k := k) hn i
    simp only [hY]
    by_cases h1 : A ≤ (i : ℕ) ∧ (i : ℕ) < A + P
    · obtain ⟨e1, e2⟩ := v1 h1
      rw [if_pos h1, if_neg (by omega), e1, e2, mul_one]
    · by_cases h2 : A + P ≤ (i : ℕ) ∧ (i : ℕ) < A + 2 * P
      · obtain ⟨e1, e2⟩ := v2 h2
        rw [if_neg h1, if_pos h2, e1, e2, one_mul]
      · rw [if_neg h1, if_neg h2, mul_one]; exact hf1 _ _
  have hprodY : ∏ i, Y i = f 1 1 ^ P * f 1 (-1) ^ P := by
    simp only [hY]
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one,
      Finset.prod_const_one, Finset.prod_const, Finset.prod_const, mul_one, mul_one,
      Z6e_card (by omega) (by omega), Z6e_card (by omega) hk']
    congr 1 <;> congr 1 <;> omega
  -- the pair step `f 1 1 * f 1 (-1) ≤ ∏ ‖Ĥ((R h)_a, (R t)_a)‖`
  have hpair : f 1 1 * f 1 (-1) ≤ ∏ a, ‖Z6c_Hh H (Z6e_R d j h a) (Z6e_R d j t a)‖ := by
    rw [Z6e_prod_pair hj, hf, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun l _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun l _ => ?_
    simp only [Z6e_liftT, hzh, hzt, Z6e_pad_castAdd, Z6e_pad_natAdd, Z6e_R_apply]
    by_cases h2 : d + (l : ℕ) < j
    · have h1 : (l : ℕ) < j := by omega
      simp only [dif_pos h1, dif_pos h2, Z6e_Rf_lo _ l l.isLt h1, Z6e_Rf_hi hj _ l h2]
      apply le_of_eq
      congr 4 <;> ring
    · by_cases h1 : (l : ℕ) < j
      · simp only [dif_pos h1, dif_neg h2, Z6e_Rf_lo _ l l.isLt h1, mul_one]
        refine mul_le_of_le_one_right (norm_nonneg _) (Z6c_charFun_le_one _ _ _) |>.trans
          (le_of_eq ?_)
        congr 3 <;> ring
      · simp only [dif_neg h1, dif_neg h2, mul_one]
        exact mul_le_one₀ (Z6c_charFun_le_one _ _ _) (norm_nonneg _) (Z6c_charFun_le_one _ _ _)
  calc ∏ i, ‖charFunV (conj (Psi H (F i)) (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zh))
        (Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) zt)‖ ≤ ∏ i, Y i :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hX i).trans (hXY i)
    _ = (f 1 1 * f 1 (-1)) ^ P := by rw [hprodY, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (hf0 _ _) (hf0 _ _)) hpair P

set_option maxHeartbeats 1000000 in
/-- **(6.43)–(6.44)**: for `j ≤ 2d` the law of the first `j` coordinates of `(U*_{n,k}, Ũ*_{n,k})`
is in `A*_j(c₂₄ τ, 4, 4)` with `σ² = 2^n`, and has mean zero. -/
theorem Z6e_verif (H : SmoothH) : ∃ c21 c24 : ℝ, 0 < c21 ∧ c21 ≤ 1 / 2 ∧ 1 ≤ c24 ∧
    ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
      (∀ k, StdSummand d τ (F k)) →
      ∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
      (d:ℝ) ^ ((3:ℝ) / 2) * τ ≤ c21 * (2:ℝ) ^ ((n:ℝ) / 2) →
      ∀ (j : ℕ) (hj : j ≤ d + d), 1 ≤ j →
        ClassAstar j (c24 * τ) 4 4 (Real.sqrt (2 ^ n))
            (Z6e_PL (piLaws N fun k => Psi H (F k)) n k hj) ∧
          HasMeanZero (Z6e_PL (piLaws N fun k => Psi H (F k)) n k hj) := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, hc1, hc2, hc3, hc31, hc4, hc5, -, -, -, -,
    -, -, hrest⟩ := lemma_6_2 H
  dsimp only at hrest
  obtain ⟨h62, h63, h64, -, -, -⟩ := hrest
  obtain ⟨c14, c15, -, hc15, -, hPsi, -⟩ := claim_6_14 H
  obtain ⟨ε, hε, hgen⟩ := Z6d_astar_genR (c2 := c₂) hc3.le hc31 hc4.le hc5.le
  set c24 := max (Real.sqrt 2 * c15) (max 2 (2 / c₁)) with hc24
  have hc24_2 : 2 ≤ c24 := le_max_of_le_right (le_max_left _ _)
  have hc24_1 : 1 ≤ c24 := by linarith
  have hc24_c1 : 2 / c₁ ≤ c24 := le_max_of_le_right (le_max_right _ _)
  have hc24_15 : Real.sqrt 2 * c15 ≤ c24 := le_max_left _ _
  have hc24p : 0 < c24 := by linarith
  set c21 := min (1 / 2) (Real.sqrt (ε / (32 * c24 ^ 2))) with hc21
  have hc21p : 0 < c21 := lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity))
  refine ⟨c21, c24, hc21p, min_le_left _ _, hc24_1, ?_⟩
  intro d N τ F hd hτ hF n k hn hnN hk hdt j hj hj1
  have hPF : ∀ k, IsProbabilityMeasure (F k) := fun k => (hF k).1.2.1
  haveI : ∀ k : Fin (2 ^ N), IsProbabilityMeasure (F k) := fun k => hPF k
  set τ' := c24 * τ with hτ'
  have hτ'1 : 1 ≤ τ' := by nlinarith
  have hτ'2 : 2 ≤ τ' := by nlinarith
  have hτ'c1 : 2 / c₁ ≤ τ' := by nlinarith
  -- `n ≥ 2`
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdd1 : 1 ≤ (d:ℝ) ^ ((3:ℝ) / 2) := Real.one_le_rpow hd1 (by norm_num)
  have hdt1 : 1 ≤ (d:ℝ) ^ ((3:ℝ) / 2) * τ := by nlinarith
  have hsq : ((d:ℝ) ^ ((3:ℝ) / 2) * τ) ^ 2 ≤ c21 ^ 2 * (2:ℝ) ^ n := by
    rw [← Z6c_rpow_sq_two n, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hdt 2
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have : c21 ^ 2 ≤ 1 / 4 := by
      have := min_le_left (1 / 2 : ℝ) (Real.sqrt (ε / (32 * c24 ^ 2)))
      rw [← hc21] at this; nlinarith
    nlinarith
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  set L := 2 ^ n' with hL
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  have h4L : (2:ℝ) ^ (n' + 2) = 4 * (L:ℝ) := by rw [hL]; push_cast; ring
  have h2L : 2 ^ (n' + 2 - 1) = 2 * L := by
    rw [show n' + 2 - 1 = n' + 1 by omega, pow_succ, hL]; ring
  set ν : Fin (2 ^ N) → Measure (Vec d) := fun k => Psi H (F k) with hν
  have hνA : ∀ k, ClassA d (c15 * τ) (ν k) := fun k => (hPsi d τ (F k) hτ (hF k)).1
  have hmom := fun k : Fin (2 ^ N) => Z6c_psi_moments H (hF k)
  have hPeq : piLaws N (fun k => Psi H (F k)) = Measure.pi ν := rfl
  rw [hPeq]
  obtain ⟨hmean, hcov⟩ := Z6e_PL_mean_cov ν hνA (fun k => (hmom k).1) (fun k => (hmom k).2)
    hn hnN hk hj
  refine ⟨?_, hmean⟩
  set G := Z6e_PL (Measure.pi ν) (n' + 2) k hj with hG
  have hGA : ClassA j τ' G :=
    classA_mono j _ _ _ (by nlinarith) (Z6e_PL_classA ν (by nlinarith) hνA hn hj)
  have hcov' : HasCovScalar G (4 * (L:ℝ)) := by rw [← h4L]; exact hcov
  have hsmall : τ' ^ 2 * (j:ℝ) ^ 3 ≤ ε * L := by
    have hjd : (j:ℝ) ≤ 2 * d := by
      have : j ≤ 2 * d := by omega
      exact_mod_cast this
    have e1 : τ' ^ 2 * (j:ℝ) ^ 3 ≤ 8 * c24 ^ 2 * ((d:ℝ) ^ ((3:ℝ) / 2) * τ) ^ 2 := by
      rw [mul_pow ((d:ℝ) ^ ((3:ℝ) / 2)) τ 2, Z6c_rpow_sq_d]
      have e0 : τ' ^ 2 = c24 ^ 2 * τ ^ 2 := by rw [hτ', mul_pow]
      have : (j:ℝ) ^ 3 ≤ (2 * (d:ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg j) hjd 3
      have h0 : 0 ≤ c24 ^ 2 * τ ^ 2 := by positivity
      nlinarith
    have hc21s : c21 ^ 2 ≤ ε / (32 * c24 ^ 2) := by
      have := min_le_right (1 / 2 : ℝ) (Real.sqrt (ε / (32 * c24 ^ 2)))
      rw [← hc21] at this
      calc c21 ^ 2 ≤ Real.sqrt (ε / (32 * c24 ^ 2)) ^ 2 := pow_le_pow_left₀ hc21p.le this 2
        _ = _ := Real.sq_sqrt (by positivity)
    have e2 : ((d:ℝ) ^ ((3:ℝ) / 2) * τ) ^ 2 ≤ ε / (32 * c24 ^ 2) * (4 * (L:ℝ)) := by
      rw [← h4L]
      exact hsq.trans (mul_le_mul_of_nonneg_right hc21s (by positivity))
    have e3 : 8 * c24 ^ 2 * (ε / (32 * c24 ^ 2) * (4 * (L:ℝ))) = ε * L := by
      field_simp; ring
    calc τ' ^ 2 * (j:ℝ) ^ 3 ≤ 8 * c24 ^ 2 * ((d:ℝ) ^ ((3:ℝ) / 2) * τ) ^ 2 := e1
      _ ≤ 8 * c24 ^ 2 * (ε / (32 * c24 ^ 2) * (4 * (L:ℝ))) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = ε * L := e3
  have hφ : ∀ h : Vec j, enorm2 h * τ' < 1 → ∀ i,
      Measurable (fun t => ‖Z6c_Hh H (Z6e_R d j h i) t‖) ∧
      (∀ t, 0 ≤ ‖Z6c_Hh H (Z6e_R d j h i) t‖) ∧
      (∀ t, ‖Z6c_Hh H (Z6e_R d j h i) t‖ ≤ 1) ∧
      (∀ t, |t| ≤ c₂ → ‖Z6c_Hh H (Z6e_R d j h i) t‖ ≤ Real.exp (-(t ^ 2 / 6))) ∧
      (∀ t, c₂ ≤ |t| → ‖Z6c_Hh H (Z6e_R d j h i) t‖ ≤ c₃) ∧
      (∫⁻ t, ENNReal.ofReal ‖Z6c_Hh H (Z6e_R d j h i) t‖) ≤ ENNReal.ofReal c₄ ∧
      (∫⁻ t, ENNReal.ofReal (t ^ 2 * ‖Z6c_Hh H (Z6e_R d j h i) t‖)) ≤ ENNReal.ofReal c₅ := by
    intro h hh i
    have hhi : |Z6e_R d j h i| ≤ 2 * enorm2 h := Z6e_R_coord_le h i
    have hτ0 : 0 < τ' := by linarith
    have hh1 : enorm2 h < 1 / τ' := by rw [lt_div_iff₀ hτ0]; exact hh
    have hτc : 2 / τ' ≤ c₁ := by
      rw [div_le_iff₀ hτ0]
      have := mul_le_mul_of_nonneg_left hτ'c1 hc1.le
      rw [mul_div_cancel₀ _ hc1.ne'] at this
      linarith
    have hτ1 : 2 / τ' ≤ 1 := by rw [div_le_one hτ0]; exact hτ'2
    have h2 : 2 * enorm2 h < 2 / τ' := by
      have := mul_lt_mul_of_pos_left hh1 (by norm_num : (0:ℝ) < 2)
      rwa [mul_one_div] at this
    have hc1' : |Z6e_R d j h i| ≤ c₁ := by linarith
    have hle1 : |Z6e_R d j h i| ≤ 1 := by linarith
    refine ⟨(continuous_norm.comp (Z6c_Hh_cont H _)).measurable, fun t => norm_nonneg _,
      fun t => Z6c_charFun_le_one _ _ _, fun t ht => h63 _ _ hc1' ht,
      fun t ht => h62 _ _ hc1' ht, ?_, ?_⟩
    · simp_rw [ofReal_norm]; exact (h64 _ hle1).1
    · simp_rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_norm]; exact (h64 _ hle1).2
  have hprodb : ∀ h : Vec j, enorm2 h * τ' < 1 → ∀ t,
      ‖charFunV (conj G h) t‖ ≤ ∏ i, ‖Z6c_Hh H (Z6e_R d j h i) (Z6e_R d j t i)‖ ^ (2 * L) := by
    intro h _ t
    rw [Finset.prod_pow, ← h2L]
    exact Z6e_PL_prod H (fun k : Fin (2 ^ N) => F k) hn hnN hk hj h t
  have := hgen j (Z6e_R d j) (Z6e_norm_le hj) (Z6e_det hj) τ' L G
    (fun h i t => ‖Z6c_Hh H (Z6e_R d j h i) t‖) hj1 hτ'1 hL1 hsmall hGA hcov' hφ hprodb
  rw [h4L]
  exact this

/-- **Hypotheses of Lemma 2.14** for `L(U*_{n,k}, Ũ*^{≤ i}_{n,k})`, `i < d` (p. 74). -/
theorem Z6e_hyp214 (H : SmoothH) : ∃ c21 c24 : ℝ, 0 < c21 ∧ c21 ≤ 1 / 2 ∧ 1 ≤ c24 ∧
    ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
      (∀ k, StdSummand d τ (F k)) →
      ∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
      (d:ℝ) ^ ((3:ℝ) / 2) * τ ≤ c21 * (2:ℝ) ^ ((n:ℝ) / 2) →
      ∀ (j : ℕ) (hj : j + 1 ≤ d + d),
        Hyp214 j (c24 * τ) (Real.sqrt (2 ^ n)) (Z6e_PL (piLaws N fun k => Psi H (F k)) n k hj) := by
  obtain ⟨c21, c24, hc21, hc21', hc24, hv⟩ := Z6e_verif H
  refine ⟨c21, c24, hc21, hc21', hc24, fun d N τ F hd hτ hF n k hn hnN hk hdt j hj => ?_⟩
  obtain ⟨hA1, hM1⟩ := hv d N τ F hd hτ hF n k hn hnN hk hdt (j + 1) hj (by omega)
  refine ⟨by positivity, hA1, fun hj1 => ?_, hM1⟩
  rw [Z6e_PL_marg]
  exact (hv d N τ F hd hτ hF n k hn hnN hk hdt j (Nat.le_of_succ_le hj) hj1).1

/-! ## Step 3: the paired core of (6.18) -/

theorem Z6e_join_norm {d : ℕ} (u x : Vec d) : ‖Z6e_join u x‖ ≤ max ‖u‖ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun a => ?_
  unfold Z6e_join
  split_ifs
  · exact (norm_le_pi_norm u _).trans (le_max_left _ _)
  · exact (norm_le_pi_norm x _).trans (le_max_right _ _)

theorem Z6e_D32 {d i : ℕ} (hi : i < d) :
    (((d + i : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) ≤ 3 * (d:ℝ) ^ ((3:ℝ) / 2) ∧
      (((d + i : ℕ) : ℝ) + 1) ≤ 3 * (d:ℝ) ^ ((3:ℝ) / 2) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hD : (((d + i : ℕ) : ℝ) + 1) ≤ 2 * d := by
    have : d + i + 1 ≤ 2 * d := by omega
    exact_mod_cast this
  have hDp : (0:ℝ) ≤ ((d + i : ℕ) : ℝ) + 1 := by positivity
  have h1 : (((d + i : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) ≤ (2 * (d:ℝ)) ^ ((3:ℝ) / 2) :=
    Real.rpow_le_rpow hDp hD (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity), Z3_rpow (by norm_num : (0:ℝ) ≤ 2)] at h1
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hdd : (d:ℝ) ≤ (d:ℝ) ^ ((3:ℝ) / 2) := by
    rw [Z3_rpow (by linarith)]
    have : 1 ≤ Real.sqrt (d:ℝ) := by rw [Real.one_le_sqrt]; exact hd1
    nlinarith
  have hd0 : 0 ≤ (d:ℝ) ^ ((3:ℝ) / 2) := by positivity
  constructor
  · nlinarith
  · linarith

set_option maxHeartbeats 2000000 in
/-- **(6.18), analytic core** (pp. 74–75): if the Gaussian source d.f.s are `Φ_σ` and the target
conditional d.f.s at the constructed point are those given by the (continuous) densities of
`L(U*_{n,k}, Ũ*^{≤ i}_{n,k})`, then the Rosenblatt image `ũ` of `v` (with first component `u₀`)
satisfies `|ũ - v| ≤ c₂₂ d^{3/2} τ (1 + 2^{-n} max(|u₀|², |ũ|²))`. -/
theorem Z6e_core (h214 : Imported.Lemma214) (H : SmoothH) :
    ∃ c21 c22 c23 : ℝ, 0 < c21 ∧ 0 < c22 ∧ 0 < c23 ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
        ∀ (G' F' : Fin d → Vec d → ℝ → ℝ) (u0 v : Vec d),
          (∀ i : Fin d, G' i (truncBelow i v) (v i) = PhiS (Real.sqrt (2 ^ n)) (v i)) →
          (∀ (i : Fin d) (p : Vec (d + (i : ℕ) + 1) → ℝ),
            IsContDensity (Z6e_PL (piLaws N fun k => Psi H (F k)) n k
              (show d + (i : ℕ) + 1 ≤ d + d by omega)) p →
            F' i (truncBelow i (rosenblatt G' F' v)) =
              Z6c_cd p ((Z6e_join u0 (rosenblatt G' F' v)) ∘
                Fin.castLE (show d + (i : ℕ) ≤ d + d by omega))) →
          (d:ℝ) ^ ((3:ℝ) / 2) * τ ≤ c21 * (2:ℝ) ^ ((n:ℝ) / 2) →
          max ‖u0‖ ‖rosenblatt G' F' v‖ ≤ c23 * 2 ^ n / ((d:ℝ) ^ ((3:ℝ) / 2) * τ) →
          ‖rosenblatt G' F' v - v‖ ≤
            c22 * ((d:ℝ) ^ ((3:ℝ) / 2) * τ) *
              (1 + (2:ℝ) ^ (-(n:ℝ)) * max (‖u0‖ ^ 2) (‖rosenblatt G' F' v‖ ^ 2)) := by
  obtain ⟨c21a, c24, hc21a, -, hc24, hHyp⟩ := Z6e_hyp214 H
  obtain ⟨b1, b2, b3, B, hb1, hb2, hb3, hB, hQ⟩ := Z6c_quantile_step h214
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, he₁, -, -, -, -, -, H14⟩ := h214
  have hc24p : 0 < c24 := by linarith
  refine ⟨min c21a (min (b1 / (3 * c24)) (e₁ / (3 * c24))), 12 * B * c24,
    min (b2 / (3 * c24)) (b3 / (3 * c24)),
    lt_min hc21a (lt_min (by positivity) (by positivity)), by positivity,
    lt_min (by positivity) (by positivity), ?_⟩
  intro d N τ F hd hτ hF n k hn hnN hk SG SF u0 v hSG hSF hdt hu
  set u := rosenblatt SG SF v with hudef
  set M := max ‖u0‖ ‖u‖ with hM
  have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  set σ := Real.sqrt (2 ^ n) with hσdef
  set dd := (d:ℝ) ^ ((3:ℝ) / 2) with hdd
  set τ' := c24 * τ with hτ'
  have hσe : σ = (2:ℝ) ^ ((n:ℝ) / 2) := Z6c_sqrt_two_pow n
  have hσ0 : 0 < σ := by rw [hσe]; positivity
  have hσsq : σ ^ 2 = 2 ^ n := Real.sq_sqrt (by positivity)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdd1 : 1 ≤ dd := Real.one_le_rpow hd1 (by norm_num)
  have hdt0 : 0 < dd * τ := by positivity
  have hdtA : dd * τ ≤ c21a * (2:ℝ) ^ ((n:ℝ) / 2) :=
    hdt.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hdtb : c24 * (3 * dd * τ) ≤ b1 * σ := by
    have h := hdt.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity : (0:ℝ) ≤ (2:ℝ) ^ ((n:ℝ) / 2)))
    rw [← hσe] at h
    calc c24 * (3 * dd * τ) = 3 * c24 * (dd * τ) := by ring
      _ ≤ 3 * c24 * (b1 / (3 * c24) * σ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = b1 * σ := by field_simp
  have hdte : c24 * (3 * dd * τ) ≤ e₁ * σ := by
    have h := hdt.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity : (0:ℝ) ≤ (2:ℝ) ^ ((n:ℝ) / 2)))
    rw [← hσe] at h
    calc c24 * (3 * dd * τ) = 3 * c24 * (dd * τ) := by ring
      _ ≤ 3 * c24 * (e₁ / (3 * c24) * σ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = e₁ * σ := by field_simp
  have hub2 : M ≤ b2 * σ ^ 2 / (c24 * (3 * dd * τ)) := by
    refine hu.trans ?_
    rw [hσsq]
    calc min (b2 / (3 * c24)) (b3 / (3 * c24)) * 2 ^ n / (dd * τ)
        ≤ b2 / (3 * c24) * 2 ^ n / (dd * τ) := by gcongr; exact min_le_left _ _
      _ = b2 * 2 ^ n / (c24 * (3 * dd * τ)) := by field_simp
  have hub3 : M ≤ b3 * σ ^ 2 / (c24 * (3 * dd * τ)) := by
    refine hu.trans ?_
    rw [hσsq]
    calc min (b2 / (3 * c24)) (b3 / (3 * c24)) * 2 ^ n / (dd * τ)
        ≤ b3 / (3 * c24) * 2 ^ n / (dd * τ) := by gcongr; exact min_le_right _ _
      _ = b3 * 2 ^ n / (c24 * (3 * dd * τ)) := by field_simp
  have hrhs : 0 ≤ 12 * B * c24 * (dd * τ) * (1 + (2:ℝ) ^ (-(n:ℝ)) * max (‖u0‖ ^ 2) (‖u‖ ^ 2)) := by
    have : 0 ≤ max (‖u0‖ ^ 2) (‖u‖ ^ 2) := le_max_of_le_left (sq_nonneg _)
    positivity
  refine (pi_norm_le_iff_of_nonneg hrhs).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  -- coordinate `i`
  set j := d + (i : ℕ) with hjdef
  have hjd : j + 1 ≤ d + d := by omega
  have hG := hHyp d N τ F hd hτ hF n k hn hnN hk hdtA j hjd
  set G := Z6e_PL (piLaws N fun k => Psi H (F k)) n k hjd with hGdef
  set D : ℝ := (j : ℝ) + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  obtain ⟨hD32, hDdd⟩ := Z6e_D32 (d := d) i.isLt
  rw [← hjdef, ← hD, ← hdd] at hD32 hDdd
  have hτ'0 : 0 ≤ τ' := by positivity
  have hDτ : D ^ ((3:ℝ) / 2) * τ' ≤ c24 * (3 * dd * τ) := by
    calc D ^ ((3:ℝ) / 2) * τ' ≤ (3 * dd) * τ' := mul_le_mul_of_nonneg_right hD32 hτ'0
      _ = c24 * (3 * dd * τ) := by rw [hτ']; ring
  have hDτ' : D * τ' ≤ c24 * (3 * dd * τ) := by
    calc D * τ' ≤ (3 * dd) * τ' := mul_le_mul_of_nonneg_right hDdd hτ'0
      _ = c24 * (3 * dd * τ) := by rw [hτ']; ring
  have hb1' : τ' * D ^ ((3:ℝ) / 2) ≤ b1 * σ := by linarith
  have he1' : τ' * D ^ ((3:ℝ) / 2) ≤ e₁ * σ := by linarith
  obtain ⟨p, hp⟩ := (H14 j τ' σ G hG he1').1
  set x' : Vec j := (Z6e_join u0 u) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega) with hx'def
  have hx'u : ‖x'‖ ≤ M := (Z6c_norm_comp_le _ _).trans (Z6e_join_norm u0 u)
  have hDp : 0 < D ^ ((3:ℝ) / 2) := by positivity
  have hx' : ‖x'‖ ≤ b2 * σ ^ 2 / (D ^ ((3:ℝ) / 2) * τ') := by
    refine hx'u.trans (hub2.trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDτ
  have hui0 : |u i| ≤ M := by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm u i).trans (le_max_right _ _)
  have hui : |u i| ≤ b3 * σ ^ 2 / (D * τ') := by
    refine hui0.trans (hub3.trans ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDτ'
  -- `u i` is the quantile
  obtain ⟨hmpos, hQ'⟩ := hQ j τ' σ G hG hb1' p hp x' hx'
  have hqu : u i = quantile (fun t => ∫ w in Iic (t - y0 τ' G x'), condDensShift τ' G p x' w)
      (PhiS σ (v i)) := by
    rw [hudef, Z6c_ros_apply', ← hudef, hSG i, hSF i p hp]
    congr 1
    funext t
    unfold Z6c_cd
    rw [if_pos hmpos]
    unfold condDensShift
    rw [integral_div, Z6c_Iic_shift (fun w => p (Fin.snoc (α := fun _ => ℝ) x' w))]
  have hstep := hQ' (v i) (by rw [← hqu]; exact hui)
  rw [← hqu] at hstep
  -- final arithmetic
  set U := M / σ with hU
  have hU0 : 0 ≤ U := by positivity
  have hδ0 : 0 ≤ enorm2 x' / σ := div_nonneg (Real.sqrt_nonneg _) hσ0.le
  have hδ : enorm2 x' / σ ≤ Real.sqrt D * U := by
    have := Z3_enorm2_le x'
    rw [hU, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hσ0.le
    exact this.trans (mul_le_mul_of_nonneg_left hx'u (Real.sqrt_nonneg _))
  have huiU : |u i| / σ ≤ U := div_le_div_of_nonneg_right hui0 hσ0.le
  have hfin := Z6c_coord_alg hB.le hτ'0 hσ0 hD1 hD32 hDdd hU0 hδ0 hδ huiU
  have hMsq : M ^ 2 = max (‖u0‖ ^ 2) (‖u‖ ^ 2) := by
    rcases le_total ‖u0‖ ‖u‖ with h | h
    · rw [hM, max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 2)]
    · rw [hM, max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 2)]
  have hU2 : U ^ 2 = (2:ℝ) ^ (-(n:ℝ)) * max (‖u0‖ ^ 2) (‖u‖ ^ 2) := by
    rw [hU, div_pow, hσsq, ← hMsq, Real.rpow_neg (by norm_num), Real.rpow_natCast]; ring
  calc |u i - v i| ≤ _ := hstep
    _ ≤ 4 * B * τ' * (3 * dd) * (1 + U ^ 2) := hfin
    _ = 12 * B * c24 * (dd * τ) * (1 + (2:ℝ) ^ (-(n:ℝ)) * max (‖u0‖ ^ 2) (‖u‖ ^ 2)) := by
        rw [hU2, hτ']; ring

/-! ## Step 4a: conditional d.f.s of the pair law via the joined vector -/

theorem Z6e_trunc_join {d : ℕ} (i : Fin d) (u x : Vec d) :
    truncBelow (Fin.natAdd d i) (Z6e_join u x) = Z6e_join u (truncBelow i x) := by
  funext a
  by_cases ha : (a : ℕ) < d
  · have h1 : a < Fin.natAdd d i := by rw [Fin.lt_def, Fin.coe_natAdd]; omega
    simp only [truncBelow, Z6e_join, if_pos h1, if_pos ha]
  · have hp : Z6e_pi a = ⟨a - d, by omega⟩ := by unfold Z6e_pi; rw [dif_neg ha]
    simp only [truncBelow, Z6e_join, if_neg ha, hp]
    have hiff : (a < Fin.natAdd d i) ↔ ((⟨(a : ℕ) - d, by omega⟩ : Fin d) < i) := by
      rw [Fin.lt_def, Fin.lt_def, Fin.coe_natAdd]; simp only; omega
    by_cases h : a < Fin.natAdd d i
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

/-- `z ↦ (z|_{<d}, z|_{≥d})`. -/
def Z6e_split {d : ℕ} (z : Vec (d + d)) : Vec d × Vec d :=
  (fun l => z (Fin.castAdd d l), fun l => z (Fin.natAdd d l))

theorem Z6e_split_join {d : ℕ} (u x : Vec d) : Z6e_split (Z6e_join u x) = (u, x) := by
  unfold Z6e_split; simp only [Z6e_join_castAdd, Z6e_join_natAdd]

theorem Z6e_meas_split {d : ℕ} : Measurable (Z6e_split (d := d)) :=
  (measurable_pi_iff.2 fun l => measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun l => measurable_pi_apply _)

/-- a conditional d.f. of coordinate `d + i` of the joined vector given the first `d + i`
coordinates is a conditional d.f. of `q.2 i` given `(q.1, q.2^{<i})`. -/
theorem Z6e_transfer {d : ℕ} (Q : Measure (Vec d × Vec d)) (i : Fin d)
    (cF : Vec (d + d) → ℝ → ℝ)
    (h : IsCondCDF (Q.map (fun q => ((0 : Vec (d + d)), Z6e_join q.1 q.2))) (Fin.natAdd d i)
      (fun _ z => cF z)) :
    IsCondCDF Q i (fun u x => cF (Z6e_join u x)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hg : Measurable (fun q : Vec d × Vec d => ((0 : Vec (d + d)), Z6e_join q.1 q.2)) :=
    measurable_const.prodMk Z6e_meas_join
  refine ⟨fun u x => h1 0 _, fun u x => ?_, fun t => (h3 t).comp hg, fun t B hB => ?_⟩
  · rw [h2 0 (Z6e_join u x), Z6e_trunc_join]
  · set B' : Set (Vec (d + d) × Vec (d + d)) := {p | Z6e_split p.2 ∈ B} with hB'
    have hB'm : MeasurableSet B' := (Z6e_meas_split.comp measurable_snd) hB
    have key := h4 t B' hB'm
    have hS1 : MeasurableSet {p : Vec (d + d) × Vec (d + d) |
        (p.1, truncBelow (Fin.natAdd d i) p.2) ∈ B' ∧ p.2 (Fin.natAdd d i) < t} :=
      ((measurable_fst.prodMk ((ZQ_measurable_trunc _).comp measurable_snd)) hB'm).inter
        (measurableSet_lt ((measurable_pi_apply _).comp measurable_snd) measurable_const)
    have hS2 : MeasurableSet {p : Vec (d + d) × Vec (d + d) |
        (p.1, truncBelow (Fin.natAdd d i) p.2) ∈ B'} :=
      (measurable_fst.prodMk ((ZQ_measurable_trunc _).comp measurable_snd)) hB'm
    rw [Measure.map_apply hg hS1, setLIntegral_map hS2 ((h3 t).ennreal_ofReal) hg] at key
    have e1 : (fun q : Vec d × Vec d => ((0 : Vec (d + d)), Z6e_join q.1 q.2)) ⁻¹'
        {p : Vec (d + d) × Vec (d + d) |
          (p.1, truncBelow (Fin.natAdd d i) p.2) ∈ B' ∧ p.2 (Fin.natAdd d i) < t} =
        {q | (q.1, truncBelow i q.2) ∈ B ∧ q.2 i < t} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hB', Z6e_trunc_join, Z6e_split_join,
        Z6e_join_natAdd]
    have e2 : (fun q : Vec d × Vec d => ((0 : Vec (d + d)), Z6e_join q.1 q.2)) ⁻¹'
        {p : Vec (d + d) × Vec (d + d) | (p.1, truncBelow (Fin.natAdd d i) p.2) ∈ B'} =
        {q | (q.1, truncBelow i q.2) ∈ B} := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hB', Z6e_trunc_join, Z6e_split_join]
    rw [e1, e2] at key
    exact key

/-- the Gaussian source: the constant `Φ_σ` is a version of the conditional d.f. -/
theorem Z6e_gauss_cond (D n : ℕ) (i : Fin D) :
    IsCondCDF ((Measure.pi fun _ : Fin D => gaussianReal 0 (Z6c_vN n)).map
      (fun v => ((0 : Vec D), v))) i (fun _ _ t => PhiS (Real.sqrt (2 ^ n)) t) := by
  have hσ : 0 < Real.sqrt (2 ^ n) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨hcdf, -⟩ := Z6c_PhiS_cdf hσ
  refine ⟨fun _ _ => hcdf, fun _ _ => rfl, fun t => measurable_const, fun t B hB => ?_⟩
  set γ : Fin D → Measure ℝ := fun _ => gaussianReal 0 (Z6c_vN n)
  have hmeas : Measurable (fun v : Vec D => ((0 : Vec D), v)) := by fun_prop
  have hB' : MeasurableSet {q : Vec D × Vec D | (q.1, truncBelow i q.2) ∈ B} :=
    (measurable_fst.prodMk ((ZQ_measurable_trunc i).comp measurable_snd)) hB
  have hA : MeasurableSet {x : Vec D | ((0 : Vec D), x) ∈ B} := hmeas hB
  have hIio : MeasurableSet {q : Vec D × Vec D | q.2 i < t} :=
    measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const
  have e1 : (fun v : Vec D => ((0 : Vec D), v)) ⁻¹'
      ({q : Vec D × Vec D | (q.1, truncBelow i q.2) ∈ B} ∩ {q | q.2 i < t}) =
      {v | truncBelow i v ∈ {x | ((0:Vec D), x) ∈ B}} ∩ {v | v i ∈ Iio t} := rfl
  have e2 : (fun v : Vec D => ((0 : Vec D), v)) ⁻¹' {q : Vec D × Vec D | (q.1, truncBelow i q.2) ∈ B}
      = {v | truncBelow i v ∈ {x | ((0:Vec D), x) ∈ B}} := rfl
  rw [show {q : Vec D × Vec D | (q.1, truncBelow i q.2) ∈ B ∧ q.2 i < t} =
      {q : Vec D × Vec D | (q.1, truncBelow i q.2) ∈ B} ∩ {q | q.2 i < t} from rfl,
    Measure.map_apply hmeas (hB'.inter hIio), setLIntegral_const, Measure.map_apply hmeas hB', e1, e2,
    Z6c_pi_indep_trunc γ i hA measurableSet_Iio, mul_comm]
  congr 1
  have hna : (gaussianReal 0 (Z6c_vN n)) {t} = 0 := by
    have hv : Z6c_vN n ≠ 0 := by
      intro h; have := Z6c_vN_coe n; rw [h] at this; norm_num at this
      exact absurd this (by positivity)
    rw [gaussianReal_of_var_ne_zero _ hv]
    exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)
  rw [show γ i = gaussianReal 0 (Z6c_vN n) from rfl, measure_congr (Iio_ae_eq_Iic' hna), PhiS,
    cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

/-- `(V_{n,k}, Ṽ_{n,k})` is `N(0, 2^n I_{2d})` with independent coordinates. -/
theorem Z6e_gauss_pair {d N n k : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hk : k < 2 ^ (N - n)) :
    (piLaws N fun _ => stdGauss d).map (Z6e_jmap n k) =
      Measure.pi fun _ : Fin (d + d) => gaussianReal 0 (Z6c_vN n) := by
  have hPeq : (piLaws N fun _ => stdGauss d) = Measure.pi fun _ : Fin (2 ^ N) => stdGauss d := rfl
  rw [hPeq, Z6e_PL_sum]
  haveI : ∀ i : Fin (2 ^ N), IsProbabilityMeasure ((stdGauss d).map
      (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i))) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (ClassA_linmap_meas _).aemeasurable).2
      inferInstance
  have : IsProbabilityMeasure (sumLaw fun i : Fin (2 ^ N) => (stdGauss d).map
      (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i))) := by
    unfold sumLaw
    exact (Measure.isProbabilityMeasure_map_iff ClassA_meas_sum.aemeasurable).2 inferInstance
  refine ClassA_ext_charFunV _ _ fun t => ?_
  have h := Z6c_charFun_sum (fun i : Fin (2 ^ N) => (stdGauss d).map
      (Z6e_liftL d (Z6e_w n k i) (Z6e_s n k i))) 0 t
  rw [ClassA_conj_zero] at h
  rw [h, Z6c_charFun_pi_gauss, Z6c_vN_coe]
  have hT0 : ∀ a b : ℝ, Z6e_liftT d a b 0 = 0 := fun a b => by
    funext l; simp [Z6e_liftT]
  simp_rw [Z6e_charFun_lift, hT0, ClassA_conj_zero, Z6c_charFun_stdGauss]
  rw [← Complex.exp_sum]
  congr 1
  obtain ⟨hw, hs⟩ := Z6e_sums (k := k) hn hnN hk
  have hco := fun i : Fin (2 ^ N) => Z6e_coef (k := k) hn (i : ℕ)
  have hsum : ∑ i : Fin (2 ^ N), ∑ l, Z6e_liftT d (Z6e_w n k i) (Z6e_s n k i) t l ^ 2 =
      2 ^ n * ∑ a, t a ^ 2 := by
    rw [Finset.sum_comm, Fin.sum_univ_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Z6e_liftT]
    have e : ∀ i : Fin (2 ^ N), (Z6e_w n k i * t (Fin.castAdd d l) +
        Z6e_s n k i * t (Fin.natAdd d l)) ^ 2 =
        Z6e_w n k i * t (Fin.castAdd d l) ^ 2 + 2 * Z6e_s n k i * t (Fin.castAdd d l) *
          t (Fin.natAdd d l) + Z6e_w n k i * t (Fin.natAdd d l) ^ 2 := by
      intro i
      have h1 := (hco i).1; have h2 := (hco i).2.1; have h3 := (hco i).2.2
      linear_combination t (Fin.castAdd d l) ^ 2 * h1 + t (Fin.natAdd d l) ^ 2 * h2 +
        2 * t (Fin.castAdd d l) * t (Fin.natAdd d l) * h3
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hw, hs]
    ring
  rw [← hsum]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]

/-! ## Step 4b: the pair analogue of Gap 1 (identification of the conditional d.f.s a.e.) -/

theorem Z6e_restr_agree {d N n k : ℕ} (hnN : n ≤ N) (hk : k < 2 ^ (N - n)) (x : ℕ → Vec d) :
    ∀ i ∈ Finset.Ico (k * 2 ^ n) ((k + 1) * 2 ^ n), ext0 (restr N x) i = x i := by
  intro i hi
  have hN : 2 ^ N = 2 ^ (N - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
  have hk' : (k + 1) * 2 ^ n ≤ 2 ^ N := by rw [hN]; exact Nat.mul_le_mul_right _ hk
  simp only [Finset.mem_Ico] at hi
  have : i < 2 ^ N := by omega
  simp [ext0, restr, this]

theorem Z6e_pair_join {d N : ℕ} (P : Measure (Fin (2 ^ N) → Vec d)) (n k : ℕ) :
    (pairLaw N P n k).map (fun q => ((0 : Vec (d + d)), Z6e_join q.1 q.2)) =
      (P.map (Z6e_jmap n k)).map (fun z => ((0 : Vec (d + d)), z)) := by
  unfold pairLaw
  rw [Measure.map_map (measurable_const.prodMk Z6e_meas_join)
      ((ZQ_measurable_blockSum n k).prodMk (ZQ_measurable_blockDiff n k)),
    Measure.map_map (g := fun z : Vec (d + d) => ((0 : Vec (d + d)), z)) (by fun_prop)
      (Z6e_meas_jmap n k)]
  rfl

theorem Z6e_pairLaw_prob {d N : ℕ} (P : Measure (Fin (2 ^ N) → Vec d)) [IsProbabilityMeasure P]
    (n k : ℕ) : IsProbabilityMeasure (pairLaw N P n k) := by
  unfold pairLaw
  exact (Measure.isProbabilityMeasure_map_iff ((ZQ_measurable_blockSum n k).prodMk
    (ZQ_measurable_blockDiff n k)).aemeasurable).2 inferInstance

/-- **Gap 1 for (6.18), source half**: a.e. the Gaussian d.f.s at `Ṽ_{n,k}` are `Φ_σ`. -/
theorem Z6e_SG_ae {d N : ℕ} (SG : CDFSystem d)
    (hSG : IsCDFSystem N (piLaws N fun _ => stdGauss d) SG) :
    ∀ᵐ y ∂(piLaws N fun _ => stdGauss d), ∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
      ∀ i : Fin d, SG.diff n k i (blockSum (ext0 y) n k) (truncBelow i (blockDiff (ext0 y) n k))
        (blockDiff (ext0 y) n k i) = PhiS (Real.sqrt (2 ^ n)) (blockDiff (ext0 y) n k i) := by
  have hP : IsProbabilityMeasure (piLaws N fun _ => stdGauss d) := by
    unfold piLaws; infer_instance
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
  by_cases hc : 1 ≤ n ∧ n ≤ N ∧ k < 2 ^ (N - n)
  · obtain ⟨hn, hnN, hk⟩ := hc
    have hQ := Z6e_pairLaw_prob (piLaws N fun _ => stdGauss d) n k
    have hall : ∀ i : Fin d, ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
        SG.diff n k i (blockSum (ext0 y) n k) (truncBelow i (blockDiff (ext0 y) n k))
          (blockDiff (ext0 y) n k i) = PhiS (Real.sqrt (2 ^ n)) (blockDiff (ext0 y) n k i) := by
      intro i
      have hcond : IsCondCDF ((pairLaw N (piLaws N fun _ => stdGauss d) n k).map
          (fun q => ((0 : Vec (d + d)), Z6e_join q.1 q.2))) (Fin.natAdd d i)
          (fun _ _ t => PhiS (Real.sqrt (2 ^ n)) t) := by
        rw [Z6e_pair_join, Z6e_gauss_pair hn hnN hk]
        exact Z6e_gauss_cond (d + d) n (Fin.natAdd d i)
      have htr := Z6e_transfer _ i (fun _ t => PhiS (Real.sqrt (2 ^ n)) t) hcond
      have hu := Z6c_cond_unique _ i (hSG.2 n hn hnN k hk i) htr
      have hm : Measurable fun y : Fin (2 ^ N) → Vec d =>
          (blockSum (ext0 y) n k, blockDiff (ext0 y) n k) :=
        (ZQ_measurable_blockSum n k).prodMk (ZQ_measurable_blockDiff n k)
      have := ae_of_ae_map hm.aemeasurable hu
      filter_upwards [this] with y hy
      have e := (hSG.2 n hn hnN k hk i).2.1 (blockSum (ext0 y) n k) (blockDiff (ext0 y) n k)
      rw [← e]; exact congrFun hy _
    filter_upwards [ae_all_iff.2 hall] with y hy
    intro _ _ _ i
    exact hy i
  · exact Eventually.of_forall fun y hn hnN hk => absurd ⟨hn, hnN, hk⟩ hc

/-- **Gap 1 for (6.18), target half.** -/
theorem Z6e_SF_ae (H : SmoothH) {d N : ℕ} {τ : ℝ} {F : ℕ → Measure (Vec d)}
    (hF : ∀ k, StdSummand d τ (F k)) (SF SG : CDFSystem d)
    (hSF : IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF)
    (hSG : IsCDFSystem N (piLaws N fun _ => stdGauss d) SG) :
    ∀ᵐ y ∂(piLaws N fun _ => stdGauss d), ∀ n k : ℕ, ∀ hn : 1 ≤ n, n ≤ N → k < 2 ^ (N - n) →
      ∀ (i : Fin d) (p : Vec (d + (i : ℕ) + 1) → ℝ),
        IsContDensity (Z6e_PL (piLaws N fun k => Psi H (F k)) n k
          (show d + (i : ℕ) + 1 ≤ d + d by omega)) p →
        SF.diff n k i (schemeU SG SF N (ext0 y) (N - n) k)
            (truncBelow i (schemeUt SG SF N (ext0 y) n k)) =
          Z6c_cd p ((Z6e_join (schemeU SG SF N (ext0 y) (N - n) k)
            (schemeUt SG SF N (ext0 y) n k)) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega)) := by
  have hPF : ∀ k, IsProbabilityMeasure (Psi H (F k)) := fun k =>
    @Z6c_psi_prob H d (F k) (hF k).1.2.1
  have hPFm : IsProbabilityMeasure (piLaws N fun k => Psi H (F k)) := by
    unfold piLaws; infer_instance
  have h50 := claim_5_0 d N (fun k => Psi H (F k)) (fun _ => stdGauss d) hPF
    (fun _ => inferInstance) (fun _ => Z6c_stdGauss_ac d) SF SG hSF hSG
  have hsm : AEMeasurable (schemeMap SG SF N) (piLaws N fun _ => stdGauss d) := by
    refine Measurable.aemeasurable (measurable_pi_iff.2 fun k => ?_)
    exact ZQ_measurable_schemeU (ZQ_good_of hSG) (ZQ_good_of hSF) (fun y => ext0 y)
      (fun i => ZQ_measurable_ext0 i) N le_rfl k k.isLt
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
  by_cases hc : 1 ≤ n ∧ n ≤ N ∧ k < 2 ^ (N - n)
  · obtain ⟨hn, hnN, hk⟩ := hc
    have hQ := Z6e_pairLaw_prob (piLaws N fun k => Psi H (F k)) n k
    set μ := (piLaws N fun k => Psi H (F k)).map (Z6e_jmap n k) with hμ
    have hμP : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff (Z6e_meas_jmap n k).aemeasurable).2 hPFm
    have hall : ∀ i : Fin d, ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
        ∀ (p : Vec (d + (i : ℕ) + 1) → ℝ),
        IsContDensity (Z6e_PL (piLaws N fun k => Psi H (F k)) n k
          (show d + (i : ℕ) + 1 ≤ d + d by omega)) p →
        SF.diff n k i (schemeU SG SF N (ext0 y) (N - n) k)
            (truncBelow i (schemeUt SG SF N (ext0 y) n k)) =
          Z6c_cd p ((Z6e_join (schemeU SG SF N (ext0 y) (N - n) k)
            (schemeUt SG SF N (ext0 y) n k)) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega)) := by
      intro i
      by_cases hex : ∃ p₀ : Vec (d + (i : ℕ) + 1) → ℝ, IsContDensity (Z6e_PL
          (piLaws N fun k => Psi H (F k)) n k (show d + (i : ℕ) + 1 ≤ d + d by omega)) p₀
      · obtain ⟨p₀, hp₀⟩ := hex
        have hcond0 := Z6c_target_cond μ (Fin.natAdd d i) (p := p₀) hp₀
        rw [← Z6e_pair_join] at hcond0
        have htr := Z6e_transfer _ i _ hcond0
        have hu := Z6c_cond_unique _ i (hSF.2 n hn hnN k hk i) htr
        have hm : Measurable fun y : Fin (2 ^ N) → Vec d =>
            (blockSum (ext0 y) n k, blockDiff (ext0 y) n k) :=
          (ZQ_measurable_blockSum n k).prodMk (ZQ_measurable_blockDiff n k)
        have hu2 := ae_of_ae_map hm.aemeasurable hu
        rw [← h50] at hu2
        have hu3 := ae_of_ae_map hsm hu2
        filter_upwards [hu3] with y hy
        intro p hp
        rw [Z6c_contDensity_unique hp hp₀]
        have hag := Z6e_restr_agree hnN hk (schemeX SG SF N (ext0 y))
        have e1 : blockSum (ext0 (schemeMap SG SF N y)) n k = schemeU SG SF N (ext0 y) (N - n) k := by
          rw [schemeMap, ZQ_blockSum_congr hag, (eq_5_12 d SG SF N (ext0 y) n k hnN).1]
        have e2 : blockDiff (ext0 (schemeMap SG SF N y)) n k = schemeUt SG SF N (ext0 y) n k := by
          rw [schemeMap, ZQ_blockDiff_congr hn hag, (eq_5_12 d SG SF N (ext0 y) n k hnN).2 hn]
        simp only [e1, e2] at hy
        have e := (hSF.2 n hn hnN k hk i).2.1 (schemeU SG SF N (ext0 y) (N - n) k)
          (schemeUt SG SF N (ext0 y) n k)
        rw [← e]
        exact hy
      · exact Eventually.of_forall fun y p hp => absurd ⟨p, hp⟩ hex
    filter_upwards [ae_all_iff.2 hall] with y hy
    intro _ _ _ i
    exact hy i
  · exact Eventually.of_forall fun y hn hnN hk => absurd ⟨hn, hnN, hk⟩ hc

/-! ## Step 5: (6.18) and the assembly of Lemma 6.5 -/

/-- **Lemma 6.5 b), (6.18)**, in the exact form of the second clause of `Zaitsev.lemma_6_5`. -/
theorem Z6e_6_18 (h214 : Imported.Lemma214) (H : SmoothH) :
    ∃ c₂₁ c₂₂ c₂₃ : ℝ, 0 < c₂₁ ∧ 0 < c₂₂ ∧ 0 < c₂₃ ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ SF SG : CDFSystem d,
          IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF →
          IsCDFSystem N (piLaws N fun _ => stdGauss d) SG →
          ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            (∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
              dt ≤ c₂₁ * (2 : ℝ) ^ ((n : ℝ) / 2) →
              max ‖blockSum X n k‖ ‖blockDiff X n k‖ ≤ c₂₃ * 2 ^ n / dt →
              ‖blockDiff X n k - blockDiff Y n k‖ ≤
                c₂₂ * dt * (1 + (2 : ℝ) ^ (-(n : ℝ)) *
                  max (‖blockSum X n k‖ ^ 2) (‖blockDiff X n k‖ ^ 2))) := by
  obtain ⟨c21, c22, c23, h21, h22, h23, hcore⟩ := Z6e_core h214 H
  refine ⟨c21, c22, c23, h21, h22, h23, fun d N τ F hd hN hτ hF SF SG hSF hSG => ?_⟩
  filter_upwards [Z6e_SG_ae SG hSG, Z6e_SF_ae H hF SF SG hSF hSG] with y hS hT
  intro X Y dt n k hn hnN hk h1 h2
  simp only [X, Y, dt] at h1 h2 ⊢
  rw [(eq_5_12 d SG SF N (ext0 y) n k hnN).1, (eq_5_12 d SG SF N (ext0 y) n k hnN).2 hn] at h2 ⊢
  exact hcore d N τ F hd hτ hF n k hn hnN hk
    (fun j v => SG.diff n k j (blockSum (ext0 y) n k) v)
    (fun j x => SF.diff n k j (schemeU SG SF N (ext0 y) (N - n) k) x)
    (schemeU SG SF N (ext0 y) (N - n) k) (blockDiff (ext0 y) n k)
    (hS n k hn hnN hk) (hT n k hn hnN hk) h1 h2

/-- **Lemma 6.5** (p. 71), (6.17)–(6.18), in the setting of Theorem 6.4
(`U = blockSum X`, `Ũ = blockDiff X`, `V = blockSum Y`, `Ṽ = blockDiff Y`).

FAITHFULNESS NOTE: holds for a.e. Gaussian source family `y` (any versions of the r.c.d.f.s). -/
theorem _root_.Zaitsev.lemma_6_5 :
    ∀ H : SmoothH, ∃ c₁₈ c₁₉ c₂₀ c₂₁ c₂₂ c₂₃ : ℝ, 0 < c₁₈ ∧ 0 < c₁₉ ∧ 0 < c₂₀ ∧ 0 < c₂₁ ∧
      0 < c₂₂ ∧ 0 < c₂₃ ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ SF SG : CDFSystem d,
          IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF →
          IsCDFSystem N (piLaws N fun _ => stdGauss d) SG →
          ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            -- (6.17)
            (dt ≤ c₁₈ * (2 : ℝ) ^ ((N : ℝ) / 2) → ‖blockSum X N 0‖ ≤ c₂₀ * 2 ^ N / dt →
              ‖blockSum X N 0 - blockSum Y N 0‖ ≤
                c₁₉ * dt * (1 + (2 : ℝ) ^ (-(N : ℝ)) * ‖blockSum X N 0‖ ^ 2)) ∧
            -- (6.18)
            (∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
              dt ≤ c₂₁ * (2 : ℝ) ^ ((n : ℝ) / 2) →
              max ‖blockSum X n k‖ ‖blockDiff X n k‖ ≤ c₂₃ * 2 ^ n / dt →
              ‖blockDiff X n k - blockDiff Y n k‖ ≤
                c₂₂ * dt * (1 + (2 : ℝ) ^ (-(n : ℝ)) *
                  max (‖blockSum X n k‖ ^ 2) (‖blockDiff X n k‖ ^ 2))) := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  intro H
  obtain ⟨c18, c19, c20, h18, h19, h20, hA⟩ := Z6c_6_17 h214 H
  obtain ⟨c21, c22, c23, h21, h22, h23, hB⟩ := Z6e_6_18 h214 H
  refine ⟨c18, c19, c20, c21, c22, c23, h18, h19, h20, h21, h22, h23,
    fun d N τ F hd hN hτ hF SF SG hSF hSG => ?_⟩
  filter_upwards [hA d N τ F hd hN hτ hF SF SG hSF hSG, hB d N τ F hd hN hτ hF SF SG hSF hSG]
    with y h1 h2
  exact ⟨h1, h2⟩

end Zaitsev.Proved
