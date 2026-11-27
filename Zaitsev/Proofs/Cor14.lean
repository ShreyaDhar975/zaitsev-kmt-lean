import Zaitsev.Proofs.ClassA
import Zaitsev.Proofs.Laplace

/-!
# Zaitsev (1998): Claim 1.4a and Corollary 1.4 (WP14)

* `Zaitsev.claim_1_4a`: finite exponential moments near `0`
  give `F ∈ A_d(c(F))`.  Helpers `ZC_L_*`.  Analyticity of `z ↦ ∫ G e^{⟨z,x⟩} dF` (no Hartogs
  theorem is available in Mathlib) is obtained from an explicit power series at every point of a
  small polydisc; the third-derivative bound (1.3) uses a quadratic-form comparison proved with an
  orthogonal basis for the covariance form (so degenerate covariances are covered).
* `cor_1_4_of_thm_1_3` (proved): Corollary 1.4 **assuming the statement of Theorem 1.3**
  (`ZC_Thm13`, an explicit hypothesis; Theorem 1.3 is proved in `Final.lean`).  Helpers `ZC_*`.
  Steps: normalisation to `cov = I` (`T = S^{-1/2}` pseudo-inverse via the CFC, plus independent
  Gaussian noise on `ker S`, so no dimension reduction is needed); Theorem 1.3 applied on blocks of
  doubly-exponential lengths `n_k = 2^{2^k}`; gluing with `Measure.infinitePi`; Markov +
  Borel–Cantelli give `Δ_k ≤ K 2^k` eventually, hence `O(log n)` (dyadic blocks would give only
  `O(log² n)`).
* `cor_1_4_reduction`: `thm_1_3`'s type implies `cor_1_4`'s type.
-/

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace Zaitsev.Proved

/-! ## Basic norms and the exponential moment -/

/-- `ℓ¹` norm `N(x) = Σ_j |x_j|`. -/
def ZC_L_N {d : ℕ} (x : Vec d) : ℝ := ∑ j, |x j|

/-- `ℓ_w(x) = Σ_j w_j x_j`. -/
def ZC_L_ell {d : ℕ} (w : Fin d → ℂ) (x : Vec d) : ℂ := ∑ j, w j * (x j : ℂ)

theorem ZC_L_N_nonneg {d : ℕ} (x : Vec d) : 0 ≤ ZC_L_N x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem ZC_L_N_cont {d : ℕ} : Continuous (fun x : Vec d => ZC_L_N x) := by
  unfold ZC_L_N; fun_prop

theorem ZC_L_ell_cont {d : ℕ} (w : Fin d → ℂ) : Continuous (fun x : Vec d => ZC_L_ell w x) := by
  unfold ZC_L_ell; fun_prop

theorem ZC_L_ell_bound {d : ℕ} (w : Fin d → ℂ) (x : Vec d) :
    ‖ZC_L_ell w x‖ ≤ ‖w‖ * ZC_L_N x := by
  unfold ZC_L_ell ZC_L_N
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w j) (abs_nonneg _)

theorem ZC_L_ell_add {d : ℕ} (z y : Fin d → ℂ) (x : Vec d) :
    ZC_L_ell (z + y) x = ZC_L_ell z x + ZC_L_ell y x := by
  simp [ZC_L_ell, add_mul, Finset.sum_add_distrib]

theorem ZC_L_exp_bound {d : ℕ} (w : Fin d → ℂ) (x : Vec d) :
    ‖Complex.exp (ZC_L_ell w x)‖ ≤ Real.exp (‖w‖ * ZC_L_N x) := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (ZC_L_ell_bound w x))

theorem ZC_L_abs_le_N {d : ℕ} (x : Vec d) (j : Fin d) : |x j| ≤ ZC_L_N x :=
  Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem ZC_L_enorm2_le_N {d : ℕ} (x : Vec d) : enorm2 x ≤ ZC_L_N x := by
  unfold enorm2
  rw [Real.sqrt_le_left (ZC_L_N_nonneg x)]
  unfold ZC_L_N
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc x i ^ 2 = |x i| * |x i| := by rw [← sq, sq_abs]
    _ ≤ ∑ j, |x i| * |x j| :=
      Finset.single_le_sum (f := fun j => |x i| * |x j|)
        (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

theorem ZC_L_norm_le_cnorm2 {d : ℕ} (z : Fin d → ℂ) : ‖z‖ ≤ cnorm2 z := by
  unfold cnorm2
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [← Real.sqrt_sq (norm_nonneg (z i))]
  refine Real.sqrt_le_sqrt ?_
  rw [← Complex.normSq_eq_norm_sq]
  exact Finset.single_le_sum (f := fun j => Complex.normSq (z j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem ZC_L_dot_abs_le {d : ℕ} (u x : Vec d) : |dot u x| ≤ enorm2 u * ZC_L_N x :=
  (ZL_dot_abs u x).trans (mul_le_mul_of_nonneg_left (ZC_L_enorm2_le_N x) (Real.sqrt_nonneg _))

/-- exponential moments near `0` give `∫ e^{δ N} < ∞`. -/
theorem ZC_L_expmom {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    (hV : ∃ V ∈ 𝓝 (0 : Vec d), ∀ h ∈ V, Integrable (fun x => Real.exp (dot h x)) F) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Integrable (fun x => Real.exp (δ * ZC_L_N x)) F := by
  obtain ⟨V, hV0, hVi⟩ := hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV0
  set s := min (ε / 2) 1 with hs
  have hs0 : 0 < s := lt_min (by linarith) one_pos
  have hsε : s < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hint : ∀ (σ : ℝ), |σ| = 1 → ∀ j : Fin d,
      Integrable (fun x : Vec d => Real.exp (σ * s * x j)) F := by
    intro σ hσ j
    have hmem : (σ * s) • (Pi.single j 1 : Vec d) ∈ V := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul, hσ,
        abs_of_pos hs0]
      have : ‖(Pi.single j 1 : Vec d)‖ = 1 := by
        rw [Pi.norm_single]; simp
      rw [this]; linarith
    have := hVi _ hmem
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [dot, Pi.single_apply, Finset.sum_ite_eq', mul_comm, mul_left_comm]
  refine ⟨s / (d + 1), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have : s ≤ 1 := min_le_right _ _
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  · have h1 : Integrable (fun x : Vec d =>
        ∑ j, (Real.exp (1 * s * x j) + Real.exp ((-1) * s * x j))) F :=
      integrable_finsetSum _ fun j _ => (hint 1 abs_one j).add (hint (-1) (by norm_num) j)
    have hg : Integrable (fun x : Vec d =>
        (1 : ℝ) + ∑ j, (Real.exp (1 * s * x j) + Real.exp ((-1) * s * x j))) F :=
      (integrable_const (1 : ℝ)).add h1
    refine hg.mono' (Real.continuous_exp.comp (continuous_const.mul ZC_L_N_cont)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases isEmpty_or_nonempty (Fin d) with hd | hd
    · have : ZC_L_N x = 0 := by simp [ZC_L_N]
      rw [this, mul_zero, Real.exp_zero]
      have : (0 : ℝ) ≤ ∑ j, (Real.exp (1 * s * x j) + Real.exp ((-1) * s * x j)) :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith
    · obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
        Finset.univ_nonempty
      have hN : ZC_L_N x ≤ d * |x j0| := by
        unfold ZC_L_N
        have := Finset.sum_le_card_nsmul Finset.univ (fun j => |x j|) (|x j0|)
          (fun j hj => hj0 j hj)
        simpa using this
      have h1 : s / (d + 1) * ZC_L_N x ≤ s * |x j0| := by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hN hs0.le
        nlinarith [abs_nonneg (x j0)]
      have h2 : Real.exp (s * |x j0|) ≤ Real.exp (1 * s * x j0) + Real.exp ((-1) * s * x j0) := by
        rcases abs_choice (x j0) with h | h <;> rw [h]
        · rw [show (1:ℝ) * s * x j0 = s * x j0 by ring]; linarith [Real.exp_pos ((-1) * s * x j0)]
        · rw [show (-1:ℝ) * s * x j0 = s * -x j0 by ring]; linarith [Real.exp_pos (1 * s * x j0)]
      have h3 : Real.exp (1 * s * x j0) + Real.exp ((-1) * s * x j0) ≤
          ∑ j, (Real.exp (1 * s * x j) + Real.exp ((-1) * s * x j)) :=
        Finset.single_le_sum (f := fun j => Real.exp (1 * s * x j) + Real.exp ((-1) * s * x j))
          (fun j _ => by positivity) (Finset.mem_univ j0)
      have := Real.exp_le_exp.2 h1
      linarith

/-- `(1+t)^k e^{a t} ≤ K e^{δ t}` for `a < δ`. -/
theorem ZC_L_poly_le_exp (k : ℕ) {a δ : ℝ} (had : a < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ k * Real.exp (a * t) ≤ K * Real.exp (δ * t) := by
  set η := δ - a with hη
  have hη0 : 0 < η := by linarith
  refine ⟨k.factorial / η ^ k * Real.exp η, by positivity, fun t ht => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (η * (1 + t)) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  have h2 : (1 + t) ^ k ≤ k.factorial / η ^ k * Real.exp η * Real.exp (η * t) := by
    rw [mul_assoc, ← Real.exp_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : η + η * t = η * (1 + t) := by ring
    rw [this]; nlinarith [Real.exp_pos (η * (1 + t))]
  calc (1 + t) ^ k * Real.exp (a * t)
      ≤ k.factorial / η ^ k * Real.exp η * Real.exp (η * t) * Real.exp (a * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = k.factorial / η ^ k * Real.exp η * Real.exp (δ * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; rw [hη]; ring

/-- functions bounded by `C (1+N)^k e^{aN}` are integrable for `a < δ`. -/
theorem ZC_L_int_of_bound {d : ℕ} {F : Measure (Vec d)} [IsFiniteMeasure F] {δ : ℝ}
    (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F) {a : ℝ} (had : a < δ)
    {E : Type*} [NormedAddCommGroup E] {f : Vec d → E} (hf : AEStronglyMeasurable f F)
    (C : ℝ) (k : ℕ) (hb : ∀ x, ‖f x‖ ≤ C * (1 + ZC_L_N x) ^ k * Real.exp (a * ZC_L_N x)) :
    Integrable f F := by
  obtain ⟨K, hK0, hK⟩ := ZC_L_poly_le_exp k had
  refine (hδ.const_mul (|C| * K)).mono' hf (Eventually.of_forall fun x => ?_)
  refine (hb x).trans ?_
  have h1 := hK (ZC_L_N x) (ZC_L_N_nonneg x)
  have h2 : 0 ≤ (1 + ZC_L_N x) ^ k * Real.exp (a * ZC_L_N x) := by
    have := ZC_L_N_nonneg x; positivity
  calc C * (1 + ZC_L_N x) ^ k * Real.exp (a * ZC_L_N x)
      ≤ |C| * ((1 + ZC_L_N x) ^ k * Real.exp (a * ZC_L_N x)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) h2
    _ ≤ |C| * (K * Real.exp (δ * ZC_L_N x)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = |C| * K * Real.exp (δ * ZC_L_N x) := by ring

/-! ## Power series of `y ↦ ∫ g e^{ℓ_y}` -/

theorem ZC_L_sum_prod {d n : ℕ} {R : Type*} [CommSemiring R] (f : Fin d → R) :
    ∑ i : Fin n → Fin d, ∏ k, f (i k) = (∑ j, f j) ^ n := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

theorem ZC_L_powN_le {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    t ^ n ≤ n.factorial / r ^ n * Real.exp (r * t) := by
  have h := Real.pow_div_factorial_le_exp (r * t) (by positivity) n
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [mul_comm (r ^ n) (t ^ n), mul_comm (Real.exp (r * t)) (n.factorial : ℝ)]

/-- coefficient `c_i = (1/n!) ∫ g ∏_k x_{i_k}`. -/
def ZC_L_coef {d : ℕ} (F : Measure (Vec d)) (g : Vec d → ℂ) (n : ℕ) (i : Fin n → Fin d) : ℂ :=
  (∫ x, g x * ∏ k, ((x (i k) : ℝ) : ℂ) ∂F) / n.factorial

/-- the formal power series of `y ↦ ∫ g e^{ℓ_y}` at `0`. -/
def ZC_L_ps {d : ℕ} (F : Measure (Vec d)) (g : Vec d → ℂ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ := fun n =>
  ∑ i : Fin n → Fin d, ZC_L_coef F g n i •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
      (fun k => ContinuousLinearMap.proj (i k))

theorem ZC_L_ps_apply {d : ℕ} (F : Measure (Vec d)) (g : Vec d → ℂ) (n : ℕ)
    (m : Fin n → (Fin d → ℂ)) :
    ZC_L_ps F g n m = ∑ i : Fin n → Fin d, ZC_L_coef F g n i * ∏ k, m k (i k) := by
  simp [ZC_L_ps, ContinuousMultilinearMap.mkPiAlgebra_apply]

section PS

variable {d : ℕ} {F : Measure (Vec d)} [IsFiniteMeasure F] {g : Vec d → ℂ} {r : ℝ}

omit [IsFiniteMeasure F] in
theorem ZC_L_intmono (hI : Integrable (fun x => ‖g x‖ * Real.exp (r * ZC_L_N x)) F)
    {E : Type*} [NormedAddCommGroup E] {f : Vec d → E} (hf : AEStronglyMeasurable f F) (K : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ K * (‖g x‖ * Real.exp (r * ZC_L_N x))) : Integrable f F :=
  (hI.const_mul K).mono' hf (Eventually.of_forall hb)

omit [IsFiniteMeasure F] in
theorem ZC_L_prod_norm (x : Vec d) {n : ℕ} (i : Fin n → Fin d) :
    ‖∏ k, ((x (i k) : ℝ) : ℂ)‖ ≤ ZC_L_N x ^ n := by
  rw [norm_prod]
  calc ∏ k, ‖((x (i k) : ℝ) : ℂ)‖ ≤ ∏ _k : Fin n, ZC_L_N x :=
        Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact ZC_L_abs_le_N x (i k))
    _ = ZC_L_N x ^ n := by simp

omit [IsFiniteMeasure F] in
theorem ZC_L_int_coef (hg : Continuous g) (hr : 0 < r)
    (hI : Integrable (fun x => ‖g x‖ * Real.exp (r * ZC_L_N x)) F) {n : ℕ} (i : Fin n → Fin d) :
    Integrable (fun x => g x * ∏ k, ((x (i k) : ℝ) : ℂ)) F := by
  refine ZC_L_intmono hI ((hg.mul (continuous_finsetProd _ fun k _ =>
    Complex.continuous_ofReal.comp (continuous_apply _))).aestronglyMeasurable)
    (n.factorial / r ^ n) fun x => ?_
  rw [norm_mul]
  calc ‖g x‖ * ‖∏ k, ((x (i k) : ℝ) : ℂ)‖ ≤ ‖g x‖ * ZC_L_N x ^ n :=
        mul_le_mul_of_nonneg_left (ZC_L_prod_norm x i) (norm_nonneg _)
    _ ≤ ‖g x‖ * (n.factorial / r ^ n * Real.exp (r * ZC_L_N x)) :=
        mul_le_mul_of_nonneg_left (ZC_L_powN_le hr (ZC_L_N_nonneg x) n) (norm_nonneg _)
    _ = _ := by ring

omit [IsFiniteMeasure F] in
theorem ZC_L_ps_norm (hg : Continuous g) (hr : 0 < r)
    (hI : Integrable (fun x => ‖g x‖ * Real.exp (r * ZC_L_N x)) F) (n : ℕ) :
    ‖ZC_L_ps F g n‖ ≤ (∫ x, ‖g x‖ * ZC_L_N x ^ n ∂F) / n.factorial := by
  have hc : ∀ i : Fin n → Fin d, ‖ZC_L_coef F g n i‖ ≤
      (∫ x, ‖g x‖ * ∏ k, |x (i k)| ∂F) / n.factorial := by
    intro i
    unfold ZC_L_coef
    rw [norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans_eq ?_)
      (Nat.cast_nonneg _)
    congr 1; funext x
    simp [norm_prod, Complex.norm_real]
  have hsum : ∑ i : Fin n → Fin d, (∫ x, ‖g x‖ * ∏ k, |x (i k)| ∂F) / n.factorial =
      (∫ x, ‖g x‖ * ZC_L_N x ^ n ∂F) / n.factorial := by
    rw [← Finset.sum_div, ← integral_finsetSum]
    · congr 1; congr 1; funext x
      rw [← Finset.mul_sum, ZC_L_N, ZC_L_sum_prod (fun j => |x j|)]
    · intro i _
      have := (ZC_L_int_coef hg hr hI i).norm
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp [norm_prod, Complex.norm_real]
  refine ContinuousMultilinearMap.opNorm_le_bound (by
    have : 0 ≤ ∫ x, ‖g x‖ * ZC_L_N x ^ n ∂F := integral_nonneg fun x => by
      have := ZC_L_N_nonneg x; positivity
    positivity) fun m => ?_
  rw [ZC_L_ps_apply, ← hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul (hc i) (Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
    (fun k _ => norm_le_pi_norm (m k) (i k))) (Finset.prod_nonneg fun k _ => norm_nonneg _)
    (div_nonneg (integral_nonneg fun x => by positivity) (Nat.cast_nonneg _))

omit [IsFiniteMeasure F] in
theorem ZC_L_ps_diag (hg : Continuous g) (hr : 0 < r)
    (hI : Integrable (fun x => ‖g x‖ * Real.exp (r * ZC_L_N x)) F) (n : ℕ) (y : Fin d → ℂ) :
    ZC_L_ps F g n (fun _ => y) = (∫ x, g x * ZC_L_ell y x ^ n ∂F) / n.factorial := by
  rw [ZC_L_ps_apply]
  unfold ZC_L_coef
  simp_rw [div_mul_eq_mul_div, ← integral_mul_const]
  rw [← Finset.sum_div, ← integral_finsetSum]
  · congr 1; congr 1; funext x
    have h2 := ZC_L_sum_prod (n := n) (fun j => y j * ((x j : ℝ) : ℂ))
    rw [ZC_L_ell, ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  · intro i _
    exact (ZC_L_int_coef hg hr hI i).mul_const _

omit [IsFiniteMeasure F] in
theorem ZC_L_bnd_A {s : ℝ} (hs0 : 0 ≤ s) (hsr : s ≤ r) (n : ℕ) (x : Vec d) :
    ‖g x‖ * (s * ZC_L_N x) ^ n / n.factorial ≤ 1 * (‖g x‖ * Real.exp (r * ZC_L_N x)) := by
  rw [one_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.pow_div_factorial_le_exp _ (by
    have := ZC_L_N_nonneg x; positivity) n).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right hsr (ZC_L_N_nonneg x)

omit [IsFiniteMeasure F] in
theorem ZC_L_int_A (hg : Continuous g)
    (hI : Integrable (fun x => ‖g x‖ * Real.exp (r * ZC_L_N x)) F) {s : ℝ} (hs0 : 0 ≤ s)
    (hsr : s ≤ r) (n : ℕ) :
    Integrable (fun x => ‖g x‖ * (s * ZC_L_N x) ^ n / n.factorial) F :=
  ZC_L_intmono hI (((hg.norm.mul ((continuous_const.mul ZC_L_N_cont).pow n)).div_const
    _).aestronglyMeasurable) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := ZC_L_N_nonneg x; positivity)]
      exact ZC_L_bnd_A hs0 hsr n x)

omit [IsFiniteMeasure F] in
theorem ZC_L_hasSum (hg : Continuous g) (hr : 0 < r)
    (hI : Integrable (fun x => ‖g x‖ * Real.exp (r * ZC_L_N x)) F) {y : Fin d → ℂ}
    (hy : ‖y‖ < r) :
    HasSum (fun n => ZC_L_ps F g n (fun _ => y)) (∫ x, g x * Complex.exp (ZC_L_ell y x) ∂F) := by
  set s := ‖y‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  let T : ℕ → Vec d → ℂ := fun n x => g x * ZC_L_ell y x ^ n / n.factorial
  have hT : ∀ n x, ‖T n x‖ ≤ ‖g x‖ * (s * ZC_L_N x) ^ n / n.factorial := by
    intro n x
    simp only [T, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (ZC_L_ell_bound y x) n) (norm_nonneg _)) (Nat.cast_nonneg _)
  have hTint : ∀ n, Integrable (T n) F := fun n =>
    ZC_L_intmono hI (((hg.mul ((ZC_L_ell_cont y).pow n)).div_const _).aestronglyMeasurable) 1
      (fun x => (hT n x).trans (ZC_L_bnd_A hs0 hy.le n x))
  have hAint := ZC_L_int_A hg hI hs0 hy.le
  have hEint : Integrable (fun x => ‖g x‖ * Real.exp (s * ZC_L_N x)) F :=
    ZC_L_intmono hI ((hg.norm.mul (Real.continuous_exp.comp
      (continuous_const.mul ZC_L_N_cont))).aestronglyMeasurable) 1 (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_right hy.le (ZC_L_N_nonneg x))) (norm_nonneg _))
  have hsumA : Summable (fun n => ∫ x, ‖g x‖ * (s * ZC_L_N x) ^ n / n.factorial ∂F) := by
    refine summable_of_sum_range_le (c := ∫ x, ‖g x‖ * Real.exp (s * ZC_L_N x) ∂F)
      (fun n => integral_nonneg fun x => by have := ZC_L_N_nonneg x; positivity) fun m => ?_
    rw [← integral_finsetSum _ fun n _ => hAint n]
    refine integral_mono (integrable_finsetSum _ fun n _ => hAint n) hEint fun x => ?_
    dsimp only
    simp_rw [mul_div_assoc]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by
      have := ZC_L_N_nonneg x; positivity) m) (norm_nonneg _)
  have hsumT : Summable (fun n => ∫ x, ‖T n x‖ ∂F) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
      (fun n => integral_mono (hTint n).norm (hAint n) (fun x => hT n x)) hsumA
  have hpt : ∀ x, HasSum (fun n => T n x) (g x * Complex.exp (ZC_L_ell y x)) := by
    intro x
    have := (NormedSpace.expSeries_div_hasSum_exp (ZC_L_ell y x)).mul_left (g x)
    rw [← Complex.exp_eq_exp_ℂ] at this
    simpa only [T, mul_div_assoc] using this
  have heq : (fun n => ZC_L_ps F g n (fun _ => y)) = fun n => ∫ x, T n x ∂F := by
    funext n; rw [ZC_L_ps_diag hg hr hI, integral_div]
  have hsum2 : Summable (fun n => ∫ x, T n x ∂F) :=
    Summable.of_norm_bounded hsumT (fun n => norm_integral_le_integral_norm _)
  have htsum := integral_tsum_of_summable_integral_norm hTint hsumT
  have : ∫ x, g x * Complex.exp (ZC_L_ell y x) ∂F = ∫ x, ∑' n, T n x ∂F :=
    integral_congr_ae (Eventually.of_forall fun x => (hpt x).tsum_eq.symm)
  rw [heq, this, ← htsum]
  exact hsum2.hasSum

omit [IsFiniteMeasure F] in
theorem ZC_L_fps (hg : Continuous g) {ρ : NNReal} (hr : 0 < ρ)
    (hI : Integrable (fun x => ‖g x‖ * Real.exp (ρ * ZC_L_N x)) F) (f : (Fin d → ℂ) → ℂ)
    (z0 : Fin d → ℂ) (hf : ∀ y, f (z0 + y) = ∫ x, g x * Complex.exp (ZC_L_ell y x) ∂F) :
    HasFPowerSeriesOnBall f (ZC_L_ps F g) z0 ρ := by
  have hr' : (0 : ℝ) < ρ := hr
  refine ⟨?_, ENNReal.coe_pos.2 hr, fun {y} hy => ?_⟩
  · refine (ZC_L_ps F g).le_radius_of_bound (∫ x, ‖g x‖ * Real.exp (ρ * ZC_L_N x) ∂F)
      fun n => ?_
    calc ‖ZC_L_ps F g n‖ * (ρ : ℝ) ^ n
        ≤ (∫ x, ‖g x‖ * ZC_L_N x ^ n ∂F) / n.factorial * (ρ : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (ZC_L_ps_norm hg hr' hI n) (by positivity)
      _ = ∫ x, ‖g x‖ * ((ρ : ℝ) * ZC_L_N x) ^ n / n.factorial ∂F := by
          rw [div_mul_eq_mul_div, ← integral_mul_const, ← integral_div]
          congr 1; funext x; ring
      _ ≤ _ := integral_mono (ZC_L_int_A hg hI hr'.le le_rfl n) hI
          (fun x => by simpa using ZC_L_bnd_A hr'.le le_rfl n x)
  · have hy' : ‖y‖ < (ρ : ℝ) := by
      have := mem_eball_zero_iff.1 hy
      rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe] at this
      exact_mod_cast this
    rw [hf]; exact ZC_L_hasSum hg hr' hI hy'

end PS

/-! ## The functions `A_G(z) = ∫ G e^{⟨z,x⟩}` -/

/-- `A_G(z) = ∫ G(x) e^{⟨z,x⟩} F(dx)`. -/
def ZC_L_A {d : ℕ} (F : Measure (Vec d)) (G : Vec d → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∫ x, G x * Complex.exp (ZC_L_ell z x) ∂F

/-- polynomially bounded continuous weights. -/
def ZC_L_Pol {d : ℕ} (G : Vec d → ℂ) : Prop :=
  Continuous G ∧ ∃ C : ℝ, ∃ k : ℕ, ∀ x, ‖G x‖ ≤ C * (1 + ZC_L_N x) ^ k

theorem ZC_L_Pol_one {d : ℕ} : ZC_L_Pol (1 : Vec d → ℂ) :=
  ⟨continuous_const, 1, 0, fun x => by simp⟩

theorem ZC_L_Pol_mul {d : ℕ} {G : Vec d → ℂ} (hG : ZC_L_Pol G) (w : Fin d → ℂ) :
    ZC_L_Pol (G * ZC_L_ell w) := by
  obtain ⟨hc, C, k, hb⟩ := hG
  refine ⟨hc.mul (ZC_L_ell_cont w), C * ‖w‖, k + 1, fun x => ?_⟩
  rw [Pi.mul_apply, norm_mul, pow_succ]
  have h1 := ZC_L_ell_bound w x
  have h2 : ‖w‖ * ZC_L_N x ≤ ‖w‖ * (1 + ZC_L_N x) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have h3 : 0 ≤ C * (1 + ZC_L_N x) ^ k := (norm_nonneg _).trans (hb x)
  calc ‖G x‖ * ‖ZC_L_ell w x‖ ≤ (C * (1 + ZC_L_N x) ^ k) * (‖w‖ * (1 + ZC_L_N x)) :=
        mul_le_mul (hb x) (h1.trans h2) (norm_nonneg _) h3
    _ = _ := by ring

section AG

variable {d : ℕ} {F : Measure (Vec d)} [IsFiniteMeasure F] {δ : ℝ}

theorem ZC_L_A_wint (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F) {G : Vec d → ℂ}
    (hG : ZC_L_Pol G) {z0 : Fin d → ℂ} (hz0 : ‖z0‖ < δ / 2) :
    Continuous (fun x => G x * Complex.exp (ZC_L_ell z0 x)) ∧
    Integrable (fun x => ‖G x * Complex.exp (ZC_L_ell z0 x)‖ *
      Real.exp ((δ / 2 - ‖z0‖) * ZC_L_N x)) F := by
  have hδ0 : 0 < δ := by linarith [norm_nonneg z0]
  obtain ⟨hc, C, k, hb⟩ := hG
  have hgc : Continuous (fun x => G x * Complex.exp (ZC_L_ell z0 x)) :=
    hc.mul (Complex.continuous_exp.comp (ZC_L_ell_cont z0))
  refine ⟨hgc, ZC_L_int_of_bound hδ (a := δ / 2) (by linarith)
    ((hgc.norm.mul (Real.continuous_exp.comp (continuous_const.mul
      ZC_L_N_cont))).aestronglyMeasurable) C k fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
  have e1 := ZC_L_exp_bound z0 x
  have h3 : 0 ≤ C * (1 + ZC_L_N x) ^ k := (norm_nonneg _).trans (hb x)
  calc ‖G x‖ * ‖Complex.exp (ZC_L_ell z0 x)‖ * Real.exp ((δ / 2 - ‖z0‖) * ZC_L_N x)
      ≤ C * (1 + ZC_L_N x) ^ k * Real.exp (‖z0‖ * ZC_L_N x) *
          Real.exp ((δ / 2 - ‖z0‖) * ZC_L_N x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hb x) e1 (norm_nonneg _) h3)
          (Real.exp_pos _).le
    _ = C * (1 + ZC_L_N x) ^ k * Real.exp (δ / 2 * ZC_L_N x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem ZC_L_A_fps (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F) {G : Vec d → ℂ}
    (hG : ZC_L_Pol G) {z0 : Fin d → ℂ} (hz0 : ‖z0‖ < δ / 2) :
    HasFPowerSeriesOnBall (ZC_L_A F G)
      (ZC_L_ps F (fun x => G x * Complex.exp (ZC_L_ell z0 x))) z0
      (Real.toNNReal (δ / 2 - ‖z0‖)) := by
  have hr : 0 < Real.toNNReal (δ / 2 - ‖z0‖) := Real.toNNReal_pos.2 (by linarith)
  have hrr : ((Real.toNNReal (δ / 2 - ‖z0‖) : NNReal) : ℝ) = δ / 2 - ‖z0‖ :=
    Real.coe_toNNReal _ (by linarith)
  obtain ⟨hgc, hI⟩ := ZC_L_A_wint hδ hG hz0
  refine ZC_L_fps hgc hr (by rw [hrr]; exact hI) _ z0 fun y => ?_
  simp only [ZC_L_A, ZC_L_ell_add, Complex.exp_add, mul_assoc]

theorem ZC_L_A_analytic (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F) {G : Vec d → ℂ}
    (hG : ZC_L_Pol G) {z0 : Fin d → ℂ} (hz0 : ‖z0‖ < δ / 2) : AnalyticAt ℂ (ZC_L_A F G) z0 :=
  (ZC_L_A_fps hδ hG hz0).analyticAt

theorem ZC_L_A_deriv_val (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F)
    {G : Vec d → ℂ} (hG : ZC_L_Pol G) {z0 : Fin d → ℂ} (hz0 : ‖z0‖ < δ / 2) (w : Fin d → ℂ) :
    continuousMultilinearCurryFin1 ℂ (Fin d → ℂ) ℂ
      (ZC_L_ps F (fun x => G x * Complex.exp (ZC_L_ell z0 x)) 1) w =
      ZC_L_A F (G * ZC_L_ell w) z0 := by
  obtain ⟨hgc, hI⟩ := ZC_L_A_wint hδ hG hz0
  rw [continuousMultilinearCurryFin1_apply]
  have : (Fin.snoc 0 w : Fin 1 → (Fin d → ℂ)) = fun _ => w := by
    funext i; obtain rfl : i = 0 := Fin.fin_one_eq_zero i; rfl
  rw [this, ZC_L_ps_diag hgc (by linarith) hI 1 w]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, ZC_L_A, Pi.mul_apply]
  congr 1; funext x; ring

theorem ZC_L_A_deriv (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F) {G : Vec d → ℂ}
    (hG : ZC_L_Pol G) (z w : Fin d → ℂ) (s : ℝ) (hs : ‖z + (s : ℂ) • w‖ < δ / 2) :
    HasDerivAt (fun t : ℝ => ZC_L_A F G (z + (t : ℂ) • w))
      (ZC_L_A F (G * ZC_L_ell w) (z + (s : ℂ) • w)) s := by
  have h1 := (((ZC_L_A_fps hδ hG hs).hasFPowerSeriesAt.hasFDerivAt).restrictScalars
    ℝ).comp_hasDerivAt s (ZL_line z w s)
  refine h1.congr_deriv ?_
  exact ZC_L_A_deriv_val hδ hG hs w

end AG

/-! ## The log-Laplace transform and its derivatives along lines -/

/-- the log-Laplace transform `φ = log A_1`. -/
def ZC_L_phi {d : ℕ} (F : Measure (Vec d)) (z : Fin d → ℂ) : ℂ := Complex.log (ZC_L_A F 1 z)

section Deriv

variable {d : ℕ} {F : Measure (Vec d)} [IsFiniteMeasure F] {δ ρ : ℝ}

theorem ZC_L_slit (hclose : ∀ z : Fin d → ℂ, ‖z‖ < ρ → ‖ZC_L_A F 1 z - 1‖ ≤ 1 / 2)
    {z : Fin d → ℂ} (hz : ‖z‖ < ρ) : ZC_L_A F 1 z ∈ Complex.slitPlane := by
  have h2 := (Complex.abs_re_le_norm (ZC_L_A F 1 z - 1)).trans (hclose z hz)
  rw [Complex.sub_re, Complex.one_re, abs_le] at h2
  exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))

theorem ZC_L_phi_analytic (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F)
    (hρδ : ρ ≤ δ / 2) (hclose : ∀ z : Fin d → ℂ, ‖z‖ < ρ → ‖ZC_L_A F 1 z - 1‖ ≤ 1 / 2) :
    AnalyticOnNhd ℂ (ZC_L_phi F) (Metric.ball 0 ρ) := fun z hz => by
  rw [mem_ball_zero_iff] at hz
  exact (ZC_L_A_analytic hδ ZC_L_Pol_one (by linarith)).clog (ZC_L_slit hclose hz)

theorem ZC_L_near {z : Fin d → ℂ} (hz : z ∈ Metric.ball (0 : Fin d → ℂ) ρ) (w : Fin d → ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0, z + (t : ℂ) • w ∈ Metric.ball (0 : Fin d → ℂ) ρ := by
  have hc := (ZL_line z w 0).continuousAt
  have hm : z + ((0 : ℝ) : ℂ) • w ∈ Metric.ball (0 : Fin d → ℂ) ρ := by simpa using hz
  exact hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hm)

variable (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F) (hρδ : ρ ≤ δ / 2)
  (hclose : ∀ z : Fin d → ℂ, ‖z‖ < ρ → ‖ZC_L_A F 1 z - 1‖ ≤ 1 / 2)
include hδ hρδ hclose

theorem ZC_L_P1 {z : Fin d → ℂ} (hz : z ∈ Metric.ball (0 : Fin d → ℂ) ρ) (w : Fin d → ℂ) :
    iteratedFDeriv ℂ 1 (ZC_L_phi F) z ![w] = ZC_L_A F (1 * ZC_L_ell w) z / ZC_L_A F 1 z := by
  have hz' : z + ((0 : ℝ) : ℂ) • w ∈ Metric.ball (0 : Fin d → ℂ) ρ := by simpa using hz
  have hb : ‖z + ((0 : ℝ) : ℂ) • w‖ < δ / 2 := by rw [mem_ball_zero_iff] at hz'; linarith
  have h1 := ZL_line_deriv (ZC_L_phi_analytic hδ hρδ hclose) z w 0 ![] hz'
  have h2 := (ZC_L_A_deriv hδ ZC_L_Pol_one z w 0 hb).clog_real
    (ZC_L_slit hclose (mem_ball_zero_iff.1 hz'))
  have e : (fun t : ℝ => iteratedFDeriv ℂ 0 (ZC_L_phi F) (z + (t : ℂ) • w) ![]) =
      fun t : ℝ => Complex.log (ZC_L_A F 1 (z + (t : ℂ) • w)) :=
    funext fun t => iteratedFDeriv_zero_apply _
  rw [e] at h1
  have := h1.unique h2
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
  exact this

theorem ZC_L_P2 {z : Fin d → ℂ} (hz : z ∈ Metric.ball (0 : Fin d → ℂ) ρ) (w : Fin d → ℂ) :
    iteratedFDeriv ℂ 2 (ZC_L_phi F) z ![w, w] =
      (ZC_L_A F (1 * ZC_L_ell w * ZC_L_ell w) z * ZC_L_A F 1 z -
        ZC_L_A F (1 * ZC_L_ell w) z * ZC_L_A F (1 * ZC_L_ell w) z) / ZC_L_A F 1 z ^ 2 := by
  have hz' : z + ((0 : ℝ) : ℂ) • w ∈ Metric.ball (0 : Fin d → ℂ) ρ := by simpa using hz
  have hb : ‖z + ((0 : ℝ) : ℂ) • w‖ < δ / 2 := by rw [mem_ball_zero_iff] at hz'; linarith
  have h1 := ZL_line_deriv (ZC_L_phi_analytic hδ hρδ hclose) z w 1 ![w] hz'
  have h2 := (ZC_L_A_deriv hδ (ZC_L_Pol_mul ZC_L_Pol_one w) z w 0 hb).div
    (ZC_L_A_deriv hδ ZC_L_Pol_one z w 0 hb)
    (Complex.slitPlane_ne_zero (ZC_L_slit hclose (mem_ball_zero_iff.1 hz')))
  have heq : (fun t : ℝ => ZC_L_A F (1 * ZC_L_ell w) (z + (t : ℂ) • w) /
      ZC_L_A F 1 (z + (t : ℂ) • w)) =ᶠ[𝓝 0]
      (fun t : ℝ => iteratedFDeriv ℂ 1 (ZC_L_phi F) (z + (t : ℂ) • w) ![w]) :=
    (ZC_L_near hz w).mono fun t ht => (ZC_L_P1 hδ hρδ hclose ht w).symm
  have := h1.unique (h2.congr_of_eventuallyEq heq.symm)
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
  exact this

theorem ZC_L_P3 {z : Fin d → ℂ} (hz : z ∈ Metric.ball (0 : Fin d → ℂ) ρ) (u v : Fin d → ℂ) :
    iteratedFDeriv ℂ 3 (ZC_L_phi F) z ![u, v, v] =
      (((ZC_L_A F (1 * ZC_L_ell v * ZC_L_ell v * ZC_L_ell u) z * ZC_L_A F 1 z +
          ZC_L_A F (1 * ZC_L_ell v * ZC_L_ell v) z * ZC_L_A F (1 * ZC_L_ell u) z) -
        (ZC_L_A F (1 * ZC_L_ell v * ZC_L_ell u) z * ZC_L_A F (1 * ZC_L_ell v) z +
          ZC_L_A F (1 * ZC_L_ell v) z * ZC_L_A F (1 * ZC_L_ell v * ZC_L_ell u) z)) *
          ZC_L_A F 1 z ^ 2 -
        (ZC_L_A F (1 * ZC_L_ell v * ZC_L_ell v) z * ZC_L_A F 1 z -
          ZC_L_A F (1 * ZC_L_ell v) z * ZC_L_A F (1 * ZC_L_ell v) z) *
          (2 * ZC_L_A F 1 z * ZC_L_A F (1 * ZC_L_ell u) z)) / (ZC_L_A F 1 z ^ 2) ^ 2 := by
  have hz' : z + ((0 : ℝ) : ℂ) • u ∈ Metric.ball (0 : Fin d → ℂ) ρ := by simpa using hz
  have hb : ‖z + ((0 : ℝ) : ℂ) • u‖ < δ / 2 := by rw [mem_ball_zero_iff] at hz'; linarith
  have h1 := ZL_line_deriv (ZC_L_phi_analytic hδ hρδ hclose) z u 2 ![v, v] hz'
  have dVV := ZC_L_A_deriv hδ (ZC_L_Pol_mul (ZC_L_Pol_mul ZC_L_Pol_one v) v) z u 0 hb
  have d1 := ZC_L_A_deriv hδ ZC_L_Pol_one z u 0 hb
  have dV := ZC_L_A_deriv hδ (ZC_L_Pol_mul ZC_L_Pol_one v) z u 0 hb
  have h2 := ((dVV.mul d1).sub (dV.mul dV)).div (d1.pow 2)
    (pow_ne_zero 2 (Complex.slitPlane_ne_zero (ZC_L_slit hclose (mem_ball_zero_iff.1 hz'))))
  have heq : (fun t : ℝ => (ZC_L_A F (1 * ZC_L_ell v * ZC_L_ell v) (z + (t : ℂ) • u) *
      ZC_L_A F 1 (z + (t : ℂ) • u) - ZC_L_A F (1 * ZC_L_ell v) (z + (t : ℂ) • u) *
      ZC_L_A F (1 * ZC_L_ell v) (z + (t : ℂ) • u)) / ZC_L_A F 1 (z + (t : ℂ) • u) ^ 2)
      =ᶠ[𝓝 0] (fun t : ℝ => iteratedFDeriv ℂ 2 (ZC_L_phi F) (z + (t : ℂ) • u) ![v, v]) :=
    (ZC_L_near hz u).mono fun t ht => (ZC_L_P2 hδ hρδ hclose ht v).symm
  have := h1.unique (h2.congr_of_eventuallyEq heq.symm)
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Nat.cast_ofNat, Pi.mul_apply,
    Pi.sub_apply, Pi.pow_apply, show (2:ℕ) - 1 = 1 from rfl, pow_one] at this
  rw [show (![u, v, v] : Fin 3 → (Fin d → ℂ)) = Fin.cons u ![v, v] from rfl, this]

end Deriv

/-! ## Cauchy–Schwarz and the quadratic-form comparison -/

theorem ZC_L_cs {d : ℕ} {F : Measure (Vec d)} {f g : Vec d → ℝ}
    (hf : Integrable (fun x => f x ^ 2) F) (hg : Integrable (fun x => g x ^ 2) F)
    (hfg : Integrable (fun x => f x * g x) F) :
    (∫ x, f x * g x ∂F) ^ 2 ≤ (∫ x, f x ^ 2 ∂F) * ∫ x, g x ^ 2 ∂F := by
  set A := ∫ x, f x ^ 2 ∂F
  set B := ∫ x, f x * g x ∂F
  set C := ∫ x, g x ^ 2 ∂F
  have key : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have h0 : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂F := integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (f x - t * g x) ^ 2) =
        fun x => (f x ^ 2 - (2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2 := by
      funext x; ring
    rw [e, integral_add (show Integrable (fun x => f x ^ 2 - (2 * t) * (f x * g x)) F from
        hf.sub (hfg.const_mul _)) (hg.const_mul _),
      integral_sub hf (hfg.const_mul _), integral_const_mul, integral_const_mul] at h0
    linarith
  have hC0 : 0 ≤ C := integral_nonneg fun x => sq_nonneg _
  rcases hC0.lt_or_eq with hC | hC
  · have h := key (B / C)
    have e : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hC] at h
    linarith [mul_comm A C]
  · have hg0 : (fun x => g x ^ 2) =ᵐ[F] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hg).1 hC.symm
    have hB : B = 0 := by
      refine integral_eq_zero_of_ae (hg0.mono fun x hx => ?_)
      have : g x = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx
      simp [this]
    rw [hB, ← hC]; simp

/-- the linear functional `v ↦ ⟨v, y⟩`. -/
def ZC_L_dotL {d : ℕ} (y : Vec d) : Vec d →ₗ[ℝ] ℝ where
  toFun v := dot v y
  map_add' a b := ClassA_dot_add_left a b y
  map_smul' c v := by simpa using ClassA_dot_smul c v y

theorem ZC_L_dot_sub {d : ℕ} (v x y : Vec d) : dot v (x - y) = dot v x - dot v y := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem ZC_L_N_sub_le {d : ℕ} (x y : Vec d) : ZC_L_N (x - y) ≤ ZC_L_N x + ZC_L_N y := by
  unfold ZC_L_N
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by simpa using abs_sub (x j) (y j)

theorem ZC_L_int_dot {d : ℕ} {F : Measure (Vec d)} (hN : Integrable (fun x => ZC_L_N x) F)
    (v : Vec d) : Integrable (fun x => dot v x) F :=
  (hN.const_mul (enorm2 v)).mono' (ClassA_dot_cont v).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact ZC_L_dot_abs_le v x)

theorem ZC_L_int_dot_eq {d : ℕ} {F : Measure (Vec d)} (hN : Integrable (fun x => ZC_L_N x) F)
    (v : Vec d) : ∫ x, dot v x ∂F = dot v (meanV F) := by
  have hc : ∀ i, Integrable (fun x : Vec d => x i) F := fun i =>
    hN.mono' (continuous_apply i).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact ZC_L_abs_le_N x i)
  unfold dot meanV
  rw [integral_finsetSum _ fun i _ => (hc i).const_mul _]
  simp [integral_const_mul]

/-- `|⟨v, x - m⟩| ≤ ‖v‖ (1 + N m) (1 + N x)`. -/
theorem ZC_L_W_bound {d : ℕ} (v m x : Vec d) :
    |dot v (x - m)| ≤ enorm2 v * (1 + ZC_L_N m) * (1 + ZC_L_N x) := by
  refine (ZC_L_dot_abs_le v (x - m)).trans ?_
  have h1 := ZC_L_N_sub_le x m
  have h2 := ZC_L_N_nonneg x
  have h3 := ZC_L_N_nonneg m
  have h4 := Real.sqrt_nonneg (∑ i, v i ^ 2)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (by nlinarith) h4

/-- quadratic-form comparison: `∫ H ⟨v, x - m⟩² ≤ C ⟨D v, v⟩`, proved with an orthogonal basis
for the covariance form (`ker D` directions are a.s. constant, hence contribute `0`). -/
theorem ZC_L_QC {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {H : Vec d → ℝ}
    (hHc : Continuous H) (hH0 : ∀ x, 0 ≤ H x)
    (hI1 : Integrable (fun x => (1 + ZC_L_N x) ^ 2) F)
    (hI2 : Integrable (fun x => H x * (1 + ZC_L_N x) ^ 2) F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec d,
      ∫ x, H x * (dot v x - ∫ y, dot v y ∂F) ^ 2 ∂F ≤ C * covQuad F v := by
  have hN : Integrable (fun x => ZC_L_N x) F :=
    hI1.mono' ZC_L_N_cont.aestronglyMeasurable (Eventually.of_forall fun x => by
      have := ZC_L_N_nonneg x
      rw [Real.norm_eq_abs, abs_of_nonneg this]; nlinarith)
  set m := meanV F
  let W : Vec d → Vec d → ℝ := fun v x => dot v (x - m)
  have hWeq : ∀ v x, dot v x - ∫ y, dot v y ∂F = W v x := fun v x => by
    rw [ZC_L_int_dot_eq hN v]; exact (ZC_L_dot_sub v x m).symm
  have hWc : ∀ v, Continuous (W v) := fun v => (ClassA_dot_cont v).comp (continuous_id.sub
    continuous_const)
  have hWW : ∀ v w, Integrable (fun x => W v x * W w x) F := fun v w =>
    (hI1.const_mul ((enorm2 v * (1 + ZC_L_N m)) * (enorm2 w * (1 + ZC_L_N m)))).mono'
      ((hWc v).mul (hWc w)).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := ZC_L_W_bound v m x
        have h2 := ZC_L_W_bound w m x
        calc |W v x| * |W w x| ≤ (enorm2 v * (1 + ZC_L_N m) * (1 + ZC_L_N x)) *
              (enorm2 w * (1 + ZC_L_N m) * (1 + ZC_L_N x)) :=
              mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
          _ = _ := by ring)
  have hHW : ∀ v, Integrable (fun x => H x * W v x ^ 2) F := fun v =>
    (hI2.const_mul ((enorm2 v * (1 + ZC_L_N m)) ^ 2)).mono'
      (hHc.mul ((hWc v).pow 2)).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hH0 x), abs_pow]
        have h1 := ZC_L_W_bound v m x
        have h2 : |W v x| ^ 2 ≤ (enorm2 v * (1 + ZC_L_N m) * (1 + ZC_L_N x)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        calc H x * |W v x| ^ 2 ≤ H x * (enorm2 v * (1 + ZC_L_N m) * (1 + ZC_L_N x)) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (hH0 x)
          _ = _ := by ring)
  -- the covariance bilinear form
  let B : LinearMap.BilinForm ℝ (Vec d) := LinearMap.mk₂ ℝ
    (fun v w => ∫ x, W v x * W w x ∂F)
    (fun v v' w => by
      rw [← integral_add (hWW v w) (hWW v' w)]
      congr 1; funext x; simp only [W, ClassA_dot_add_left]; ring)
    (fun c v w => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; funext x; simp only [W, ClassA_dot_smul]; ring)
    (fun v w w' => by
      rw [← integral_add (hWW v w) (hWW v w')]
      congr 1; funext x; simp only [W, ClassA_dot_add_left]; ring)
    (fun c v w => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; funext x; simp only [W, ClassA_dot_smul]; ring)
  have hBapp : ∀ v w, B v w = ∫ x, W v x * W w x ∂F := fun v w => rfl
  have hBsymm : B.IsSymm := ⟨fun v w => by
    rw [hBapp, hBapp]; congr 1; funext x; ring⟩
  haveI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 hBsymm)
  let lam : Fin (Module.finrank ℝ (Vec d)) → ℝ := fun i => B (b i) (b i)
  let K : Fin (Module.finrank ℝ (Vec d)) → ℝ := fun i => ∫ x, H x * W (b i) x ^ 2 ∂F
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => integral_nonneg fun x => mul_self_nonneg _
  have hK0 : ∀ i, 0 ≤ K i := fun i => integral_nonneg fun x => mul_nonneg (hH0 x) (sq_nonneg _)
  set S := ∑ i, K i / lam i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => div_nonneg (hK0 i) (hlam0 i)
  refine ⟨(Module.finrank ℝ (Vec d)) * S, by positivity, fun v => ?_⟩
  set c := b.repr v
  have hv : v = ∑ i, c i • b i := (b.sum_repr v).symm
  have hcov : covQuad F v = ∑ i, c i ^ 2 * lam i := by
    have e1 : covQuad F v = B v v := by
      rw [hBapp]; unfold covQuad; congr 1; funext x; rw [hWeq]; ring
    rw [e1]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [lam]; ring
    · intro j _ hji
      have := hb hji
      simp only [Function.onFun] at this
      rw [this]; ring
    · simp
  have hWv : ∀ x, W v x = ∑ i, c i * W (b i) x := by
    intro x
    have : W v x = ZC_L_dotL (x - m) v := rfl
    rw [this]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have hpt : ∀ x, H x * W v x ^ 2 ≤
      (Module.finrank ℝ (Vec d)) * ∑ i, c i ^ 2 * (H x * W (b i) x ^ 2) := by
    intro x
    rw [hWv]
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => c i * W (b i) x)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    calc H x * (∑ i, c i * W (b i) x) ^ 2
        ≤ H x * ((Module.finrank ℝ (Vec d)) * ∑ i, (c i * W (b i) x) ^ 2) :=
          mul_le_mul_of_nonneg_left this (hH0 x)
      _ = (Module.finrank ℝ (Vec d)) * ∑ i, c i ^ 2 * (H x * W (b i) x ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  have hint1 : ∫ x, H x * W v x ^ 2 ∂F ≤ (Module.finrank ℝ (Vec d)) * ∑ i, c i ^ 2 * K i := by
    have hR : Integrable (fun x => ((Module.finrank ℝ (Vec d)) : ℝ) *
        ∑ i, c i ^ 2 * (H x * W (b i) x ^ 2)) F :=
      (integrable_finsetSum _ fun i _ => (hHW (b i)).const_mul _).const_mul _
    refine (integral_mono (hHW v) hR hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hHW (b i)).const_mul _]
    simp only [integral_const_mul, K]
  have hterm : ∀ i, c i ^ 2 * K i ≤ S * (c i ^ 2 * lam i) := by
    intro i
    rcases (hlam0 i).lt_or_eq with hl | hl
    · have hKS : K i / lam i ≤ S :=
        Finset.single_le_sum (f := fun j => K j / lam j)
          (fun j _ => div_nonneg (hK0 j) (hlam0 j)) (Finset.mem_univ i)
      calc c i ^ 2 * K i = (K i / lam i) * (c i ^ 2 * lam i) := by field_simp
        _ ≤ S * (c i ^ 2 * lam i) :=
            mul_le_mul_of_nonneg_right hKS (mul_nonneg (sq_nonneg _) (hlam0 i))
    · have hW0 : (fun x => W (b i) x * W (b i) x) =ᵐ[F] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (hWW _ _)).1 hl.symm
      have hK : K i = 0 := by
        refine integral_eq_zero_of_ae (hW0.mono fun x hx => ?_)
        simp only [Pi.zero_apply] at hx ⊢
        rw [sq, hx, mul_zero]
      rw [hK, ← hl]; simp
  have hWeq' : (fun x => H x * (dot v x - ∫ y, dot v y ∂F) ^ 2) = fun x => H x * W v x ^ 2 := by
    funext x; rw [hWeq]
  rw [hWeq', hcov]
  calc ∫ x, H x * W v x ^ 2 ∂F ≤ (Module.finrank ℝ (Vec d)) * ∑ i, c i ^ 2 * K i := hint1
    _ ≤ (Module.finrank ℝ (Vec d)) * ∑ i, S * (c i ^ 2 * lam i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (Nat.cast_nonneg _)
    _ = (Module.finrank ℝ (Vec d)) * S * ∑ i, c i ^ 2 * lam i := by
        rw [← Finset.mul_sum]; ring

/-! ## The key estimate -/

theorem ZC_L_ell_ofReal {d : ℕ} (u x : Vec d) : ZC_L_ell (ofReal u) x = ((dot u x : ℝ) : ℂ) := by
  simp [ZC_L_ell, ofReal, dot]

theorem ZC_L_exp_sub_one {d : ℕ} (z : Fin d → ℂ) (x : Vec d) :
    ‖Complex.exp (ZC_L_ell z x) - 1‖ ≤ ‖z‖ * ZC_L_N x * Real.exp (‖z‖ * ZC_L_N x) := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (ZC_L_ell z x) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one] at h
  have hl := ZC_L_ell_bound z x
  calc _ ≤ ‖ZC_L_ell z x‖ * Real.exp ‖ZC_L_ell z x‖ := h
    _ ≤ (‖z‖ * ZC_L_N x) * Real.exp (‖z‖ * ZC_L_N x) :=
        mul_le_mul hl (Real.exp_le_exp.2 hl) (Real.exp_pos _).le
          (mul_nonneg (norm_nonneg _) (ZC_L_N_nonneg x))

theorem ZC_L_A_int {d : ℕ} {F : Measure (Vec d)} [IsFiniteMeasure F] {δ : ℝ}
    (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F) {G : Vec d → ℂ} (hG : ZC_L_Pol G)
    {z : Fin d → ℂ} (hz : ‖z‖ < δ / 2) :
    Integrable (fun x => G x * Complex.exp (ZC_L_ell z x)) F := by
  obtain ⟨hgc, hI⟩ := ZC_L_A_wint hδ hG hz
  refine hI.mono' hgc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 : 1 ≤ Real.exp ((δ / 2 - ‖z‖) * ZC_L_N x) :=
    Real.one_le_exp (mul_nonneg (by linarith) (ZC_L_N_nonneg x))
  have h2 := norm_nonneg (G x * Complex.exp (ZC_L_ell z x))
  nlinarith

theorem ZC_L_expN_cont {d : ℕ} (a : ℝ) : Continuous (fun x : Vec d => Real.exp (a * ZC_L_N x)) :=
  Real.continuous_exp.comp (continuous_const.mul ZC_L_N_cont)

/-- `K₀ = ∫ N e^{aN}`. -/
def ZC_L_K0 {d : ℕ} (F : Measure (Vec d)) (a : ℝ) : ℝ :=
  ∫ x, ZC_L_N x * Real.exp (a * ZC_L_N x) ∂F

/-- the weight `H = (N + 2K₀) e^{aN}`. -/
def ZC_L_H {d : ℕ} (F : Measure (Vec d)) (a : ℝ) (x : Vec d) : ℝ :=
  (ZC_L_N x + 2 * ZC_L_K0 F a) * Real.exp (a * ZC_L_N x)

/-- `K₂ = ∫ (N e^{aN})²`. -/
def ZC_L_K2 {d : ℕ} (F : Measure (Vec d)) (a : ℝ) : ℝ :=
  ∫ x, (ZC_L_N x * Real.exp (a * ZC_L_N x)) ^ 2 ∂F

/-- `K₃ = ∫ H`. -/
def ZC_L_K3 {d : ℕ} (F : Measure (Vec d)) (a : ℝ) : ℝ := ∫ x, ZC_L_H F a x ∂F

section Key

variable {d : ℕ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {δ : ℝ}
  (hδ : Integrable (fun x => Real.exp (δ * ZC_L_N x)) F) (hδ0 : 0 < δ)
include hδ hδ0

theorem ZC_L_intB {E : Type*} [NormedAddCommGroup E] {f : Vec d → E} (hf : Continuous f)
    (C : ℝ) (k : ℕ)
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ZC_L_N x) ^ k * Real.exp (δ / 2 * ZC_L_N x)) :
    Integrable f F :=
  ZC_L_int_of_bound hδ (a := δ / 2) (by linarith) hf.aestronglyMeasurable C k hb

omit hδ [IsProbabilityMeasure F] in
theorem ZC_L_e4 (x : Vec d) : Real.exp (δ / 4 * ZC_L_N x) ≤ Real.exp (δ / 2 * ZC_L_N x) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (ZC_L_N_nonneg x))

theorem ZC_L_int_h : Integrable (fun x => ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x)) F :=
  ZC_L_intB hδ hδ0 (ZC_L_N_cont.mul (ZC_L_expN_cont _)) 1 1 fun x => by
    have h0 := ZC_L_N_nonneg x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_one, one_mul]
    exact mul_le_mul (by linarith) (ZC_L_e4 hδ0 x) (Real.exp_pos _).le (by linarith)

theorem ZC_L_int_h2 : Integrable (fun x => (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x)) ^ 2) F :=
  ZC_L_intB hδ hδ0 ((ZC_L_N_cont.mul (ZC_L_expN_cont _)).pow 2) 1 2 fun x => by
    have h0 := ZC_L_N_nonneg x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, mul_pow]
    have e : Real.exp (δ / 4 * ZC_L_N x) ^ 2 = Real.exp (δ / 2 * ZC_L_N x) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (by linarith) 2) (Real.exp_pos _).le

omit hδ0 [IsProbabilityMeasure F] in
theorem ZC_L_K0_nonneg : 0 ≤ ZC_L_K0 F (δ / 4) :=
  integral_nonneg fun x => mul_nonneg (ZC_L_N_nonneg x) (Real.exp_pos _).le

omit hδ0 [IsProbabilityMeasure F] in
theorem ZC_L_H_nonneg (x : Vec d) : 0 ≤ ZC_L_H F (δ / 4) x :=
  mul_nonneg (by have := ZC_L_N_nonneg x; have := ZC_L_K0_nonneg hδ (F := F); linarith)
    (Real.exp_pos _).le

omit hδ hδ0 [IsProbabilityMeasure F] in
theorem ZC_L_H_cont : Continuous (ZC_L_H F (δ / 4)) :=
  (ZC_L_N_cont.add continuous_const).mul (ZC_L_expN_cont _)

omit [IsProbabilityMeasure F] in
theorem ZC_L_H_le (x : Vec d) :
    ZC_L_H F (δ / 4) x ≤
      (1 + 2 * ZC_L_K0 F (δ / 4)) * (1 + ZC_L_N x) * Real.exp (δ / 2 * ZC_L_N x) := by
  have h0 := ZC_L_N_nonneg x
  have hK := ZC_L_K0_nonneg hδ (F := F)
  unfold ZC_L_H
  exact mul_le_mul (by nlinarith) (ZC_L_e4 hδ0 x) (Real.exp_pos _).le (by positivity)

theorem ZC_L_int_H : Integrable (ZC_L_H F (δ / 4)) F :=
  ZC_L_intB hδ hδ0 ZC_L_H_cont (1 + 2 * ZC_L_K0 F (δ / 4)) 1 fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ZC_L_H_nonneg hδ x), pow_one]
    exact ZC_L_H_le hδ hδ0 x

theorem ZC_L_int_H2 : Integrable (fun x => ZC_L_H F (δ / 4) x * (1 + ZC_L_N x) ^ 2) F :=
  ZC_L_intB hδ hδ0 (ZC_L_H_cont.mul ((continuous_const.add ZC_L_N_cont).pow 2))
    (1 + 2 * ZC_L_K0 F (δ / 4)) 3 fun x => by
    have h0 := ZC_L_N_nonneg x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ZC_L_H_nonneg hδ x) (by positivity))]
    calc ZC_L_H F (δ / 4) x * (1 + ZC_L_N x) ^ 2
        ≤ (1 + 2 * ZC_L_K0 F (δ / 4)) * (1 + ZC_L_N x) * Real.exp (δ / 2 * ZC_L_N x) *
          (1 + ZC_L_N x) ^ 2 := mul_le_mul_of_nonneg_right (ZC_L_H_le hδ hδ0 x) (by positivity)
      _ = _ := by ring

theorem ZC_L_int_1N2 : Integrable (fun x => (1 + ZC_L_N x) ^ 2) F :=
  ZC_L_intB hδ hδ0 ((continuous_const.add ZC_L_N_cont).pow 2) 1 2 fun x => by
    have h0 := ZC_L_N_nonneg x
    have h1 : 1 ≤ Real.exp (δ / 2 * ZC_L_N x) := Real.one_le_exp (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + ZC_L_N x) 2]

/-- the key estimate behind (1.3) for laws with exponential moments. -/
theorem ZC_L_key (hδ1 : δ ≤ 1) {CH : ℝ} (hCH0 : 0 ≤ CH)
    (hCH : ∀ v : Vec d, ∫ x, ZC_L_H F (δ / 4) x * (dot v x - ∫ y, dot v y ∂F) ^ 2 ∂F ≤
      CH * covQuad F v)
    {z : Fin d → ℂ} (hz : ‖z‖ ≤ δ / 4)
    (hA : ‖(∫ x, Complex.exp (ZC_L_ell z x) ∂F) - 1‖ ≤ 1 / 2) (u v : Vec d) (a b : ℂ)
    (ha : a * ∫ x, Complex.exp (ZC_L_ell z x) ∂F =
      ∫ x, ((dot v x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F)
    (hb : b * ∫ x, Complex.exp (ZC_L_ell z x) ∂F =
      ∫ x, ((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F) :
    ‖(∫ x, (((dot u x : ℝ) : ℂ) - b) * (((dot v x : ℝ) : ℂ) - a) ^ 2 *
        Complex.exp (ZC_L_ell z x) ∂F) / ∫ x, Complex.exp (ZC_L_ell z x) ∂F‖ ≤
      enorm2 u * (4 * CH + 16 * ZC_L_K2 F (δ / 4) * ZC_L_K3 F (δ / 4)) * covQuad F v := by
  set A0 := ∫ x, Complex.exp (ZC_L_ell z x) ∂F with hA0
  set β := enorm2 u with hβ
  set K0 := ZC_L_K0 F (δ / 4) with hK0
  set K2 := ZC_L_K2 F (δ / 4) with hK2
  set K3 := ZC_L_K3 F (δ / 4) with hK3
  set m := ∫ y, dot v y ∂F with hm
  set σ2 := covQuad F v with hσ2
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hK00 : 0 ≤ K0 := ZC_L_K0_nonneg hδ
  have hK20 : 0 ≤ K2 := integral_nonneg fun x => sq_nonneg _
  have hK30 : 0 ≤ K3 := integral_nonneg fun x => ZC_L_H_nonneg hδ x
  have hσ0 : 0 ≤ σ2 := integral_nonneg fun x => sq_nonneg _
  have hz1 : ‖z‖ ≤ 1 := by linarith
  -- pointwise bounds on `e`
  have he : ∀ x, ‖Complex.exp (ZC_L_ell z x)‖ ≤ Real.exp (δ / 4 * ZC_L_N x) := fun x =>
    (ZC_L_exp_bound z x).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hz (ZC_L_N_nonneg x)))
  have he1 : ∀ x, ‖Complex.exp (ZC_L_ell z x) - 1‖ ≤ ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x) := by
    intro x
    have h0 := ZC_L_N_nonneg x
    refine (ZC_L_exp_sub_one z x).trans ?_
    refine mul_le_mul (by nlinarith [norm_nonneg z]) (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hz h0)) (Real.exp_pos _).le h0
  have hec : Continuous (fun x => Complex.exp (ZC_L_ell z x)) :=
    Complex.continuous_exp.comp (ZC_L_ell_cont z)
  -- `A0` is close to `1`
  have hA2 : 1 / 2 ≤ ‖A0‖ := by
    have := norm_sub_norm_le (1 : ℂ) A0
    rw [norm_sub_rev, norm_one] at this
    linarith
  have hApos : 0 < ‖A0‖ := by linarith
  -- integrability
  have ih := ZC_L_int_h hδ hδ0 (F := F)
  have hdotint : ∀ w : Vec d, Integrable (fun x => dot w x) F :=
    ZC_L_int_dot ((ZC_L_int_1N2 hδ hδ0).mono' ZC_L_N_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        have := ZC_L_N_nonneg x
        rw [Real.norm_eq_abs, abs_of_nonneg this]; nlinarith))
  have iDe : ∀ w : Vec d,
      Integrable (fun x => ((dot w x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x)) F :=
    fun w => (ih.const_mul (enorm2 w)).mono'
      ((Complex.continuous_ofReal.comp (ClassA_dot_cont w)).mul hec).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
        exact mul_le_mul (ZC_L_dot_abs_le w x) (he x) (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (ZC_L_N_nonneg x)))
  have ie : Integrable (fun x => Complex.exp (ZC_L_ell z x)) F :=
    (ZC_L_intB hδ hδ0 hec 1 0 fun x => by
      rw [pow_zero, one_mul, one_mul]; exact (he x).trans (ZC_L_e4 hδ0 x))
  set βv := enorm2 v with hβv
  have hWb : ∀ x, |dot v x - m| ≤ (βv + |m|) * (1 + ZC_L_N x) := by
    intro x
    have h1 := ZC_L_dot_abs_le v x
    have h0 := ZC_L_N_nonneg x
    have hβv0 : 0 ≤ βv := Real.sqrt_nonneg _
    refine (abs_sub _ _).trans ?_
    nlinarith [abs_nonneg m]
  have hWc : Continuous (fun x => dot v x - m) := (ClassA_dot_cont v).sub continuous_const
  have iW2 : Integrable (fun x => (dot v x - m) ^ 2) F :=
    ZC_L_intB hδ hδ0 (hWc.pow 2) ((βv + |m|) ^ 2) 2 fun x => by
      have h0 := ZC_L_N_nonneg x
      have h1 : 1 ≤ Real.exp (δ / 2 * ZC_L_N x) := Real.one_le_exp (by positivity)
      rw [Real.norm_eq_abs, abs_pow]
      have h2 : |dot v x - m| ^ 2 ≤ ((βv + |m|) * (1 + ZC_L_N x)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hWb x) 2
      have h3 : 0 ≤ ((βv + |m|) * (1 + ZC_L_N x)) ^ 2 := sq_nonneg _
      rw [mul_pow] at h2 h3
      nlinarith
  have iWh : Integrable (fun x => |dot v x - m| * (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x))) F :=
    ZC_L_intB hδ hδ0 (hWc.abs.mul (ZC_L_N_cont.mul (ZC_L_expN_cont _))) (βv + |m|) 2 fun x => by
      have h0 := ZC_L_N_nonneg x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc |dot v x - m| * (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x))
          ≤ ((βv + |m|) * (1 + ZC_L_N x)) * ((1 + ZC_L_N x) * Real.exp (δ / 2 * ZC_L_N x)) :=
            mul_le_mul (hWb x) (mul_le_mul (by linarith) (ZC_L_e4 hδ0 x) (Real.exp_pos _).le
              (by linarith)) (by positivity) ((abs_nonneg _).trans (hWb x))
        _ = _ := by ring
  have iHW : Integrable (fun x => ZC_L_H F (δ / 4) x * (dot v x - m) ^ 2) F :=
    ((ZC_L_int_H2 hδ hδ0).const_mul ((βv + |m|) ^ 2)).mono'
      (ZC_L_H_cont.mul (hWc.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        have hH := ZC_L_H_nonneg hδ (F := F) x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hH (sq_nonneg _))]
        have h2 : (dot v x - m) ^ 2 ≤ ((βv + |m|) * (1 + ZC_L_N x)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hWb x) 2
        calc ZC_L_H F (δ / 4) x * (dot v x - m) ^ 2
            ≤ ZC_L_H F (δ / 4) x * ((βv + |m|) * (1 + ZC_L_N x)) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 hH
          _ = _ := by ring)
  have iH := ZC_L_int_H hδ hδ0 (F := F)
  -- bound on `b`
  have hbB : ‖b‖ ≤ 2 * β * K0 := by
    have h1 : ‖∫ x, ((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F‖ ≤ β * K0 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [hK0, ZC_L_K0, ← integral_const_mul]
      refine integral_mono (iDe u).norm (ih.const_mul _) fun x => ?_
      show ‖((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x)‖ ≤
        β * (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul (ZC_L_dot_abs_le u x) (he x) (norm_nonneg _)
        (mul_nonneg hβ0 (ZC_L_N_nonneg x))
    have h2 : ‖b‖ * ‖A0‖ ≤ β * K0 := by rw [← norm_mul, hb]; exact h1
    nlinarith [norm_nonneg b, mul_nonneg hβ0 hK00]
  -- bound on `a - m`
  have hWint0 : ∫ x, (dot v x - m) ∂F = 0 := by
    rw [integral_sub (hdotint v) (integrable_const _)]; simp [hm]
  have hJ : (a - m) * A0 =
      ∫ x, (((dot v x - m : ℝ)) : ℂ) * (Complex.exp (ZC_L_ell z x) - 1) ∂F := by
    have e1 : (fun x => (((dot v x - m : ℝ)) : ℂ) * (Complex.exp (ZC_L_ell z x) - 1)) =
        fun x => (((dot v x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) -
          (m : ℂ) * Complex.exp (ZC_L_ell z x)) - (((dot v x - m : ℝ)) : ℂ) := by
      funext x; push_cast; ring
    rw [e1, integral_sub (show Integrable (fun x => ((dot v x : ℝ) : ℂ) *
          Complex.exp (ZC_L_ell z x) - (m : ℂ) * Complex.exp (ZC_L_ell z x)) F from
          (iDe v).sub (ie.const_mul _))
        (show Integrable (fun x => (((dot v x - m : ℝ)) : ℂ)) F from
          ((hdotint v).sub (integrable_const m)).ofReal),
      integral_sub (iDe v) (ie.const_mul _),
      integral_const_mul, integral_complex_ofReal, hWint0, ← ha]
    push_cast; ring
  have hJb : ‖a - m‖ * ‖A0‖ ≤
      ∫ x, |dot v x - m| * (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x)) ∂F := by
    rw [← norm_mul, hJ]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => norm_nonneg _) iWh (Eventually.of_forall fun x => ?_))
    show ‖(((dot v x - m : ℝ)) : ℂ) * (Complex.exp (ZC_L_ell z x) - 1)‖ ≤
      |dot v x - m| * (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (he1 x) (abs_nonneg _)
  have hcs := ZC_L_cs (F := F) (f := fun x => |dot v x - m|)
    (g := fun x => ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x))
    (by simpa only [sq_abs] using iW2) (ZC_L_int_h2 hδ hδ0) iWh
  simp only [sq_abs] at hcs
  have ham2 : ‖a - m‖ ^ 2 ≤ 4 * σ2 * K2 := by
    have hI0 : 0 ≤ ∫ x, |dot v x - m| * (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x)) ∂F :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg _)
        (mul_nonneg (ZC_L_N_nonneg x) (Real.exp_pos _).le)
    have h1 : ‖a - m‖ ≤
        2 * ∫ x, |dot v x - m| * (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x)) ∂F := by
      nlinarith [norm_nonneg (a - m)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e3 : σ2 = ∫ x, (dot v x - m) ^ 2 ∂F := rfl
    rw [e3, hK2]; unfold ZC_L_K2
    nlinarith
  -- pointwise bound for the main integrand
  have hpt : ∀ x, ‖(((dot u x : ℝ) : ℂ) - b) * (((dot v x : ℝ) : ℂ) - a) ^ 2 *
      Complex.exp (ZC_L_ell z x)‖ ≤
      2 * β * (ZC_L_H F (δ / 4) x * (dot v x - m) ^ 2) +
        2 * β * ‖a - m‖ ^ 2 * ZC_L_H F (δ / 4) x := by
    intro x
    have h0 := ZC_L_N_nonneg x
    have hUb : ‖((dot u x : ℝ) : ℂ) - b‖ ≤ β * (ZC_L_N x + 2 * K0) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := ZC_L_dot_abs_le u x
      linarith
    have hVa : ‖((dot v x : ℝ) : ℂ) - a‖ ^ 2 ≤ 2 * (dot v x - m) ^ 2 + 2 * ‖a - m‖ ^ 2 := by
      have : ‖((dot v x : ℝ) : ℂ) - a‖ ≤ |dot v x - m| + ‖a - m‖ := by
        have e2 : ((dot v x : ℝ) : ℂ) - a = ((dot v x - m : ℝ) : ℂ) - (a - m) := by
          push_cast; ring
        rw [e2]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
      have h3 : (|dot v x - m| + ‖a - m‖) ^ 2 ≤ 2 * (dot v x - m) ^ 2 + 2 * ‖a - m‖ ^ 2 := by
        nlinarith [sq_nonneg (|dot v x - m| - ‖a - m‖), sq_abs (dot v x - m)]
      exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans h3
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖((dot u x : ℝ) : ℂ) - b‖ * ‖((dot v x : ℝ) : ℂ) - a‖ ^ 2 *
          ‖Complex.exp (ZC_L_ell z x)‖
        ≤ (β * (ZC_L_N x + 2 * K0)) * (2 * (dot v x - m) ^ 2 + 2 * ‖a - m‖ ^ 2) *
            Real.exp (δ / 4 * ZC_L_N x) := by
          refine mul_le_mul (mul_le_mul hUb hVa (sq_nonneg _) (by positivity)) (he x)
            (norm_nonneg _) (by positivity)
      _ = _ := by unfold ZC_L_H; rw [← hK0]; ring
  have hmain : ‖∫ x, (((dot u x : ℝ) : ℂ) - b) * (((dot v x : ℝ) : ℂ) - a) ^ 2 *
      Complex.exp (ZC_L_ell z x) ∂F‖ ≤ 2 * β * (CH * σ2) + 2 * β * (4 * σ2 * K2) * K3 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have iR : Integrable (fun x => 2 * β * (ZC_L_H F (δ / 4) x * (dot v x - m) ^ 2) +
        2 * β * ‖a - m‖ ^ 2 * ZC_L_H F (δ / 4) x) F :=
      (iHW.const_mul _).add (iH.const_mul _)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) iR
      (Eventually.of_forall hpt)).trans ?_
    rw [integral_add (iHW.const_mul _) (iH.const_mul _), integral_const_mul,
      integral_const_mul]
    have h1 := hCH v
    rw [← hm, ← hσ2] at h1
    have h2 : ∫ x, ZC_L_H F (δ / 4) x ∂F = K3 := rfl
    rw [h2]
    have h3 : 0 ≤ 2 * β := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    have h5 : 2 * β * ‖a - m‖ ^ 2 * K3 ≤ 2 * β * (4 * σ2 * K2) * K3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ham2 h3) hK30
    linarith
  rw [norm_div, div_le_iff₀ hApos]
  have hQ : 0 ≤ β * (4 * CH + 16 * K2 * K3) * σ2 := by positivity
  nlinarith

end Key

/-! ## Claim 1.4a -/

theorem ZC_L_lin6 {d : ℕ} {F : Measure (Vec d)} (U V : Vec d → ℝ) (e : Vec d → ℂ) (a b : ℂ)
    (i1 : Integrable (fun x => (V x : ℂ) * V x * U x * e x) F)
    (i2 : Integrable (fun x => (V x : ℂ) * U x * e x) F)
    (i3 : Integrable (fun x => (U x : ℂ) * e x) F)
    (i4 : Integrable (fun x => (V x : ℂ) * V x * e x) F)
    (i5 : Integrable (fun x => (V x : ℂ) * e x) F) (i6 : Integrable e F) :
    ∫ x, ((U x : ℂ) - b) * ((V x : ℂ) - a) ^ 2 * e x ∂F =
      (∫ x, (V x : ℂ) * V x * U x * e x ∂F) - 2 * a * (∫ x, (V x : ℂ) * U x * e x ∂F) +
      a ^ 2 * (∫ x, (U x : ℂ) * e x ∂F) - b * (∫ x, (V x : ℂ) * V x * e x ∂F) +
      2 * a * b * (∫ x, (V x : ℂ) * e x ∂F) - a ^ 2 * b * ∫ x, e x ∂F := by
  have e1 : (fun x => ((U x : ℂ) - b) * ((V x : ℂ) - a) ^ 2 * e x) = fun x =>
      ((((V x : ℂ) * V x * U x * e x - (2 * a) * ((V x : ℂ) * U x * e x)) +
        a ^ 2 * ((U x : ℂ) * e x)) - b * ((V x : ℂ) * V x * e x)) +
        (2 * a * b) * ((V x : ℂ) * e x) - (a ^ 2 * b) * e x := by
    funext x; ring
  have j1 : Integrable (fun x => (V x : ℂ) * V x * U x * e x - (2 * a) * ((V x : ℂ) * U x * e x))
    F := i1.sub (i2.const_mul _)
  have j2 : Integrable (fun x => ((V x : ℂ) * V x * U x * e x - (2 * a) * ((V x : ℂ) * U x * e x))
    + a ^ 2 * ((U x : ℂ) * e x)) F := j1.add (i3.const_mul _)
  have j3 : Integrable (fun x => (((V x : ℂ) * V x * U x * e x - (2 * a) * ((V x : ℂ) * U x * e x))
    + a ^ 2 * ((U x : ℂ) * e x)) - b * ((V x : ℂ) * V x * e x)) F := j2.sub (i4.const_mul _)
  have j4 : Integrable (fun x => ((((V x : ℂ) * V x * U x * e x -
    (2 * a) * ((V x : ℂ) * U x * e x)) + a ^ 2 * ((U x : ℂ) * e x)) -
    b * ((V x : ℂ) * V x * e x)) + (2 * a * b) * ((V x : ℂ) * e x)) F := j3.add (i5.const_mul _)
  rw [e1, integral_sub j4 (i6.const_mul _), integral_add j3 (i5.const_mul _),
    integral_sub j2 (i4.const_mul _), integral_add j1 (i3.const_mul _),
    integral_sub i1 (i2.const_mul _)]
  simp only [integral_const_mul]

theorem ZC_L_alg (I1 I2 I3 I4 I5 I6 : ℂ) (h : I6 ≠ 0) :
    (((I1 * I6 + I4 * I3) - (I2 * I5 + I5 * I2)) * I6 ^ 2 - (I4 * I6 - I5 * I5) * (2 * I6 * I3)) /
        (I6 ^ 2) ^ 2 =
      (I1 - 2 * (I5 / I6) * I2 + (I5 / I6) ^ 2 * I3 - (I3 / I6) * I4 +
        2 * (I5 / I6) * (I3 / I6) * I5 - (I5 / I6) ^ 2 * (I3 / I6) * I6) / I6 := by
  field_simp
  ring

/-- **Claim 1.4a** (p. 43, "one can easily verify"): finite exponential moments near `0`
imply `F ∈ A_d(c(F))`. -/
theorem _root_.Zaitsev.claim_1_4a :
    ∀ (d : ℕ) (F : Measure (Vec d)), IsProbabilityMeasure F →
      (∃ V ∈ 𝓝 (0 : Vec d), ∀ h ∈ V, Integrable (fun x => Real.exp (dot h x)) F) →
      ∃ c : ℝ, ClassA d c F := by
  intro d F hP hV
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := ZC_L_expmom hV
  set K0 := ZC_L_K0 F (δ / 4) with hK0
  have hK00 : 0 ≤ K0 := ZC_L_K0_nonneg hδ
  set ρ := min (δ / 4) (1 / (2 * (K0 + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρ4 : ρ ≤ δ / 4 := min_le_left _ _
  have hρK : ρ * K0 ≤ 1 / 2 := by
    have : ρ ≤ 1 / (2 * (K0 + 1)) := min_le_right _ _
    calc ρ * K0 ≤ 1 / (2 * (K0 + 1)) * K0 := mul_le_mul_of_nonneg_right this hK00
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
  have hclose : ∀ z : Fin d → ℂ, ‖z‖ < ρ → ‖ZC_L_A F 1 z - 1‖ ≤ 1 / 2 := by
    intro z hz
    have hz4 : ‖z‖ ≤ δ / 4 := by linarith
    have ie : Integrable (fun x => Complex.exp (ZC_L_ell z x)) F := by
      simpa only [Pi.one_apply, one_mul] using
        ZC_L_A_int hδ ZC_L_Pol_one (z := z) (by linarith)
    have e1 : ZC_L_A F 1 z - 1 = ∫ x, (Complex.exp (ZC_L_ell z x) - 1) ∂F := by
      rw [integral_sub ie (integrable_const _)]; simp [ZC_L_A]
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans ?_
    have ih := ZC_L_int_h hδ hδ0 (F := F)
    calc ∫ x, ‖Complex.exp (ZC_L_ell z x) - 1‖ ∂F
        ≤ ∫ x, ρ * (ZC_L_N x * Real.exp (δ / 4 * ZC_L_N x)) ∂F := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
            (ih.const_mul _) (Eventually.of_forall fun x => ?_)
          have h0 := ZC_L_N_nonneg x
          refine (ZC_L_exp_sub_one z x).trans ?_
          dsimp only
          rw [← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hz.le h0)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hz4 h0)) (Real.exp_pos _).le
            (by positivity)
      _ = ρ * K0 := integral_const_mul _ _
      _ ≤ 1 / 2 := hρK
  obtain ⟨CH, hCH0, hCH⟩ := ZC_L_QC (F := F) ZC_L_H_cont (ZC_L_H_nonneg hδ)
    (ZC_L_int_1N2 hδ hδ0) (ZC_L_int_H2 hδ hδ0)
  set c := max (1 / ρ) (4 * CH + 16 * ZC_L_K2 F (δ / 4) * ZC_L_K3 F (δ / 4)) with hc
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hball : ∀ z : Fin d → ℂ, cnorm2 z * c < 1 → ‖z‖ < ρ := by
    intro z hz
    have h1 := ZC_L_norm_le_cnorm2 z
    have h2 : cnorm2 z * (1 / ρ) ≤ cnorm2 z * c :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (ClassA_cnorm2_nonneg z)
    have : cnorm2 z / ρ < 1 := by rw [← mul_one_div]; linarith
    rw [div_lt_one hρ0] at this; linarith
  refine ⟨c, hc0.le, hP, ZC_L_phi F, ⟨?_, ?_, fun z hz => ⟨?_, ?_⟩⟩, fun z hz u v => ?_⟩
  · exact (ZC_L_phi_analytic hδ (by linarith) hclose).mono fun z hz =>
      mem_ball_zero_iff.2 (hball z hz)
  · simp [ZC_L_phi, ZC_L_A, ZC_L_ell]
  · have hz' := hball z hz
    have := ZC_L_A_int hδ ZC_L_Pol_one (F := F) (z := z) (by linarith)
    simp only [Pi.one_apply, one_mul] at this
    exact this
  · have hz' := hball z hz
    rw [ZC_L_phi, Complex.exp_log (Complex.slitPlane_ne_zero (ZC_L_slit hclose hz'))]
    simp [ZC_L_A, cLaplace, ZC_L_ell]
  · have hz' := hball z hz
    have hz2 : ‖z‖ < δ / 2 := by linarith
    have hz4 : ‖z‖ ≤ δ / 4 := by linarith
    have hzb : z ∈ Metric.ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 hz'
    have hP3 := ZC_L_P3 hδ (by linarith : ρ ≤ δ / 2) hclose hzb (ofReal u) (ofReal v)
    have c1 : ZC_L_A F (1 * ZC_L_ell (ofReal v) * ZC_L_ell (ofReal v) * ZC_L_ell (ofReal u)) z =
        ∫ x, ((dot v x : ℝ) : ℂ) * ((dot v x : ℝ) : ℂ) * ((dot u x : ℝ) : ℂ) *
          Complex.exp (ZC_L_ell z x) ∂F := by
      simp only [ZC_L_A, Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal]
    have c2 : ZC_L_A F (1 * ZC_L_ell (ofReal v) * ZC_L_ell (ofReal u)) z =
        ∫ x, ((dot v x : ℝ) : ℂ) * ((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F := by
      simp only [ZC_L_A, Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal]
    have c3 : ZC_L_A F (1 * ZC_L_ell (ofReal u)) z =
        ∫ x, ((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F := by
      simp only [ZC_L_A, Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal]
    have c4 : ZC_L_A F (1 * ZC_L_ell (ofReal v) * ZC_L_ell (ofReal v)) z =
        ∫ x, ((dot v x : ℝ) : ℂ) * ((dot v x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F := by
      simp only [ZC_L_A, Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal]
    have c5 : ZC_L_A F (1 * ZC_L_ell (ofReal v)) z =
        ∫ x, ((dot v x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F := by
      simp only [ZC_L_A, Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal]
    have c6 : ZC_L_A F 1 z = ∫ x, Complex.exp (ZC_L_ell z x) ∂F := by
      simp only [ZC_L_A, Pi.one_apply, one_mul]
    have pv := ZC_L_Pol_mul ZC_L_Pol_one (ofReal v)
    have pvv := ZC_L_Pol_mul pv (ofReal v)
    have i1 : Integrable (fun x => ((dot v x : ℝ) : ℂ) * ((dot v x : ℝ) : ℂ) *
        ((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x)) F := by
      simpa only [Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal] using
        ZC_L_A_int hδ (ZC_L_Pol_mul pvv (ofReal u)) hz2
    have i2 : Integrable (fun x => ((dot v x : ℝ) : ℂ) * ((dot u x : ℝ) : ℂ) *
        Complex.exp (ZC_L_ell z x)) F := by
      simpa only [Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal] using
        ZC_L_A_int hδ (ZC_L_Pol_mul pv (ofReal u)) hz2
    have i3 : Integrable (fun x => ((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x)) F := by
      simpa only [Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal] using
        ZC_L_A_int hδ (ZC_L_Pol_mul ZC_L_Pol_one (ofReal u)) hz2
    have i4 : Integrable (fun x => ((dot v x : ℝ) : ℂ) * ((dot v x : ℝ) : ℂ) *
        Complex.exp (ZC_L_ell z x)) F := by
      simpa only [Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal] using
        ZC_L_A_int hδ pvv hz2
    have i5 : Integrable (fun x => ((dot v x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x)) F := by
      simpa only [Pi.mul_apply, Pi.one_apply, one_mul, ZC_L_ell_ofReal] using
        ZC_L_A_int hδ pv hz2
    have i6 : Integrable (fun x => Complex.exp (ZC_L_ell z x)) F := by
      simpa only [Pi.one_apply, one_mul] using ZC_L_A_int hδ ZC_L_Pol_one hz2
    rw [c1, c2, c3, c4, c5, c6] at hP3
    have hI6 : (∫ x, Complex.exp (ZC_L_ell z x) ∂F) ≠ 0 := by
      rw [← c6]; exact Complex.slitPlane_ne_zero (ZC_L_slit hclose hz')
    have hl := ZC_L_lin6 (F := F) (fun x => dot u x) (fun x => dot v x)
      (fun x => Complex.exp (ZC_L_ell z x))
      ((∫ x, ((dot v x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F) /
        ∫ x, Complex.exp (ZC_L_ell z x) ∂F)
      ((∫ x, ((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F) /
        ∫ x, Complex.exp (ZC_L_ell z x) ∂F) i1 i2 i3 i4 i5 i6
    beta_reduce at hl
    have hkey := ZC_L_key hδ hδ0 hδ1 hCH0 hCH hz4 (by rw [← c6]; exact hclose z hz') u v
      ((∫ x, ((dot v x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F) /
        ∫ x, Complex.exp (ZC_L_ell z x) ∂F)
      ((∫ x, ((dot u x : ℝ) : ℂ) * Complex.exp (ZC_L_ell z x) ∂F) /
        ∫ x, Complex.exp (ZC_L_ell z x) ∂F)
      (div_mul_cancel₀ _ hI6) (div_mul_cancel₀ _ hI6)
    rw [hP3, ZC_L_alg _ _ _ _ _ _ hI6, ← hl]
    refine hkey.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (Real.sqrt_nonneg _)) (ClassA_covQuad_nonneg F v)

/-! ## Doubly-exponential blocks -/

/-- block lengths `n_k = 2^{2^k}`. -/
def ZC_nb (k : ℕ) : ℕ := 2 ^ (2 ^ k)

/-- block starts `N_k = Σ_{j<k} n_j`. -/
def ZC_N (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, ZC_nb j

theorem ZC_nb_pos (k : ℕ) : 0 < ZC_nb k := by unfold ZC_nb; positivity

theorem ZC_N_succ (k : ℕ) : ZC_N (k + 1) = ZC_N k + ZC_nb k := Finset.sum_range_succ _ _

theorem ZC_N_zero : ZC_N 0 = 0 := by simp [ZC_N]

theorem ZC_N_strictMono : StrictMono ZC_N :=
  strictMono_nat_of_lt_succ fun k => by rw [ZC_N_succ]; have := ZC_nb_pos k; omega

theorem ZC_ex (i : ℕ) : ∃ k, i < ZC_N (k + 1) :=
  ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (ZC_N_strictMono.id_le _)⟩

/-- the block containing index `i`. -/
def ZC_blk (i : ℕ) : ℕ := Nat.find (ZC_ex i)

theorem ZC_blk_lt (i : ℕ) : i < ZC_N (ZC_blk i + 1) := Nat.find_spec (ZC_ex i)

theorem ZC_blk_ge (i : ℕ) : ZC_N (ZC_blk i) ≤ i := by
  rcases h : ZC_blk i with _ | b
  · simp [ZC_N_zero]
  · have := Nat.find_min (ZC_ex i) (show b < ZC_blk i by omega)
    push Not at this; exact this

theorem ZC_blk_eq {k i : ℕ} (h1 : ZC_N k ≤ i) (h2 : i < ZC_N (k + 1)) : ZC_blk i = k := by
  have a1 := ZC_blk_lt i
  have a2 := ZC_blk_ge i
  rcases lt_trichotomy (ZC_blk i) k with h | h | h
  · have := ZC_N_strictMono.monotone (show ZC_blk i + 1 ≤ k by omega); omega
  · exact h
  · have := ZC_N_strictMono.monotone (show k + 1 ≤ ZC_blk i by omega); omega

/-- position of index `i` inside its block. -/
def ZC_pos (i : ℕ) : Fin (ZC_nb (ZC_blk i)) :=
  ⟨i - ZC_N (ZC_blk i), by have := ZC_blk_lt i; rw [ZC_N_succ] at this; have := ZC_blk_ge i; omega⟩

/-- `ℕ ≅ Σ k, Fin n_k`. -/
def ZC_e : (Σ k, Fin (ZC_nb k)) ≃ ℕ where
  toFun p := ZC_N p.1 + p.2
  invFun i := ⟨ZC_blk i, ZC_pos i⟩
  left_inv p := by
    obtain ⟨k, j⟩ := p
    have hb : ZC_blk (ZC_N k + j) = k :=
      ZC_blk_eq (by omega) (by rw [ZC_N_succ]; have := j.2; omega)
    show (⟨ZC_blk (ZC_N k + j), ZC_pos (ZC_N k + j)⟩ : Σ k, Fin (ZC_nb k)) = ⟨k, j⟩
    refine Sigma.ext hb ?_
    refine (Fin.heq_ext_iff (congrArg ZC_nb hb)).2 ?_
    simp only [ZC_pos]
    rw [hb]; omega
  right_inv i := by
    simp only [ZC_pos]
    have := ZC_blk_ge i; omega

theorem ZC_e_symm (i : ℕ) : ZC_e.symm i = ⟨ZC_blk i, ZC_pos i⟩ := rfl

/-- flattening of a family of blocks into a sequence. -/
def ZC_flat {E : Type*} (w : (k : ℕ) → Fin (ZC_nb k) → E) (i : ℕ) : E := w (ZC_blk i) (ZC_pos i)

theorem ZC_glue {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E'] (ρ : Measure E)
    [IsProbabilityMeasure ρ] {g : E → E'} (hg : Measurable g) :
    (Measure.infinitePi (fun k => Measure.pi (fun _ : Fin (ZC_nb k) => ρ))).map
      (fun w i => g (ZC_flat w i)) = Measure.infinitePi (fun _ : ℕ => ρ.map g) := by
  have h0 : (fun k => Measure.pi (fun _ : Fin (ZC_nb k) => ρ)) =
      fun k => Measure.infinitePi (fun _ : Fin (ZC_nb k) => ρ) := by
    funext k; exact (Measure.infinitePi_eq_pi _).symm
  rw [h0]
  have h1 := Measure.infinitePi_map_piCurry_symm (κ := fun k => Fin (ZC_nb k)) (X := fun _ _ => E)
    (fun (k : ℕ) (_ : Fin (ZC_nb k)) => ρ)
  have h2 := Measure.infinitePi_map_piCongrLeft (fun (_ : ℕ) => ρ) ZC_e
  have h3 := Measure.infinitePi_map_pi (fun (_ : ℕ) => ρ) (f := fun _ => g) (fun _ => hg)
  rw [← h3, ← h2, ← h1, Measure.map_map, Measure.map_map]
  · congr 1
    funext w i
    show g (ZC_flat w i) =
      g (Equiv.piCongrLeft (fun _ => E) ZC_e ((MeasurableEquiv.piCurry fun _ _ => E).symm w) i)
    rw [Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.coe_piCurry_symm]
    simp [ZC_flat, ZC_e_symm, Sigma.uncurry]
  all_goals first
    | exact MeasurableEquiv.measurable _
    | exact measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)
    | exact (measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i)).comp
        (MeasurableEquiv.measurable _)

/-! ## Matrix functional calculus for the normalisation -/

section Mat
open scoped MatrixOrder

variable {d : ℕ}

theorem ZC_cont (S : Matrix (Fin d) (Fin d) ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ S) :=
  (Matrix.finite_spectrum S).continuousOn f

theorem ZC_cfc_mul (S : Matrix (Fin d) (Fin d) ℝ) (f g : ℝ → ℝ) :
    cfc f S * cfc g S = cfc (fun x => f x * g x) S :=
  (cfc_mul f g S (ZC_cont S f) (ZC_cont S g)).symm

theorem ZC_cfc_T (S : Matrix (Fin d) (Fin d) ℝ) (f : ℝ → ℝ) : (cfc f S).transpose = cfc f S := by
  have h : IsSelfAdjoint (cfc f S) := IsSelfAdjoint.cfc
  have := h.star_eq
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- `X = S^{1/2}`, `T = S^{-1/2}` (pseudo-inverse), `P` = projection on the range. -/
def ZC_X (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := cfc Real.sqrt S
def ZC_T (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  cfc (fun x => (Real.sqrt x)⁻¹) S
def ZC_P (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  cfc (fun x => Real.sqrt x * (Real.sqrt x)⁻¹) S
def ZC_Q (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := 1 - ZC_P S

theorem ZC_XX {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) : ZC_X S * ZC_X S = S := by
  have hsa : IsSelfAdjoint S := hS.isHermitian
  rw [ZC_X, ZC_cfc_mul]
  conv_rhs => rw [← cfc_id' ℝ S hsa]
  refine cfc_congr fun x hx => ?_
  exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hS.nonneg hx)

theorem ZC_XT (S : Matrix (Fin d) (Fin d) ℝ) : ZC_X S * ZC_T S = ZC_P S := by
  rw [ZC_X, ZC_T, ZC_cfc_mul]; rfl

theorem ZC_TST {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    ZC_T S * S * ZC_T S = ZC_P S := by
  have hsa : IsSelfAdjoint S := hS.isHermitian
  rw [show ZC_T S * S * ZC_T S = ZC_T S * cfc (fun x => x) S * ZC_T S by rw [cfc_id' ℝ S hsa]]
  rw [ZC_T, ZC_cfc_mul, ZC_cfc_mul, ZC_P]
  refine cfc_congr fun x hx => ?_
  have h0 := spectrum_nonneg_of_nonneg hS.nonneg hx
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp
  · have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 h
    have := Real.mul_self_sqrt h0
    field_simp
    linarith

theorem ZC_XQ (S : Matrix (Fin d) (Fin d) ℝ) : ZC_X S * ZC_Q S = 0 := by
  rw [ZC_Q, mul_sub, mul_one, ZC_X, ZC_P, ZC_cfc_mul, ← cfc_sub _ _ S (ZC_cont S _) (ZC_cont S _)]
  rw [← cfc_zero ℝ S]
  refine cfc_congr fun x _ => ?_
  show _ = (0 : ℝ)
  by_cases h : Real.sqrt x = 0
  · simp [h]
  · field_simp; ring

theorem ZC_PP (S : Matrix (Fin d) (Fin d) ℝ) : ZC_P S * ZC_P S = ZC_P S := by
  rw [ZC_P, ZC_cfc_mul]
  refine cfc_congr fun x _ => ?_
  by_cases h : Real.sqrt x = 0
  · simp [h]
  · field_simp

theorem ZC_QQ (S : Matrix (Fin d) (Fin d) ℝ) : ZC_Q S * ZC_Q S = ZC_Q S := by
  rw [ZC_Q, sub_mul, mul_sub, mul_sub, ZC_PP, one_mul, mul_one, one_mul]; abel

theorem ZC_SQ {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) : S * ZC_Q S = 0 := by
  calc S * ZC_Q S = (ZC_X S * ZC_X S) * ZC_Q S := by rw [ZC_XX hS]
    _ = 0 := by rw [mul_assoc, ZC_XQ, mul_zero]

theorem ZC_X_T (S : Matrix (Fin d) (Fin d) ℝ) : (ZC_X S).transpose = ZC_X S := ZC_cfc_T S _
theorem ZC_T_T (S : Matrix (Fin d) (Fin d) ℝ) : (ZC_T S).transpose = ZC_T S := ZC_cfc_T S _
theorem ZC_P_T (S : Matrix (Fin d) (Fin d) ℝ) : (ZC_P S).transpose = ZC_P S := ZC_cfc_T S _
theorem ZC_Q_T (S : Matrix (Fin d) (Fin d) ℝ) : (ZC_Q S).transpose = ZC_Q S := by
  rw [ZC_Q, Matrix.transpose_sub, Matrix.transpose_one, ZC_P_T]

end Mat

/-! ## Standard Gaussian moments -/

section Gauss

variable {d : ℕ}

instance ZC_std_prob : IsProbabilityMeasure (stdGauss d) := by unfold stdGauss; infer_instance

theorem ZC_pi_comp {ι E : Type*} [Fintype ι] [MeasurableSpace E] (G : ι → Measure E)
    [∀ i, IsProbabilityMeasure (G i)] (i : ι) {f : E → ℝ} (hf : Measurable f) :
    ∫ z, f (z i) ∂(Measure.pi G) = ∫ x, f x ∂(G i) := by
  rw [← (measurePreserving_eval G i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]

theorem ZC_pi_mul {ι E : Type*} [Fintype ι] [MeasurableSpace E] (G : ι → Measure E)
    [∀ i, IsProbabilityMeasure (G i)] {i k : ι} (hik : i ≠ k)
    {a b : E → ℝ} (ha : Measurable a) (hb : Measurable b) :
    ∫ z, a (z i) * b (z k) ∂(Measure.pi G) = (∫ x, a x ∂(G i)) * ∫ x, b x ∂(G k) := by
  have hind := (iIndepFun_pi (μ := G) (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hik
  have := hind.integral_comp_mul_comp (f := a) (g := b) (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply k).aemeasurable ha.aestronglyMeasurable hb.aestronglyMeasurable
  simp only [Pi.mul_def, Function.comp_def, id] at this
  rw [this, ZC_pi_comp G i ha, ZC_pi_comp G k hb]

theorem ZC_gauss_mean : HasMeanZero (stdGauss d) := by
  intro j
  unfold stdGauss
  rw [ZC_pi_comp (fun _ : Fin d => gaussianReal 0 1) j (f := fun x : ℝ => x) measurable_id]
  exact integral_id_gaussianReal

theorem ZC_gauss_cov : HasCovId (stdGauss d) := by
  intro i j
  unfold stdGauss
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_of_eq_true _ _ (eq_self i), ZC_pi_comp _ i (f := fun x : ℝ => x * x) (by fun_prop)]
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at hv
    simp only [id, integral_id_gaussianReal] at hv
    have : ∫ x, x * x ∂(gaussianReal 0 1) = ∫ x, (fun x : ℝ => x) x ^ 2 ∂(gaussianReal 0 1) := by
      congr 1; funext x; ring
    rw [this]
    have hv' : ((1 : NNReal) : ℝ) = ∫ x, (fun x : ℝ => x) x ^ 2 ∂(gaussianReal 0 1) - 0 ^ 2 := by
      simpa [Pi.pow_def] using hv
    simpa using hv'.symm
  · have := ZC_pi_mul (fun _ : Fin d => gaussianReal 0 1) hij (a := fun x : ℝ => x)
      (b := fun x : ℝ => x) measurable_id measurable_id
    rw [ite_eq_right_of_eq_false _ _ (eq_false hij), this, integral_id_gaussianReal, zero_mul]

theorem ZC_gauss_meanV : meanV (stdGauss d) = 0 := funext fun j => ZC_gauss_mean j

theorem ZC_gauss_covQuad (t : Vec d) : covQuad (stdGauss d) t = dot t t := by
  obtain ⟨-, h⟩ := ClassA_covMat_spec (ClassA_stdGauss_logL d)
  rw [h t]
  have : (Matrix.of fun i j => covEntry (stdGauss d) i j) = 1 := by
    ext i j
    simp only [Matrix.of_apply, covEntry, ZC_gauss_meanV, Pi.zero_apply, sub_zero]
    rw [ZC_gauss_cov i j, Matrix.one_apply]
  rw [this, Matrix.one_mulVec]

end Gauss

/-! ## Normalisation to `cov = I` -/

section Norm

variable {d : ℕ}

theorem ZC_int_coord {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (j : Fin d) :
    Integrable (fun x : Vec d => x j) F := by
  refine (ClassA_int_dot hL (Pi.single j 1)).congr (Eventually.of_forall fun x => ?_)
  simp [dot, Pi.single_apply]

theorem ZC_dot_single (i : Fin d) (x : Vec d) : dot (Pi.single i 1) x = x i := by
  simp [dot, Pi.single_apply]

theorem ZC_mean_affine {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (A : Matrix (Fin d) (Fin d) ℝ) (y : Vec d)
    (i : Fin d) :
    ∫ x, x i ∂(F.map (fun x => A.mulVec x + y)) = A.mulVec (meanV F) i + y i := by
  rw [integral_map (ClassA_affine_cont A y).measurable.aemeasurable
    (continuous_apply i).aestronglyMeasurable]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [integral_add (integrable_finsetSum _ fun j _ => (ZC_int_coord hL j).const_mul _)
    (integrable_const _), integral_finsetSum _ (fun j _ => (ZC_int_coord hL j).const_mul _)]
  simp [integral_const_mul, meanV]

theorem ZC_AT_symm (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.transpose = A) (v : Vec d) :
    ClassA_AT A v = A.mulVec v := by
  funext j
  simp only [ClassA_AT, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun (congrFun hA j) i
  simp only [Matrix.transpose_apply] at this
  rw [this, mul_comm]

theorem ZC_dot_mulVec (A : Matrix (Fin d) (Fin d) ℝ) (a b : Vec d) :
    dot (A.mulVec a) b = dot a (A.transpose.mulVec b) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ZC_covId_of {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F)
    (hq : ∀ v, covQuad F v = dot v v) : HasCovId F := by
  have h2 : ∀ v, ∫ x, (dot v x) ^ 2 ∂F = dot v v := by
    intro v; rw [← hq v, covQuad, ClassA_mean_dot_zero hL hm v]; simp
  intro i j
  have e : ∀ x : Vec d, x i * x j = ((dot (Pi.single i 1 + Pi.single j 1) x) ^ 2 -
      (dot (Pi.single i 1) x) ^ 2 - (dot (Pi.single j 1) x) ^ 2) / 2 := by
    intro x; rw [ClassA_dot_add_left, ZC_dot_single, ZC_dot_single]; ring
  simp_rw [e]
  rw [integral_div, integral_sub, integral_sub, h2, h2, h2]
  · rw [ClassA_dot_add_left, ClassA_dot_add_right, ClassA_dot_add_right, ZC_dot_single,
      ZC_dot_single, ZC_dot_single, ZC_dot_single]
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  all_goals first
    | exact ClassA_int_sq hL _
    | exact (ClassA_int_sq hL _).sub (ClassA_int_sq hL _)

/-- the covariance matrix. -/
def ZC_S (F : Measure (Vec d)) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => covEntry F i j

/-- `T (ξ - m)`. -/
def ZC_mu1 (F : Measure (Vec d)) : Measure (Vec d) :=
  F.map (fun x => (ZC_T (ZC_S F)).mulVec x + -(ZC_T (ZC_S F)).mulVec (meanV F))

/-- independent noise `Q ζ` on the kernel of the covariance. -/
def ZC_mu2 (F : Measure (Vec d)) : Measure (Vec d) :=
  (stdGauss d).map (fun z => (ZC_Q (ZC_S F)).mulVec z + 0)

/-- the normalised law `F' = L(T(ξ - m) + Q ζ)`, with `cov F' = I`. -/
def ZC_Fp (F : Measure (Vec d)) : Measure (Vec d) := convV (ZC_mu1 F) (ZC_mu2 F)

/-- the Gaussian `G = L(S^{1/2} ζ + m)`. -/
def ZC_G (F : Measure (Vec d)) : Measure (Vec d) :=
  (stdGauss d).map (fun x => (ZC_X (ZC_S F)).mulVec x + meanV F)

theorem ZC_G_gauss {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) :
    IsGaussianLaw (ZC_G F) (meanV F) (covQuad F) := by
  obtain ⟨hS, hcov⟩ : (ZC_S F).PosSemidef ∧ ∀ t, covQuad F t = dot t ((ZC_S F).mulVec t) :=
    ClassA_covMat_spec hL
  refine ⟨?_, fun t => ?_⟩
  · unfold ZC_G
    infer_instance
  · rw [ZC_G, ClassA_affGauss_charFun _ (ZC_X_T _) _ t, ZC_XX hS, hcov t]

instance ZC_mu1_prob (F : Measure (Vec d)) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (ZC_mu1 F) := by unfold ZC_mu1; infer_instance

instance ZC_mu2_prob (F : Measure (Vec d)) : IsProbabilityMeasure (ZC_mu2 F) := by
  unfold ZC_mu2; infer_instance

instance ZC_Fp_prob (F : Measure (Vec d)) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (ZC_Fp F) := by unfold ZC_Fp; exact ClassA_isProb_convV _ _

theorem ZC_Fp_std {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F] (hA : ClassA d τ F) :
    ∃ τ' : ℝ, 1 ≤ τ' ∧ StdSummand d τ' (ZC_Fp F) := by
  have hA0 := hA
  obtain ⟨hτ, -, φ, hL, -⟩ := hA0
  obtain ⟨hS, hcov⟩ : (ZC_S F).PosSemidef ∧ ∀ t, covQuad F t = dot t ((ZC_S F).mulVec t) :=
    ClassA_covMat_spec hL
  have hA1 : ClassA d (opNorm2 (ZC_T (ZC_S F)) * τ) (ZC_mu1 F) :=
    ClassA_map_affine hA _ _
  have hA2 : ClassA d (opNorm2 (ZC_Q (ZC_S F)) * 0) (ZC_mu2 F) :=
    ClassA_map_affine (ClassA_stdGauss d) _ _
  set τ' := max 1 (opNorm2 (ZC_T (ZC_S F)) * τ) with hτ'
  have hA1' := classA_mono d _ τ' _ (le_max_right _ _) hA1
  have hA2' := classA_mono d _ τ' _ (by rw [mul_zero]; exact zero_le_one.trans (le_max_left _ _))
    hA2
  have hAF : ClassA d τ' (ZC_Fp F) := classA_conv d τ' _ _ hA1' hA2'
  refine ⟨τ', le_max_left _ _, hAF, ?_⟩
  obtain ⟨-, -, φ1, hL1, -⟩ := hA1'
  obtain ⟨-, -, φ2, hL2, -⟩ := hA2'
  obtain ⟨-, -, φF, hLF, -⟩ := hAF
  have hm : HasMeanZero (ZC_Fp F) := by
    intro i
    rw [ZC_Fp, ClassA_integral_convV _ _ _ (continuous_apply i)]
    simp only [Pi.add_apply]
    rw [integral_add ((ZC_int_coord hL1 i).comp_fst _) ((ZC_int_coord hL2 i).comp_snd _),
      integral_fun_fst (fun x : Vec d => x i), integral_fun_snd (fun x : Vec d => x i)]
    simp only [probReal_univ, one_smul]
    rw [ZC_mu1, ZC_mean_affine hL, ZC_mu2, ZC_mean_affine (ClassA_stdGauss_logL d),
      ZC_gauss_meanV]
    simp
  refine ⟨hm, ZC_covId_of hLF hm fun v => ?_⟩
  rw [ZC_Fp, ClassA_covQuad_convV _ _ hL1 hL2, ZC_mu1, ClassA_covQuad_map hL, ZC_mu2,
    ClassA_covQuad_map (ClassA_stdGauss_logL d), ZC_gauss_covQuad, hcov,
    ZC_AT_symm _ (ZC_T_T _), ZC_AT_symm _ (ZC_Q_T _)]
  rw [ZC_dot_mulVec, ZC_T_T, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ZC_TST hS, ZC_dot_mulVec, ZC_Q_T, Matrix.mulVec_mulVec, ZC_QQ, ← ClassA_dot_add_right,
    ← Matrix.add_mulVec]
  rw [show ZC_P (ZC_S F) + ZC_Q (ZC_S F) = 1 by simp [ZC_Q], Matrix.one_mulVec]

theorem ZC_ker {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) :
    ∀ᵐ x ∂F, (ZC_Q (ZC_S F)).mulVec (x - meanV F) = 0 := by
  obtain ⟨hS, hcov⟩ : (ZC_S F).PosSemidef ∧ ∀ t, covQuad F t = dot t ((ZC_S F).mulVec t) :=
    ClassA_covMat_spec hL
  set Q := ZC_Q (ZC_S F)
  have hSQ := ZC_SQ hS
  have key : ∀ i, ∀ᵐ x ∂F, (Q.mulVec (x - meanV F)) i = 0 := by
    intro i
    set r : Vec d := fun j => Q i j with hr
    have hSr : (ZC_S F).mulVec r = 0 := by
      funext k
      have h1 := congrFun (congrFun hSQ k) i
      have hQs : ∀ j, Q i j = Q j i := fun j => by
        have := congrFun (congrFun (ZC_Q_T (ZC_S F)) j) i
        simp only [Matrix.transpose_apply] at this; exact this
      simp only [Matrix.mul_apply, Matrix.zero_apply] at h1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hr, hQs]
      exact h1
    have h0 : covQuad F r = 0 := by rw [hcov, hSr]; simp [dot]
    have iF := ClassA_int_dot hL r
    have sF := ClassA_int_sq hL r
    have hint : Integrable (fun x => (dot r x - ∫ y, dot r y ∂F) ^ 2) F := by
      have : (fun x => (dot r x - ∫ y, dot r y ∂F) ^ 2) = fun x => dot r x ^ 2 -
          2 * (∫ y, dot r y ∂F) * dot r x + (∫ y, dot r y ∂F) ^ 2 := by funext x; ring
      rw [this]; exact (sF.sub (iF.const_mul _)).add (integrable_const _)
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 h0
    filter_upwards [hz] with x hx
    have hx' : (dot r x - dot r (meanV F)) ^ 2 = 0 := by
      rw [← ClassA_int_dot_eq hL r]; exact hx
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx'
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, dot, hr, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  filter_upwards [ae_all_iff.2 key] with x hx
  funext i; exact hx i

theorem ZC_Fp_map {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) :
    (ZC_Fp F).map (fun y => (ZC_X (ZC_S F)).mulVec y + meanV F) = F := by
  have hf1 : Measurable fun x : Vec d =>
      (ZC_T (ZC_S F)).mulVec x + -(ZC_T (ZC_S F)).mulVec (meanV F) :=
    (ClassA_affine_cont _ _).measurable
  have hf2 : Measurable fun z : Vec d => (ZC_Q (ZC_S F)).mulVec z + 0 :=
    (ClassA_affine_cont _ _).measurable
  have hg : Measurable fun y : Vec d => (ZC_X (ZC_S F)).mulVec y + meanV F :=
    (ClassA_affine_cont _ _).measurable
  rw [ZC_Fp, ClassA_convV_eq, Measure.map_map hg ClassA_meas_add, ZC_mu1, ZC_mu2,
    Measure.map_prod_map _ _ hf1 hf2, Measure.map_map (hg.comp ClassA_meas_add)
      (hf1.prodMap hf2)]
  have hae := QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := F) (ν := stdGauss d)) (ZC_ker hL)
  rw [Measure.map_congr (g := Prod.fst) ?_]
  · simp
  filter_upwards [hae] with p hp
  obtain ⟨x, z⟩ := p
  simp only [Function.comp_apply, Prod.map_apply, add_zero]
  have hXQ := ZC_XQ (ZC_S F)
  have hXT := ZC_XT (ZC_S F)
  have hPQ : ∀ y : Vec d, (ZC_P (ZC_S F)).mulVec y = y - (ZC_Q (ZC_S F)).mulVec y := by
    intro y; simp [ZC_Q, Matrix.sub_mulVec]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXQ, hXT, Matrix.zero_mulVec, add_zero,
    ← sub_eq_add_neg, ← Matrix.mulVec_sub, hPQ]
  simp only at hp
  rw [hp]; abel

theorem ZC_mulVec_le (A : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) :
    ‖A.mulVec v‖ ≤ (∑ i, ∑ j, |A i j|) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |A i j * v j| ≤ ∑ j, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, |A i j|) * ‖v‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |A i j|) (fun i _ => by positivity)
          (Finset.mem_univ i)) (norm_nonneg _)

end Norm

/-! ## Deterministic block bookkeeping -/

section Path

variable {d : ℕ}

theorem ZC_psf_zero {n : ℕ} (x : Fin n → Vec d) : partialSumFin x 0 = 0 := by
  simp [partialSumFin]

theorem ZC_psf_succ {n : ℕ} (x : Fin n → Vec d) (j : ℕ) (h : j < n) :
    partialSumFin x (j + 1) = partialSumFin x j + x ⟨j, h⟩ := by
  unfold partialSumFin
  rw [Finset.sum_filter, Finset.sum_filter]
  have hx : x ⟨j, h⟩ = ∑ i, if i = (⟨j, h⟩ : Fin n) then x i else 0 := by simp
  rw [hx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : (i : ℕ) < j
  · have hne : i ≠ ⟨j, h⟩ := fun e => by rw [e] at h1; simp at h1
    simp [h1, hne, show (i : ℕ) < j + 1 by omega]
  · by_cases h2 : (i : ℕ) = j
    · have he : i = ⟨j, h⟩ := Fin.ext h2
      subst he
      simp
    · have h3 : ¬ (i : ℕ) < j + 1 := by omega
      have hne : i ≠ ⟨j, h⟩ := fun e => h2 (by rw [e])
      simp [h1, h3, hne]

theorem ZC_flat_at (w : (k : ℕ) → Fin (ZC_nb k) → Vec d) (k t : ℕ) (ht : t < ZC_nb k) :
    ZC_flat w (ZC_N k + t) = w k ⟨t, ht⟩ := by
  have hb : ZC_blk (ZC_N k + t) = k := ZC_blk_eq (by omega) (by rw [ZC_N_succ]; omega)
  have key : ∀ (b : ℕ) (hb : b = k) (p : Fin (ZC_nb b)), (p : ℕ) = t → w b p = w k ⟨t, ht⟩ := by
    intro b hb p hp; subst hb; congr 1; exact Fin.ext hp
  exact key _ hb _ (by simp [ZC_pos, hb])

theorem ZC_block_sum (w : (k : ℕ) → Fin (ZC_nb k) → Vec d) (k j : ℕ) (hj : j ≤ ZC_nb k) :
    ∑ i ∈ Finset.Ico (ZC_N k) (ZC_N k + j), ZC_flat w i = partialSumFin (w k) j := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  induction j with
  | zero => simp [ZC_psf_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih (by omega), ZC_psf_succ _ _ (by omega),
      ZC_flat_at w k j (by omega)]

theorem ZC_sum_blocks (f : ℕ → Vec d) (b : ℕ) :
    ∑ i ∈ Finset.range (ZC_N b), f i =
      ∑ k ∈ Finset.range b, ∑ i ∈ Finset.Ico (ZC_N k) (ZC_N (k + 1)), f i := by
  induction b with
  | zero => simp [ZC_N_zero]
  | succ b ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (ZC_N_strictMono.monotone (Nat.le_succ b))]

theorem ZC_le_Delta {n : ℕ} (x y : Fin n → Vec d) (j : ℕ) (hj : j ≤ n) :
    ‖partialSumFin x j - partialSumFin y j‖ ≤ Delta x y := by
  unfold Delta
  have := Finset.le_sup' (fun k : Fin (n + 1) => ‖partialSumFin x k - partialSumFin y k‖)
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (n + 1)))
  exact this

theorem ZC_Delta_nonneg {n : ℕ} (x y : Fin n → Vec d) : 0 ≤ Delta x y :=
  (norm_nonneg _).trans (ZC_le_Delta x y 0 (Nat.zero_le _))

/-- the pathwise estimate: the partial-sum discrepancy is bounded by the sum of the block
discrepancies up to the current block. -/
theorem ZC_path (w1 w2 : (k : ℕ) → Fin (ZC_nb k) → Vec d) (n : ℕ) :
    ‖partialSum (ZC_flat w1) n - partialSum (ZC_flat w2) n‖ ≤
      ∑ k ∈ Finset.range (ZC_blk n + 1), Delta (w1 k) (w2 k) := by
  have hb1 := ZC_blk_ge n
  have hb2 := ZC_blk_lt n
  rw [ZC_N_succ] at hb2
  set b := ZC_blk n
  set f : ℕ → Vec d := fun i => ZC_flat w1 i - ZC_flat w2 i with hf
  have hblk : ∀ k j, j ≤ ZC_nb k →
      ∑ i ∈ Finset.Ico (ZC_N k) (ZC_N k + j), f i =
        partialSumFin (w1 k) j - partialSumFin (w2 k) j := by
    intro k j hj
    rw [hf, Finset.sum_sub_distrib, ZC_block_sum w1 k j hj, ZC_block_sum w2 k j hj]
  have e1 : partialSum (ZC_flat w1) n - partialSum (ZC_flat w2) n =
      (∑ k ∈ Finset.range b, (partialSumFin (w1 k) (ZC_nb k) - partialSumFin (w2 k) (ZC_nb k)))
        + (partialSumFin (w1 b) (n - ZC_N b) - partialSumFin (w2 b) (n - ZC_N b)) := by
    unfold partialSum
    rw [← Finset.sum_sub_distrib, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (ZC_N b)) hb1, ← Finset.range_eq_Ico]
    change ∑ i ∈ Finset.range (ZC_N b), f i + ∑ i ∈ Finset.Ico (ZC_N b) n, f i = _
    rw [ZC_sum_blocks]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ZC_N_succ, hblk k _ le_rfl]
    · rw [← hblk b (n - ZC_N b) (by omega), Nat.add_sub_cancel' hb1]
  rw [e1, Finset.sum_range_succ]
  refine (norm_add_le _ _).trans (add_le_add ?_ (ZC_le_Delta _ _ _ (by omega)))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ZC_le_Delta _ _ _ le_rfl)

theorem ZC_geom (b : ℕ) : ∑ k ∈ Finset.range (b + 1), (2 : ℝ) ^ k ≤ 2 ^ (b + 1) := by
  induction b with
  | zero => norm_num
  | succ b ih => rw [Finset.sum_range_succ, pow_succ (2 : ℝ) (b + 1)]; linarith

theorem ZC_log_ge (n : ℕ) (hn : 2 ≤ n) :
    1 ≤ ZC_blk n ∧ (2 : ℝ) ^ (ZC_blk n - 1) * Real.log 2 ≤ Real.log n := by
  have hb1 := ZC_blk_ge n
  have hb2 := ZC_blk_lt n
  have h1 : 1 ≤ ZC_blk n := by
    by_contra h
    have h0 : ZC_blk n = 0 := by omega
    rw [h0, ZC_N_succ, ZC_N_zero] at hb2
    simp [ZC_nb] at hb2; omega
  refine ⟨h1, ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, ZC_blk n = b + 1 := ⟨ZC_blk n - 1, by omega⟩
  rw [hb, ZC_N_succ] at hb1
  rw [hb, Nat.add_sub_cancel]
  have h2 : ZC_nb b ≤ n := by omega
  have h3 : ((2 : ℝ) ^ (2 ^ b)) ≤ (n : ℝ) := by exact_mod_cast h2
  calc (2 : ℝ) ^ b * Real.log 2 = Real.log ((2 : ℝ) ^ (2 ^ b)) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log n := Real.log_le_log (by positivity) h3

/-- `O(log n)` from block bounds `Δ_k ≤ K 2^k + R`. -/
theorem ZC_path_log (w1 w2 : (k : ℕ) → Fin (ZC_nb k) → Vec d) (K R : ℝ) (hK : 0 ≤ K)
    (hR : 0 ≤ R) (hD : ∀ k, Delta (w1 k) (w2 k) ≤ K * 2 ^ k + R) (n : ℕ) (hn : 2 ≤ n) :
    ‖partialSum (ZC_flat w1) n - partialSum (ZC_flat w2) n‖ ≤
      (2 * (2 * K + R) / Real.log 2) * Real.log n := by
  obtain ⟨h1, h2⟩ := ZC_log_ge n hn
  set b := ZC_blk n
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (ZC_path w1 w2 n).trans ?_
  have hsum : ∑ k ∈ Finset.range (b + 1), Delta (w1 k) (w2 k) ≤ 2 ^ b * (2 * K + R) := by
    refine (Finset.sum_le_sum fun k _ => hD k).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hg := ZC_geom b
    have hb : ((b : ℝ) + 1) ≤ 2 ^ b := by
      have := Nat.lt_two_pow_self (n := b)
      exact_mod_cast this
    push_cast
    nlinarith [pow_succ (2 : ℝ) b, mul_le_mul_of_nonneg_left hg hK,
      mul_le_mul_of_nonneg_right hb hR]
  have hpow : (2 : ℝ) ^ b = 2 * 2 ^ (b - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hlog : (2 : ℝ) ^ b ≤ 2 * Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hl2, hpow]; nlinarith
  calc ∑ k ∈ Finset.range (b + 1), Delta (w1 k) (w2 k) ≤ 2 ^ b * (2 * K + R) := hsum
    _ ≤ (2 * Real.log n / Real.log 2) * (2 * K + R) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = (2 * (2 * K + R) / Real.log 2) * Real.log n := by ring

end Path

/-! ## Probabilistic part: tail bounds and Borel–Cantelli -/

section Prob

variable {d : ℕ}

theorem ZC_psf_cont {n : ℕ} (k : ℕ) : Continuous (fun x : Fin n → Vec d => partialSumFin x k) := by
  unfold partialSumFin; exact continuous_finsetSum _ fun i _ => continuous_apply i

theorem ZC_Delta_cont {n : ℕ} :
    Continuous (fun q : (Fin n → Vec d) × (Fin n → Vec d) => Delta q.1 q.2) := by
  unfold Delta
  exact Continuous.finset_sup'_apply _ fun k _ =>
    (((ZC_psf_cont k).comp continuous_fst).sub ((ZC_psf_cont k).comp continuous_snd)).norm

theorem ZC_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (a b t : ℝ) (ha : 0 < a)
    (h : ∫⁻ q, ENNReal.ofReal (Real.exp (a * f q)) ∂μ ≤ ENNReal.ofReal (Real.exp b)) :
    μ {q | t < f q} ≤ ENNReal.ofReal (Real.exp (b - a * t)) := by
  have hm : AEMeasurable (fun q => ENNReal.ofReal (Real.exp (a * f q))) μ :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hf.const_mul a))).aemeasurable
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (Real.exp (a * t)))
  have hsub : {q | t < f q} ⊆
      {q | ENNReal.ofReal (Real.exp (a * t)) ≤ ENNReal.ofReal (Real.exp (a * f q))} := by
    intro q hq
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (le_of_lt hq) ha.le))
  have h2 := (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans h)
  have hpos : ENNReal.ofReal (Real.exp (a * t)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).2
    (by rw [mul_comm]; exact h2)

theorem ZC_Lg_le (k : ℕ) {τ : ℝ} (hτ : 1 ≤ τ) : Lg ((ZC_nb k : ℕ) / τ ^ 2) ≤ 2 ^ k := by
  unfold Lg
  have hn : (1 : ℝ) ≤ (ZC_nb k : ℝ) := by exact_mod_cast ZC_nb_pos k
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  refine max_le h1 ?_
  have hτ2 : 1 ≤ τ ^ 2 := one_le_pow₀ hτ
  have hpos : 0 < (ZC_nb k : ℝ) / τ ^ 2 := by positivity
  calc Real.log ((ZC_nb k : ℝ) / τ ^ 2) ≤ Real.log (ZC_nb k : ℝ) :=
        Real.log_le_log hpos (div_le_self (by linarith) hτ2)
    _ = 2 ^ k * Real.log 2 := by rw [ZC_nb, Nat.cast_pow, Real.log_pow]; push_cast; ring
    _ ≤ 2 ^ k * 1 := mul_le_mul_of_nonneg_left
        (Real.log_two_lt_d9.le.trans (by norm_num)) (by positivity)
    _ = 2 ^ k := mul_one _

theorem ZC_psum_cont (n : ℕ) :
    Continuous (fun q : (ℕ → Vec d) × (ℕ → Vec d) =>
      ‖partialSum q.1 n - partialSum q.2 n‖) := by
  have h1 : Continuous (fun q : (ℕ → Vec d) × (ℕ → Vec d) => ∑ i ∈ Finset.range n, q.1 i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst
  have h2 : Continuous (fun q : (ℕ → Vec d) × (ℕ → Vec d) => ∑ i ∈ Finset.range n, q.2 i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
  exact (h1.sub h2).norm

theorem ZC_good_meas :
    MeasurableSet {q : (ℕ → Vec d) × (ℕ → Vec d) | ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
      ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n} := by
  have e : {q : (ℕ → Vec d) × (ℕ → Vec d) | ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
      ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n} =
      ⋃ C : ℕ, ⋂ n : ℕ, {q | 2 ≤ n → ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n} := by
    ext q; simp
  rw [e]
  refine MeasurableSet.iUnion fun C => MeasurableSet.iInter fun n => ?_
  by_cases h : 2 ≤ n
  · have e2 : {q : (ℕ → Vec d) × (ℕ → Vec d) |
        2 ≤ n → ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n} =
        {q | ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n} := by
      ext q; simp [h]
    rw [e2]
    exact measurableSet_le (ZC_psum_cont (d := d) n).measurable measurable_const
  · have e2 : {q : (ℕ → Vec d) × (ℕ → Vec d) |
        2 ≤ n → ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n} = Set.univ := by
      ext q; simp [h]
    rw [e2]; exact MeasurableSet.univ

theorem ZC_mulVec_psum (A : Matrix (Fin d) (Fin d) ℝ) (m : Vec d) (x y : ℕ → Vec d) (n : ℕ) :
    partialSum (fun i => A.mulVec (x i) + m) n - partialSum (fun i => A.mulVec (y i) + m) n =
      A.mulVec (partialSum x n - partialSum y n) := by
  unfold partialSum
  rw [← Finset.sum_sub_distrib, Matrix.mulVec_sub]
  have h1 := map_sum (Matrix.mulVecLin A) x (Finset.range n)
  have h2 := map_sum (Matrix.mulVecLin A) y (Finset.range n)
  simp only [Matrix.mulVecLin_apply] at h1 h2
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

end Prob

/-! ## Corollary 1.4 from (the statement of) Theorem 1.3 -/

section Cor

/-- The statement of Theorem 1.3, i.e. `Zaitsev.thm_1_3` without its imported hypotheses.
Used as an explicit hypothesis of `cor_1_4_of_thm_1_3` (Theorem 1.3 is proved in `Final.lean`). -/
def ZC_Thm13 : Prop :=
  ∀ α : ℝ, 0 < α → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (d n : ℕ) (τ : ℝ) (F : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
      (∀ k, StdSummand d τ (F k)) →
      ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
        μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
        ∫⁻ q, ENNReal.ofReal (Real.exp (c₁ * Delta q.1 q.2 / (τ * (d : ℝ) ^ 3 * Lg d))) ∂μ ≤
          ENNReal.ofReal (Real.exp (c₂ * (d : ℝ) ^ ((9 : ℝ) / 4 + α) * Lg (n / τ ^ 2)))

theorem ZC_flat_meas {E : Type*} [MeasurableSpace E] (i : ℕ) :
    Measurable (fun w : (k : ℕ) → Fin (ZC_nb k) → E => ZC_flat w i) :=
  (measurable_pi_apply (ZC_pos i)).comp (measurable_pi_apply (ZC_blk i))

variable {d : ℕ}

theorem ZC_cor_core (H : ZC_Thm13) (F : Measure (Vec d)) [IsProbabilityMeasure F] (c : ℝ)
    (hA : ClassA d c F) :
    ∃ G : Measure (Vec d), ∃ hG : IsGaussianLaw G (meanV F) (covQuad F),
      have := hG.1
      ∃ μ : Measure ((ℕ → Vec d) × (ℕ → Vec d)), IsProbabilityMeasure μ ∧
        μ.map Prod.fst = Measure.infinitePi (fun _ : ℕ => F) ∧
        μ.map Prod.snd = Measure.infinitePi (fun _ : ℕ => G) ∧
        ∀ᵐ q ∂μ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
          ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n := by
  have hA' := classA_mono d c (max c 1) F (le_max_left _ _) hA
  have hA'' := hA'
  obtain ⟨-, -, φ, hL, -⟩ := hA''
  have hG := ZC_G_gauss hL
  refine ⟨ZC_G F, hG, ?_⟩
  have := hG.1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨(Measure.infinitePi (fun _ : ℕ => F)).prod
      (Measure.infinitePi (fun _ : ℕ => ZC_G F)), inferInstance, by simp, by simp,
      ae_of_all _ fun q => ⟨0, fun n _ => ?_⟩⟩
    rw [Subsingleton.elim (partialSum q.1 n - partialSum q.2 n) 0]; simp
  -- `d ≥ 1`: normalise, apply Theorem 1.3 on doubly-exponential blocks, glue.
  obtain ⟨τ', hτ'1, hstd⟩ := ZC_Fp_std hA'
  obtain ⟨c1, c2, hc1, hc2, hthm⟩ := H 1 one_pos
  have hk := fun k : ℕ => hthm d (ZC_nb k) τ' (fun _ => ZC_Fp F) hd hτ'1 (fun _ => hstd)
  choose μs hμP hμ1 hμ2 hμB using hk
  have : ∀ k, IsProbabilityMeasure (μs k) := hμP
  have hg : Measurable fun y : Vec d => (ZC_X (ZC_S F)).mulVec y + meanV F :=
    (ClassA_affine_cont _ _).measurable
  have hflat : Measurable fun (w : (k : ℕ) → Fin (ZC_nb k) → Vec d) (i : ℕ) =>
      (ZC_X (ZC_S F)).mulVec (ZC_flat w i) + meanV F :=
    measurable_pi_iff.2 fun i => hg.comp (ZC_flat_meas i)
  have hpr1 : Measurable fun (ω : (k : ℕ) → (Fin (ZC_nb k) → Vec d) × (Fin (ZC_nb k) → Vec d))
      (k : ℕ) => (ω k).1 :=
    measurable_pi_iff.2 fun k => measurable_fst.comp (measurable_pi_apply k)
  have hpr2 : Measurable fun (ω : (k : ℕ) → (Fin (ZC_nb k) → Vec d) × (Fin (ZC_nb k) → Vec d))
      (k : ℕ) => (ω k).2 :=
    measurable_pi_iff.2 fun k => measurable_snd.comp (measurable_pi_apply k)
  set Φ : ((k : ℕ) → (Fin (ZC_nb k) → Vec d) × (Fin (ZC_nb k) → Vec d)) →
      (ℕ → Vec d) × (ℕ → Vec d) := fun ω =>
    (fun i => (ZC_X (ZC_S F)).mulVec (ZC_flat (fun k => (ω k).1) i) + meanV F,
     fun i => (ZC_X (ZC_S F)).mulVec (ZC_flat (fun k => (ω k).2) i) + meanV F) with hΦ
  have hΦm : Measurable Φ := (hflat.comp hpr1).prodMk (hflat.comp hpr2)
  set P := Measure.infinitePi μs with hP
  refine ⟨P.map Φ, inferInstance, ?_, ?_, ?_⟩
  · -- first marginal
    rw [Measure.map_map measurable_fst hΦm]
    have e : Prod.fst ∘ Φ = (fun (w : (k : ℕ) → Fin (ZC_nb k) → Vec d) (i : ℕ) =>
        (ZC_X (ZC_S F)).mulVec (ZC_flat w i) + meanV F) ∘ (fun ω k => (ω k).1) := rfl
    have h1 : P.map (fun ω k => (ω k).1) =
        Measure.infinitePi (fun k => (μs k).map Prod.fst) :=
      Measure.infinitePi_map_pi μs (fun _ => measurable_fst)
    rw [e, ← Measure.map_map hflat hpr1, h1]
    simp_rw [hμ1]
    rw [ZC_glue (ZC_Fp F) hg, ZC_Fp_map hL]
  · -- second marginal
    rw [Measure.map_map measurable_snd hΦm]
    have e : Prod.snd ∘ Φ = (fun (w : (k : ℕ) → Fin (ZC_nb k) → Vec d) (i : ℕ) =>
        (ZC_X (ZC_S F)).mulVec (ZC_flat w i) + meanV F) ∘ (fun ω k => (ω k).2) := rfl
    have h1 : P.map (fun ω k => (ω k).2) =
        Measure.infinitePi (fun k => (μs k).map Prod.snd) :=
      Measure.infinitePi_map_pi μs (fun _ => measurable_snd)
    rw [e, ← Measure.map_map hflat hpr2, h1]
    simp_rw [hμ2]
    rw [ZC_glue (stdGauss d) hg]
    rfl
  -- the almost sure `O(log n)` bound
  set D0 := τ' * (d : ℝ) ^ 3 * Lg d with hD0
  have hLg : (1 : ℝ) ≤ Lg (d : ℝ) := le_max_left _ _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0pos : 0 < D0 := by
    have : 0 < τ' := by linarith
    positivity
  set a := c1 / D0 with ha_def
  have ha : 0 < a := div_pos hc1 hD0pos
  set B := c2 * (d : ℝ) ^ ((9 : ℝ) / 4 + 1) with hB_def
  have hB : 0 ≤ B := by positivity
  set K := (B + 1) / a with hK_def
  have hK : 0 ≤ K := by positivity
  set E : ℕ → Set ((k : ℕ) → (Fin (ZC_nb k) → Vec d) × (Fin (ZC_nb k) → Vec d)) :=
    fun k => {ω | K * 2 ^ k < Delta (ω k).1 (ω k).2} with hE_def
  have hE : ∀ k, P (E k) ≤ ENNReal.ofReal (Real.exp (-1) ^ k) := by
    intro k
    have h1 : P (E k) ≤ (μs k) {q | K * 2 ^ k < Delta q.1 q.2} := by
      have := Measure.le_map_apply (μ := P) (measurable_pi_apply k).aemeasurable
        {q : (Fin (ZC_nb k) → Vec d) × (Fin (ZC_nb k) → Vec d) | K * 2 ^ k < Delta q.1 q.2}
      rwa [hP, Measure.infinitePi_map_eval] at this
    have hint : ∫⁻ q, ENNReal.ofReal (Real.exp (a * Delta q.1 q.2)) ∂(μs k) ≤
        ENNReal.ofReal (Real.exp (B * 2 ^ k)) := by
      have e : ∀ q : (Fin (ZC_nb k) → Vec d) × (Fin (ZC_nb k) → Vec d),
          a * Delta q.1 q.2 = c1 * Delta q.1 q.2 / (τ' * (d : ℝ) ^ 3 * Lg d) := fun q => by
        rw [ha_def, hD0]; ring
      simp_rw [e]
      refine (hμB k).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      exact mul_le_mul_of_nonneg_left (ZC_Lg_le k hτ'1) hB
    have h2 := ZC_tail (μs k) (fun q => Delta q.1 q.2) ZC_Delta_cont.measurable a (B * 2 ^ k)
      (K * 2 ^ k) ha hint
    refine h1.trans (h2.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have haK : a * (K * 2 ^ k) = (B + 1) * 2 ^ k := by
      rw [hK_def, ← mul_assoc, mul_div_cancel₀ _ ha.ne']
    have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    rw [haK]; linarith
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1) < 1 := (Real.exp_lt_exp.2 (by norm_num : (-1 : ℝ) < 0)).trans_eq Real.exp_zero
  have hsum : ∑' k, P (E k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hr0 k)
      (summable_geometric_of_lt_one hr0 hr1)]
    exact ENNReal.ofReal_ne_top
  have hBC := ae_eventually_notMem hsum
  have hgood : ∀ᵐ ω ∂P, Φ ω ∈ {q : (ℕ → Vec d) × (ℕ → Vec d) | ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
      ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n} := by
    filter_upwards [hBC] with ω hω
    obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.1 hω
    set R := ∑ k ∈ Finset.range k0, Delta (ω k).1 (ω k).2 with hR_def
    have hR : 0 ≤ R := Finset.sum_nonneg fun k _ => ZC_Delta_nonneg _ _
    have hD : ∀ k, Delta (ω k).1 (ω k).2 ≤ K * 2 ^ k + R := by
      intro k
      by_cases hk : k0 ≤ k
      · have := hk0 k hk
        simp only [hE_def, Set.mem_ofPred_eq, not_lt] at this
        linarith
      · have h1 : Delta (ω k).1 (ω k).2 ≤ R :=
          Finset.single_le_sum (f := fun k => Delta (ω k).1 (ω k).2)
            (fun k _ => ZC_Delta_nonneg _ _) (Finset.mem_range.2 (by omega))
        have : 0 ≤ K * 2 ^ k := by positivity
        linarith
    set L := ∑ i, ∑ j, |ZC_X (ZC_S F) i j| with hL_def
    have hL0 : 0 ≤ L := by positivity
    set C0 := L * (2 * (2 * K + R) / Real.log 2) with hC0
    refine ⟨⌈C0⌉₊, fun n hn => ?_⟩
    show ‖partialSum (fun i => (ZC_X (ZC_S F)).mulVec (ZC_flat (fun k => (ω k).1) i) + meanV F) n -
      partialSum (fun i => (ZC_X (ZC_S F)).mulVec (ZC_flat (fun k => (ω k).2) i) + meanV F) n‖ ≤
        ⌈C0⌉₊ * Real.log n
    rw [ZC_mulVec_psum _ _ (ZC_flat fun k => (ω k).1) (ZC_flat fun k => (ω k).2)]
    refine (ZC_mulVec_le _ _).trans ?_
    have hp := ZC_path_log (fun k => (ω k).1) (fun k => (ω k).2) K R hK hR hD n hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc L * ‖partialSum (ZC_flat fun k => (ω k).1) n - partialSum (ZC_flat fun k => (ω k).2) n‖
        ≤ L * ((2 * (2 * K + R) / Real.log 2) * Real.log n) := mul_le_mul_of_nonneg_left hp hL0
      _ = C0 * Real.log n := by rw [hC0]; ring
      _ ≤ ⌈C0⌉₊ * Real.log n := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog
  have h2 := (ae_map_iff hΦm.aemeasurable ZC_good_meas).2 hgood
  filter_upwards [h2] with q hq
  obtain ⟨C, hC⟩ := hq
  exact ⟨C, hC⟩

end Cor

/-! ## Final statements -/

/-- **Corollary 1.4** (p. 43), conditional on (the statement of) Theorem 1.3. -/
theorem cor_1_4_of_thm_1_3 (H : ZC_Thm13) :
    ∀ (d : ℕ) (F : Measure (Vec d)) [IsProbabilityMeasure F],
      (∃ V ∈ 𝓝 (0 : Vec d), ∀ h ∈ V, Integrable (fun x => Real.exp (dot h x)) F) →
      ∃ G : Measure (Vec d), ∃ hG : IsGaussianLaw G (meanV F) (covQuad F),
        haveI := hG.1
        ∃ μ : Measure ((ℕ → Vec d) × (ℕ → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.infinitePi (fun _ : ℕ => F) ∧
          μ.map Prod.snd = Measure.infinitePi (fun _ : ℕ => G) ∧
          ∀ᵐ q ∂μ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
            ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n := by
  intro d F _ hexp
  obtain ⟨c, hc⟩ := claim_1_4a d F inferInstance hexp
  exact ZC_cor_core H F c hc

/-- the type of `Zaitsev.thm_1_3` implies the type of `Zaitsev.cor_1_4`. -/
theorem cor_1_4_reduction :
    (Imported.Lemma214 → Imported.Lemma215 → ZC_Thm13) → (Imported.Lemma214 → Imported.Lemma215 → ∀ (d : ℕ) (F : Measure (Vec d)) [IsProbabilityMeasure F],
      (∃ V ∈ 𝓝 (0 : Vec d), ∀ h ∈ V, Integrable (fun x => Real.exp (dot h x)) F) →
      ∃ G : Measure (Vec d), ∃ hG : IsGaussianLaw G (meanV F) (covQuad F),
        haveI := hG.1
        ∃ μ : Measure ((ℕ → Vec d) × (ℕ → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.infinitePi (fun _ : ℕ => F) ∧
          μ.map Prod.snd = Measure.infinitePi (fun _ : ℕ => G) ∧
          ∀ᵐ q ∂μ, ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
            ‖partialSum q.1 n - partialSum q.2 n‖ ≤ C * Real.log n) :=
  fun h h214 h215 => cor_1_4_of_thm_1_3 (h h214 h215)

end Zaitsev.Proved
