import Zaitsev.Proofs.Sec6g

/-!
# Zaitsev (1998), Section 6 (part h): towards Theorem 6.4

Helpers are prefixed `Z6h_`.  See `Sec6f_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Zaitsev.Proved

/-! ## Step 1: exponential moment of the product of the path factors -/

/-- the level of the `n`-th path block. -/
def Z6h_lev (M n : ℕ) : ℕ := if n < M then M else n

/-- the truncated quadratic `W_n` of the `n`-th path block. -/
def Z6h_W {d N : ℕ} (yy : ℝ) (M j n : ℕ) (x : Fin (2 ^ N) → Vec d) : ℝ :=
  if ‖∑ i ∈ Z6g_S M j n, ext0 x i‖ ≤ yy * 2 ^ Z6h_lev M n then
    ‖∑ i ∈ Z6g_S M j n, ext0 x i‖ ^ 2 / 2 ^ Z6h_lev M n else 0

theorem Z6h_card_S (M j n : ℕ) : (Z6g_S M j n).card = 2 ^ Z6h_lev M n := by
  unfold Z6g_S Z6h_lev Z6g_blk
  split_ifs <;> simp [Nat.card_Ico, add_mul]

theorem Z6h_meas_ext0 {d N : ℕ} (i : ℕ) : Measurable (fun x : Fin (2 ^ N) → Vec d => ext0 x i) := by
  unfold ext0
  by_cases h : i < 2 ^ N
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

theorem Z6h_meas_u {d N : ℕ} (B : Finset ℕ) :
    Measurable (fun x : Fin (2 ^ N) → Vec d => ‖∑ i ∈ B, ext0 x i‖) :=
  (Finset.measurable_sum _ (fun i _ => Z6h_meas_ext0 i)).norm

theorem Z6h_dep {d N : ℕ} (B : Finset ℕ) (x y : Fin (2 ^ N) → Vec d)
    (h : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 ^ N) => (i : ℕ) ∈ B), x i = y i) :
    ∑ i ∈ B, ext0 x i = ∑ i ∈ B, ext0 y i := by
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold ext0
  split_ifs with hl
  · exact h _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  · rfl

/-- **Step 1** (cf. (6.62)–(6.63)): `E Π_n exp(W_n/16) ≤ (54d)^{N-M+1}`. -/
theorem Z6h_Zmom {d N : ℕ} (ν : ℕ → Measure (Vec d)) {τ' : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ')
    (hS : ∀ k, StdSummand d τ' (ν k)) (yy : ℝ) (hyy : 0 ≤ yy) (hyyτ : yy * τ' < 2)
    (M j : ℕ) (hM : 1 ≤ M) :
    ∫⁻ x, ∏ n ∈ Finset.Ico (M - 1) N, ENNReal.ofReal (Real.exp (Z6h_W yy M j n x / 16))
        ∂(piLaws N ν) ≤ ENNReal.ofReal ((54 * d) ^ (N - (M - 1))) := by
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k => (hS k).1.2.1
  set g : ℕ → (Fin (2 ^ N) → Vec d) → ENNReal :=
    fun n x => ENNReal.ofReal (Real.exp (Z6h_W yy M j n x / 16)) with hg
  have hgm : ∀ n, Measurable (g n) := by
    intro n
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine Measurable.div_const ?_ _
    unfold Z6h_W
    exact Measurable.ite (measurableSet_le (Z6h_meas_u _) measurable_const)
      (((Z6h_meas_u _).pow_const _).div_const _) measurable_const
  have hdep : ∀ n, ∀ x y : Fin (2 ^ N) → Vec d,
      (∀ i ∈ Finset.univ.filter (fun i : Fin (2 ^ N) => (i : ℕ) ∈ Z6g_S M j n), x i = y i) →
        g n x = g n y := by
    intro n x y h
    simp only [hg, Z6h_W, Z6h_dep _ x y h]
  have hdisj : ∀ n ∈ Finset.Ico (M - 1) N, ∀ n' ∈ Finset.Ico (M - 1) N, n ≠ n' →
      Disjoint (Finset.univ.filter (fun i : Fin (2 ^ N) => (i : ℕ) ∈ Z6g_S M j n))
        (Finset.univ.filter (fun i : Fin (2 ^ N) => (i : ℕ) ∈ Z6g_S M j n')) := by
    intro n hn n' hn' hne
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact Finset.disjoint_left.1 (Z6g_S_disj (N := N) M j hM n hn n' hn' hne) h1 h2
  have hprod := Z6f_indep_prod (0 : Vec d) (fun k : Fin (2 ^ N) => ν k) _ g hgm hdep _ hdisj
  unfold piLaws
  rw [hprod]
  have hfac : ∀ n ∈ Finset.Ico (M - 1) N,
      ∫⁻ x, g n x ∂(Measure.pi fun k : Fin (2 ^ N) => ν k) ≤ ENNReal.ofReal (54 * d) := by
    intro n _
    set m := Z6h_lev M n
    have hs : (0 : ℝ) < Real.sqrt (2 ^ m) := Real.sqrt_pos.2 (by positivity)
    have hs2 : Real.sqrt (2 ^ m) ^ 2 = (2 : ℝ) ^ m := Real.sq_sqrt (by positivity)
    have hW := Z6f_Wmom (Measure.pi fun k : Fin (2 ^ N) => ν k)
      (fun x => ‖∑ i ∈ Z6g_S M j n, ext0 x i‖) (Z6h_meas_u _) (fun _ => norm_nonneg _)
      (Real.sqrt (2 ^ m)) (yy * 2 ^ m) (2 * d) hs (by positivity) (by positivity) ?_
    · rw [hs2] at hW
      have e : (27 : ℝ) * (2 * d) = 54 * d := by ring
      rw [e] at hW
      exact hW
    · intro a ha0 ha
      rw [hs2] at ha ⊢
      have ha' : a * τ' < 1 := by
        have : a ≤ yy / 2 := by
          rw [show yy * 2 ^ m / (2 * 2 ^ m) = yy / 2 by field_simp] at ha; exact ha
        nlinarith
      have hB : ((Z6g_S M j n).card : ℝ) ≤ 2 ^ m := by rw [Z6h_card_S]; push_cast; rfl
      exact (Z6f_blockMom ν hd hτ hS (Z6g_S M j n) (2 ^ m) hB).1 a ha0 ha'
  refine (Finset.prod_le_prod' hfac).trans ?_
  rw [Finset.prod_const, Nat.card_Ico, ← ENNReal.ofReal_pow (by positivity)]

/-! ## Step 2: the Gaussian source, transfer to the target law, pointwise identities -/

theorem Z6h_pi_comp {ι E : Type*} [Fintype ι] [MeasurableSpace E] (G : ι → Measure E)
    [∀ i, IsProbabilityMeasure (G i)] (i : ι) {f : E → ℝ} (hf : Measurable f) :
    ∫ z, f (z i) ∂(Measure.pi G) = ∫ x, f x ∂(G i) := by
  rw [← (measurePreserving_eval G i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]

theorem Z6h_gauss_std (d : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : StdSummand d τ (stdGauss d) := by
  refine ⟨classA_mono d 0 τ _ hτ (ClassA_stdGauss d), fun j => ?_, fun i j => ?_⟩
  · unfold stdGauss
    rw [Z6h_pi_comp (fun _ : Fin d => gaussianReal 0 1) j (f := fun x : ℝ => x) measurable_id]
    exact integral_id_gaussianReal
  · unfold stdGauss
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_of_eq_true _ _ (eq_self i),
        Z6h_pi_comp _ i (f := fun x : ℝ => x * x) (by fun_prop)]
      have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
      rw [variance_id_gaussianReal] at hv
      simp only [id, integral_id_gaussianReal] at hv
      have : ∫ x, x * x ∂(gaussianReal 0 1) = ∫ x, (fun x : ℝ => x) x ^ 2 ∂(gaussianReal 0 1) := by
        congr 1; funext x; ring
      rw [this]
      have hv' : ((1 : NNReal) : ℝ) = ∫ x, (fun x : ℝ => x) x ^ 2 ∂(gaussianReal 0 1) - 0 ^ 2 := by
        simpa [Pi.pow_def] using hv
      simpa using hv'.symm
    · have hind := (iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 1) (X := fun _ => id)
        (fun _ => aemeasurable_id)).indepFun hij
      have := hind.integral_comp_mul_comp (f := fun x : ℝ => x) (g := fun x : ℝ => x)
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
        measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
      rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
      refine Eq.trans this ?_
      show (∫ x : Fin d → ℝ, x i ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)) *
        (∫ x : Fin d → ℝ, x j ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)) = 0
      rw [Z6h_pi_comp _ i (f := fun x : ℝ => x) measurable_id, integral_id_gaussianReal, zero_mul]

/-- **Step 2**: the scheme map is a.e.-measurable and transports the Gaussian law to the target.
(In this Mathlib a non-a.e.-measurable map gives a Dirac mass, excluded since the target law has
no atoms.) -/
theorem Z6h_transfer (H : SmoothH) {d N : ℕ} {τ : ℝ} {F : ℕ → Measure (Vec d)} (hd : 1 ≤ d)
    (hτ : 1 ≤ τ) (hF : ∀ k, StdSummand d τ (F k)) (SF SG : CDFSystem d)
    (hSF : IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF)
    (hSG : IsCDFSystem N (piLaws N fun _ => stdGauss d) SG) :
    AEMeasurable (schemeMap SG SF N) (piLaws N fun _ => stdGauss d) ∧
    (piLaws N fun _ => stdGauss d).map (schemeMap SG SF N) = piLaws N fun k => Psi H (F k) := by
  obtain ⟨c14, c15, -, -, -, h15, -⟩ := claim_6_14 H
  have hP : ∀ k, IsProbabilityMeasure (Psi H (F k)) := fun k => (h15 d τ (F k) hτ (hF k)).1.2.1
  have hG : ∀ k : ℕ, IsProbabilityMeasure (stdGauss d) := fun _ => (ClassA_stdGauss d).2.1
  have heq := claim_5_0 d N (fun k => Psi H (F k)) (fun _ => stdGauss d) hP hG
    (fun _ => Z6c_stdGauss_ac d) SF SG hSF hSG
  refine ⟨?_, heq⟩
  by_contra hne
  have hμ : (piLaws N fun _ => stdGauss d) ≠ 0 := by
    have : IsProbabilityMeasure (piLaws N fun _ => stdGauss d) := by
      unfold piLaws; infer_instance
    exact IsProbabilityMeasure.ne_zero _
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hne hμ] at heq
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : ∀ k : Fin (2 ^ N), NullSingletonClass (Psi H (F k)) := fun k => by
    obtain ⟨p, -, -, hp⟩ := (h15 d τ (F k) hτ (hF k)).2
    exact ⟨fun x => by rw [hp]; exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  have hzero : ∀ a, (piLaws N fun k => Psi H (F k)) {a} = 0 := fun a => by
    unfold piLaws; exact measure_singleton a
  rw [← heq] at hzero
  revert hzero
  simp

theorem Z6h_X_eq {d N : ℕ} (SG SF : CDFSystem d) (y : Fin (2 ^ N) → Vec d) {i : ℕ}
    (hi : i < 2 ^ N) : schemeX SG SF N (ext0 y) i = ext0 (schemeMap SG SF N y) i := by
  simp [schemeMap, ext0, restr, hi]

theorem Z6h_sum_X {d N : ℕ} (SG SF : CDFSystem d) (y : Fin (2 ^ N) → Vec d) (B : Finset ℕ)
    (hB : ∀ i ∈ B, i < 2 ^ N) :
    ∑ i ∈ B, schemeX SG SF N (ext0 y) i = ∑ i ∈ B, ext0 (schemeMap SG SF N y) i :=
  Finset.sum_congr rfl fun i hi => Z6h_X_eq SG SF y (hB i hi)

theorem Z6h_psFin {d N : ℕ} (x : Fin (2 ^ N) → Vec d) {m : ℕ} (hm : m ≤ 2 ^ N) :
    partialSumFin x m = partialSum (ext0 x) m := by
  have e1 : Z6f_TB (Finset.range (2 ^ N)) x = x := by
    funext i; simp [Z6f_TB, i.2]
  have h := Z6f_sum_TB (Finset.range (2 ^ N)) x m
  rw [e1] at h
  rw [h, partialSum]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- deterministic splitting of a partial-sum difference at the dyadic level `M`. -/
theorem Z6h_split {d N : ℕ} (x y : Fin (2 ^ N) → Vec d) (M m : ℕ) (hm1 : 1 ≤ m)
    (hm : m ≤ 2 ^ N) :
    ‖partialSumFin x m - partialSumFin y m‖ ≤
      ‖partialSum (ext0 x) (lIdx M m * 2 ^ M) - partialSum (ext0 y) (lIdx M m * 2 ^ M)‖ +
        Z6f_osc (Z6g_blk M (lIdx M m)) x + Z6f_osc (Z6g_blk M (lIdx M m)) y := by
  set l := lIdx M m
  have hp : 0 < 2 ^ M := by positivity
  have h1 : l * 2 ^ M ≤ m := by
    have := Nat.div_mul_le_self (m - 1) (2 ^ M); simp only [l, lIdx]; omega
  have h2 : m ≤ (l + 1) * 2 ^ M := by
    have := Nat.lt_div_mul_add (a := m - 1) hp
    simp only [l, lIdx]; rw [add_mul, one_mul]; omega
  have hsplit : ∀ s : ℕ → Vec d, partialSum s m =
      partialSum s (l * 2 ^ M) + ∑ i ∈ (Z6g_blk M l).filter (· < m), s i := by
    intro s
    have e : (Z6g_blk M l).filter (· < m) = Finset.Ico (l * 2 ^ M) m := by
      ext i; simp only [Z6g_blk, Finset.mem_filter, Finset.mem_Ico]; omega
    rw [e, partialSum, partialSum, Finset.sum_range_add_sum_Ico _ h1]
  rw [Z6h_psFin x hm, Z6h_psFin y hm, hsplit, hsplit]
  have hx := Z6f_le_osc (Z6g_blk M l) x hm
  have hy := Z6f_le_osc (Z6g_blk M l) y hm
  calc _ = ‖(partialSum (ext0 x) (l * 2 ^ M) - partialSum (ext0 y) (l * 2 ^ M)) +
        (∑ i ∈ (Z6g_blk M l).filter (· < m), ext0 x i) -
        ∑ i ∈ (Z6g_blk M l).filter (· < m), ext0 y i‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := by
      linarith [norm_add_le (partialSum (ext0 x) (l * 2 ^ M) - partialSum (ext0 y) (l * 2 ^ M))
        (∑ i ∈ (Z6g_blk M l).filter (· < m), ext0 x i)]

/-! ## Step 3a: the deterministic pointwise decomposition of `e^{hΔ}` -/

theorem Z6h_W_nonneg {d N : ℕ} (yy : ℝ) (M j n : ℕ) (x : Fin (2 ^ N) → Vec d) :
    0 ≤ Z6h_W yy M j n x := by
  unfold Z6h_W; split_ifs <;> positivity

/-- norm of the block sum `U_{n,l}` of `x`. -/
def Z6h_U {d N : ℕ} (n l : ℕ) (x : Fin (2 ^ N) → Vec d) : ℝ := ‖∑ i ∈ Z6g_blk n l, ext0 x i‖

/-- the oscillation terms at level `M`, block `l`. -/
def Z6h_T {d N : ℕ} (M0 : ℕ) (h yy μ : ℝ) (M l : ℕ) (x y : Fin (2 ^ N) → Vec d) : ℝ :=
  if M = M0 then
    Real.exp (3 * h * Z6f_osc (Z6g_blk M l) x) + Real.exp (3 * h * Z6f_osc (Z6g_blk M l) y)
  else ∑ l' ∈ Finset.range (2 ^ (N - (M - 1))),
    (Real.exp (2 * μ * Z6h_U (M - 1) l' x - 3 / 2 * (μ * (yy * 2 ^ (M - 1)))) +
      Real.exp (6 * h * Z6f_osc (Z6g_blk M l) x - μ * (yy * 2 ^ (M - 1)) / 2) * (1 / 2) +
      Real.exp (6 * h * Z6f_osc (Z6g_blk M l) y - μ * (yy * 2 ^ (M - 1)) / 2) * (1 / 2))

/-- the pointwise majorant of `e^{hΔ}`. -/
def Z6h_Phi {d N : ℕ} (M0 : ℕ) (h yy μ : ℝ) (x y : Fin (2 ^ N) → Vec d) : ℝ :=
  1 + (∑ M ∈ Finset.Ico M0 N, ∑ l ∈ Finset.Ico 1 (2 ^ (N - M)),
      Real.exp ((N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M (l * 2 ^ M) n x) / 16)) +
    ∑ M ∈ Finset.Icc M0 N, ∑ l ∈ Finset.range (2 ^ (N - M)), Z6h_T M0 h yy μ M l x y

theorem Z6h_T_nonneg {d N : ℕ} (M0 : ℕ) (h yy μ : ℝ) (M l : ℕ) (x y : Fin (2 ^ N) → Vec d) :
    0 ≤ Z6h_T M0 h yy μ M l x y := by
  unfold Z6h_T; split_ifs
  · positivity
  · exact Finset.sum_nonneg fun _ _ => by positivity

theorem Z6h_exp3 (a b c : ℝ) :
    Real.exp (a + b + c) ≤ Real.exp (3 * a) + Real.exp (3 * b) + Real.exp (3 * c) := by
  have ha := Real.exp_pos (3 * a); have hb := Real.exp_pos (3 * b)
  have hc := Real.exp_pos (3 * c)
  rcases le_total b a with h1 | h1 <;> rcases le_total c a with h2 | h2 <;>
    rcases le_total c b with h3 | h3
  all_goals first
    | (have := Real.exp_le_exp.2 (show a + b + c ≤ 3 * a by linarith); linarith)
    | (have := Real.exp_le_exp.2 (show a + b + c ≤ 3 * b by linarith); linarith)
    | (have := Real.exp_le_exp.2 (show a + b + c ≤ 3 * c by linarith); linarith)

theorem Z6h_amgm (s U θ μ : ℝ) (hμ : 0 ≤ μ) (hU : θ < U) :
    Real.exp s ≤ Real.exp (2 * μ * U - 3 / 2 * (μ * θ)) / 2 + Real.exp (2 * s - μ * θ / 2) / 2 := by
  set p := μ * U - 3 / 4 * (μ * θ)
  set q := s - μ * θ / 4
  have e1 : 2 * μ * U - 3 / 2 * (μ * θ) = p + p := by simp only [p]; ring
  have e2 : 2 * s - μ * θ / 2 = q + q := by simp only [q]; ring
  have hpq : s ≤ p + q := by simp only [p, q]; nlinarith
  rw [e1, e2, Real.exp_add, Real.exp_add]
  have := Real.exp_le_exp.2 hpq
  rw [Real.exp_add] at this
  nlinarith [sq_nonneg (Real.exp p - Real.exp q)]

theorem Z6h_pointwise {d N : ℕ} (x y : Fin (2 ^ N) → Vec d) (M0 : ℕ) (hM0N : M0 ≤ N)
    (h yy μ A : ℝ) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (hA : 3 * h * A ≤ 1 / 16)
    (hZ : ∀ M, M0 ≤ M → M < N → (∀ l, l < 2 ^ (N - M) → ‖blockSum (ext0 x) M l‖ ≤ yy * 2 ^ M) →
      ∀ k, 1 ≤ k → k ≤ 2 ^ (N - M) →
        ‖partialSum (ext0 x) (k * 2 ^ M) - partialSum (ext0 y) (k * 2 ^ M)‖ ≤
          A * (N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M (k * 2 ^ M) n x)) :
    Real.exp (h * Delta x y) ≤ Z6h_Phi M0 h yy μ x y := by
  set Good : ℕ → Prop := fun M => ∀ l, l < 2 ^ (N - M) → ‖blockSum (ext0 x) M l‖ ≤ yy * 2 ^ M
  have hex : ∃ M, M0 ≤ M ∧ (M = N ∨ Good M) := ⟨N, hM0N, Or.inl rfl⟩
  classical
  set Ms := Nat.find hex with hMs
  obtain ⟨hMs0, hMs1⟩ : M0 ≤ Ms ∧ (Ms = N ∨ Good Ms) := Nat.find_spec hex
  have hMsN : Ms ≤ N := Nat.find_min' hex ⟨hM0N, Or.inl rfl⟩
  have hZS0 : 0 ≤ ∑ M ∈ Finset.Ico M0 N, ∑ l ∈ Finset.Ico 1 (2 ^ (N - M)),
      Real.exp ((N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M (l * 2 ^ M) n x) / 16) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hOS0 : 0 ≤ ∑ M ∈ Finset.Icc M0 N, ∑ l ∈ Finset.range (2 ^ (N - M)),
      Z6h_T M0 h yy μ M l x y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Z6h_T_nonneg _ _ _ _ _ _ _ _
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (2 ^ N + 1)))
    (fun k => ‖partialSumFin x k - partialSumFin y k‖)
  have hD : Delta x y = ‖partialSumFin x m - partialSumFin y m‖ := hm
  rw [hD]
  have hmN : (m : ℕ) ≤ 2 ^ N := Nat.lt_succ_iff.1 m.2
  rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hm1
  · have : partialSumFin x m = 0 ∧ partialSumFin y m = 0 := by
      simp [partialSumFin, hm0]
    rw [this.1, this.2, sub_zero, norm_zero, mul_zero, Real.exp_zero]
    unfold Z6h_Phi; linarith
  set l := lIdx Ms m
  have hsp := Z6h_split x y Ms m hm1 hmN
  set a := ‖partialSum (ext0 x) (l * 2 ^ Ms) - partialSum (ext0 y) (l * 2 ^ Ms)‖
  set b := Z6f_osc (Z6g_blk Ms l) x
  set c := Z6f_osc (Z6g_blk Ms l) y
  have h1 : Real.exp (h * ‖partialSumFin x m - partialSumFin y m‖) ≤
      Real.exp (3 * (h * a)) + (Real.exp (3 * h * b) + Real.exp (3 * h * c)) := by
    refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsp hh)).trans ?_
    rw [mul_add, mul_add]
    refine (Z6h_exp3 _ _ _).trans (le_of_eq ?_)
    ring_nf
  -- the main term
  have hla : Real.exp (3 * (h * a)) ≤ 1 + ∑ M ∈ Finset.Ico M0 N, ∑ l ∈ Finset.Ico 1 (2 ^ (N - M)),
      Real.exp ((N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M (l * 2 ^ M) n x) / 16) := by
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · have : a = 0 := by simp [a, hl0, partialSum]
      rw [this, mul_zero, mul_zero, Real.exp_zero]; linarith
    have hMsN' : Ms < N := by
      refine lt_of_le_of_ne hMsN fun hEq => ?_
      have : l = 0 := by
        simp only [l, lIdx, hEq]; exact Nat.div_eq_of_lt (by omega)
      omega
    have hG : Good Ms := hMs1.resolve_left (by omega)
    have hlt : l < 2 ^ (N - Ms) := Z6f_lIdx_lt hMsN hmN
    have hb := hZ Ms hMs0 hMsN' hG l hl1 hlt.le
    set S := (N : ℝ) + ∑ n ∈ Finset.Ico (Ms - 1) N, Z6h_W yy Ms (l * 2 ^ Ms) n x
    have hS : 0 ≤ S := add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Z6h_W_nonneg _ _ _ _ _)
    have hA0 : 3 * (h * a) ≤ S / 16 := by
      have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 3 * h)
      nlinarith
    refine (Real.exp_le_exp.2 hA0).trans ?_
    have := Finset.single_le_sum (f := fun M => ∑ l ∈ Finset.Ico 1 (2 ^ (N - M)),
        Real.exp ((N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M (l * 2 ^ M) n x) / 16))
      (fun M _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.mem_Ico.2 ⟨hMs0, hMsN'⟩)
    have h2 := Finset.single_le_sum (f := fun l => Real.exp ((N + ∑ n ∈ Finset.Ico (Ms - 1) N,
        Z6h_W yy Ms (l * 2 ^ Ms) n x) / 16)) (fun _ _ => by positivity)
      (Finset.mem_Ico.2 ⟨hl1, hlt⟩)
    linarith
  -- the oscillation terms
  have hlb : Real.exp (3 * h * b) + Real.exp (3 * h * c) ≤ Z6h_T M0 h yy μ Ms l x y := by
    unfold Z6h_T
    split_ifs with hMM
    · exact le_rfl
    · have hlt : M0 < Ms := lt_of_le_of_ne hMs0 (Ne.symm hMM)
      have hnot : ¬ (M0 ≤ Ms - 1 ∧ (Ms - 1 = N ∨ Good (Ms - 1))) :=
        Nat.find_min hex (by omega)
      have hng : ¬ Good (Ms - 1) := fun hg => hnot ⟨by omega, Or.inr hg⟩
      simp only [Good, not_forall, not_le] at hng
      obtain ⟨l', hl', hbig⟩ := hng
      refine le_trans ?_ (Finset.single_le_sum (f := fun l' =>
        Real.exp (2 * μ * Z6h_U (Ms - 1) l' x - 3 / 2 * (μ * (yy * 2 ^ (Ms - 1)))) +
        Real.exp (6 * h * b - μ * (yy * 2 ^ (Ms - 1)) / 2) * (1 / 2) +
        Real.exp (6 * h * c - μ * (yy * 2 ^ (Ms - 1)) / 2) * (1 / 2))
        (fun _ _ => by positivity) (Finset.mem_range.2 hl'))
      have hU : yy * 2 ^ (Ms - 1) < Z6h_U (Ms - 1) l' x := hbig
      have e1 := Z6h_amgm (3 * h * b) _ _ μ hμ hU
      have e2 := Z6h_amgm (3 * h * c) _ _ μ hμ hU
      have r1 : 2 * (3 * h * b) = 6 * h * b := by ring
      have r2 : 2 * (3 * h * c) = 6 * h * c := by ring
      rw [r1] at e1; rw [r2] at e2
      linarith
  have hlb' : Z6h_T M0 h yy μ Ms l x y ≤ ∑ M ∈ Finset.Icc M0 N, ∑ l ∈ Finset.range (2 ^ (N - M)),
      Z6h_T M0 h yy μ M l x y := by
    have hlt : l < 2 ^ (N - Ms) := Z6f_lIdx_lt hMsN hmN
    refine le_trans ?_ (Finset.single_le_sum (f := fun M => ∑ l ∈ Finset.range (2 ^ (N - M)),
      Z6h_T M0 h yy μ M l x y) (fun _ _ => Finset.sum_nonneg fun _ _ => Z6h_T_nonneg _ _ _ _ _ _ _ _)
      (Finset.mem_Icc.2 ⟨hMs0, hMsN⟩))
    exact Finset.single_le_sum (f := fun l => Z6h_T M0 h yy μ Ms l x y)
      (fun _ _ => Z6h_T_nonneg _ _ _ _ _ _ _ _) (Finset.mem_range.2 hlt)
  unfold Z6h_Phi
  linarith

/-! ## Step 3b: integrating the majorant term by term -/

theorem Z6h_lint_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f g : Ω → ℝ) (a b : ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfm : AEMeasurable (fun ω => ENNReal.ofReal (f ω)) μ)
    (hfi : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal a)
    (hgi : ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, ENNReal.ofReal (f ω + g ω) ∂μ ≤ ENNReal.ofReal (a + b) := by
  simp_rw [ENNReal.ofReal_add (hf _) (hg _)]
  rw [lintegral_add_left' hfm, ENNReal.ofReal_add ha hb]
  exact add_le_add hfi hgi

theorem Z6h_lint_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} (s : Finset ι)
    (f : ι → Ω → ℝ) (b : ι → ℝ) (hf : ∀ i ω, 0 ≤ f i ω) (hb : ∀ i, 0 ≤ b i)
    (hfm : ∀ i, AEMeasurable (fun ω => ENNReal.ofReal (f i ω)) μ)
    (hfi : ∀ i ∈ s, ∫⁻ ω, ENNReal.ofReal (f i ω) ∂μ ≤ ENNReal.ofReal (b i)) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ s, f i ω) ∂μ ≤ ENNReal.ofReal (∑ i ∈ s, b i) := by
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i _)]
  rw [lintegral_finsetSum' _ (fun i _ => hfm i), ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i)]
  exact Finset.sum_le_sum hfi

theorem Z6h_meas_osc {d N : ℕ} (B : Finset ℕ) :
    Measurable (fun x : Fin (2 ^ N) → Vec d => Z6f_osc B x) :=
  Z6f_meas_Delta0.comp (Z6f_TB_meas B)

/-- moment bounds (b)–(d): block sums and oscillations, shifted and scaled. -/
theorem Z6h_mom_shift {d N : ℕ} (ν : ℕ → Measure (Vec d)) {τ' : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ')
    (hS : ∀ k, StdSummand d τ' (ν k)) (B : Finset ℕ) (c K r : ℝ) (hB : (B.card : ℝ) ≤ c)
    (hr : 0 ≤ r) :
    (∀ a : ℝ, 0 ≤ a → a * τ' < 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖∑ i ∈ B, ext0 x i‖ - K) * r) ∂(piLaws N ν) ≤
        ENNReal.ofReal (2 * d * Real.exp (a ^ 2 * c) * (Real.exp (-K) * r))) ∧
    (∀ t : ℝ, 0 ≤ t → t * τ' < 1 / 2 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * Z6f_osc B x - K) * r) ∂(piLaws N ν) ≤
        ENNReal.ofReal (3 * d * Real.exp (4 * t ^ 2 * c) * (Real.exp (-K) * r))) := by
  have hm := Z6f_blockMom (N := N) ν hd hτ hS B c hB
  have key : ∀ (u : (Fin (2 ^ N) → Vec d) → ℝ) (q : ℝ), Measurable u →
      ∫⁻ x, ENNReal.ofReal (Real.exp (u x)) ∂(piLaws N ν) ≤ ENNReal.ofReal q →
      ∫⁻ x, ENNReal.ofReal (Real.exp (u x - K) * r) ∂(piLaws N ν) ≤
        ENNReal.ofReal (q * (Real.exp (-K) * r)) := by
    intro u q hu hq
    have e : ∀ x, Real.exp (u x - K) * r = Real.exp (u x) * (Real.exp (-K) * r) := by
      intro x; rw [sub_eq_add_neg, Real.exp_add]; ring
    have e' : ∀ x, ENNReal.ofReal (Real.exp (u x - K) * r) =
        ENNReal.ofReal (Real.exp (u x)) * ENNReal.ofReal (Real.exp (-K) * r) := fun x => by
      rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [e']
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    by_cases hq0 : 0 ≤ q
    · rw [ENNReal.ofReal_mul hq0]; gcongr
    · have : ∫⁻ x, ENNReal.ofReal (Real.exp (u x)) ∂(piLaws N ν) = 0 :=
        le_antisymm (hq.trans (ENNReal.ofReal_of_nonpos (le_of_lt (not_le.1 hq0))).le) bot_le
      rw [this, zero_mul]; exact bot_le
  exact ⟨fun a ha hat => key _ _ (measurable_const.mul (Z6h_meas_u B)) (hm.1 a ha hat),
    fun t ht htt => key _ _ (measurable_const.mul (Z6h_meas_osc B)) (hm.2 t ht htt)⟩

/-- moment bound (a): the path product. -/
theorem Z6h_mom_path {d N : ℕ} (ν : ℕ → Measure (Vec d)) {τ' : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ')
    (hS : ∀ k, StdSummand d τ' (ν k)) (yy : ℝ) (hyy : 0 ≤ yy) (hyyτ : yy * τ' < 2)
    (M j : ℕ) (hM : 1 ≤ M) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M j n x) / 16))
        ∂(piLaws N ν) ≤ ENNReal.ofReal (Real.exp (N / 16) * (54 * d) ^ (N - (M - 1))) := by
  have e : ∀ x : Fin (2 ^ N) → Vec d,
      ENNReal.ofReal (Real.exp ((N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M j n x) / 16)) =
      ENNReal.ofReal (Real.exp (N / 16)) *
        ∏ n ∈ Finset.Ico (M - 1) N, ENNReal.ofReal (Real.exp (Z6h_W yy M j n x / 16)) := by
    intro x
    rw [add_div, Real.exp_add, Finset.sum_div, Real.exp_sum,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_prod_of_nonneg
        (fun _ _ => (Real.exp_pos _).le)]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  exact Z6h_Zmom ν hd hτ hS yy hyy hyyτ M j hM

theorem Z6h_card_blk (n l : ℕ) : ((Z6g_blk n l).card : ℝ) ≤ 2 ^ n := by
  simp [Z6g_blk, Nat.card_Ico, add_mul]

theorem Z6h_meas_U {d N : ℕ} (n l : ℕ) : Measurable (fun x : Fin (2 ^ N) → Vec d => Z6h_U n l x) :=
  Z6h_meas_u _

theorem Z6h_meas_W {d N : ℕ} (yy : ℝ) (M j n : ℕ) :
    Measurable (fun x : Fin (2 ^ N) → Vec d => Z6h_W yy M j n x) := by
  unfold Z6h_W
  exact Measurable.ite (measurableSet_le (Z6h_meas_u _) measurable_const)
    (((Z6h_meas_u _).pow_const _).div_const _) measurable_const

/-- **Step 3b**: the expectation of the majorant. -/
theorem Z6h_EPhi {d N : ℕ} (ν : ℕ → Measure (Vec d)) {τ' : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ')
    (hS : ∀ k, StdSummand d τ' (ν k)) (S : (Fin (2 ^ N) → Vec d) → (Fin (2 ^ N) → Vec d))
    (hSm : AEMeasurable S (piLaws N fun _ => stdGauss d))
    (hmap : (piLaws N fun _ => stdGauss d).map S = piLaws N ν)
    (M0 : ℕ) (hM0 : 1 ≤ M0) (h yy μ L : ℝ) (hh : 0 ≤ h) (hyy : 0 ≤ yy) (hμ : 0 ≤ μ)
    (hyyτ : yy * τ' < 2) (hμτ : 2 * μ * τ' < 1) (hhτ : 6 * h * τ' < 1 / 2)
    (hL : 4 * (3 * h) ^ 2 * 2 ^ M0 ≤ L)
    (hosc : ∀ M : ℕ, 4 * (6 * h) ^ 2 * 2 ^ M ≤ μ * (yy * 2 ^ (M - 1)) / 2)
    (hUc : ∀ M : ℕ, (2 * μ) ^ 2 * 2 ^ (M - 1) ≤ 3 / 2 * (μ * (yy * 2 ^ (M - 1)))) :
    ∫⁻ y, ENNReal.ofReal (Z6h_Phi M0 h yy μ (S y) y) ∂(piLaws N fun _ => stdGauss d) ≤
      ENNReal.ofReal (1 + (∑ M ∈ Finset.Ico M0 N, ∑ _l ∈ Finset.Ico 1 (2 ^ (N - M)),
        Real.exp (N / 16) * (54 * d) ^ (N - (M - 1))) +
        ∑ M ∈ Finset.Icc M0 N, ∑ _l ∈ Finset.range (2 ^ (N - M)),
          (if M = M0 then 3 * d * Real.exp L + 3 * d * Real.exp L else
            ∑ _l' ∈ Finset.range (2 ^ (N - (M - 1))), (2 * d + 3 * d * (1 / 2) + 3 * d * (1 / 2)))) := by
  set G := piLaws N fun _ => stdGauss d
  have hG : ∀ k : ℕ, StdSummand d τ' (stdGauss d) := fun _ => Z6h_gauss_std d hτ.le
  have tr : ∀ f : (Fin (2 ^ N) → Vec d) → ℝ, Measurable f →
      ∫⁻ y, ENNReal.ofReal (f (S y)) ∂G = ∫⁻ x, ENNReal.ofReal (f x) ∂(piLaws N ν) := by
    intro f hf
    rw [← hmap]
    exact (lintegral_map' (ENNReal.measurable_ofReal.comp hf).aemeasurable hSm).symm
  have aem : ∀ f : (Fin (2 ^ N) → Vec d) → ℝ, Measurable f →
      AEMeasurable (fun y => f (S y)) G := fun f hf => hf.comp_aemeasurable hSm
  have mexp : ∀ (a K r : ℝ) (u : (Fin (2 ^ N) → Vec d) → ℝ), Measurable u →
      Measurable (fun x => Real.exp (a * u x - K) * r) := fun a K r u hu =>
    (Real.measurable_exp.comp ((measurable_const.mul hu).sub_const _)).mul_const _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  -- osc bounds, at a level `M` with exponent control
  have oscB : ∀ (ρ : ℕ → Measure (Vec d)), (∀ k, StdSummand d τ' (ρ k)) → ∀ (M l : ℕ) (t K r B : ℝ),
      0 ≤ t → t * τ' < 1 / 2 → 0 ≤ r → 4 * t ^ 2 * 2 ^ M - K ≤ B →
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * Z6f_osc (Z6g_blk M l) x - K) * r) ∂(piLaws N ρ) ≤
        ENNReal.ofReal (3 * d * Real.exp B * r) := by
    intro ρ hρ M l t K r B ht htt hr hB
    refine ((Z6h_mom_shift ρ hd hτ hρ (Z6g_blk M l) (2 ^ M) K r (Z6h_card_blk M l) hr).2 t ht
      htt).trans (ENNReal.ofReal_le_ofReal ?_)
    have : Real.exp (4 * t ^ 2 * 2 ^ M) * Real.exp (-K) ≤ Real.exp B := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc 3 * d * Real.exp (4 * t ^ 2 * 2 ^ M) * (Real.exp (-K) * r) =
        3 * d * (Real.exp (4 * t ^ 2 * 2 ^ M) * Real.exp (-K)) * r := by ring
      _ ≤ _ := by gcongr
  have oscX0 : ∀ (M l : ℕ) (t K r B : ℝ),
      0 ≤ t → t * τ' < 1 / 2 → 0 ≤ r → 4 * t ^ 2 * 2 ^ M - K ≤ B →
      ∫⁻ y, ENNReal.ofReal (Real.exp (t * Z6f_osc (Z6g_blk M l) (S y) - K) * r) ∂G ≤
        ENNReal.ofReal (3 * d * Real.exp B * r) := by
    intro M l t K r B ht htt hr hB
    rw [tr _ (mexp _ _ _ _ (Z6h_meas_osc _))]
    exact oscB ν hS M l t K r B ht htt hr hB
  have h3τ : 3 * h * τ' < 1 / 2 := by nlinarith
  unfold Z6h_Phi
  refine Z6h_lint_add (μ := G) (fun y => 1 + (∑ M ∈ Finset.Ico M0 N, ∑ l ∈ Finset.Ico 1 (2 ^ (N - M)),
      Real.exp ((N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M (l * 2 ^ M) n (S y)) / 16)))
    (fun y => ∑ M ∈ Finset.Icc M0 N, ∑ l ∈ Finset.range (2 ^ (N - M)), Z6h_T M0 h yy μ M l (S y) y)
    (1 + (∑ M ∈ Finset.Ico M0 N, ∑ _l ∈ Finset.Ico 1 (2 ^ (N - M)),
        Real.exp (N / 16) * (54 * d) ^ (N - (M - 1))))
    (∑ M ∈ Finset.Icc M0 N, ∑ _l ∈ Finset.range (2 ^ (N - M)),
          (if M = M0 then 3 * d * Real.exp L + 3 * d * Real.exp L else
            ∑ _l' ∈ Finset.range (2 ^ (N - (M - 1))), (2 * d + 3 * d * (1 / 2) + 3 * d * (1 / 2))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Z6h_T_nonneg _ _ _ _ _ _ _ _
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) _))
  · refine Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    · positivity
    · exact Finset.sum_nonneg fun _ _ => by positivity
  · exact ((Measurable.const_add (Finset.measurable_sum _ fun M _ => Finset.measurable_sum _
      fun l _ => Real.measurable_exp.comp ((measurable_const.add (Finset.measurable_sum _
        fun n _ => Z6h_meas_W yy M _ n)).div_const _)) 1).comp_aemeasurable hSm).ennreal_ofReal
  · -- the main (path) terms
    refine Z6h_lint_add (μ := G) (fun _ => 1) _ 1 _ (fun _ => zero_le_one) (fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) zero_le_one
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      aemeasurable_const ?_ ?_
    · simp [G]
    · refine Z6h_lint_sum (μ := G) _ _ _ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
        (fun M => ((Finset.measurable_sum _ fun l _ => Real.measurable_exp.comp
          ((measurable_const.add (Finset.measurable_sum _ fun n _ => Z6h_meas_W yy M _ n)).div_const
            _)).comp_aemeasurable hSm).ennreal_ofReal) fun M hM => ?_
      refine Z6h_lint_sum (μ := G) _ _ _ (fun _ _ => by positivity) (fun _ => by positivity)
        (fun l => ((Real.measurable_exp.comp ((measurable_const.add (Finset.measurable_sum _
          fun n _ => Z6h_meas_W yy M _ n)).div_const _)).comp_aemeasurable hSm).ennreal_ofReal)
        fun l _ => ?_
      rw [tr (fun x => Real.exp ((N + ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M (l * 2 ^ M) n x) / 16))
        (Real.measurable_exp.comp ((measurable_const.add (Finset.measurable_sum _
          fun n _ => Z6h_meas_W yy M _ n)).div_const _))]
      exact Z6h_mom_path ν hd hτ hS yy hyy hyyτ M _ (hM0.trans (Finset.mem_Ico.1 hM).1)
  · -- the oscillation terms
    have hpair : AEMeasurable (fun y => (S y, y)) G := hSm.prodMk aemeasurable_id
    have hTm : ∀ M l, Measurable (fun p : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
        Z6h_T M0 h yy μ M l p.1 p.2) := by
      intro M l
      have hX : Measurable fun p : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
          Z6f_osc (Z6g_blk M l) p.1 := (Z6h_meas_osc _).comp measurable_fst
      have hY : Measurable fun p : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
          Z6f_osc (Z6g_blk M l) p.2 := (Z6h_meas_osc _).comp measurable_snd
      unfold Z6h_T
      split_ifs
      · exact (Real.measurable_exp.comp (measurable_const.mul hX)).add
          (Real.measurable_exp.comp (measurable_const.mul hY))
      · refine Finset.measurable_sum _ fun l' _ => ?_
        have hU : Measurable fun p : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
            Z6h_U (M - 1) l' p.1 := (Z6h_meas_U _ _).comp measurable_fst
        exact ((Real.measurable_exp.comp ((measurable_const.mul hU).sub_const _)).add
          ((Real.measurable_exp.comp ((measurable_const.mul hX).sub_const _)).mul_const _)).add
          ((Real.measurable_exp.comp ((measurable_const.mul hY).sub_const _)).mul_const _)
    refine Z6h_lint_sum (μ := G) _ _ _
      (fun _ _ => Finset.sum_nonneg fun _ _ => Z6h_T_nonneg _ _ _ _ _ _ _ _)
      (fun M => Finset.sum_nonneg fun _ _ => by
        split_ifs
        · positivity
        · exact Finset.sum_nonneg fun _ _ => by positivity)
      (fun M => ((Finset.measurable_sum _ fun l _ => hTm M l).comp_aemeasurable
        hpair).ennreal_ofReal)
      fun M hM => ?_
    refine Z6h_lint_sum (μ := G) _ _ _ (fun _ _ => Z6h_T_nonneg _ _ _ _ _ _ _ _)
      (fun _ => by
        split_ifs
        · positivity
        · exact Finset.sum_nonneg fun _ _ => by positivity)
      (fun l => ((hTm M l).comp_aemeasurable hpair).ennreal_ofReal) fun l _ => ?_
    unfold Z6h_T
    split_ifs with hMM
    · subst hMM
      have e : ∀ (w : Fin (2 ^ N) → Vec d) (t : ℝ),
          Real.exp (t * Z6f_osc (Z6g_blk M l) w) = Real.exp (t * Z6f_osc (Z6g_blk M l) w - 0) * 1 :=
        fun w t => by ring_nf
      refine Z6h_lint_add _ _ _ _ (fun _ => by positivity) (fun _ => by positivity)
        (by positivity) (by positivity)
        ((Real.measurable_exp.comp (measurable_const.mul (Z6h_meas_osc _))).comp_aemeasurable
          hSm).ennreal_ofReal ?_ ?_
      · simp_rw [e]
        have := oscX0 M l (3 * h) 0 1 L (by positivity) h3τ zero_le_one (by linarith)
        rwa [mul_one] at this
      · simp_rw [e]
        have := oscB _ hG M l (3 * h) 0 1 L (by positivity) h3τ zero_le_one (by linarith)
        rwa [mul_one] at this
    · have mU : ∀ l' : ℕ, Measurable fun x : Fin (2 ^ N) → Vec d =>
          Real.exp (2 * μ * Z6h_U (M - 1) l' x - 3 / 2 * (μ * (yy * 2 ^ (M - 1)))) := fun l' =>
        Real.measurable_exp.comp ((measurable_const.mul (Z6h_meas_U _ _)).sub_const _)
      have mX : Measurable fun x : Fin (2 ^ N) → Vec d =>
          Real.exp (6 * h * Z6f_osc (Z6g_blk M l) x - μ * (yy * 2 ^ (M - 1)) / 2) * (1 / 2) :=
        mexp _ _ _ _ (Z6h_meas_osc _)
      refine Z6h_lint_sum (μ := G) _ _ _ (fun _ _ => by positivity) (fun _ => by positivity)
        (fun l' => ((((mU l').add mX).comp_aemeasurable hSm).add
          mX.aemeasurable).ennreal_ofReal) fun l' _ => ?_
      refine Z6h_lint_add (μ := G) _ _ _ _ (fun _ => by positivity) (fun _ => by positivity)
        (by positivity) (by positivity)
        (((mU l').add mX).comp_aemeasurable hSm).ennreal_ofReal ?_ ?_
      · refine Z6h_lint_add (μ := G) _ _ _ _ (fun _ => by positivity) (fun _ => by positivity)
          (by positivity) (by positivity)
          ((mU l').comp_aemeasurable hSm).ennreal_ofReal ?_ ?_
        · have e : ∀ w : Fin (2 ^ N) → Vec d,
              Real.exp (2 * μ * Z6h_U (M - 1) l' w - 3 / 2 * (μ * (yy * 2 ^ (M - 1)))) =
              Real.exp (2 * μ * ‖∑ i ∈ Z6g_blk (M - 1) l', ext0 w i‖ -
                3 / 2 * (μ * (yy * 2 ^ (M - 1)))) * 1 := fun w => by rw [mul_one]; rfl
          rw [tr (fun w => Real.exp (2 * μ * Z6h_U (M - 1) l' w - 3 / 2 * (μ * (yy * 2 ^ (M - 1)))))
            (mU l')]
          simp_rw [e]
          refine ((Z6h_mom_shift ν hd hτ hS (Z6g_blk (M - 1) l') (2 ^ (M - 1)) _ 1
            (Z6h_card_blk _ _) zero_le_one).1 (2 * μ) (by positivity) hμτ).trans
            (ENNReal.ofReal_le_ofReal ?_)
          rw [mul_one, mul_assoc, ← Real.exp_add]
          have := hUc M
          have : Real.exp ((2 * μ) ^ 2 * 2 ^ (M - 1) + -(3 / 2 * (μ * (yy * 2 ^ (M - 1))))) ≤ 1 :=
            Real.exp_le_one_iff.2 (by linarith)
          nlinarith
        · refine (oscX0 M l (6 * h) _ (1 / 2) 0 (by positivity) hhτ (by norm_num)
            (by linarith [hosc M])).trans (le_of_eq ?_)
          rw [Real.exp_zero, mul_one]
      · refine (oscB _ hG M l (6 * h) _ (1 / 2) 0 (by positivity) hhτ (by norm_num)
          (by linarith [hosc M])).trans (le_of_eq ?_)
        rw [Real.exp_zero, mul_one]

/-! ## Step 3c: on good levels the truncation is inactive; choice of `M0`; numerics -/

theorem Z6h_Wsum {d N : ℕ} (x : Fin (2 ^ N) → Vec d) (yy : ℝ) (M j : ℕ) (hM : 1 ≤ M)
    (hMN : M < N) (hj : j ≤ 2 ^ N)
    (hG : ∀ l, l < 2 ^ (N - M) → ‖blockSum (ext0 x) M l‖ ≤ yy * 2 ^ M) :
    ∑ n ∈ Finset.Ico (M - 1) N, Z6h_W yy M j n x =
      (2 : ℝ) ^ (-(M : ℝ)) * ‖blockSum (ext0 x) M (lIdx M j)‖ ^ 2 +
        ∑ n ∈ Finset.Ico M N, (2 : ℝ) ^ (-(n : ℝ)) *
          ‖blockSum (ext0 x) n (sibling (lIdx n j))‖ ^ 2 := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : M - 1 < N), show M - 1 + 1 = M by omega]
  congr 1
  · unfold Z6h_W Z6g_S Z6h_lev
    try simp only [show M - 1 < M from by omega, if_true, ite_true]
    have hb := hG _ (Z6f_lIdx_lt hMN.le hj)
    rw [Z6g_blockSum_eq] at hb
    rw [if_pos hb, Z6f_rpow_neg]
    rw [Z6g_blockSum_eq]; ring
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hMn, hnN⟩ := Finset.mem_Ico.1 hn
    unfold Z6h_W Z6g_S Z6h_lev
    try simp only [show ¬ n < M from by omega, if_false, ite_false]
    have hb := Z6f_blk (ext0 x) N M yy hG n hMn hnN.le _
      (Z6f_sib_lt hnN (Z6f_lIdx_lt hnN.le hj))
    rw [Z6g_blockSum_eq] at hb
    rw [if_pos hb, Z6f_rpow_neg]
    rw [Z6g_blockSum_eq]; ring

theorem Z6h_rpow_sq (n : ℕ) : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = 2 ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast]
  congr 1; push_cast; ring

theorem Z6h_M0 (N : ℕ) (hN : 1 ≤ N) (dt cs : ℝ) (hcs : 0 < cs) (hdt : 0 < dt) :
    ∃ M0 : ℕ, 1 ≤ M0 ∧ M0 ≤ N ∧
      (∀ M, M0 ≤ M → M < N → dt ≤ cs * (2 : ℝ) ^ ((M : ℝ) / 2)) ∧
      ((2 : ℝ) ^ M0 ≤ 2 ∨ (2 : ℝ) ^ M0 ≤ 2 * dt ^ 2 / cs ^ 2) := by
  classical
  have hex : ∃ M, 1 ≤ M ∧ (M = N ∨ dt ≤ cs * (2 : ℝ) ^ ((M : ℝ) / 2)) := ⟨N, hN, Or.inl rfl⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ N := Nat.find_min' hex ⟨hN, Or.inl rfl⟩
  refine ⟨Nat.find hex, h1, hle, fun M hM hMN => ?_, ?_⟩
  · rcases h2 with h | h
    · omega
    · exact h.trans (mul_le_mul_of_nonneg_left (Z6f_rpow_half_mono hM) hcs.le)
  · by_cases hM1 : Nat.find hex = 1
    · left; rw [hM1]; norm_num
    · right
      have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      have hlt : cs * (2 : ℝ) ^ (((Nat.find hex - 1 : ℕ) : ℝ) / 2) < dt := by
        by_contra hc
        exact hmin ⟨by omega, Or.inr (not_lt.1 hc)⟩
      have hsq := mul_self_lt_mul_self (by positivity) hlt
      have e := Z6h_rpow_sq (Nat.find hex - 1)
      have e2 : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e2, le_div_iff₀ (by positivity)]
      nlinarith

theorem Z6h_dsum (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ) (B : ℝ) (T : ℕ)
    (hB : 0 ≤ B) (ht : ∀ M ∈ s, (t M).card ≤ T) (hf : ∀ M ∈ s, ∀ l ∈ t M, f M l ≤ B) :
    ∑ M ∈ s, ∑ l ∈ t M, f M l ≤ s.card * (T * B) := by
  have := Finset.sum_le_card_nsmul s (fun M => ∑ l ∈ t M, f M l) (T * B) fun M hM => by
    refine (Finset.sum_le_card_nsmul _ _ B (hf M hM)).trans ?_
    rw [nsmul_eq_mul]; gcongr; exact_mod_cast ht M hM
  rwa [nsmul_eq_mul] at this

theorem Z6h_num (d N M0 : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (L : ℝ) (hL : 0 ≤ L) :
    1 + (∑ M ∈ Finset.Ico M0 N, ∑ _l ∈ Finset.Ico 1 (2 ^ (N - M)),
        Real.exp (N / 16) * (54 * d) ^ (N - (M - 1))) +
      ∑ M ∈ Finset.Icc M0 N, ∑ _l ∈ Finset.range (2 ^ (N - M)),
        (if M = M0 then 3 * d * Real.exp L + 3 * d * Real.exp L else
          ∑ _l' ∈ Finset.range (2 ^ (N - (M - 1))), (2 * d + 3 * d * (1 / 2) + 3 * d * (1 / 2))) ≤
      Real.exp ((Real.log (93312 * Real.exp L) + 1) * N * Lg d) := by
  set D : ℝ := (d : ℝ) with hDdef
  set K := Real.exp L
  have hD : 1 ≤ D := by simp only [D]; exact_mod_cast hd
  have hK : 1 ≤ K := Real.one_le_exp hL
  have h2N : (N : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hp1 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have he : Real.exp (N / 16) ≤ 3 ^ N := by
    calc Real.exp (N / 16) ≤ Real.exp (N * 1) := Real.exp_le_exp.2 (by
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
          linarith)
      _ = Real.exp 1 ^ N := Real.exp_nat_mul _ _
      _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos _).le
          (by have := Real.exp_one_lt_d9; linarith) _
  have hZ := Z6h_dsum (Finset.Ico M0 N) (fun M => Finset.Ico 1 (2 ^ (N - M)))
    (fun M _ => Real.exp (N / 16) * (54 * D) ^ (N - (M - 1))) (3 ^ N * (54 * D) ^ N) (2 ^ N)
    (by positivity)
    (fun M _ => by
      show (Finset.Ico 1 (2 ^ (N - M))).card ≤ 2 ^ N
      rw [Nat.card_Ico]
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
    (fun M _ l _ => mul_le_mul he (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
      (by positivity) (by positivity))
  have hT := Z6h_dsum (Finset.Icc M0 N) (fun M => Finset.range (2 ^ (N - M)))
    (fun M _ => if M = M0 then 3 * D * K + 3 * D * K else
          ∑ _l' ∈ Finset.range (2 ^ (N - (M - 1))), (2 * D + 3 * D * (1 / 2) + 3 * D * (1 / 2)))
    (2 ^ N * (6 * D * K)) (2 ^ N) (by positivity)
    (fun M _ => by
      show (Finset.range (2 ^ (N - M))).card ≤ 2 ^ N
      rw [Finset.card_range]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    (fun M _ l _ => by
      split_ifs
      · have h6 : 0 ≤ 6 * D * K := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hp1 h6]
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ((2 ^ (N - (M - 1)) : ℕ) : ℝ) ≤ 2 ^ N := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        have h5 : 2 * D + 3 * D * (1 / 2) + 3 * D * (1 / 2) ≤ 6 * D * K := by nlinarith
        exact mul_le_mul this h5 (by positivity) (by positivity))
  have c1 : ((Finset.Ico M0 N).card : ℝ) ≤ 2 ^ N := by
    rw [Nat.card_Ico]; push_cast
    exact (Nat.cast_le.2 (Nat.sub_le N M0)).trans (by linarith)
  have c2 : ((Finset.Icc M0 N).card : ℝ) ≤ 2 ^ N := by
    rw [Nat.card_Icc]
    exact (Nat.cast_le.2 (show N + 1 - M0 ≤ N + 1 by omega)).trans (by push_cast; linarith)
  push_cast at hZ hT
  set C := 93312 * K
  have hC : 1 ≤ C := by simp only [C]; linarith
  have hCD : 1 ≤ C * D := by nlinarith
  have key : 1 + (2 : ℝ) ^ N * (2 ^ N * (3 ^ N * (54 * D) ^ N)) +
      2 ^ N * (2 ^ N * (2 ^ N * (6 * D * K))) ≤ (C * D) ^ N := by
    have a1 : (2 : ℝ) ^ N * (2 ^ N * (3 ^ N * (54 * D) ^ N)) = (648 * D) ^ N := by
      rw [show (648 : ℝ) * D = 2 * (2 * (3 * (54 * D))) by ring]; simp only [mul_pow]
    have a2 : (2 : ℝ) ^ N * (2 ^ N * (2 ^ N * (6 * D * K))) = 8 ^ N * (6 * D * K) := by
      rw [show (8 : ℝ) = 2 * (2 * 2) by norm_num, mul_pow, mul_pow]; ring
    have b1 : 6 * D * K ≤ (6 * D * K) ^ N := le_self_pow₀ (by nlinarith) (by omega)
    have b2 : 8 ^ N * (6 * D * K) ≤ (31104 * K * D) ^ N := by
      calc 8 ^ N * (6 * D * K) ≤ 8 ^ N * (6 * D * K) ^ N := by gcongr
        _ = (48 * D * K) ^ N := by
          rw [show (48 : ℝ) * D * K = 8 * (6 * D * K) by ring]; simp only [mul_pow]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have b3 : (648 * D) ^ N ≤ (31104 * K * D) ^ N := pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have b4 : 1 ≤ (31104 * K * D) ^ N := one_le_pow₀ (by nlinarith)
    have b5 : (3 : ℝ) ≤ 3 ^ N := le_self_pow₀ (by norm_num) (by omega)
    have b6 : (C * D) ^ N = 3 ^ N * (31104 * K * D) ^ N := by
      rw [show C * D = 3 * (31104 * K * D) by simp only [C]; ring, mul_pow]
    rw [a1, a2, b6]
    nlinarith
  have fin : (C * D) ^ N ≤ Real.exp ((Real.log C + 1) * N * Lg d) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < C * D), ← Real.exp_nat_mul,
      Real.log_mul (by positivity) (by positivity)]
    refine Real.exp_le_exp.2 ?_
    have hl1 : 1 ≤ Lg d := le_max_left _ _
    have hl2 : Real.log D ≤ Lg d := le_max_right _ _
    have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hl1 hlC]
  calc _ ≤ 1 + (Finset.Ico M0 N).card * (2 ^ N * (3 ^ N * (54 * D) ^ N)) +
        (Finset.Icc M0 N).card * (2 ^ N * (2 ^ N * (6 * D * K))) := by gcongr
    _ ≤ 1 + 2 ^ N * (2 ^ N * (3 ^ N * (54 * D) ^ N)) + 2 ^ N * (2 ^ N * (2 ^ N * (6 * D * K))) := by
        gcongr
    _ ≤ _ := key.trans fin

/-! ## Theorem 6.4 -/

/-- **Theorem 6.4** (p. 71), (6.16): `Ψ`-type targets coupled to Gaussian sources by the §5
scheme.  `SF`, `SG`: arbitrary versions of the conditional d.f. systems. -/
theorem _root_.Zaitsev.thm_6_4 :
    ∀ H : SmoothH, ∃ c₁₆ c₁₇ : ℝ, 0 < c₁₆ ∧ 0 < c₁₇ ∧
      ∀ (d N : ℕ) (τ : ℝ) (F : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∀ SF SG : CDFSystem d,
          IsCDFSystem N (piLaws N fun k => Psi H (F k)) SF →
          IsCDFSystem N (piLaws N fun _ => stdGauss d) SG →
          ∫⁻ y, ENNReal.ofReal (Real.exp (c₁₆ * Delta (schemeMap SG SF N y) y /
              ((d : ℝ) ^ ((3 : ℝ) / 2) * τ))) ∂(piLaws N fun _ => stdGauss d) ≤
            ENNReal.ofReal (Real.exp (c₁₇ * N * Lg d)) := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  intro H
  obtain ⟨c18, c19, c20, c21, c22, c23, h18, h19, h20, h21, h22, h23, hgen⟩ :=
    Z6g_claim_gen h214 H
  obtain ⟨c14, c15, -, h15one, -, h15, -⟩ := claim_6_14 H
  have hc15 : 0 < c15 := by linarith
  set cs := min c18 c21 with hcs
  have hcs0 : 0 < cs := lt_min h18 h21
  set c40 := min (min c20 c23) (1 / c15) with hc40
  have hc400 : 0 < c40 := lt_min (lt_min h20 h23) (by positivity)
  set A0 := 13 * max c19 c22 with hA0
  have hA00 : 0 < A0 := mul_pos (by norm_num) (lt_of_lt_of_le h19 (le_max_left _ _))
  set c16 := min (1 / (48 * A0)) (c40 / 100) with hc16
  have hc160 : 0 < c16 := lt_min (by positivity) (by positivity)
  set L := 72 * c16 ^ 2 * max 1 (1 / cs ^ 2) with hL
  have hL0 : 0 ≤ L := by positivity
  have hlogC : 0 ≤ Real.log (93312 * Real.exp L) :=
    Real.log_nonneg (by nlinarith [Real.one_le_exp hL0])
  refine ⟨c16, Real.log (93312 * Real.exp L) + 1, hc160, by linarith, ?_⟩
  intro d N τ F hd hN hτ hF SF SG hSF hSG
  set dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ with hdt
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hdt1 : τ ≤ dt := by nlinarith
  have hdt0 : 0 < dt := by linarith
  set τ' := c15 * τ with hτ'def
  have hτ' : 0 < τ' := by positivity
  have hSP : ∀ k, StdSummand d τ' (Psi H (F k)) := fun k =>
    ⟨(h15 d τ (F k) hτ (hF k)).1, (Z6c_psi_moments H (hF k)).1, (Z6c_psi_moments H (hF k)).2⟩
  obtain ⟨hSm, hmap⟩ := Z6h_transfer H hd hτ hF SF SG hSF hSG
  obtain ⟨M0, hM01, hM0N, hsmall, h2M0⟩ := Z6h_M0 N hN dt cs hcs0 hdt0
  set yy := c40 / dt with hyy
  set μ := yy / 8 with hμ
  set h := c16 / dt with hh
  have hτdt : τ / dt ≤ 1 := (div_le_one hdt0).2 hdt1
  have hc4015 : c40 * c15 ≤ 1 := by
    have := min_le_right (min c20 c23) (1 / c15)
    calc c40 * c15 ≤ 1 / c15 * c15 := by gcongr
      _ = 1 := by field_simp
  have hyyτ : yy * τ' ≤ 1 := by
    have : yy * τ' = c40 * c15 * (τ / dt) := by simp only [yy, τ']; ring
    rw [this]; exact (mul_le_of_le_one_right (by positivity) hτdt).trans hc4015
  have hc16a : c16 ≤ 1 / (48 * A0) := min_le_left _ _
  have hc16b : c16 ≤ c40 / 100 := min_le_right _ _
  have hhτ : 6 * h * τ' < 1 / 2 := by
    have e : h * τ' = c16 * c15 * (τ / dt) := by simp only [h, τ']; ring
    have h1 : h * τ' ≤ c16 * c15 := by
      rw [e]; exact mul_le_of_le_one_right (by positivity) hτdt
    have h2 : c16 * c15 ≤ c40 / 100 * c15 := mul_le_mul_of_nonneg_right hc16b hc15.le
    nlinarith
  have hμτ : 2 * μ * τ' < 1 := by simp only [μ]; nlinarith
  have hdt2 : 1 ≤ dt ^ 2 := by nlinarith
  have hLc : 4 * (3 * h) ^ 2 * 2 ^ M0 ≤ L := by
    have hm : (1 : ℝ) ≤ max 1 (1 / cs ^ 2) := le_max_left _ _
    have hb : (2 : ℝ) ^ M0 ≤ 2 * max 1 (1 / cs ^ 2) * dt ^ 2 := by
      rcases h2M0 with h2 | h2
      · nlinarith
      · calc (2 : ℝ) ^ M0 ≤ 2 * dt ^ 2 / cs ^ 2 := h2
          _ = 2 * (1 / cs ^ 2) * dt ^ 2 := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _
    have e : 4 * (3 * h) ^ 2 * 2 ^ M0 = 36 * c16 ^ 2 * (2 ^ M0 / dt ^ 2) := by
      simp only [h]; field_simp; ring
    rw [e]
    have : (2 : ℝ) ^ M0 / dt ^ 2 ≤ 2 * max 1 (1 / cs ^ 2) := (div_le_iff₀ (by positivity)).2 hb
    calc 36 * c16 ^ 2 * (2 ^ M0 / dt ^ 2) ≤ 36 * c16 ^ 2 * (2 * max 1 (1 / cs ^ 2)) := by gcongr
      _ = L := by simp only [L]; ring
  have hosc : ∀ M : ℕ, 4 * (6 * h) ^ 2 * 2 ^ M ≤ μ * (yy * 2 ^ (M - 1)) / 2 := by
    intro M
    have h2 : (2 : ℝ) ^ M ≤ 2 * 2 ^ (M - 1) := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · norm_num
      · rw [← pow_succ']; exact le_of_eq (by congr 1; omega)
    set P : ℝ := 2 ^ (M - 1)
    set w := 1 / dt ^ 2
    have hw : 0 < w := by positivity
    have hc2 : c16 ^ 2 ≤ (c40 / 100) ^ 2 := pow_le_pow_left₀ hc160.le hc16b 2
    calc 4 * (6 * h) ^ 2 * 2 ^ M = 144 * c16 ^ 2 * w * 2 ^ M := by
          simp only [h, w]; field_simp; ring
      _ ≤ 144 * c16 ^ 2 * w * (2 * P) := by gcongr
      _ ≤ 144 * (c40 / 100) ^ 2 * w * (2 * P) := by gcongr
      _ = (288 / 10000) * (c40 ^ 2 * w * P) := by ring
      _ ≤ (1 / 16) * (c40 ^ 2 * w * P) := mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (mul_nonneg (sq_nonneg _) hw.le) (by simp only [P]; positivity))
      _ = μ * (yy * P) / 2 := by simp only [μ, yy, w]; field_simp; ring
  have hUc : ∀ M : ℕ, (2 * μ) ^ 2 * 2 ^ (M - 1) ≤ 3 / 2 * (μ * (yy * 2 ^ (M - 1))) := by
    intro M
    have hP : (0 : ℝ) < 2 ^ (M - 1) := by positivity
    have e1 : (2 * μ) ^ 2 * 2 ^ (M - 1) = (1 / 16) * (yy ^ 2 * 2 ^ (M - 1)) := by
      simp only [μ]; ring
    have e2 : 3 / 2 * (μ * (yy * 2 ^ (M - 1))) = (3 / 16) * (yy ^ 2 * 2 ^ (M - 1)) := by
      simp only [μ]; ring
    rw [e1, e2]
    have : 0 ≤ yy ^ 2 * 2 ^ (M - 1) := by positivity
    linarith
  have hE := Z6h_EPhi (fun k => Psi H (F k)) hd hτ' hSP (schemeMap SG SF N) hSm hmap M0 hM01 h yy
    μ L (by positivity) (by positivity) (by positivity) (by linarith) hμτ hhτ hLc hosc hUc
  have hae : ∀ᵐ y ∂(piLaws N fun _ => stdGauss d),
      ENNReal.ofReal (Real.exp (c16 * Delta (schemeMap SG SF N y) y / dt)) ≤
        ENNReal.ofReal (Z6h_Phi M0 h yy μ (schemeMap SG SF N y) y) := by
    filter_upwards [hgen d N τ F hd hN hτ hF SF SG hSF hSG] with y hy
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show c16 * Delta (schemeMap SG SF N y) y / dt = h * Delta (schemeMap SG SF N y) y by
      simp only [h]; ring]
    refine Z6h_pointwise _ y M0 hM0N h yy μ (A0 * dt) (by positivity) (by positivity) ?_ ?_
    · have e : 3 * h * (A0 * dt) = 3 * c16 * A0 := by simp only [h]; field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_right hc16a hA00.le
      rw [show 1 / (48 * A0) * A0 = 1 / 48 by field_simp] at this
      linarith
    · intro M hM0M hMN hG k hk1 hk2
      have hM1 : 1 ≤ M := hM01.trans hM0M
      have kb : k * 2 ^ M ≤ 2 ^ N := by
        calc k * 2 ^ M ≤ 2 ^ (N - M) * 2 ^ M := Nat.mul_le_mul_right _ hk2
          _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
      have hXb : ∀ n l, n ≤ N → l < 2 ^ (N - n) → blockSum (schemeX SG SF N (ext0 y)) n l =
          blockSum (ext0 (schemeMap SG SF N y)) n l := by
        intro n l hn hl
        rw [Z6g_blockSum_eq, Z6g_blockSum_eq]
        refine Z6h_sum_X SG SF y _ fun i hi => ?_
        have h1 := (Finset.mem_Ico.1 hi).2
        have h2 : (l + 1) * 2 ^ n ≤ 2 ^ N := by
          calc (l + 1) * 2 ^ n ≤ 2 ^ (N - n) * 2 ^ n := Nat.mul_le_mul_right _ hl
            _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
        omega
      have hXp : partialSum (schemeX SG SF N (ext0 y)) (k * 2 ^ M) =
          partialSum (ext0 (schemeMap SG SF N y)) (k * 2 ^ M) :=
        Z6h_sum_X SG SF y _ fun i hi => lt_of_lt_of_le (Finset.mem_range.1 hi) kb
      have hb := hy c40 cs hc400 (min_le_left _ _) le_rfl M hM1 hMN (hsmall M hM0M hMN)
        (fun l hl => by rw [hXb M l hMN.le hl]; exact hG l hl) k hk1 hk2
      rw [hXp] at hb
      refine hb.trans (le_of_eq ?_)
      have hs : ∑ n ∈ Finset.Ico M N, (2 : ℝ) ^ (-(n : ℝ)) *
            ‖blockSum (schemeX SG SF N (ext0 y)) n (sibling (lIdx n (k * 2 ^ M)))‖ ^ 2 =
          ∑ n ∈ Finset.Ico M N, (2 : ℝ) ^ (-(n : ℝ)) *
            ‖blockSum (ext0 (schemeMap SG SF N y)) n (sibling (lIdx n (k * 2 ^ M)))‖ ^ 2 :=
        Finset.sum_congr rfl fun n hn => by
          rw [hXb n _ (Finset.mem_Ico.1 hn).2.le (Z6f_sib_lt (Finset.mem_Ico.1 hn).2
            (Z6f_lIdx_lt (Finset.mem_Ico.1 hn).2.le kb))]
      rw [hXb M _ hMN.le (Z6f_lIdx_lt hMN.le kb), hs,
        Z6h_Wsum _ yy M (k * 2 ^ M) hM1 hMN kb hG]
      simp only [A0]; ring
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (Z6h_Phi M0 h yy μ (schemeMap SG SF N y) y)
        ∂(piLaws N fun _ => stdGauss d) := lintegral_mono_ae hae
    _ ≤ _ := hE
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Z6h_num d N M0 hd hN L hL0)

end Zaitsev.Proved
