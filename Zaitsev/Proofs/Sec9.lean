import Zaitsev.Proofs.Easy
import Zaitsev.Proofs.ClassA
import Zaitsev.Proofs.Laplace
import Zaitsev.Proofs.Quantile

/-!
# Zaitsev (1998), Section 9: Theorem 9.1, Theorems 1.3 and 1.6 (WP13)

* `Z9_glue`: the Berkes–Philipp gluing lemma (via `condDistrib` and `Kernel.parallelComp`).
* `thm_9_1_of_thm_1_5`: Theorem 9.1 from Theorem 1.5.
* `thm_1_6_of_thm_9_1`, `thm_1_6_of_thm_1_5`: Theorem 1.6.
* `thm_1_3_of_thm_9_1`, `thm_1_3_of_thm_1_5`: Theorem 1.3, assuming Lemma 9.2 as well.

Helper lemmas are prefixed `Z9_`.  See `Sec9_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-! ## The Berkes–Philipp gluing lemma -/

theorem Z9_map_eq_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [IsProbabilityMeasure m] {B : α → β} {a : β}
    (h : ∀ᵐ x ∂m, B x = a) : m.map B = Measure.dirac a := by
  have : B =ᵐ[m] fun _ => a := h
  rw [Measure.map_congr this, Measure.map_const, measure_univ, one_smul]

theorem Z9_concentrated {Ω A : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace A] [MeasurableEq A]
    (P : Measure Ω) [IsProbabilityMeasure P] {B : Ω → A} (hB : Measurable B) :
    ∀ᵐ a ∂(P.map B), ∀ᵐ x ∂(condDistrib id B P a), B x = a := by
  have hc := compProd_map_condDistrib (μ := P) (Y := id) hB.aemeasurable aemeasurable_id
  have hS : MeasurableSet {p : A × Ω | B p.2 = p.1} :=
    measurableSet_eq_fun (hB.comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ p ∂((P.map B) ⊗ₘ condDistrib id B P), B p.2 = p.1 := by
    rw [hc, ae_map_iff (hB.prodMk measurable_id).aemeasurable hS]
    exact Eventually.of_forall fun x => rfl
  exact Measure.ae_ae_of_ae_compProd h1

/-- **Berkes–Philipp gluing lemma.**  Given laws `P₁`, `P₂`, measurable maps `B₁`, `B₂` and a
coupling `ν` of `P₁.map B₁` and `P₂.map B₂`, there is a coupling `μ` of `P₁` and `P₂` under which
`(B₁, B₂)` has law `ν`. -/
theorem Z9_glue {Ω₁ Ω₂ A₁ A₂ : Type*} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [Nonempty Ω₁]
    [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂] [Nonempty Ω₂]
    [MeasurableSpace A₁] [MeasurableEq A₁] [MeasurableSpace A₂] [MeasurableEq A₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {B₁ : Ω₁ → A₁} {B₂ : Ω₂ → A₂} (hB₁ : Measurable B₁) (hB₂ : Measurable B₂)
    (ν : Measure (A₁ × A₂)) [IsProbabilityMeasure ν]
    (h₁ : ν.map Prod.fst = P₁.map B₁) (h₂ : ν.map Prod.snd = P₂.map B₂) :
    ∃ μ : Measure (Ω₁ × Ω₂), IsProbabilityMeasure μ ∧ μ.map Prod.fst = P₁ ∧
      μ.map Prod.snd = P₂ ∧ μ.map (fun q => (B₁ q.1, B₂ q.2)) = ν := by
  set κ₁ := condDistrib id B₁ P₁
  set κ₂ := condDistrib id B₂ P₂
  set κ := κ₁ ∥ₖ κ₂
  refine ⟨κ ∘ₘ ν, inferInstance, ?_, ?_, ?_⟩
  · ext S hS
    rw [Measure.map_apply measurable_fst hS, Measure.bind_apply (measurable_fst hS)
      κ.aemeasurable]
    have e1 : ∀ ab : A₁ × A₂, κ ab (Prod.fst ⁻¹' S) = κ₁ ab.1 S := by
      intro ab
      rw [show Prod.fst ⁻¹' S = S ×ˢ (univ : Set Ω₂) by ext; simp,
        Kernel.parallelComp_apply_prod]
      simp
    simp_rw [e1]
    rw [← lintegral_map (κ₁.measurable_coe hS) measurable_fst, h₁, ← Measure.bind_apply hS
      κ₁.aemeasurable]
    have := condDistrib_comp_map (μ := P₁) (Y := id) hB₁.aemeasurable aemeasurable_id
    rw [Measure.map_id] at this
    rw [show (P₁.map B₁).bind κ₁ = κ₁ ∘ₘ (P₁.map B₁) from rfl, this]
  · ext S hS
    rw [Measure.map_apply measurable_snd hS, Measure.bind_apply (measurable_snd hS)
      κ.aemeasurable]
    have e1 : ∀ ab : A₁ × A₂, κ ab (Prod.snd ⁻¹' S) = κ₂ ab.2 S := by
      intro ab
      rw [show Prod.snd ⁻¹' S = (univ : Set Ω₁) ×ˢ S by ext; simp,
        Kernel.parallelComp_apply_prod]
      simp
    simp_rw [e1]
    rw [← lintegral_map (κ₂.measurable_coe hS) measurable_snd, h₂, ← Measure.bind_apply hS
      κ₂.aemeasurable]
    have := condDistrib_comp_map (μ := P₂) (Y := id) hB₂.aemeasurable aemeasurable_id
    rw [Measure.map_id] at this
    rw [show (P₂.map B₂).bind κ₂ = κ₂ ∘ₘ (P₂.map B₂) from rfl, this]
  · have hBm : Measurable (fun q : Ω₁ × Ω₂ => (B₁ q.1, B₂ q.2)) :=
      (hB₁.comp measurable_fst).prodMk (hB₂.comp measurable_snd)
    have g1 : ∀ᵐ ab ∂ν, ∀ᵐ x ∂(κ₁ ab.1), B₁ x = ab.1 := by
      have := Z9_concentrated P₁ hB₁
      rw [← h₁] at this
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have g2 : ∀ᵐ ab ∂ν, ∀ᵐ x ∂(κ₂ ab.2), B₂ x = ab.2 := by
      have := Z9_concentrated P₂ hB₂
      rw [← h₂] at this
      exact ae_of_ae_map measurable_snd.aemeasurable this
    ext S hS
    rw [Measure.map_apply hBm hS, Measure.bind_apply (hBm hS) κ.aemeasurable]
    have e1 : ∀ᵐ ab ∂ν, κ ab ((fun q : Ω₁ × Ω₂ => (B₁ q.1, B₂ q.2)) ⁻¹' S) =
        S.indicator 1 ab := by
      filter_upwards [g1, g2] with ab ha hb
      rw [Kernel.parallelComp_apply, ← Measure.map_apply hBm hS]
      change (Measure.map (Prod.map B₁ B₂) _) S = _
      rw [← Measure.map_prod_map _ _ hB₁ hB₂, Z9_map_eq_dirac _ ha, Z9_map_eq_dirac _ hb,
        Measure.dirac_prod_dirac, Measure.dirac_apply' _ hS]
    rw [lintegral_congr_ae e1, lintegral_indicator_one hS]

/-! ## Blocks of a `2^N`-family -/

section Blocks

variable {d : ℕ}

theorem Z9_blk_law {V : Type*} [MeasurableSpace V] {t n N : ℕ} (h : t + n = N)
    (μ : Fin (2 ^ N) → Measure V) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (fun y (k : Fin (2 ^ t)) (i : Fin (2 ^ n)) => y (ZQ_e t n N h (k, i))) =
      Measure.pi (fun k => Measure.pi fun i => μ (ZQ_e t n N h (k, i))) := by
  set e := ZQ_e t n N h
  let blk : (Fin (2 ^ N) → V) → (Fin (2 ^ t) → Fin (2 ^ n) → V) := fun y k i => y (e (k, i))
  let unblk : (Fin (2 ^ t) → Fin (2 ^ n) → V) → (Fin (2 ^ N) → V) :=
    fun w j => w (e.symm j).1 (e.symm j).2
  let ν : Fin (2 ^ t) → Measure (Fin (2 ^ n) → V) := fun k => Measure.pi fun i => μ (e (k, i))
  have hblk : Measurable blk :=
    measurable_pi_iff.2 fun k => measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hunblk : Measurable unblk :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have h1 : (Measure.pi ν).map unblk = Measure.pi μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hunblk (MeasurableSet.univ_pi hs)]
    have : unblk ⁻¹' (univ.pi s) = univ.pi (fun k => univ.pi (fun i => s (e (k, i)))) := by
      ext w
      simp only [mem_preimage, mem_univ_pi]
      constructor
      · intro hw k i
        have := hw (e (k, i))
        simpa [unblk] using this
      · intro hw j
        have := hw (e.symm j).1 (e.symm j).2
        simpa [unblk] using this
    rw [this, Measure.pi_pi]
    simp_rw [ν, Measure.pi_pi]
    rw [← Fintype.prod_prod_type' (fun k i => μ (e (k, i)) (s (e (k, i))))]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  have hbu : blk ∘ unblk = id := by
    funext w; ext k i; simp [blk, unblk]
  show (Measure.pi μ).map blk = Measure.pi ν
  rw [← h1, Measure.map_map hblk hunblk, hbu, Measure.map_id]

theorem Z9_measurable_blk {V : Type*} [MeasurableSpace V] {t n N : ℕ} (h : t + n = N) :
    Measurable (fun (y : Fin (2 ^ N) → V) (k : Fin (2 ^ t)) (i : Fin (2 ^ n)) =>
      y (ZQ_e t n N h (k, i))) :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem Z9_measurable_blk1 {V : Type*} [MeasurableSpace V] {t n N : ℕ} (h : t + n = N)
    (k : Fin (2 ^ t)) :
    Measurable (fun (y : Fin (2 ^ N) → V) (i : Fin (2 ^ n)) => y (ZQ_e t n N h (k, i))) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem Z9_blk_marg {V : Type*} [MeasurableSpace V] {t n N : ℕ} (h : t + n = N)
    (μ : Fin (2 ^ N) → Measure V) [∀ i, IsProbabilityMeasure (μ i)] (k : Fin (2 ^ t)) :
    (Measure.pi μ).map (fun y (i : Fin (2 ^ n)) => y (ZQ_e t n N h (k, i))) =
      Measure.pi fun i => μ (ZQ_e t n N h (k, i)) := by
  have e1 : (fun (y : Fin (2 ^ N) → V) (i : Fin (2 ^ n)) => y (ZQ_e t n N h (k, i))) =
      (fun w : Fin (2 ^ t) → Fin (2 ^ n) → V => w k) ∘
        (fun (y : Fin (2 ^ N) → V) (k : Fin (2 ^ t)) (i : Fin (2 ^ n)) =>
          y (ZQ_e t n N h (k, i))) := rfl
  rw [e1, ← Measure.map_map (measurable_pi_apply k) (Z9_measurable_blk h), Z9_blk_law h μ,
    (measurePreserving_eval _ k).map_eq]

theorem Z9_blockSum_range (X : ℕ → Vec d) (n k : ℕ) :
    blockSum X n k = ∑ i ∈ Finset.range (2 ^ n), X (k * 2 ^ n + i) := by
  unfold blockSum
  rw [show ((k : ℕ) + 1) * 2 ^ n = k * 2 ^ n + 2 ^ n by ring, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]

theorem Z9_psum_blocks (X : ℕ → Vec d) (n : ℕ) :
    ∀ k, partialSum X (k * 2 ^ n) = ∑ l ∈ Finset.range k, blockSum X n l
  | 0 => by simp [partialSum]
  | k + 1 => by
    rw [Finset.sum_range_succ, ← Z9_psum_blocks X n k, Z9_blockSum_range, partialSum, partialSum,
      show (k + 1) * 2 ^ n = k * 2 ^ n + 2 ^ n by ring, Finset.sum_range_add]

theorem Z9_sum_fin_lt (f : ℕ → Vec d) {m j : ℕ} (hj : j ≤ m) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) m,
    ← Finset.sum_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem Z9_ext0_e {t n N : ℕ} (h : t + n = N) (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t))
    (i : Fin (2 ^ n)) : ext0 y (k * 2 ^ n + i) = y (ZQ_e t n N h (k, i)) := by
  have hlt : (k : ℕ) * 2 ^ n + i < 2 ^ N := by rw [← ZQ_e_val t n N h k i]; exact Fin.isLt _
  unfold ext0; simp only [hlt, ↓reduceDIte]; congr 1; apply Fin.ext; rw [ZQ_e_val]

theorem Z9_blockSum_eq {t n N : ℕ} (h : t + n = N) (y : Fin (2 ^ N) → Vec d) (k : Fin (2 ^ t)) :
    blockSum (ext0 y) n k = ∑ i : Fin (2 ^ n), y (ZQ_e t n N h (k, i)) := by
  rw [Z9_blockSum_range, ← Fin.sum_univ_eq_sum_range (fun i => ext0 y (k * 2 ^ n + i)) (2 ^ n)]
  exact Finset.sum_congr rfl fun i _ => Z9_ext0_e h y k i

theorem Z9_psf_eq {N : ℕ} (x : Fin N → Vec d) {j : ℕ} (hj : j ≤ N) :
    partialSumFin x j = ∑ i ∈ Finset.range j, (fun i => if h : i < N then x ⟨i, h⟩ else 0) i := by
  unfold partialSumFin
  rw [← Z9_sum_fin_lt _ hj]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

theorem Z9_split_idx {t M N : ℕ} (h : t + M = N) {j : ℕ} (hj : j ≤ 2 ^ N) :
    ∃ k r : ℕ, k < 2 ^ t ∧ r ≤ 2 ^ M ∧ j = k * 2 ^ M + r := by
  have hN : 2 ^ N = 2 ^ t * 2 ^ M := by rw [← h, pow_add]
  have hM : 0 < 2 ^ M := by positivity
  have ht : 0 < 2 ^ t := by positivity
  rcases lt_or_eq_of_le hj with hlt | heq
  · refine ⟨j / 2 ^ M, j % 2 ^ M, ?_, (Nat.mod_lt _ hM).le, (Nat.div_add_mod' j (2 ^ M)).symm⟩
    rw [Nat.div_lt_iff_lt_mul hM]; rw [hN] at hlt; exact hlt
  · refine ⟨2 ^ t - 1, 2 ^ M, by omega, le_rfl, ?_⟩
    rw [heq, hN, Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ ht

theorem Z9_le_Delta {n : ℕ} (x y : Fin n → Vec d) {k : ℕ} (hk : k ≤ n) :
    ‖partialSumFin x k - partialSumFin y k‖ ≤ Delta x y := by
  unfold Delta
  exact Finset.le_sup' (fun k : Fin (n + 1) => ‖partialSumFin x k - partialSumFin y k‖)
    (Finset.mem_univ (⟨k, by omega⟩ : Fin (n + 1)))

theorem Z9_le_Delta0 {n : ℕ} (x : Fin n → Vec d) {k : ℕ} (hk : k ≤ n) :
    ‖partialSumFin x k‖ ≤ Delta x 0 := by
  have := Z9_le_Delta x 0 hk
  simpa [partialSumFin] using this

theorem Z9_Delta_nonneg {n : ℕ} (x y : Fin n → Vec d) : 0 ≤ Delta x y :=
  (norm_nonneg _).trans (Z9_le_Delta x y (Nat.zero_le n))

/-- normalised block sums. -/
def Z9_B (N M : ℕ) (c : ℝ) (x : Fin (2 ^ N) → Vec d) : Fin (2 ^ (N - M)) → Vec d :=
  fun k => c • blockSum (ext0 x) M k

/-- within-block maximal partial sum. -/
def Z9_W {N M : ℕ} (h : N - M + M = N) (x : Fin (2 ^ N) → Vec d) : ℝ :=
  Finset.sup' (Finset.univ : Finset (Fin (2 ^ (N - M)))) Finset.univ_nonempty
    (fun k => Delta (fun i : Fin (2 ^ M) => x (ZQ_e (N - M) M N h (k, i))) 0)

theorem Z9_Delta_split {N M : ℕ} (h : N - M + M = N) {c : ℝ} (hc : 0 < c)
    (x y : Fin (2 ^ N) → Vec d) :
    Delta x y ≤ c⁻¹ * Delta (Z9_B N M c x) (Z9_B N M c y) + Z9_W h x + Z9_W h y := by
  set t := N - M
  unfold Delta
  refine Finset.sup'_le _ _ fun j _ => ?_
  obtain ⟨k, r, hk, hr, hjk⟩ := Z9_split_idx h (Nat.lt_succ_iff.1 j.2)
  have hN : 2 ^ N = 2 ^ t * 2 ^ M := by rw [← h, pow_add]
  have hjN : (j : ℕ) ≤ 2 ^ N := Nat.lt_succ_iff.1 j.2
  set k' : Fin (2 ^ t) := ⟨k, hk⟩
  have key : ∀ z : Fin (2 ^ N) → Vec d, partialSumFin z j =
      c⁻¹ • partialSumFin (Z9_B N M c z) k +
        partialSumFin (fun i : Fin (2 ^ M) => z (ZQ_e t M N h (k', i))) r := by
    intro z
    have e1 : partialSumFin z j = partialSum (ext0 z) j := by
      rw [Z9_psf_eq z hjN]; rfl
    have e2 : partialSumFin (Z9_B N M c z) k = c • ∑ l ∈ Finset.range k, blockSum (ext0 z) M l := by
      unfold partialSumFin Z9_B
      rw [Finset.smul_sum]
      exact Z9_sum_fin_lt (fun l => c • blockSum (ext0 z) M l) hk.le
    have e3 : partialSumFin (fun i : Fin (2 ^ M) => z (ZQ_e t M N h (k', i))) r =
        ∑ i ∈ Finset.range r, ext0 z (k * 2 ^ M + i) := by
      unfold partialSumFin
      rw [← Z9_sum_fin_lt (fun i => ext0 z (k * 2 ^ M + i)) hr]
      exact Finset.sum_congr rfl fun i _ => (Z9_ext0_e h z k' i).symm
    rw [e1, e2, e3, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, hjk, partialSum,
      Finset.sum_range_add, ← partialSum, Z9_psum_blocks]
  rw [key x, key y]
  have hkle : k ≤ 2 ^ t := hk.le
  calc ‖c⁻¹ • partialSumFin (Z9_B N M c x) k +
          partialSumFin (fun i : Fin (2 ^ M) => x (ZQ_e t M N h (k', i))) r -
        (c⁻¹ • partialSumFin (Z9_B N M c y) k +
          partialSumFin (fun i : Fin (2 ^ M) => y (ZQ_e t M N h (k', i))) r)‖
      = ‖c⁻¹ • (partialSumFin (Z9_B N M c x) k - partialSumFin (Z9_B N M c y) k) +
          partialSumFin (fun i : Fin (2 ^ M) => x (ZQ_e t M N h (k', i))) r -
          partialSumFin (fun i : Fin (2 ^ M) => y (ZQ_e t M N h (k', i))) r‖ := by
        congr 1; rw [smul_sub]; abel
    _ ≤ ‖c⁻¹ • (partialSumFin (Z9_B N M c x) k - partialSumFin (Z9_B N M c y) k)‖ +
          ‖partialSumFin (fun i : Fin (2 ^ M) => x (ZQ_e t M N h (k', i))) r‖ +
          ‖partialSumFin (fun i : Fin (2 ^ M) => y (ZQ_e t M N h (k', i))) r‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ c⁻¹ * Delta (Z9_B N M c x) (Z9_B N M c y) + Z9_W h x + Z9_W h y := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
        gcongr
        · exact Z9_le_Delta _ _ hkle
        · exact (Z9_le_Delta0 _ hr).trans (Finset.le_sup' (fun k : Fin (2 ^ t) =>
            Delta (fun i : Fin (2 ^ M) => x (ZQ_e t M N h (k, i))) 0) (Finset.mem_univ k'))
        · exact (Z9_le_Delta0 _ hr).trans (Finset.le_sup' (fun k : Fin (2 ^ t) =>
            Delta (fun i : Fin (2 ^ M) => y (ZQ_e t M N h (k, i))) 0) (Finset.mem_univ k'))

theorem Z9_exp3 (u v w : ℝ) :
    Real.exp (u + v + w) ≤ (Real.exp (3 * u) + Real.exp (3 * v) + Real.exp (3 * w)) / 3 := by
  have hp := Real.exp_pos u
  have hq := Real.exp_pos v
  have hr := Real.exp_pos w
  rw [Real.exp_add, Real.exp_add, show 3 * u = u + u + u by ring, show 3 * v = v + v + v by ring,
    show 3 * w = w + w + w by ring]
  simp only [Real.exp_add]
  set p := Real.exp u; set q := Real.exp v; set r := Real.exp w
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hp.le hq.le) hr.le) (sq_nonneg (p - q)),
    mul_nonneg (add_nonneg (add_nonneg hp.le hq.le) hr.le) (sq_nonneg (q - r)),
    mul_nonneg (add_nonneg (add_nonneg hp.le hq.le) hr.le) (sq_nonneg (r - p))]

theorem Z9_exp_sup_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (b : ℝ) :
    Real.exp (b * Finset.sup' Finset.univ Finset.univ_nonempty f) ≤ ∑ i, Real.exp (b * f i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) f
  rw [hi]
  exact Finset.single_le_sum (f := fun i => Real.exp (b * f i)) (fun i _ => (Real.exp_pos _).le)
    (Finset.mem_univ i)

theorem Z9_measurable_psf {n : ℕ} (k : ℕ) :
    Measurable fun x : Fin n → Vec d => partialSumFin x k := by
  unfold partialSumFin
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

theorem Z9_measurable_Delta {n : ℕ} :
    Measurable fun q : (Fin n → Vec d) × (Fin n → Vec d) => Delta q.1 q.2 := by
  have e : (fun q : (Fin n → Vec d) × (Fin n → Vec d) => Delta q.1 q.2) =
      (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty
        (fun k (q : (Fin n → Vec d) × (Fin n → Vec d)) =>
          ‖partialSumFin q.1 k - partialSumFin q.2 k‖) := by
    funext q; rw [Finset.sup'_apply]; rfl
  rw [e]
  refine Finset.measurable_sup' (α := ℝ) _ fun k _ => ?_
  exact (((Z9_measurable_psf k).comp measurable_fst).sub
    ((Z9_measurable_psf k).comp measurable_snd)).norm

theorem Z9_measurable_Delta0 {n : ℕ} :
    Measurable fun x : Fin n → Vec d => Delta x 0 := by
  have e : (fun x : Fin n → Vec d => Delta x 0) =
      (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty
        (fun k (x : Fin n → Vec d) => ‖partialSumFin x k - partialSumFin (0 : Fin n → Vec d) k‖) := by
    funext q; rw [Finset.sup'_apply]; rfl
  rw [e]
  refine Finset.measurable_sup' (α := ℝ) _ fun k _ => ?_
  exact ((Z9_measurable_psf k).sub measurable_const).norm

theorem Z9_measurable_B (N M : ℕ) (c : ℝ) : Measurable (Z9_B (d := d) N M c) :=
  measurable_pi_iff.2 fun k => (ZQ_measurable_blockSum M k).const_smul c

end Blocks

/-! ## Product measures: integrals of coordinates -/

section PiMoments

variable {ι E : Type*} [Fintype ι] [MeasurableSpace E]

theorem Z9_pi_comp (G : ι → Measure E) [∀ i, IsProbabilityMeasure (G i)] (i : ι) {f : E → ℝ}
    (hf : Measurable f) : ∫ z, f (z i) ∂(Measure.pi G) = ∫ x, f x ∂(G i) := by
  rw [← (measurePreserving_eval G i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]

theorem Z9_pi_integrable (G : ι → Measure E) [∀ i, IsProbabilityMeasure (G i)] (i : ι)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f (G i)) :
    Integrable (fun z => f (z i)) (Measure.pi G) :=
  ((measurePreserving_eval G i).integrable_comp hf.aestronglyMeasurable).2 hi

theorem Z9_iIndep (G : ι → Measure E) [∀ i, IsProbabilityMeasure (G i)] :
    iIndepFun (fun i (z : ι → E) => z i) (Measure.pi G) :=
  iIndepFun_pi (μ := G) (X := fun _ => id) (fun _ => aemeasurable_id)

theorem Z9_pi_mul (G : ι → Measure E) [∀ i, IsProbabilityMeasure (G i)] {i k : ι} (hik : i ≠ k)
    {a b : E → ℝ} (ha : Measurable a) (hb : Measurable b) :
    ∫ z, a (z i) * b (z k) ∂(Measure.pi G) = (∫ x, a x ∂(G i)) * ∫ x, b x ∂(G k) := by
  have hind := (Z9_iIndep G).indepFun hik
  have := hind.integral_comp_mul_comp (f := a) (g := b) (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply k).aemeasurable ha.aestronglyMeasurable hb.aestronglyMeasurable
  simp only [Pi.mul_def, Function.comp_def] at this
  rw [this, Z9_pi_comp G i ha, Z9_pi_comp G k hb]

theorem Z9_pi_mul3 (G : ι → Measure E) [∀ i, IsProbabilityMeasure (G i)] {i k p : ι}
    (hip : i ≠ p) (hkp : k ≠ p) {a b w : E → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hw : Measurable w) :
    ∫ z, a (z i) * b (z k) * w (z p) ∂(Measure.pi G) =
      (∫ z, a (z i) * b (z k) ∂(Measure.pi G)) * ∫ x, w x ∂(G p) := by
  have hind := (Z9_iIndep G).indepFun_prodMk (fun j => measurable_pi_apply j) i k p hip hkp
  have hab : Measurable fun q : E × E => a q.1 * b q.2 :=
    (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  have := hind.integral_comp_mul_comp (f := fun q : E × E => a q.1 * b q.2) (g := w)
    ((measurable_pi_apply i).prodMk (measurable_pi_apply k)).aemeasurable
    (measurable_pi_apply p).aemeasurable hab.aestronglyMeasurable hw.aestronglyMeasurable
  simp only [Pi.mul_def, Function.comp_def] at this
  rw [this, Z9_pi_comp G p hw]

end PiMoments

theorem Z9_amgm3 {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    p * q * r ≤ p ^ 3 + q ^ 3 + r ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hp hq) hr) (sq_nonneg (p - q)),
    mul_nonneg (add_nonneg (add_nonneg hp hq) hr) (sq_nonneg (q - r)),
    mul_nonneg (add_nonneg (add_nonneg hp hq) hr) (sq_nonneg (r - p)), mul_nonneg hp hq,
    mul_nonneg (mul_nonneg hp hq) hr]

section SumMoments

variable {d : ℕ}

theorem Z9_abs_pow_int {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F) (j : Fin d) (n : ℕ) :
    Integrable (fun x : Vec d => |x j| ^ n) F := by
  obtain ⟨_, _, φ, hφ, _⟩ := hA
  have := integrable_pow_of_mem_interior_integrableExpSet
    (ZEasy_zero_mem_interior hφ (Pi.single j 1)) n
  simp only [ZEasy_dot_single] at this
  refine this.abs.congr (Eventually.of_forall fun x => ?_)
  simp [abs_pow]

theorem Z9_coord_int {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F) (j : Fin d) :
    Integrable (fun x : Vec d => x j) F := by
  obtain ⟨_, _, φ, hφ, _⟩ := hA
  have := ZEasy_integrable_dot hφ (Pi.single j 1)
  simpa only [ZEasy_dot_single] using this

theorem Z9_mom3_of_classA {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F) : Mom3Finite F := by
  unfold Mom3Finite
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : (fun x : Vec 0 => ‖x‖ ^ 3) = fun _ => 0 := by
      funext x; rw [Subsingleton.elim x 0]; simp
    rw [this]; exact integrable_zero _ _ _
  · refine (integrable_finsetSum Finset.univ fun j _ => Z9_abs_pow_int hA j 3).mono'
      (continuous_norm.pow 3).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    obtain ⟨j, hj⟩ := ZEasy_exists_norm_eq hd x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hj]
    exact Finset.single_le_sum (f := fun j => |x j| ^ 3) (fun _ _ => by positivity)
      (Finset.mem_univ j)

variable {m : ℕ} (G : Fin m → Measure (Vec d)) [∀ i, IsProbabilityMeasure (G i)]

theorem Z9_int1 {τ : ℝ} (hA : ∀ i, ClassA d τ (G i)) (i : Fin m) (j : Fin d) :
    Integrable (fun z : Fin m → Vec d => z i j) (Measure.pi G) :=
  Z9_pi_integrable G i (f := fun x : Vec d => x j) (measurable_pi_apply j) (Z9_coord_int (hA i) j)

theorem Z9_int2 {τ : ℝ} (hA : ∀ i, ClassA d τ (G i)) (i k : Fin m) (j l : Fin d) :
    Integrable (fun z : Fin m → Vec d => z i j * z k l) (Measure.pi G) := by
  have h1 := Z9_pi_integrable G i (f := fun x : Vec d => |x j| ^ 2)
    ((measurable_pi_apply j).abs.pow_const 2) (Z9_abs_pow_int (hA i) j 2)
  have h2 := Z9_pi_integrable G k (f := fun x : Vec d => |x l| ^ 2)
    ((measurable_pi_apply l).abs.pow_const 2) (Z9_abs_pow_int (hA k) l 2)
  refine (h1.add h2).mono'
    (by fun_prop : Measurable fun z : Fin m → Vec d => z i j * z k l).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|z i j| - |z k l|), abs_nonneg (z i j), abs_nonneg (z k l)]

theorem Z9_int3 {τ : ℝ} (hA : ∀ i, ClassA d τ (G i)) (i k p : Fin m) (j l q : Fin d) :
    Integrable (fun z : Fin m → Vec d => z i j * z k l * z p q) (Measure.pi G) := by
  have h1 := Z9_pi_integrable G i (f := fun x : Vec d => |x j| ^ 3)
    ((measurable_pi_apply j).abs.pow_const 3) (Z9_abs_pow_int (hA i) j 3)
  have h2 := Z9_pi_integrable G k (f := fun x : Vec d => |x l| ^ 3)
    ((measurable_pi_apply l).abs.pow_const 3) (Z9_abs_pow_int (hA k) l 3)
  have h3 := Z9_pi_integrable G p (f := fun x : Vec d => |x q| ^ 3)
    ((measurable_pi_apply q).abs.pow_const 3) (Z9_abs_pow_int (hA p) q 3)
  refine ((h1.add h2).add h3).mono'
    (by fun_prop : Measurable fun z : Fin m → Vec d => z i j * z k l * z p q).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Pi.add_apply, Pi.add_apply]
  exact Z9_amgm3 (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

theorem Z9_E2 (hM : ∀ i, HasMeanZero (G i)) (hC : ∀ i, HasCovId (G i)) (i k : Fin m)
    (j l : Fin d) :
    ∫ z : Fin m → Vec d, z i j * z k l ∂(Measure.pi G) =
      if i = k then (if j = l then 1 else 0) else 0 := by
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl, Z9_pi_comp G i (f := fun x : Vec d => x j * x l)
      ((measurable_pi_apply j).mul (measurable_pi_apply l)), hC i j l]
  · rw [if_neg hik, Z9_pi_mul G hik (a := fun x : Vec d => x j) (b := fun x : Vec d => x l)
      (measurable_pi_apply j) (measurable_pi_apply l), hM i j, zero_mul]

theorem Z9_E3 (hM : ∀ i, HasMeanZero (G i))
    (h3 : ∀ i (j l q : Fin d), ∫ x, x j * x l * x q ∂(G i) = 0) (i k p : Fin m)
    (j l q : Fin d) :
    ∫ z : Fin m → Vec d, z i j * z k l * z p q ∂(Measure.pi G) = 0 := by
  have mj := measurable_pi_apply (X := fun _ : Fin d => ℝ) j
  have ml := measurable_pi_apply (X := fun _ : Fin d => ℝ) l
  have mq := measurable_pi_apply (X := fun _ : Fin d => ℝ) q
  by_cases hpi : p = i
  · by_cases hpk : p = k
    · subst hpi; subst hpk
      rw [Z9_pi_comp G p (f := fun x : Vec d => x j * x l * x q) ((mj.mul ml).mul mq), h3]
    · -- `k` is a singleton
      have e : (fun z : Fin m → Vec d => z i j * z k l * z p q) =
          fun z => z i j * z p q * z k l := by funext z; ring
      have hik : i ≠ k := by rw [← hpi]; exact hpk
      rw [e, Z9_pi_mul3 G hik hpk (a := fun x : Vec d => x j)
        (b := fun x : Vec d => x q) (w := fun x : Vec d => x l) mj mq ml, hM k l, mul_zero]
  · by_cases hpk : p = k
    · -- `i` is a singleton
      have e : (fun z : Fin m → Vec d => z i j * z k l * z p q) =
          fun z => z k l * z p q * z i j := by funext z; ring
      have hki : k ≠ i := by rw [← hpk]; exact hpi
      rw [e, Z9_pi_mul3 G hki hpi (a := fun x : Vec d => x l)
        (b := fun x : Vec d => x q) (w := fun x : Vec d => x j) ml mq mj, hM i j, mul_zero]
    · rw [Z9_pi_mul3 G (Ne.symm hpi) (Ne.symm hpk) (a := fun x : Vec d => x j)
        (b := fun x : Vec d => x l) (w := fun x : Vec d => x q) mj ml mq, hM p q, mul_zero]

theorem Z9_measurable_S (c : ℝ) : Measurable fun z : Fin m → Vec d => c • ∑ i, z i := by
  fun_prop

theorem Z9_S_apply (c : ℝ) (z : Fin m → Vec d) (j : Fin d) :
    (c • ∑ i, z i) j = c * ∑ i, z i j := by
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

theorem Z9_S_mean {τ : ℝ} (hA : ∀ i, ClassA d τ (G i)) (hM : ∀ i, HasMeanZero (G i)) (c : ℝ) :
    HasMeanZero ((Measure.pi G).map fun z => c • ∑ i, z i) := by
  intro j
  have e : ∀ z : Fin m → Vec d, (c • ∑ i, z i) j = c * ∑ i, z i j := fun z => Z9_S_apply c z j
  rw [integral_map (Z9_measurable_S c).aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => Z9_int1 G hA i j]
  have hc1 : ∀ i, ∫ z : Fin m → Vec d, z i j ∂(Measure.pi G) = 0 := fun i => by
    rw [Z9_pi_comp G i (f := fun x : Vec d => x j) (measurable_pi_apply j), hM i j]
  simp [hc1]

theorem Z9_S_cov {τ : ℝ} (hA : ∀ i, ClassA d τ (G i)) (hM : ∀ i, HasMeanZero (G i))
    (hC : ∀ i, HasCovId (G i)) {c : ℝ} (hc : (m : ℝ) * c ^ 2 = 1) :
    HasCovId ((Measure.pi G).map fun z => c • ∑ i, z i) := by
  intro j l
  rw [integral_map (Z9_measurable_S c).aemeasurable
    (by fun_prop : Measurable fun x : Vec d => x j * x l).aestronglyMeasurable]
  have e : ∀ z : Fin m → Vec d, (c • ∑ i, z i) j * (c • ∑ i, z i) l =
      ∑ i, ∑ k, c ^ 2 * (z i j * z k l) := by
    intro z
    rw [Z9_S_apply, Z9_S_apply, mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    (Z9_int2 G hA i k j l).const_mul _]
  simp_rw [integral_finsetSum _ fun k _ => (Z9_int2 G hA _ k j l).const_mul _, integral_const_mul,
    Z9_E2 G hM hC]
  have hsum : ∀ i : Fin m, ∑ k, c ^ 2 * (if i = k then (if j = l then (1 : ℝ) else 0) else 0) =
      c ^ 2 * (if j = l then 1 else 0) := by
    intro i
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [if_neg (Ne.symm hk), mul_zero])
      (by simp), if_pos rfl]
  simp only [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, hc,
    one_mul]

theorem Z9_S_third {τ : ℝ} (hA : ∀ i, ClassA d τ (G i)) (hM : ∀ i, HasMeanZero (G i))
    (h3 : ∀ i (j l q : Fin d), ∫ x, x j * x l * x q ∂(G i) = 0) (c : ℝ) (j l q : Fin d) :
    ∫ x, x j * x l * x q ∂((Measure.pi G).map fun z => c • ∑ i, z i) = 0 := by
  rw [integral_map (Z9_measurable_S c).aemeasurable
    (by fun_prop : Measurable fun x : Vec d => x j * x l * x q).aestronglyMeasurable]
  have e : ∀ z : Fin m → Vec d, (c • ∑ i, z i) j * (c • ∑ i, z i) l * (c • ∑ i, z i) q =
      ∑ i, ∑ k, ∑ p, c ^ 3 * (z i j * z k l * z p q) := by
    intro z
    rw [Z9_S_apply, Z9_S_apply, Z9_S_apply]
    have : ∀ A B C : ℝ, (c * A) * (c * B) * (c * C) = c ^ 3 * (A * B * C) := fun A B C => by ring
    rw [this, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun p _ => (Z9_int3 G hA i k p j l q).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun p _ =>
    (Z9_int3 G hA i k p j l q).const_mul _]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_finsetSum _ fun p _ => (Z9_int3 G hA i k p j l q).const_mul _]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [integral_const_mul, Z9_E3 G hM h3, mul_zero]

theorem Z9_S_classA {τ : ℝ} (hτ : 0 ≤ τ) (hA : ∀ i, ClassA d τ (G i)) (c : ℝ) :
    ClassA d (|c| * τ) ((Measure.pi G).map fun z => c • ∑ i, z i) := by
  have h1 := ClassA_sumLaw hτ m G hA
  have h2 := (lemma_2_5 d τ (sumLaw G) h1).2.1 c
  have e : (Measure.pi G).map (fun z => c • ∑ i, z i) = (sumLaw G).map fun x => c • x := by
    rw [sumLaw, Measure.map_map (measurable_const_smul c)
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)]
    rfl
  rw [e]; exact h2

end SumMoments

/-! ## The standard Gaussian law -/

section Gauss

variable {d : ℕ}

instance Z9_stdGauss_prob : IsProbabilityMeasure (stdGauss d) := by
  unfold stdGauss; infer_instance

theorem Z9_gauss_sum {m : ℕ} (c : ℝ) (hc : (m : ℝ) * c ^ 2 = 1) :
    (Measure.pi (fun _ : Fin m => stdGauss d)).map (fun z => c • ∑ i, z i) = stdGauss d := by
  have hS := Z9_measurable_S (d := d) (m := m) c
  refine ClassA_ext_charFunV _ _ fun t => ?_
  set w : Fin d → ℂ := fun j => Complex.I * (t j : ℂ)
  show cLaplace _ w = cLaplace _ w
  rw [(ClassA_stdGauss_cLaplace d w).2]
  unfold cLaplace
  rw [integral_map hS.aemeasurable (ClassA_cexp_cont w).aestronglyMeasurable]
  have e : ∀ z : Fin m → Vec d, Complex.exp (∑ j, w j * (((c • ∑ i, z i) j : ℝ) : ℂ)) =
      ∏ i, Complex.exp (∑ j, ((c : ℂ) * w j) * ((z i j : ℝ) : ℂ)) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    simp only [Z9_S_apply, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_fintype_prod_eq_pow (fun x : Vec d =>
      Complex.exp (∑ j, ((c : ℂ) * w j) * ((x j : ℝ) : ℂ)))]
  have h1 := (ClassA_stdGauss_cLaplace d (fun j => (c : ℂ) * w j)).2
  unfold cLaplace at h1
  rw [h1, Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  unfold ClassA_phi0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc' : (m : ℂ) * (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
  linear_combination (w j * w j / 2) * hc'

theorem Z9_gauss_mean : HasMeanZero (stdGauss d) := by
  intro j
  unfold stdGauss
  have := Z9_pi_comp (fun _ : Fin d => gaussianReal 0 1) j (f := fun x : ℝ => x) measurable_id
  rw [this]
  exact integral_id_gaussianReal

theorem Z9_gauss_cov : HasCovId (stdGauss d) := by
  intro i j
  unfold stdGauss
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Z9_pi_comp _ i (f := fun x : ℝ => x * x) (by fun_prop)]
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at hv
    simp only [id, integral_id_gaussianReal] at hv
    have : ∫ x, x * x ∂(gaussianReal 0 1) = ∫ x, (fun x : ℝ => x) x ^ 2 ∂(gaussianReal 0 1) := by
      congr 1; funext x; ring
    rw [this]
    have hv' : ((1 : NNReal) : ℝ) = ∫ x, (fun x : ℝ => x) x ^ 2 ∂(gaussianReal 0 1) - 0 ^ 2 := by
      simpa [Pi.pow_def] using hv
    simpa using hv'.symm
  · have := Z9_pi_mul (fun _ : Fin d => gaussianReal 0 1) hij (a := fun x : ℝ => x)
      (b := fun x : ℝ => x) measurable_id measurable_id
    rw [if_neg hij, this, integral_id_gaussianReal, zero_mul]

theorem Z9_gauss_std {τ : ℝ} (hτ : 0 ≤ τ) : StdSummand d τ (stdGauss d) :=
  ⟨classA_mono d 0 τ _ hτ (ClassA_stdGauss d), Z9_gauss_mean, Z9_gauss_cov⟩

theorem Z9_gauss_symm : (stdGauss d).map (fun x => -x) = stdGauss d := by
  unfold stdGauss
  have : (fun x : Vec d => -x) = fun x j => (fun y : ℝ => -y) (x j) := rfl
  rw [this, Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  congr 1; funext j
  rw [gaussianReal_map_neg, neg_zero]

theorem Z9_gauss_third (j l q : Fin d) : ∫ x, x j * x l * x q ∂(stdGauss d) = 0 :=
  remark_1_7 d (stdGauss d) inferInstance (Z9_mom3_of_classA (ClassA_stdGauss d)) Z9_gauss_symm
    j l q

end Gauss

/-! ## Normalised block sums -/

section BlockLaws

variable {d : ℕ}

theorem Z9_covQuad_std {τ : ℝ} {F : Measure (Vec d)} (hF : StdSummand d τ F) (v : Vec d) :
    covQuad F v = enorm2 v ^ 2 := by
  obtain ⟨hA, hm, hc⟩ := hF
  obtain ⟨_, hP, φ, hL, _⟩ := id hA
  unfold covQuad
  rw [ClassA_mean_dot_zero hL hm v]
  have hsq : enorm2 v ^ 2 = ∑ i, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [hsq]
  have e : (fun x : Vec d => (dot v x - 0) ^ 2) =
      fun x => ∑ i, ∑ j, v i * v j * (x i * x j) := by
    funext x
    rw [sub_zero, sq, dot, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ i j, Integrable (fun x : Vec d => x i * x j) F := by
    intro i j
    have := Z9_int2 (fun _ : Fin 1 => F) (fun _ => hA) 0 0 i j
    have h2 := Z9_pi_comp (fun _ : Fin 1 => F) 0 (f := fun x : Vec d => x i * x j) (by fun_prop)
    exact ((measurePreserving_eval (fun _ : Fin 1 => F) 0).integrable_comp
      (by fun_prop : Measurable fun x : Vec d => x i * x j).aestronglyMeasurable).1 this
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  simp_rw [integral_const_mul, hc i]
  simp [sq]

theorem Z9_lamMax_std {m : ℕ} (hd : 1 ≤ d) {τ : ℝ} (G : Fin m → Measure (Vec d))
    (hG : ∀ i, StdSummand d τ (G i)) : lamMax d (fun v => ∑ i, covQuad (G i) v) = m := by
  unfold lamMax
  have : (fun v => ∑ i, covQuad (G i) v) '' {v : Vec d | enorm2 v = 1} = {(m : ℝ)} := by
    ext y
    simp only [mem_image, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp [Z9_covQuad_std (hG _), hv]
    · rintro rfl
      have h1 : enorm2 (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) : Vec d) = 1 := by
        simpa using ZEasy_enorm2_single (d := d) (1 : ℝ) ⟨0, hd⟩
      refine ⟨Pi.single (⟨0, hd⟩ : Fin d) 1, h1, ?_⟩
      simp [Z9_covQuad_std (hG _), h1]
  rw [this, csSup_singleton]

theorem Z9_c_pos (M : ℕ) : 0 < (2 : ℝ) ^ (-((M : ℝ) / 2)) := Real.rpow_pos_of_pos two_pos _

theorem Z9_c_sq (M : ℕ) : ((2 : ℝ) ^ (-((M : ℝ) / 2))) ^ 2 * 2 ^ M = 1 := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast 2 M,
    ← Real.rpow_add two_pos]
  norm_num

theorem Z9_blockLaw_eq {N M : ℕ} (h : N - M + M = N) (F : Fin (2 ^ N) → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)] (c : ℝ) (k : Fin (2 ^ (N - M))) :
    (Measure.pi F).map (fun x => c • blockSum (ext0 x) M k) =
      (Measure.pi fun i : Fin (2 ^ M) => F (ZQ_e (N - M) M N h (k, i))).map
        (fun z => c • ∑ i, z i) := by
  have e : (fun x : Fin (2 ^ N) → Vec d => c • blockSum (ext0 x) M k) =
      (fun z : Fin (2 ^ M) → Vec d => c • ∑ i, z i) ∘
        (fun x i => x (ZQ_e (N - M) M N h (k, i))) := by
    funext x; simp only [Function.comp_apply]; rw [Z9_blockSum_eq h x k]
  rw [e, ← Measure.map_map (Z9_measurable_S c) (Z9_measurable_blk1 h k), Z9_blk_marg h F k]

theorem Z9_blockLaw_std {N M : ℕ} (h : N - M + M = N) (F : Fin (2 ^ N) → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)] {τ : ℝ} (hτ : 0 ≤ τ) (hF : ∀ k, StdSummand d τ (F k))
    (k : Fin (2 ^ (N - M))) :
    ClassA d ((2 : ℝ) ^ (-((M : ℝ) / 2)) * τ)
        ((Measure.pi F).map (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M k)) ∧
      HasMeanZero ((Measure.pi F).map
        (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M k)) ∧
      HasCovId ((Measure.pi F).map
        (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M k)) := by
  rw [Z9_blockLaw_eq h F]
  set G := fun i : Fin (2 ^ M) => F (ZQ_e (N - M) M N h (k, i))
  have hA : ∀ i, ClassA d τ (G i) := fun i => (hF _).1
  have hc : ((2 ^ M : ℕ) : ℝ) * ((2 : ℝ) ^ (-((M : ℝ) / 2))) ^ 2 = 1 := by
    rw [mul_comm]; push_cast; exact Z9_c_sq M
  refine ⟨?_, Z9_S_mean G hA (fun i => (hF _).2.1) _,
    Z9_S_cov G hA (fun i => (hF _).2.1) (fun i => (hF _).2.2) hc⟩
  have := Z9_S_classA G hτ hA ((2 : ℝ) ^ (-((M : ℝ) / 2)))
  rwa [abs_of_pos (Z9_c_pos M)] at this

theorem Z9_blocks_law {N M : ℕ} (h : N - M + M = N) (F : Fin (2 ^ N) → Measure (Vec d))
    [∀ i, IsProbabilityMeasure (F i)] (c : ℝ) :
    (Measure.pi F).map (Z9_B N M c) =
      Measure.pi (fun k : Fin (2 ^ (N - M)) =>
        (Measure.pi F).map (fun x => c • blockSum (ext0 x) M k)) := by
  refine ZQ_BI (μ := F) h (fun (k : Fin (2 ^ (N - M))) (x : Fin (2 ^ N) → Vec d) =>
    c • blockSum (ext0 x) M k) (fun k => (ZQ_measurable_blockSum M k).const_smul c) ?_
  intro k y y' hy
  rw [Z9_blockSum_eq h y k, Z9_blockSum_eq h y' k]
  simp only [hy]

theorem Z9_gauss_blocks {N M : ℕ} (h : N - M + M = N) :
    (Measure.pi (fun _ : Fin (2 ^ N) => stdGauss d)).map (Z9_B N M ((2 : ℝ) ^ (-((M : ℝ) / 2)))) =
      Measure.pi (fun _ : Fin (2 ^ (N - M)) => stdGauss d) := by
  rw [Z9_blocks_law h]
  congr 1; funext k
  rw [Z9_blockLaw_eq h]
  refine Z9_gauss_sum _ ?_
  rw [mul_comm]; push_cast; exact Z9_c_sq M

end BlockLaws

/-! ## Theorem 9.1 from Theorem 1.5 -/

section Thm91

variable {d : ℕ}

theorem Z9_meas_exp_Delta {n : ℕ} (b : ℝ) :
    Measurable fun p : (Fin n → Vec d) × (Fin n → Vec d) =>
      ENNReal.ofReal (Real.exp (b * Delta p.1 p.2)) :=
  ((Z9_measurable_Delta.const_mul b).exp).ennreal_ofReal

theorem Z9_meas_exp_Delta0 {n : ℕ} (b : ℝ) :
    Measurable fun x : Fin n → Vec d => ENNReal.ofReal (Real.exp (b * Delta x 0)) :=
  ((Z9_measurable_Delta0.const_mul b).exp).ennreal_ofReal

theorem Z9_measurable_Delta' {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → (Fin n → Vec d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => Delta (f a) (g a) := by
  have e : (fun a => Delta (f a) (g a)) =
      (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty
        (fun k a => ‖partialSumFin (f a) k - partialSumFin (g a) k‖) := by
    funext a; rw [Finset.sup'_apply]; rfl
  rw [e]
  refine Finset.measurable_sup' (α := ℝ) _ fun k _ => ?_
  exact (((Z9_measurable_psf k).comp hf).sub ((Z9_measurable_psf k).comp hg)).norm

theorem Z9_meas_B1' (N M : ℕ) (c : ℝ) :
    Measurable fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) => Z9_B N M c q.1 :=
  (Z9_measurable_B N M c).comp measurable_fst

theorem Z9_meas_B2' (N M : ℕ) (c : ℝ) :
    Measurable fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) => Z9_B N M c q.2 :=
  (Z9_measurable_B N M c).comp measurable_snd

theorem Z9_meas_Bpair (N M : ℕ) (c : ℝ) :
    Measurable fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
      (Z9_B N M c q.1, Z9_B N M c q.2) :=
  (Z9_meas_B1' N M c).prodMk (Z9_meas_B2' N M c)

theorem Z9_meas_A (N M : ℕ) (c b : ℝ) :
    Measurable fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
      ENNReal.ofReal (Real.exp (b * Delta (Z9_B N M c q.1) (Z9_B N M c q.2))) :=
  ((Z9_measurable_Delta' (Z9_meas_B1' N M c) (Z9_meas_B2' N M c)).const_mul b).exp.ennreal_ofReal

theorem Z9_meas_blkexp {N M : ℕ} (h : N - M + M = N) (k : Fin (2 ^ (N - M))) (b : ℝ) :
    Measurable fun x : Fin (2 ^ N) → Vec d =>
      ENNReal.ofReal (Real.exp (b * Delta (fun i : Fin (2 ^ M) => x (ZQ_e (N - M) M N h (k, i))) 0)) :=
  ((Z9_measurable_Delta' (Z9_measurable_blk1 h k) measurable_const).const_mul b).exp.ennreal_ofReal

theorem Z9_meas_B1 {N M : ℕ} (h : N - M + M = N) (k : Fin (2 ^ (N - M))) (b : ℝ) :
    Measurable fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
      ENNReal.ofReal (Real.exp (b * Delta (fun i : Fin (2 ^ M) => q.1 (ZQ_e (N - M) M N h (k, i))) 0)) :=
  ((Z9_measurable_Delta' ((Z9_measurable_blk1 h k).comp measurable_fst) measurable_const).const_mul
    b).exp.ennreal_ofReal

theorem Z9_meas_B2 {N M : ℕ} (h : N - M + M = N) (k : Fin (2 ^ (N - M))) (b : ℝ) :
    Measurable fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
      ENNReal.ofReal (Real.exp (b * Delta (fun i : Fin (2 ^ M) => q.2 (ZQ_e (N - M) M N h (k, i))) 0)) :=
  ((Z9_measurable_Delta' ((Z9_measurable_blk1 h k).comp measurable_snd) measurable_const).const_mul
    b).exp.ennreal_ofReal

/-- the block-oscillation estimate (9.12): `E e^{b Δ_block} ≤ 3 d e`. -/
theorem Z9_block_osc {N M : ℕ} (h : N - M + M = N) (hd : 1 ≤ d)
    (F : Fin (2 ^ N) → Measure (Vec d)) [∀ i, IsProbabilityMeasure (F i)] {τ : ℝ} (hτ : 0 < τ)
    (hF : ∀ k, StdSummand d τ (F k)) (k : Fin (2 ^ (N - M))) {b : ℝ} (hb : 0 ≤ b)
    (hbτ : b * τ < 1 / 2) (hbM : 4 * b ^ 2 * 2 ^ M ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (b *
        Delta (fun i : Fin (2 ^ M) => x (ZQ_e (N - M) M N h (k, i))) 0)) ∂(Measure.pi F) ≤
      ENNReal.ofReal (3 * d * Real.exp 1) := by
  set G := fun i : Fin (2 ^ M) => F (ZQ_e (N - M) M N h (k, i))
  have hmeas := Z9_measurable_blk1 (V := Vec d) h k
  have hl := lintegral_map (μ := Measure.pi F) (Z9_meas_exp_Delta0 (d := d) (n := 2 ^ M) b) hmeas
  rw [Z9_blk_marg h F k] at hl
  rw [← hl]
  have h211 := lemma_2_11 d (2 ^ M) τ G hd hτ (fun i => (hF _).1) (fun i => (hF _).2.1)
  obtain ⟨-, h2, -⟩ := h211
  refine (h2 b hb hbτ).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Z9_lamMax_std hd G (fun i => hF _)]
  have h3d : (0 : ℝ) ≤ 3 * d := by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h3d
  push_cast; linarith

theorem Z9_Lg_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Lg x ≤ Lg y :=
  max_le_max le_rfl (Real.log_le_log hx hxy)

theorem Z9_one_le_Lg (x : ℝ) : 1 ≤ Lg x := le_max_left _ _

theorem Z9_pow_le_exp_Lg (t : ℕ) : (2 : ℝ) ^ t ≤ Real.exp (Lg ((2 : ℝ) ^ t)) := by
  calc (2 : ℝ) ^ t = Real.exp (Real.log ((2 : ℝ) ^ t)) := (Real.exp_log (by positivity)).symm
    _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)

theorem Z9_3de (hd : 1 ≤ (d : ℝ)) : 3 * d * Real.exp 1 ≤ Real.exp (3 * d) := by
  have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h2 : (d : ℝ) ≤ Real.exp (d - 1) := by linarith [Real.add_one_le_exp ((d : ℝ) - 1)]
  calc 3 * d * Real.exp 1 ≤ Real.exp 2 * Real.exp (d - 1) * Real.exp 1 := by gcongr
    _ = Real.exp (d + 2) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (3 * d) := Real.exp_le_exp.2 (by linarith)

/-- `P = (λ d^{3/2} τ₃)^{3/2+α} ≥ d`. -/
theorem Z9_P_ge {lam τ₃ α : ℝ} (hd : 1 ≤ (d : ℝ)) (hlam : 1 ≤ lam) (hτ₃ : 1 ≤ τ₃) (hα : 0 < α) :
    (d : ℝ) ≤ (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃) ^ ((3 : ℝ) / 2 + α) := by
  have hd32 : (d : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
    have := Real.rpow_le_rpow_of_exponent_le hd (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    rwa [Real.rpow_one] at this
  have hX : (d : ℝ) ≤ lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃ := by
    have h0 : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    nlinarith [mul_le_mul hlam hτ₃ zero_le_one (by linarith : (0:ℝ) ≤ lam)]
  have hX1 : 1 ≤ lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃ := hd.trans hX
  calc (d : ℝ) ≤ lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃ := hX
    _ = (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)

set_option maxHeartbeats 1000000 in
/-- **Theorem 9.1 from Theorem 1.5** (with the Berkes–Philipp gluing lemma). -/
theorem thm_9_1_of_thm_1_5 (h15 : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (d n : ℕ) (τ lam : ℝ) (F E : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ → 1 ≤ lam →
        (∀ k, StdSummand d τ (F k)) →
        (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k) ∧ ∀ᵐ x ∂(E k), ‖x‖ ≤ lam) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal
              (Real.exp (c₃ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ ^ 2))) ∂μ ≤
            ENNReal.ofReal (Real.exp
              (c₄ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ ((3 : ℝ) / 2 + α) * Lg n)))) : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₇ c₈ : ℝ, 0 < c₇ ∧ 0 < c₈ ∧
      ∀ (d N M : ℕ) (τ₁ τ₂ τ₃ lam : ℝ) (F : Fin (2 ^ N) → Measure (Vec d))
        (E : ℕ → Measure (Vec d)),
        1 ≤ d → 1 ≤ τ₂ → τ₂ ≤ τ₁ → τ₂ ≤ τ₃ → 1 ≤ lam →
        (∀ k, StdSummand d τ₁ (F k)) →
        τ₁ ^ 2 / τ₂ ^ 2 ≤ 2 ^ N → M ≤ N → τ₁ ^ 2 ≤ 2 ^ M * τ₂ ^ 2 → 2 ^ M * τ₂ ^ 2 < 2 * τ₁ ^ 2 →
        (∀ m, m < 2 ^ (N - M) →
          ClassA d τ₃ (E m) ∧ (∀ᵐ x ∂(E m), ‖x‖ ≤ lam) ∧
          SameMom123 ((Measure.pi F).map
            (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M m)) (E m)) →
        ∃ μ : Measure ((Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp
              (c₇ * τ₂ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ₁ * τ₃ ^ 2))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₈ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃) ^ ((3 : ℝ) / 2 + α) *
              Lg (2 ^ N * τ₂ ^ 2 / τ₁ ^ 2)))) := by
  intro h214 h215 α hα
  obtain ⟨c₃, c₄, hc₃, hc₄, H⟩ := h15 h214 h215 α hα
  set c₇ := min (c₃ / 5) (1 / 9) with hc₇
  have hc₇0 : 0 < c₇ := by positivity
  have hc₇a : c₇ ≤ c₃ / 5 := min_le_left _ _
  have hc₇b : c₇ ≤ 1 / 9 := min_le_right _ _
  refine ⟨c₇, max c₄ 4, hc₇0, by positivity, ?_⟩
  intro d N M τ₁ τ₂ τ₃ lam F E hd hτ₂ h12 h23 hlam hF hN hMN hM1 hM2 hE
  haveI : ∀ k, IsProbabilityMeasure (F k) := fun k => (hF k).1.2.1
  have h : N - M + M = N := Nat.sub_add_cancel hMN
  set t := N - M with ht
  set c : ℝ := (2 : ℝ) ^ (-((M : ℝ) / 2)) with hcdef
  have hc0 : 0 < c := Z9_c_pos M
  have hcsq : c ^ 2 * 2 ^ M = 1 := Z9_c_sq M
  have hτ₁ : 1 ≤ τ₁ := hτ₂.trans h12
  have hτ₃ : 1 ≤ τ₃ := hτ₂.trans h23
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2M : (0 : ℝ) < 2 ^ M := by positivity
  -- block laws
  set F' : Fin (2 ^ t) → Measure (Vec d) :=
    fun k => (Measure.pi F).map (fun x => c • blockSum (ext0 x) M k) with hF'
  have hcτ : c * τ₁ ≤ τ₃ := by
    have h1 : (c * τ₁) ^ 2 ≤ τ₂ ^ 2 := by
      have : (c * τ₁) ^ 2 * 2 ^ M = τ₁ ^ 2 := by rw [mul_pow, mul_right_comm, hcsq, one_mul]
      nlinarith
    have h2 : c * τ₁ ≤ τ₂ :=
      (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h1
    linarith
  have hF'std : ∀ k, StdSummand d τ₃ (F' k) := by
    intro k
    obtain ⟨hA, hm, hcv⟩ := Z9_blockLaw_std h F (by linarith : (0 : ℝ) ≤ τ₁) hF k
    exact ⟨classA_mono d _ τ₃ _ hcτ hA, hm, hcv⟩
  have hE' : ∀ k : Fin (2 ^ t), ClassA d τ₃ (E k) ∧ SameMom123 (F' k) (E k) ∧
      ∀ᵐ x ∂(E k), ‖x‖ ≤ lam := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hE k k.2
    exact ⟨h1, h3, h2⟩
  obtain ⟨ν, hνP, hν1, hν2, hνb⟩ := H d (2 ^ t) τ₃ lam F' (fun k => E k) hd hτ₃ hlam hF'std hE'
  -- gluing
  have hB := Z9_measurable_B (d := d) N M c
  have hg1 : ν.map Prod.fst = (Measure.pi F).map (Z9_B N M c) := by
    rw [hν1, Z9_blocks_law h F c]
  have hg2 : ν.map Prod.snd = (Measure.pi fun _ : Fin (2 ^ N) => stdGauss d).map (Z9_B N M c) := by
    rw [hν2, Z9_gauss_blocks h]
  obtain ⟨μ, hμP, hμ1, hμ2, hμB⟩ := Z9_glue (Measure.pi F)
    (Measure.pi fun _ : Fin (2 ^ N) => stdGauss d) hB hB ν hg1 hg2
  refine ⟨μ, hμP, hμ1, hμ2, ?_⟩
  -- constants
  set K := lam * (d : ℝ) ^ 3 * τ₃ ^ 2 with hK
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd'
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ τ₃ ^ 2 := one_le_pow₀ hτ₃
    have := mul_le_mul hlam hd3 zero_le_one (by linarith)
    nlinarith
  have hK0 : 0 < K := by linarith
  have hτ₂K : τ₂ ≤ K := by
    have : τ₃ ≤ τ₃ ^ 2 := by nlinarith
    have : τ₃ ^ 2 ≤ K := by
      have := mul_le_mul hlam hd3 zero_le_one (by linarith)
      nlinarith
    linarith
  set a := c₇ * τ₂ / (K * τ₁) with ha
  have ha0 : 0 ≤ a := by positivity
  have hcinv : (c⁻¹) ^ 2 = 2 ^ M := by
    rw [inv_pow]; field_simp; linarith
  have hτ₂c : τ₂ * c⁻¹ ≤ 3 / 2 * τ₁ := by
    have hsq : (τ₂ * c⁻¹) ^ 2 < 2 * τ₁ ^ 2 := by rw [mul_pow, hcinv]; linarith
    have hpos : 0 ≤ τ₂ * c⁻¹ := by positivity
    nlinarith
  have hτ₁0 : 0 < τ₁ := by linarith
  have F2 : 3 * a * c⁻¹ ≤ c₃ / K := by
    have e : 3 * a * c⁻¹ = 3 * c₇ * (τ₂ * c⁻¹) / (K * τ₁) := by rw [ha]; ring
    rw [e, div_le_div_iff₀ (by positivity) hK0]
    have i1 := mul_le_mul_of_nonneg_left hτ₂c (by positivity : 0 ≤ 3 * c₇ * K)
    have i2 := mul_le_mul_of_nonneg_right hc₇a (by positivity : 0 ≤ τ₁ * K)
    have i3 : 0 ≤ c₃ * τ₁ * K := by positivity
    nlinarith
  have F3 : 3 * a * τ₁ < 1 / 2 := by
    have e : 3 * a * τ₁ = 3 * c₇ * (τ₂ / K) := by
      rw [ha, mul_assoc, div_mul_eq_mul_div, mul_div_mul_right _ _ hτ₁0.ne']; ring
    have : τ₂ / K ≤ 1 := (div_le_one hK0).2 hτ₂K
    rw [e]; nlinarith
  have F4 : 4 * (3 * a) ^ 2 * 2 ^ M ≤ 1 := by
    have e : 4 * (3 * a) ^ 2 * 2 ^ M = 36 * c₇ ^ 2 * (τ₂ ^ 2 * 2 ^ M) / (K ^ 2 * τ₁ ^ 2) := by
      rw [ha]; ring
    rw [e, div_le_one (by positivity)]
    have hX : τ₂ ^ 2 * 2 ^ M ≤ 2 * τ₁ ^ 2 := by linarith
    have hK2 : τ₁ ^ 2 ≤ K ^ 2 * τ₁ ^ 2 := by
      have : 1 ≤ K ^ 2 := one_le_pow₀ hK1
      nlinarith [sq_nonneg τ₁]
    have hc2 : c₇ ^ 2 ≤ 1 / 81 := by nlinarith
    have := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 36 * c₇ ^ 2)
    nlinarith [sq_nonneg τ₁]
  -- the bound
  set P := (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃) ^ ((3 : ℝ) / 2 + α) with hP
  set L := Lg (2 ^ N * τ₂ ^ 2 / τ₁ ^ 2) with hL
  set R := Real.exp (max c₄ 4 * P * L) with hR
  have hPd : (d : ℝ) ≤ P := Z9_P_ge hd' hlam hτ₃ hα
  have hP1 : 1 ≤ P := hd'.trans hPd
  have hL1 : 1 ≤ L := Z9_one_le_Lg _
  have hLt : Lg ((2 : ℝ) ^ t) ≤ L := by
    refine Z9_Lg_mono (by positivity) ?_
    rw [le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ N = 2 ^ t * 2 ^ M := by rw [← pow_add, h]
    rw [this]
    have := mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 2 ^ t)
    linarith
  have hBlk : (2 ^ t : ℕ) * (3 * d * Real.exp 1) ≤ R := by
    push_cast
    have h1 := Z9_pow_le_exp_Lg t
    have h2 := Z9_3de hd'
    calc (2 : ℝ) ^ t * (3 * d * Real.exp 1) ≤ Real.exp L * Real.exp (3 * d) := by
          gcongr
          exact h1.trans (Real.exp_le_exp.2 hLt)
      _ = Real.exp (L + 3 * d) := (Real.exp_add _ _).symm
      _ ≤ R := by
          rw [hR]; refine Real.exp_le_exp.2 ?_
          have : 4 * P * L ≤ max c₄ 4 * P * L := by
            gcongr; exact le_max_right _ _
          nlinarith
  have hpt : ∀ q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d),
      ENNReal.ofReal (Real.exp (c₇ * τ₂ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ₁ * τ₃ ^ 2))) ≤
      ENNReal.ofReal (1 / 3) *
        (ENNReal.ofReal (Real.exp ((3 * a * c⁻¹) * Delta (Z9_B N M c q.1) (Z9_B N M c q.2))) +
        (∑ k : Fin (2 ^ t), ENNReal.ofReal (Real.exp ((3 * a) *
            Delta (fun i : Fin (2 ^ M) => q.1 (ZQ_e t M N h (k, i))) 0)) +
         ∑ k : Fin (2 ^ t), ENNReal.ofReal (Real.exp ((3 * a) *
            Delta (fun i : Fin (2 ^ M) => q.2 (ZQ_e t M N h (k, i))) 0)))) := by
    intro q
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hsplit := Z9_Delta_split h hc0 q.1 q.2
    have e1 : c₇ * τ₂ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ₁ * τ₃ ^ 2) =
        a * Delta q.1 q.2 := by rw [ha, hK]; ring
    rw [e1]
    have hW1 : Real.exp (3 * a * Z9_W h q.1) ≤ ∑ k : Fin (2 ^ t), Real.exp ((3 * a) *
        Delta (fun i : Fin (2 ^ M) => q.1 (ZQ_e t M N h (k, i))) 0) :=
      Z9_exp_sup_le (fun k : Fin (2 ^ t) =>
        Delta (fun i : Fin (2 ^ M) => q.1 (ZQ_e t M N h (k, i))) 0) (3 * a)
    have hW2 : Real.exp (3 * a * Z9_W h q.2) ≤ ∑ k : Fin (2 ^ t), Real.exp ((3 * a) *
        Delta (fun i : Fin (2 ^ M) => q.2 (ZQ_e t M N h (k, i))) 0) :=
      Z9_exp_sup_le (fun k : Fin (2 ^ t) =>
        Delta (fun i : Fin (2 ^ M) => q.2 (ZQ_e t M N h (k, i))) 0) (3 * a)
    have h3 := Z9_exp3 (a * c⁻¹ * Delta (Z9_B N M c q.1) (Z9_B N M c q.2)) (a * Z9_W h q.1)
      (a * Z9_W h q.2)
    have e2 : 3 * (a * c⁻¹ * Delta (Z9_B N M c q.1) (Z9_B N M c q.2)) =
        3 * a * c⁻¹ * Delta (Z9_B N M c q.1) (Z9_B N M c q.2) := by ring
    have e3 : 3 * (a * Z9_W h q.1) = 3 * a * Z9_W h q.1 := by ring
    have e4 : 3 * (a * Z9_W h q.2) = 3 * a * Z9_W h q.2 := by ring
    rw [e2, e3, e4] at h3
    have h0 : Real.exp (a * Delta q.1 q.2) ≤ Real.exp (a * c⁻¹ *
        Delta (Z9_B N M c q.1) (Z9_B N M c q.2) + a * Z9_W h q.1 + a * Z9_W h q.2) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hsplit ha0
      linarith
    linarith
  have hBp := Z9_meas_Bpair (d := d) N M c
  have hmA := Z9_meas_A (d := d) N M c (3 * a * c⁻¹)
  have hmB1 := fun k => Z9_meas_B1 (d := d) h k (3 * a)
  have hmB2 := fun k => Z9_meas_B2 (d := d) h k (3 * a)
  have hS1 := Finset.measurable_sum (Finset.univ : Finset (Fin (2 ^ t))) fun k _ => hmB1 k
  have hS2 := Finset.measurable_sum (Finset.univ : Finset (Fin (2 ^ t))) fun k _ => hmB2 k
  -- the three integrals
  have I0 : ∫⁻ q, ENNReal.ofReal (Real.exp ((3 * a * c⁻¹) *
      Delta (Z9_B N M c q.1) (Z9_B N M c q.2))) ∂μ ≤ ENNReal.ofReal R := by
    have hl := lintegral_map (μ := μ) (Z9_meas_exp_Delta (d := d) (n := 2 ^ t) (3 * a * c⁻¹)) hBp
    rw [hμB] at hl
    rw [← hl]
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
      ((hνb).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    · have e : c₃ * Delta p.1 p.2 / (lam * (d : ℝ) ^ 3 * τ₃ ^ 2) = c₃ / K * Delta p.1 p.2 := by
        rw [hK]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right F2 (Z9_Delta_nonneg _ _)
    · have hc : (((2 ^ t : ℕ) : ℝ)) = (2 : ℝ) ^ t := by push_cast; ring
      rw [hc]
      have : c₄ * P ≤ max c₄ 4 * P := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      calc c₄ * P * Lg ((2 : ℝ) ^ t) ≤ max c₄ 4 * P * Lg ((2 : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_right this (by linarith [Z9_one_le_Lg ((2 : ℝ) ^ t)])
        _ ≤ max c₄ 4 * P * L := mul_le_mul_of_nonneg_left hLt (by positivity)
  have I1 : ∑ k : Fin (2 ^ t), ∫⁻ q, ENNReal.ofReal (Real.exp ((3 * a) *
      Delta (fun i : Fin (2 ^ M) => q.1 (ZQ_e t M N h (k, i))) 0)) ∂μ ≤ ENNReal.ofReal R := by
    calc _ ≤ ∑ _k : Fin (2 ^ t), ENNReal.ofReal (3 * d * Real.exp 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hl := lintegral_map (μ := μ) (Z9_meas_blkexp (d := d) h k (3 * a)) measurable_fst
          rw [hμ1] at hl
          rw [← hl]
          exact Z9_block_osc h hd F hτ₁0 hF k (by positivity) F3 F4
      _ = ENNReal.ofReal (∑ _k : Fin (2 ^ t), 3 * d * Real.exp 1) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ ENNReal.ofReal R := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact hBlk
  have I2 : ∑ k : Fin (2 ^ t), ∫⁻ q, ENNReal.ofReal (Real.exp ((3 * a) *
      Delta (fun i : Fin (2 ^ M) => q.2 (ZQ_e t M N h (k, i))) 0)) ∂μ ≤ ENNReal.ofReal R := by
    calc _ ≤ ∑ _k : Fin (2 ^ t), ENNReal.ofReal (3 * d * Real.exp 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hl := lintegral_map (μ := μ) (Z9_meas_blkexp (d := d) h k (3 * a)) measurable_snd
          rw [hμ2] at hl
          rw [← hl]
          exact Z9_block_osc h hd (fun _ => stdGauss d) hτ₁0
            (fun _ => Z9_gauss_std hτ₁0.le) k (by positivity) F3 F4
      _ = ENNReal.ofReal (∑ _k : Fin (2 ^ t), 3 * d * Real.exp 1) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ ENNReal.ofReal R := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact hBlk
  calc _ ≤ ∫⁻ q, ENNReal.ofReal (1 / 3) *
        (ENNReal.ofReal (Real.exp ((3 * a * c⁻¹) * Delta (Z9_B N M c q.1) (Z9_B N M c q.2))) +
        (∑ k : Fin (2 ^ t), ENNReal.ofReal (Real.exp ((3 * a) *
            Delta (fun i : Fin (2 ^ M) => q.1 (ZQ_e t M N h (k, i))) 0)) +
         ∑ k : Fin (2 ^ t), ENNReal.ofReal (Real.exp ((3 * a) *
            Delta (fun i : Fin (2 ^ M) => q.2 (ZQ_e t M N h (k, i))) 0)))) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 / 3) *
        (∫⁻ q, ENNReal.ofReal (Real.exp ((3 * a * c⁻¹) *
          Delta (Z9_B N M c q.1) (Z9_B N M c q.2))) ∂μ +
        (∑ k : Fin (2 ^ t), ∫⁻ q, ENNReal.ofReal (Real.exp ((3 * a) *
            Delta (fun i : Fin (2 ^ M) => q.1 (ZQ_e t M N h (k, i))) 0)) ∂μ +
         ∑ k : Fin (2 ^ t), ∫⁻ q, ENNReal.ofReal (Real.exp ((3 * a) *
            Delta (fun i : Fin (2 ^ M) => q.2 (ZQ_e t M N h (k, i))) 0)) ∂μ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmA,
          lintegral_add_left hS1, lintegral_finsetSum _ (fun k _ => hmB1 k),
          lintegral_finsetSum _ (fun k _ => hmB2 k)]
    _ ≤ ENNReal.ofReal (1 / 3) * (ENNReal.ofReal R + (ENNReal.ofReal R + ENNReal.ofReal R)) := by
        gcongr
    _ = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

end Thm91

/-! ## A bounded symmetric law with covariance `I` in `A_d(c)` (Rademacher coordinates) -/

section Rad

/-- the Rademacher law `(δ₁ + δ₋₁)/2`. -/
def Z9_R1 : Measure ℝ := (2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac (-1)

/-- i.i.d. Rademacher coordinates. -/
def Z9_Rad (d : ℕ) : Measure (Vec d) := Measure.pi fun _ => Z9_R1

instance Z9_R1_prob : IsProbabilityMeasure Z9_R1 := by
  constructor
  simp [Z9_R1, ENNReal.inv_two_add_inv_two]

instance Z9_Rad_prob (d : ℕ) : IsProbabilityMeasure (Z9_Rad d) := by
  unfold Z9_Rad; infer_instance

theorem Z9_R1_integral (f : ℝ → ℝ) : ∫ x, f x ∂Z9_R1 = (f 1 + f (-1)) / 2 := by
  rw [Z9_R1, integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · simp; ring
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem Z9_R1_ae : ∀ᵐ x ∂Z9_R1, |x| ≤ 1 := by
  rw [Z9_R1, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩ <;> rw [ae_dirac_eq] <;> simp

theorem Z9_R1_symm : Z9_R1.map (fun x => -x) = Z9_R1 := by
  have h1 : (Measure.dirac (1 : ℝ)).map (fun x => -x) = Measure.dirac (-1) :=
    Measure.map_dirac' measurable_neg 1
  have h2 : (Measure.dirac (-1 : ℝ)).map (fun x => -x) = Measure.dirac 1 := by
    rw [Measure.map_dirac' measurable_neg (-1 : ℝ), neg_neg]
  rw [Z9_R1, Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul, h1, h2,
    add_comm] <;> exact measurable_neg.aemeasurable

variable {d : ℕ}

theorem Z9_Rad_ae : ∀ᵐ x ∂(Z9_Rad d), ‖x‖ ≤ 1 := by
  have h : ∀ j : Fin d, ∀ᵐ x ∂(Z9_Rad d), |x j| ≤ 1 := by
    intro j
    have := (measurePreserving_eval (fun _ : Fin d => Z9_R1) j).quasiMeasurePreserving.ae Z9_R1_ae
    exact this
  rw [← ae_all_iff] at h
  refine h.mono fun x hx => ?_
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by rw [Real.norm_eq_abs]; exact hx j

theorem Z9_Rad_mean : HasMeanZero (Z9_Rad d) := by
  intro j
  unfold Z9_Rad
  rw [Z9_pi_comp _ j (f := fun x : ℝ => x) measurable_id, Z9_R1_integral]
  norm_num

theorem Z9_Rad_cov : HasCovId (Z9_Rad d) := by
  intro i j
  unfold Z9_Rad
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Z9_pi_comp _ i (f := fun x : ℝ => x * x) (by fun_prop), Z9_R1_integral]
    norm_num
  · rw [if_neg hij, Z9_pi_mul _ hij (a := fun x : ℝ => x) (b := fun x : ℝ => x) measurable_id
      measurable_id, Z9_R1_integral]
    norm_num

theorem Z9_Rad_symm : (Z9_Rad d).map (fun x => -x) = Z9_Rad d := by
  unfold Z9_Rad
  have : (fun x : Vec d => -x) = fun x j => (fun y : ℝ => -y) (x j) := rfl
  rw [this, Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
  congr 1; funext j
  exact Z9_R1_symm

/-- the reindexing `Fin d ≃ Fin (d * 1)`. -/
def Z9_e (d : ℕ) : Fin d ≃ Fin (d * 1) :=
  (Equiv.prodUnique (Fin d) (Fin 1)).symm.trans finProdFinEquiv

/-- `Vec (d * 1) → Vec d`. -/
def Z9_L (d : ℕ) : Vec (d * 1) →ₗ[ℝ] Vec d where
  toFun x := fun j => x (Z9_e d j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem Z9_L_norm (d : ℕ) (x : Vec (d * 1)) : enorm2 (Z9_L d x) ≤ enorm2 x := by
  apply le_of_eq
  unfold enorm2
  congr 1
  exact Equiv.sum_comp (Z9_e d) (fun i => x i ^ 2)

theorem Z9_Rad_eq (d : ℕ) : (piLaw (fun _ : Fin d => Z9_Rad 1)).map (Z9_L d) = Z9_Rad d := by
  have hm : Measurable (Z9_L d) := ClassA_linmap_meas _
  have hr : Measurable (fun (x : Fin d → Vec 1) (i : Fin (d * 1)) =>
      x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
  rw [piLaw, Measure.map_map hm hr]
  have : (Z9_L d) ∘ (fun (x : Fin d → Vec 1) (i : Fin (d * 1)) =>
      x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      fun x j => MeasurableEquiv.funUnique (Fin 1) ℝ (x j) := by
    funext x j
    show x (finProdFinEquiv.symm (finProdFinEquiv ((Equiv.prodUnique (Fin d) (Fin 1)).symm j))).1
      (finProdFinEquiv.symm (finProdFinEquiv ((Equiv.prodUnique (Fin d) (Fin 1)).symm j))).2 = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [this]
  exact (measurePreserving_pi _ _ (fun _ => measurePreserving_funUnique Z9_R1 (Fin 1))).map_eq

theorem Z9_Rad_classA : ∃ c : ℝ, 0 < c ∧ ∀ d, ClassA d c (Z9_Rad d) := by
  obtain ⟨c, hc, h12⟩ := claim_1_2a
  refine ⟨c * 1, by positivity, fun d => ?_⟩
  have hb : ∀ᵐ x ∂(Z9_Rad 1), enorm2 x ≤ 1 := by
    refine (Z9_Rad_ae (d := 1)).mono fun x hx => ?_
    have e : enorm2 x = |x 0| := by simp [enorm2, Real.sqrt_sq_eq_abs]
    rw [e]
    exact (norm_le_pi_norm x 0).trans hx
  have h1 : ClassA 1 (c * 1) (Z9_Rad 1) := h12 1 1 _ zero_le_one inferInstance hb
  have := (remark_2_9 d 1 (c * 1) (Or.inl (by positivity)) (fun _ => Z9_Rad 1)
    (fun _ => Z9_Rad 1)).1 fun _ => h1
  rw [← Z9_Rad_eq]
  exact ClassA_map_linmap this _ (Z9_L_norm d)

theorem Z9_Rad_third (j l q : Fin d) : ∫ x, x j * x l * x q ∂(Z9_Rad d) = 0 := by
  obtain ⟨c, _, hc⟩ := Z9_Rad_classA
  exact remark_1_7 d (Z9_Rad d) inferInstance (Z9_mom3_of_classA (hc d)) Z9_Rad_symm j l q

end Rad

/-! ## Padding, choice of `M` and `N`, restriction -/

section Pad

variable {d : ℕ}

theorem Z9_exists_M {τ : ℝ} (hτ : 1 ≤ τ) :
    ∃ M : ℕ, τ ^ 2 ≤ (2 : ℝ) ^ M ∧ (2 : ℝ) ^ M < 2 * τ ^ 2 := by
  have hex : ∃ M : ℕ, τ ^ 2 ≤ (2 : ℝ) ^ M := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (τ ^ 2) (by norm_num : (1 : ℝ) < 2)
    exact ⟨M, hM.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have h1 : (1 : ℝ) ≤ τ ^ 2 := one_le_pow₀ hτ
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; norm_num; linarith
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    push_neg at hmin
    have : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; linarith

theorem Z9_exists_N0 (n : ℕ) : ∃ N₀ : ℕ, n ≤ 2 ^ N₀ ∧ (2 : ℝ) ^ N₀ ≤ max 1 (2 * (n : ℝ)) := by
  have hex : ∃ N : ℕ, n ≤ 2 ^ N := ⟨n, (Nat.lt_two_pow_self).le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simp
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    push_neg at hmin
    have e : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    have : ((2 ^ (Nat.find hex - 1) : ℕ) : ℝ) < n := by exact_mod_cast hmin
    push_cast at this
    exact le_max_of_le_right (by linarith)

theorem Z9_Lg_two {y x : ℝ} (hy : 0 < y) (hyx : y ≤ max 2 (2 * x)) : Lg y ≤ 2 * Lg x := by
  have hL1 := Z9_one_le_Lg x
  have hl2 := Real.log_two_lt_d9
  have hLx : Real.log x ≤ Lg x := le_max_right _ _
  apply max_le
  · linarith
  · rcases le_max_iff.1 hyx with h2 | h2
    · have : Real.log y ≤ Real.log 2 := Real.log_le_log hy h2
      linarith
    · have hxpos : 0 < x := by linarith
      have : Real.log y ≤ Real.log 2 + Real.log x := by
        rw [← Real.log_mul two_ne_zero hxpos.ne']; exact Real.log_le_log hy h2
      linarith

theorem Z9_pi_restrict {m n : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin m → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (ι : Fin n → Fin m) (hι : Function.Injective ι) :
    (Measure.pi μ).map (fun x i => x (ι i)) = Measure.pi (fun i => μ (ι i)) := by
  have h := (Z9_iIndep μ).precomp hι
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply (ι i)).aemeasurable)).1 h]
  congr 1; funext i; exact (measurePreserving_eval μ (ι i)).map_eq

/-- restriction to the first `n` of `m` coordinates. -/
def Z9_r {n m : ℕ} (hnm : n ≤ m) (x : Fin m → Vec d) : Fin n → Vec d :=
  fun i => x ⟨i, lt_of_lt_of_le i.2 hnm⟩

theorem Z9_measurable_r {n m : ℕ} (hnm : n ≤ m) : Measurable (Z9_r (d := d) hnm) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem Z9_Delta_restrict {n m : ℕ} (hnm : n ≤ m) (x y : Fin m → Vec d) :
    Delta (Z9_r hnm x) (Z9_r hnm y) ≤ Delta x y := by
  have key : ∀ k : Fin (n + 1), ‖partialSumFin (Z9_r hnm x) k - partialSumFin (Z9_r hnm y) k‖ ≤
      Delta x y := by
    intro k
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
    have e : ∀ z : Fin m → Vec d, partialSumFin (Z9_r hnm z) k = partialSumFin z k := by
      intro z
      rw [Z9_psf_eq _ hk, Z9_psf_eq _ (hk.trans hnm)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := lt_of_lt_of_le (Finset.mem_range.1 hi) hk
      simp [hi', lt_of_lt_of_le hi' hnm, Z9_r]
    rw [e x, e y]
    exact Z9_le_Delta x y (hk.trans hnm)
  exact Finset.sup'_le _ _ fun k _ => key k

/-- padding by standard Gaussians. -/
def Z9_pad {n : ℕ} (N : ℕ) (F : Fin n → Measure (Vec d)) : Fin (2 ^ N) → Measure (Vec d) :=
  fun i => if h : (i : ℕ) < n then F ⟨i, h⟩ else stdGauss d

theorem Z9_pad_std {n N : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {F : Fin n → Measure (Vec d)}
    (hF : ∀ k, StdSummand d τ (F k)) (k : Fin (2 ^ N)) : StdSummand d τ (Z9_pad N F k) := by
  unfold Z9_pad; split_ifs
  · exact hF _
  · exact Z9_gauss_std hτ

theorem Z9_pad_third {n N : ℕ} {F : Fin n → Measure (Vec d)}
    (h3 : ∀ k (i j l : Fin d), ∫ x, x i * x j * x l ∂(F k) = 0) (k : Fin (2 ^ N))
    (i j l : Fin d) : ∫ x, x i * x j * x l ∂(Z9_pad N F k) = 0 := by
  unfold Z9_pad; split_ifs
  · exact h3 _ i j l
  · exact Z9_gauss_third i j l

theorem Z9_pad_restrict {n N : ℕ} (hn : n ≤ 2 ^ N) (F : Fin n → Measure (Vec d)) :
    (fun i : Fin n => Z9_pad N F ⟨i, lt_of_lt_of_le i.2 hn⟩) = F := by
  funext i; simp [Z9_pad, i.2]

/-- restricting a coupling of padded families. -/
theorem Z9_restrict_coupling {n N : ℕ} (hn : n ≤ 2 ^ N) (F : Fin n → Measure (Vec d))
    [∀ k, IsProbabilityMeasure (F k)]
    (μ : Measure ((Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d))) [IsProbabilityMeasure μ]
    (h1 : μ.map Prod.fst = Measure.pi (Z9_pad N F))
    (h2 : μ.map Prod.snd = Measure.pi (fun _ => stdGauss d)) (f : ℝ → ℝ) (hf : Monotone f)
    (hfm : Measurable f) :
    let μ' := μ.map (fun q => (Z9_r hn q.1, Z9_r hn q.2))
    IsProbabilityMeasure μ' ∧ μ'.map Prod.fst = Measure.pi F ∧
      μ'.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
      ∫⁻ q, ENNReal.ofReal (f (Delta q.1 q.2)) ∂μ' ≤
        ∫⁻ q, ENNReal.ofReal (f (Delta q.1 q.2)) ∂μ := by
  intro μ'
  haveI : ∀ k, IsProbabilityMeasure (Z9_pad N F k) := by
    intro k; unfold Z9_pad; split_ifs <;> infer_instance
  have hr := Z9_measurable_r (d := d) hn
  have hrr : Measurable fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
      (Z9_r hn q.1, Z9_r hn q.2) := (hr.comp measurable_fst).prodMk (hr.comp measurable_snd)
  have hinj : Function.Injective (fun i : Fin n => (⟨i, lt_of_lt_of_le i.2 hn⟩ : Fin (2 ^ N))) :=
    fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)
  refine ⟨⟨by rw [Measure.map_apply hrr MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hrr]
    have : (Prod.fst ∘ fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
        (Z9_r hn q.1, Z9_r hn q.2)) = Z9_r hn ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hr measurable_fst, h1]
    have := Z9_pi_restrict (Z9_pad N F) _ hinj
    rw [Z9_pad_restrict hn F] at this
    exact this
  · rw [Measure.map_map measurable_snd hrr]
    have : (Prod.snd ∘ fun q : (Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d) =>
        (Z9_r hn q.1, Z9_r hn q.2)) = Z9_r hn ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map hr measurable_snd, h2]
    exact Z9_pi_restrict (fun _ : Fin (2 ^ N) => stdGauss d) _ hinj
  · have hm : Measurable fun q : (Fin n → Vec d) × (Fin n → Vec d) =>
        ENNReal.ofReal (f (Delta q.1 q.2)) :=
      (hfm.comp (Z9_measurable_Delta' measurable_fst measurable_snd)).ennreal_ofReal
    rw [lintegral_map hm hrr]
    exact lintegral_mono fun q => ENNReal.ofReal_le_ofReal (hf (Z9_Delta_restrict hn q.1 q.2))

theorem Z9_two_pow_N_bound {τ : ℝ} (hτ : 1 ≤ τ) {n M N₀ : ℕ} (hM2 : (2 : ℝ) ^ M < 2 * τ ^ 2)
    (hN₀ : (2 : ℝ) ^ N₀ ≤ max 1 (2 * (n : ℝ))) :
    Lg (2 ^ (max M N₀) * 1 ^ 2 / τ ^ 2) ≤ 2 * Lg (n / τ ^ 2) := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ τ ^ 2 := one_le_pow₀ hτ
  refine Z9_Lg_two (by positivity) ?_
  rw [one_pow, mul_one]
  rcases le_total M N₀ with h | h
  · rw [max_eq_right h]
    rcases le_max_iff.1 hN₀ with h' | h'
    · refine le_max_of_le_left ?_
      rw [div_le_iff₀ hτ2]; nlinarith
    · refine le_max_of_le_right ?_
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hτ2]; exact h'
  · rw [max_eq_left h]
    refine le_max_of_le_left ?_
    rw [div_le_iff₀ hτ2]; linarith

end Pad

/-! ## Theorem 1.6 from Theorem 9.1 -/

theorem Z9_rpow_d {d : ℕ} {τ₃ α : ℝ} (hτ₃ : 0 ≤ τ₃) :
    (1 * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃) ^ ((3 : ℝ) / 2 + 2 * α / 3) =
      τ₃ ^ ((3 : ℝ) / 2 + 2 * α / 3) * (d : ℝ) ^ ((9 : ℝ) / 4 + α) := by
  rw [one_mul, Real.mul_rpow (by positivity) hτ₃, ← Real.rpow_mul (by positivity), mul_comm]
  congr 2; ring

/-- **Theorem 1.6 from Theorem 9.1.** -/
theorem thm_1_6_of_thm_9_1 (h91 : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₇ c₈ : ℝ, 0 < c₇ ∧ 0 < c₈ ∧
      ∀ (d N M : ℕ) (τ₁ τ₂ τ₃ lam : ℝ) (F : Fin (2 ^ N) → Measure (Vec d))
        (E : ℕ → Measure (Vec d)),
        1 ≤ d → 1 ≤ τ₂ → τ₂ ≤ τ₁ → τ₂ ≤ τ₃ → 1 ≤ lam →
        (∀ k, StdSummand d τ₁ (F k)) →
        τ₁ ^ 2 / τ₂ ^ 2 ≤ 2 ^ N → M ≤ N → τ₁ ^ 2 ≤ 2 ^ M * τ₂ ^ 2 → 2 ^ M * τ₂ ^ 2 < 2 * τ₁ ^ 2 →
        (∀ m, m < 2 ^ (N - M) →
          ClassA d τ₃ (E m) ∧ (∀ᵐ x ∂(E m), ‖x‖ ≤ lam) ∧
          SameMom123 ((Measure.pi F).map
            (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M m)) (E m)) →
        ∃ μ : Measure ((Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp
              (c₇ * τ₂ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ₁ * τ₃ ^ 2))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₈ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃) ^ ((3 : ℝ) / 2 + α) *
              Lg (2 ^ N * τ₂ ^ 2 / τ₁ ^ 2))))) : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧
      ∀ (d n : ℕ) (τ : ℝ) (F : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        (∀ k i j l, ∫ x, x i * x j * x l ∂(F k) = 0) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp (c₅ * Delta q.1 q.2 / ((d : ℝ) ^ 3 * τ))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₆ * (d : ℝ) ^ ((9 : ℝ) / 4 + α) * Lg (n / τ ^ 2)))) := by
  intro h214 h215 α hα
  obtain ⟨cR, hcR, hRA⟩ := Z9_Rad_classA
  set τ₃ := max cR 1 with hτ₃
  have hτ₃1 : 1 ≤ τ₃ := le_max_right _ _
  have hα'0 : 0 < 2 * α / 3 := by positivity
  obtain ⟨c₇, c₈, hc₇, hc₈, H⟩ := h91 h214 h215 (2 * α / 3) hα'0
  refine ⟨c₇ / τ₃ ^ 2, 2 * c₈ * τ₃ ^ ((3 : ℝ) / 2 + 2 * α / 3), by positivity, by positivity, ?_⟩
  intro d n τ F hd hτ hF h3
  haveI : ∀ k, IsProbabilityMeasure (F k) := fun k => (hF k).1.2.1
  obtain ⟨M, hM1, hM2⟩ := Z9_exists_M hτ
  obtain ⟨N₀, hN₀1, hN₀2⟩ := Z9_exists_N0 n
  set N := max M N₀ with hNdef
  have hMN : M ≤ N := le_max_left _ _
  have hnN : n ≤ 2 ^ N := hN₀1.trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  set G := Z9_pad N F with hGdef
  have hG : ∀ k, StdSummand d τ (G k) := Z9_pad_std hτ0 hF
  haveI : ∀ k, IsProbabilityMeasure (G k) := fun k => (hG k).1.2.1
  have h : N - M + M = N := Nat.sub_add_cancel hMN
  have hE : ∀ m, m < 2 ^ (N - M) → ClassA d τ₃ (Z9_Rad d) ∧ (∀ᵐ x ∂(Z9_Rad d), ‖x‖ ≤ 1) ∧
      SameMom123 ((Measure.pi G).map
        (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M m)) (Z9_Rad d) := by
    intro m hm
    refine ⟨classA_mono d cR τ₃ _ (le_max_left _ _) (hRA d), Z9_Rad_ae, ?_⟩
    have hstd := Z9_blockLaw_std h G hτ0 hG ⟨m, hm⟩
    simp only at hstd
    obtain ⟨hA, hmean, hcov⟩ := hstd
    have h3L : ∀ j l q : Fin d, ∫ x, x j * x l * x q ∂((Measure.pi G).map
        (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M m)) = 0 := by
      intro j l q
      have := Z9_blockLaw_eq h G ((2 : ℝ) ^ (-((M : ℝ) / 2))) ⟨m, hm⟩
      simp only at this
      rw [this]
      exact Z9_S_third _ (fun i => (hG _).1) (fun i => (hG _).2.1)
        (fun i => Z9_pad_third h3 _) _ j l q
    exact ⟨Z9_mom3_of_classA hA, Z9_mom3_of_classA (hRA d),
      fun i => by rw [hmean i, Z9_Rad_mean i], fun i j => by rw [hcov i j, Z9_Rad_cov i j],
      fun i j l => by rw [h3L, Z9_Rad_third]⟩
  have hN : τ ^ 2 / 1 ^ 2 ≤ 2 ^ N := by
    rw [one_pow, div_one]
    exact hM1.trans (pow_le_pow_right₀ (by norm_num) hMN)
  obtain ⟨μ, hμP, hμ1, hμ2, hμb⟩ := H d N M τ 1 τ₃ 1 G (fun _ => Z9_Rad d) hd le_rfl hτ hτ₃1
    le_rfl hG hN hMN (by rw [one_pow, mul_one]; exact hM1) (by rw [one_pow, mul_one]; exact hM2) hE
  have hfm : Measurable fun D : ℝ => Real.exp (c₇ / τ₃ ^ 2 * D / ((d : ℝ) ^ 3 * τ)) := by
    fun_prop
  have hfmono : Monotone fun D : ℝ => Real.exp (c₇ / τ₃ ^ 2 * D / ((d : ℝ) ^ 3 * τ)) := by
    intro a b hab
    have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 * τ := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      positivity
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab (by positivity)) hd3.le)
  obtain ⟨hP', hm1', hm2', hint⟩ := Z9_restrict_coupling hnN F μ hμ1 hμ2 _ hfmono hfm
  refine ⟨_, hP', hm1', hm2', hint.trans ?_⟩
  refine (le_of_eq ?_).trans (hμb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  · refine lintegral_congr fun q => ?_
    rw [show c₇ / τ₃ ^ 2 * Delta q.1 q.2 / ((d : ℝ) ^ 3 * τ) =
      c₇ * 1 * Delta q.1 q.2 / (1 * (d : ℝ) ^ 3 * τ * τ₃ ^ 2) by ring]
  · rw [Z9_rpow_d (by linarith)]
    have hLg := Z9_two_pow_N_bound hτ hM2 hN₀2
    have hP0 : 0 ≤ τ₃ ^ ((3 : ℝ) / 2 + 2 * α / 3) * (d : ℝ) ^ ((9 : ℝ) / 4 + α) := by positivity
    calc c₈ * (τ₃ ^ ((3 : ℝ) / 2 + 2 * α / 3) * (d : ℝ) ^ ((9 : ℝ) / 4 + α)) *
          Lg (2 ^ N * 1 ^ 2 / τ ^ 2)
        ≤ c₈ * (τ₃ ^ ((3 : ℝ) / 2 + 2 * α / 3) * (d : ℝ) ^ ((9 : ℝ) / 4 + α)) *
          (2 * Lg (n / τ ^ 2)) := mul_le_mul_of_nonneg_left hLg (by positivity)
      _ = _ := by ring

/-! ## Theorem 1.3 from Theorem 9.1 and Lemma 9.2 -/

theorem Z9_log_le {d : ℕ} (hd : 1 ≤ (d : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    1 + Real.log d ≤ (1 + 1 / ε) * (d : ℝ) ^ ε := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ d) hε
  have h2 : (1 : ℝ) ≤ (d : ℝ) ^ ε := Real.one_le_rpow hd hε.le
  have : (d : ℝ) ^ ε / ε = 1 / ε * (d : ℝ) ^ ε := by ring
  rw [this] at h1
  nlinarith

theorem Z9_rpow_d13 {d : ℕ} (hd : 1 ≤ (d : ℝ)) {c₆₉ c₇₀ α : ℝ} (h69 : 1 ≤ c₆₉) (h70 : 1 ≤ c₇₀)
    (hα : 0 < α) :
    (c₆₉ * (1 + Real.log d) * (d : ℝ) ^ ((3 : ℝ) / 2) * c₇₀) ^ ((3 : ℝ) / 2 + α / 2) ≤
      (c₆₉ * (1 + 1 / (α / (4 * ((3 : ℝ) / 2 + α / 2)))) * c₇₀) ^ ((3 : ℝ) / 2 + α / 2) *
        (d : ℝ) ^ ((9 : ℝ) / 4 + α) := by
  set p : ℝ := (3 : ℝ) / 2 + α / 2 with hp
  have hp0 : 0 < p := by positivity
  set ε : ℝ := α / (4 * p) with hε
  have hε0 : 0 < ε := by positivity
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd
  have hX : c₆₉ * (1 + Real.log d) * (d : ℝ) ^ ((3 : ℝ) / 2) * c₇₀ ≤
      (c₆₉ * (1 + 1 / ε) * c₇₀) * (d : ℝ) ^ (ε + 3 / 2) := by
    rw [Real.rpow_add (by linarith)]
    have := Z9_log_le hd hε0
    have h1 : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    calc c₆₉ * (1 + Real.log d) * (d : ℝ) ^ ((3 : ℝ) / 2) * c₇₀
        ≤ c₆₉ * ((1 + 1 / ε) * (d : ℝ) ^ ε) * (d : ℝ) ^ ((3 : ℝ) / 2) * c₇₀ := by gcongr
      _ = _ := by ring
  calc (c₆₉ * (1 + Real.log d) * (d : ℝ) ^ ((3 : ℝ) / 2) * c₇₀) ^ p
      ≤ ((c₆₉ * (1 + 1 / ε) * c₇₀) * (d : ℝ) ^ (ε + 3 / 2)) ^ p :=
        Real.rpow_le_rpow (by positivity) hX hp0.le
    _ = (c₆₉ * (1 + 1 / ε) * c₇₀) ^ p * (d : ℝ) ^ ((9 : ℝ) / 4 + α) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd0]
        congr 2
        rw [hε, hp]; field_simp; ring

/-- **Theorem 1.3 from Theorem 9.1 and Lemma 9.2.** -/
theorem thm_1_3_of_thm_9_1 (h91 : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₇ c₈ : ℝ, 0 < c₇ ∧ 0 < c₈ ∧
      ∀ (d N M : ℕ) (τ₁ τ₂ τ₃ lam : ℝ) (F : Fin (2 ^ N) → Measure (Vec d))
        (E : ℕ → Measure (Vec d)),
        1 ≤ d → 1 ≤ τ₂ → τ₂ ≤ τ₁ → τ₂ ≤ τ₃ → 1 ≤ lam →
        (∀ k, StdSummand d τ₁ (F k)) →
        τ₁ ^ 2 / τ₂ ^ 2 ≤ 2 ^ N → M ≤ N → τ₁ ^ 2 ≤ 2 ^ M * τ₂ ^ 2 → 2 ^ M * τ₂ ^ 2 < 2 * τ₁ ^ 2 →
        (∀ m, m < 2 ^ (N - M) →
          ClassA d τ₃ (E m) ∧ (∀ᵐ x ∂(E m), ‖x‖ ≤ lam) ∧
          SameMom123 ((Measure.pi F).map
            (fun x => (2 : ℝ) ^ (-((M : ℝ) / 2)) • blockSum (ext0 x) M m)) (E m)) →
        ∃ μ : Measure ((Fin (2 ^ N) → Vec d) × (Fin (2 ^ N) → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp
              (c₇ * τ₂ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ₁ * τ₃ ^ 2))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₈ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ₃) ^ ((3 : ℝ) / 2 + α) *
              Lg (2 ^ N * τ₂ ^ 2 / τ₁ ^ 2))))) (h92 : (∃ c₆₉ c₇₀ : ℝ, 1 ≤ c₆₉ ∧ 1 ≤ c₇₀ ∧
      ∀ (d : ℕ) (F : Measure (Vec d)), 1 ≤ d → StdSummand d 1 F →
        ∃ G : Measure (Vec d), IsProbabilityMeasure G ∧ SameMom123 F G ∧
          (∀ᵐ x ∂G, ‖x‖ ≤ c₆₉ * (1 + Real.log d)) ∧ ClassA d c₇₀ G)) :
    (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (d n : ℕ) (τ : ℝ) (F : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp (c₁ * Delta q.1 q.2 / (τ * (d : ℝ) ^ 3 * Lg d))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₂ * (d : ℝ) ^ ((9 : ℝ) / 4 + α) * Lg (n / τ ^ 2)))) := by
  intro h214 h215 α hα
  obtain ⟨c₆₉, c₇₀, h69, h70, H92⟩ := h92
  have hα'0 : 0 < α / 2 := by positivity
  obtain ⟨c₇, c₈, hc₇, hc₈, H⟩ := h91 h214 h215 (α / 2) hα'0
  set K := c₆₉ * (1 + 1 / (α / (4 * ((3 : ℝ) / 2 + α / 2)))) * c₇₀ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨c₇ / (2 * c₆₉ * c₇₀ ^ 2), 2 * c₈ * K ^ ((3 : ℝ) / 2 + α / 2), by positivity,
    by positivity, ?_⟩
  intro d n τ F hd hτ hF
  haveI : ∀ k, IsProbabilityMeasure (F k) := fun k => (hF k).1.2.1
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨M, hM1, hM2⟩ := Z9_exists_M hτ
  obtain ⟨N₀, hN₀1, hN₀2⟩ := Z9_exists_N0 n
  set N := max M N₀ with hNdef
  have hMN : M ≤ N := le_max_left _ _
  have hnN : n ≤ 2 ^ N := hN₀1.trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  set G := Z9_pad N F with hGdef
  have hG : ∀ k, StdSummand d τ (G k) := Z9_pad_std hτ0 hF
  haveI : ∀ k, IsProbabilityMeasure (G k) := fun k => (hG k).1.2.1
  have h : N - M + M = N := Nat.sub_add_cancel hMN
  set c := (2 : ℝ) ^ (-((M : ℝ) / 2)) with hc
  have hcτ : c * τ ≤ 1 := by
    have hcsq := Z9_c_sq M
    have h1 : (c * τ) ^ 2 ≤ 1 ^ 2 := by
      have : (c * τ) ^ 2 * 2 ^ M = τ ^ 2 := by rw [mul_pow, mul_right_comm, hcsq, one_mul]
      have h2M : (0 : ℝ) < 2 ^ M := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity [Z9_c_pos M]) zero_le_one two_ne_zero).1 h1
  -- the block laws are standard summands in `A_d(1)`
  have hstd : ∀ m, m < 2 ^ (N - M) → StdSummand d 1
      ((Measure.pi G).map (fun x => c • blockSum (ext0 x) M m)) := by
    intro m hm
    have := Z9_blockLaw_std h G hτ0 hG ⟨m, hm⟩
    simp only at this
    obtain ⟨hA, hmean, hcov⟩ := this
    exact ⟨classA_mono d _ 1 _ hcτ hA, hmean, hcov⟩
  set lam := c₆₉ * (1 + Real.log d) with hlam
  have hlam1 : 1 ≤ lam := by
    have := Real.log_nonneg hd'
    nlinarith
  classical
  let E : ℕ → Measure (Vec d) := fun m =>
    if hm : m < 2 ^ (N - M) then Classical.choose (H92 d _ hd (hstd m hm)) else Measure.dirac 0
  have hE : ∀ m, m < 2 ^ (N - M) → ClassA d c₇₀ (E m) ∧ (∀ᵐ x ∂(E m), ‖x‖ ≤ lam) ∧
      SameMom123 ((Measure.pi G).map (fun x => c • blockSum (ext0 x) M m)) (E m) := by
    intro m hm
    have hs := Classical.choose_spec (H92 d _ hd (hstd m hm))
    simp only [E, dif_pos hm]
    exact ⟨hs.2.2.2, hs.2.2.1, hs.2.1⟩
  have hN : τ ^ 2 / 1 ^ 2 ≤ 2 ^ N := by
    rw [one_pow, div_one]
    exact hM1.trans (pow_le_pow_right₀ (by norm_num) hMN)
  obtain ⟨μ, hμP, hμ1, hμ2, hμb⟩ := H d N M τ 1 c₇₀ lam G E hd le_rfl hτ h70
    hlam1 hG hN hMN (by rw [one_pow, mul_one]; exact hM1) (by rw [one_pow, mul_one]; exact hM2) hE
  have hLgd : 1 ≤ Lg d := Z9_one_le_Lg _
  have hD0 : (0 : ℝ) < τ * (d : ℝ) ^ 3 * Lg d := by positivity
  have hfm : Measurable fun D : ℝ =>
      Real.exp (c₇ / (2 * c₆₉ * c₇₀ ^ 2) * D / (τ * (d : ℝ) ^ 3 * Lg d)) := by
    fun_prop
  have hfmono : Monotone fun D : ℝ =>
      Real.exp (c₇ / (2 * c₆₉ * c₇₀ ^ 2) * D / (τ * (d : ℝ) ^ 3 * Lg d)) := by
    intro a b hab
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab (by positivity)) hD0.le)
  obtain ⟨hP', hm1', hm2', hint⟩ := Z9_restrict_coupling hnN F μ hμ1 hμ2 _ hfmono hfm
  refine ⟨_, hP', hm1', hm2', hint.trans ?_⟩
  refine (lintegral_mono fun q => ?_).trans
    (hμb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hΔ := Z9_Delta_nonneg q.1 q.2
    have hlamL : lam ≤ 2 * c₆₉ * Lg d := by
      have : 1 + Real.log d ≤ 2 * Lg d := by
        have := le_max_right 1 (Real.log d); have := le_max_left 1 (Real.log d); unfold Lg; linarith
      rw [hlam]; nlinarith
    rw [div_le_div_iff₀ hD0 (by positivity)]
    have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
    have e1 : c₇ / (2 * c₆₉ * c₇₀ ^ 2) * Delta q.1 q.2 * (lam * (d : ℝ) ^ 3 * τ * c₇₀ ^ 2) =
        c₇ * Delta q.1 q.2 * (d : ℝ) ^ 3 * τ * (lam / (2 * c₆₉)) := by
      field_simp
    have e2 : c₇ * 1 * Delta q.1 q.2 * (τ * (d : ℝ) ^ 3 * Lg d) =
        c₇ * Delta q.1 q.2 * (d : ℝ) ^ 3 * τ * Lg d := by ring
    rw [e1, e2]
    have : lam / (2 * c₆₉) ≤ Lg d := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h0 : 0 ≤ c₇ * Delta q.1 q.2 * (d : ℝ) ^ 3 * τ := by positivity
    exact mul_le_mul_of_nonneg_left this h0
  · have hX := Z9_rpow_d13 hd' h69 h70 hα
    rw [← hK] at hX
    have hLg := Z9_two_pow_N_bound hτ hM2 hN₀2
    have hL0 : 0 ≤ Lg (2 ^ N * 1 ^ 2 / τ ^ 2) := by linarith [Z9_one_le_Lg (2 ^ N * 1 ^ 2 / τ ^ 2)]
    calc c₈ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * c₇₀) ^ ((3 : ℝ) / 2 + α / 2) *
          Lg (2 ^ N * 1 ^ 2 / τ ^ 2)
        ≤ c₈ * (K ^ ((3 : ℝ) / 2 + α / 2) * (d : ℝ) ^ ((9 : ℝ) / 4 + α)) *
          (2 * Lg (n / τ ^ 2)) := by
          gcongr
      _ = _ := by ring

/-! ## Composite reductions -/

/-- **Theorem 1.6 from Theorem 1.5** (Lemmas 2.14/2.15 appear as hypotheses; they are
instantiated in `Final.lean`). -/
theorem thm_1_6_of_thm_1_5 (h15 : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (d n : ℕ) (τ lam : ℝ) (F E : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ → 1 ≤ lam →
        (∀ k, StdSummand d τ (F k)) →
        (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k) ∧ ∀ᵐ x ∂(E k), ‖x‖ ≤ lam) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal
              (Real.exp (c₃ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ ^ 2))) ∂μ ≤
            ENNReal.ofReal (Real.exp
              (c₄ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ ((3 : ℝ) / 2 + α) * Lg n)))) : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧
      ∀ (d n : ℕ) (τ : ℝ) (F : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        (∀ k i j l, ∫ x, x i * x j * x l ∂(F k) = 0) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp (c₅ * Delta q.1 q.2 / ((d : ℝ) ^ 3 * τ))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₆ * (d : ℝ) ^ ((9 : ℝ) / 4 + α) * Lg (n / τ ^ 2)))) :=
  thm_1_6_of_thm_9_1 (thm_9_1_of_thm_1_5 h15)

/-- **Theorem 1.3 from Theorem 1.5 and Lemma 9.2.** -/
theorem thm_1_3_of_thm_1_5 (h15 : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (d n : ℕ) (τ lam : ℝ) (F E : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ → 1 ≤ lam →
        (∀ k, StdSummand d τ (F k)) →
        (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k) ∧ ∀ᵐ x ∂(E k), ‖x‖ ≤ lam) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal
              (Real.exp (c₃ * Delta q.1 q.2 / (lam * (d : ℝ) ^ 3 * τ ^ 2))) ∂μ ≤
            ENNReal.ofReal (Real.exp
              (c₄ * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ ((3 : ℝ) / 2 + α) * Lg n))))
    (h92 : (∃ c₆₉ c₇₀ : ℝ, 1 ≤ c₆₉ ∧ 1 ≤ c₇₀ ∧
      ∀ (d : ℕ) (F : Measure (Vec d)), 1 ≤ d → StdSummand d 1 F →
        ∃ G : Measure (Vec d), IsProbabilityMeasure G ∧ SameMom123 F G ∧
          (∀ᵐ x ∂G, ‖x‖ ≤ c₆₉ * (1 + Real.log d)) ∧ ClassA d c₇₀ G)) : (Imported.Lemma214 → Imported.Lemma215 → ∀ α : ℝ, 0 < α → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (d n : ℕ) (τ : ℝ) (F : Fin n → Measure (Vec d)), 1 ≤ d → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) →
        ∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d)), IsProbabilityMeasure μ ∧
          μ.map Prod.fst = Measure.pi F ∧ μ.map Prod.snd = Measure.pi (fun _ => stdGauss d) ∧
          ∫⁻ q, ENNReal.ofReal (Real.exp (c₁ * Delta q.1 q.2 / (τ * (d : ℝ) ^ 3 * Lg d))) ∂μ ≤
            ENNReal.ofReal (Real.exp (c₂ * (d : ℝ) ^ ((9 : ℝ) / 4 + α) * Lg (n / τ ^ 2)))) :=
  thm_1_3_of_thm_9_1 (thm_9_1_of_thm_1_5 h15) h92

end Zaitsev.Proved
