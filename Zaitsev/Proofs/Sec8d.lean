import Zaitsev.Proofs.Sec8c

/-!
# Zaitsev (1998), Section 8, part d: (8.94)–(8.100) and Theorem 1.5

* `Z8d_blockLaw`: the block-start part `Y_*` of the level-0 output has law `Π Ψ(L(η̃_{k2^p}))`;
* `Z8d_ind`: induction on `K` ((8.94)–(8.97)): `b(N) ≤ exp((a₄ + K a₃) p X)`;
* `eq_8_98_8_100`.

Helper lemmas are prefixed `Z8d_`.  See `Sec8_plan.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

variable {d : ℕ}

/-- the law of the block starts of the level-0 output. -/
theorem Z8d_blockLaw (H : SmoothH) (D : S8Data d) (F E : ℕ → Measure (Vec d))
    (hFp : ∀ k, IsProbabilityMeasure (F k)) (hEp : ∀ k, IsProbabilityMeasure (E k))
    (hK : 1 ≤ D.K) (hpN : D.p ≤ D.N) (hV : D.Valid H F E)
    (G : (Fin (2 ^ (D.N - D.p)) → Vec d) → ENNReal) (hG : Measurable G) :
    ∫⁻ y, G (Z8a_sub hpN (schemeMap (D.SG 0) (D.SF 0) D.N y))
        ∂(piLaws D.N fun k => Psi H (E k)) =
      ∫⁻ a, G a ∂(piLaws (D.N - D.p) fun k => Psi H (E (k * 2 ^ D.p))) := by
  have hPs : ∀ k, IsProbabilityMeasure (Psi H (E k)) := fun k => by
    haveI := hEp k; infer_instance
  obtain ⟨hSG, hSF⟩ := hV 0 (Nat.zero_le _)
  have hsrc : D.srcLaw H E 0 = fun k => Psi H (E k) := by funext k; simp [S8Data.srcLaw]
  have htgt : D.tgtLaw H F E 0 = fun k => if k % 2 ^ D.p = 0 then Psi H (E k) else F k := by
    funext k; simp [S8Data.tgtLaw, show 0 < D.K by omega]
  rw [Z8a_e0, hsrc] at hSG
  rw [Z8a_e0, htgt] at hSF
  set T := schemeMap (D.SG 0) (D.SF 0) D.N with hT
  have hTlaw : (piLaws D.N fun k => Psi H (E k)).map T =
      piLaws D.N (fun k => if k % 2 ^ D.p = 0 then Psi H (E k) else F k) :=
    claim_5_0 d D.N _ (fun k => Psi H (E k)) (fun k => by split_ifs; exact hPs k; exact hFp k)
      hPs (fun k => by haveI := hEp k; exact Z8a_psi_ac H (E k)) (D.SF 0) (D.SG 0) hSF hSG
  have hTm : Measurable T := Z8a_measurable_schemeMap (ZQ_good_of hSG) (ZQ_good_of hSF)
  have hlaw : (piLaws D.N fun k => Psi H (E k)).map T = Measure.pi fun r : Fin (2 ^ D.N) =>
      if 2 ^ D.p ∣ (r : ℕ) then (fun k => Psi H (E (k * 2 ^ D.p))) (r / 2 ^ D.p) else F r := by
    rw [hTlaw]
    unfold piLaws
    congr 1
    funext r
    dsimp only
    by_cases h : 2 ^ D.p ∣ (r : ℕ)
    · rw [if_pos (Nat.mod_eq_zero_of_dvd h), if_pos h, Nat.div_mul_cancel h]
    · rw [if_neg (fun h' => h (Nat.dvd_of_mod_eq_zero h')), if_neg h]
  haveI : ∀ k, IsProbabilityMeasure ((fun k => Psi H (E (k * 2 ^ D.p))) k) := fun k => hPs _
  have hGs : Measurable fun z => G (Z8a_sub hpN z) := hG.comp (Z8a_measurable_sub hpN)
  rw [← lintegral_map hGs hTm, hlaw, ← Z8a_unblk_law hpN (fun k => Psi H (E (k * 2 ^ D.p))) F,
    lintegral_map hGs (Z8a_measurable_unblk hpN)]
  have hs : ∀ q : (Fin (2 ^ (D.N - D.p)) → Vec d) × (Fin (2 ^ D.N) → Vec d),
      Z8a_sub hpN (Z8a_unblk hpN q) = q.1 := fun q => Z8a_sub_unblk hpN q.1 q.2
  simp only [hs]
  rw [← lintegral_map (f := G) hG measurable_fst, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  rfl

/-- `Δ` of a `2^N` family as a supremum of the `δ_k`. -/
theorem Z8d_psFin {N : ℕ} (x : Fin (2 ^ N) → Vec d) {k : ℕ} (hk : k ≤ 2 ^ N) :
    partialSumFin x k = partialSum (ext0 x) k := by
  unfold partialSumFin partialSum
  rw [Finset.sum_filter]
  have e : ∀ i : Fin (2 ^ N), (if (i : ℕ) < k then x i else 0) =
      (fun n : ℕ => if n < k then ext0 x n else 0) i := by
    intro i; simp [ext0]
  rw [Finset.sum_congr rfl fun i _ => e i, Fin.sum_univ_eq_sum_range
    (fun n : ℕ => if n < k then ext0 x n else 0), ← Finset.sum_filter]
  congr 1
  ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega

theorem Z8d_exp_sup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    Real.exp (ε * s.sup' hs f) ≤ ∑ i ∈ s, Real.exp (ε * f i) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs f
  rw [he]
  exact Finset.single_le_sum (f := fun i => Real.exp (ε * f i)) (fun j _ => (Real.exp_pos _).le) hi

theorem Z8d_meas_delta (D : S8Data d) (hmap : Measurable D.map) {k : ℕ} (hk : k ≤ 2 ^ D.N) :
    Measurable fun y : Fin (2 ^ D.N) → Vec d => D.deltaN (ext0 y) k := by
  have e : ∀ y : Fin (2 ^ D.N) → Vec d, D.deltaN (ext0 y) k =
      ‖∑ i ∈ Finset.range k, ext0 y i - ∑ i ∈ Finset.range k, ext0 (D.map y) i‖ := by
    intro y; unfold S8Data.deltaN; rw [Z8c_ps_map D y hk]; rfl
  simp_rw [e]
  exact ((Finset.measurable_sum _ fun i _ => ZQ_measurable_ext0 i).sub
    (Finset.measurable_sum _ fun i _ => (ZQ_measurable_ext0 i).comp hmap)).norm

theorem Z8d_two_pow (n : ℕ) : (2 : ℝ) ^ n + 1 ≤ Real.exp (n + 1) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  calc (2 : ℝ) ^ n + 1 ≤ 2 ^ (n + 1) := by rw [pow_succ]; linarith
    _ ≤ Real.exp 1 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp (n + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- the block-start quantity `δ_i(N-p) + ρ_i(N-p)` is `b(N-p)` of the shifted data. -/
theorem Z8d_shift_int (H : SmoothH) (D : S8Data d) (P : S8Par) (F E : ℕ → Measure (Vec d))
    (hFp : ∀ k, IsProbabilityMeasure (F k)) (hEp : ∀ k, IsProbabilityMeasure (E k))
    (hK : 1 ≤ D.K) (hp1 : 1 ≤ D.p) (hKN : D.K * D.p ≤ D.N) (hV : D.Valid H F E)
    (ε : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ D.N) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (ε * (D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j)))
        ∂(piLaws D.N fun k => Psi H (E k)) =
      ∫⁻ a, ENNReal.ofReal (Real.exp (ε * ((Z8a_shift D).deltaN (ext0 a) (D.iIdx j) +
          (Z8a_shift D).rhoN P (ext0 a) (D.iIdx j))))
        ∂(piLaws (Z8a_shift D).N fun k => Psi H (E (k * 2 ^ (Z8a_shift D).p))) := by
  have hpN : D.p ≤ D.N := le_trans (Nat.le_mul_of_pos_left _ hK) hKN
  set D' := Z8a_shift D with hD'
  have hKN' := Z8a_shift_KN D hKN
  have hV' := Z8b_shift_valid H D F E hK hV
  have hmap : Measurable D'.map :=
    (Z8a_main H (D.K - 1) D' (fun k => F (k * 2 ^ D.p)) (fun k => E (k * 2 ^ D.p)) rfl hp1 hKN'
      (fun k => hFp _) (fun k => hEp _) hV').1
  have hi1 : 1 ≤ D.iIdx j := Nat.le_add_left _ _
  have hiN : D.iIdx j ≤ 2 ^ (D.N - D.p) := Z8b_iIdx_le D hj1 hj hpN
  let Φ₁ : (Fin (2 ^ (D.N - D.p)) → Vec d) → ℝ := fun a =>
    D'.deltaN (ext0 a) (D.iIdx j) + D'.rhoN P (ext0 a) (D.iIdx j)
  have hΦ₁ : Measurable Φ₁ := by
    refine Measurable.add (Z8d_meas_delta D' hmap hiN) ?_
    show Measurable fun a : Fin (2 ^ (D.N - D.p)) → Vec d =>
      5 * P.lam * (2 : ℝ) ^ D'.betaN P (ext0 a) (D.iIdx j)
    exact (Measurable.of_discrete (f := fun k : ℕ => 5 * P.lam * (2 : ℝ) ^ k)).comp
      (Z8b_meas_betaN D' P (D.iIdx j) (fun a => ext0 a) fun r => ZQ_measurable_ext0 r)
  set T := schemeMap (D.SG 0) (D.SF 0) D.N with hT
  have hΦ₁eq : ∀ y, D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j = Φ₁ (Z8a_sub hpN (T y)) := by
    intro y
    have hag : ∀ k < 2 ^ D'.N, D.Ystar (ext0 y) k = ext0 (Z8a_sub hpN (T y)) k :=
      Z8a_Ystar_eq D y hpN
    rw [Z8a_deltaNp_shift D hK, Z8a_rhoNp_shift]
    show D'.deltaN _ (D.iIdx j) + 5 * P.lam * 2 ^ D'.betaN P _ (D.iIdx j) =
      D'.deltaN _ (D.iIdx j) + 5 * P.lam * 2 ^ D'.betaN P _ (D.iIdx j)
    rw [Z8b_deltaN_congr D' hKN' hag hiN, Z8b_betaN_congr D' P hag hi1 hiN]
  simp_rw [hΦ₁eq]
  exact Z8d_blockLaw H D F E hFp hEp hK hpN hV (fun a => ENNReal.ofReal (Real.exp (ε * Φ₁ a)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul hΦ₁)))

/-- (8.94)–(8.97): induction on `K`. -/
theorem Z8d_ind (H : SmoothH) (v a₁ a₂ a₃ a₄ : ℝ) (hv : 0 < v) (ha1 : 0 < a₁)
    (d : ℕ) (τ lam : ℝ)
    (h81 : ∀ (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
      ∀ D : S8Data d, D.p = sec8p v a₁ lam τ d →
        D.N = sec8M a₂ τ d D.p + D.K * D.p → 1 ≤ D.K → D.Valid H F E →
        ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ D.N →
          ∫⁻ y, ENNReal.ofReal (Real.exp (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) *
              (D.deltaN (ext0 y) j + D.rhoN ⟨v, a₁, a₂, lam, τ⟩ (ext0 y) j)))
              ∂(piLaws D.N fun k => Psi H (E k)) ≤
            (∫⁻ y, ENNReal.ofReal (Real.exp (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) *
                (D.deltaNp (ext0 y) j + D.rhoNp ⟨v, a₁, a₂, lam, τ⟩ (ext0 y) j)))
                ∂(piLaws D.N fun k => Psi H (E k))) *
              ∫⁻ y, ENNReal.ofReal (Real.exp (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) *
                D.gammaN ⟨v, a₁, a₂, lam, τ⟩ (ext0 y) j)) ∂(piLaws D.N fun k => Psi H (E k)))
    (h82 : ∀ (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
      ∀ D : S8Data d, D.p = sec8p v a₁ lam τ d →
        D.N = sec8M a₂ τ d D.p + D.K * D.p → 1 ≤ D.K → D.Valid H F E →
        ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ D.N →
          ∫⁻ y, ENNReal.ofReal (Real.exp (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) *
              D.gammaN ⟨v, a₁, a₂, lam, τ⟩ (ext0 y) j)) ∂(piLaws D.N fun k => Psi H (E k)) ≤
            ENNReal.ofReal (Real.exp
              (a₃ * D.p * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v))))
    (h83 : ∀ (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
      ∀ D : S8Data d, D.p = sec8p v a₁ lam τ d →
        D.N = sec8M a₂ τ d D.p → D.K = 0 → D.Valid H F E →
        ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ D.N →
          ∫⁻ y, ENNReal.ofReal (Real.exp (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) *
              (D.rhoN ⟨v, a₁, a₂, lam, τ⟩ (ext0 y) j + D.deltaN (ext0 y) j)))
              ∂(piLaws D.N fun k => Psi H (E k)) ≤
            ENNReal.ofReal (Real.exp
              (a₄ * D.p * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v)))) :
    ∀ K : ℕ, ∀ (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
      ∀ D : S8Data d, D.K = K → D.p = sec8p v a₁ lam τ d →
        D.N = sec8M a₂ τ d D.p + K * D.p → D.Valid H F E →
        ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ D.N →
          ∫⁻ y, ENNReal.ofReal (Real.exp (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) *
              (D.deltaN (ext0 y) j + D.rhoN ⟨v, a₁, a₂, lam, τ⟩ (ext0 y) j)))
              ∂(piLaws D.N fun k => Psi H (E k)) ≤
            ENNReal.ofReal (Real.exp ((a₄ + K * a₃) * D.p *
              (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v))) := by
  intro K
  induction K with
  | zero =>
    intro F E hS D hK hp hN hV j hj1 hj
    simp only [zero_mul, add_zero, CharP.cast_eq_zero] at hN ⊢
    have := h83 F E hS D hp hN hK hV j hj1 hj
    simp only [add_comm (D.rhoN _ _ _)] at this
    exact this
  | succ K ih =>
    intro F E hS D hK hp hN hV j hj1 hj
    obtain ⟨hd, hτ, hlam, hFE⟩ := hS
    have hFp : ∀ k, IsProbabilityMeasure (F k) := fun k => (hFE k).1.1.2.1
    have hEp : ∀ k, IsProbabilityMeasure (E k) := fun k => (hFE k).2.1.2.1
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdt0 : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ :=
      mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
    have hp4 := (Z8b_sec8p v a₁ lam τ d hv ha1 hdt0).1
    rw [← hp] at hp4
    have hK1 : 1 ≤ D.K := by omega
    have hKN : D.K * D.p ≤ D.N := by rw [hK, hN]; omega
    have hS' : Sec8Hyp d τ lam (fun k => F (k * 2 ^ D.p)) (fun k => E (k * 2 ^ D.p)) :=
      ⟨hd, hτ, hlam, fun k => hFE _⟩
    have h1 := h81 F E ⟨hd, hτ, hlam, hFE⟩ D hp (by rw [hN, hK]) hK1 hV j hj1 hj
    have h2 := h82 F E ⟨hd, hτ, hlam, hFE⟩ D hp (by rw [hN, hK]) hK1 hV j hj1 hj
    rw [Z8d_shift_int H D _ F E hFp hEp hK1 (by omega) hKN hV _ hj1 hj] at h1
    have hpN : D.p ≤ D.N := le_trans (Nat.le_mul_of_pos_left _ hK1) hKN
    have hN' : (Z8a_shift D).N = sec8M a₂ τ d (Z8a_shift D).p + K * (Z8a_shift D).p := by
      simp only [Z8a_shift]; rw [hN, Nat.add_mul, one_mul]; omega
    have h3 := ih (fun k => F (k * 2 ^ D.p)) (fun k => E (k * 2 ^ D.p)) hS' (Z8a_shift D)
      (by simp only [Z8a_shift]; omega) hp hN'
      (Z8b_shift_valid H D F E hK1 hV) (D.iIdx j) (Nat.le_add_left _ _) (Z8b_iIdx_le D hj1 hj hpN)
    refine h1.trans ((mul_le_mul' h3 h2).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    simp only [Z8a_shift]
    push_cast
    ring

/-- the union bound `E exp(ε max_{k ≤ m} δ_k) ≤ Σ_{k ≤ m} E exp(ε δ_k)`, each term `≤ B`. -/
theorem Z8d_sum_bound (H : SmoothH) (D : S8Data d) (P : S8Par) (E : ℕ → Measure (Vec d))
    [IsProbabilityMeasure (piLaws D.N fun k => Psi H (E k))]
    (hmap : Measurable D.map) (ε B : ℝ) (hε : 0 ≤ ε) (hB : 1 ≤ B) (hlam : 0 ≤ P.lam)
    (hb : ∀ j, 1 ≤ j → j ≤ 2 ^ D.N → ∫⁻ y, ENNReal.ofReal (Real.exp
      (ε * (D.deltaN (ext0 y) j + D.rhoN P (ext0 y) j))) ∂(piLaws D.N fun k => Psi H (E k)) ≤
        ENNReal.ofReal B)
    {m : ℕ} (hm : m ≤ 2 ^ D.N) :
    ∫⁻ y, ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), Real.exp (ε * D.deltaN (ext0 y) k))
        ∂(piLaws D.N fun k => Psi H (E k)) ≤ ENNReal.ofReal (((m : ℝ) + 1) * B) := by
  have hsum : ∀ y : Fin (2 ^ D.N) → Vec d,
      ∑ k ∈ Finset.range (m + 1), Real.exp (ε * D.deltaN (ext0 y) k) =
      ∑ k ∈ Finset.range (m + 1),
        (if k ≤ 2 ^ D.N then Real.exp (ε * D.deltaN (ext0 y) k) else 0) := by
    intro y
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos (by simp only [Finset.mem_range] at hk; omega)]
  simp_rw [hsum]
  have := Z8c_lint_sumR (μ := piLaws D.N fun k => Psi H (E k)) (Finset.range (m + 1))
    (f := fun k y => if k ≤ 2 ^ D.N then Real.exp (ε * D.deltaN (ext0 y) k) else 0)
    (fun k => by
      by_cases hk : k ≤ 2 ^ D.N
      · simp only [hk, if_true]
        exact Real.measurable_exp.comp (measurable_const.mul (Z8d_meas_delta D hmap hk))
      · simp only [hk, if_false]; exact measurable_const)
    (fun k y => by split_ifs; exact (Real.exp_pos _).le; exact le_rfl)
    (b := fun _ => B) (fun _ => by linarith) (fun k hk => by
      have hk' : k ≤ 2 ^ D.N := by simp only [Finset.mem_range] at hk; omega
      simp only [hk', if_true]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have e : ∀ y : Fin (2 ^ D.N) → Vec d, D.deltaN (ext0 y) 0 = 0 := fun y => by
          simp [S8Data.deltaN, partialSum]
        simp only [e, mul_zero, Real.exp_zero]
        exact (Z8c_lint_const 1).trans (ENNReal.ofReal_le_ofReal hB)
      · refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 ?_)) (hb k h0 hk')
        refine mul_le_mul_of_nonneg_left ?_ hε
        have : 0 ≤ D.rhoN P (ext0 y) k := by unfold S8Data.rhoN; positivity
        linarith)
  refine this.trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_range]

/-- **(8.94)–(8.98)** and **(8.100)** (p. 99): the exponential moment of `Δ(X̃, Ỹ)` for the
§8 construction, for `N = M + K p` (8.98) and for `N ≤ M` (8.100) (in the latter case the
construction is run with `2^M` vectors and only the first `2^N` partial sums are used, the extra
laws being arbitrary admissible laws — the paper takes copies of `L(ξ̃₁)`, `L(η̃₁)`). -/
theorem _root_.Zaitsev.eq_8_98_8_100 :
    ∀ (H : SmoothH) (v : ℝ), 5 / 8 ≤ v → v < 2 / 3 →
      ∃ ab : ℝ, 0 < ab ∧ ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ ≤ ab → 0 < a₂ → a₂ ≤ ab → a₂ ≤ a₁ ^ 2 →
        ∃ a : ℝ, 0 < a ∧
        ∀ (d : ℕ) (τ lam : ℝ) (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
        ∀ D : S8Data d, D.p = sec8p v a₁ lam τ d → D.Valid H F E →
          let ε := a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2)
          let src := piLaws D.N fun k => Psi H (E k)
          -- (8.98)
          (D.N = sec8M a₂ τ d D.p + D.K * D.p →
            ∫⁻ y, ENNReal.ofReal (Real.exp (ε * Delta (D.map y) y)) ∂src ≤
              ENNReal.ofReal (Real.exp
                (a * D.N * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v)))) ∧
          -- (8.100)
          (D.N = sec8M a₂ τ d D.p → D.K = 0 → ∀ N' : ℕ, N' ≤ D.N →
            ∫⁻ y, ENNReal.ofReal (Real.exp
                (ε * DeltaSeq (2 ^ N') (D.Xt (ext0 y)) (ext0 y))) ∂src ≤
              ENNReal.ofReal (Real.exp
                (a * (N' + D.p) * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v)))) := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  intro H v hv1 hv2
  obtain ⟨b1, hb1, H1⟩ := lemma_8_1 H v hv1 hv2
  obtain ⟨b2, hb2, H2⟩ := lemma_8_2 H v hv1 hv2
  obtain ⟨b3, hb3, H3⟩ := lemma_8_3 H v hv1 hv2
  refine ⟨min (min b1 (min b2 b3)) 1, lt_min (lt_min hb1 (lt_min hb2 hb3)) one_pos,
    fun a₁ a₂ ha1 ha1b ha2 ha2b ha12 => ?_⟩
  simp only [le_min_iff] at ha1b ha2b
  obtain ⟨a₃, ha₃, H2'⟩ := H2 a₁ a₂ ha1 ha1b.1.2.1 ha2 ha2b.1.2.1 ha12
  obtain ⟨a₄, ha₄, H3'⟩ := H3 a₁ a₂ ha1 ha1b.1.2.2 ha2 ha2b.1.2.2 ha12
  have hv0 : 0 < v := by linarith
  refine ⟨a₃ + a₄ + 2, by positivity, ?_⟩
  intro d τ lam F E hS8 D hpD hV ε src
  obtain ⟨hd, hτ, hlam, hFE⟩ := hS8
  have hFp : ∀ k, IsProbabilityMeasure (F k) := fun k => (hFE k).1.1.2.1
  have hEp : ∀ k, IsProbabilityMeasure (E k) := fun k => (hFE k).2.1.2.1
  have hPs : ∀ k, IsProbabilityMeasure (Psi H (E k)) := fun k => by
    haveI := hEp k; infer_instance
  haveI : IsProbabilityMeasure (piLaws D.N fun k => Psi H (E k)) := by
    unfold piLaws; infer_instance
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hε : 0 < a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) := by
    have : 0 < lam := by linarith
    have : 0 < τ := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have hdt0 : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  have hp4 := (Z8b_sec8p v a₁ lam τ d hv0 ha1 hdt0).1
  rw [← hpD] at hp4
  have hM := Z8b_sec8M a₂ τ d D.p ha2 (by
    have h1 : (1 : ℝ) ≤ τ ^ 2 := one_le_pow₀ hτ
    have h2 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd'
    have h3 : (1 : ℝ) ≤ D.p := by exact_mod_cast (show 1 ≤ D.p by omega)
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    linarith [ha2b.2])
  set X := (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v) with hXdef
  have hX : 1 ≤ X := by
    refine Real.one_le_rpow ?_ (by positivity)
    have : (1 : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hd' (by norm_num)
    have := one_le_mul_of_one_le_of_one_le hlam this
    exact one_le_mul_of_one_le_of_one_le this hτ
  have hind := Z8d_ind H v a₁ a₂ a₃ a₄ hv0 ha1 d τ lam
    (fun F E hS D h1 h2 h3 h4 j hj1 hj2 =>
      (H1 a₁ a₂ ha1 ha1b.1.1 ha2 ha2b.1.1 ha12 d τ lam F E hS D h1 h2 h3 h4 j hj1 hj2).2 _ hε)
    (fun F E hS D h1 h2 h3 h4 j hj1 hj2 => H2' d τ lam F E hS D h1 h2 h3 h4 j hj1 hj2)
    (fun F E hS D h1 h2 h3 h4 j hj1 hj2 => H3' d τ lam F E hS D h1 h2 h3 h4 j hj1 hj2)
    D.K F E ⟨hd, hτ, hlam, hFE⟩ D rfl hpD
  have hB1 : ∀ K : ℕ, 1 ≤ Real.exp ((a₄ + K * a₃) * D.p * X) :=
    fun K => Real.one_le_exp (by positivity)
  refine ⟨fun hN => ?_, fun hN hK N' hN' => ?_⟩
  · have hKN : D.K * D.p ≤ D.N := by omega
    have hmap := (Z8a_main H D.K D F E rfl (by omega) hKN hFp hEp hV).1
    have hsb := Z8d_sum_bound H D ⟨v, a₁, a₂, lam, τ⟩ E hmap _ _ hε.le (hB1 D.K) (by
      show (0 : ℝ) ≤ lam; linarith) (hind hN hV) (le_refl (2 ^ D.N))
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_) (hsb.trans ?_)
    · refine (Z8d_exp_sup _ _ _ _ hε.le).trans (le_of_eq ?_)
      refine (Finset.sum_congr rfl fun k _ => ?_).trans (Fin.sum_univ_eq_sum_range
        (fun k => Real.exp (a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) * D.deltaN (ext0 y) k))
        (2 ^ D.N + 1))
      have hk' : (k : ℕ) ≤ 2 ^ D.N := Nat.lt_succ_iff.1 k.2
      show Real.exp _ = Real.exp _
      rw [Z8d_psFin _ hk', Z8d_psFin _ hk', norm_sub_rev]
      unfold S8Data.deltaN
      rw [Z8c_ps_map D y hk']
      rfl
    · refine ENNReal.ofReal_le_ofReal ?_
      have h2 := Z8d_two_pow D.N
      push_cast
      calc ((2 : ℝ) ^ D.N + 1) * Real.exp ((a₄ + D.K * a₃) * D.p * X)
          ≤ Real.exp (D.N + 1) * Real.exp ((a₄ + D.K * a₃) * D.p * X) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hNp : (D.p : ℝ) ≤ D.N := by exact_mod_cast (show D.p ≤ D.N by omega)
          have hKp : (D.K : ℝ) * D.p ≤ D.N := by exact_mod_cast hKN
          have hN1 : (1 : ℝ) ≤ D.N := by linarith [show (4 : ℝ) ≤ D.p by exact_mod_cast hp4]
          have e1 : (a₄ + D.K * a₃) * D.p ≤ (a₃ + a₄) * D.N := by nlinarith
          have e2 : (a₄ + D.K * a₃) * D.p * X ≤ (a₃ + a₄) * D.N * X :=
            mul_le_mul_of_nonneg_right e1 (by linarith)
          have e3 : (D.N : ℝ) + 1 ≤ 2 * D.N * X := by nlinarith
          linarith [show (a₃ + a₄ + 2) * D.N * X = (a₃ + a₄) * D.N * X + 2 * D.N * X by ring]
  · have hmap := (Z8a_main H D.K D F E rfl (by omega) (by rw [hK]; omega) hFp hEp hV).1
    have hsb := Z8d_sum_bound H D ⟨v, a₁, a₂, lam, τ⟩ E hmap _ _ hε.le (hB1 D.K) (by
      show (0 : ℝ) ≤ lam; linarith) (hind (by rw [hK]; omega) hV)
      (pow_le_pow_right₀ (by norm_num) hN' : 2 ^ N' ≤ 2 ^ D.N)
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_) (hsb.trans ?_)
    · refine (Z8d_exp_sup _ _ _ _ hε.le).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold S8Data.deltaN
      rw [norm_sub_rev]
    · refine ENNReal.ofReal_le_ofReal ?_
      have h2 := Z8d_two_pow N'
      push_cast
      rw [hK]
      calc ((2 : ℝ) ^ N' + 1) * Real.exp ((a₄ + ((0 : ℕ) : ℝ) * a₃) * D.p * X)
          ≤ Real.exp (N' + 1) * Real.exp ((a₄ + ((0 : ℕ) : ℝ) * a₃) * D.p * X) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hp1 : (1 : ℝ) ≤ D.p := by exact_mod_cast (show 1 ≤ D.p by omega)
          have hN0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
          simp only [Nat.cast_zero, zero_mul, add_zero]
          have e2 : a₄ * D.p * X ≤ (a₃ + a₄) * (N' + D.p) * X :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
          have e3 : (N' : ℝ) + 1 ≤ 2 * (N' + D.p) * X := by nlinarith
          linarith [show (a₃ + a₄ + 2) * (N' + D.p) * X =
            (a₃ + a₄) * (N' + D.p) * X + 2 * (N' + D.p) * X by ring]

/-! ## Existence of conditional d.f. systems (needed to run the constructions in Theorem 1.5) -/

theorem Z8d_tend_seq (t : ℝ) :
    Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝[<] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have := (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  · simp only [mem_Iio]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem Z8d_seq_mono (t : ℝ) : Monotone fun n : ℕ => t - 1 / ((n : ℝ) + 1) := by
  intro n m h
  have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  simp only; linarith

theorem Z8d_leftLim_iSup {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) :
    ENNReal.ofReal (Function.leftLim f t) =
      ⨆ n : ℕ, ENNReal.ofReal (f (t - 1 / ((n : ℝ) + 1))) := by
  have hmono : Monotone fun n : ℕ => ENNReal.ofReal (f (t - 1 / ((n : ℝ) + 1))) :=
    fun n m h => ENNReal.ofReal_le_ofReal (hf (Z8d_seq_mono t h))
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (f (t - 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (ENNReal.ofReal (Function.leftLim f t))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((hf.tendsto_leftLim t).comp (Z8d_tend_seq t))
  exact tendsto_nhds_unique h1 (tendsto_atTop_iSup hmono)

theorem Z8d_measurable_trunc (j : Fin d) : Measurable (truncBelow (d := d) j) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i < j
  · simp only [truncBelow, h, ite_true]; exact measurable_pi_apply i
  · simp only [truncBelow, h, ite_false]; exact measurable_const

theorem Z8d_trunc_trunc (j : Fin d) (x : Vec d) : truncBelow j (truncBelow j x) = truncBelow j x := by
  funext i; simp only [truncBelow]; split_ifs <;> rfl

theorem Z8d_condCDF_exists (Q : Measure (Vec d × Vec d)) [IsProbabilityMeasure Q] (j : Fin d) :
    ∃ cF : Vec d → Vec d → ℝ → ℝ, IsCondCDF Q j cF := by
  have htr := Z8d_measurable_trunc (d := d) j
  set φ : Vec d × Vec d → (Vec d × Vec d) × ℝ := fun q => ((q.1, truncBelow j q.2), q.2 j)
    with hφdef
  have hψ : Measurable fun q : Vec d × Vec d => (q.1, truncBelow j q.2) :=
    measurable_fst.prodMk (htr.comp measurable_snd)
  have hφ : Measurable φ := hψ.prodMk ((measurable_pi_apply j).comp measurable_snd)
  set ρ := Q.map φ with hρ
  haveI : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  have hGm : ∀ t, Measurable fun a => Function.leftLim (condCDF ρ a) t := fun t =>
    measurable_of_tendsto_metrizable (fun n => measurable_condCDF ρ _)
      (tendsto_pi_nhds.2 fun a => ((condCDF ρ a).mono.tendsto_leftLim t).comp (Z8d_tend_seq t))
  refine ⟨fun y x t => Function.leftLim (condCDF ρ (y, truncBelow j x)) t,
    fun y x => ⟨?_, fun t => ?_, ?_, ?_⟩, fun y x => ?_, fun t => ?_, fun t B hB => ?_⟩
  · exact (condCDF ρ _).mono.leftLim
  · exact ((condCDF ρ _).mono.leftLim.continuousWithinAt_Iio_iff_leftLim_eq).2
      (leftLim_leftLim ((condCDF ρ _).mono.tendsto_leftLim t))
  · have hm := (condCDF ρ (y, truncBelow j x)).mono
    have h1 := (tendsto_condCDF_atBot ρ (y, truncBelow j x)).comp
      (tendsto_atBot_add_const_right _ (-1) tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 (tendsto_condCDF_atBot ρ _)
      (fun t => hm.le_leftLim ?_) (fun t => hm.leftLim_le le_rfl)
    simp only [Function.comp_apply, id]; linarith
  · have hm := (condCDF ρ (y, truncBelow j x)).mono
    have h1 := (tendsto_condCDF_atTop ρ (y, truncBelow j x)).comp
      (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 (tendsto_condCDF_atTop ρ _)
      (fun t => hm.le_leftLim ?_) (fun t => hm.leftLim_le le_rfl)
    simp only [Function.comp_apply, id]; linarith
  · simp only [Z8d_trunc_trunc]
  · exact (hGm t).comp hψ
  · -- the disintegration identity
    have hIio : Iio t = ⋃ n : ℕ, Iic (t - 1 / ((n : ℝ) + 1)) := by
      ext s
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      constructor
      · intro hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hs)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hL : Q {q | (q.1, truncBelow j q.2) ∈ B ∧ q.2 j < t} = ρ (B ×ˢ Iio t) := by
      rw [hρ, Measure.map_apply hφ (hB.prod measurableSet_Iio)]
      rfl
    have hmonoS : Monotone fun n : ℕ => B ×ˢ Iic (t - 1 / ((n : ℝ) + 1)) :=
      fun n m h => prod_mono le_rfl (Iic_subset_Iic.2 (Z8d_seq_mono t h))
    have hfst : ρ.fst = Q.map fun q : Vec d × Vec d => (q.1, truncBelow j q.2) := by
      rw [Measure.fst, hρ, Measure.map_map measurable_fst hφ]
      rfl
    rw [hL, hIio, prod_iUnion, hmonoS.measure_iUnion]
    simp_rw [← setLIntegral_condCDF ρ _ hB]
    rw [← lintegral_iSup (fun n => (measurable_condCDF ρ _).ennreal_ofReal)
      (fun n m h a => ENNReal.ofReal_le_ofReal ((condCDF ρ a).mono (Z8d_seq_mono t h)))]
    simp_rw [← Z8d_leftLim_iSup (condCDF ρ _).mono]
    rw [hfst, setLIntegral_map hB (hGm t).ennreal_ofReal hψ]
    rfl

/-- `S` valid for the `top` part when the first component is the constant `0`. -/
theorem Z8d_condCDF_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Vec d)
    (hg : Measurable g) (j : Fin d) (cF : Vec d → Vec d → ℝ → ℝ)
    (h : IsCondCDF (P.map fun x => ((0 : Vec d), g x)) j cF) :
    IsCondCDF (P.map fun x => ((0 : Vec d), g x)) j (fun _ x => cF 0 x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun _ x => h1 0 x, fun _ x => h2 0 x, fun t => (h3 t).comp
    (measurable_const.prodMk measurable_snd), fun t B hB => ?_⟩
  have hψ : Measurable fun q : Vec d × Vec d => (q.1, truncBelow j q.2) :=
    measurable_fst.prodMk ((Z8d_measurable_trunc j).comp measurable_snd)
  have hA : MeasurableSet {q : Vec d × Vec d | (q.1, truncBelow j q.2) ∈ B} := hB.preimage hψ
  have hm : Measurable fun x => ((0 : Vec d), g x) := measurable_const.prodMk hg
  have hm2 : Measurable fun q : Vec d × Vec d => ENNReal.ofReal (cF 0 q.2 t) :=
    ((h3 t).comp (measurable_const.prodMk measurable_snd)).ennreal_ofReal
  rw [h4 t B hB, setLIntegral_map hA (h3 t).ennreal_ofReal hm, setLIntegral_map hA hm2 hm]

theorem Z8d_measurable_blockSum (N m l : ℕ) :
    Measurable fun x : Fin (2 ^ N) → Vec d => blockSum (ext0 x) m l := by
  unfold blockSum; exact Finset.measurable_sum _ fun i _ => ZQ_measurable_ext0 i

/-- every probability law on `2^N` families has a conditional d.f. system. -/
theorem Z8d_cdfSystem_exists (N : ℕ) (P : Measure (Fin (2 ^ N) → Vec d)) [IsProbabilityMeasure P] :
    ∃ S : CDFSystem d, IsCDFSystem N P S := by
  have hg : Measurable fun x : Fin (2 ^ N) → Vec d => blockSum (ext0 x) N 0 :=
    Z8d_measurable_blockSum N N 0
  have hpair : ∀ n k, Measurable fun x : Fin (2 ^ N) → Vec d =>
      (blockSum (ext0 x) n k, blockDiff (ext0 x) n k) := fun n k =>
    (Z8d_measurable_blockSum N n k).prodMk (by
      unfold blockDiff
      exact (Z8d_measurable_blockSum N _ _).sub (Z8d_measurable_blockSum N _ _))
  haveI : IsProbabilityMeasure (topLaw N P) := by unfold topLaw; infer_instance
  haveI : ∀ n k, IsProbabilityMeasure (pairLaw N P n k) := fun n k => by
    unfold pairLaw; infer_instance
  choose cT hT using fun j : Fin d => Z8d_condCDF_exists (topLaw N P) j
  choose cD hD using fun (n k : ℕ) (j : Fin d) => Z8d_condCDF_exists (pairLaw N P n k) j
  refine ⟨⟨fun j x => cT j 0 x, cD⟩, fun j => ?_, fun n _ _ k _ j => hD n k j⟩
  exact Z8d_condCDF_zero P _ hg j (cT j) (hT j)

end Zaitsev.Proved
