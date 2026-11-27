import Zaitsev.Proofs.Sec8b
import Zaitsev.Proofs.Sec7e
import Zaitsev.Proofs.Sec6f

/-!
# Section 8 (continued): Lemma 8.1 (unconditional), Lemma 8.3, Lemma 8.2

Prefix `Z8c_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

variable {d : ℕ}

/-- **Lemma 8.1** (p. 92), (8.40)–(8.41).  Parameters (8.1)–(8.7): `5/8 ≤ v < 2/3`,
`p = sec8p` (8.4), `M = sec8M` (8.5), `N = M + K p` with `K ≥ 1` (so (8.6), (8.7) hold).

FAITHFULNESS NOTE: the paper fixes `a₁, a₂` by the explicit formulas (8.3) in terms of the
constants of Lemma 7.2; here we assert the lemma for all `a₁ ≤ ā`, `a₂ ≤ min(ā, a₁²)`
(the proof only uses these upper bounds), with `ā` depending only on `v` (and `H`). -/
theorem _root_.Zaitsev.lemma_8_1 :
    ∀ (H : SmoothH) (v : ℝ), 5 / 8 ≤ v → v < 2 / 3 →
      ∃ ab : ℝ, 0 < ab ∧ ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ ≤ ab → 0 < a₂ → a₂ ≤ ab → a₂ ≤ a₁ ^ 2 →
        ∀ (d : ℕ) (τ lam : ℝ) (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
        ∀ D : S8Data d, D.p = sec8p v a₁ lam τ d →
          D.N = sec8M a₂ τ d D.p + D.K * D.p → 1 ≤ D.K → D.Valid H F E →
          let P : S8Par := ⟨v, a₁, a₂, lam, τ⟩
          let src := piLaws D.N fun k => Psi H (E k)
          ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ D.N →
            (∀ᵐ y ∂src, D.deltaN (ext0 y) j + D.rhoN P (ext0 y) j ≤
              D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j + D.gammaN P (ext0 y) j) ∧
            ∀ ε : ℝ, 0 < ε →
              ∫⁻ y, ENNReal.ofReal (Real.exp (ε * (D.deltaN (ext0 y) j + D.rhoN P (ext0 y) j)))
                  ∂src ≤
                (∫⁻ y, ENNReal.ofReal
                    (Real.exp (ε * (D.deltaNp (ext0 y) j + D.rhoNp P (ext0 y) j))) ∂src) *
                  ∫⁻ y, ENNReal.ofReal (Real.exp (ε * D.gammaN P (ext0 y) j)) ∂src :=
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  lemma_8_1_of_lemma_7_2 (fun _ _ => lemma_7_2) h214 h215

/-! ## Parameter facts -/

theorem Z8c_sInf_le {S : Set ℕ} {N : ℕ} (h : ∀ m ∈ S, m ≤ N) : sInf S ≤ N := by
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Nat.sInf_empty]; exact Nat.zero_le _
  · exact h _ (Nat.sInf_mem hne)

theorem Z8c_betaN_le (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) :
    D.betaN P y j ≤ D.N + 1 := by
  unfold S8Data.betaN
  split_ifs
  · exact le_rfl
  · refine le_trans (Z8c_sInf_le ?_) (Nat.le_succ _)
    intro m hm; exact hm.2.1

theorem Z8c_rhoN_le (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) (hl : 0 ≤ P.lam) :
    D.rhoN P y j ≤ 10 * P.lam * 2 ^ D.N := by
  unfold S8Data.rhoN
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Z8c_betaN_le D P y j)
  rw [pow_succ] at h
  nlinarith

theorem Z8c_sec8M_bdd (a₂ τ : ℝ) (d p : ℕ) (ha : 0 < a₂) :
    BddAbove {m : ℕ | a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((m : ℝ) - p)} := by
  have ht : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * 2 ^ (-(p : ℝ))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by positivity)
  obtain ⟨K0, hK0⟩ := eventually_atTop.1
    (ht.eventually_gt_atTop (τ ^ 2 * (d : ℝ) ^ 3 * p / a₂))
  refine ⟨K0, fun m hm => ?_⟩
  by_contra hlt
  push_neg at hlt
  have h1 := hK0 m hlt.le
  rw [Z8b_pow_rp, Z8b_rp_add, ← sub_eq_add_neg] at h1
  have hpos : 0 < (2 : ℝ) ^ ((m : ℝ) - p) := by positivity
  rw [Set.mem_setOf_eq, le_div_iff₀ hpos] at hm
  rw [div_lt_iff₀ ha] at h1
  nlinarith

theorem Z8c_sec8M_mem (a₂ τ : ℝ) (d p : ℕ) (ha : 0 < a₂) (h : a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p) :
    a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((sec8M a₂ τ d p : ℝ) - p) := by
  have hb := Z8c_sec8M_bdd a₂ τ d p ha
  have hne : {m : ℕ | a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((m : ℝ) - p)}.Nonempty := by
    refine ⟨p, ?_⟩
    show a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((p : ℝ) - p)
    rw [sub_self, Real.rpow_zero, div_one]
    exact h
  exact Nat.sSup_mem hne hb

theorem Z8c_twoM (a₂ τ : ℝ) (d p : ℕ) (ha : 0 < a₂) (h : a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p) :
    a₂ * (2 : ℝ) ^ (sec8M a₂ τ d p) ≤ τ ^ 2 * (d : ℝ) ^ 3 * p * 2 ^ p := by
  have h1 := Z8c_sec8M_mem a₂ τ d p ha h
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast] at h1
  have hM : (0 : ℝ) < 2 ^ (sec8M a₂ τ d p) := by positivity
  rw [div_div_eq_mul_div, le_div_iff₀ hM] at h1
  exact h1

theorem Z8c_twop (v a₁ lam τ : ℝ) (d : ℕ) (hv : 0 < v) (ha : 0 < a₁)
    (hX : 1 ≤ lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) (hdt : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ) :
    (2 : ℝ) ^ (sec8p v a₁ lam τ d) ≤
      (16 + 2 * (4 / a₁) ^ (1 / v)) * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v) := by
  set X := lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ with hXdef
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X ^ (1 / v) := Real.one_le_rpow hX (by positivity)
  have hA : 0 ≤ (4 / a₁) ^ (1 / v) * X ^ (1 / v) := by positivity
  obtain ⟨hp4, -⟩ := Z8b_sec8p v a₁ lam τ d hv ha hdt
  rcases Nat.eq_or_lt_of_le hp4 with h4 | h4
  · rw [← h4, show (2 : ℝ) ^ 4 = 16 by norm_num]; nlinarith
  · have hnot : sec8p v a₁ lam τ d - 1 ∉ {p : ℕ | 4 ≤ p ∧
        4 * lam ≤ a₁ * (2 : ℝ) ^ (v * p) / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ)} :=
      Nat.notMem_of_lt_sInf (show sec8p v a₁ lam τ d - 1 < sec8p v a₁ lam τ d by omega)
    simp only [Set.mem_setOf_eq, not_and, not_le] at hnot
    have h1 := hnot (by omega)
    rw [div_lt_iff₀ hdt] at h1
    have h2 : (2 : ℝ) ^ (v * ((sec8p v a₁ lam τ d - 1 : ℕ) : ℝ)) < 4 / a₁ * X := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ ha, hXdef]; linarith
    have h3 : (2 : ℝ) ^ ((sec8p v a₁ lam τ d - 1 : ℕ) : ℝ) ≤
        (4 / a₁) ^ (1 / v) * X ^ (1 / v) := by
      have := Real.rpow_le_rpow (by positivity) h2.le (by positivity : (0 : ℝ) ≤ 1 / v)
      rwa [← Real.rpow_mul (by norm_num), Real.mul_rpow (by positivity) hX0.le,
        show v * ((sec8p v a₁ lam τ d - 1 : ℕ) : ℝ) * (1 / v) =
          ((sec8p v a₁ lam τ d - 1 : ℕ) : ℝ) by field_simp] at this
    rw [Real.rpow_natCast] at h3
    have h5 : (2 : ℝ) ^ (sec8p v a₁ lam τ d) = 2 * 2 ^ (sec8p v a₁ lam τ d - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h5]; nlinarith

/-! ## Lemma 8.3 -/

theorem Z8c_ps_bound (H : SmoothH) (E : ℕ → Measure (Vec d)) (N : ℕ) (lam : ℝ) (hl : 1 ≤ lam)
    (hE : ∀ k, IsProbabilityMeasure (E k)) (hb : ∀ k, ∀ᵐ x ∂(E k), ‖x‖ ≤ lam) (j : ℕ) :
    ∀ᵐ y ∂(piLaws N fun k => Psi H (E k)), ‖partialSum (ext0 y) j‖ ≤ 4 * lam * j := by
  have hP : ∀ k, IsProbabilityMeasure (Psi H (E k)) := fun k => by
    haveI := hE k; infer_instance
  have h1 : ∀ᵐ y ∂(piLaws N fun k => Psi H (E k)), ∀ i : Fin (2 ^ N), ‖y i‖ ≤ 4 * lam := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun k : Fin (2 ^ N) => Psi H (E k)) i).quasiMeasurePreserving.ae
      (eq_8_9 H d (E i) lam hl (hE i) (hb i))
  filter_upwards [h1] with y hy
  unfold partialSum
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range j, ‖ext0 y i‖ ≤ 4 * lam := by
    intro i _
    unfold ext0; split_ifs with h
    · exact hy _
    · simp; linarith
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem Z8c_ps_map (D : S8Data d) (y : Fin (2 ^ D.N) → Vec d) {j : ℕ} (hj : j ≤ 2 ^ D.N) :
    partialSum (D.Xt (ext0 y)) j = ∑ i ∈ Finset.range j, ext0 (D.map y) i := by
  unfold partialSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < 2 ^ D.N := lt_of_lt_of_le (Finset.mem_range.1 hi) hj
  simp [ext0, this, S8Data.map, restr]

/-- **Lemma 8.3** (p. 98), (8.89): the case `N = M` (`K = 0`, only the final §5 step). -/
theorem _root_.Zaitsev.lemma_8_3 :
    ∀ (H : SmoothH) (v : ℝ), 5 / 8 ≤ v → v < 2 / 3 →
      ∃ ab : ℝ, 0 < ab ∧ ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ ≤ ab → 0 < a₂ → a₂ ≤ ab → a₂ ≤ a₁ ^ 2 →
        ∃ a₄ : ℝ, 0 < a₄ ∧
        ∀ (d : ℕ) (τ lam : ℝ) (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
        ∀ D : S8Data d, D.p = sec8p v a₁ lam τ d →
          D.N = sec8M a₂ τ d D.p → D.K = 0 → D.Valid H F E →
          let P : S8Par := ⟨v, a₁, a₂, lam, τ⟩
          let ε := a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2)
          ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ D.N →
            ∫⁻ y, ENNReal.ofReal
                (Real.exp (ε * (D.rhoN P (ext0 y) j + D.deltaN (ext0 y) j)))
                ∂(piLaws D.N fun k => Psi H (E k)) ≤
              ENNReal.ofReal (Real.exp
                (a₄ * D.p * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v))) := by
  intro H v hv1 hv2
  refine ⟨1, one_pos, fun a₁ a₂ ha1 ha1b ha2 ha2b ha12 => ?_⟩
  set Cp : ℝ := 16 + 2 * (4 / a₁) ^ (1 / v) with hCp
  have hv0 : 0 < v := by linarith
  have hCp0 : 0 ≤ Cp := by positivity
  set k := a₁ ^ 2 / (512 * a₂) with hk
  have hk0 : 0 ≤ k := by positivity
  refine ⟨15 * k * Cp + 2, by positivity, ?_⟩
  clear_value Cp k
  intro d τ lam F E hH D hp hN hK hV P ε j hj1 hj
  have hεdef : ε = a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) := rfl
  have hPl : P.lam = lam := rfl
  clear_value P ε
  obtain ⟨hd, hτ, hl, hkk⟩ := hH
  have hF : ∀ k, IsProbabilityMeasure (F k) := fun k => (hkk k).1.1.2.1
  have hE : ∀ k, IsProbabilityMeasure (E k) := fun k => (hkk k).2.1.2.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ0 : (0 : ℝ) < τ := by linarith
  have hl0 : (0 : ℝ) < lam := by linarith
  have hdt : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ := mul_pos (Real.rpow_pos_of_pos hd0 _) hτ0
  have hd32 : 1 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hd1 (by norm_num)
  have hlt : 1 ≤ lam * τ := one_le_mul_of_one_le_of_one_le hl hτ
  have hX : 1 ≤ lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ := by nlinarith
  set X1 := (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v) with hX1def
  have hv1' : (1 : ℝ) ≤ 1 / v := one_le_one_div hv0 (by linarith)
  have hXX : lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ ≤ X1 := by
    calc _ = (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ X1 := Real.rpow_le_rpow_of_exponent_le hX hv1'
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hdX : (d : ℝ) ≤ X1 := by nlinarith
  clear_value X1
  have h2p := Z8c_twop v a₁ lam τ d hv0 ha1 hX hdt
  rw [← hCp, ← hX1def] at h2p
  rw [← hp] at h2p
  obtain ⟨hp4, -⟩ := Z8b_sec8p v a₁ lam τ d hv0 ha1 hdt
  rw [← hp] at hp4
  have hpR : (4 : ℝ) ≤ D.p := by exact_mod_cast hp4
  have hT : a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * D.p := by
    have : (1 : ℝ) ≤ τ ^ 2 * (d : ℝ) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hτ) (one_le_pow₀ hd1)
    nlinarith
  have hM2 := Z8c_twoM a₂ τ d D.p ha2 hT
  rw [← hN] at hM2
  -- facts on `ε`
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hετ : ε * τ < 1 := by
    have h1 : 1 ≤ lam * (d : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ hd1)
    have h3 : a₁ ^ 2 ≤ 1 := by nlinarith
    have h4 : τ ≤ τ ^ 2 := by nlinarith
    have h5 : τ ^ 2 ≤ lam * (d : ℝ) ^ 3 * τ ^ 2 := le_mul_of_one_le_left (by positivity) h1
    rw [hεdef, div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith
  have hε1 : ε ≤ lam := by
    have : ε ≤ ε * τ := le_mul_of_one_le_right hε0.le hτ
    linarith
  have hεl : ε * lam * 2 ^ D.N ≤ k * D.p * 2 ^ D.p := by
    have e1 : ε * lam = a₁ ^ 2 / (512 * (d : ℝ) ^ 3 * τ ^ 2) := by
      rw [hεdef]; field_simp
    rw [e1, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e2 : k * D.p * 2 ^ D.p * (512 * (d : ℝ) ^ 3 * τ ^ 2) =
        a₁ ^ 2 * (τ ^ 2 * (d : ℝ) ^ 3 * D.p * 2 ^ D.p) / a₂ := by
      rw [hk]; field_simp
    rw [e2, le_div_iff₀ ha2]
    calc a₁ ^ 2 * 2 ^ D.N * a₂ = a₁ ^ 2 * (a₂ * 2 ^ D.N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM2 (sq_nonneg _)
  have hj' : (j : ℝ) ≤ 2 ^ D.N := by exact_mod_cast hj
  -- the law of the construction
  have hmain := Z8a_main H D.K D F E rfl (by omega) (by rw [hK]; simp) hF hE hV
  -- pointwise bound
  have hps := Z8c_ps_bound H E D.N lam hl hE (fun k => (hkk k).2.2.2) j
  have hpt : ∀ᵐ y ∂(piLaws D.N fun k => Psi H (E k)),
      ENNReal.ofReal (Real.exp (ε * (D.rhoN P (ext0 y) j + D.deltaN (ext0 y) j))) ≤
      ENNReal.ofReal (Real.exp (ε * (14 * lam * 2 ^ D.N))) *
        ENNReal.ofReal (Real.exp (ε * ‖∑ i ∈ Finset.range j, ext0 (D.map y) i‖)) := by
    filter_upwards [hps] with y hy
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hρ : D.rhoN P (ext0 y) j ≤ 10 * lam * 2 ^ D.N := hPl ▸ Z8c_rhoN_le D P _ j (hPl ▸ hl0.le)
    have hδ : D.deltaN (ext0 y) j ≤
        ‖partialSum (ext0 y) j‖ + ‖∑ i ∈ Finset.range j, ext0 (D.map y) i‖ := by
      unfold S8Data.deltaN; rw [Z8c_ps_map D y hj]; exact norm_sub_le _ _
    have h4 : 4 * lam * j ≤ 4 * lam * 2 ^ D.N := mul_le_mul_of_nonneg_left hj' (by linarith)
    have hsum : D.rhoN P (ext0 y) j + D.deltaN (ext0 y) j ≤
        14 * lam * 2 ^ D.N + ‖∑ i ∈ Finset.range j, ext0 (D.map y) i‖ := by linarith
    have := mul_le_mul_of_nonneg_left hsum hε0.le
    linarith
  have hg : Measurable fun x : Fin (2 ^ D.N) → Vec d =>
      ENNReal.ofReal (Real.exp (ε * ‖∑ i ∈ Finset.range j, ext0 x i‖)) :=
    ((Finset.measurable_sum _ fun i _ => ZQ_measurable_ext0 i).norm.const_mul ε).exp.ennreal_ofReal
  have hB := (Z6f_blockMom (N := D.N) F hd hτ0 (fun k => (hkk k).1) (Finset.range j) j
    (by simp)).1 ε hε0.le hετ
  have h2d : 2 * (d : ℝ) ≤ Real.exp (2 * d) := by linarith [Real.add_one_le_exp (2 * (d : ℝ))]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (ε * (14 * lam * 2 ^ D.N))) *
          ENNReal.ofReal (Real.exp (ε * ‖∑ i ∈ Finset.range j, ext0 (D.map y) i‖))
          ∂(piLaws D.N fun k => Psi H (E k)) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (ε * (14 * lam * 2 ^ D.N))) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (ε * ‖∑ i ∈ Finset.range j, ext0 (D.map y) i‖))
          ∂(piLaws D.N fun k => Psi H (E k)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (ε * (14 * lam * 2 ^ D.N))) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (ε * ‖∑ i ∈ Finset.range j, ext0 x i‖))
          ∂(piLaws D.N F) := by rw [← hmain.2, lintegral_map hg hmain.1]
    _ ≤ ENNReal.ofReal (Real.exp (ε * (14 * lam * 2 ^ D.N))) *
          ENNReal.ofReal (2 * d * Real.exp (ε ^ 2 * j)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (ε * (14 * lam * 2 ^ D.N)) * (2 * d * Real.exp (ε ^ 2 * j))) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      calc Real.exp (ε * (14 * lam * 2 ^ D.N)) * (2 * d * Real.exp (ε ^ 2 * j))
          ≤ Real.exp (ε * (14 * lam * 2 ^ D.N)) * (Real.exp (2 * d) * Real.exp (ε ^ 2 * j)) := by
            gcongr
        _ = Real.exp (ε * (14 * lam * 2 ^ D.N) + 2 * d + ε ^ 2 * j) := by
            rw [← Real.exp_add, ← Real.exp_add, add_assoc]
        _ ≤ Real.exp ((15 * k * Cp + 2) * (D.p : ℝ) * X1) := by
          refine Real.exp_le_exp.2 ?_
          have h1 : k * D.p * 2 ^ D.p ≤ k * D.p * (Cp * X1) :=
            mul_le_mul_of_nonneg_left h2p (by positivity)
          have h2 : (d : ℝ) ≤ D.p * X1 :=
            le_trans hdX (le_mul_of_one_le_left (by linarith only [hX, hXX]) (by linarith only [hpR]))
          have h3 : ε ^ 2 * j ≤ ε * lam * 2 ^ D.N := by
            calc ε ^ 2 * j = ε * (ε * j) := by ring
              _ ≤ ε * (lam * 2 ^ D.N) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hε1 hj' (by positivity) hl0.le) hε0.le
              _ = _ := by ring
          calc ε * (14 * lam * 2 ^ D.N) + 2 * d + ε ^ 2 * j
              = 14 * (ε * lam * 2 ^ D.N) + 2 * d + ε ^ 2 * j := by ring
            _ ≤ 15 * (k * D.p * 2 ^ D.p) + 2 * (D.p * X1) := by linarith only [hεl, h2, h3]
            _ ≤ 15 * (k * D.p * (Cp * X1)) + 2 * (D.p * X1) := by linarith only [h1]
            _ = _ := by ring

/-! ## Lemma 8.2: the pointwise bound -/

/-- the set whose `sInf` is `ν` (8.36). -/
def Z8c_S (D : S8Data d) (P : S8Par) (u s : ℕ → Vec d) : Set ℕ :=
  {m : ℕ | D.p ≤ m ∧ m ≤ D.N ∧ S8Data.ratio P d D.p m ≤ P.a₂ ∧
    ∀ n, m ≤ n → n ≤ D.N →
      ‖s n‖ ≤ P.a₁ * 2 ^ n / S8Data.dt P d ∧
      ‖u n‖ ≤ P.a₁ * (2 : ℝ) ^ ((1 - P.v) * m + P.v * n) / S8Data.dt P d}

theorem Z8c_one_le {Z t h c : ℝ} (hh : 0 ≤ h) (hZ : t < Z) :
    Real.exp c ≤ Real.exp (c - h * t) * Real.exp (h * Z) := by
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)

theorem Z8c_pt (D : S8Data d) (P : S8Par) (M : ℕ) (u s : ℕ → Vec d) (ε K hA : ℝ)
    (hC : ℕ → ℕ → ℝ) (hMN : M + 1 ≤ D.N) (hpM : D.p ≤ M + 1)
    (hrat : ∀ m, M + 1 ≤ m → S8Data.ratio P d D.p m ≤ P.a₂) (hε : 0 ≤ ε) (hl : 0 ≤ P.lam)
    (hA0 : 0 ≤ hA) (hC0 : ∀ m n, 0 ≤ hC m n) :
    Real.exp (ε * Z8b_gammaG D P u s) ≤
      Real.exp (ε * (10 * P.lam * 2 ^ (M + 1))) +
      (∑ m ∈ Finset.Ico (M + 2) (D.N + 1), ∑ n ∈ Finset.Ico (m - 1) (D.N + 1),
        (Real.exp (ε * (10 * P.lam * 2 ^ m) - hA * (P.a₁ * 2 ^ n / S8Data.dt P d)) *
            Real.exp (hA * ‖s n‖) +
          Real.exp (ε * (10 * P.lam * 2 ^ m) - hC (m - 1) n * (P.a₁ * (2 : ℝ) ^
              ((1 - P.v) * ((m - 1 : ℕ) : ℝ) + P.v * n) / S8Data.dt P d)) *
            Real.exp (hC (m - 1) n * ‖u n‖))) +
      ((Real.exp (ε * (44 * P.lam * 2 ^ D.N) - K) * Real.exp (4 * ε * ‖u D.N‖) +
        Real.exp (ε * (44 * P.lam * 2 ^ D.N) - K) * Real.exp (4 * ε * ‖s D.N‖)) +
      (Real.exp (K - hA * (P.a₁ * 2 ^ D.N / S8Data.dt P d)) * Real.exp (hA * ‖s D.N‖) +
        Real.exp (K - hA * (P.a₁ * 2 ^ D.N / S8Data.dt P d)) * Real.exp (hA * ‖u D.N‖))) := by
  have hratN : ¬ (S8Data.ratio P d D.p D.N > P.a₂) := not_lt.2 (hrat _ hMN)
  by_cases hbad : ‖u D.N‖ > P.a₁ * 2 ^ D.N / S8Data.dt P d ∨
      ‖s D.N‖ > P.a₁ * 2 ^ D.N / S8Data.dt P d
  · have hnu : Z8b_nuG D P u s = D.N + 1 := by unfold Z8b_nuG; rw [if_pos (Or.inr hbad)]
    have hg : Z8b_gammaG D P u s = ‖u D.N‖ + ‖s D.N‖ + 22 * P.lam * 2 ^ D.N := by
      unfold Z8b_gammaG; rw [hnu, if_neg (by omega)]
    rw [hg]
    refine le_add_of_nonneg_of_le (add_nonneg (by positivity) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by positivity)) ?_
    set X := ε * (‖u D.N‖ + ‖s D.N‖ + 22 * P.lam * 2 ^ D.N) with hX
    have h1 : Real.exp X ≤ Real.exp (2 * X - K) + Real.exp K := by
      rcases le_total K X with h | h
      · have := Real.exp_le_exp.2 (show X ≤ 2 * X - K by linarith)
        linarith [Real.exp_pos K]
      · have := Real.exp_le_exp.2 h; linarith [Real.exp_pos (2 * X - K)]
    have h2 : Real.exp (2 * X - K) ≤
        Real.exp (ε * (44 * P.lam * 2 ^ D.N) - K) * Real.exp (4 * ε * ‖u D.N‖) +
        Real.exp (ε * (44 * P.lam * 2 ^ D.N) - K) * Real.exp (4 * ε * ‖s D.N‖) := by
      rw [← Real.exp_add, ← Real.exp_add]
      rcases le_total ‖u D.N‖ ‖s D.N‖ with h | h
      · have h' := mul_le_mul_of_nonneg_left h hε
        have := Real.exp_le_exp.2 (show 2 * X - K ≤
          ε * (44 * P.lam * 2 ^ D.N) - K + 4 * ε * ‖s D.N‖ by rw [hX]; nlinarith)
        linarith [Real.exp_pos (ε * (44 * P.lam * 2 ^ D.N) - K + 4 * ε * ‖u D.N‖)]
      · have h' := mul_le_mul_of_nonneg_left h hε
        have := Real.exp_le_exp.2 (show 2 * X - K ≤
          ε * (44 * P.lam * 2 ^ D.N) - K + 4 * ε * ‖u D.N‖ by rw [hX]; nlinarith)
        linarith [Real.exp_pos (ε * (44 * P.lam * 2 ^ D.N) - K + 4 * ε * ‖s D.N‖)]
    have h3 : Real.exp K ≤
        Real.exp (K - hA * (P.a₁ * 2 ^ D.N / S8Data.dt P d)) * Real.exp (hA * ‖s D.N‖) +
        Real.exp (K - hA * (P.a₁ * 2 ^ D.N / S8Data.dt P d)) * Real.exp (hA * ‖u D.N‖) := by
      rcases hbad with h | h
      · have := Z8c_one_le (c := K) hA0 h
        linarith [mul_pos (Real.exp_pos (K - hA * (P.a₁ * 2 ^ D.N / S8Data.dt P d)))
          (Real.exp_pos (hA * ‖s D.N‖))]
      · have := Z8c_one_le (c := K) hA0 h
        linarith [mul_pos (Real.exp_pos (K - hA * (P.a₁ * 2 ^ D.N / S8Data.dt P d)))
          (Real.exp_pos (hA * ‖u D.N‖))]
    linarith
  · have hnb : ¬ (S8Data.ratio P d D.p D.N > P.a₂ ∨ ‖u D.N‖ > P.a₁ * 2 ^ D.N / S8Data.dt P d ∨
        ‖s D.N‖ > P.a₁ * 2 ^ D.N / S8Data.dt P d) := by tauto
    have hnu : Z8b_nuG D P u s = sInf (Z8c_S D P u s) := by
      unfold Z8b_nuG; rw [if_neg hnb]; rfl
    have hνN : sInf (Z8c_S D P u s) ≤ D.N := Z8c_sInf_le fun m hm => hm.2.1
    have hg : Z8b_gammaG D P u s = 10 * P.lam * 2 ^ sInf (Z8c_S D P u s) := by
      unfold Z8b_gammaG; rw [hnu, if_pos hνN]
    rw [hg]
    set ν := sInf (Z8c_S D P u s) with hν
    rcases le_or_gt ν (M + 1) with hm | hm
    · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by positivity)) (by positivity)
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hε)
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
      nlinarith
    · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
      have hnot : ν - 1 ∉ Z8c_S D P u s := Nat.notMem_of_lt_sInf (by omega)
      have hex : ∃ n, ν - 1 ≤ n ∧ n ≤ D.N ∧ ¬ (‖s n‖ ≤ P.a₁ * 2 ^ n / S8Data.dt P d ∧
          ‖u n‖ ≤ P.a₁ * (2 : ℝ) ^ ((1 - P.v) * ((ν - 1 : ℕ) : ℝ) + P.v * n) /
            S8Data.dt P d) := by
        by_contra hc
        push_neg at hc
        exact hnot ⟨by omega, by omega, hrat _ (by omega), fun n h1 h2 =>
          ⟨(hc n h1 h2).1, (hc n h1 h2).2⟩⟩
      obtain ⟨n, hn1, hn2, hn3⟩ := hex
      have key : Real.exp (ε * (10 * P.lam * 2 ^ ν)) ≤
          Real.exp (ε * (10 * P.lam * 2 ^ ν) - hA * (P.a₁ * 2 ^ n / S8Data.dt P d)) *
              Real.exp (hA * ‖s n‖) +
            Real.exp (ε * (10 * P.lam * 2 ^ ν) - hC (ν - 1) n * (P.a₁ * (2 : ℝ) ^
                ((1 - P.v) * ((ν - 1 : ℕ) : ℝ) + P.v * n) / S8Data.dt P d)) *
              Real.exp (hC (ν - 1) n * ‖u n‖) := by
        by_cases hs : ‖s n‖ ≤ P.a₁ * 2 ^ n / S8Data.dt P d
        · have hu := lt_of_not_ge fun h => hn3 ⟨hs, h⟩
          have := Z8c_one_le (c := ε * (10 * P.lam * 2 ^ ν)) (hC0 (ν - 1) n) hu
          linarith [mul_pos (Real.exp_pos (ε * (10 * P.lam * 2 ^ ν) -
            hA * (P.a₁ * 2 ^ n / S8Data.dt P d))) (Real.exp_pos (hA * ‖s n‖))]
        · have := Z8c_one_le (c := ε * (10 * P.lam * 2 ^ ν)) hA0 (lt_of_not_ge hs)
          linarith [mul_pos (Real.exp_pos (ε * (10 * P.lam * 2 ^ ν) - hC (ν - 1) n *
            (P.a₁ * (2 : ℝ) ^ ((1 - P.v) * ((ν - 1 : ℕ) : ℝ) + P.v * n) / S8Data.dt P d)))
            (Real.exp_pos (hC (ν - 1) n * ‖u n‖))]
      refine key.trans (le_trans ?_ (Finset.single_le_sum ?_
        (Finset.mem_Ico.2 (⟨?_, ?_⟩ : M + 2 ≤ ν ∧ ν < D.N + 1))))
      · have hmem : n ∈ Finset.Ico (ν - 1) (D.N + 1) := Finset.mem_Ico.2 ⟨hn1, by omega⟩
        exact Finset.single_le_sum (fun i _ => (by positivity : (0 : ℝ) ≤ _)) hmem
      · intro m _; exact Finset.sum_nonneg fun n _ => by positivity
      · omega
      · omega

/-! ## Lemma 8.2: exponential moments of masked block sums -/

/-- `Z6f_blockMom` (part 1) when only the laws indexed by `B` are standard summands. -/
theorem Z8c_blockMom {N : ℕ} (ν : ℕ → Measure (Vec d)) [hP : ∀ k, IsProbabilityMeasure (ν k)]
    {τ' : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ') (B : Finset ℕ) (hS : ∀ k ∈ B, StdSummand d τ' (ν k))
    (c : ℝ) (hB : (B.card : ℝ) ≤ c) (h : ℝ) (h0 : 0 ≤ h) (hh : h * τ' < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (h * ‖∑ i ∈ B, ext0 x i‖)) ∂(piLaws N ν) ≤
      ENNReal.ofReal (2 * d * Real.exp (h ^ 2 * c)) := by
  set F' : Fin (2 ^ N) → Measure (Vec d) := fun i =>
    if (i : ℕ) ∈ B then ν i else Measure.dirac 0 with hF'
  have hA' : ∀ i, ClassA d τ' (F' i) := by
    intro i; simp only [hF']; split_ifs with hi
    · exact (hS i hi).1
    · exact Z6f_dirac_classA hτ.le
  have hm' : ∀ i, HasMeanZero (F' i) := by
    intro i; simp only [hF']; split_ifs with hi
    · exact (hS i hi).2.1
    · intro j; simp [integral_dirac]
  have : ∀ i, IsProbabilityMeasure (F' i) := fun i => (hA' i).2.1
  have hmap : (piLaws N ν).map (Z6f_TB B) = Measure.pi F' := by
    have e : Z6f_TB (d := d) (N := N) B = fun (x : Fin (2 ^ N) → Vec d) (i : Fin (2 ^ N)) =>
        (if (i : ℕ) ∈ B then (id : Vec d → Vec d) else fun _ => 0) (x i) := by
      funext x i; unfold Z6f_TB; split_ifs <;> rfl
    rw [e, piLaws, Measure.pi_map_pi (fun i => by split_ifs <;> fun_prop)]
    congr 1; funext i; simp only [hF']; split_ifs
    · exact Measure.map_id
    · rw [Measure.map_const, measure_univ, one_smul]
  have hcov : ∀ v, enorm2 v = 1 → (∑ i, covQuad (F' i) v) ≤ c := by
    intro v hv
    have e : ∀ i, covQuad (F' i) v = if (i : ℕ) ∈ B then 1 else 0 := by
      intro i; simp only [hF']; split_ifs with hi
      · obtain ⟨_, _, φ, hφ, _⟩ := (hS i hi).1
        rw [Z6b_covQuad_id hφ (hS i hi).2.1 (hS i hi).2.2, hv, one_pow]
      · simp [covQuad, integral_dirac, dot]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_boole]
    refine le_trans ?_ hB
    norm_cast
    refine Finset.card_le_card_of_injOn (fun i : Fin (2 ^ N) => (i : ℕ)) ?_ ?_
    · intro a ha; simpa using ha
    · intro a _ b _ h; exact Fin.ext h
  have hL := lemma_2_11 d (2 ^ N) τ' F' hd hτ hA' hm'
  dsimp only at hL
  have hlam := Z6f_lamMax_le hd _ c hcov
  have := hL.1 h h0 hh
  rw [← hmap, lintegral_map (Z6f_meas_sumN h) (Z6f_TB_meas B)] at this
  simp only [Z6f_sum_TB_all] at this
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

theorem Z8c_atom {N : ℕ} (ν : ℕ → Measure (Vec d)) [∀ k, IsProbabilityMeasure (ν k)]
    {τ' : ℝ} (hd : 1 ≤ d) (hτ : 0 < τ') (B : Finset ℕ) (hS : ∀ k ∈ B, StdSummand d τ' (ν k))
    (c' : ℝ) (hB : (B.card : ℝ) ≤ c') (c h : ℝ) (h0 : 0 ≤ h) (hh : h * τ' < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp c * Real.exp (h * ‖∑ i ∈ B, ext0 x i‖)) ∂(piLaws N ν) ≤
      ENNReal.ofReal (Real.exp c * (2 * d * Real.exp (h ^ 2 * c'))) := by
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos c).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact Z8c_blockMom ν hd hτ B hS c' hB h h0 hh

/-! ## Lemma 8.2: index sets, representation, summation -/

theorem Z8c_rat_lt (a₂ τ : ℝ) (d p : ℕ) (ha : 0 < a₂) :
    ∀ m, sec8M a₂ τ d p + 1 ≤ m → τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((m : ℝ) - p) < a₂ := by
  intro m hm
  by_contra h
  push_neg at h
  have := le_csSup (Z8c_sec8M_bdd a₂ τ d p ha) (show m ∈ {m : ℕ | a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * p /
    (2 : ℝ) ^ ((m : ℝ) - p)} from h)
  unfold sec8M at hm
  omega

def Z8c_Bu (p j n : ℕ) : Finset ℕ :=
  (Finset.Ico (lIdx n j * 2 ^ n) ((lIdx n j + 1) * 2 ^ n)).filter fun i => ¬ 2 ^ p ∣ i

def Z8c_Bs (p j n : ℕ) : Finset ℕ :=
  (Finset.Ico j (S8Data.kIdx n j * 2 ^ n)).filter fun i => ¬ 2 ^ p ∣ i

def Z8c_uB {N : ℕ} (p j : ℕ) (x : Fin (2 ^ N) → Vec d) (n : ℕ) : Vec d :=
  ∑ i ∈ Z8c_Bu p j n, ext0 x i

def Z8c_sB {N : ℕ} (p j : ℕ) (x : Fin (2 ^ N) → Vec d) (n : ℕ) : Vec d :=
  ∑ i ∈ Z8c_Bs p j n, ext0 x i

theorem Z8c_repU (p N j n : ℕ) (x : Fin (2 ^ N) → Vec d) :
    blockSum (Z8b_Wm p N x) n (lIdx n j) = Z8c_uB p j x n := by
  unfold blockSum Z8b_Wm Z8c_uB Z8c_Bu
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

theorem Z8c_repS (p N j n : ℕ) (x : Fin (2 ^ N) → Vec d) (hj : 1 ≤ j) :
    partialSum (Z8b_Wm p N x) (S8Data.kIdx n j * 2 ^ n) - partialSum (Z8b_Wm p N x) j =
      Z8c_sB p j x n := by
  unfold partialSum Z8c_sB Z8c_Bs
  rw [← Finset.sum_Ico_eq_sub _ (Z8b_kIdx_ge n j hj), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Z8b_Wm
  split_ifs <;> simp_all

theorem Z8c_card_u (p j n : ℕ) : ((Z8c_Bu p j n).card : ℝ) ≤ 2 ^ n := by
  have h : (Z8c_Bu p j n).card ≤ 2 ^ n := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
  exact_mod_cast h

theorem Z8c_card_s (p j n : ℕ) (hj : 1 ≤ j) : ((Z8c_Bs p j n).card : ℝ) ≤ 2 ^ n := by
  have h : (Z8c_Bs p j n).card ≤ 2 ^ n := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    have := Z8b_kIdx_lt n j hj
    generalize S8Data.kIdx n j * 2 ^ n = q at this ⊢
    generalize (2 : ℕ) ^ n = r at this ⊢
    omega
  exact_mod_cast h

theorem Z8c_mU {N : ℕ} (p j n : ℕ) (c h : ℝ) :
    Measurable fun x : Fin (2 ^ N) → Vec d => Real.exp c * Real.exp (h * ‖Z8c_uB p j x n‖) :=
  measurable_const.mul ((Finset.measurable_sum _ fun i _ =>
    ZQ_measurable_ext0 i).norm.const_mul h).exp

theorem Z8c_mS {N : ℕ} (p j n : ℕ) (c h : ℝ) :
    Measurable fun x : Fin (2 ^ N) → Vec d => Real.exp c * Real.exp (h * ‖Z8c_sB p j x n‖) :=
  measurable_const.mul ((Finset.measurable_sum _ fun i _ =>
    ZQ_measurable_ext0 i).norm.const_mul h).exp

theorem Z8c_geomI {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ n ∈ Finset.Ico a b, r ^ (n - a) ≤ 1 / (1 - r) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  rw [Finset.range_eq_Ico]
  have := geom_sum_Ico_le_of_lt_one hr0 hr1 (m := 0) (n := b - a)
  rwa [pow_zero] at this

theorem Z8c_geomO (M N : ℕ) :
    ∑ m ∈ Finset.Ico (M + 2) (N + 1), (1 / 2 : ℝ) ^ (m - 1) ≤ 2 * (1 / 2) ^ (M + 1) := by
  have e : ∀ m ∈ Finset.Ico (M + 2) (N + 1), (1 / 2 : ℝ) ^ (m - 1) = 2 * (1 / 2) ^ m := by
    intro m hm
    have : m = (m - 1) + 1 := by have := (Finset.mem_Ico.1 hm).1; omega
    conv_rhs => rw [this, pow_succ]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have := geom_sum_Ico_le_of_lt_one (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (m := M + 2) (n := N + 1)
  have e2 : (1 / 2 : ℝ) ^ (M + 2) / (1 - 1 / 2) = (1 / 2) ^ (M + 1) := by rw [pow_succ]; ring
  rw [e2] at this
  linarith

theorem Z8c_expmul (c e : ℝ) (d : ℕ) :
    Real.exp c * (2 * d * Real.exp e) = 2 * d * Real.exp (c + e) := by
  rw [Real.exp_add]; ring

theorem Z8c_le2d {c e : ℝ} (d : ℕ) (h : c + e ≤ 0) :
    Real.exp c * (2 * d * Real.exp e) ≤ 2 * d := by
  rw [Z8c_expmul]
  have := Real.exp_le_one_iff.2 h
  have h0 : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith

theorem Z8c_term (a₁ dt lam ε v : ℝ) (d m n : ℕ) (hdt : 0 < dt) (ha₁ : 0 < a₁)
    (hεa : ε * lam = (a₁ / dt) ^ 2 / 512) (hv1 : 1 / 2 < v) (hv2 : v ≤ 1)
    (hm : 1 ≤ m) (hmn : m - 1 ≤ n) :
    Real.exp (ε * (10 * lam * 2 ^ m) - a₁ / dt / 2 * (a₁ * 2 ^ n / dt)) *
        (2 * d * Real.exp ((a₁ / dt / 2) ^ 2 * 2 ^ n)) +
      Real.exp (ε * (10 * lam * 2 ^ m) -
          a₁ / dt / 2 * (2 : ℝ) ^ ((1 - v) * (((m - 1 : ℕ) : ℝ) - n)) *
          (a₁ * (2 : ℝ) ^ ((1 - v) * ((m - 1 : ℕ) : ℝ) + v * n) / dt)) *
        (2 * d * Real.exp ((a₁ / dt / 2 * (2 : ℝ) ^ ((1 - v) * (((m - 1 : ℕ) : ℝ) - n))) ^ 2 *
          2 ^ n))
      ≤ 32 * d / (a₁ / dt) ^ 2 * (1 / 2) ^ (m - 1) *
          (1 / (2 : ℝ) ^ (2 * v - 1)) ^ (n - (m - 1)) := by
  set a := a₁ / dt with ha_def
  have ha : 0 < a := div_pos ha₁ hdt
  set m' := m - 1 with hm'
  set t := n - m' with ht
  set E := (2 : ℝ) ^ ((1 - v) * ((m' : ℝ) - n)) with hE_def
  set β := (2 : ℝ) ^ (2 * v - 1) with hβ_def
  have hβ1 : 1 ≤ β := Real.one_le_rpow (by norm_num) (by linarith)
  have hE0 : 0 < E := Real.rpow_pos_of_pos two_pos _
  have hmn' : (m' : ℝ) ≤ n := by exact_mod_cast hmn
  have hE1 : E ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have e2m : (2 : ℝ) ^ m = 2 * 2 ^ m' := by
    rw [← pow_succ']; congr 1; omega
  have hw : (2 : ℝ) ^ ((1 - v) * (m' : ℝ) + v * n) = E * 2 ^ n := by
    rw [hE_def, ← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]; congr 1; ring
  have hE2 : E ^ 2 * 2 ^ n = 2 ^ m' * β ^ t := by
    rw [hE_def, hβ_def, ← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 m',
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    rw [ht, Nat.cast_sub hmn]; push_cast; ring
  have hβt : 1 ≤ β ^ t := one_le_pow₀ hβ1
  have hpos : 0 < (2 : ℝ) ^ m' * β ^ t := by positivity
  set Y := a ^ 2 * ((2 : ℝ) ^ m' * β ^ t) / 8 with hY
  have hY0 : 0 < Y := by positivity
  have hεm : ε * (10 * lam * 2 ^ m) = 20 * (a ^ 2 / 512) * 2 ^ m' := by
    rw [e2m, ← hεa]; ring
  have h2m : (2 : ℝ) ^ m' ≤ 2 ^ m' * β ^ t := le_mul_of_one_le_right (by positivity) hβt
  have hn2 : (2 : ℝ) ^ m' * β ^ t ≤ 2 ^ n := by
    rw [← hE2]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hE0.le hE1)
  have hx1 : a₁ * 2 ^ n / dt = a * 2 ^ n := by rw [ha_def]; ring
  have hx2 : a₁ * (2 : ℝ) ^ ((1 - v) * (m' : ℝ) + v * n) / dt = a * (E * 2 ^ n) := by
    rw [hw, ha_def]; ring
  have hA2 := mul_le_mul_of_nonneg_left hn2 (sq_nonneg a)
  have hA3 := mul_le_mul_of_nonneg_left h2m (sq_nonneg a)
  have hA4 : 0 ≤ a ^ 2 * ((2 : ℝ) ^ m' * β ^ t) := by positivity
  have hA5 : a ^ 2 * (E ^ 2 * 2 ^ n) = a ^ 2 * ((2 : ℝ) ^ m' * β ^ t) := by rw [hE2]
  have k1 : Real.exp (ε * (10 * lam * 2 ^ m) - a / 2 * (a₁ * 2 ^ n / dt)) *
      (2 * d * Real.exp ((a / 2) ^ 2 * 2 ^ n)) ≤ 2 * d * Real.exp (-Y) := by
    rw [Z8c_expmul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [hεm, hx1, hY]
    nlinarith
  have k2 : Real.exp (ε * (10 * lam * 2 ^ m) - a / 2 * E * (a₁ * (2 : ℝ) ^ ((1 - v) * (m' : ℝ) +
      v * n) / dt)) * (2 * d * Real.exp ((a / 2 * E) ^ 2 * 2 ^ n)) ≤ 2 * d * Real.exp (-Y) := by
    rw [Z8c_expmul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [hεm, hx2, hY]
    nlinarith
  have k3 : Real.exp (-Y) ≤ 1 / Y := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hY0 (by linarith [Real.add_one_le_exp Y])
  have hd0 : (0 : ℝ) ≤ d := by positivity
  calc _ ≤ 2 * d * Real.exp (-Y) + 2 * d * Real.exp (-Y) := add_le_add k1 k2
    _ ≤ 4 * d * (1 / Y) := by nlinarith
    _ = _ := by
      rw [hY, one_div_pow, one_div_pow]
      field_simp
      ring

/-! ## Lemma 8.2: lintegral bookkeeping -/

theorem Z8c_lint_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) {A B : ENNReal}
    (h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ A) (h2 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ B) :
    ∫⁻ x, ENNReal.ofReal (f x + g x) ∂μ ≤ A + B := by
  have e : ∀ x, ENNReal.ofReal (f x + g x) = ENNReal.ofReal (f x) + ENNReal.ofReal (g x) :=
    fun x => ENNReal.ofReal_add (hf0 x) (hg0 x)
  simp_rw [e]
  rw [lintegral_add_left hf.ennreal_ofReal]
  exact add_le_add h1 h2

theorem Z8c_lint_sumR {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i)) (hf0 : ∀ i x, 0 ≤ f i x) {b : ι → ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (h : ∀ i ∈ s, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ ≤ ENNReal.ofReal (b i)) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, f i x) ∂μ ≤ ENNReal.ofReal (∑ i ∈ s, b i) := by
  have e : ∀ x, ENNReal.ofReal (∑ i ∈ s, f i x) = ∑ i ∈ s, ENNReal.ofReal (f i x) :=
    fun x => ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 i x
  simp_rw [e]
  rw [lintegral_finsetSum _ fun i _ => (hf i).ennreal_ofReal,
    ENNReal.ofReal_sum_of_nonneg fun i _ => hb0 i]
  exact Finset.sum_le_sum h

theorem Z8c_lint_const {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (c : ℝ) : ∫⁻ _x, ENNReal.ofReal c ∂μ ≤ ENNReal.ofReal c := by
  rw [lintegral_const, measure_univ, mul_one]

theorem Z8c_ofReal_add_le {a b c : ℝ} (h : a + b ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a + ENNReal.ofReal b ≤ ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_add ha hb]; exact ENNReal.ofReal_le_ofReal h

theorem Z8c_ofReal4 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal a + ENNReal.ofReal b + ((ENNReal.ofReal c + ENNReal.ofReal c) +
      (ENNReal.ofReal c + ENNReal.ofReal c)) = ENNReal.ofReal (a + b + 4 * c) := by
  have h2 : 0 ≤ c + c := add_nonneg hc hc
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add hc hc, ← ENNReal.ofReal_add h2 h2,
    ← ENNReal.ofReal_add (add_nonneg ha hb) (add_nonneg h2 h2)]
  congr 1; ring

/-! ## Lemma 8.2 -/

theorem Z8c_madd {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x + g x := hf.add hg

/-- **Lemma 8.2** (p. 96), (8.74), with `ε = a₁² / (512 λ d³ τ²)` (8.73).

FAITHFULNESS NOTE: as for `lemma_8_1`; `a₃` is quantified after `a₁, a₂` (which themselves
depend only on `v`). -/
theorem _root_.Zaitsev.lemma_8_2 :
    ∀ (H : SmoothH) (v : ℝ), 5 / 8 ≤ v → v < 2 / 3 →
      ∃ ab : ℝ, 0 < ab ∧ ∀ a₁ a₂ : ℝ, 0 < a₁ → a₁ ≤ ab → 0 < a₂ → a₂ ≤ ab → a₂ ≤ a₁ ^ 2 →
        ∃ a₃ : ℝ, 0 < a₃ ∧
        ∀ (d : ℕ) (τ lam : ℝ) (F E : ℕ → Measure (Vec d)), Sec8Hyp d τ lam F E →
        ∀ D : S8Data d, D.p = sec8p v a₁ lam τ d →
          D.N = sec8M a₂ τ d D.p + D.K * D.p → 1 ≤ D.K → D.Valid H F E →
          let P : S8Par := ⟨v, a₁, a₂, lam, τ⟩
          let ε := a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2)
          ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ D.N →
            ∫⁻ y, ENNReal.ofReal (Real.exp (ε * D.gammaN P (ext0 y) j))
                ∂(piLaws D.N fun k => Psi H (E k)) ≤
              ENNReal.ofReal (Real.exp
                (a₃ * D.p * (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v))) := by
  intro H v hv1 hv2
  refine ⟨1, one_pos, fun a₁ a₂ ha1 ha1b ha2 ha2b ha12 => ?_⟩
  have hv0 : 0 < v := by linarith
  set Cp : ℝ := 16 + 2 * (4 / a₁) ^ (1 / v) with hCp
  have hCp0 : 0 ≤ Cp := by positivity
  set k := a₁ ^ 2 / (512 * a₂) with hk
  have hk0 : 0 ≤ k := by positivity
  have hβ1 : 1 < (2 : ℝ) ^ (2 * v - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hβ' : 0 < 1 - 1 / (2 : ℝ) ^ (2 * v - 1) := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hβ1
  set Cβ : ℝ := 1 / (1 - 1 / (2 : ℝ) ^ (2 * v - 1)) with hCβ
  have hCβ0 : 0 ≤ Cβ := by rw [hCβ]; exact (one_div_pos.2 hβ').le
  refine ⟨20 * k * Cp + (64 * Cβ + 8), by positivity, ?_⟩
  intro d τ lam F E hH D hp hN hK hV P ε j hj1 hj
  have hεdef : ε = a₁ ^ 2 / (512 * lam * (d : ℝ) ^ 3 * τ ^ 2) := rfl
  have hPl : P.lam = lam := rfl
  have hPa : P.a₁ = a₁ := rfl
  have hPv : P.v = v := rfl
  have hPdt : S8Data.dt P d = (d : ℝ) ^ ((3 : ℝ) / 2) * τ := rfl
  have hPrat : ∀ m : ℕ, S8Data.ratio P d D.p m =
      τ ^ 2 * (d : ℝ) ^ 3 * D.p / (2 : ℝ) ^ ((m : ℝ) - D.p) := fun m => rfl
  have hPa2 : P.a₂ = a₂ := rfl
  clear_value P ε Cp k Cβ
  obtain ⟨hd, hτ, hl, hkk⟩ := hH
  have hF : ∀ k, IsProbabilityMeasure (F k) := fun k => (hkk k).1.1.2.1
  have hE : ∀ k, IsProbabilityMeasure (E k) := fun k => (hkk k).2.1.2.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hτ0 : (0 : ℝ) < τ := by linarith
  have hl0 : (0 : ℝ) < lam := by linarith
  have hdt : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) * τ := mul_pos (Real.rpow_pos_of_pos hd0 _) hτ0
  have hd32 : 1 ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hd1 (by norm_num)
  have hlt : 1 ≤ lam * τ := one_le_mul_of_one_le_of_one_le hl hτ
  have hX : 1 ≤ lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ := by
    have := mul_le_mul hd32 hlt zero_le_one (by positivity)
    linarith only [this]
  set X1 := (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 / v) with hX1def
  have hv1' : (1 : ℝ) ≤ 1 / v := one_le_one_div hv0 (by linarith)
  have hXX : lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ ≤ X1 := by
    calc _ = (lam * (d : ℝ) ^ ((3 : ℝ) / 2) * τ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ X1 := Real.rpow_le_rpow_of_exponent_le hX hv1'
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hdX : (d : ℝ) ≤ X1 := by
    have := mul_le_mul_of_nonneg_left hlt (Real.rpow_nonneg hd0.le ((3 : ℝ) / 2))
    linarith only [hdd, this, hXX]
  have h2p := Z8c_twop v a₁ lam τ d hv0 ha1 hX hdt
  rw [← hCp, ← hX1def] at h2p
  clear_value X1
  obtain ⟨hp4, -⟩ := Z8b_sec8p v a₁ lam τ d hv0 ha1 hdt
  rw [← hp] at hp4 h2p
  have hpR : (4 : ℝ) ≤ D.p := by exact_mod_cast hp4
  have hTa : a₂ ≤ τ ^ 2 * (d : ℝ) ^ 3 * D.p := by
    have : (1 : ℝ) ≤ τ ^ 2 * (d : ℝ) ^ 3 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hτ) (one_le_pow₀ hd1)
    have h2 := mul_le_mul this (show (1 : ℝ) ≤ D.p by linarith only [hpR]) zero_le_one
      (by positivity)
    linarith only [ha2b, h2]
  set M := sec8M a₂ τ d D.p with hMdef
  have hM2 := Z8c_twoM a₂ τ d D.p ha2 hTa
  have hpM : D.p ≤ M := Z8b_sec8M a₂ τ d D.p ha2 hTa
  have hMN : M + 1 ≤ D.N := by
    have : D.p ≤ D.K * D.p := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hpN : D.p ≤ D.N := by omega
  have hratlt := Z8c_rat_lt a₂ τ d D.p ha2
  have hrat : ∀ m, M + 1 ≤ m → S8Data.ratio P d D.p m ≤ P.a₂ := fun m hm => by
    rw [hPrat, hPa2]; exact (hratlt m hm).le
  -- the quantity `a = a₁ / (d^{3/2} τ)`
  have hd3 : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast hd0.le]; norm_num
  have haP : 0 < P.a₁ := hPa ▸ ha1
  have hdtP : 0 < S8Data.dt P d := hPdt ▸ hdt
  have haa0 : 0 < P.a₁ / S8Data.dt P d := div_pos haP hdtP
  have haa1 : P.a₁ / S8Data.dt P d * τ ≤ 1 := by
    rw [hPa, hPdt, div_mul_eq_mul_div, div_le_one hdt]
    have h1 := mul_le_mul_of_nonneg_right ha1b hτ0.le
    have h2 := mul_le_mul_of_nonneg_right hd32 hτ0.le
    linarith
  have haa2 : P.a₁ / S8Data.dt P d ≤ 1 :=
    (le_mul_of_one_le_right haa0.le hτ).trans haa1
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hεa : ε * P.lam = (P.a₁ / S8Data.dt P d) ^ 2 / 512 := by
    rw [hεdef, hPl, hPa, hPdt, div_pow, mul_pow, hd3]; field_simp
  have hεa' : ε ≤ (P.a₁ / S8Data.dt P d) ^ 2 / 512 := by
    calc ε = ε * 1 := (mul_one ε).symm
      _ ≤ ε * P.lam := mul_le_mul_of_nonneg_left (hPl ▸ hl) hε0.le
      _ = _ := hεa
  have hA2 : (P.a₁ / S8Data.dt P d) ^ 2 ≤ 1 := pow_le_one₀ haa0.le haa2
  have hε2 : ε ^ 2 ≤ (P.a₁ / S8Data.dt P d) ^ 2 / 512 / 512 := by
    have h1 : ε ≤ 1 / 512 := by linarith only [hεa', hA2]
    have := mul_le_mul hεa' h1 hε0.le (by positivity)
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ _ := this
      _ = _ := by ring
  have hετ : 4 * ε * τ < 1 := by
    have h1 : ε * τ ≤ (P.a₁ / S8Data.dt P d) ^ 2 / 512 * τ :=
      mul_le_mul_of_nonneg_right hεa' hτ0.le
    have h2 : (P.a₁ / S8Data.dt P d) ^ 2 * τ ≤ 1 := by
      calc _ = (P.a₁ / S8Data.dt P d) * (P.a₁ / S8Data.dt P d * τ) := by ring
        _ ≤ 1 * 1 := mul_le_mul haa2 haa1 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    linarith only [h1, h2]
  have haM : 1 ≤ (P.a₁ / S8Data.dt P d) ^ 2 * 2 ^ (M + 1) := by
    have h := hratlt (M + 1) le_rfl
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, div_div_eq_mul_div,
      div_lt_iff₀ (by positivity)] at h
    have h2 := mul_le_mul_of_nonneg_right ha12 (by positivity : (0 : ℝ) ≤ 2 ^ (M + 1))
    have h3 : (1 : ℝ) ≤ D.p * 2 ^ D.p := one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by norm_num))
    have h4 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ τ ^ 2 * (d : ℝ) ^ 3) h3
    rw [hPa, hPdt, div_pow, mul_pow, hd3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [h, h2, h4]
  have hεl : ε * P.lam * 2 ^ M ≤ k * D.p * 2 ^ D.p := by
    rw [hεa, hPa, hPdt, div_pow, mul_pow, hd3, hk]
    rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e2 : a₁ ^ 2 / (512 * a₂) * D.p * 2 ^ D.p * ((d : ℝ) ^ 3 * τ ^ 2 * 512) =
        a₁ ^ 2 * (τ ^ 2 * (d : ℝ) ^ 3 * D.p * 2 ^ D.p) / a₂ := by field_simp
    rw [e2, le_div_iff₀ ha2]
    calc a₁ ^ 2 * 2 ^ M * a₂ = a₁ ^ 2 * (a₂ * 2 ^ M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM2 (sq_nonneg _)
  have hCle : ∀ m' n : ℕ, m' ≤ n → (2 : ℝ) ^ ((1 - P.v) * ((m' : ℝ) - n)) ≤ 1 := by
    intro m' n h
    have : (m' : ℝ) ≤ n := by exact_mod_cast h
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (by rw [hPv]; linarith) (by linarith))
  have hCτ : ∀ m' n : ℕ, m' ≤ n →
      P.a₁ / S8Data.dt P d / 2 * (2 : ℝ) ^ ((1 - P.v) * ((m' : ℝ) - n)) * τ < 1 := by
    intro m' n h
    have h3 := mul_le_mul haa1 (hCle m' n h) (Real.rpow_nonneg (by norm_num) _) zero_le_one
    linarith only [h3]
  have hAτ : P.a₁ / S8Data.dt P d / 2 * τ < 1 := by linarith only [haa1]
  -- the law of the level-0 output
  have hPs : ∀ k, IsProbabilityMeasure (Psi H (E k)) := fun k => by
    haveI := hE k; infer_instance
  obtain ⟨hSG, hSF⟩ := hV 0 (Nat.zero_le _)
  have hsrc : D.srcLaw H E 0 = fun k => Psi H (E k) := by funext k; simp [S8Data.srcLaw]
  have htgt : D.tgtLaw H F E 0 = fun k => if k % 2 ^ D.p = 0 then Psi H (E k) else F k := by
    funext k; simp [S8Data.tgtLaw, show 0 < D.K by omega]
  rw [Z8a_e0, hsrc] at hSG
  rw [Z8a_e0, htgt] at hSF
  set T := schemeMap (D.SG 0) (D.SF 0) D.N with hTdef
  have hTlaw : (piLaws D.N fun k => Psi H (E k)).map T =
      piLaws D.N (fun k => if k % 2 ^ D.p = 0 then Psi H (E k) else F k) :=
    claim_5_0 d D.N _ (fun k => Psi H (E k)) (fun k => by split_ifs; exact hPs k; exact hF k)
      hPs (fun k => by haveI := hE k; exact Z8a_psi_ac H (E k)) (D.SF 0) (D.SG 0) hSF hSG
  have hTm : Measurable T := Z8a_measurable_schemeMap (ZQ_good_of hSG) (ZQ_good_of hSF)
  have hγ : ∀ y, D.gammaN P (ext0 y) j =
      Z8b_gammaG D P (Z8c_uB D.p j (T y)) (Z8c_sB D.p j (T y)) := by
    intro y; rw [Z8b_gamma_eq D P y hj1 hj hpN]
    congr 1 <;> funext n
    · exact Z8c_repU D.p D.N j n (T y)
    · exact Z8c_repS D.p D.N j n (T y) hj1
  have hu : ∀ n, Measurable fun x : Fin (2 ^ D.N) → Vec d => Z8c_uB D.p j x n := fun n =>
    Finset.measurable_sum _ fun i _ => ZQ_measurable_ext0 i
  have hs : ∀ n, Measurable fun x : Fin (2 ^ D.N) → Vec d => Z8c_sB D.p j x n := fun n =>
    Finset.measurable_sum _ fun i _ => ZQ_measurable_ext0 i
  have hGm : Measurable fun x : Fin (2 ^ D.N) → Vec d => ENNReal.ofReal (Real.exp
      (ε * Z8b_gammaG D P (Z8c_uB D.p j x) (Z8c_sB D.p j x))) :=
    ((Z8b_meas_gammaG D P _ _ hu hs).const_mul ε).exp.ennreal_ofReal
  simp_rw [hγ]
  rw [← lintegral_map hGm hTm, hTlaw]
  set ν0 : ℕ → Measure (Vec d) := fun k => if k % 2 ^ D.p = 0 then Psi H (E k) else F k
    with hν0
  have hν0p : ∀ k, IsProbabilityMeasure (ν0 k) := fun k => by
    simp only [hν0]; split_ifs; exact hPs k; exact hF k
  have hν0S : ∀ k, ¬ 2 ^ D.p ∣ k → StdSummand d τ (ν0 k) := fun k hk => by
    simp only [hν0]; rw [if_neg (fun h => hk (Nat.dvd_of_mod_eq_zero h))]; exact (hkk k).1
  have hSu : ∀ n, ∀ i ∈ Z8c_Bu D.p j n, StdSummand d τ (ν0 i) := fun n i hi =>
    hν0S i (Finset.mem_filter.1 hi).2
  have hSs : ∀ n, ∀ i ∈ Z8c_Bs D.p j n, StdSummand d τ (ν0 i) := fun n i hi =>
    hν0S i (Finset.mem_filter.1 hi).2
  have hA0 : 0 ≤ P.a₁ / S8Data.dt P d / 2 := by positivity
  have hC0 : ∀ m n : ℕ, 0 ≤ P.a₁ / S8Data.dt P d / 2 * (2 : ℝ) ^ ((1 - P.v) * ((m : ℝ) - n)) :=
    fun m n => mul_nonneg hA0 (Real.rpow_nonneg (by norm_num) _)
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Z8c_pt D P M (Z8c_uB D.p j x)
    (Z8c_sB D.p j x) ε ((P.a₁ / S8Data.dt P d) ^ 2 * 2 ^ D.N / 8) (P.a₁ / S8Data.dt P d / 2)
    (fun m n => P.a₁ / S8Data.dt P d / 2 * (2 : ℝ) ^ ((1 - P.v) * ((m : ℝ) - n)))
    hMN (by omega) hrat hε0.le (hPl ▸ hl0.le) hA0 hC0)).trans ?_
  have h2d : (0 : ℝ) ≤ 2 * d := by positivity
  have h4ε : 0 ≤ 4 * ε := mul_nonneg (by norm_num) hε0.le
  have hNA : 0 ≤ (P.a₁ / S8Data.dt P d) ^ 2 * 2 ^ D.N := by positivity
  have hε2N := mul_le_mul_of_nonneg_right hε2 (by positivity : (0 : ℝ) ≤ 2 ^ D.N)
  have hdivN : P.a₁ * 2 ^ D.N / S8Data.dt P d = P.a₁ / S8Data.dt P d * 2 ^ D.N :=
    mul_div_right_comm _ _ _
  have e44 : ε * (44 * P.lam * 2 ^ D.N) = 44 * (ε * P.lam) * 2 ^ D.N := by ring
  refine le_trans (Z8c_lint_add ?m1 ?n1 ?n2 (Z8c_lint_add (B := ENNReal.ofReal (64 * Cβ * d))
    measurable_const (fun _ => (Real.exp_pos _).le) ?n3 (Z8c_lint_const _) ?SS)
    (Z8c_lint_add ?m2 ?n4 ?n5
      (Z8c_lint_add (A := ENNReal.ofReal (2 * d)) (B := ENNReal.ofReal (2 * d)) ?m3 ?n6 ?n7 ?U1 ?U2)
      (Z8c_lint_add (A := ENNReal.ofReal (2 * d)) (B := ENNReal.ofReal (2 * d))
        ?m4 ?n8 ?n9 ?V1 ?V2))) ?fin
  case m1 =>
    exact Z8c_madd measurable_const (Finset.measurable_sum _ fun m _ =>
    Finset.measurable_sum _ fun n _ => Z8c_madd (Z8c_mS _ _ _ _ _) (Z8c_mU _ _ _ _ _))
  case n1 =>
    exact fun x => add_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by positivity)
  case n2 => exact fun x => by positivity
  case n3 => exact fun x => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by positivity
  case m2 => exact Z8c_madd (Z8c_mU _ _ _ _ _) (Z8c_mS _ _ _ _ _)
  case n4 => exact fun x => by positivity
  case n5 => exact fun x => by positivity
  case m3 => exact Z8c_mU _ _ _ _ _
  case n6 => exact fun x => by positivity
  case n7 => exact fun x => by positivity
  case m4 => exact Z8c_mS _ _ _ _ _
  case n8 => exact fun x => by positivity
  case n9 => exact fun x => by positivity
  case U1 =>
    refine (Z8c_atom ν0 hd hτ0 (Z8c_Bu D.p j D.N) (hSu _) _ (Z8c_card_u _ _ _) _ _
      h4ε hετ).trans (ENNReal.ofReal_le_ofReal (Z8c_le2d d ?_))
    rw [e44, hεa]; linarith only [hε2N, hNA]
  case U2 =>
    refine (Z8c_atom ν0 hd hτ0 (Z8c_Bs D.p j D.N) (hSs _) _ (Z8c_card_s _ _ _ hj1) _ _
      h4ε hετ).trans (ENNReal.ofReal_le_ofReal (Z8c_le2d d ?_))
    rw [e44, hεa]; linarith only [hε2N, hNA]
  case V1 =>
    refine (Z8c_atom ν0 hd hτ0 (Z8c_Bs D.p j D.N) (hSs _) _ (Z8c_card_s _ _ _ hj1) _ _
      hA0 hAτ).trans (ENNReal.ofReal_le_ofReal (Z8c_le2d d ?_))
    rw [hdivN]; linarith only [hNA]
  case V2 =>
    refine (Z8c_atom ν0 hd hτ0 (Z8c_Bu D.p j D.N) (hSu _) _ (Z8c_card_u _ _ _) _ _
      hA0 hAτ).trans (ENNReal.ofReal_le_ofReal (Z8c_le2d d ?_))
    rw [hdivN]; linarith only [hNA]
  case SS =>
    have hr0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * P.v - 1) := by positivity
    have hr1 : 1 / (2 : ℝ) ^ (2 * P.v - 1) < 1 := by
      rw [hPv, div_lt_one (by linarith)]; exact hβ1
    have hv1P : 1 / 2 < P.v := by rw [hPv]; linarith
    have hv2P : P.v ≤ 1 := by rw [hPv]; linarith
    refine le_trans (Z8c_lint_sumR _ (fun m => Finset.measurable_sum _ fun n _ =>
      Z8c_madd (Z8c_mS _ _ _ _ _) (Z8c_mU _ _ _ _ _))
      (fun m x => Finset.sum_nonneg fun n _ => by positivity)
      (b := fun m => 32 * d / (P.a₁ / S8Data.dt P d) ^ 2 * (1 / 2) ^ (m - 1) * Cβ)
      (fun m => mul_nonneg (by positivity) hCβ0) (fun m hm => ?_)) (ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨hm1, -⟩ := Finset.mem_Ico.1 hm
      refine le_trans (Z8c_lint_sumR _ (fun n => Z8c_madd (Z8c_mS _ _ _ _ _) (Z8c_mU _ _ _ _ _))
        (fun n x => by positivity)
        (b := fun n => 32 * d / (P.a₁ / S8Data.dt P d) ^ 2 * (1 / 2) ^ (m - 1) *
          (1 / (2 : ℝ) ^ (2 * P.v - 1)) ^ (n - (m - 1)))
        (fun n => by positivity) (fun n hn => ?_)) (ENNReal.ofReal_le_ofReal ?_)
      · obtain ⟨hn1, -⟩ := Finset.mem_Ico.1 hn
        exact le_trans (Z8c_lint_add (Z8c_mS _ _ _ _ _) (fun x => by positivity)
          (fun x => by positivity)
          (Z8c_atom ν0 hd hτ0 (Z8c_Bs D.p j n) (hSs _) _ (Z8c_card_s _ _ _ hj1) _ _ hA0 hAτ)
          (Z8c_atom ν0 hd hτ0 (Z8c_Bu D.p j n) (hSu _) _ (Z8c_card_u _ _ _) _ _ (hC0 _ _)
            (hCτ _ _ hn1)))
          (Z8c_ofReal_add_le (Z8c_term P.a₁ (S8Data.dt P d) P.lam ε P.v d m n hdtP haP hεa
            hv1P hv2P (by omega) hn1) (by positivity) (by positivity))
      · rw [← Finset.mul_sum, hCβ, ← hPv]
        exact mul_le_mul_of_nonneg_left (Z8c_geomI hr0 hr1 _ _) (by positivity)
    · calc ∑ m ∈ Finset.Ico (M + 2) (D.N + 1),
            32 * d / (P.a₁ / S8Data.dt P d) ^ 2 * (1 / 2) ^ (m - 1) * Cβ
          = 32 * d / (P.a₁ / S8Data.dt P d) ^ 2 * Cβ *
              ∑ m ∈ Finset.Ico (M + 2) (D.N + 1), (1 / 2 : ℝ) ^ (m - 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 32 * d / (P.a₁ / S8Data.dt P d) ^ 2 * Cβ * (2 * (1 / 2) ^ (M + 1)) :=
            mul_le_mul_of_nonneg_left (Z8c_geomO M D.N) (mul_nonneg (by positivity) hCβ0)
        _ = 64 * Cβ * d / ((P.a₁ / S8Data.dt P d) ^ 2 * 2 ^ (M + 1)) := by
            rw [one_div_pow]; field_simp; ring
        _ ≤ 64 * Cβ * d := div_le_self (mul_nonneg (mul_nonneg (by norm_num) hCβ0) hd0.le) haM
  case fin =>
    have hC0' : (0 : ℝ) ≤ 64 * Cβ * d := mul_nonneg (mul_nonneg (by norm_num) hCβ0) hd0.le
    rw [Z8c_ofReal4 (Real.exp_pos _).le hC0' h2d]
    refine ENNReal.ofReal_le_ofReal ?_
    have hX1 : 1 ≤ X1 := by linarith only [hX, hXX]
    have hZ : ε * (10 * P.lam * 2 ^ (M + 1)) ≤ 20 * k * Cp * D.p * X1 := by
      have h1 : k * D.p * 2 ^ D.p ≤ k * D.p * (Cp * X1) :=
        mul_le_mul_of_nonneg_left h2p (mul_nonneg hk0 (Nat.cast_nonneg _))
      have e : ε * (10 * P.lam * 2 ^ (M + 1)) = 20 * (ε * P.lam * 2 ^ M) := by
        rw [pow_succ]; ring
      rw [e]; linarith only [hεl, h1]
    have hW : (64 * Cβ + 8) * d ≤ (64 * Cβ + 8) * (D.p * X1) :=
      mul_le_mul_of_nonneg_left (le_trans hdX (le_mul_of_one_le_left (by linarith only [hX1])
        (by linarith only [hpR]))) (by linarith only [hCβ0])
    have hZ0 : 0 ≤ 20 * k * Cp * D.p * X1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk0) hCp0)
        (Nat.cast_nonneg _)) (by linarith only [hX1])
    have hW0 : 0 ≤ (64 * Cβ + 8) * (d : ℝ) := mul_nonneg (by linarith only [hCβ0]) hd0.le
    have hexp := Real.exp_le_exp.2 hZ
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((64 * Cβ + 8) * (d : ℝ)))
      (Real.exp_pos (20 * k * Cp * D.p * X1)).le
    have h2 := mul_le_mul_of_nonneg_right (Real.one_le_exp hZ0) hW0
    calc Real.exp (ε * (10 * P.lam * 2 ^ (M + 1))) + 64 * Cβ * d + 4 * (2 * d)
        ≤ Real.exp (20 * k * Cp * D.p * X1) * Real.exp ((64 * Cβ + 8) * (d : ℝ)) := by
          linarith only [hexp, h1, h2]
      _ = Real.exp (20 * k * Cp * D.p * X1 + (64 * Cβ + 8) * (d : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hW])

end Zaitsev.Proved
