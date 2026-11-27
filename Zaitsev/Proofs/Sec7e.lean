import Zaitsev.Proofs.Sec7d

/-!
# Zaitsev (1998), Section 7 (part e): the top single-block law (7.3) and Lemma 7.2

Helpers are prefixed `Z7e_`.  See `Sec7_notes.md` (section `Sec7e.lean`).
The top marginal laws `L((U*_{N,0})^{(i+1)})` are expressed as `Z6e_PL P N 0` (first `i+1 ≤ d`
coordinates of the joined vector), so that `Z7_hyp215` applies verbatim at `n = N, k = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

theorem Z7e_jtop {d N j : ℕ} (hj : j ≤ d + d) (hjd : j ≤ d) (x : Fin (2 ^ N) → Vec d) :
    (Z6e_jmap N 0 x) ∘ Fin.castLE hj = (blockSum (ext0 x) N 0) ∘ Fin.castLE hjd := by
  funext a
  simp only [Function.comp_apply, Z6e_jmap, Z6e_join, Z6e_pi, Fin.coe_castLE]
  have ha : (a : ℕ) < d := lt_of_lt_of_le a.isLt hjd
  rw [if_pos ha, dif_pos ha]
  rfl

/-- the top marginal laws as `Z6e_PL` at `(N, 0)`. -/
theorem Z7e_PL_top {d N j : ℕ} (P : Measure (Fin (2 ^ N) → Vec d)) (hj : j ≤ d + d)
    (hjd : j ≤ d) :
    Z6e_PL P N 0 hj = (P.map fun x => blockSum (ext0 x) N 0).map (fun x => x ∘ Fin.castLE hjd) := by
  unfold Z6e_PL
  rw [Measure.map_map (Z6c_meas_proj hj) (Z6e_meas_jmap N 0),
    Measure.map_map (Z6c_meas_proj hjd) (ZQ_measurable_blockSum N 0)]
  congr 1
  funext x
  exact Z7e_jtop hj hjd x

/-- source side: a.e. the top source conditional d.f.s are the density d.f.s. -/
theorem Z7e_SG_top {d N : ℕ} (S : ℕ → Measure (Vec d)) (hS : ∀ k, IsProbabilityMeasure (S k))
    (SG : CDFSystem d) (hSG : IsCDFSystem N (piLaws N S) SG) :
    ∀ᵐ y ∂(piLaws N S), ∀ (i : Fin d) (p : Vec ((i : ℕ) + 1) → ℝ),
      IsContDensity (Z6e_PL (piLaws N S) N 0 (show (i : ℕ) + 1 ≤ d + d by omega)) p →
      SG.top i (truncBelow i (blockSum (ext0 y) N 0)) =
        Z6c_cd p ((blockSum (ext0 y) N 0) ∘ Fin.castLE (Nat.le_of_lt i.isLt)) := by
  have hPS : ∀ k, IsProbabilityMeasure (S k) := hS
  have hPm : IsProbabilityMeasure (piLaws N S) := by
    unfold piLaws; infer_instance
  have hbs : Measurable fun x : Fin (2 ^ N) → Vec d => blockSum (ext0 x) N 0 :=
    ZQ_measurable_blockSum N 0
  set μ := (piLaws N S).map (fun x => blockSum (ext0 x) N 0) with hμ
  have hμP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hbs.aemeasurable).2 hPm
  have htop : topLaw N (piLaws N S) = μ.map (fun x => ((0 : Vec d), x)) := by
    rw [hμ, Measure.map_map (by fun_prop) hbs]; rfl
  refine ae_all_iff.2 fun i => ?_
  by_cases hex : ∃ p₀, IsContDensity (Z6e_PL (piLaws N S) N 0
      (show (i : ℕ) + 1 ≤ d + d by omega)) p₀
  · obtain ⟨p₀, hp₀⟩ := hex
    rw [Z7e_PL_top _ _ i.isLt] at hp₀
    have hcond := Z6c_target_cond μ i (p := p₀) hp₀
    rw [← htop] at hcond
    have hu := Z6c_cond_unique _ i (hSG.1 i) hcond
    rw [htop] at hu
    have hu2 := ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable hu
    rw [hμ] at hu2
    have hu3 := ae_of_ae_map hbs.aemeasurable hu2
    filter_upwards [hu3] with y hy
    intro p hp
    rw [Z7e_PL_top _ _ i.isLt] at hp
    rw [Z6c_contDensity_unique hp hp₀]
    have e := (hSG.1 i).2.1 0 (blockSum (ext0 y) N 0)
    simp only at e hy
    rw [← e]
    exact hy
  · exact Eventually.of_forall fun y p hp => absurd ⟨p, hp⟩ hex

/-- target side: a.e. the top target conditional d.f.s at the constructed point are the
density d.f.s. -/
theorem Z7e_SF_top {d N : ℕ} (T S : ℕ → Measure (Vec d)) (hT : ∀ k, IsProbabilityMeasure (T k))
    (hS : ∀ k, IsProbabilityMeasure (S k)) (hac : ∀ k, S k ≪ volume) (SF SG : CDFSystem d)
    (hSF : IsCDFSystem N (piLaws N T) SF) (hSG : IsCDFSystem N (piLaws N S) SG) :
    ∀ᵐ y ∂(piLaws N S), ∀ (i : Fin d) (p : Vec ((i : ℕ) + 1) → ℝ),
      IsContDensity (Z6e_PL (piLaws N T) N 0 (show (i : ℕ) + 1 ≤ d + d by omega)) p →
      SF.top i (truncBelow i (rosenblatt SG.top SF.top (blockSum (ext0 y) N 0))) =
        Z6c_cd p ((rosenblatt SG.top SF.top (blockSum (ext0 y) N 0)) ∘
          Fin.castLE (Nat.le_of_lt i.isLt)) := by
  have hPT : ∀ k, IsProbabilityMeasure (T k) := hT
  have hPS : ∀ k, IsProbabilityMeasure (S k) := hS
  have hPFm : IsProbabilityMeasure (piLaws N T) := by
    unfold piLaws; infer_instance
  have h50 := claim_5_0 d N T S hT hS hac SF SG hSF hSG
  have hsm : AEMeasurable (schemeMap SG SF N) (piLaws N S) := by
    refine Measurable.aemeasurable (measurable_pi_iff.2 fun k => ?_)
    exact ZQ_measurable_schemeU (ZQ_good_of hSG) (ZQ_good_of hSF) (fun y => ext0 y)
      (fun i => ZQ_measurable_ext0 i) N le_rfl k k.isLt
  have hbs : Measurable fun x : Fin (2 ^ N) → Vec d => blockSum (ext0 x) N 0 :=
    ZQ_measurable_blockSum N 0
  set μ := (piLaws N T).map (fun x => blockSum (ext0 x) N 0) with hμ
  have hμP : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hbs.aemeasurable).2 hPFm
  have htop : topLaw N (piLaws N T) = μ.map (fun x => ((0 : Vec d), x)) := by
    rw [hμ, Measure.map_map (by fun_prop) hbs]; rfl
  refine ae_all_iff.2 fun i => ?_
  by_cases hex : ∃ p₀, IsContDensity (Z6e_PL (piLaws N T) N 0
      (show (i : ℕ) + 1 ≤ d + d by omega)) p₀
  · obtain ⟨p₀, hp₀⟩ := hex
    rw [Z7e_PL_top _ _ i.isLt] at hp₀
    have hcond := Z6c_target_cond μ i (p := p₀) hp₀
    rw [← htop] at hcond
    have hu := Z6c_cond_unique _ i (hSF.1 i) hcond
    rw [htop] at hu
    have hu2 := ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable hu
    rw [hμ] at hu2
    have hu3 := ae_of_ae_map hbs.aemeasurable hu2
    rw [← h50] at hu3
    have hu4 := ae_of_ae_map hsm hu3
    filter_upwards [hu4] with y hy
    intro p hp
    rw [Z7e_PL_top _ _ i.isLt] at hp
    rw [Z6c_contDensity_unique hp hp₀]
    simp only [schemeMap, Z6c_blockSum_restr, Z6c_blockSum_scheme_top] at hy
    have e := (hSF.1 i).2.1 0 (rosenblatt SG.top SF.top (blockSum (ext0 y) N 0))
    simp only at e
    rw [← e]
    exact hy
  · exact Eventually.of_forall fun y p hp => absurd ⟨p, hp⟩ hex

/-- probability integral transform at the top: a.e. `G_i(v_i) ∈ (0,1)`. -/
theorem Z7e_src_top {d N : ℕ} (S : ℕ → Measure (Vec d)) (hS : ∀ k, IsProbabilityMeasure (S k))
    (hac : ∀ k, S k ≪ volume) (SG : CDFSystem d) (hSG : IsCDFSystem N (piLaws N S) SG) :
    ∀ᵐ y ∂(piLaws N S), ∀ i : Fin d,
      SG.top i (truncBelow i (blockSum (ext0 y) N 0)) (blockSum (ext0 y) N 0 i) ∈
        Ioo (0 : ℝ) 1 := by
  have hPS : ∀ k, IsProbabilityMeasure (S k) := hS
  have hPSm : IsProbabilityMeasure (piLaws N S) := by
    unfold piLaws; infer_instance
  have hm : Measurable fun y : Fin (2 ^ N) → Vec d => ((0 : Vec d), blockSum (ext0 y) N 0) :=
    measurable_const.prodMk (ZQ_measurable_blockSum N 0)
  have hQ : IsProbabilityMeasure (topLaw N (piLaws N S)) := by
    unfold topLaw; exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hsrc := ZQ_source (topLaw N (piLaws N S)) (fun j _ x => SG.top j x) hSG.1
    (fun j => ZQ_disc_null _ (Measure.dirac 0) (ZQ_topLaw_ac S hac) j _ (hSG.1 j))
  have h2 : ∀ᵐ x ∂(ZQ_U d), ∀ j, x j ∈ Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.2 fun j => ?_
    rw [ae_iff]
    have e : {x : Vec d | ¬ x j ∈ Ioo (0 : ℝ) 1} = Function.eval j ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
    rw [e, ZQ_U]
    exact Measure.pi_eval_preimage_null _ ZQ_unif_compl
  have h1 : ∀ᵐ p ∂((topLaw N (piLaws N S)).fst.prod (ZQ_U d)), ∀ j, p.2 j ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae h2
  rw [← hsrc] at h1
  have hgG := ZQ_good_of hSG
  have hW : Measurable (fun q : Vec d × Vec d => (q.1, ZQ_W (fun j _ x => SG.top j x) q)) :=
    measurable_fst.prodMk (ZQ_measurable_W _ (fun j _ x => (hSG.1 j).1 0 x)
      (fun j t => (hSG.1 j).2.2.1 t))
  have h3 := ae_of_ae_map hW.aemeasurable h1
  have h4 := ae_of_ae_map (μ := piLaws N S) hm.aemeasurable h3
  filter_upwards [h4] with y hy
  intro i
  exact hy i

theorem Z7e_D32 {d i : ℕ} (hi : i < d) :
    (((i : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) ≤ 3 * (d:ℝ) ^ ((3:ℝ) / 2) ∧
      (((i : ℕ) : ℝ) + 1) ≤ 3 * (d:ℝ) ^ ((3:ℝ) / 2) := by
  have h1 : ((i:ℝ) + 1) ≤ d := by exact_mod_cast hi
  have h0 : 0 ≤ (i:ℝ) + 1 := by positivity
  have a := Real.rpow_le_rpow h0 h1 (by norm_num : (0:ℝ) ≤ 3 / 2)
  have hd1 : (1:ℝ) ≤ d := by linarith
  have b : (d:ℝ) ≤ (d:ℝ) ^ ((3:ℝ) / 2) := by
    have := Real.rpow_le_rpow_of_exponent_le hd1 (show (1:ℝ) ≤ 3 / 2 by norm_num)
    simpa using this
  have c : 0 ≤ (d:ℝ) ^ ((3:ℝ) / 2) := by positivity
  constructor <;> linarith

theorem Z7e_xdiff {d : ℕ} (i : Fin d) (u v : Vec d) {B : ℝ}
    (hB : ∀ l : Fin d, l < i → |u l - v l| ≤ B) (hB0 : 0 ≤ B) :
    ‖u ∘ Fin.castLE (Nat.le_of_lt i.isLt) - v ∘ Fin.castLE (Nat.le_of_lt i.isLt)‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB0).2 fun a => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply, Function.comp_apply]
  refine hB _ ?_
  rw [Fin.lt_iff_val_lt_val, Fin.val_castLE]
  exact a.isLt

set_option maxHeartbeats 4000000 in
/-- **The top core (7.3)**: for the top Rosenblatt image `u` of `v`, under the identifications
of the top conditional d.f.s with the density d.f.s and `G'_i(v_i) ∈ (0,1)`. -/
theorem Z7e_core (h214 : Imported.Lemma214) (h215 : Imported.Lemma215) (H : SmoothH) :
    ∃ c46 c47 c48 : ℝ, 0 < c46 ∧ 0 < c47 ∧ 0 < c48 ∧
      ∀ (d N p : ℕ) (τ : ℝ) (F E : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ p → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) → (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k)) →
        τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((N : ℝ) - p) ≤ c46 →
        ∀ (G' F' : Fin d → Vec d → ℝ → ℝ) (v : Vec d),
          (∀ (i : Fin d) (q : Vec ((i : ℕ) + 1) → ℝ),
            IsContDensity (Z6e_PL (piLaws N fun k => Psi H (E k)) N 0
              (show (i : ℕ) + 1 ≤ d + d by omega)) q →
            G' i (truncBelow i v) = Z6c_cd q (v ∘ Fin.castLE (Nat.le_of_lt i.isLt))) →
          (∀ i : Fin d, G' i (truncBelow i v) (v i) ∈ Ioo (0:ℝ) 1) →
          (∀ (i : Fin d) (q : Vec ((i : ℕ) + 1) → ℝ),
            IsContDensity (Z6e_PL (piLaws N fun k => if k % 2 ^ p = 0 then Psi H (E k) else F k)
              N 0 (show (i : ℕ) + 1 ≤ d + d by omega)) q →
            F' i (truncBelow i (rosenblatt G' F' v)) =
              Z6c_cd q ((rosenblatt G' F' v) ∘ Fin.castLE (Nat.le_of_lt i.isLt))) →
          ‖rosenblatt G' F' v‖ ≤ c48 * 2 ^ N / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ) →
          ‖rosenblatt G' F' v - v‖ ≤
            c47 * (d : ℝ) ^ 2 * τ ^ 2 * (2 : ℝ) ^ (-((N : ℝ) / 2)) *
              (1 + (2 : ℝ) ^ (-(3 * (N : ℝ) / 2)) * ‖rosenblatt G' F' v‖ ^ 3) := by
  obtain ⟨c43₀, c34, h43, -, h34, hhyp⟩ := Z7_hyp215 H
  obtain ⟨a1, a2, a3, a4, a9, ha1, ha2, ha3, ha4, ha9, hQ⟩ := Z7c_qstep h214 h215
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, he₁, -, -, -, -, -, H14⟩ := h214
  obtain ⟨K, s, hK, hs, -, Hc⟩ := Z7d_coord ha3 ha4 ha9
  have hc34 : 0 < c34 := by linarith
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 3 * c34 * (5 + 16 * K * c34 ^ 2) := ⟨_, rfl⟩
  have hΓ0 : 0 < Γ := by rw [hΓ]; positivity
  obtain ⟨W, hW⟩ : ∃ W, W = min (min a1 e₁) (min s a2) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact lt_min (lt_min ha1 he₁) (lt_min hs ha2)
  have hWa1 : W ≤ a1 := by rw [hW]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hWe1 : W ≤ e₁ := by rw [hW]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hWs : W ≤ s := by rw [hW]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hWa2 : W ≤ a2 := by rw [hW]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = min 1 (W / Γ) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by rw [hlam]; exact lt_min one_pos (by positivity)
  have hl1 : lam ≤ 1 := by rw [hlam]; exact min_le_left _ _
  have hlW : Γ * lam ≤ W := by
    have := min_le_right 1 (W / Γ); rw [← hlam, le_div_iff₀ hΓ0] at this; linarith
  refine ⟨min c43₀ (lam ^ 2), 8 * K * c34 ^ 2, lam, lt_min h43 (by positivity), by positivity,
    hl0, ?_⟩
  intro d N p τ F E hd hp hτ hF hE hsm G' F' v hSG hsrc hSF hb
  set u := rosenblatt G' F' v with hudef
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  set dd := (d:ℝ) ^ ((3:ℝ) / 2) with hdd
  have hdd1 : 1 ≤ dd := Real.one_le_rpow hd1 (by norm_num)
  have hdd2 : dd ^ 2 = (d:ℝ) ^ 3 := by
    rw [hdd, Z3_rpow (by linarith), mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hddd : (d:ℝ) ≤ dd := by
    rw [hdd, Z3_rpow (by linarith)]
    have : 1 ≤ Real.sqrt (d:ℝ) := by rw [Real.one_le_sqrt]; exact hd1
    have := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ d)
    linarith
  set σ := Real.sqrt (2 ^ N) with hσdef
  have hσe : σ = (2:ℝ) ^ ((N:ℝ) / 2) := Z6c_sqrt_two_pow N
  have hσ0 : 0 < σ := by rw [hσe]; positivity
  have hσsq : σ ^ 2 = 2 ^ N := Real.sq_sqrt (by positivity)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) ((N:ℝ) / 2), ← hσe]
  rw [← hσsq] at hb
  set τ' := c34 * τ with hτ'
  have hτ'0 : 0 < τ' := by positivity
  set X := dd * τ with hX
  have hX0 : 0 < X := by positivity
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h2p : (1:ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hκ2 : (X / σ) ^ 2 ≤ lam ^ 2 := by
    have e : (X / σ) ^ 2 = τ ^ 2 * (d:ℝ) ^ 3 / 2 ^ N := by
      rw [div_pow, hσsq, hX, mul_pow, hdd2]; ring
    have hpow : (2:ℝ) ^ ((N:ℝ) - p) = 2 ^ N / 2 ^ p := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
    have h1 : τ ^ 2 * (d:ℝ) ^ 3 / 2 ^ N ≤ τ ^ 2 * (d:ℝ) ^ 3 * p / (2:ℝ) ^ ((N:ℝ) - p) := by
      rw [hpow, div_div_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ τ ^ 2 * (d:ℝ) ^ 3 := by positivity
      have h3 : (1:ℝ) ≤ p * 2 ^ p := by
        have := mul_le_mul hp1 h2p zero_le_one (by linarith); linarith
      have := mul_le_mul_of_nonneg_left h3 this
      linarith
    rw [e]; exact h1.trans (hsm.trans (min_le_right _ _))
  have hκ0 : 0 ≤ X / σ := by positivity
  have hκ : X / σ ≤ lam := (pow_le_pow_iff_left₀ hκ0 hl0.le two_ne_zero).1 hκ2
  set M := ‖u‖ with hMdef
  have hM0 : 0 ≤ M := norm_nonneg _
  have hMb : M ≤ lam * σ ^ 2 / X := hb
  obtain ⟨A, hAdef⟩ : ∃ A, A = σ * (K * ((τ' / σ) ^ 2 * (2 * (d:ℝ)) ^ 2 * (1 + (M / σ) ^ 3))) :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have Ft : τ' / σ * dd = c34 * (X / σ) := by rw [hτ', hX]; ring
  have Ftd : τ' / σ * d ≤ c34 * (X / σ) := by
    rw [← Ft]; exact mul_le_mul_of_nonneg_left hddd (by positivity)
  have Fμ : X / σ * (M / σ) ≤ lam := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    have := (le_div_iff₀ hX0).1 hMb
    linarith
  have Fα : X / σ * (A / σ) ≤ 8 * K * c34 ^ 2 * lam := by
    have e : A / σ = K * ((τ' / σ) ^ 2 * (2 * (d:ℝ)) ^ 2 * (1 + (M / σ) ^ 3)) := by
      rw [hAdef]; field_simp
    rw [e]
    have k1 : (τ' / σ) ^ 2 * (2 * (d:ℝ)) ^ 2 ≤ 4 * c34 ^ 2 * (X / σ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) Ftd 2
      linarith
    have k2 : (X / σ) ^ 3 ≤ lam := by
      have := pow_le_pow_left₀ hκ0 hκ 3
      have : lam ^ 3 ≤ lam := pow_le_of_le_one hl0.le hl1 (by norm_num)
      linarith
    have k3 : (X / σ * (M / σ)) ^ 3 ≤ lam := by
      have := pow_le_pow_left₀ (by positivity) Fμ 3
      have : lam ^ 3 ≤ lam := pow_le_of_le_one hl0.le hl1 (by norm_num)
      linarith
    have k4 := mul_le_mul_of_nonneg_right k1
      (by positivity : (0:ℝ) ≤ X / σ * (1 + (M / σ) ^ 3))
    have k5 : 4 * c34 ^ 2 * (X / σ) ^ 2 * (X / σ * (1 + (M / σ) ^ 3)) =
        4 * c34 ^ 2 * ((X / σ) ^ 3 + (X / σ * (M / σ)) ^ 3) := by ring
    have k6 := mul_le_mul_of_nonneg_left (add_le_add k2 k3)
      (by positivity : (0:ℝ) ≤ 4 * c34 ^ 2)
    have k7 := mul_le_mul_of_nonneg_left (k4.trans (k5.le.trans k6)) hK.le
    linarith
  obtain ⟨Eb, hEdef⟩ : ∃ Eb, Eb = (0:ℝ) + (2 * A + 0 / 8) := ⟨_, rfl⟩
  have hE0 : 0 ≤ Eb := by rw [hEdef]; positivity
  have Fη : X / σ * (Eb / σ) ≤ (9 / 4 + 16 * K * c34 ^ 2) * lam := by
    have e : X / σ * (Eb / σ) = 2 * (X / σ * (A / σ)) := by
      rw [hEdef]; ring
    rw [e]; nlinarith
  have hk4 : 3 * c34 * lam ≤ Γ * lam := by
    rw [hΓ]; have : 0 ≤ c34 * (K * c34 ^ 2 * lam) := by positivity
    linarith [mul_pos hc34 hl0]
  have hk3 : 3 * c34 * (X / σ) ≤ Γ * lam :=
    (mul_le_mul_of_nonneg_left hκ (by positivity)).trans hk4
  have hind := Z7b_induct (fun i => |u i - v i|) hA0 le_rfl (fun i hi => by
    have hi' : ∀ l : Fin d, l < i → |u l - v l| ≤ 2 * A + 0 / 8 := hi
    show |u i - v i| ≤ A + (0 + (2 * A + 0 / 8)) / 16
    rw [← hEdef]
    have hjd : (i : ℕ) + 1 ≤ d + d := by omega
    have hH := hhyp d N p τ F E hd hp hτ hF hE N 0 le_rfl (by simp)
      (hsm.trans (min_le_left _ _)) (i : ℕ) hjd
    obtain ⟨hJ32, hJ⟩ := Z7e_D32 (d := d) i.isLt
    rw [← hdd] at hJ32 hJ
    have hid : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
    have hJ0 : (0:ℝ) < ((i : ℕ) : ℝ) + 1 := by positivity
    have hJ2d : ((i : ℕ) : ℝ) + 1 ≤ 2 * d := by linarith
    have hn1 : τ' * (((i : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) ≤ W * σ := by
      have k1 := mul_le_mul_of_nonneg_left hJ32 hτ'0.le
      have k2 : τ' * (3 * dd) = 3 * c34 * (X / σ) * σ := by
        rw [hτ', hX]; field_simp
      have k4 := mul_le_mul_of_nonneg_right (hk3.trans hlW) hσ0.le
      linarith
    have ha1' := hn1.trans (mul_le_mul_of_nonneg_right hWa1 hσ0.le)
    have he1' := hn1.trans (mul_le_mul_of_nonneg_right hWe1 hσ0.le)
    obtain ⟨p₁, hp₁⟩ := (H14 _ τ' σ _ hH.2.1 he1').1
    obtain ⟨p₂, hp₂⟩ := (H14 _ τ' σ _ hH.2.2 he1').1
    set x₁ := u ∘ Fin.castLE (Nat.le_of_lt i.isLt) with hx₁
    set x₂ := v ∘ Fin.castLE (Nat.le_of_lt i.isLt) with hx₂
    have hx1M : ‖x₁‖ ≤ M := Z6c_norm_comp_le _ _
    have hEb : ‖x₁ - x₂‖ ≤ Eb := by
      rw [hEdef, zero_add, zero_div, add_zero]
      exact Z7e_xdiff i u v (by simpa using hi') (by positivity)
    have hx2 : ‖x₂‖ ≤ M + Eb := by
      have := norm_sub_le x₁ (x₁ - x₂)
      rw [sub_sub_cancel] at this; linarith
    have hn2 : (M + Eb) * ((((i : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) * τ') ≤ a2 * σ ^ 2 := by
      have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ32 hτ'0.le)
        (by positivity : (0:ℝ) ≤ M + Eb)
      have k2 : (M + Eb) * (3 * dd * τ') =
          3 * c34 * (X / σ * (M / σ) + X / σ * (Eb / σ)) * σ ^ 2 := by
        rw [hτ', hX]; field_simp
      have k3 : 3 * c34 * (X / σ * (M / σ) + X / σ * (Eb / σ)) ≤ Γ * lam := by
        have := mul_le_mul_of_nonneg_left (add_le_add Fμ Fη) (by positivity : (0:ℝ) ≤ 3 * c34)
        rw [hΓ]; nlinarith [mul_pos hc34 hl0]
      have k4 := mul_le_mul_of_nonneg_right ((k3.trans hlW).trans hWa2) (sq_nonneg σ)
      linarith
    have hxa : ∀ x : Vec (i : ℕ), ‖x‖ ≤ M + Eb →
        ‖x‖ ≤ a2 * σ ^ 2 / ((((i : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) * τ') := by
      intro x hx
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans hn2
    obtain ⟨-, -, hy1, hy2, hyd, hsw⟩ := hQ _ τ' σ _ _ hH ha1' p₁ p₂ hp₁ hp₂ x₁ x₂
      (hxa x₁ (by linarith)) (hxa x₂ hx2)
    have hui : u i = quantile (Z6c_cd p₁ x₁) (Z6c_cd p₂ x₂ (v i)) := by
      rw [hudef, Z6c_ros_apply', ← hudef, hSF i p₁ hp₁, hSG i p₂ hp₂]
    have hsrc' : Z6c_cd p₂ x₂ (v i) ∈ Ioo (0:ℝ) 1 := by
      have := hsrc i; rw [hSG i p₂ hp₂] at this; exact this
    have hule : |quantile (Z6c_cd p₁ x₁) (Z6c_cd p₂ x₂ (v i))| ≤ M := by
      rw [← hui, ← Real.norm_eq_abs]; exact norm_le_pi_norm u i
    have hsq2 : Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 2 = ((i : ℕ) : ℝ) + 1 :=
      Real.sq_sqrt hJ0.le
    have hsq3 : Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 3 = (((i : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) := by
      rw [Z3_rpow hJ0.le, show Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 3 =
        Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 2 * Real.sqrt (((i : ℕ) : ℝ) + 1) by ring, hsq2]
    have hsq4 : Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 4 = (((i : ℕ) : ℝ) + 1) ^ 2 := by
      rw [show Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 4 =
        (Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 2) ^ 2 by ring, hsq2]
    have htJ : τ' / σ * (((i : ℕ) : ℝ) + 1) ≤ 3 * c34 * (X / σ) := by
      have := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ τ' / σ)
      linarith
    have n3 : τ' / σ * Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 3 ≤ s := by
      rw [hsq3]
      have k := mul_le_mul_of_nonneg_left hJ32 (by positivity : (0:ℝ) ≤ τ' / σ)
      have k2 : τ' / σ * (3 * dd) = 3 * c34 * (X / σ) := by rw [hτ', hX]; ring
      linarith [hk3.trans (hlW.trans hWs)]
    have n4 : τ' / σ * Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 2 * (M / σ) ≤ s := by
      rw [hsq2]
      have k := mul_le_mul_of_nonneg_right htJ (by positivity : (0:ℝ) ≤ M / σ)
      have k5 := mul_le_mul_of_nonneg_left Fμ (by positivity : (0:ℝ) ≤ 3 * c34)
      have : 3 * c34 * (X / σ) * (M / σ) = 3 * c34 * (X / σ * (M / σ)) := by ring
      linarith [hk4.trans (hlW.trans hWs)]
    have n5 : τ' / σ * Real.sqrt (((i : ℕ) : ℝ) + 1) ^ 2 * (Eb / σ) ≤ s := by
      rw [hsq2]
      have k := mul_le_mul_of_nonneg_right htJ (by positivity : (0:ℝ) ≤ Eb / σ)
      have k5 := mul_le_mul_of_nonneg_left Fη (by positivity : (0:ℝ) ≤ 3 * c34)
      have : 3 * c34 * (X / σ) * (Eb / σ) = 3 * c34 * (X / σ * (Eb / σ)) := by ring
      have : 3 * c34 * ((9 / 4 + 16 * K * c34 ^ 2) * lam) ≤ Γ * lam := by
        rw [hΓ]; nlinarith [mul_pos hc34 hl0]
      linarith [hlW.trans hWs]
    have hc := Hc _ τ' σ x₁ x₂ (Z6c_cd p₁ x₁) (Z6c_cd p₂ x₂) _ _ (v i) M Eb hτ'0 hσ0
      (Z6c_cd_cdf hp₁.1 hp₁.2.1 x₁) (Z6c_cd_cdf hp₂.1 hp₂.2.1 x₂).1 hsrc' hy1 hy2 hyd hsw
      hx1M hEb hule n3 n4 n5
    rw [← hui, hsq4] at hc
    refine hc.trans (add_le_add_left ?_ _)
    rw [hAdef]
    have : (((i : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * (d:ℝ)) ^ 2 :=
      pow_le_pow_left₀ hJ0.le hJ2d 2
    gcongr)
  have hfin : ‖u - v‖ ≤ 2 * A + 0 / 8 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Pi.sub_apply, Real.norm_eq_abs]; exact hind i
  refine hfin.trans (le_of_eq ?_)
  have h3 : (2:ℝ) ^ (-(3 * (N:ℝ) / 2)) = 1 / σ ^ 3 := by
    rw [Real.rpow_neg (by norm_num), hσe, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      one_div]
    congr 2; push_cast; ring
  rw [h3, hAdef, hτ']
  field_simp
  ring

/-- **(7.3)**, assembled from `Z7e_core` and the top a.e. identifications. -/
theorem Z7e_7_3 (h214 : Imported.Lemma214) (h215 : Imported.Lemma215) (H : SmoothH) :
    ∃ c₄₆ c₄₇ c₄₈ : ℝ, 0 < c₄₆ ∧ 0 < c₄₇ ∧ 0 < c₄₈ ∧
      ∀ (d N p : ℕ) (τ : ℝ) (F E : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ p → p ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) → (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k)) →
        let src : ℕ → Measure (Vec d) := fun k => Psi H (E k)
        let tgt : ℕ → Measure (Vec d) := fun k => if k % 2 ^ p = 0 then Psi H (E k) else F k
        ∀ SF SG : CDFSystem d, IsCDFSystem N (piLaws N tgt) SF → IsCDFSystem N (piLaws N src) SG →
          ∀ᵐ y ∂(piLaws N src),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            (τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((N : ℝ) - p) ≤ c₄₆ →
              ‖blockSum X N 0‖ ≤ c₄₈ * 2 ^ N / dt →
              ‖blockSum X N 0 - blockSum Y N 0‖ ≤
                c₄₇ * (d : ℝ) ^ 2 * τ ^ 2 * (2 : ℝ) ^ (-((N : ℝ) / 2)) *
                  (1 + (2 : ℝ) ^ (-(3 * (N : ℝ) / 2)) * ‖blockSum X N 0‖ ^ 3)) := by
  obtain ⟨c46, c47, c48, h46, h47, h48, hcore⟩ := Z7e_core h214 h215 H
  refine ⟨c46, c47, c48, h46, h47, h48, fun d N p τ F E hd hp hpN hτ hF hE => ?_⟩
  intro src tgt SF SG hSF hSG
  have hEs : ∀ k, StdSummand d τ (E k) := fun k => Z7_std_E (hF k) (hE k)
  have hS : ∀ k, IsProbabilityMeasure (src k) := fun k => by
    have := (hEs k).1.2.1
    simp only [src]; infer_instance
  have hT : ∀ k, IsProbabilityMeasure (tgt k) := fun k => by
    have := (hF k).1.2.1
    have := (hEs k).1.2.1
    simp only [tgt]; split_ifs <;> infer_instance
  have hac : ∀ k, src k ≪ volume := fun k => Z7_psi_ac H hτ (hEs k)
  filter_upwards [Z7e_SG_top src hS SG hSG, Z7e_SF_top tgt src hT hS hac SF SG hSF hSG,
    Z7e_src_top src hS hac SG hSG] with y hG hF' hU
  intro X Y dt h1 h2
  simp only [X, Y, dt] at h1 h2 ⊢
  rw [Z6c_blockSum_scheme_top] at h2 ⊢
  exact hcore d N p τ F E hd hp hτ hF hE h1 SG.top SF.top (blockSum (ext0 y) N 0) hG hU hF' h2

/-- **Lemma 7.2** (p. 79), (7.2)–(7.3).  Setting of §7: `p ≤ N`; sources `Y_k ∼ Ψ(L(η̃_k))`;
targets `L(Y_l)` for the first vector of each `2^p`-block, `L(ξ̃_l)` otherwise.

FAITHFULNESS NOTE: `1 ≤ p` ("natural numbers"); a.e. in the source family. -/
theorem _root_.Zaitsev.lemma_7_2 :
    ∀ H : SmoothH, ∃ c₄₃ c₄₄ c₄₅ c₄₆ c₄₇ c₄₈ : ℝ, 0 < c₄₃ ∧ 0 < c₄₄ ∧ 0 < c₄₅ ∧ 0 < c₄₆ ∧
      0 < c₄₇ ∧ 0 < c₄₈ ∧
      ∀ (d N p : ℕ) (τ : ℝ) (F E : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ p → p ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) → (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k)) →
        let src : ℕ → Measure (Vec d) := fun k => Psi H (E k)
        let tgt : ℕ → Measure (Vec d) := fun k => if k % 2 ^ p = 0 then Psi H (E k) else F k
        ∀ SF SG : CDFSystem d, IsCDFSystem N (piLaws N tgt) SF → IsCDFSystem N (piLaws N src) SG →
          ∀ᵐ y ∂(piLaws N src),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            -- (7.2)
            (∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
              τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((n : ℝ) - p) ≤ c₄₃ →
              max (max ‖blockSum X n k‖ ‖blockSum Y n k‖) ‖blockDiff X n k‖ ≤ c₄₅ * 2 ^ n / dt →
              ‖blockDiff X n k - blockDiff Y n k‖ ≤
                c₄₄ * (d : ℝ) ^ 2 * τ ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 2) *
                  (1 + (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) *
                    max (‖blockSum X n k‖ ^ 3) (‖blockDiff X n k‖ ^ 3)) +
                ‖blockSum X n k - blockSum Y n k‖ / 8) ∧
            -- (7.3)
            (τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((N : ℝ) - p) ≤ c₄₆ →
              ‖blockSum X N 0‖ ≤ c₄₈ * 2 ^ N / dt →
              ‖blockSum X N 0 - blockSum Y N 0‖ ≤
                c₄₇ * (d : ℝ) ^ 2 * τ ^ 2 * (2 : ℝ) ^ (-((N : ℝ) / 2)) *
                  (1 + (2 : ℝ) ^ (-(3 * (N : ℝ) / 2)) * ‖blockSum X N 0‖ ^ 3)) := by
  have h214 : Imported.Lemma214 := Zaitsev.Z96.lemma214
  have h215 : Imported.Lemma215 := Zaitsev.Z96.lemma215
  intro H
  obtain ⟨c43, c44, c45, h43, h44, h45, h72⟩ := Z7d_7_2 h214 h215 H
  obtain ⟨c46, c47, c48, h46, h47, h48, h73⟩ := Z7e_7_3 h214 h215 H
  refine ⟨c43, c44, c45, c46, c47, c48, h43, h44, h45, h46, h47, h48, ?_⟩
  intro d N p τ F E hd hp hpN hτ hF hE src tgt SF SG hSF hSG
  filter_upwards [h72 d N p τ F E hd hp hpN hτ hF hE SF SG hSF hSG,
    h73 d N p τ F E hd hp hpN hτ hF hE SF SG hSF hSG] with y h1 h2
  exact ⟨h1, h2⟩

end Zaitsev.Proved
