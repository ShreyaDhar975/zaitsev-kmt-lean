import Zaitsev.Proofs.Sec7
import Zaitsev.Proofs.Sec7b

/-!
# Zaitsev (1998), Section 7 (part c): towards Lemma 7.2 — the pair core (7.21)–(7.30)

Helpers are prefixed `Z7c_`.  See `Sec7_notes.md` (section `Sec7c.lean`).

Two points not covered by the plan in `Sec7_notes.md`, handled here:
* the source level `s = G(v_i)` must lie in `(0,1)` (otherwise `quantile` returns the junk value
  `sSup ℝ = 0`); this holds a.e. by the probability integral transform (`Z7c_src_unit`);
* the source coordinate `v_i` is *not* bounded by the hypotheses of (7.2); its range
  `|v_i - y₂| ≤ R` is derived from `|u_i| ≤ M` by monotonicity (`Z7c_coord`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-- **Probability integral transform, source side**: a.e. the source conditional d.f.s at
`Ṽ_{n,k}` take values in `(0,1)`. -/
theorem Z7c_src_unit {d N : ℕ} (S : ℕ → Measure (Vec d)) (hS : ∀ k, IsProbabilityMeasure (S k))
    (hac : ∀ k, S k ≪ volume) (SG : CDFSystem d) (hSG : IsCDFSystem N (piLaws N S) SG) :
    ∀ᵐ y ∂(piLaws N S), ∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) → ∀ i : Fin d,
      SG.diff n k i (blockSum (ext0 y) n k) (truncBelow i (blockDiff (ext0 y) n k))
        (blockDiff (ext0 y) n k i) ∈ Ioo (0 : ℝ) 1 := by
  have hPS : ∀ k, IsProbabilityMeasure (S k) := hS
  have hPSm : IsProbabilityMeasure (piLaws N S) := by
    unfold piLaws; infer_instance
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
  by_cases hc : 1 ≤ n ∧ n ≤ N ∧ k < 2 ^ (N - n)
  · obtain ⟨hn, hnN, hk⟩ := hc
    have hQ := Z6e_pairLaw_prob (piLaws N S) n k
    have hsrc := ZQ_source (pairLaw N (piLaws N S) n k) (SG.diff n k) (hSG.2 n hn hnN k hk)
      (fun j => ZQ_disc_null _ volume (ZQ_pairLaw_ac S hac n k hn hk hnN) j _
        (hSG.2 n hn hnN k hk j))
    have h2 : ∀ᵐ x ∂(ZQ_U d), ∀ j, x j ∈ Ioo (0 : ℝ) 1 := by
      refine ae_all_iff.2 fun j => ?_
      rw [ae_iff]
      have e : {x : Vec d | ¬ x j ∈ Ioo (0 : ℝ) 1} = Function.eval j ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
      rw [e, ZQ_U]
      exact Measure.pi_eval_preimage_null _ ZQ_unif_compl
    have h1 : ∀ᵐ p ∂((pairLaw N (piLaws N S) n k).fst.prod (ZQ_U d)),
        ∀ j, p.2 j ∈ Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae h2
    rw [← hsrc] at h1
    have hgG := ZQ_good_of hSG
    have hW : Measurable (fun q : Vec d × Vec d => (q.1, ZQ_W (SG.diff n k) q)) :=
      measurable_fst.prodMk (ZQ_measurable_W _ (fun j => (hgG.2 n hn hnN k hk j).1)
        (fun j => (hgG.2 n hn hnN k hk j).2))
    have h3 := ae_of_ae_map hW.aemeasurable h1
    have hm : Measurable fun y : Fin (2 ^ N) → Vec d =>
        (blockSum (ext0 y) n k, blockDiff (ext0 y) n k) :=
      (ZQ_measurable_blockSum n k).prodMk (ZQ_measurable_blockDiff n k)
    have h4 := ae_of_ae_map (μ := piLaws N S) hm.aemeasurable h3
    filter_upwards [h4] with y hy
    intro _ _ _ i
    exact hy i
  · exact Eventually.of_forall fun y hn hnN hk => absurd ⟨hn, hnN, hk⟩ hc

/-- **The coordinatewise step (7.21), sandwich form**: Lemma 4.1 in terms of the density d.f.s,
together with (2.16) for both shifts and (2.22). -/
theorem Z7c_qstep (h214 : Imported.Lemma214) (h215 : Imported.Lemma215) :
    ∃ a1 a2 a3 a4 a9 : ℝ, 0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < a4 ∧ 0 < a9 ∧
      ∀ (d : ℕ) (τ σ : ℝ) (F₁ F₂ : Measure (Vec (d + 1))), Hyp215 d τ σ F₁ F₂ →
        τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ a1 * σ →
        ∀ p₁ p₂, IsContDensity F₁ p₁ → IsContDensity F₂ p₂ →
        ∀ x₁ x₂ : Vec d,
          ‖x₁‖ ≤ a2 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          ‖x₂‖ ≤ a2 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
          0 < margDens p₁ x₁ ∧ 0 < margDens p₂ x₂ ∧
          |y0 τ F₁ x₁| ≤ 2.88 * τ * enorm2 x₁ ^ 2 / σ ^ 2 ∧
          |y0 τ F₂ x₂| ≤ 2.88 * τ * enorm2 x₂ ^ 2 / σ ^ 2 ∧
          |y0 τ F₁ x₁ - y0 τ F₂ x₂| ≤ Z7_ydiff a9 τ σ x₁ x₂ ∧
          ∀ w : ℝ, |w - y0 τ F₂ x₂| ≤ a3 * σ ^ 2 / (((d : ℝ) + 1) * τ) →
            Z6c_cd p₁ x₁ (w - y0 τ F₂ x₂ - Z7_phi a4 τ σ d x₁ x₂ (w - y0 τ F₂ x₂) +
                y0 τ F₁ x₁) < Z6c_cd p₂ x₂ w ∧
            Z6c_cd p₂ x₂ w < Z6c_cd p₁ x₁ (w - y0 τ F₂ x₂ +
                Z7_phi a4 τ σ d x₁ x₂ (w - y0 τ F₂ x₂) + y0 τ F₁ x₁) := by
  obtain ⟨c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, H41⟩ := lemma_4_1
  obtain ⟨c₇, c₈, c₉, c₁₀, c₁₁, hc₇, hc₈, hc₉, hc₁₀, -, H15⟩ := h215
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, he₁, he₂, -, -, -, -, H14⟩ := h214
  refine ⟨min (min c₁ c₇) e₁, min (min c₂ c₈) e₂, c₃, c₄, c₉,
    lt_min (lt_min hc₁ hc₇) he₁, lt_min (lt_min hc₂ hc₈) he₂, hc₃, hc₄, hc₉, ?_⟩
  intro d τ σ F₁ F₂ hH hτσ p₁ p₂ hp₁ hp₂ x₁ x₂ hx₁ hx₂
  have hτ0 : 0 < τ := hH.2.1.1
  have hD0 : 0 < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
  have hσ0 : 0 ≤ σ := by
    by_contra h; push Not at h
    have : 0 < τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := by positivity
    have : min (min c₁ c₇) e₁ * σ < 0 := mul_neg_of_pos_of_neg (lt_min (lt_min hc₁ hc₇) he₁) h
    linarith
  have hxm : ∀ c c' : ℝ, c ≤ c' → ∀ x : Vec d,
      ‖x‖ ≤ c * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      ‖x‖ ≤ c' * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) := fun c c' hcc x hx =>
    hx.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (sq_nonneg σ))
      (by positivity))
  have hsm : ∀ c, min (min c₁ c₇) e₁ ≤ c → τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c * σ :=
    fun c hc => hτσ.trans (mul_le_mul_of_nonneg_right hc hσ0)
  have hσ1 := hsm c₁ ((min_le_left _ _).trans (min_le_left _ _))
  have hσ7 := hsm c₇ ((min_le_left _ _).trans (min_le_right _ _))
  have hσe := hsm e₁ (min_le_right _ _)
  have hm1 : min (min c₂ c₈) e₂ ≤ c₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hm8 : min (min c₂ c₈) e₂ ≤ c₈ := (min_le_left _ _).trans (min_le_right _ _)
  have hme : min (min c₂ c₈) e₂ ≤ e₂ := min_le_right _ _
  have L15 := H15 d τ σ F₁ F₂ hH hσ7 p₁ p₂ hp₁ hp₂ x₁ x₂ (hxm _ _ hm8 x₁ hx₁)
    (hxm _ _ hm8 x₂ hx₂)
  dsimp only at L15
  obtain ⟨hy, h23, -⟩ := L15
  obtain ⟨hv1, hv2, -⟩ := h23 0 (by rw [abs_zero]; positivity)
  have hm1' := Z7_margDens_pos hp₁ x₁ hv1
  have hm2' := Z7_margDens_pos hp₂ x₂ hv2
  have hy1 := ((H14 d τ σ F₁ hH.2.1 hσe).2 p₁ hp₁ x₁ (hxm _ _ hme x₁ hx₁)).2.1
  have hy2 := ((H14 d τ σ F₂ hH.2.2 hσe).2 p₂ hp₂ x₂ (hxm _ _ hme x₂ hx₂)).2.1
  refine ⟨hm1', hm2', hy1, hy2, hy, fun w hw => ?_⟩
  set z := w - y0 τ F₂ x₂ with hz
  have L41 := H41 d τ σ F₁ F₂ hH hσ1 p₁ p₂ hp₁ hp₂ x₁ x₂ (hxm _ _ hm1 x₁ hx₁)
    (hxm _ _ hm1 x₂ hx₂) z hw
  dsimp only at L41
  obtain ⟨l1, l2⟩ := L41
  have hs : Z6c_cd p₂ x₂ w = ∫ y in Iic z, condDensShift τ F₂ p₂ x₂ y := Z7_cd_eq τ F₂ p₂ x₂ hm2' w
  constructor
  · rw [hs, Z7_cd_eq τ F₁ p₁ x₁ hm1', add_sub_cancel_right]; exact l1
  · rw [hs, Z7_cd_eq τ F₁ p₁ x₁ hm1', add_sub_cancel_right]; exact l2

/-- **One coordinate of the pair transform, abstract form.**  `u = quantile T₁ (T₂ v)` with
`T₂ v ∈ (0,1)`, Lemma 4.1-type sandwich on `|w - y₂| ≤ R`, and `|u|` below the boundary value:
then `v` is in range and `|u - v| ≤ ϕ(v - y₂) + |y₁ - y₂|`. -/
theorem Z7c_coord {T₁ T₂ : ℝ → ℝ} (hT₁ : ZQ_IsCDF T₁) (hT₂ : Monotone T₂) {ϕ : ℝ → ℝ}
    {y₁ y₂ R v : ℝ} (hR : 0 ≤ R) (hs : T₂ v ∈ Ioo (0 : ℝ) 1)
    (hsw : ∀ w, |w - y₂| ≤ R → T₁ (w - y₂ - ϕ (w - y₂) + y₁) < T₂ w ∧
      T₂ w < T₁ (w - y₂ + ϕ (w - y₂) + y₁))
    (hb1 : |quantile T₁ (T₂ v)| < R - ϕ R - |y₁|) (hb2 : |quantile T₁ (T₂ v)| < R - ϕ (-R) - |y₁|) :
    |v - y₂| ≤ R ∧ |quantile T₁ (T₂ v) - v| ≤ ϕ (v - y₂) + |y₁ - y₂| := by
  set u := quantile T₁ (T₂ v) with hu
  have hrange : |v - y₂| ≤ R := by
    rw [abs_le]
    constructor
    · by_contra h; push Not at h
      have hw := (hsw (y₂ - R) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hR])).2
      rw [sub_sub_cancel_left] at hw
      have hle : T₂ v ≤ T₂ (y₂ - R) := hT₂ (by linarith)
      have := (ZQ_quantile_lt_iff hT₁ hs _).2 (hle.trans_lt hw)
      rw [← hu] at this
      have := neg_abs_le u
      have := le_abs_self y₁
      linarith
    · by_contra h; push Not at h
      have hw := (hsw (y₂ + R) (by rw [add_sub_cancel_left, abs_of_nonneg hR])).1
      rw [add_sub_cancel_left] at hw
      have hle : T₂ (y₂ + R) ≤ T₂ v := hT₂ (by linarith)
      have h1 := hw.trans_le hle
      have := (ZQ_le_quantile_iff hT₁ ⟨_, h1.le⟩ hs.2 _).2 h1.le
      rw [← hu] at this
      have := le_abs_self u
      have := neg_abs_le y₁
      linarith
  refine ⟨hrange, ?_⟩
  obtain ⟨ha, hb⟩ := hsw v hrange
  obtain ⟨q1, q2⟩ := Z7_between hT₁.1 ha hb
  rw [← hu] at q1 q2
  have := le_abs_self (y₁ - y₂)
  have := neg_abs_le (y₁ - y₂)
  rw [abs_le]
  constructor <;> linarith

end Zaitsev.Proved
