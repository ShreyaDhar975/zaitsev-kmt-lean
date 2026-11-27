import Zaitsev.Proofs.Z96.ClassC

/-!
# Zaitsev (1996b), §1: WP-E — Lemma 1.4 and the conjugate-pair lemma (P)

For a pair `(F₁, F₂) ∈ R_d(τ, ε)` (`PairR`) with **general** covariances `D₁, D₂`, `D = D₁ + D₂`
(quadratic form `Q u = covQuad F₁ u + covQuad F₂ u`), and `s = ‖h‖τ < 1/2`:

* (19) `|⟨D₁(h)u,u⟩ − ⟨D₂(h)u,u⟩| ≤ (ε² + εs + s²) Q u ≤ 2(ε+s)² Q u`;
* (20) bilinear version (polarization);
* (21) means (needs `E ξ₁ = E ξ₂`);
* (22), (23) log-Laplace transforms at `ζ h`, `ζ ∈ ℂ` (`ζ = 1`: (22), `ζ = i`: (23));
* (b) `(F̄₁(h), F̄₂(h)) ∈ R_d(2τ, 2(ε+s))`;
* (P) `(F̄₁(h₁), F̄₂(h₂)) ∈ R_d(2τ, 2(ε + max sₖ + √(‖h₁−h₂‖τ)))`.

Helpers are prefixed `L14_`.  See `Lemma14_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Metric

noncomputable section

namespace Zaitsev.Z96

/-! ## Preliminaries -/

/-- the conditions (2.3) of `R_d(τ,ε)` for given log-Laplace transforms `φ₁, φ₂`. -/
def L14_Bd {d : ℕ} (τ ε : ℝ) (F₁ F₂ : Measure (Vec d)) (φ₁ φ₂ : (Fin d → ℂ) → ℂ) : Prop :=
  ∀ u v : Vec d,
    ‖iteratedFDeriv ℂ 3 φ₁ 0 ![ofReal u, ofReal v, ofReal v] -
        iteratedFDeriv ℂ 3 φ₂ 0 ![ofReal u, ofReal v, ofReal v]‖ ≤
      ε * enorm2 u * τ * (covQuad F₁ v + covQuad F₂ v) ∧
    ‖iteratedFDeriv ℂ 2 φ₁ 0 ![ofReal v, ofReal v] -
        iteratedFDeriv ℂ 2 φ₂ 0 ![ofReal v, ofReal v]‖ ≤
      ε ^ 2 * (covQuad F₁ v + covQuad F₂ v)

theorem L14_iter_eq {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ φ' : (Fin d → ℂ) → ℂ}
    (hφ : IsLogLaplace τ F φ) (hφ' : IsLogLaplace τ F φ') {z : Fin d → ℂ}
    (hz : cnorm2 z * τ < 1) (n : ℕ) : iteratedFDeriv ℂ n φ z = iteratedFDeriv ℂ n φ' z := by
  have hev : φ =ᶠ[𝓝 z] φ' :=
    Filter.eventually_of_mem ((Proved.ClassA_ball_open τ).mem_nhds hz)
      (fun y hy => Proved.ClassA_logL_unique hφ hφ' hy)
  exact (hev.iteratedFDeriv ℂ n).eq_of_nhds

/-- the bounds of `PairR` hold for **any** choice of log-Laplace transforms. -/
theorem L14_bd_of_pairR {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    {φ₁ φ₂ : (Fin d → ℂ) → ℂ} (hL₁ : IsLogLaplace τ F₁ φ₁) (hL₂ : IsLogLaplace τ F₂ φ₂) :
    L14_Bd τ ε F₁ F₂ φ₁ φ₂ := by
  obtain ⟨-, -, ψ₁, ψ₂, h₁, h₂, hb⟩ := hP
  have z := Proved.ClassA_zero_mem (d := d) τ
  intro u v
  rw [L14_iter_eq hL₁ h₁ z 3, L14_iter_eq hL₁ h₁ z 2, L14_iter_eq hL₂ h₂ z 3,
    L14_iter_eq hL₂ h₂ z 2]
  exact hb u v

theorem L14_sub_apply {d : ℕ} {U : Set (Fin d → ℂ)} {φ₁ φ₂ : (Fin d → ℂ) → ℂ}
    (h₁ : AnalyticOnNhd ℂ φ₁ U) (h₂ : AnalyticOnNhd ℂ φ₂ U) {z : Fin d → ℂ} (hz : z ∈ U)
    (n : ℕ) (m : Fin n → (Fin d → ℂ)) :
    iteratedFDeriv ℂ n (φ₁ - φ₂) z m = iteratedFDeriv ℂ n φ₁ z m - iteratedFDeriv ℂ n φ₂ z m := by
  rw [iteratedFDeriv_sub_apply (h₁ z hz).contDiffAt (h₂ z hz).contDiffAt,
    sub_apply]

section Smul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem L14_smul_slot {n : ℕ} (T : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ)
    (m : Fin n → E) (i : Fin n) (c : ℂ) :
    T (Function.update m i (c • m i)) = c * T m := by
  rw [T.map_update_smul, Function.update_eq_self, smul_eq_mul]

theorem L14_smul4 (T : ContinuousMultilinearMap ℂ (fun _ : Fin 4 => E) ℂ) (c : ℂ)
    (w a u v : E) : T ![w, c • a, u, v] = c * T ![w, a, u, v] := by
  rw [← L14_smul_slot T ![w, a, u, v] 1 c]
  congr 1; funext j; fin_cases j <;> simp

theorem L14_smul3 (T : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ) (c : ℂ)
    (a u v : E) : T ![c • a, u, v] = c * T ![a, u, v] := by
  rw [← L14_smul_slot T ![a, u, v] 0 c]
  congr 1; funext j; fin_cases j <;> simp

theorem L14_smul1 (T : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => E) ℂ) (c : ℂ) (a : E) :
    T ![c • a] = c * T ![a] := by
  rw [← L14_smul_slot T ![a] 0 c]
  congr 1; funext j; fin_cases j; simp

end Smul

theorem L14_enorm2_add_le {d : ℕ} (a b : Vec d) : enorm2 (a + b) ≤ enorm2 a + enorm2 b := by
  have := Proved.ClassA_cnorm2_add_le (ofReal a) (ofReal b)
  rwa [← Proved.ClassA_ofReal_add, Proved.ClassA_cnorm2_ofReal, Proved.ClassA_cnorm2_ofReal,
    Proved.ClassA_cnorm2_ofReal] at this

theorem L14_enorm2_sub_le {d : ℕ} (a b : Vec d) : enorm2 (a - b) ≤ enorm2 a + enorm2 b := by
  have := L14_enorm2_add_le a (-b)
  rwa [← sub_eq_add_neg, Proved.ClassA_enorm2_neg] at this

/-- points of the real segment `[a, b]` have norm `≤ max ‖a‖ ‖b‖`. -/
theorem L14_seg_norm {d : ℕ} (a b : Vec d) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    cnorm2 (ofReal a + (t : ℂ) • ofReal (b - a)) ≤ max (enorm2 a) (enorm2 b) := by
  have e : ofReal a + (t : ℂ) • ofReal (b - a) = ofReal ((1 - t) • a + t • b) := by
    funext i; simp [ofReal]; ring
  rw [e, Proved.ClassA_cnorm2_ofReal]
  refine (L14_enorm2_add_le _ _).trans ?_
  rw [Proved.ClassA_enorm2_smul, Proved.ClassA_enorm2_smul, abs_of_nonneg ht.1,
    abs_of_nonneg (by linarith [ht.2])]
  have h1 := le_max_left (enorm2 a) (enorm2 b)
  have h2 := le_max_right (enorm2 a) (enorm2 b)
  nlinarith [ht.1, ht.2, Proved.ClassA_enorm2_nonneg a, Proved.ClassA_enorm2_nonneg b]

theorem L14_Q_nonneg {d : ℕ} (F₁ F₂ : Measure (Vec d)) (v : Vec d) :
    0 ≤ covQuad F₁ v + covQuad F₂ v :=
  add_nonneg (Proved.ClassA_covQuad_nonneg F₁ v) (Proved.ClassA_covQuad_nonneg F₂ v)

/-- `⟨D v,v⟩ ≤ 2⟨D(h) v,v⟩` for `‖h‖τ ≤ 1/2` (from (1.7)). -/
theorem L14_Q_le_two {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (h : Vec d)
    (hh : enorm2 h * τ ≤ 1 / 2) (v : Vec d) : covQuad F v ≤ 2 * covQuad (conj F h) v := by
  have h1 := Proved.ClassA_eq_2_4 hF h (by linarith) v
  have hq := Proved.ClassA_covQuad_nonneg F v
  have := neg_abs_le (covQuad (conj F h) v - covQuad F v)
  nlinarith

/-! ## The core estimate: second derivatives of `φ₁ − φ₂` at `ζ h` -/

/-- **core of (19)**: for complex `ζ`, real `h, u` with `s = |ζ|‖h‖τ < 1/2`,
`|d_u²φ₁(ζh) − d_u²φ₂(ζh)| ≤ (ε² + εs + s²) Q u`. -/
theorem L14_core {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hF₁ : ClassA d τ F₁)
    (hF₂ : ClassA d τ F₂) {φ₁ φ₂ : (Fin d → ℂ) → ℂ} (hL₁ : IsLogLaplace τ F₁ φ₁)
    (hL₂ : IsLogLaplace τ F₂ φ₂) (hb : L14_Bd τ ε F₁ F₂ φ₁ φ₂) (_hε : 0 ≤ ε) (ζ : ℂ)
    (h : Vec d) (hh : ‖ζ‖ * enorm2 h * τ < 1 / 2) (u : Vec d) :
    ‖iteratedFDeriv ℂ 2 φ₁ (ζ • ofReal h) ![ofReal u, ofReal u] -
        iteratedFDeriv ℂ 2 φ₂ (ζ • ofReal h) ![ofReal u, ofReal u]‖ ≤
      (ε ^ 2 + ε * (‖ζ‖ * enorm2 h * τ) + (‖ζ‖ * enorm2 h * τ) ^ 2) *
        (covQuad F₁ u + covQuad F₂ u) := by
  have hτ := hF₁.1
  have hn0 := Proved.ClassA_enorm2_nonneg h
  set s := ‖ζ‖ * enorm2 h * τ with hs
  set Q := covQuad F₁ u + covQuad F₂ u with hQ
  have hQ0 : 0 ≤ Q := L14_Q_nonneg F₁ F₂ u
  have hs0 : 0 ≤ s := mul_nonneg (mul_nonneg (norm_nonneg _) hn0) hτ
  have hcw : cnorm2 (ζ • ofReal h) * τ = s := by
    rw [Proved.ClassA_cnorm2_smul, Proved.ClassA_cnorm2_ofReal]
  have hseg' : ∀ t ∈ Set.Icc (0:ℝ) 1, cnorm2 ((t : ℂ) • (ζ • ofReal h)) * τ < 1 / 2 := by
    intro t ht
    rw [Proved.ClassA_cnorm2_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
      mul_assoc, hcw]
    nlinarith [ht.2]
  have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (0 : Fin d → ℂ) + (t : ℂ) • (ζ • ofReal h) ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    intro t ht; rw [zero_add]; show cnorm2 _ * τ < 1; linarith [hseg' t ht]
  have hwU : ζ • ofReal h ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    show cnorm2 _ * τ < 1; linarith
  have h0U : (0 : Fin d → ℂ) ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := Proved.ClassA_zero_mem τ
  have key := ClassC_seg_bound2 (hL₁.1.sub hL₂.1) 0 (ζ • ofReal h) 2 ![ofReal u, ofReal u]
    hseg (2 * s ^ 2 * Q) (fun t ht => by
      rw [L14_sub_apply hL₁.1 hL₂.1 (hseg t ht), zero_add]
      show ‖iteratedFDeriv ℂ 4 φ₁ _ ![ζ • ofReal h, ζ • ofReal h, ofReal u, ofReal u] -
        iteratedFDeriv ℂ 4 φ₂ _ ![ζ • ofReal h, ζ • ofReal h, ofReal u, ofReal u]‖ ≤ _
      rw [L14_smul4, L14_smul4, ← mul_sub, norm_mul]
      have a1 := lemma_1_3 hF₁ hL₁ (hseg' t ht) (ζ • ofReal h) h u
      have a2 := lemma_1_3 hF₂ hL₂ (hseg' t ht) (ζ • ofReal h) h u
      rw [hcw] at a1 a2
      have a3 := norm_sub_le
        (iteratedFDeriv ℂ 4 φ₁ ((t : ℂ) • (ζ • ofReal h))
          ![ζ • ofReal h, ofReal h, ofReal u, ofReal u])
        (iteratedFDeriv ℂ 4 φ₂ ((t : ℂ) • (ζ • ofReal h))
          ![ζ • ofReal h, ofReal h, ofReal u, ofReal u])
      have e : ‖ζ‖ * (2 * s * (enorm2 h * τ) * (covQuad F₁ u + covQuad F₂ u)) =
          2 * s ^ 2 * Q := by rw [hs, hQ]; ring
      calc _ ≤ ‖ζ‖ * (2 * s * (enorm2 h * τ) * covQuad F₁ u +
              2 * s * (enorm2 h * τ) * covQuad F₂ u) :=
            mul_le_mul_of_nonneg_left (a3.trans (add_le_add a1 a2)) (norm_nonneg _)
        _ = 2 * s ^ 2 * Q := by rw [← e]; ring)
  rw [zero_add, L14_sub_apply hL₁.1 hL₂.1 hwU, L14_sub_apply hL₁.1 hL₂.1 h0U,
    L14_sub_apply hL₁.1 hL₂.1 h0U] at key
  change ‖_ - _ - (iteratedFDeriv ℂ 3 φ₁ 0 ![ζ • ofReal h, ofReal u, ofReal u] -
    iteratedFDeriv ℂ 3 φ₂ 0 ![ζ • ofReal h, ofReal u, ofReal u])‖ ≤ _ at key
  rw [L14_smul3, L14_smul3, ← mul_sub] at key
  set A := iteratedFDeriv ℂ 2 φ₁ (ζ • ofReal h) ![ofReal u, ofReal u] -
    iteratedFDeriv ℂ 2 φ₂ (ζ • ofReal h) ![ofReal u, ofReal u]
  set B := iteratedFDeriv ℂ 2 φ₁ 0 ![ofReal u, ofReal u] -
    iteratedFDeriv ℂ 2 φ₂ 0 ![ofReal u, ofReal u] with hB
  set C := iteratedFDeriv ℂ 3 φ₁ 0 ![ofReal h, ofReal u, ofReal u] -
    iteratedFDeriv ℂ 3 φ₂ 0 ![ofReal h, ofReal u, ofReal u] with hC
  have hBb : ‖B‖ ≤ ε ^ 2 * Q := (hb u u).2
  have hCb : ‖C‖ ≤ ε * enorm2 h * τ * Q := (hb h u).1
  have e : A = (A - B - ζ * C) + B + ζ * C := by ring
  calc ‖A‖ = ‖(A - B - ζ * C) + B + ζ * C‖ := by rw [← e]
    _ ≤ ‖A - B - ζ * C‖ + ‖B‖ + ‖ζ * C‖ := norm_add₃_le
    _ ≤ 2 * s ^ 2 * Q / 2 + ε ^ 2 * Q + ‖ζ‖ * (ε * enorm2 h * τ * Q) := by
        rw [norm_mul]
        exact add_le_add (add_le_add key hBb) (mul_le_mul_of_nonneg_left hCb (norm_nonneg _))
    _ = _ := by rw [hs]; ring

/-! ## Lemma 1.4 (19), (20) -/

/-- **Lemma 1.4 (19)**, sharp form: `|⟨D₁(h)u,u⟩ − ⟨D₂(h)u,u⟩| ≤ (ε² + εs + s²)⟨Du,u⟩`,
`s = ‖h‖τ < 1/2`, `D = D₁ + D₂`. -/
theorem lemma_1_4_19 {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (h : Vec d) (hh : enorm2 h * τ < 1 / 2) (u : Vec d) :
    |covQuad (conj F₁ h) u - covQuad (conj F₂ h) u| ≤
      (ε ^ 2 + ε * (enorm2 h * τ) + (enorm2 h * τ) ^ 2) * (covQuad F₁ u + covQuad F₂ u) := by
  obtain ⟨hF₁, hF₂, φ₁, φ₂, hL₁, hL₂, hb⟩ := hP
  have := hF₁.2.1
  have := hF₂.2.1
  have c := L14_core hF₁ hF₂ hL₁ hL₂ hb hε 1 h (by rwa [norm_one, one_mul]) u
  rw [norm_one, one_mul, one_smul, (Proved.ClassA_d12 hL₁ h u (by linarith)).2,
    (Proved.ClassA_d12 hL₂ h u (by linarith)).2, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at c
  exact c

/-- **Lemma 1.4 (20)**: `|⟨D₁(h)u,v⟩ − ⟨D₂(h)u,v⟩| ≤ (ε² + εs + s²)⟨Du,u⟩^{1/2}⟨Dv,v⟩^{1/2}`. -/
theorem lemma_1_4_20 {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (h : Vec d) (hh : enorm2 h * τ < 1 / 2) (u v : Vec d) :
    |ClassC_covBil (conj F₁ h) u v - ClassC_covBil (conj F₂ h) u v| ≤
      (ε ^ 2 + ε * (enorm2 h * τ) + (enorm2 h * τ) ^ 2) *
        Real.sqrt (covQuad F₁ u + covQuad F₂ u) * Real.sqrt (covQuad F₁ v + covQuad F₂ v) := by
  obtain ⟨hF₁, hF₂, φ₁, φ₂, hL₁, hL₂, hb⟩ := hP
  have := hF₁.2.1
  have := hF₂.2.1
  have hτ := hF₁.1
  have hh1 : enorm2 h * τ < 1 := by linarith
  have hw : cnorm2 (ofReal h) * τ < 1 := by rwa [Proved.ClassA_cnorm2_ofReal]
  have an₁ : AnalyticAt ℂ φ₁ (ofReal h) := hL₁.1 _ hw
  have an₂ : AnalyticAt ℂ φ₂ (ofReal h) := hL₂.1 _ hw
  set S := iteratedFDeriv ℂ 2 φ₁ (ofReal h) - iteratedFDeriv ℂ 2 φ₂ (ofReal h) with hS
  have hSa : ∀ m, S m = iteratedFDeriv ℂ 2 φ₁ (ofReal h) m - iteratedFDeriv ℂ 2 φ₂ (ofReal h) m :=
    fun m => rfl
  have hs0 : 0 ≤ enorm2 h * τ := mul_nonneg (Proved.ClassA_enorm2_nonneg h) hτ
  have key := ClassC_polar_bound S (fun a b => by rw [hSa, hSa, ClassC_T2_symm an₁,
      ClassC_T2_symm an₂]) (fun w => covQuad F₁ w + covQuad F₂ w) (L14_Q_nonneg F₁ F₂)
    (fun t w => by rw [ClassC_covQuad_smul, ClassC_covQuad_smul]; ring)
    (fun a b => by linarith [ClassC_covQuad_par hL₁ a b, ClassC_covQuad_par hL₂ a b])
    (ε := ε ^ 2 + ε * (enorm2 h * τ) + (enorm2 h * τ) ^ 2) (by positivity) (fun w => by
      rw [hSa]
      have c := L14_core hF₁ hF₂ hL₁ hL₂ hb hε 1 h (by rwa [norm_one, one_mul]) w
      rwa [norm_one, one_mul, one_smul] at c) u v
  rwa [hSa, ClassC_T2_real hL₁ h u v hh1, ClassC_T2_real hL₂ h u v hh1, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at key

/-! ## Lemma 1.4 (21) -/

/-- **Lemma 1.4 (21)** (`E ξ₁ = E ξ₂`): `|E⟨ξ̄₁(h),u⟩ − E⟨ξ̄₂(h),u⟩| ≤
(ε² + εs + s²)⟨Dh,h⟩^{1/2}⟨Du,u⟩^{1/2}`. -/
theorem lemma_1_4_21 {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (hm : ∀ u, ∫ x, dot u x ∂F₁ = ∫ x, dot u x ∂F₂) (h : Vec d)
    (hh : enorm2 h * τ < 1 / 2) (u : Vec d) :
    |∫ x, dot u x ∂(conj F₁ h) - ∫ x, dot u x ∂(conj F₂ h)| ≤
      (ε ^ 2 + ε * (enorm2 h * τ) + (enorm2 h * τ) ^ 2) *
        Real.sqrt (covQuad F₁ h + covQuad F₂ h) * Real.sqrt (covQuad F₁ u + covQuad F₂ u) := by
  have hP' := hP
  obtain ⟨hF₁, hF₂, φ₁, φ₂, hL₁, hL₂, -⟩ := hP'
  have := hF₁.2.1
  have := hF₂.2.1
  have hτ := hF₁.1
  have hs0 : 0 ≤ enorm2 h * τ := mul_nonneg (Proved.ClassA_enorm2_nonneg h) hτ
  have hth : ∀ t ∈ Set.Icc (0:ℝ) 1, enorm2 (t • h) * τ ≤ enorm2 h * τ := by
    intro t ht
    rw [Proved.ClassA_enorm2_smul, abs_of_nonneg ht.1, mul_assoc]
    nlinarith [ht.2]
  have hU : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (0 : Fin d → ℂ) + (t : ℂ) • ofReal h ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    intro t ht
    rw [zero_add, ← ClassC_ofReal_smul]
    show cnorm2 _ * τ < 1
    rw [Proved.ClassA_cnorm2_ofReal]; linarith [hth t ht]
  have key := ClassC_seg_bound1 (hL₁.1.sub hL₂.1) 0 (ofReal h) 1 ![ofReal u] hU
    ((ε ^ 2 + ε * (enorm2 h * τ) + (enorm2 h * τ) ^ 2) *
        Real.sqrt (covQuad F₁ h + covQuad F₂ h) * Real.sqrt (covQuad F₁ u + covQuad F₂ u))
    (fun t ht => by
      rw [L14_sub_apply hL₁.1 hL₂.1 (hU t ht), zero_add, ← ClassC_ofReal_smul]
      show ‖iteratedFDeriv ℂ 2 φ₁ _ ![ofReal h, ofReal u] -
        iteratedFDeriv ℂ 2 φ₂ _ ![ofReal h, ofReal u]‖ ≤ _
      have ht' := hth t ht
      rw [ClassC_T2_real hL₁ _ h u (by linarith), ClassC_T2_real hL₂ _ h u (by linarith),
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (lemma_1_4_20 hP hε (t • h) (by linarith) h u).trans ?_
      have ht0 : 0 ≤ enorm2 (t • h) * τ := mul_nonneg (Proved.ClassA_enorm2_nonneg _) hτ
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left ht' hε])
  rw [zero_add, L14_sub_apply hL₁.1 hL₂.1 (by simpa using hU 1 ⟨zero_le_one, le_rfl⟩),
    L14_sub_apply hL₁.1 hL₂.1 (Proved.ClassA_zero_mem τ),
    (Proved.ClassA_d12 hL₁ h u (by linarith)).1, (Proved.ClassA_d12 hL₂ h u (by linarith)).1,
    ← Proved.ClassA_ofReal_zero, (Proved.ClassA_d12 hL₁ 0 u (by simp [enorm2])).1,
    (Proved.ClassA_d12 hL₂ 0 u (by simp [enorm2])).1, Proved.ClassA_conj_zero,
    Proved.ClassA_conj_zero, hm u, sub_self, sub_zero, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at key
  exact key

/-! ## Lemma 1.4 (22), (23) -/

/-- **Lemma 1.4 (22)/(23)**, unified (`E ξ₁ = E ξ₂`): for complex `ζ` with
`s = |ζ|‖h‖τ < 1/2`, `|φ₁(ζh) − φ₂(ζh)| ≤ ½|ζ|²(ε + s)²⟨Dh,h⟩`. -/
theorem lemma_1_4_22c {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (hm : ∀ u, ∫ x, dot u x ∂F₁ = ∫ x, dot u x ∂F₂)
    {φ₁ φ₂ : (Fin d → ℂ) → ℂ} (hL₁ : IsLogLaplace τ F₁ φ₁) (hL₂ : IsLogLaplace τ F₂ φ₂)
    (ζ : ℂ) (h : Vec d) (hh : ‖ζ‖ * enorm2 h * τ < 1 / 2) :
    ‖φ₁ (ζ • ofReal h) - φ₂ (ζ • ofReal h)‖ ≤
      ‖ζ‖ ^ 2 * (ε + ‖ζ‖ * enorm2 h * τ) ^ 2 / 2 * (covQuad F₁ h + covQuad F₂ h) := by
  have hb := L14_bd_of_pairR hP hL₁ hL₂
  obtain ⟨hF₁, hF₂, -⟩ := hP
  have := hF₁.2.1
  have := hF₂.2.1
  have hτ := hF₁.1
  set s := ‖ζ‖ * enorm2 h * τ with hs
  set Q := covQuad F₁ h + covQuad F₂ h with hQ
  have hQ0 : 0 ≤ Q := L14_Q_nonneg F₁ F₂ h
  have hs0 : 0 ≤ s := mul_nonneg (mul_nonneg (norm_nonneg _) (Proved.ClassA_enorm2_nonneg h)) hτ
  have hst : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖(t : ℂ) * ζ‖ * enorm2 h * τ ≤ s := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, hs, mul_assoc,
      mul_assoc, mul_assoc]
    nlinarith [ht.2, mul_nonneg (norm_nonneg ζ) (mul_nonneg (Proved.ClassA_enorm2_nonneg h) hτ)]
  have hU : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (0 : Fin d → ℂ) + (t : ℂ) • (ζ • ofReal h) ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    intro t ht
    rw [zero_add, smul_smul]
    show cnorm2 _ * τ < 1
    rw [Proved.ClassA_cnorm2_smul, Proved.ClassA_cnorm2_ofReal]
    linarith [hst t ht]
  have key := ClassC_seg_bound2 (hL₁.1.sub hL₂.1) 0 (ζ • ofReal h) 0 ![] hU
    (‖ζ‖ ^ 2 * ((ε ^ 2 + ε * s + s ^ 2) * Q)) (fun t ht => by
      show ‖iteratedFDeriv ℂ 2 (φ₁ - φ₂) (0 + (t : ℂ) • (ζ • ofReal h))
        ![ζ • ofReal h, ζ • ofReal h]‖ ≤ _
      rw [L14_sub_apply hL₁.1 hL₂.1 (hU t ht), zero_add, smul_smul]
      rw [ClassC_bil_smul_left, ClassC_bil_smul_right, ClassC_bil_smul_left,
        ClassC_bil_smul_right, ← mul_sub, ← mul_sub, norm_mul, norm_mul, ← mul_assoc, ← pow_two]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hst' := hst t ht
      have ht0 : 0 ≤ ‖(t : ℂ) * ζ‖ * enorm2 h * τ :=
        mul_nonneg (mul_nonneg (norm_nonneg _) (Proved.ClassA_enorm2_nonneg h)) hτ
      refine (L14_core hF₁ hF₂ hL₁ hL₂ hb hε ((t : ℂ) * ζ) h (by linarith) h).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hQ0
      nlinarith [mul_le_mul_of_nonneg_left hst' hε])
  have h0U : (0 : Fin d → ℂ) ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := Proved.ClassA_zero_mem τ
  have hwU : ζ • ofReal h ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    simpa using hU 1 ⟨zero_le_one, le_rfl⟩
  rw [zero_add, L14_sub_apply hL₁.1 hL₂.1 hwU, L14_sub_apply hL₁.1 hL₂.1 h0U,
    L14_sub_apply hL₁.1 hL₂.1 h0U] at key
  simp only [iteratedFDeriv_zero_apply] at key
  change ‖_ - _ - (iteratedFDeriv ℂ 1 φ₁ 0 ![ζ • ofReal h] -
    iteratedFDeriv ℂ 1 φ₂ 0 ![ζ • ofReal h])‖ ≤ _ at key
  rw [L14_smul1, L14_smul1, ← Proved.ClassA_ofReal_zero,
    (Proved.ClassA_d12 hL₁ 0 h (by simp [enorm2])).1,
    (Proved.ClassA_d12 hL₂ 0 h (by simp [enorm2])).1, Proved.ClassA_conj_zero,
    Proved.ClassA_conj_zero, hm h, sub_self, Proved.ClassA_ofReal_zero,
    hL₁.2.1, hL₂.2.1] at key
  simp only [sub_zero, sub_self] at key
  refine key.trans ?_
  have : ε ^ 2 + ε * s + s ^ 2 ≤ (ε + s) ^ 2 := by nlinarith [mul_nonneg hε hs0]
  have := mul_le_mul_of_nonneg_right this hQ0
  have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ ‖ζ‖ ^ 2)
  linarith

/-- **Lemma 1.4 (22)**: `|log E e^{⟨h,ξ₁⟩} − log E e^{⟨h,ξ₂⟩}| ≤ ½(ε + ‖h‖τ)²⟨Dh,h⟩`. -/
theorem lemma_1_4_22 {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (hm : ∀ u, ∫ x, dot u x ∂F₁ = ∫ x, dot u x ∂F₂) (h : Vec d)
    (hh : enorm2 h * τ < 1 / 2) :
    |Real.log (∫ x, Real.exp (dot h x) ∂F₁) - Real.log (∫ x, Real.exp (dot h x) ∂F₂)| ≤
      (ε + enorm2 h * τ) ^ 2 / 2 * (covQuad F₁ h + covQuad F₂ h) := by
  have hP' := hP
  obtain ⟨hF₁, hF₂, φ₁, φ₂, hL₁, hL₂, -⟩ := hP'
  have hw : cnorm2 (ofReal h) * τ < 1 := by rw [Proved.ClassA_cnorm2_ofReal]; linarith
  have hre : ∀ {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}, IsProbabilityMeasure F →
      IsLogLaplace τ F φ → (φ (ofReal h)).re = Real.log (∫ x, Real.exp (dot h x) ∂F) := by
    intro F φ _ hL
    have hexp : Complex.exp (φ (ofReal h)) = ((∫ x, Real.exp (dot h x) ∂F : ℝ) : ℂ) := by
      rw [(hL.2.2 _ hw).2, Proved.ClassA_cLaplace_real]
    have hZp : 0 < ∫ x, Real.exp (dot h x) ∂F :=
      integral_exp_pos (Proved.ClassA_int_exp hL h (by linarith))
    have := congrArg (fun w : ℂ => ‖w‖) hexp
    simp only [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at this
    rw [abs_of_pos hZp] at this
    rw [← this, Real.log_exp]
  have c := lemma_1_4_22c hP hε hm hL₁ hL₂ 1 h (by rwa [norm_one, one_mul])
  rw [norm_one, one_mul, one_pow, one_mul, one_smul] at c
  rw [← hre hF₁.2.1 hL₁, ← hre hF₂.2.1 hL₂, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans c

/-- **Lemma 1.4 (23)**: `|φ₁(it) − φ₂(it)| ≤ ½(ε + ‖t‖τ)²⟨Dt,t⟩`; here
`exp φₖ(it) = E e^{i⟨t,ξₖ⟩}` (`charFunV`). -/
theorem lemma_1_4_23 {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (hm : ∀ u, ∫ x, dot u x ∂F₁ = ∫ x, dot u x ∂F₂)
    {φ₁ φ₂ : (Fin d → ℂ) → ℂ} (hL₁ : IsLogLaplace τ F₁ φ₁) (hL₂ : IsLogLaplace τ F₂ φ₂)
    (t : Vec d) (ht : enorm2 t * τ < 1 / 2) :
    ‖φ₁ (Complex.I • ofReal t) - φ₂ (Complex.I • ofReal t)‖ ≤
      (ε + enorm2 t * τ) ^ 2 / 2 * (covQuad F₁ t + covQuad F₂ t) := by
  have c := lemma_1_4_22c hP hε hm hL₁ hL₂ Complex.I t (by rwa [Complex.norm_I, one_mul])
  rwa [Complex.norm_I, one_mul, one_pow, one_mul] at c

/-- `exp φ(i t) = F̂(t)`. -/
theorem L14_charFun {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    (hL : IsLogLaplace τ F φ) (t : Vec d) (ht : enorm2 t * τ < 1) :
    Complex.exp (φ (Complex.I • ofReal t)) = charFunV F t := by
  have hw : cnorm2 (Complex.I • ofReal t) * τ < 1 := by
    rwa [Proved.ClassA_cnorm2_smul, Complex.norm_I, one_mul, Proved.ClassA_cnorm2_ofReal]
  rw [(hL.2.2 _ hw).2, charFunV]
  rfl

/-! ## Conjugate laws: log-Laplace transform and derivatives -/

/-- the log-Laplace transform of `F̄(h)` is `z ↦ φ(z + h) − φ(h)` (on the `2τ`-ball). -/
theorem L14_conj_logL {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F)
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (h : Vec d) (hh : enorm2 h * τ ≤ 1 / 2) :
    IsLogLaplace (2 * τ) (conj F h)
      ((fun z => φ (z + ofReal h)) + (fun _ => -φ (ofReal h))) := by
  have hh1 : enorm2 h * τ < 1 := by linarith
  have hτ := hF.1
  have iF := Proved.ClassA_int_exp hL h hh1
  set Z := ∫ x, Real.exp (dot h x) ∂F with hZdef
  have hexpZ : Complex.exp (φ (ofReal h)) = (Z : ℂ) := by
    rw [(hL.2.2 _ (by rwa [Proved.ClassA_cnorm2_ofReal])).2, Proved.ClassA_cLaplace_real]
  have hmap : ∀ z : Fin d → ℂ, cnorm2 z * (2 * τ) < 1 → cnorm2 (z + ofReal h) * τ < 1 := by
    intro z hz
    have := Proved.ClassA_cnorm2_add_le z (ofReal h)
    rw [Proved.ClassA_cnorm2_ofReal] at this
    calc cnorm2 (z + ofReal h) * τ ≤ (cnorm2 z + enorm2 h) * τ :=
          mul_le_mul_of_nonneg_right this hτ
      _ < 1 := by nlinarith
  refine ⟨fun z hz => ?_, by simp, fun z hz => ?_⟩
  · exact (AnalyticAt.comp (g := φ) (f := fun w => w + ofReal h) (hL.1 _ (hmap z hz))
      (analyticAt_id.add analyticAt_const)).add analyticAt_const
  · have hz' := hmap z hz
    obtain ⟨hi, he⟩ := hL.2.2 _ hz'
    have key : ∀ x : Vec d, Real.exp (dot h x) • Complex.exp (∑ i, z i * (x i : ℂ)) =
        Complex.exp (∑ i, (z + ofReal h) i * (x i : ℂ)) := by
      intro x
      rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp [dot, ofReal, add_mul, Finset.sum_add_distrib, add_comm]
    constructor
    · rw [conj, integrable_tilted_iff iF]
      exact hi.congr (Eventually.of_forall fun x => (key x).symm)
    · rw [cLaplace, conj, integral_tilted, ← hZdef]
      simp_rw [div_eq_mul_inv, mul_comm _ Z⁻¹, mul_smul, key]
      rw [integral_smul, ← cLaplace, ← he, Pi.add_apply, Complex.exp_add, Complex.exp_neg,
        hexpZ, Complex.real_smul, Complex.ofReal_inv, mul_comm]

/-- derivatives of the conjugate log-Laplace transform at `0`. -/
theorem L14_conj_iter {d : ℕ} {τ : ℝ} {φ : (Fin d → ℂ) → ℂ}
    (hL : AnalyticOnNhd ℂ φ {z | cnorm2 z * τ < 1}) (h : Vec d)
    (hh : cnorm2 (ofReal h) * τ < 1) {n : ℕ} (hn : n ≠ 0) :
    iteratedFDeriv ℂ n ((fun z => φ (z + ofReal h)) + (fun _ => -φ (ofReal h))) 0 =
      iteratedFDeriv ℂ n φ (ofReal h) := by
  have hc1 : ContDiffAt ℂ n (fun z => φ (z + ofReal h)) 0 :=
    (AnalyticAt.comp (g := φ) (f := fun w => w + ofReal h) (hL _ (by simpa using hh))
      (analyticAt_id.add analyticAt_const)).contDiffAt
  have hc2 : ContDiffAt ℂ n (fun _ : Fin d → ℂ => -φ (ofReal h)) 0 := contDiffAt_const
  rw [iteratedFDeriv_add_apply hc1 hc2, iteratedFDeriv_const_of_ne hn, Pi.zero_apply, add_zero,
    iteratedFDeriv_comp_add_right, zero_add]

/-- **third-derivative difference** at a real point: for `s = ‖h‖τ < 1/2`,
`|d_u d_v²φ₁(h) − d_u d_v²φ₂(h)| ≤ (ε + 2s)‖u‖τ⟨Dv,v⟩`. -/
theorem L14_d3 {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hF₁ : ClassA d τ F₁)
    (hF₂ : ClassA d τ F₂) {φ₁ φ₂ : (Fin d → ℂ) → ℂ} (hL₁ : IsLogLaplace τ F₁ φ₁)
    (hL₂ : IsLogLaplace τ F₂ φ₂) (hb : L14_Bd τ ε F₁ F₂ φ₁ φ₂) (h : Vec d)
    (hh : enorm2 h * τ < 1 / 2) (u v : Vec d) :
    ‖iteratedFDeriv ℂ 3 φ₁ (ofReal h) ![ofReal u, ofReal v, ofReal v] -
        iteratedFDeriv ℂ 3 φ₂ (ofReal h) ![ofReal u, ofReal v, ofReal v]‖ ≤
      (ε + 2 * (enorm2 h * τ)) * enorm2 u * τ * (covQuad F₁ v + covQuad F₂ v) := by
  have hτ := hF₁.1
  have hcw : cnorm2 (ofReal h) * τ = enorm2 h * τ := by rw [Proved.ClassA_cnorm2_ofReal]
  have hseg' : ∀ t ∈ Set.Icc (0:ℝ) 1, cnorm2 ((t : ℂ) • ofReal h) * τ < 1 / 2 := by
    intro t ht
    rw [Proved.ClassA_cnorm2_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
      mul_assoc, hcw]
    have : 0 ≤ enorm2 h * τ := mul_nonneg (Proved.ClassA_enorm2_nonneg h) hτ
    nlinarith [ht.2]
  have hU : ∀ t ∈ Set.Icc (0:ℝ) 1,
      (0 : Fin d → ℂ) + (t : ℂ) • ofReal h ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    intro t ht; rw [zero_add]; show cnorm2 _ * τ < 1; linarith [hseg' t ht]
  have key := ClassC_seg_bound1 (hL₁.1.sub hL₂.1) 0 (ofReal h) 3
    ![ofReal u, ofReal v, ofReal v] hU
    (2 * (enorm2 h * τ) * (enorm2 u * τ) * (covQuad F₁ v + covQuad F₂ v)) (fun t ht => by
      rw [L14_sub_apply hL₁.1 hL₂.1 (hU t ht), zero_add]
      show ‖iteratedFDeriv ℂ 4 φ₁ _ ![ofReal h, ofReal u, ofReal v, ofReal v] -
        iteratedFDeriv ℂ 4 φ₂ _ ![ofReal h, ofReal u, ofReal v, ofReal v]‖ ≤ _
      have a1 := lemma_1_3_real hF₁ hL₁ (hseg' t ht) h u v
      have a2 := lemma_1_3_real hF₂ hL₂ (hseg' t ht) h u v
      refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
      ring)
  rw [zero_add, L14_sub_apply hL₁.1 hL₂.1 (by simpa using hU 1 ⟨zero_le_one, le_rfl⟩),
    L14_sub_apply hL₁.1 hL₂.1 (Proved.ClassA_zero_mem τ)] at key
  have h0 := (hb u v).1
  have e : ∀ a b : ℂ, a = (a - b) + b := fun a b => by ring
  rw [e (iteratedFDeriv ℂ 3 φ₁ (ofReal h) ![ofReal u, ofReal v, ofReal v] -
      iteratedFDeriv ℂ 3 φ₂ (ofReal h) ![ofReal u, ofReal v, ofReal v])
    (iteratedFDeriv ℂ 3 φ₁ 0 ![ofReal u, ofReal v, ofReal v] -
      iteratedFDeriv ℂ 3 φ₂ 0 ![ofReal u, ofReal v, ofReal v])]
  refine (norm_add_le _ _).trans ((add_le_add key h0).trans (le_of_eq ?_))
  ring

/-! ## The conjugate-pair lemma (P) and Lemma 1.4 b) -/

/-- **(P) conjugate-pair lemma**: `(F₁,F₂) ∈ R_d(τ,ε)`, `‖hₖ‖τ < 1/2` ⇒
`(F̄₁(h₁), F̄₂(h₂)) ∈ R_d(2τ, 2(ε + max ‖hₖ‖τ + √(‖h₁ − h₂‖τ)))`. -/
theorem L14_P {d : ℕ} {τ ε : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (h₁ h₂ : Vec d) (hh₁ : enorm2 h₁ * τ < 1 / 2) (hh₂ : enorm2 h₂ * τ < 1 / 2) :
    PairR d (2 * τ)
      (2 * (ε + max (enorm2 h₁ * τ) (enorm2 h₂ * τ) + Real.sqrt (enorm2 (h₁ - h₂) * τ)))
      (conj F₁ h₁) (conj F₂ h₂) := by
  obtain ⟨hF₁, hF₂, φ₁, φ₂, hL₁, hL₂, hb⟩ := hP
  have hτ := hF₁.1
  have := hF₁.2.1
  have := hF₂.2.1
  set s₁ := enorm2 h₁ * τ with hs₁
  set s₂ := enorm2 h₂ * τ with hs₂
  set s := max s₁ s₂ with hs
  set δ := enorm2 (h₁ - h₂) * τ with hδ
  have hs₁0 : 0 ≤ s₁ := mul_nonneg (Proved.ClassA_enorm2_nonneg _) hτ
  have hs₂0 : 0 ≤ s₂ := mul_nonneg (Proved.ClassA_enorm2_nonneg _) hτ
  have hδ0 : 0 ≤ δ := mul_nonneg (Proved.ClassA_enorm2_nonneg _) hτ
  have hss : s < 1 / 2 := max_lt hh₁ hh₂
  have hδ1 : δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (L14_enorm2_sub_le h₁ h₂) hτ
    rw [add_mul] at this; linarith
  have hsq := Real.sq_sqrt hδ0
  have hsq0 := Real.sqrt_nonneg δ
  have hsq1 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hδsq : δ ≤ Real.sqrt δ := by nlinarith
  -- the segment from `h₂` to `h₁`
  have hseg' : ∀ t ∈ Set.Icc (0:ℝ) 1,
      cnorm2 (ofReal h₂ + (t : ℂ) • ofReal (h₁ - h₂)) * τ < 1 / 2 := by
    intro t ht
    have := mul_le_mul_of_nonneg_right (L14_seg_norm h₂ h₁ ht) hτ
    rw [max_mul_of_nonneg _ _ hτ] at this
    have : max s₂ s₁ = s := max_comm _ _
    linarith
  have hU : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ofReal h₂ + (t : ℂ) • ofReal (h₁ - h₂) ∈ {z : Fin d → ℂ | cnorm2 z * τ < 1} := by
    intro t ht; show cnorm2 _ * τ < 1; linarith [hseg' t ht]
  have hend : ofReal h₂ + ofReal (h₁ - h₂) = ofReal h₁ := by
    rw [← Proved.ClassA_ofReal_add, add_sub_cancel]
  have hb₂ := L14_bd_of_pairR ⟨hF₁, hF₂, φ₁, φ₂, hL₁, hL₂, hb⟩ hL₁ hL₂
  have hw₁ : cnorm2 (ofReal h₁) * τ < 1 := by rw [Proved.ClassA_cnorm2_ofReal]; linarith
  have hw₂ : cnorm2 (ofReal h₂) * τ < 1 := by rw [Proved.ClassA_cnorm2_ofReal]; linarith
  have hq₁ := L14_Q_le_two hF₁ h₁ hh₁.le
  have hq₂ := L14_Q_le_two hF₂ h₂ hh₂.le
  refine ⟨Proved.ClassA_conj_mem hF₁ h₁ hh₁.le, Proved.ClassA_conj_mem hF₂ h₂ hh₂.le, _, _,
    L14_conj_logL hF₁ hL₁ h₁ hh₁.le, L14_conj_logL hF₂ hL₂ h₂ hh₂.le, fun u v => ?_⟩
  rw [L14_conj_iter hL₁.1 h₁ hw₁ (by norm_num), L14_conj_iter hL₂.1 h₂ hw₂ (by norm_num),
    L14_conj_iter hL₁.1 h₁ hw₁ (by norm_num), L14_conj_iter hL₂.1 h₂ hw₂ (by norm_num)]
  have hQ₁ := hq₁ v
  have hQ₂ := hq₂ v
  have hQ₁0 := Proved.ClassA_covQuad_nonneg F₁ v
  have hQ₂0 := Proved.ClassA_covQuad_nonneg F₂ v
  have hu0 : 0 ≤ enorm2 u * τ := mul_nonneg (Proved.ClassA_enorm2_nonneg u) hτ
  constructor
  · -- third derivatives
    have A := ClassC_seg_bound1 hL₁.1 (ofReal h₂) (ofReal (h₁ - h₂)) 3
      ![ofReal u, ofReal v, ofReal v] hU (2 * δ * (enorm2 u * τ) * covQuad F₁ v)
      (fun t ht => lemma_1_3_real hF₁ hL₁ (hseg' t ht) (h₁ - h₂) u v)
    rw [hend] at A
    have B := L14_d3 hF₁ hF₂ hL₁ hL₂ hb₂ h₂ hh₂ u v
    have e : ∀ a b c : ℂ, a - c = (a - b) + (b - c) := fun a b c => by ring
    rw [e _ (iteratedFDeriv ℂ 3 φ₁ (ofReal h₂) ![ofReal u, ofReal v, ofReal v])]
    refine (norm_add_le _ _).trans ((add_le_add A B).trans ?_)
    have hs2 : s₂ ≤ s := le_max_right _ _
    have e2 : 2 * (ε + s + Real.sqrt δ) * enorm2 u * (2 * τ) *
        (covQuad (conj F₁ h₁) v + covQuad (conj F₂ h₂) v) =
        (ε + s + Real.sqrt δ) * (enorm2 u * τ) *
          (2 * covQuad (conj F₁ h₁) v + 2 * covQuad (conj F₂ h₂) v) * 2 := by ring
    rw [e2]
    have k1 : 2 * δ * (enorm2 u * τ) * covQuad F₁ v ≤
        2 * Real.sqrt δ * (enorm2 u * τ) * covQuad F₁ v := by gcongr
    have k2 : (ε + 2 * s₂) * enorm2 u * τ * (covQuad F₁ v + covQuad F₂ v) ≤
        2 * (ε + s) * (enorm2 u * τ) * (covQuad F₁ v + covQuad F₂ v) := by
      have a : ε + 2 * s₂ ≤ 2 * (ε + s) := by linarith
      have := mul_le_mul_of_nonneg_right a (mul_nonneg hu0 (L14_Q_nonneg F₁ F₂ v))
      calc _ = (ε + 2 * s₂) * ((enorm2 u * τ) * (covQuad F₁ v + covQuad F₂ v)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have k3 : (ε + s + Real.sqrt δ) * (enorm2 u * τ) * (covQuad F₁ v + covQuad F₂ v) ≤
        (ε + s + Real.sqrt δ) * (enorm2 u * τ) *
          (2 * covQuad (conj F₁ h₁) v + 2 * covQuad (conj F₂ h₂) v) := by
      have a : covQuad F₁ v + covQuad F₂ v ≤
          2 * covQuad (conj F₁ h₁) v + 2 * covQuad (conj F₂ h₂) v := by linarith
      have : 0 ≤ ε + s + Real.sqrt δ := by linarith [le_max_left s₁ s₂]
      exact mul_le_mul_of_nonneg_left a (mul_nonneg this hu0)
    have k4 : 0 ≤ Real.sqrt δ * (enorm2 u * τ) * covQuad F₂ v := by positivity
    linarith
  · -- second derivatives
    have A := ClassC_seg_bound1 hL₁.1 (ofReal h₂) (ofReal (h₁ - h₂)) 2
      ![ofReal v, ofReal v] hU (δ * covQuad F₁ v)
      (fun t ht => by
        exact ClassC_bound3 hF₁ hL₁ (hU t ht) (h₁ - h₂) v)
    rw [hend] at A
    have B := L14_core hF₁ hF₂ hL₁ hL₂ hb₂ hε 1 h₂ (by rwa [norm_one, one_mul]) v
    rw [norm_one, one_mul, one_smul] at B
    have e : ∀ a b c : ℂ, a - c = (a - b) + (b - c) := fun a b c => by ring
    rw [e _ (iteratedFDeriv ℂ 2 φ₁ (ofReal h₂) ![ofReal v, ofReal v])]
    refine (norm_add_le _ _).trans ((add_le_add A B).trans ?_)
    have hs2 : s₂ ≤ s := le_max_right _ _
    have hs0 : 0 ≤ s := hs₂0.trans hs2
    have k1 : ε ^ 2 + ε * s₂ + s₂ ^ 2 ≤ ε ^ 2 + ε * s + s ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs2 hε]
    have k2 : δ * covQuad F₁ v + (ε ^ 2 + ε * s₂ + s₂ ^ 2) * (covQuad F₁ v + covQuad F₂ v) ≤
        (δ + ε ^ 2 + ε * s + s ^ 2) * (covQuad F₁ v + covQuad F₂ v) := by
      have := mul_le_mul_of_nonneg_right k1 (L14_Q_nonneg F₁ F₂ v)
      nlinarith [mul_nonneg hδ0 hQ₂0]
    refine k2.trans ?_
    have k3 : (δ + ε ^ 2 + ε * s + s ^ 2) * (covQuad F₁ v + covQuad F₂ v) ≤
        (δ + ε ^ 2 + ε * s + s ^ 2) *
          (2 * covQuad (conj F₁ h₁) v + 2 * covQuad (conj F₂ h₂) v) := by
      have a : covQuad F₁ v + covQuad F₂ v ≤
          2 * covQuad (conj F₁ h₁) v + 2 * covQuad (conj F₂ h₂) v := by linarith
      have : 0 ≤ δ + ε ^ 2 + ε * s + s ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left a this
    refine k3.trans ?_
    have k4 : 2 * (δ + ε ^ 2 + ε * s + s ^ 2) ≤ (2 * (ε + s + Real.sqrt δ)) ^ 2 := by
      have e4 : (2 * (ε + s + Real.sqrt δ)) ^ 2 = 4 * (ε ^ 2 + s ^ 2 + Real.sqrt δ ^ 2) +
          8 * (ε * s) + 8 * (ε * Real.sqrt δ) + 8 * (s * Real.sqrt δ) := by ring
      rw [e4, hsq]
      linarith [mul_nonneg hε hs0, mul_nonneg hε hsq0, mul_nonneg hs0 hsq0, sq_nonneg ε,
        sq_nonneg s]
    have k5 : 0 ≤ covQuad (conj F₁ h₁) v + covQuad (conj F₂ h₂) v := L14_Q_nonneg _ _ v
    have := mul_le_mul_of_nonneg_right k4 k5
    linarith

/-- `PairR` is monotone in `ε ≥ 0`. -/
theorem L14_pairR_mono_eps {d : ℕ} {τ ε ε' : ℝ} {F₁ F₂ : Measure (Vec d)}
    (hP : PairR d τ ε F₁ F₂) (hε : 0 ≤ ε) (hle : ε ≤ ε') : PairR d τ ε' F₁ F₂ := by
  obtain ⟨hF₁, hF₂, φ₁, φ₂, hL₁, hL₂, hb⟩ := hP
  refine ⟨hF₁, hF₂, φ₁, φ₂, hL₁, hL₂, fun u v => ⟨(hb u v).1.trans ?_, (hb u v).2.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
      (Proved.ClassA_enorm2_nonneg u)) hF₁.1) (L14_Q_nonneg F₁ F₂ v)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε hle 2) (L14_Q_nonneg F₁ F₂ v)

/-- **(P)** in the paper's form: if `σ‖h₁ − h₂‖ ≤ ⟨D(h₁−h₂), h₁−h₂⟩^{1/2}` (e.g. `σ² = λ_min(D)`),
then `(F̄₁(h₁), F̄₂(h₂)) ∈ R_d(2τ, 2(ε + max ‖hₖ‖τ + (τσ⁻¹‖D^{1/2}(h₁−h₂)‖)^{1/2}))`. -/
theorem L14_P_sigma {d : ℕ} {τ ε σ : ℝ} {F₁ F₂ : Measure (Vec d)} (hP : PairR d τ ε F₁ F₂)
    (hε : 0 ≤ ε) (h₁ h₂ : Vec d) (hh₁ : enorm2 h₁ * τ < 1 / 2) (hh₂ : enorm2 h₂ * τ < 1 / 2)
    (hσ : 0 < σ)
    (hD : σ * enorm2 (h₁ - h₂) ≤ Real.sqrt (covQuad F₁ (h₁ - h₂) + covQuad F₂ (h₁ - h₂))) :
    PairR d (2 * τ)
      (2 * (ε + max (enorm2 h₁ * τ) (enorm2 h₂ * τ) +
        Real.sqrt (τ / σ * Real.sqrt (covQuad F₁ (h₁ - h₂) + covQuad F₂ (h₁ - h₂)))))
      (conj F₁ h₁) (conj F₂ h₂) := by
  have hτ := hP.1.1
  refine L14_pairR_mono_eps (L14_P hP hε h₁ h₂ hh₁ hh₂) ?_ ?_
  · have : 0 ≤ max (enorm2 h₁ * τ) (enorm2 h₂ * τ) :=
      le_max_of_le_left (mul_nonneg (Proved.ClassA_enorm2_nonneg _) hτ)
    positivity
  · have k : enorm2 (h₁ - h₂) * τ ≤
        τ / σ * Real.sqrt (covQuad F₁ (h₁ - h₂) + covQuad F₂ (h₁ - h₂)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
      nlinarith [mul_le_mul_of_nonneg_left hD hτ]
    have := Real.sqrt_le_sqrt k
    linarith

end Zaitsev.Z96
