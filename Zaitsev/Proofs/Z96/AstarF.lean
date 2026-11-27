import Zaitsev.Proofs.Z96.GaussA
import Zaitsev.Proofs.Z96.FourierB
import Zaitsev.Proofs.Z96.ClassC

/-!
# Zaitsev (1996b), WP-F: the class `A*_d(τ,δ,ρ)` for a general covariance, and (S) stability

`AF_Astar d τ δ ρ σ F` is Definition 2.12 of 1996b for a general covariance `D = cov F`, stated
through quadratic forms: `G_d(D)` is `gaNorm (covQuad F)`, `⟨D⁻¹v,v⟩` is `gaQInv (covQuad F) v`,
and `σ` is a Rayleigh lower bound `σ²‖v‖² ≤ ⟨Dv,v⟩` (instead of the exact minimal eigenvalue).
The factor `(2π)^{-d}` is moved to the right-hand side as in `ClassAstar`.

Helper names are prefixed `AF_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false

namespace Zaitsev.Z96

variable {d : ℕ}

/-- the Fourier region `{t : ρ ‖t‖ τ d ≥ 1}` of Definition 2.12. -/
def AF_region (d : ℕ) (τ ρ : ℝ) : Set (Vec d) := {t : Vec d | 1 ≤ ρ * enorm2 t * τ * d}

/-- **Definition 2.12 of 1996b, general covariance.** `F ∈ A*_d(τ, δ, ρ)` with respect to
`D = cov F` and a Rayleigh lower bound `σ` (`σ²‖v‖² ≤ ⟨Dv,v⟩`):
for all `h` with `‖h‖τ < 1` and all `v`,
`∫_{ρ‖t‖τd ≥ 1} |F̄(h)^(t)| dt ≤ (2π)^d τ²d² σ⁻² G_d(D)` and
`∫_{ρ‖t‖τd ≥ 1} |⟨t,v⟩| |F̄(h)^(t)| dt ≤ (2π)^d ⟨D⁻¹v,v⟩^{1/2} G_d(D) / δ`. -/
def AF_Astar (d : ℕ) (τ δ ρ σ : ℝ) (F : Measure (Vec d)) : Prop :=
  ClassA d τ F ∧ 0 < σ ∧ (∀ v : Vec d, σ ^ 2 * enorm2 v ^ 2 ≤ covQuad F v) ∧
  ∀ h : Vec d, enorm2 h * τ < 1 → ∀ v : Vec d,
    (∫⁻ t in AF_region d τ ρ, ‖charFunV (conj F h) t‖ₑ) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ d *
          (τ ^ 2 * (d : ℝ) ^ 2 / σ ^ 2 * gaNorm (covQuad F))) ∧
    (∫⁻ t in AF_region d τ ρ, ‖(dot t v : ℂ) * charFunV (conj F h) t‖ₑ) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ d *
          (Real.sqrt (gaQInv (covQuad F) v) * gaNorm (covQuad F) / δ))

/-! ## Basic consequences -/

theorem AF_memLp {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (i : Fin d) :
    MemLp (fun x : Vec d => x i) 2 F := by
  obtain ⟨_, _, φ, hL, _⟩ := hF
  refine (memLp_two_iff_integrable_sq (continuous_apply i).aestronglyMeasurable).mpr ?_
  exact (ClassA_int_sq hL (Pi.single i 1)).congr (Eventually.of_forall fun x => by
    simp [dot, Pi.single_apply])

/-- the covariance of an `A*` law is positive definite. -/
theorem AF_isPDQuad {τ δ ρ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ δ ρ σ F) :
    IsPDQuad (covQuad F) := by
  obtain ⟨hA, hσ, hlow, -⟩ := hF
  have := hA.2.1
  refine ⟨gaCovMat F, GA_covMat_posDef (AF_memLp hA) hσ (fun v => ?_), GA_covQuad_eq (AF_memLp hA)⟩
  rw [← GA_enorm2_sq]; exact hlow v

theorem AF_covQuad_add_const {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (a v : Vec d) :
    covQuad (F.map (· + a)) v = covQuad F v := by
  obtain ⟨_, hP, φ, hL, _⟩ := hF
  have h := ClassA_covQuad_map hL (1 : Matrix (Fin d) (Fin d) ℝ) a v
  simp only [Matrix.one_mulVec] at h
  rw [h]
  congr 1
  funext j
  simp [ClassA_AT, Matrix.one_apply]

/-! ## Translation (centring) -/

/-- `A*` is invariant under translations (e.g. centring). -/
theorem AF_add_const {τ δ ρ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ δ ρ σ F)
    (a : Vec d) : AF_Astar d τ δ ρ σ (F.map (· + a)) := by
  obtain ⟨hA, hσ, hlow, hb⟩ := hF
  have hq : covQuad (F.map (· + a)) = covQuad F := funext (AF_covQuad_add_const hA a)
  refine ⟨FB_classA_add_const hA a, hσ, fun v => by rw [hq]; exact hlow v, fun h hh v => ?_⟩
  rw [hq]
  obtain ⟨b1, b2⟩ := hb h hh v
  refine ⟨?_, ?_⟩
  · simp_rw [FB_enorm_charFun_conj_map_add]; exact b1
  · simp_rw [eNorm_mul, FB_enorm_charFun_conj_map_add]
    simp_rw [eNorm_mul] at b2; exact b2

/-! ## Bridge from the `σ² I` class `ClassAstar` -/

theorem AF_covQuad_scalar {τ : ℝ} {F : Measure (Vec d)} (hA : ClassA d τ F) {s2 : ℝ}
    (hcov : HasCovScalar F s2) (v : Vec d) : covQuad F v = s2 * enorm2 v ^ 2 := by
  have := hA.2.1
  rw [GA_covQuad_eq (AF_memLp hA), GA_enorm2_sq]
  simp only [gaQF, gaCovMat, Matrix.mulVec, dotProduct, dot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [hcov, if_pos rfl]; ring
  · intro j _ hj; rw [hcov, if_neg (Ne.symm hj)]; ring
  · simp

theorem AF_qinv_scalar {σ : ℝ} (hσ : 0 < σ) (v : Vec d) :
    gaQInv (fun u : Vec d => σ ^ 2 * enorm2 u ^ 2) v = enorm2 v ^ 2 / σ ^ 2 := by
  have hs : 0 < σ ^ 2 := by positivity
  have h := GA_loewner (GA_isPDQuad_dot (d := d)) hs hs
    (Q' := fun u : Vec d => σ ^ 2 * enorm2 u ^ 2)
    (fun u => by rw [GA_enorm2_sq]) (fun u => by rw [GA_enorm2_sq]) v
  rw [GA_qinv_dot, ← GA_enorm2_sq] at h
  rw [div_eq_inv_mul]
  exact le_antisymm h.2 h.1

theorem AF_sqrt_qinv_scalar {σ : ℝ} (hσ : 0 < σ) (v : Vec d) :
    Real.sqrt (gaQInv (fun u : Vec d => σ ^ 2 * enorm2 u ^ 2) v) = enorm2 v / σ := by
  rw [AF_qinv_scalar hσ, ← div_pow, Real.sqrt_sq (div_nonneg (ClassA_enorm2_nonneg v) hσ.le)]

/-- **Bridge**: the `σ² I` class `ClassAstar` of `Defs.lean` is exactly the general-covariance
class `AF_Astar` together with `cov F = σ² I`. -/
theorem AF_classAstar_iff {τ δ ρ σ : ℝ} {F : Measure (Vec d)} :
    ClassAstar d τ δ ρ σ F ↔ AF_Astar d τ δ ρ σ F ∧ HasCovScalar F (σ ^ 2) := by
  have key : ∀ (hA : ClassA d τ F) (hσ : 0 < σ) (hcov : HasCovScalar F (σ ^ 2)),
      gaNorm (covQuad F) = ((2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ d)⁻¹ ∧
      ∀ v, Real.sqrt (gaQInv (covQuad F) v) = enorm2 v / σ := by
    intro hA hσ hcov
    have hq : covQuad F = fun u => σ ^ 2 * enorm2 u ^ 2 := funext (AF_covQuad_scalar hA hcov)
    rw [hq]
    exact ⟨GA_gaNorm_scalar' hσ, AF_sqrt_qinv_scalar hσ⟩
  constructor
  · rintro ⟨hA, hσ, hcov, hb⟩
    obtain ⟨hG, hQ⟩ := key hA hσ hcov
    refine ⟨⟨hA, hσ, fun v => (AF_covQuad_scalar hA hcov v).ge, fun h hh v => ?_⟩, hcov⟩
    obtain ⟨b1, b2⟩ := hb h hh v
    rw [hG, hQ]
    refine ⟨b1.trans_eq ?_, b2.trans_eq ?_⟩
    · congr 2; field_simp
    · congr 2; field_simp
  · rintro ⟨⟨hA, hσ, -, hb⟩, hcov⟩
    obtain ⟨hG, hQ⟩ := key hA hσ hcov
    refine ⟨hA, hσ, hcov, fun h hh v => ?_⟩
    obtain ⟨b1, b2⟩ := hb h hh v
    rw [hG] at b1 b2; rw [hQ v] at b2
    refine ⟨b1.trans_eq ?_, b2.trans_eq ?_⟩
    · congr 2; field_simp
    · congr 2; field_simp

/-! ## (S) stability under conjugation -/

theorem AF_ofReal_add (a b : Vec d) : ofReal (a + b) = ofReal a + ofReal b := by
  funext i; simp [ofReal]

theorem AF_enorm2_add_le (a b : Vec d) : enorm2 (a + b) ≤ enorm2 a + enorm2 b := by
  have := ClassA_cnorm2_add_le (ofReal a) (ofReal b)
  rwa [← AF_ofReal_add, ClassA_cnorm2_ofReal, ClassA_cnorm2_ofReal, ClassA_cnorm2_ofReal] at this

theorem AF_region_two (τ ρ : ℝ) : AF_region d (2 * τ) (ρ / 2) = AF_region d τ ρ := by
  ext t; simp only [AF_region, Set.mem_ofPred_eq]
  rw [show ρ / 2 * enorm2 t * (2 * τ) * d = ρ * enorm2 t * τ * d by ring]

theorem AF_exp_half_sq : Real.exp (1 / 2) ^ 2 ≤ 3 := by
  rw [← Real.exp_nat_mul]; norm_num
  linarith [Real.exp_one_lt_d9]

/-- **(S), conjugation.** If `F ∈ A*_d(τ,δ,ρ)` (w.r.t. `D`, `σ`) and `‖h‖τ ≤ 1/4`,
`d‖h‖τ ≤ 1`, then `F̄(h) ∈ A*_d(2τ, δ/2, ρ/2)` with respect to its own covariance `D(h)` and
the Rayleigh bound `σ(h) = (1 − ‖h‖τ)^{1/2} σ`. (1996b: `A*(τ,4,4) → A*(2τ,2,2)`.) -/
theorem AF_conj {τ δ ρ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ δ ρ σ F) (hδ : 0 < δ)
    (h : Vec d) (hh : enorm2 h * τ ≤ 1 / 4) (hd : d * (enorm2 h * τ) ≤ 1) :
    AF_Astar d (2 * τ) (δ / 2) (ρ / 2) (Real.sqrt (1 - enorm2 h * τ) * σ) (conj F h) := by
  have hPD := AF_isPDQuad hF
  obtain ⟨hA, hσ, hlow, hb⟩ := hF
  set ε := enorm2 h * τ with hεdef
  have hτ := hA.1
  have hε0 : 0 ≤ ε := mul_nonneg (ClassA_enorm2_nonneg h) hτ
  have hh1 : ε < 1 := by linarith
  have h24 := ClassA_eq_2_4 hA h hh1
  rw [← hεdef] at h24
  have hQnn : ∀ u, 0 ≤ covQuad F u := ClassA_covQuad_nonneg F
  have hlo : ∀ u, (1 - ε) * covQuad F u ≤ covQuad (conj F h) u := fun u => by
    have := neg_abs_le (covQuad (conj F h) u - covQuad F u); have := h24 u; have := hQnn u
    nlinarith
  have hhi : ∀ u, covQuad (conj F h) u ≤ (1 + ε) * covQuad F u := fun u => by
    have := le_abs_self (covQuad (conj F h) u - covQuad F u); have := h24 u; have := hQnn u
    nlinarith
  have hL := GA_loewner_eps hPD hε0 hh1 hlo hhi
  -- Gaussian normaliser comparison
  set k := Real.exp (d * ε / 2) with hk
  have hk0 : 0 < k := Real.exp_pos _
  have hG : gaNorm (covQuad F) ≤ k * gaNorm (covQuad (conj F h)) := by
    have h12 := (lemma_1_1_12 hA h (by linarith)).1
    rw [← hεdef] at h12
    have e1 : gaNorm (covQuad F) = ((2 * Real.pi) ^ d)⁻¹ * ClassC_gaussMass (covQuad F) := rfl
    have e2 : gaNorm (covQuad (conj F h)) =
        ((2 * Real.pi) ^ d)⁻¹ * ClassC_gaussMass (covQuad (conj F h)) := rfl
    have hk' : k * Real.exp (-(d * ε) / 2) = 1 := by
      rw [hk, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    have hc : 0 < ((2 * Real.pi) ^ d)⁻¹ := by positivity
    have hM : ClassC_gaussMass (covQuad F) ≤ k * ClassC_gaussMass (covQuad (conj F h)) := by
      calc ClassC_gaussMass (covQuad F)
          = k * (Real.exp (-(d * ε) / 2) * ClassC_gaussMass (covQuad F)) := by
            rw [← mul_assoc, hk', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left h12 hk0.le
    rw [e1, e2]
    calc ((2 * Real.pi) ^ d)⁻¹ * ClassC_gaussMass (covQuad F)
        ≤ ((2 * Real.pi) ^ d)⁻¹ * (k * ClassC_gaussMass (covQuad (conj F h))) :=
          mul_le_mul_of_nonneg_left hM hc.le
      _ = _ := by ring
  have hk1 : k ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
  have hk2 : k ^ 2 ≤ 3 :=
    (pow_le_pow_left₀ hk0.le hk1 2).trans AF_exp_half_sq
  have hGh0 := GA_gaNorm_nonneg (covQuad (conj F h))
  -- new Rayleigh bound
  have h1ε : 0 < 1 - ε := by linarith
  have hσ' : 0 < Real.sqrt (1 - ε) * σ := mul_pos (Real.sqrt_pos.mpr h1ε) hσ
  have hσ'sq : (Real.sqrt (1 - ε) * σ) ^ 2 = (1 - ε) * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1ε.le]
  refine ⟨ClassA_conj_mem hA h (by linarith), hσ', fun v => ?_, fun h₂ hh₂ v => ?_⟩
  · rw [hσ'sq, mul_assoc]; exact lemma_1_1_13_pt hA h hh1 hlow v
  · have hsum : enorm2 (h + h₂) * τ < 1 := by
      have h3 := mul_le_mul_of_nonneg_right (AF_enorm2_add_le h h₂) hτ
      have e1 : (enorm2 h + enorm2 h₂) * τ = ε + enorm2 h₂ * τ := by rw [hεdef]; ring
      have e2 : enorm2 h₂ * (2 * τ) = 2 * (enorm2 h₂ * τ) := by ring
      rw [e1] at h3; rw [e2] at hh₂
      linarith
    rw [remark_1_1 hA h h₂ hh1, AF_region_two]
    obtain ⟨b1, b2⟩ := hb (h + h₂) hsum v
    have h2π : 0 ≤ (2 * Real.pi) ^ d := by positivity
    refine ⟨b1.trans (ENNReal.ofReal_le_ofReal ?_), b2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · refine mul_le_mul_of_nonneg_left ?_ h2π
      rw [hσ'sq]
      have hs2 : 0 < σ ^ 2 := by positivity
      have hk4 : k ≤ 4 := hk1.trans ((Real.exp_le_exp.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num)))
      have hc0 : 0 ≤ τ ^ 2 * (d : ℝ) ^ 2 / σ ^ 2 := by positivity
      have hd1 : τ ^ 2 * (d : ℝ) ^ 2 / σ ^ 2 ≤ τ ^ 2 * (d : ℝ) ^ 2 / ((1 - ε) * σ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_of_le_one_left hs2.le (by linarith))
      calc τ ^ 2 * (d : ℝ) ^ 2 / σ ^ 2 * gaNorm (covQuad F)
          ≤ τ ^ 2 * (d : ℝ) ^ 2 / σ ^ 2 * (4 * gaNorm (covQuad (conj F h))) :=
            mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_right hk4 hGh0)) hc0
        _ ≤ τ ^ 2 * (d : ℝ) ^ 2 / ((1 - ε) * σ ^ 2) * (4 * gaNorm (covQuad (conj F h))) :=
            mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ = (2 * τ) ^ 2 * (d : ℝ) ^ 2 / ((1 - ε) * σ ^ 2) * gaNorm (covQuad (conj F h)) := by
            ring
    · refine mul_le_mul_of_nonneg_left ?_ h2π
      have hqi : gaQInv (covQuad F) v ≤ (1 + ε) * gaQInv (covQuad (conj F h)) v := by
        have := (hL v).1
        rw [inv_mul_le_iff₀ (by linarith)] at this; exact this
      have hsq : Real.sqrt (gaQInv (covQuad F) v) ≤ Real.sqrt (1 + ε) * Real.sqrt (gaQInv (covQuad (conj F h)) v) := by
        rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hqi
      have hs0 := Real.sqrt_nonneg (gaQInv (covQuad (conj F h)) v)
      have hsk0 : 0 ≤ Real.sqrt (1 + ε) := Real.sqrt_nonneg _
      have hs1 : Real.sqrt (1 + ε) * k ≤ 2 := by
        have h1 : (Real.sqrt (1 + ε) * k) ^ 2 ≤ 2 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
          calc (1 + ε) * k ^ 2 ≤ (5 / 4) * 3 :=
                mul_le_mul (by linarith) hk2 (sq_nonneg _) (by norm_num)
            _ ≤ 2 ^ 2 := by norm_num
        exact abs_le_of_sq_le_sq' h1 (by norm_num) |>.2
      rw [div_le_div_iff₀ hδ (by linarith)]
      calc Real.sqrt (gaQInv (covQuad F) v) * gaNorm (covQuad F) * (δ / 2)
          ≤ (Real.sqrt (1 + ε) * Real.sqrt (gaQInv (covQuad (conj F h)) v)) * (k * gaNorm (covQuad (conj F h))) * (δ / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hsq hG (GA_gaNorm_nonneg _)
              (mul_nonneg hsk0 hs0)) (by positivity)
        _ = (Real.sqrt (1 + ε) * k) * (Real.sqrt (gaQInv (covQuad (conj F h)) v) *
              gaNorm (covQuad (conj F h)) * δ / 2) := by ring
        _ ≤ 2 * (Real.sqrt (gaQInv (covQuad (conj F h)) v) * gaNorm (covQuad (conj F h)) * δ / 2) :=
            mul_le_mul_of_nonneg_right hs1 (by positivity)
        _ = Real.sqrt (gaQInv (covQuad (conj F h)) v) * gaNorm (covQuad (conj F h)) * δ := by ring

/-- **(S), conjugation + centring.** `L(ξ̄(h) − Eξ̄(h)) ∈ A*_d(2τ, δ/2, ρ/2)` (any shift `a`;
centring is `a = -meanV (conj F h)`). -/
theorem AF_conj_add_const {τ δ ρ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ δ ρ σ F)
    (hδ : 0 < δ) (h : Vec d) (hh : enorm2 h * τ ≤ 1 / 4) (hd : d * (enorm2 h * τ) ≤ 1)
    (a : Vec d) :
    AF_Astar d (2 * τ) (δ / 2) (ρ / 2) (Real.sqrt (1 - enorm2 h * τ) * σ)
      ((conj F h).map (· + a)) :=
  AF_add_const (AF_conj hF hδ h hh hd) a

theorem AF_conj_centre {τ δ ρ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ δ ρ σ F)
    (hδ : 0 < δ) (h : Vec d) (hh : enorm2 h * τ ≤ 1 / 4) (hd : d * (enorm2 h * τ) ≤ 1) :
    AF_Astar d (2 * τ) (δ / 2) (ρ / 2) (Real.sqrt (1 - enorm2 h * τ) * σ)
      ((conj F h).map (· - meanV (conj F h))) := by
  have := AF_conj_add_const hF hδ h hh hd (-meanV (conj F h))
  simpa [sub_eq_add_neg] using this

/-- the 1996b constants: `A*(τ,4,4) → A*(2τ,2,2)` for the centred conjugate. -/
theorem AF_conj_centre_44 {τ σ : ℝ} {F : Measure (Vec d)} (hF : AF_Astar d τ 4 4 σ F)
    (h : Vec d) (hh : enorm2 h * τ ≤ 1 / 4) (hd : d * (enorm2 h * τ) ≤ 1) :
    AF_Astar d (2 * τ) 2 2 (Real.sqrt (1 - enorm2 h * τ) * σ)
      ((conj F h).map (· - meanV (conj F h))) := by
  have := AF_conj_centre hF (by norm_num) h hh hd
  norm_num at this ⊢
  exact this

/-! ## (S) for marginals -/

end Zaitsev.Z96
