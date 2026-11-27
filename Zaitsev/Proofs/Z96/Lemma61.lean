import Zaitsev.Proofs.Z96.Lemma41
import Zaitsev.Imported

/-!
# Zaitsev (1996b), WP-J: Lemma 6.1 (σ²I, `d+1` coordinates) — partial

Delivered here (all proved):
* `L61_density_exists`: a continuous density exists (`∃ p, IsContDensity F p`).
* `L61_hPrime`: the conjugacy parameter `hPrime τ F x'` satisfies its defining property, and it
  **is** the saddle point of Lemma 1.2 for `F'` (uniqueness via `Sd_unique`, G13), with
  `‖h'‖τ ≤ 1/2` and `σ‖h'‖ ≤ 2.4‖x'‖/σ`.
* `L61_y0`: (2.16) `|y₀| ≤ 2.88 τ ‖x'‖²/σ²`, via (1.9) with `u = e_{d+1}`.
* `L61_condDens_tilt`: representation (6.11): `condDensShift` computed from `p` equals the same
  ratio computed from the tilted density `p̄ = e^{⟨h,x⟩}p/Z`, `h = (h',0)`.
* `L61_lemma214_of_bounds`: `Imported.Lemma214` follows from the purely analytic part
  (2.17)–(2.19) (`L61_Bounds`), i.e. all other conjuncts are discharged.
Helper names are prefixed `L61_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false

namespace Zaitsev.Z96

variable {d : ℕ}

/-! ## Small helpers -/

theorem L61_region (τ : ℝ) (n : ℕ) : AF_region n τ 4 = LC_T2 n τ (1 / 4) := by
  ext t
  show 1 ≤ 4 * enorm2 t * τ * n ↔ 1 / 4 ≤ enorm2 t * τ * n
  have e : 4 * enorm2 t * τ * n = 4 * (enorm2 t * τ * n) := by ring
  rw [e]; constructor <;> intro h <;> linarith

theorem L61_enorm2_vec0 (x : Vec 0) : enorm2 x = 0 := by simp [enorm2]

theorem L61_enorm2_snoc (h' : Vec d) :
    enorm2 (Fin.snoc (α := fun _ => ℝ) h' 0) = enorm2 h' := by
  simp [enorm2, Fin.sum_univ_castSucc]

theorem L61_enorm2_le_sup (x : Vec d) : enorm2 x ≤ √(d : ℝ) * ‖x‖ := by
  have h : ∑ i, x i ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
  unfold enorm2
  calc √(∑ i, x i ^ 2) ≤ √((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = √(d : ℝ) * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]

theorem L61_sqrt_le_rpow (d : ℕ) : √(d : ℝ) ≤ ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  calc √(d : ℝ) ≤ √((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    _ = ((d : ℝ) + 1) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    _ ≤ ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem L61_margInit_meanZero {F : Measure (Vec (d + 1))} (hm : HasMeanZero F) :
    HasMeanZero (margInit F) := by
  intro i
  unfold margInit
  rw [integral_map FB_init_meas.aemeasurable (continuous_apply i).aestronglyMeasurable]
  exact hm (Fin.castSucc i)

/-- coordinates are integrable under `F̄(h)` for `‖h‖τ < 1`, hence the mean is linear. -/
theorem L61_int_dot_eq {τ : ℝ} {F : Measure (Vec d)} (hF : ClassA d τ F) (h : Vec d)
    (hh : enorm2 h * τ < 1) (u : Vec d) :
    ∫ y, dot u y ∂(conj F h) = dot u (meanV (conj F h)) := by
  obtain ⟨-, hP, φ, hL, -⟩ := hF
  have := hP
  have iF := ClassA_int_exp hL h hh
  have : IsProbabilityMeasure (conj F h) := isProbabilityMeasure_tilted iF
  have hcoord : ∀ i : Fin d, Integrable (fun y : Vec d => y i) (conj F h) := by
    intro i
    set X : Vec d → ℝ := fun y => y i with hX
    set V : Set ℝ := {s | enorm2 (h + s • (Pi.single i 1 : Vec d)) * τ < 1} with hVdef
    have hVo : IsOpen V := isOpen_lt ((ClassA_enorm2_cont.comp
      (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)
      continuous_const
    have h0V : (0 : ℝ) ∈ V := by simp [hVdef, hh]
    have hint : ∀ s ∈ V, Integrable (fun x => Real.exp (s * X x)) (conj F h) := by
      intro s hs
      rw [conj, integrable_tilted_iff iF]
      refine (ClassA_int_exp hL _ hs).congr (Eventually.of_forall fun x => ?_)
      simp only [hX, ClassA_dot_add_left, ClassA_dot_smul, Real.exp_add]
      simp [dot, Pi.single_apply, mul_comm]
    have hVint : (0 : ℝ) ∈ interior (integrableExpSet X (conj F h)) :=
      interior_mono (fun t ht => hint t ht) (hVo.interior_eq.symm ▸ h0V)
    exact integrable_of_mem_interior_integrableExpSet hVint
  unfold dot
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]; rfl
  · intro i _
    exact (hcoord i).const_mul (u i)

/-! ## Hypotheses of Lemma 2.14 in general-covariance form -/

theorem L61_hyp_astar {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) :
    AF_Astar (d + 1) τ 4 4 σ F ∧ ∀ v, covQuad F v = σ ^ 2 * enorm2 v ^ 2 := by
  obtain ⟨-, hS, -, -⟩ := hH
  obtain ⟨hAF, hcov⟩ := AF_classAstar_iff.mp hS
  exact ⟨hAF, AF_covQuad_scalar hAF.1 hcov⟩

theorem L61_hyp_marg {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) (hd : 1 ≤ d) :
    AF_Astar d τ 4 4 σ (margInit F) ∧ ∀ v, covQuad (margInit F) v = σ ^ 2 * enorm2 v ^ 2 := by
  obtain ⟨-, -, hS, -⟩ := hH
  obtain ⟨hAF, hcov⟩ := AF_classAstar_iff.mp (hS hd)
  exact ⟨hAF, AF_covQuad_scalar hAF.1 hcov⟩

/-- existence of a continuous density (`F̂ ∈ L¹` from `A*`). -/
theorem L61_density_of_astar {τ δ σ : ℝ} {n : ℕ} {F : Measure (Vec n)}
    (hF : AF_Astar n τ δ 4 σ F) (hn : 0 < n) (hτ : 0 < τ) :
    Integrable (charFunV F) ∧ IsContDensity F (FB_densV F) := by
  obtain ⟨hA, -, -, hb⟩ := hF
  have hP := hA.2.1
  obtain ⟨b1, -⟩ := hb 0 (by simp [enorm2]) 0
  rw [ClassA_conj_zero, L61_region] at b1
  have hi : Integrable (charFunV F) :=
    LC_integrable_of_tail hτ hn (L41_charFunV_cont F).aestronglyMeasurable
      (fun t _ => L41_norm_charFunV_le F t) (b1.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hi, FB_isContDensity F hi⟩

theorem L61_density_exists {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) :
    ∃ p, IsContDensity F p :=
  ⟨_, (L61_density_of_astar (L61_hyp_astar hH).1 (Nat.succ_pos d) hH.1).2⟩

theorem L61_enorm2_sq_pos {u : Vec d} (hu : u ≠ 0) : 0 < enorm2 u ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hc; push Not at hc; exact hu (funext hc)
  rw [enorm2, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  calc (0 : ℝ) < u i ^ 2 := by positivity
    _ ≤ ∑ j, u j ^ 2 :=
        Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-! ## The conjugacy parameter `h'(x')` (existence, uniqueness, bounds) -/

/-- `hPrime τ F x'` satisfies its defining property, is the unique solution on `‖h'‖τ < 1`
(hence equals the Lemma 1.2 saddle point), and `‖h'‖τ ≤ 1/2`, `σ‖h'‖ ≤ 2.4 ‖x'‖/σ`. -/
theorem L61_hPrime {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) (x' : Vec d)
    (hx : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2) :
    (enorm2 (hPrime τ F x') * τ < 1 ∧ meanV (conj (margInit F) (hPrime τ F x')) = x') ∧
    enorm2 (hPrime τ F x') * τ ≤ 1 / 2 ∧
    σ * enorm2 (hPrime τ F x') ≤ 12 / 5 * (enorm2 x' / σ) ∧
    (∀ g : Vec d, enorm2 g * τ < 1 → meanV (conj (margInit F) g) = x' → g = hPrime τ F x') := by
  have hσ : 0 < σ := (L61_hyp_astar hH).1.2.1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hspec := Classical.epsilon_spec
      (p := fun h' : Vec 0 => enorm2 h' * τ < 1 ∧ meanV (conj (margInit F) h') = x')
      ⟨0, by simp [L61_enorm2_vec0], funext fun i => Fin.elim0 i⟩
    refine ⟨hspec, ?_, ?_, fun g _ _ => Subsingleton.elim _ _⟩
    · rw [L61_enorm2_vec0]; norm_num
    · rw [L61_enorm2_vec0, L61_enorm2_vec0]; simp
  · obtain ⟨hAF, hq⟩ := L61_hyp_marg hH hd
    have hA := hAF.1
    have hlow := hAF.2.2.1
    have hm := L61_margInit_meanZero hH.2.2.2
    have hS : √(Sd_dualSq (margInit F) x') = enorm2 x' / σ := by
      show √(gaQInv (covQuad (margInit F)) x') = _
      rw [show covQuad (margInit F) = fun u => σ ^ 2 * enorm2 u ^ 2 from funext hq]
      exact AF_sqrt_qinv_scalar hσ x'
    have hx' : 24 / 5 * τ * √(Sd_dualSq (margInit F) x') ≤ σ := by
      rw [hS, show 24 / 5 * τ * (enorm2 x' / σ) = (24 / 5 * τ * enorm2 x') / σ by ring,
        div_le_iff₀ hσ]
      nlinarith
    obtain ⟨h, hmean, hhalf, hσh, hsq, -, -⟩ := lemma_1_2 hA hm hσ hlow x' hx'
    rw [hS] at hsq
    have hmeanV : meanV (conj (margInit F) h) = x' := by
      funext i
      have := hmean (Pi.single i 1)
      simpa [dot, Pi.single_apply, meanV] using this
    have hh1 : enorm2 h * τ < 1 := by linarith
    have hD : ∀ u, u ≠ 0 → 0 < covQuad (margInit F) u := fun u hu => by
      rw [hq]; exact mul_pos (by positivity) (L61_enorm2_sq_pos hu)
    have huniq : ∀ g : Vec d, enorm2 g * τ < 1 → meanV (conj (margInit F) g) = x' → g = h :=
      fun g hg hgm => Sd_unique hA hD hg hh1 (fun u => by
        rw [L61_int_dot_eq hA g hg u, L61_int_dot_eq hA h hh1 u, hgm, hmeanV])
    have hspec := Classical.epsilon_spec
      (p := fun h' : Vec d => enorm2 h' * τ < 1 ∧ meanV (conj (margInit F) h') = x')
      ⟨h, hh1, hmeanV⟩
    have hPh : hPrime τ F x' = h := huniq _ hspec.1 hspec.2
    refine ⟨hspec, ?_, ?_, ?_⟩
    · rw [hPh]; exact hhalf
    · rw [hPh]; exact hσh.trans hsq
    · intro g hg hgm; rw [hPh]; exact huniq g hg hgm

/-! ## (2.16): the bound on `y₀` -/

theorem L61_y0 {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) (x' : Vec d)
    (hx : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2) :
    |y0 τ F x'| ≤ 2.88 * τ * enorm2 x' ^ 2 / σ ^ 2 := by
  obtain ⟨⟨hsp, -⟩, -, hσh, -⟩ := L61_hPrime hH x' hx
  obtain ⟨hAF, hq⟩ := L61_hyp_astar hH
  have hσ : 0 < σ := hAF.2.1
  have hτ : 0 < τ := hH.1
  set h' := hPrime τ F x' with hh'
  set h : Vec (d + 1) := Fin.snoc (α := fun _ => ℝ) h' 0 with hhdef
  have hn : enorm2 h = enorm2 h' := L61_enorm2_snoc h'
  have hh : enorm2 h * τ < 1 := by rw [hn]; exact hsp
  set e : Vec (d + 1) := Pi.single (Fin.last d) 1 with he
  have H9 := lemma_1_1_9 hAF.1 hH.2.2.2 h hh e
  have hde : (fun x : Vec (d + 1) => dot e x) = fun x => x (Fin.last d) := by
    funext x; simp [dot, he, Pi.single_apply]
  have hy : ∫ x, dot e x ∂(conj F h) = y0 τ F x' := by
    rw [hde]; rfl
  have hbil : ClassC_covBil F h e = 0 := by
    unfold ClassC_covBil
    rw [hq, hq, GA_enorm2_sq, GA_enorm2_sq]
    have : dot (h + e) (h + e) = dot (h - e) (h - e) := by
      simp [dot, Fin.sum_univ_castSucc, hhdef, he, Pi.single_apply]
    rw [this]; ring
  have hQe : √(covQuad F e) = σ := by
    rw [hq, GA_enorm2_sq]
    have : dot e e = 1 := by simp [dot, he, Pi.single_apply]
    rw [this, mul_one, Real.sqrt_sq hσ.le]
  have hQh : √(covQuad F h) = σ * enorm2 h' := by
    rw [hq, hn, show σ ^ 2 * enorm2 h' ^ 2 = (σ * enorm2 h') ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hσ.le (ClassA_enorm2_nonneg _))]
  rw [hy, hbil, sub_zero, hQe, hQh, hn] at H9
  have hs0 : 0 ≤ σ * enorm2 h' := mul_nonneg hσ.le (ClassA_enorm2_nonneg _)
  have hsq := pow_le_pow_left₀ hs0 hσh 2
  calc |y0 τ F x'| ≤ enorm2 h' * τ / 2 * σ * (σ * enorm2 h') := H9
    _ = τ / 2 * (σ * enorm2 h') ^ 2 := by ring
    _ ≤ τ / 2 * (12 / 5 * (enorm2 x' / σ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2.88 * τ * enorm2 x' ^ 2 / σ ^ 2 := by
        field_simp; norm_num; ring

/-! ## (6.11): representation of `v` through the tilted density -/

/-- for `h = (h', 0)`, the conditional density ratio computed from `p` equals the one computed
from the tilted density `p̄(x) = e^{⟨h,x⟩} p(x) / Z` (pointwise, for every `x'`, `u`). -/
theorem L61_ratio_tilt {F : Measure (Vec (d + 1))} (p : Vec (d + 1) → ℝ) (h' : Vec d)
    (x' : Vec d) (u : ℝ) (hZ : 0 < ∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) y) ∂F) :
    p (Fin.snoc (α := fun _ => ℝ) x' u) / margDens p x' =
      (fun x => Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) x) * p x /
          ∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) y) ∂F) (Fin.snoc x' u) /
        margDens (fun x => Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) x) * p x /
          ∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) y) ∂F) x' := by
  set Z := ∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) y) ∂F
  have hdot : ∀ w : ℝ, dot (Fin.snoc (α := fun _ => ℝ) h' 0)
      (Fin.snoc (α := fun _ => ℝ) x' w) = dot h' x' := fun w => by
    rw [FB_dot_snoc]; simp [Fin.init_snoc]
  have hm : margDens (fun x => Real.exp (dot (Fin.snoc (α := fun _ => ℝ) h' 0) x) * p x / Z) x' =
      (Real.exp (dot h' x') / Z) * margDens p x' := by
    unfold margDens
    simp_rw [hdot]
    rw [← integral_const_mul]
    congr 1; funext w; ring
  rw [hm]
  simp only [hdot]
  have hc : Real.exp (dot h' x') / Z ≠ 0 := (div_pos (Real.exp_pos _) hZ).ne'
  rw [show Real.exp (dot h' x') * p (Fin.snoc x' u) / Z =
    (Real.exp (dot h' x') / Z) * p (Fin.snoc x' u) by ring, mul_div_mul_left _ _ hc]

/-- (6.11) for `condDensShift`: with `h = (h'(x'), 0)` and `p̄ = e^{⟨h,·⟩} p / Z` the continuous
density of `F̄(h)` (`FB_conj_density`), `v(w) = p̄(x', w + y₀) / ∫ p̄(x', s) ds`. -/
theorem L61_condDens_tilt {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    (p : Vec (d + 1) → ℝ) (x' : Vec d) (hx : 24 / 5 * τ * enorm2 x' ≤ σ ^ 2) (w : ℝ) :
    condDensShift τ F p x' w =
      (fun x => Real.exp (dot (Fin.snoc (α := fun _ => ℝ) (hPrime τ F x') 0) x) * p x /
          ∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) (hPrime τ F x') 0) y) ∂F)
          (Fin.snoc x' (w + y0 τ F x')) /
        margDens (fun x => Real.exp (dot (Fin.snoc (α := fun _ => ℝ) (hPrime τ F x') 0) x) *
          p x / ∫ y, Real.exp (dot (Fin.snoc (α := fun _ => ℝ) (hPrime τ F x') 0) y) ∂F) x' := by
  obtain ⟨⟨hsp, -⟩, -⟩ := L61_hPrime hH x' hx
  obtain ⟨hAF, -⟩ := L61_hyp_astar hH
  obtain ⟨-, hP, φ, hL, -⟩ := hAF.1
  have := hP
  have hh : enorm2 (Fin.snoc (α := fun _ => ℝ) (hPrime τ F x') 0) * τ < 1 := by
    rw [L61_enorm2_snoc]; exact hsp
  have hZ := integral_exp_pos (ClassA_int_exp hL _ hh)
  exact L61_ratio_tilt p _ x' _ hZ

/-! ## Glue to `Imported.Lemma214` -/

/-- the analytic conclusions (2.17)–(2.19) of Lemma 2.14 at one point `x'`. -/
def L61_Bounds (c₃ c₄ c₅ c₆ : ℝ) (d : ℕ) (τ σ : ℝ) (F : Measure (Vec (d + 1)))
    (p : Vec (d + 1) → ℝ) (x' : Vec d) : Prop :=
  (∀ w : ℝ, |w| ≤ c₃ * σ ^ 2 / (((d : ℝ) + 1) * τ) →
    (0 < condDensShift τ F p x' w ∧
      |Real.log (condDensShift τ F p x' w / phiS σ w)| ≤
        c₄ * (τ / σ) * (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) +
          ((d : ℝ) + 1) * (enorm2 x' / σ) * (1 + w ^ 2 / σ ^ 2) + |w| ^ 3 / σ ^ 3)) ∧
    (1 / (2 * Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / σ ^ 2)) ≤
        condDensShift τ F p x' w ∧
      condDensShift τ F p x' w ≤
        2 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(w ^ 2 / (4 * σ ^ 2))))) ∧
  (∀ w : ℝ, condDensShift τ F p x' w ≤
    c₅ / σ * Real.exp (-(min (w ^ 2 / (4 * σ ^ 2)) (c₆ * |w| / (((d : ℝ) + 1) * τ)))))

/-- the part of Lemma 2.14 not yet formalised: the bounds (2.17)–(2.19). -/
def L61_Analytic : Prop :=
  ∃ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < c₆ ∧
  ∀ (d : ℕ) (τ σ : ℝ) (F : Measure (Vec (d + 1))),
    Hyp214 d τ σ F →
    τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ c₁ * σ →
    ∀ p, IsContDensity F p →
    ∀ x' : Vec d, ‖x'‖ ≤ c₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      L61_Bounds c₃ c₄ c₅ c₆ d τ σ F p x'

/-- sup-norm smallness of `x'` gives the Euclidean smallness used by `L61_hPrime`. -/
theorem L61_small {τ σ c : ℝ} (hτ : 0 < τ) (hc : c ≤ 1 / 5) (x' : Vec d)
    (hx : ‖x'‖ ≤ c * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    24 / 5 * τ * enorm2 x' ≤ σ ^ 2 := by
  set R := ((d : ℝ) + 1) ^ ((3 : ℝ) / 2)
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have h1 : enorm2 x' ≤ R * ‖x'‖ :=
    (L61_enorm2_le_sup x').trans (mul_le_mul_of_nonneg_right (L61_sqrt_le_rpow d) (norm_nonneg _))
  rw [le_div_iff₀ (by positivity)] at hx
  have h2 : τ * enorm2 x' ≤ c * σ ^ 2 := by nlinarith
  nlinarith [sq_nonneg σ]

/-- **Glue (G)**: all conjuncts of `Imported.Lemma214` except (2.17)–(2.19) are proved here
(existence of a continuous density, existence/uniqueness of `h'`, and (2.16)). -/
theorem L61_lemma214_of_analytic (hA : L61_Analytic) : Imported.Lemma214 := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, h1, h2, h3, h4, h5, h6, hB⟩ := hA
  refine ⟨c₁, min c₂ (1 / 5), c₃, c₄, c₅, c₆, h1, lt_min h2 (by norm_num), h3, h4, h5, h6, ?_⟩
  intro d τ σ F hH hsm
  refine ⟨L61_density_exists hH, fun p hp x' hx' => ?_⟩
  have hτ := hH.1
  have hR : 0 < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hx2 : ‖x'‖ ≤ c₂ * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) :=
    hx'.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg σ)) (by positivity))
  have hx5 := L61_small hτ (min_le_right c₂ (1 / 5)) x' hx'
  obtain ⟨hsp, -⟩ := L61_hPrime hH x' hx5
  exact ⟨hsp, L61_y0 hH x' hx5, hB d τ σ F hH hsm p hp x' hx2⟩

end Zaitsev.Z96
