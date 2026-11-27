import Zaitsev.Proofs.Z96.Lemma61b
import Zaitsev.Proofs.Z96.Lemma71

/-!
# Zaitsev (1996b), WP-K2: Lemma 7.1 = ESAIM Lemma 2.15, analytic part (2.23), (2.24)

Proves `L71b_analytic : L71_Analytic` and hence `lemma215 : Imported.Lemma215`.
Route (see `Lemma71b_notes.md`):
* `v_k(w) = p̄_k(x_k, w + y_k) / margDens p̄_k x_k` (`L61_condDens_tilt`);
* numerator: `p̄_k(x_k, w+y_k) = p*_k(w e)` with `p*_k` the density of the centred tilted law
  `ξ*_k`; Lemma 5.1(10) in dimension `d+1` on the pair `L71_pair_star`;
* denominator (G11, `L61b_marg_ok`): `margDens p̄_k` is the continuous density of
  `F̄'_k(h'_k)`; Lemma 5.1(10) in dimension `d` on the centred marginal pair at `0`;
* (2.24): `p*_k = FB_densV ξ*_k` is differentiable along `e` (I1), and Lemma 4.1(3).
Helper names are prefixed `L71b_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Zaitsev.Proved

noncomputable section

set_option linter.unusedSectionVars false

namespace Zaitsev.Z96

variable {d n : ℕ}

/-! ## General helpers -/

/-- `A*` is monotone in the Rayleigh bound `σ`. -/
theorem L71b_astar_mono {τ δ ρ σ σ' : ℝ} {F : Measure (Vec n)} (hF : AF_Astar n τ δ ρ σ F)
    (hσ' : 0 < σ') (hle : σ' ≤ σ) : AF_Astar n τ δ ρ σ' F := by
  obtain ⟨hA, hσ, hlow, hb⟩ := hF
  refine ⟨hA, hσ', fun v => le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hσ'.le hle 2) (sq_nonneg _)) (hlow v), fun h hh v => ?_⟩
  obtain ⟨b1, b2⟩ := hb h hh v
  refine ⟨b1.trans (ENNReal.ofReal_le_ofReal ?_), b2⟩
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hσ'.le hle 2))
    (GA_gaNorm_nonneg _)) (by positivity)

/-- (P) for a pair with common covariance `σ²I`, in any dimension. -/
theorem L71b_pair_gen {τ σ : ℝ} {G₁ G₂ : Measure (Vec n)} (hP : PairR n τ 0 G₁ G₂)
    (hσ : 0 < σ) (hq₁ : ∀ v, covQuad G₁ v = σ ^ 2 * enorm2 v ^ 2)
    (hq₂ : ∀ v, covQuad G₂ v = σ ^ 2 * enorm2 v ^ 2) (h₁ h₂ : Vec n)
    (hh₁ : enorm2 h₁ * τ < 1 / 2) (hh₂ : enorm2 h₂ * τ < 1 / 2) :
    PairR n (2 * τ)
      (2 * (max (enorm2 h₁ * τ) (enorm2 h₂ * τ) + √(2 * τ * enorm2 (h₁ - h₂))))
      (conj G₁ h₁) (conj G₂ h₂) := by
  have hτ := hP.1.1
  have hQ : √(covQuad G₁ (h₁ - h₂) + covQuad G₂ (h₁ - h₂)) = √2 * (σ * enorm2 (h₁ - h₂)) := by
    rw [hq₁, hq₂, show σ ^ 2 * enorm2 (h₁ - h₂) ^ 2 + σ ^ 2 * enorm2 (h₁ - h₂) ^ 2 =
      2 * (σ * enorm2 (h₁ - h₂)) ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (mul_nonneg hσ.le (ClassA_enorm2_nonneg _))]
  have hD0 : 0 ≤ σ * enorm2 (h₁ - h₂) := mul_nonneg hσ.le (ClassA_enorm2_nonneg _)
  have hs2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hD : σ * enorm2 (h₁ - h₂) ≤ √(covQuad G₁ (h₁ - h₂) + covQuad G₂ (h₁ - h₂)) := by
    rw [hQ]; nlinarith
  have key := L14_P_sigma hP le_rfl h₁ h₂ hh₁ hh₂ hσ hD
  rw [hQ, zero_add] at key
  have hm0 : 0 ≤ max (enorm2 h₁ * τ) (enorm2 h₂ * τ) :=
    le_max_of_le_left (mul_nonneg (ClassA_enorm2_nonneg _) hτ)
  refine L14_pairR_mono_eps key (by positivity) ?_
  have h2 : τ / σ * (√2 * (σ * enorm2 (h₁ - h₂))) ≤ 2 * τ * enorm2 (h₁ - h₂) := by
    have e : τ / σ * (√2 * (σ * enorm2 (h₁ - h₂))) = √2 * (τ * enorm2 (h₁ - h₂)) := by
      field_simp
    rw [e]
    have hs : √2 ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have := mul_nonneg hτ (ClassA_enorm2_nonneg (h₁ - h₂))
    nlinarith
  have := Real.sqrt_le_sqrt h2
  linarith

/-- the `ε` of the tilted pairs: `ε² ≤ 208 (τ/σ)² (Γ² + σΛ/τ)` and `4000 ε √N ≤ 1`. -/
theorem L71b_eps {τ σ Γ Λ e₁ e₂ eΔ N : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hN : 1 ≤ N)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (heΔ : 0 ≤ eΔ)
    (hb₁ : σ * e₁ ≤ 12 / 5 * Γ) (hb₂ : σ * e₂ ≤ 12 / 5 * Γ)
    (hD : σ * eΔ ≤ Λ + 10 * Γ * (τ / σ * Γ))
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 2 * Γ) (hc : N * (τ * Γ) ≤ σ / 10 ^ 10) :
    0 ≤ 2 * (max (e₁ * τ) (e₂ * τ) + √(2 * τ * eΔ)) ∧
    (2 * (max (e₁ * τ) (e₂ * τ) + √(2 * τ * eΔ))) ^ 2 ≤
      208 * (τ / σ) ^ 2 * (Γ ^ 2 + σ / τ * Λ) ∧
    4000 * (2 * (max (e₁ * τ) (e₂ * τ) + √(2 * τ * eΔ)) * √N) ≤ 1 := by
  set T := τ / σ with hT
  have hT0 : 0 < T := div_pos hτ hσ
  have hΓ0 : 0 ≤ Γ := by nlinarith [mul_nonneg hσ.le he₁]
  set g := T * Γ with hg
  have hg0 : 0 ≤ g := mul_nonneg hT0.le hΓ0
  have hNg : N * g ≤ 1 / 10 ^ 10 := by
    have e : N * g = N * (τ * Γ) / σ := by rw [hg, hT]; ring
    rw [e, div_le_iff₀ hσ]; rw [le_div_iff₀ (by norm_num)] at hc; linarith
  set M := max (e₁ * τ) (e₂ * τ) with hM
  have hek : ∀ e : ℝ, σ * e ≤ 12 / 5 * Γ → e * τ ≤ 12 / 5 * g := fun e he => by
    have : e * τ = σ * e * T := by rw [hT]; field_simp
    rw [this, hg]; nlinarith
  have hM1 : M ≤ 12 / 5 * g := max_le (hek e₁ hb₁) (hek e₂ hb₂)
  have hM0 : 0 ≤ M := le_max_of_le_left (mul_nonneg he₁ hτ.le)
  set S := 2 * τ * eΔ with hS
  have hS0 : 0 ≤ S := by positivity
  have hS1 : S ≤ 2 * (T * Λ) + 20 * g ^ 2 := by
    have : S = 2 * T * (σ * eΔ) := by rw [hS, hT]; field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * T)
    have e : 2 * T * (Λ + 10 * Γ * (τ / σ * Γ)) = 2 * (T * Λ) + 20 * g ^ 2 := by
      rw [hg, ← hT]; ring
    linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0
  have hs0 := Real.sqrt_nonneg S
  have hE2 : (2 * (M + √S)) ^ 2 ≤ 8 * (M ^ 2 + S) := by nlinarith [sq_nonneg (M - √S)]
  have hM2 : M ^ 2 ≤ (12 / 5 * g) ^ 2 := pow_le_pow_left₀ hM0 hM1 2
  have hid : 208 * T ^ 2 * (Γ ^ 2 + σ / τ * Λ) = 208 * g ^ 2 + 208 * (T * Λ) := by
    rw [hg, hT]; field_simp
  have hTΛ : 0 ≤ T * Λ := mul_nonneg hT0.le hΛ0
  have hA : (2 * (M + √S)) ^ 2 ≤ 208 * T ^ 2 * (Γ ^ 2 + σ / τ * Λ) := by
    rw [hid]; nlinarith
  refine ⟨by positivity, hA, ?_⟩
  -- smallness
  have hTΛN : N * (T * Λ) ≤ 2 / 10 ^ 10 := by
    have : T * Λ ≤ 2 * g := by rw [hg]; nlinarith
    nlinarith
  have hg2N : N * g ^ 2 ≤ 1 / 10 ^ 20 := by
    have h1 : g ≤ 1 / 10 ^ 10 := by nlinarith
    have : N * g ^ 2 = (N * g) * g := by ring
    rw [this]
    calc (N * g) * g ≤ (1 / 10 ^ 10) * (1 / 10 ^ 10) :=
          mul_le_mul hNg h1 hg0 (by norm_num)
      _ = 1 / 10 ^ 20 := by norm_num
  set E := 2 * (M + √S) with hE
  have hE0 : 0 ≤ E := by positivity
  have hsN := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ N)
  have hsN0 := Real.sqrt_nonneg N
  have hX : (E * √N) ^ 2 ≤ 1 / 16000000 := by
    have e : (E * √N) ^ 2 = E ^ 2 * N := by rw [mul_pow, hsN]
    rw [e]
    have := mul_le_mul_of_nonneg_right (hA.trans_eq hid) (by linarith : (0 : ℝ) ≤ N)
    have ex : (208 * g ^ 2 + 208 * (T * Λ)) * N = 208 * (N * g ^ 2) + 208 * (N * (T * Λ)) := by
      ring
    rw [ex] at this
    have : (208 : ℝ) * (1 / 10 ^ 20) + 208 * (2 / 10 ^ 10) ≤ 1 / 16000000 := by norm_num
    linarith
  have hEN : 0 ≤ E * √N := mul_nonneg hE0 hsN0
  have : E * √N ≤ 1 / 4000 := by
    by_contra hc; push_neg at hc
    have h2 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1 / 4000) hc
    rw [sq] at hX
    linarith
  linarith

/-! ## One law: the centred tilted law `ξ* = F̄(h) − E F̄(h)` -/

/-- the centred tilted law `ξ* = F̄(h) − E F̄(h)`, `h = (h'(x), 0)`. -/
def L71b_star (τ : ℝ) (F : Measure (Vec (d + 1))) (x : Vec d) : Measure (Vec (d + 1)) :=
  (conj F (L61b_h τ F x)).map (· - meanV (conj F (L61b_h τ F x)))

/-- its density `p*(z) = p̄(z + E F̄(h))`. -/
def L71b_ps (τ : ℝ) (F : Measure (Vec (d + 1))) (p : Vec (d + 1) → ℝ) (x : Vec d) :
    Vec (d + 1) → ℝ :=
  fun z => L61b_pb F p (L61b_h τ F x) (z + meanV (conj F (L61b_h τ F x)))

theorem L71b_law {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x ≤ σ ^ 2)
    (hεn : ((d : ℝ) + 1) * (enorm2 (hPrime τ F x) * τ) ≤ 1 / 1000) :
    AF_Astar (d + 1) (2 * τ) 2 2 (9 / 10 * σ) (L71b_star τ F x) ∧
    HasMeanZero (L71b_star τ F x) ∧
    IsContDensity (L71b_star τ F x) (L71b_ps τ F p x) ∧
    (∀ w : ℝ, L61b_pb F p (L61b_h τ F x) (Fin.snoc (α := fun _ => ℝ) x (w + y0 τ F x)) =
      L71b_ps τ F p x (w • Pi.single (Fin.last d) 1)) ∧
    (∀ w : ℝ, gaQInv (covQuad (L71b_star τ F x)) (w • Pi.single (Fin.last d) 1) =
      w ^ 2 * gaQInv (covQuad (L71b_star τ F x)) (Pi.single (Fin.last d) 1)) ∧
    998 / 1000 * (σ ^ 2)⁻¹ ≤ gaQInv (covQuad (L71b_star τ F x)) (Pi.single (Fin.last d) 1) ∧
    gaQInv (covQuad (L71b_star τ F x)) (Pi.single (Fin.last d) 1) ≤ 1000 / 999 * (σ ^ 2)⁻¹ := by
  obtain ⟨hAF, hq⟩ := L61_hyp_astar hH
  have hτ := hH.1
  have hσ := hAF.2.1
  set h' := hPrime τ F x with hh'
  set h : Vec (d + 1) := L61b_h τ F x with hhdef
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hε : enorm2 h * τ = enorm2 h' * τ := by rw [hhdef, L61b_h, L61_enorm2_snoc]
  have hε0 : 0 ≤ enorm2 h' * τ := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hεs : enorm2 h' * τ ≤ 1 / 1000 := by nlinarith
  have hcast := L61b_cast d
  have hC := AF_conj_centre_44 hAF h (by linarith) (by rw [hcast, hε]; nlinarith)
  set Fb := conj F h with hFb
  set a := meanV Fb with ha
  have hAb := ClassA_conj_mem hAF.1 h (by linarith)
  have e : (fun z : Vec (d + 1) => z - a) = fun z => z + -a := funext fun z => sub_eq_add_neg z a
  have hstar : L71b_star τ F x = Fb.map (· + -a) := by
    show Fb.map (fun z => z - a) = _
    rw [e]
  have hσh9 : 9 / 10 * σ ≤ √(1 - enorm2 h * τ) * σ := by
    have : 9 / 10 ≤ √(1 - enorm2 h * τ) := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  have hC' : AF_Astar (d + 1) (2 * τ) 2 2 (9 / 10 * σ) (Fb.map (· + -a)) := by
    rw [← hstar]; exact L71b_astar_mono hC (by positivity) hσh9
  have hQ : covQuad (Fb.map (· + -a)) = covQuad Fb := funext (LC_covQuad_add_const hAb (-a))
  have hPD := AF_isPDQuad hC'
  have hab : |gaQInv (covQuad Fb) (Pi.single (Fin.last d) 1) - (σ ^ 2)⁻¹| ≤
      2 * (enorm2 h' * τ) * (σ ^ 2)⁻¹ := (L61b_gauss hH h' hεn).2.1
  have hup : gaQInv (covQuad Fb) (Pi.single (Fin.last d) 1) ≤ 1000 / 999 * (σ ^ 2)⁻¹ :=
    (L61b_gauss hH h' hεn).2.2.1
  rw [hstar]
  refine ⟨hC', ?_, ?_, ?_, fun w => L61b_qinv_smul hPD w _, ?_, ?_⟩
  · rw [ha]; exact LC_centre_meanZero hAb
  · have h3 := L61b_dens_add (FB_conj_density hp h) (-a)
    convert h3 using 1
    funext z
    simp only [L71b_ps, L61b_pb, sub_neg_eq_add]
    rfl
  · intro w
    show _ = L61b_pb F p h (w • Pi.single (Fin.last d) 1 + a)
    congr 1
    rw [ha, hFb, hhdef, L61b_mean hH x hx5]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.castSucc_ne_last]
  · rw [hQ]
    have hs : 0 < (σ ^ 2)⁻¹ := by positivity
    have := (abs_le.mp hab).1
    nlinarith
  · rw [hQ]; exact hup

/-! ## One law: the centred marginal (d ≥ 1) and the case d = 0 -/

theorem L71b_mlaw {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F) (hd : 1 ≤ d)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x ≤ σ ^ 2)
    (hεn : ((d : ℝ) + 1) * (enorm2 (hPrime τ F x) * τ) ≤ 1 / 1000)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000) :
    AF_Astar d (2 * τ) 2 2 (9 / 10 * σ) ((conj (margInit F) (hPrime τ F x)).map (· - x)) ∧
    HasMeanZero ((conj (margInit F) (hPrime τ F x)).map (· - x)) ∧
    IsContDensity ((conj (margInit F) (hPrime τ F x)).map (· - x))
      (fun y => margDens (L61b_pb F p (L61b_h τ F x)) (y + x)) ∧
    gaQInv (covQuad ((conj (margInit F) (hPrime τ F x)).map (· - x))) 0 = 0 := by
  obtain ⟨hAm, -⟩ := L61_hyp_marg hH hd
  have hτ := hH.1
  have hσ := hAm.2.1
  obtain ⟨⟨-, hmean⟩, -⟩ := L61_hPrime hH x hx5
  have hε0 : 0 ≤ enorm2 (hPrime τ F x) * τ := mul_nonneg (ClassA_enorm2_nonneg _) hτ.le
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hεs : enorm2 (hPrime τ F x) * τ ≤ 1 / 1000 := by nlinarith
  have hC := AF_conj_centre_44 hAm (hPrime τ F x) (by linarith)
    (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  rw [hmean] at hC
  have hσh9 : 9 / 10 * σ ≤ √(1 - enorm2 (hPrime τ F x) * τ) * σ := by
    have : 9 / 10 ≤ √(1 - enorm2 (hPrime τ F x) * τ) := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  have hC' := L71b_astar_mono hC (by positivity) hσh9
  have hAb := ClassA_conj_mem hAm.1 (hPrime τ F x) (by linarith)
  have e : (fun z : Vec d => z - x) = fun z => z + -x := funext fun z => sub_eq_add_neg z x
  refine ⟨hC', ?_, ?_, L41_qinv_zero (AF_isPDQuad hC')⟩
  · rw [e]; have := LC_centre_meanZero hAb; rwa [hmean] at this
  · have h3 := L61b_dens_add (L61b_marg_ok hH hp (hPrime τ F x) hεn hsm) (-x)
    rw [e]
    convert h3 using 1
    funext y
    simp only [sub_neg_eq_add]
    rfl

theorem L71b_m0 {τ σ : ℝ} {F : Measure (Vec (0 + 1))} (hH : Hyp214 0 τ σ F)
    {p : Vec (0 + 1) → ℝ} (hp : IsContDensity F p) (x : Vec 0)
    (hεn : (((0 : ℕ) : ℝ) + 1) * (enorm2 (hPrime τ F x) * τ) ≤ 1 / 1000)
    (hsm : τ * (((0 : ℕ) : ℝ) + 1) * √(((0 : ℕ) : ℝ) + 1) ≤ σ / 1000) :
    margDens (L61b_pb F p (L61b_h τ F x)) x = 1 := by
  obtain ⟨hAF, -⟩ := L61_hyp_astar hH
  have hP := hAF.1.2.1
  have hmP : IsProbabilityMeasure (margInit F) :=
    (Measure.isProbabilityMeasure_map_iff FB_init_meas.aemeasurable).mpr hP
  have hcP : IsProbabilityMeasure (conj (margInit F) (hPrime τ F x)) := by
    unfold conj
    refine isProbabilityMeasure_tilted ?_
    have e : (fun y : Vec 0 => Real.exp (dot (hPrime τ F x) y)) = fun _ => 1 := by
      funext y; simp [dot]
    rw [e]; exact integrable_const _
  exact L61b_dens0 (L61b_marg_ok hH hp (hPrime τ F x) hεn hsm) x

theorem L71b_region (τ : ℝ) (n : ℕ) : AF_region n τ 2 = LC_T2 n τ (1 / 2) := by
  ext t
  show 1 ≤ 2 * enorm2 t * τ * n ↔ 1 / 2 ≤ enorm2 t * τ * n
  have e : 2 * enorm2 t * τ * n = 2 * (enorm2 t * τ * n) := by ring
  rw [e]; constructor <;> intro h <;> linarith

/-- `F̂ ∈ L¹` and `⟨t,v⟩F̂ ∈ L¹` from `A*(τ,δ,2)`. -/
theorem L71b_integrable {τ δ σ : ℝ} {μ : Measure (Vec n)} (hA : AF_Astar n τ δ 2 σ μ)
    (hn : 0 < n) (hτ : 0 < τ) (v : Vec n) :
    Integrable (charFunV μ) ∧ Integrable (fun t => (dot t v : ℂ) * charFunV μ t) := by
  obtain ⟨hA', -, -, hb⟩ := hA
  have := hA'.2.1
  obtain ⟨b1, b2⟩ := hb 0 (by simp [enorm2]) v
  rw [ClassA_conj_zero, L71b_region] at b1 b2
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨LC_integrable_of_tail hτ hn (L41_charFunV_cont μ).aestronglyMeasurable
      (fun t _ => L41_norm_charFunV_le μ t) (b1.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  have hdotc : Continuous fun t : Vec n => dot t v := by unfold dot; fun_prop
  refine LC_integrable_of_tail (M := enorm2 v * ((1 / 2) / (τ * n))) hτ hn
    ((Complex.continuous_ofReal.comp hdotc).mul (L41_charFunV_cont μ)).aestronglyMeasurable
    (fun t ht => ?_) (b2.trans_lt ENNReal.ofReal_lt_top)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := L41_abs_dot_le t v
  have h2 := L41_norm_charFunV_le μ t
  have h3 : enorm2 t ≤ (1 / 2) / (τ * n) := by
    rw [le_div_iff₀ (by positivity)]
    have : enorm2 t * (τ * n) = enorm2 t * τ * n := by ring
    linarith
  have hv0 := ClassA_enorm2_nonneg v
  calc |dot t v| * ‖charFunV μ t‖ ≤ (enorm2 t * enorm2 v) * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (ClassA_enorm2_nonneg t) hv0)
    _ ≤ enorm2 v * ((1 / 2) / (τ * n)) := by nlinarith

/-! ## The denominator (18): Lemma 5.1(10) in dimension `d` at `0` -/

theorem L71b_den {τ σ E : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hH : Hyp215 d τ σ F₁ F₂)
    {p₁ p₂ : Vec (d + 1) → ℝ} (hp₁ : IsContDensity F₁ p₁) (hp₂ : IsContDensity F₂ p₂)
    (x₁ x₂ : Vec d)
    (hx5₁ : 24 / 5 * τ * enorm2 x₁ ≤ σ ^ 2) (hx5₂ : 24 / 5 * τ * enorm2 x₂ ≤ σ ^ 2)
    (hεn₁ : ((d : ℝ) + 1) * (enorm2 (hPrime τ F₁ x₁) * τ) ≤ 1 / 1000)
    (hεn₂ : ((d : ℝ) + 1) * (enorm2 (hPrime τ F₂ x₂) * τ) ≤ 1 / 1000)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000)
    (hE : E = 2 * (max (enorm2 (hPrime τ F₁ x₁) * τ) (enorm2 (hPrime τ F₂ x₂) * τ) +
      √(2 * τ * enorm2 (hPrime τ F₁ x₁ - hPrime τ F₂ x₂))))
    (hE0 : 0 ≤ E) (hE7 : 4000 * (E * √((d : ℝ) + 1)) ≤ 1) :
    0 < margDens (L61b_pb F₁ p₁ (L61b_h τ F₁ x₁)) x₁ ∧
    0 < margDens (L61b_pb F₂ p₂ (L61b_h τ F₂ x₂)) x₂ ∧
    |Real.log (margDens (L61b_pb F₁ p₁ (L61b_h τ F₁ x₁)) x₁) -
      Real.log (margDens (L61b_pb F₂ p₂ (L61b_h τ F₂ x₂)) x₂)| ≤
      13000000 * (E * √((d : ℝ) + 1) + 20 / 9 * (τ / σ) * ((d : ℝ) + 1)) ^ 2 := by
  have hτ := hH.2.1.1
  have hσ := (L61_hyp_astar hH.2.1).1.2.1
  have hR : 0 ≤ 13000000 * (E * √((d : ℝ) + 1) + 20 / 9 * (τ / σ) * ((d : ℝ) + 1)) ^ 2 := by
    positivity
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [L71b_m0 hH.2.1 hp₁ x₁ hεn₁ hsm, L71b_m0 hH.2.2 hp₂ x₂ hεn₂ hsm]
    refine ⟨one_pos, one_pos, ?_⟩
    rw [Real.log_one, sub_self, abs_zero]; exact hR
  · obtain ⟨hP, hH₁, hH₂⟩ := hH
    have hq₁ := L71_marg_cov hH₁
    have hq₂ := L71_marg_cov hH₂
    have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have hh₁ : enorm2 (hPrime τ F₁ x₁) * τ < 1 / 2 := by
      nlinarith [mul_nonneg (ClassA_enorm2_nonneg (hPrime τ F₁ x₁)) hτ.le]
    have hh₂ : enorm2 (hPrime τ F₂ x₂) * τ < 1 / 2 := by
      nlinarith [mul_nonneg (ClassA_enorm2_nonneg (hPrime τ F₂ x₂)) hτ.le]
    have hPair := L71_pairR_centre (L71b_pair_gen (L71_marg_pairR hP) hσ hq₁ hq₂ _ _ hh₁ hh₂)
      x₁ x₂
    rw [← hE] at hPair
    obtain ⟨A₁, m₁, D₁, z₁⟩ := L71b_mlaw hH₁ hd hp₁ x₁ hx5₁ hεn₁ hsm
    obtain ⟨A₂, m₂, D₂, z₂⟩ := L71b_mlaw hH₂ hd hp₂ x₂ hx5₂ hεn₂ hsm
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsd : √(d : ℝ) ≤ √((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hE7' : 4000 * (E * √(d : ℝ)) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hsd hE0]
    have hdsd := L61b_dsd hτ.le d
    have hsmall : 400 * (2 * τ * d * √(d : ℝ)) ≤ 9 / 10 * σ := by nlinarith
    have hx0 : ∀ Q : Vec d → ℝ, gaQInv Q 0 = 0 →
        4000 * (d : ℝ) * (2 * τ * √(gaQInv Q 0)) ≤ 9 / 10 * σ := fun Q hQ => by
      rw [hQ, Real.sqrt_zero]; simp; positivity
    obtain ⟨pos₁, pos₂, hb⟩ := L51_lemma_5_1_10 hPair A₁ A₂ m₁ m₂ hd (by positivity) hE0 hE7'
      hsmall 0 (hx0 _ z₁) (hx0 _ z₂) D₁ D₂
    simp only [zero_add] at pos₁ pos₂ hb
    rw [z₁, z₂, Real.sqrt_zero, min_self] at hb
    refine ⟨pos₁, pos₂, hb.trans ?_⟩
    have e2 : 2 * τ / (9 / 10 * σ) = 20 / 9 * (τ / σ) := by field_simp; ring
    have e0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [e2, e0, add_zero, add_zero]
    have hT : 0 ≤ τ / σ := by positivity
    have hX0 : 0 ≤ E * √(d : ℝ) + 20 / 9 * (τ / σ) * d :=
      add_nonneg (mul_nonneg hE0 (Real.sqrt_nonneg _)) (by positivity)
    have hXY : E * √(d : ℝ) + 20 / 9 * (τ / σ) * d ≤
        E * √((d : ℝ) + 1) + 20 / 9 * (τ / σ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left hsd hE0
      nlinarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hXY 2) (by norm_num)

/-! ## The numerator (26)–(34): Lemma 5.1(10) in dimension `d+1` at `w e` -/

theorem L71b_sqk {κ σ w : ℝ} (hσ : 0 < σ) (hk0 : 0 ≤ κ) (hk : κ ≤ 1000 / 999 * (σ ^ 2)⁻¹) :
    √(w ^ 2 * κ) ≤ 11 / 10 * (|w| / σ) := by
  have h1 : w ^ 2 * κ ≤ (11 / 10 * (|w| / σ)) ^ 2 := by
    have : κ ≤ 121 / 100 * (σ ^ 2)⁻¹ :=
      hk.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have e : (11 / 10 * (|w| / σ)) ^ 2 = w ^ 2 * (121 / 100 * (σ ^ 2)⁻¹) := by
      rw [mul_pow, div_pow |w| σ, sq_abs]; field_simp; ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (sq_nonneg w)
  calc √(w ^ 2 * κ) ≤ √((11 / 10 * (|w| / σ)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq (by positivity)

theorem L71b_num {τ σ E : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hH : Hyp215 d τ σ F₁ F₂)
    {p₁ p₂ : Vec (d + 1) → ℝ} (hp₁ : IsContDensity F₁ p₁) (hp₂ : IsContDensity F₂ p₂)
    (x₁ x₂ : Vec d)
    (hx5₁ : 24 / 5 * τ * enorm2 x₁ ≤ σ ^ 2) (hx5₂ : 24 / 5 * τ * enorm2 x₂ ≤ σ ^ 2)
    (hεn₁ : ((d : ℝ) + 1) * (enorm2 (hPrime τ F₁ x₁) * τ) ≤ 1 / 1000)
    (hεn₂ : ((d : ℝ) + 1) * (enorm2 (hPrime τ F₂ x₂) * τ) ≤ 1 / 1000)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000)
    (hE : E = 2 * (max (enorm2 (hPrime τ F₁ x₁) * τ) (enorm2 (hPrime τ F₂ x₂) * τ) +
      √(2 * τ * enorm2 (hPrime τ F₁ x₁ - hPrime τ F₂ x₂))))
    (hE0 : 0 ≤ E) (hE7 : 4000 * (E * √((d : ℝ) + 1)) ≤ 1)
    (w : ℝ) (hw : ((d : ℝ) + 1) * τ * |w| ≤ σ ^ 2 / 10 ^ 5) :
    0 < L71b_ps τ F₁ p₁ x₁ (w • Pi.single (Fin.last d) 1) ∧
    0 < L71b_ps τ F₂ p₂ x₂ (w • Pi.single (Fin.last d) 1) ∧
    |Real.log (L71b_ps τ F₁ p₁ x₁ (w • Pi.single (Fin.last d) 1)) -
      Real.log (L71b_ps τ F₂ p₂ x₂ (w • Pi.single (Fin.last d) 1))| ≤
      13000000 * (E * (√((d : ℝ) + 1) + 11 / 10 * (|w| / σ)) +
        20 / 9 * (τ / σ) * (((d : ℝ) + 1) + (11 / 10 * (|w| / σ)) ^ 2)) ^ 2 := by
  obtain ⟨hP, hH₁, hH₂⟩ := hH
  obtain ⟨hAF₁, hq₁⟩ := L61_hyp_astar hH₁
  obtain ⟨-, hq₂⟩ := L61_hyp_astar hH₂
  have hτ := hH₁.1
  have hσ := hAF₁.2.1
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hh₁ : enorm2 (hPrime τ F₁ x₁) * τ < 1 / 2 := by
    nlinarith [mul_nonneg (ClassA_enorm2_nonneg (hPrime τ F₁ x₁)) hτ.le]
  have hh₂ : enorm2 (hPrime τ F₂ x₂) * τ < 1 / 2 := by
    nlinarith [mul_nonneg (ClassA_enorm2_nonneg (hPrime τ F₂ x₂)) hτ.le]
  have hPair : PairR (d + 1) (2 * τ) E (L71b_star τ F₁ x₁) (L71b_star τ F₂ x₂) := by
    rw [hE]; exact L71_pair_star hP hσ hq₁ hq₂ _ _ hh₁ hh₂
  obtain ⟨A₁, m₁, D₁, -, qs₁, lo₁, up₁⟩ := L71b_law hH₁ hp₁ x₁ hx5₁ hεn₁
  obtain ⟨A₂, m₂, D₂, -, qs₂, lo₂, up₂⟩ := L71b_law hH₂ hp₂ x₂ hx5₂ hεn₂
  have hs₁ : √(gaQInv (covQuad (L71b_star τ F₁ x₁)) (w • Pi.single (Fin.last d) 1)) ≤
      11 / 10 * (|w| / σ) := by
    rw [qs₁]; exact L71b_sqk hσ (le_trans (by positivity) lo₁) up₁
  have hs₂ : √(gaQInv (covQuad (L71b_star τ F₂ x₂)) (w • Pi.single (Fin.last d) 1)) ≤
      11 / 10 * (|w| / σ) := by
    rw [qs₂]; exact L71b_sqk hσ (le_trans (by positivity) lo₂) up₂
  have hcast := L61b_cast d
  have hwσ : ((d : ℝ) + 1) * τ * (|w| / σ) ≤ σ / 10 ^ 5 := by
    rw [show ((d : ℝ) + 1) * τ * (|w| / σ) = ((d : ℝ) + 1) * τ * |w| / σ by ring,
      div_le_iff₀ hσ]
    have : σ / 10 ^ 5 * σ = σ ^ 2 / 10 ^ 5 := by ring
    linarith
  have hxk : ∀ s : ℝ, s ≤ 11 / 10 * (|w| / σ) →
      4000 * ((d + 1 : ℕ) : ℝ) * (2 * τ * s) ≤ 9 / 10 * σ := fun s hs => by
    rw [hcast]
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) * τ)
    nlinarith
  obtain ⟨pos₁, pos₂, hb⟩ := L51_lemma_5_1_10 hPair A₁ A₂ m₁ m₂ (Nat.succ_pos d)
    (by positivity) hE0 (by rw [hcast]; exact hE7) (by rw [hcast]; nlinarith [hsm])
    (w • Pi.single (Fin.last d) 1) (hxk _ hs₁) (hxk _ hs₂) D₁ D₂
  refine ⟨pos₁, pos₂, hb.trans ?_⟩
  rw [hcast]
  have hm0 : 0 ≤ min (√(gaQInv (covQuad (L71b_star τ F₁ x₁)) (w • Pi.single (Fin.last d) 1)))
      (√(gaQInv (covQuad (L71b_star τ F₂ x₂)) (w • Pi.single (Fin.last d) 1))) :=
    le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hm : min (√(gaQInv (covQuad (L71b_star τ F₁ x₁)) (w • Pi.single (Fin.last d) 1)))
      (√(gaQInv (covQuad (L71b_star τ F₂ x₂)) (w • Pi.single (Fin.last d) 1))) ≤
      11 / 10 * (|w| / σ) := (min_le_left _ _).trans hs₁
  set m := min (√(gaQInv (covQuad (L71b_star τ F₁ x₁)) (w • Pi.single (Fin.last d) 1)))
      (√(gaQInv (covQuad (L71b_star τ F₂ x₂)) (w • Pi.single (Fin.last d) 1)))
  have e2 : 2 * τ / (9 / 10 * σ) = 20 / 9 * (τ / σ) := by field_simp; ring
  rw [e2]
  have hT : 0 ≤ τ / σ := by positivity
  have hX0 : 0 ≤ E * (√((d : ℝ) + 1) + m) + 20 / 9 * (τ / σ) * (((d : ℝ) + 1) + m ^ 2) :=
    add_nonneg (mul_nonneg hE0 (by positivity)) (by positivity)
  have hm2 : m ^ 2 ≤ (11 / 10 * (|w| / σ)) ^ 2 := pow_le_pow_left₀ hm0 hm 2
  have hXY : E * (√((d : ℝ) + 1) + m) + 20 / 9 * (τ / σ) * (((d : ℝ) + 1) + m ^ 2) ≤
      E * (√((d : ℝ) + 1) + 11 / 10 * (|w| / σ)) +
        20 / 9 * (τ / σ) * (((d : ℝ) + 1) + (11 / 10 * (|w| / σ)) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_left hm (√((d : ℝ) + 1))) hE0
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hm2 ((d : ℝ) + 1))
      (by positivity : (0 : ℝ) ≤ 20 / 9 * (τ / σ))
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hXY 2) (by norm_num)

/-! ## (2.24): the derivative of `log v` (G12 + Lemma 4.1(3)) -/

set_option maxHeartbeats 2000000 in
theorem L71b_deriv {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x ≤ σ ^ 2)
    (hεn : ((d : ℝ) + 1) * (enorm2 (hPrime τ F x) * τ) ≤ 1 / 1000)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000)
    (z : ℝ) (hz8 : 8 * σ ≤ |z|) (hz : ((d : ℝ) + 1) * τ * |z| ≤ σ ^ 2 / 10 ^ 5) :
    ∃ D, HasDerivAt (fun s => Real.log (condDensShift τ F p x s)) D z ∧
      D * z ≤ -(z ^ 2 / (8 * σ ^ 2)) := by
  obtain ⟨hAF, -⟩ := L61_hyp_astar hH
  have hτ := hH.1
  have hσ := hAF.2.1
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  -- the denominator is positive
  have hmpos : 0 < margDens (L61b_pb F p (L61b_h τ F x)) x := by
    obtain ⟨hG, hb⟩ := L61b_denf hH hp x hx5 hsm hεn
    have hr : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) / σ ≤ 1 / 1000 := by
      rw [div_le_iff₀ hσ]; linarith
    have h1 := mul_le_mul_of_nonneg_right hr hG.le
    have := (abs_le.mp hb).1
    nlinarith
  have hfun : (fun s => Real.log (condDensShift τ F p x s)) =
      fun s => Real.log (L71b_ps τ F p x (s • Pi.single (Fin.last d) 1) /
        margDens (L61b_pb F p (L61b_h τ F x)) x) := by
    funext s
    rw [L61b_v hH p x hx5 s, (L71b_law hH hp x hx5 hεn).2.2.2.1 s]
  rw [hfun]
  obtain ⟨A, hm, hD, -, qs, lo, up⟩ := L71b_law hH hp x hx5 hεn
  set mm := margDens (L61b_pb F p (L61b_h τ F x)) x with hmm
  set e : Vec (d + 1) := Pi.single (Fin.last d) 1 with he
  set μ := L71b_star τ F x with hμ
  set ps := L71b_ps τ F p x with hps
  -- differentiability (G12): `ps = FB_densV μ` and I1
  obtain ⟨hi, hv⟩ := L71b_integrable A (Nat.succ_pos d) (by positivity) e
  have := A.1.2.1
  have hpe : ps = FB_densV μ := FB_isContDensity_unique hD (FB_isContDensity μ hi)
  have hN : HasDerivAt (fun s : ℝ => ps (s • e)) (FB_dDens μ e (z • e)) z := by
    rw [hpe]; simpa only [zero_add] using FB_densV_hasDerivAt_line μ hi e hv 0 z
  set N' := FB_dDens μ e (z • e) with hN'
  -- Lemma 4.1 (2), (3) at `z e`
  have hcast := L61b_cast d
  have hk0 : 0 ≤ gaQInv (covQuad μ) e := le_trans (by positivity) lo
  have hsq := L71b_sqk (w := z) hσ hk0 up
  have hsmall : 200 * (2 * τ * ((d + 1 : ℕ) : ℝ) * √((d + 1 : ℕ) : ℝ)) ≤ 9 / 10 * σ := by
    rw [hcast]; nlinarith [hsm]
  have hzσ : ((d : ℝ) + 1) * τ * (|z| / σ) ≤ σ / 10 ^ 5 := by
    rw [show ((d : ℝ) + 1) * τ * (|z| / σ) = ((d : ℝ) + 1) * τ * |z| / σ by ring,
      div_le_iff₀ hσ]
    have : σ / 10 ^ 5 * σ = σ ^ 2 / 10 ^ 5 := by ring
    linarith
  have hx : 25 * ((d + 1 : ℕ) : ℝ) * (2 * τ * √(gaQInv (covQuad μ) (z • e))) ≤ 9 / 10 * σ := by
    rw [qs, hcast]
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) * τ)
    nlinarith
  obtain ⟨hpos, -, hder⟩ := L41_lemma_4_1 A hm (Nat.succ_pos d) (by positivity) hsmall
    (z • e) hx hD
  rw [qs] at hder
  set κ := gaQInv (covQuad μ) e with hκ
  have hs2 : 0 < (σ ^ 2)⁻¹ := by positivity
  have hσσ : σ ^ 2 * (σ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hz2 : 64 * σ ^ 2 ≤ z ^ 2 := by
    have h0 : 0 ≤ 8 * σ := by positivity
    have := mul_le_mul hz8 hz8 h0 (abs_nonneg z)
    rw [← sq_abs z]; nlinarith
  have h7 : 7 < √(z ^ 2 * κ) := by
    refine (Real.lt_sqrt (by norm_num)).mpr ?_
    have h1 : 64 * σ ^ 2 * (998 / 1000 * (σ ^ 2)⁻¹) ≤ z ^ 2 * κ :=
      mul_le_mul hz2 lo (by positivity) (sq_nonneg _)
    have e1 : 64 * σ ^ 2 * (998 / 1000 * (σ ^ 2)⁻¹) = 64 * (998 / 1000) := by
      rw [show 64 * σ ^ 2 * (998 / 1000 * (σ ^ 2)⁻¹) = 64 * (998 / 1000) * (σ ^ 2 * (σ ^ 2)⁻¹)
        by ring, hσσ, mul_one]
    rw [e1] at h1
    norm_num at h1 ⊢; linarith
  have hin : HasDerivAt (fun s : ℝ => z + s * z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).const_add z
  have hN0 : HasDerivAt (fun t : ℝ => ps (t • e)) N' (z + 0 * z) := by simpa using hN
  have hcomp := hN0.comp 0 hin
  have hfun2 : (fun s : ℝ => ps (z • e + s • (z • e))) =
      (fun t : ℝ => ps (t • e)) ∘ (fun s : ℝ => z + s * z) := by
    funext s
    simp only [Function.comp]
    rw [smul_smul, ← add_smul]
  have hD1 := hder h7 (N' * z) (by rw [hfun2]; exact hcomp)
  -- the log-derivative
  have hne : ps (z • e) / mm ≠ 0 := (div_pos hpos hmpos).ne'
  refine ⟨(N' / mm) / (ps (z • e) / mm), (hN.div_const mm).log hne, ?_⟩
  have hDe : (N' / mm) / (ps (z • e) / mm) * z = (N' * z) / ps (z • e) := by
    field_simp
  rw [hDe, div_le_iff₀ hpos]
  have hk : z ^ 2 / (8 * σ ^ 2) ≤ z ^ 2 * κ / 7 := by
    have h1 : 1 / 8 * (σ ^ 2)⁻¹ ≤ κ / 7 := by nlinarith
    have e1 : z ^ 2 / (8 * σ ^ 2) = z ^ 2 * (1 / 8 * (σ ^ 2)⁻¹) := by field_simp
    rw [e1, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg z)
  have := mul_le_mul_of_nonneg_right hk hpos.le
  nlinarith

/-- (2.24) for one law, at `w` and `-w`. -/
theorem L71b_224 {τ σ : ℝ} {F : Measure (Vec (d + 1))} (hH : Hyp214 d τ σ F)
    {p : Vec (d + 1) → ℝ} (hp : IsContDensity F p) (x : Vec d)
    (hx5 : 24 / 5 * τ * enorm2 x ≤ σ ^ 2)
    (hεn : ((d : ℝ) + 1) * (enorm2 (hPrime τ F x) * τ) ≤ 1 / 1000)
    (hsm : τ * ((d : ℝ) + 1) * √((d : ℝ) + 1) ≤ σ / 1000)
    (w : ℝ) (hw8 : 8 * σ ≤ w) (hw : ((d : ℝ) + 1) * τ * |w| ≤ σ ^ 2 / 10 ^ 5) :
    (∃ D, HasDerivAt (fun z => Real.log (condDensShift τ F p x z)) D w ∧
      D ≤ -(w / (8 * σ ^ 2))) ∧
    (∃ D, HasDerivAt (fun z => Real.log (condDensShift τ F p x z)) D (-w) ∧
      w / (8 * σ ^ 2) ≤ D) := by
  have hσ := (L61_hyp_astar hH).1.2.1
  have hwpos : 0 < w := by linarith
  have habs : |w| = w := abs_of_pos hwpos
  obtain ⟨D, hDd, hDz⟩ := L71b_deriv hH hp x hx5 hεn hsm w (by rw [habs]; exact hw8) hw
  obtain ⟨D', hDd', hDz'⟩ := L71b_deriv hH hp x hx5 hεn hsm (-w)
    (by rw [abs_neg, habs]; exact hw8) (by rw [abs_neg]; exact hw)
  refine ⟨⟨D, hDd, ?_⟩, ⟨D', hDd', ?_⟩⟩
  · have e : -(w / (8 * σ ^ 2)) * w = -(w ^ 2 / (8 * σ ^ 2)) := by ring
    have : D * w ≤ -(w / (8 * σ ^ 2)) * w := by linarith
    exact le_of_mul_le_mul_right this hwpos
  · have e : w / (8 * σ ^ 2) * w = w ^ 2 / (8 * σ ^ 2) := by ring
    have e2 : D' * -w = -(D' * w) := by ring
    rw [neg_sq, e2] at hDz'
    have : w / (8 * σ ^ 2) * w ≤ D' * w := by linarith
    exact le_of_mul_le_mul_right this hwpos

/-! ## Assembly -/

/-- the final numerics of (2.23). -/
theorem L71b_fin {T E X n s a W : ℝ} (hT : 0 ≤ T) (hn : 1 ≤ n) (hs0 : 0 ≤ s) (hs : s ^ 2 = n)
    (hX : 0 ≤ X) (hE0 : 0 ≤ E) (hE : E ^ 2 ≤ 208 * T ^ 2 * X) (ha0 : 0 ≤ a)
    (ha : a ^ 2 ≤ 2 * W) :
    13000000 * (E * (s + a) + 20 / 9 * T * (n + a ^ 2)) ^ 2 +
      13000000 * (E * s + 20 / 9 * T * n) ^ 2 ≤
      10 ^ 11 * T ^ 2 * (n ^ 2 + X * (n + W) + W ^ 2) := by
  have hW : 0 ≤ W := by nlinarith [sq_nonneg a]
  have hTX : 0 ≤ T ^ 2 * X := by positivity
  have hP : 0 ≤ T ^ 2 * X * (n + W) := by
    have : 0 ≤ n + W := by linarith
    positivity
  have hQ : 0 ≤ T ^ 2 * (n ^ 2 + W ^ 2) := by positivity
  have sq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by
    nlinarith [sq_nonneg (u - v)]
  have hA : (E * (s + a)) ^ 2 ≤ 832 * (T ^ 2 * X * (n + W)) := by
    have h1 : (s + a) ^ 2 ≤ 4 * (n + W) := by nlinarith [sq_nonneg (s - a)]
    calc (E * (s + a)) ^ 2 = E ^ 2 * (s + a) ^ 2 := by ring
      _ ≤ (208 * T ^ 2 * X) * (4 * (n + W)) := mul_le_mul hE h1 (sq_nonneg _) (by positivity)
      _ = 832 * (T ^ 2 * X * (n + W)) := by ring
  have hB : (20 / 9 * T * (n + a ^ 2)) ^ 2 ≤ 40 * (T ^ 2 * (n ^ 2 + W ^ 2)) := by
    have ha4 : (a ^ 2) ^ 2 ≤ (2 * W) ^ 2 := pow_le_pow_left₀ (sq_nonneg a) ha 2
    have h1 : (n + a ^ 2) ^ 2 ≤ 8 * (n ^ 2 + W ^ 2) := by nlinarith [sq_nonneg (n - a ^ 2)]
    have hT2 : 0 ≤ 400 / 81 * T ^ 2 := by positivity
    calc (20 / 9 * T * (n + a ^ 2)) ^ 2 = 400 / 81 * T ^ 2 * (n + a ^ 2) ^ 2 := by ring
      _ ≤ 400 / 81 * T ^ 2 * (8 * (n ^ 2 + W ^ 2)) := mul_le_mul_of_nonneg_left h1 hT2
      _ = 3200 / 81 * (T ^ 2 * (n ^ 2 + W ^ 2)) := by ring
      _ ≤ 40 * (T ^ 2 * (n ^ 2 + W ^ 2)) := by linarith
  have hC : (E * s) ^ 2 ≤ 208 * (T ^ 2 * X * (n + W)) := by
    calc (E * s) ^ 2 = E ^ 2 * n := by rw [mul_pow, hs]
      _ ≤ (208 * T ^ 2 * X) * n := mul_le_mul_of_nonneg_right hE (by linarith)
      _ ≤ 208 * (T ^ 2 * X * (n + W)) := by nlinarith
  have hD : (20 / 9 * T * n) ^ 2 ≤ 5 * (T ^ 2 * (n ^ 2 + W ^ 2)) := by
    have : (20 / 9 * T * n) ^ 2 = 400 / 81 * (T ^ 2 * n ^ 2) := by ring
    rw [this]
    have : 0 ≤ T ^ 2 * W ^ 2 := by positivity
    nlinarith
  have k1 := (sq2 (E * (s + a)) (20 / 9 * T * (n + a ^ 2))).trans
    (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
      (mul_le_mul_of_nonneg_left hB (by norm_num)))
  have k2 := (sq2 (E * s) (20 / 9 * T * n)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hC (by norm_num))
      (mul_le_mul_of_nonneg_left hD (by norm_num)))
  have e : 10 ^ 11 * T ^ 2 * (n ^ 2 + X * (n + W) + W ^ 2) =
      10 ^ 11 * (T ^ 2 * X * (n + W)) + 10 ^ 11 * (T ^ 2 * (n ^ 2 + W ^ 2)) := by ring
  rw [e]
  nlinarith

theorem L71b_xs {τ σ c : ℝ} (hτ : 0 < τ) (hc : 0 ≤ c) (x : Vec d)
    (hx : ‖x‖ ≤ c * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    ((d : ℝ) + 1) * (τ * enorm2 x) ≤ c * σ ^ 2 := by
  rw [L61b_rpow32] at hx
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hs1 : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.mpr hn1
  have h2 : enorm2 x ≤ √((d : ℝ) + 1) * ‖x‖ :=
    (L61_enorm2_le_sup x).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg _))
  rw [le_div_iff₀ (by positivity)] at hx
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) * τ)
  nlinarith

set_option maxHeartbeats 1000000 in
theorem L71b_bounds {τ σ : ℝ} {F₁ F₂ : Measure (Vec (d + 1))} (hH : Hyp215 d τ σ F₁ F₂)
    (hsm1 : τ * ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ 1 / 1000 * σ)
    {p₁ p₂ : Vec (d + 1) → ℝ} (hp₁ : IsContDensity F₁ p₁) (hp₂ : IsContDensity F₂ p₂)
    (x₁ x₂ : Vec d)
    (hx₁ : ‖x₁‖ ≤ 1 / 10 ^ 10 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ))
    (hx₂ : ‖x₂‖ ≤ 1 / 10 ^ 10 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ)) :
    L71_Bounds (1 / 10 ^ 5) (10 ^ 11) d τ σ F₁ F₂ p₁ p₂ x₁ x₂ := by
  have hH₁ := hH.2.1
  have hH₂ := hH.2.2
  have hτ := hH₁.1
  have hσ := (L61_hyp_astar hH₁).1.2.1
  have hn1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hR : 0 < ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hmono : ∀ x : Vec d, ‖x‖ ≤ 1 / 10 ^ 10 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) →
      ‖x‖ ≤ 1 / 5000 * σ ^ 2 / (((d : ℝ) + 1) ^ ((3 : ℝ) / 2) * τ) := fun x hx =>
    hx.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg σ)) (by positivity))
  obtain ⟨hx5₁, hsm, -, -, hεn₁⟩ := L61b_setup hH₁ hsm1 x₁ (hmono x₁ hx₁)
  obtain ⟨hx5₂, -, -, -, hεn₂⟩ := L61b_setup hH₂ hsm1 x₂ (hmono x₂ hx₂)
  have hxs₁ := L71b_xs hτ (by norm_num) x₁ hx₁
  have hxs₂ := L71b_xs hτ (by norm_num) x₂ hx₂
  have S := L71_saddle hH x₁ x₂ (L71_small hτ (by norm_num) x₁ hx₁)
    (L71_small hτ (by norm_num) x₂ hx₂)
  simp only at S
  obtain ⟨-, -, -, -, hb₁, hb₂, hD⟩ := S
  unfold L71_Bounds
  set Γ := max (enorm2 x₁) (enorm2 x₂) / σ with hΓ
  set Λ := enorm2 (x₁ - x₂) / σ with hΛ
  have hΓ0 : 0 ≤ Γ := div_nonneg ((ClassA_enorm2_nonneg x₁).trans (le_max_left _ _)) hσ.le
  have hΛ0 : 0 ≤ Λ := div_nonneg (ClassA_enorm2_nonneg _) hσ.le
  have hΛ2 : Λ ≤ 2 * Γ := by
    rw [hΛ, hΓ, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hσ.le
    have := L14_enorm2_sub_le x₁ x₂
    have := le_max_left (enorm2 x₁) (enorm2 x₂)
    have := le_max_right (enorm2 x₁) (enorm2 x₂)
    linarith
  have hc : ((d : ℝ) + 1) * (τ * Γ) ≤ σ / 10 ^ 10 := by
    have hmx : ((d : ℝ) + 1) * (τ * max (enorm2 x₁) (enorm2 x₂)) ≤ 1 / 10 ^ 10 * σ ^ 2 := by
      rcases le_total (enorm2 x₁) (enorm2 x₂) with h | h
      · rw [max_eq_right h]; exact hxs₂
      · rw [max_eq_left h]; exact hxs₁
    rw [hΓ, show ((d : ℝ) + 1) * (τ * (max (enorm2 x₁) (enorm2 x₂) / σ)) =
      ((d : ℝ) + 1) * (τ * max (enorm2 x₁) (enorm2 x₂)) / σ by ring, div_le_iff₀ hσ]
    have : σ / 10 ^ 10 * σ = 1 / 10 ^ 10 * σ ^ 2 := by ring
    linarith
  obtain ⟨hE0, hE2, hE7⟩ := L71b_eps hτ hσ hn1 (ClassA_enorm2_nonneg _)
    (ClassA_enorm2_nonneg _) (ClassA_enorm2_nonneg _) hb₁ hb₂ hD hΛ0 hΛ2 hc
  set E := 2 * (max (enorm2 (hPrime τ F₁ x₁) * τ) (enorm2 (hPrime τ F₂ x₂) * τ) +
      √(2 * τ * enorm2 (hPrime τ F₁ x₁ - hPrime τ F₂ x₂))) with hE
  refine ⟨fun w hw => ?_, fun w hw8 hw v hv => ?_⟩
  · have hw' : ((d : ℝ) + 1) * τ * |w| ≤ σ ^ 2 / 10 ^ 5 := by
      rw [le_div_iff₀ (by positivity)] at hw; linarith
    obtain ⟨N₁, N₂, hNb⟩ :=
      L71b_num hH hp₁ hp₂ x₁ x₂ hx5₁ hx5₂ hεn₁ hεn₂ hsm hE hE0 hE7 w hw'
    obtain ⟨M₁, M₂, hMb⟩ := L71b_den hH hp₁ hp₂ x₁ x₂ hx5₁ hx5₂ hεn₁ hεn₂ hsm hE hE0 hE7
    rw [L61b_v hH₁ p₁ x₁ hx5₁ w, (L71b_law hH₁ hp₁ x₁ hx5₁ hεn₁).2.2.2.1 w,
      L61b_v hH₂ p₂ x₂ hx5₂ w, (L71b_law hH₂ hp₂ x₂ hx5₂ hεn₂).2.2.2.1 w]
    refine ⟨div_pos N₁ M₁, div_pos N₂ M₂, ?_⟩
    rw [Real.log_div (div_pos N₁ M₁).ne' (div_pos N₂ M₂).ne', Real.log_div N₁.ne' M₁.ne',
      Real.log_div N₂.ne' M₂.ne']
    have hT : 0 ≤ τ / σ := by positivity
    have hX : 0 ≤ Γ ^ 2 + σ / τ * Λ := by positivity
    have ha : (11 / 10 * (|w| / σ)) ^ 2 ≤ 2 * (w ^ 2 / σ ^ 2) := by
      rw [mul_pow, div_pow |w| σ, sq_abs]
      have : 0 ≤ w ^ 2 / σ ^ 2 := by positivity
      nlinarith
    have key := L71b_fin (T := τ / σ) (E := E) (X := Γ ^ 2 + σ / τ * Λ) (n := (d : ℝ) + 1)
      (s := √((d : ℝ) + 1)) (a := 11 / 10 * (|w| / σ)) (W := w ^ 2 / σ ^ 2) hT hn1
      (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)) hX hE0 hE2 (by positivity) ha
    have e : (10 : ℝ) ^ 11 * (τ / σ) ^ 2 * (((d : ℝ) + 1) ^ 2 +
        (Γ ^ 2 + σ / τ * Λ) * (((d : ℝ) + 1) + w ^ 2 / σ ^ 2) + (w ^ 2 / σ ^ 2) ^ 2) =
        10 ^ 11 * (τ ^ 2 / σ ^ 2) * (((d : ℝ) + 1) ^ 2 +
        (Γ ^ 2 + σ / τ * Λ) * (((d : ℝ) + 1) + w ^ 2 / σ ^ 2) + w ^ 4 / σ ^ 4) := by ring
    rw [← e]
    refine le_trans (abs_le.mpr ⟨?_, ?_⟩) key
    · linarith [(abs_le.mp hNb).1, (abs_le.mp hMb).2]
    · linarith [(abs_le.mp hNb).2, (abs_le.mp hMb).1]
  · have hwpos : 0 < w := by have : 0 < 8 * σ := by positivity
                             linarith
    have hw' : ((d : ℝ) + 1) * τ * |w| ≤ σ ^ 2 / 10 ^ 5 := by
      rw [abs_of_pos hwpos]
      rw [le_div_iff₀ (by positivity)] at hw; linarith
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact L71b_224 hH₁ hp₁ x₁ hx5₁ hεn₁ hsm w hw8 hw'
    · exact L71b_224 hH₂ hp₂ x₂ hx5₂ hεn₂ hsm w hw8 hw'

/-- **(2.23), (2.24)**: `L71_Analytic` with `c₇ = 10⁻³`, `c₈ = 10⁻¹⁰`, `c₁₀ = 10⁻⁵`,
`c₁₁ = 10¹¹`. -/
theorem L71b_analytic : L71_Analytic := by
  refine ⟨1 / 1000, 1 / 10 ^ 10, 1 / 10 ^ 5, 10 ^ 11, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro d τ σ F₁ F₂ hH hsm p₁ p₂ hp₁ hp₂ x₁ x₂ hx₁ hx₂
  exact L71b_bounds hH hsm hp₁ hp₂ x₁ x₂ hx₁ hx₂

/-- **Lemma 2.15** (Zaitsev 1996b, Lemma 7.1). -/
theorem lemma215 : Imported.Lemma215 := L71_lemma215_of_analytic L71b_analytic

end Zaitsev.Z96
