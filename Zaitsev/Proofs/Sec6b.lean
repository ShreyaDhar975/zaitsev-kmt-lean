import Zaitsev.Proofs.Laplace
import Zaitsev.Proofs.ClassA
import Zaitsev.Proofs.Sec6a

/-!
# Zaitsev (1998), Section 6 (part b): Claim (6.14) and (6.15)

* `claim_6_14`: `L(K) ∈ A_d(c₁₄)` (uniformly in `d`), `Ψ(L(X)) ∈ A_d(c₁₅ τ)` with a `C^∞`
  density, and sums of independent `Ψ`-type vectors stay in `A_d(c₁₅ τ)`.

Helper lemmas are prefixed `Z6b_`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-! ## Part 1: `Klaw H d ∈ A_d(c)` uniformly in `d` (via products, not via the support radius
`√d`) -/

theorem Z6b_law_ae (H : SmoothH) : ∀ᵐ y ∂H.law, |y| ≤ 1 := by
  unfold SmoothH.law
  rw [ae_withDensity_iff (Z6a_wcont H).measurable.ennreal_ofReal]
  refine Eventually.of_forall fun y hy => Z6a_abs_le_of_ne (H := H) ?_
  intro h; apply hy; simp [h]

theorem Z6b_klaw1_ae (H : SmoothH) : ∀ᵐ x ∂(Klaw H 1), enorm2 x ≤ 1 := by
  have hmp := measurePreserving_funUnique H.law (Fin 1)
  have := hmp.quasiMeasurePreserving.ae (Z6b_law_ae H)
  refine this.mono fun x hx => ?_
  have e : enorm2 x = |x 0| := by simp [enorm2, Real.sqrt_sq_eq_abs]
  rw [e]
  simpa using hx

/-- the reindexing `Fin d ≃ Fin (d * 1)`. -/
def Z6b_e (d : ℕ) : Fin d ≃ Fin (d * 1) :=
  (Equiv.prodUnique (Fin d) (Fin 1)).symm.trans finProdFinEquiv

/-- `Vec (d * 1) → Vec d`. -/
def Z6b_L (d : ℕ) : Vec (d * 1) →ₗ[ℝ] Vec d where
  toFun x := fun j => x (Z6b_e d j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem Z6b_L_norm (d : ℕ) (x : Vec (d * 1)) : enorm2 (Z6b_L d x) ≤ enorm2 x := by
  apply le_of_eq
  unfold enorm2
  congr 1
  exact Equiv.sum_comp (Z6b_e d) (fun i => x i ^ 2)

theorem Z6b_klaw_eq (H : SmoothH) (d : ℕ) :
    (piLaw (fun _ : Fin d => Klaw H 1)).map (Z6b_L d) = Klaw H d := by
  have hm : Measurable (Z6b_L d) := ClassA_linmap_meas _
  have hr : Measurable (fun (x : Fin d → Vec 1) (i : Fin (d * 1)) =>
      x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_pi_apply _)
  rw [piLaw, Measure.map_map hm hr]
  have : (Z6b_L d) ∘ (fun (x : Fin d → Vec 1) (i : Fin (d * 1)) =>
      x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      fun x j => MeasurableEquiv.funUnique (Fin 1) ℝ (x j) := by
    funext x j
    show x (finProdFinEquiv.symm (finProdFinEquiv ((Equiv.prodUnique (Fin d) (Fin 1)).symm j))).1
      (finProdFinEquiv.symm (finProdFinEquiv ((Equiv.prodUnique (Fin d) (Fin 1)).symm j))).2 = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [this]
  exact (measurePreserving_pi _ _ (fun _ => measurePreserving_funUnique H.law (Fin 1))).map_eq

theorem Z6b_klaw_classA (H : SmoothH) : ∃ c : ℝ, 0 < c ∧ ∀ d, ClassA d c (Klaw H d) := by
  obtain ⟨c, hc, h12⟩ := claim_1_2a
  refine ⟨c * 1, by positivity, fun d => ?_⟩
  have hP : IsProbabilityMeasure (Klaw H 1) := by unfold Klaw; infer_instance
  have h1 : ClassA 1 (c * 1) (Klaw H 1) := h12 1 1 _ zero_le_one hP (Z6b_klaw1_ae H)
  have := (remark_2_9 d 1 (c * 1) (Or.inl (by positivity)) (fun _ => Klaw H 1)
    (fun _ => Klaw H 1)).1 fun _ => h1
  rw [← Z6b_klaw_eq]
  exact ClassA_map_linmap this _ (Z6b_L_norm d)

/-! ## Cauchy estimates along complex lines -/

theorem Z6b_cline_deriv {d : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (z₀ w : Fin d → ℂ) (n : ℕ) (ms : Fin n → (Fin d → ℂ)) {s : ℂ}
    (hs : z₀ + s • w ∈ U) :
    HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ n φ (z₀ + t • w) ms)
      (iteratedFDeriv ℂ (n + 1) φ (z₀ + s • w) (Fin.cons w ms)) s := by
  have hD : DifferentiableAt ℂ (iteratedFDeriv ℂ n φ) (z₀ + s • w) :=
    ((han.iteratedFDeriv n) _ hs).differentiableAt
  have hγ : HasDerivAt (fun t : ℂ => z₀ + t • w) w s := by
    simpa using ((hasDerivAt_id s).smul_const w).const_add z₀
  have h1 := hD.hasFDerivAt.comp_hasDerivAt s hγ
  have h2 := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) ℂ
    ms).hasFDerivAt.comp_hasDerivAt s h1
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  exact h2

theorem Z6b_cauchy_dir {d : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ φ U) (z₀ w : Fin d → ℂ) (n : ℕ) (ms : Fin n → (Fin d → ℂ))
    {R B : ℝ} (hR : 0 < R) (hsub : ∀ t : ℂ, ‖t‖ ≤ R → z₀ + t • w ∈ U)
    (hB : ∀ t : ℂ, ‖t‖ = R → ‖iteratedFDeriv ℂ n φ (z₀ + t • w) ms‖ ≤ B) :
    ‖iteratedFDeriv ℂ (n + 1) φ z₀ (Fin.cons w ms)‖ ≤ B / R := by
  set g : ℂ → ℂ := fun t => iteratedFDeriv ℂ n φ (z₀ + t • w) ms with hg
  have hdiff : ∀ t : ℂ, ‖t‖ ≤ R →
      HasDerivAt g (iteratedFDeriv ℂ (n + 1) φ (z₀ + t • w) (Fin.cons w ms)) t :=
    fun t ht => Z6b_cline_deriv han z₀ w n ms (hsub t ht)
  have hd : DiffContOnCl ℂ g (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hR.ne']
    intro t ht
    exact (hdiff t (by simpa using ht)).differentiableAt.differentiableWithinAt
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd
    (fun t ht => hB t (by simpa using ht))
  rw [(hdiff 0 (by simp [hR.le])).deriv] at this
  simpa using this

/-! ## Complex directions from real directions (multilinearity) -/

section Expand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Z6b_T3_add (T : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ) :
    (∀ a a' b c : E, T ![a + a', b, c] = T ![a, b, c] + T ![a', b, c]) ∧
    (∀ a b b' c : E, T ![a, b + b', c] = T ![a, b, c] + T ![a, b', c]) ∧
    (∀ a b c c' : E, T ![a, b, c + c'] = T ![a, b, c] + T ![a, b, c']) ∧
    (∀ (k : ℂ) (a b c : E), T ![k • a, b, c] = k * T ![a, b, c]) ∧
    (∀ (k : ℂ) (a b c : E), T ![a, k • b, c] = k * T ![a, b, c]) ∧
    (∀ (k : ℂ) (a b c : E), T ![a, b, k • c] = k * T ![a, b, c]) := by
  refine ⟨fun a a' b c => ?_, fun a b b' c => ?_, fun a b c c' => ?_, fun k a b c => ?_,
    fun k a b c => ?_, fun k a b c => ?_⟩
  · have := T.map_update_add ![a, b, c] 0 a a'
    have e : ∀ y : E, Function.update ![a, b, c] 0 y = ![y, b, c] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, e] at this
  · have := T.map_update_add ![a, b, c] 1 b b'
    have e : ∀ y : E, Function.update ![a, b, c] 1 y = ![a, y, c] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, e] at this
  · have := T.map_update_add ![a, b, c] 2 c c'
    have e : ∀ y : E, Function.update ![a, b, c] 2 y = ![a, b, y] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, e] at this
  · have := T.map_update_smul ![a, b, c] 0 k a
    have e : ∀ y : E, Function.update ![a, b, c] 0 y = ![y, b, c] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, smul_eq_mul] at this
  · have := T.map_update_smul ![a, b, c] 1 k b
    have e : ∀ y : E, Function.update ![a, b, c] 1 y = ![a, y, c] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, smul_eq_mul] at this
  · have := T.map_update_smul ![a, b, c] 2 k c
    have e : ∀ y : E, Function.update ![a, b, c] 2 y = ![a, b, y] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, smul_eq_mul] at this

theorem Z6b_T2_add (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ) :
    (∀ a a' b : E, T ![a + a', b] = T ![a, b] + T ![a', b]) ∧
    (∀ a b b' : E, T ![a, b + b'] = T ![a, b] + T ![a, b']) ∧
    (∀ (k : ℂ) (a b : E), T ![k • a, b] = k * T ![a, b]) ∧
    (∀ (k : ℂ) (a b : E), T ![a, k • b] = k * T ![a, b]) := by
  refine ⟨fun a a' b => ?_, fun a b b' => ?_, fun k a b => ?_, fun k a b => ?_⟩
  · have := T.map_update_add ![a, b] 0 a a'
    have e : ∀ y : E, Function.update ![a, b] 0 y = ![y, b] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, e] at this
  · have := T.map_update_add ![a, b] 1 b b'
    have e : ∀ y : E, Function.update ![a, b] 1 y = ![a, y] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, e] at this
  · have := T.map_update_smul ![a, b] 0 k a
    have e : ∀ y : E, Function.update ![a, b] 0 y = ![y, b] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, smul_eq_mul] at this
  · have := T.map_update_smul ![a, b] 1 k b
    have e : ∀ y : E, Function.update ![a, b] 1 y = ![a, y] := by
      intro y; funext j; fin_cases j <;> simp
    rwa [e, e, smul_eq_mul] at this

theorem Z6b_T1_add (T : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => E) ℂ) (a b : E) (k : ℂ) :
    T ![a + k • b] = T ![a] + k * T ![b] := by
  have h1 := T.map_update_add ![a] 0 a (k • b)
  have h2 := T.map_update_smul ![a] 0 k b
  have e : ∀ y : E, Function.update ![a] 0 y = ![y] := by
    intro y; funext j; fin_cases j; simp
  rw [e, e, e] at h1
  rw [e, e, smul_eq_mul] at h2
  rw [h1, h2]

theorem Z6b_T3_expand_in (T : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ) (x a b : E) :
    T ![x, a + Complex.I • b, a + Complex.I • b] =
      T ![x, a, a] - T ![x, b, b] +
        Complex.I * (T ![x, a + b, a + b] - T ![x, a, a] - T ![x, b, b]) := by
  obtain ⟨_, L1, L2, _, S1, S2⟩ := Z6b_T3_add T
  simp only [L1, L2, S1, S2]
  linear_combination (T ![x, b, b]) * Complex.I_mul_I

theorem Z6b_T3_expand_out (T : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ) (a b y z : E) :
    T ![a + Complex.I • b, y, z] = T ![a, y, z] + Complex.I * T ![b, y, z] := by
  obtain ⟨L0, _, _, S0, _, _⟩ := Z6b_T3_add T
  rw [L0, S0]

theorem Z6b_T2_expand (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => E) ℂ) (a b : E) :
    T ![a + Complex.I • b, a + Complex.I • b] =
      T ![a, a] - T ![b, b] + Complex.I * (T ![a + b, a + b] - T ![a, a] - T ![b, b]) := by
  obtain ⟨L0, L1, S0, S1⟩ := Z6b_T2_add T
  simp only [L0, L1, S0, S1]
  linear_combination (T ![b, b]) * Complex.I_mul_I

end Expand

/-- real and imaginary parts of a complex vector. -/
def Z6b_re {d : ℕ} (w : Fin d → ℂ) : Vec d := fun i => (w i).re
def Z6b_im {d : ℕ} (w : Fin d → ℂ) : Vec d := fun i => (w i).im

theorem Z6b_decomp {d : ℕ} (w : Fin d → ℂ) :
    w = ofReal (Z6b_re w) + Complex.I • ofReal (Z6b_im w) := by
  funext i
  simp only [ofReal, Z6b_re, Z6b_im, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm]; exact (Complex.re_add_im (w i)).symm

theorem Z6b_enorm2_sq {d : ℕ} (x : Vec d) : enorm2 x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Z6b_cnorm2_sq {d : ℕ} (w : Fin d → ℂ) :
    cnorm2 w ^ 2 = enorm2 (Z6b_re w) ^ 2 + enorm2 (Z6b_im w) ^ 2 := by
  rw [Z6b_enorm2_sq, Z6b_enorm2_sq, ← Finset.sum_add_distrib, cnorm2,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_apply]; simp [Z6b_re, Z6b_im]; ring

theorem Z6b_parts_le {d : ℕ} (w : Fin d → ℂ) :
    enorm2 (Z6b_re w) ≤ cnorm2 w ∧ enorm2 (Z6b_im w) ≤ cnorm2 w ∧
      enorm2 (Z6b_re w + Z6b_im w) ^ 2 ≤ 2 * cnorm2 w ^ 2 := by
  have h := Z6b_cnorm2_sq w
  have h0 := ClassA_cnorm2_nonneg w
  have ha := ClassA_enorm2_nonneg (Z6b_re w)
  have hb := ClassA_enorm2_nonneg (Z6b_im w)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (enorm2 (Z6b_im w))]
  · nlinarith [sq_nonneg (enorm2 (Z6b_re w))]
  · rw [h, Z6b_enorm2_sq, Z6b_enorm2_sq, Z6b_enorm2_sq, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (Z6b_re w i - Z6b_im w i)]

theorem Z6b_D3_cplx {d : ℕ} (T : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => Fin d → ℂ) ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ u v : Vec d, ‖T ![ofReal u, ofReal v, ofReal v]‖ ≤ K * enorm2 u * enorm2 v ^ 2)
    (w : Fin d → ℂ) : ‖T ![w, w, w]‖ ≤ 8 * K * cnorm2 w ^ 3 := by
  set a := Z6b_re w
  set b := Z6b_im w
  obtain ⟨hA, hB, hAB⟩ := Z6b_parts_le w
  have hW := Z6b_cnorm2_sq w
  have hW0 := ClassA_cnorm2_nonneg w
  have hw := Z6b_decomp w
  have inner : ∀ u : Vec d, ‖T ![ofReal u, w, w]‖ ≤ 4 * K * enorm2 u * cnorm2 w ^ 2 := by
    intro u
    have hu := ClassA_enorm2_nonneg u
    conv_lhs => rw [hw, Z6b_T3_expand_in, ← ClassA_ofReal_add]
    have t1 := hT u a
    have t2 := hT u b
    have t3 := hT u (a + b)
    calc _ ≤ ‖T ![ofReal u, ofReal a, ofReal a]‖ + ‖T ![ofReal u, ofReal b, ofReal b]‖ +
          (‖T ![ofReal u, ofReal (a + b), ofReal (a + b)]‖ +
            ‖T ![ofReal u, ofReal a, ofReal a]‖ + ‖T ![ofReal u, ofReal b, ofReal b]‖) := by
          refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
          rw [norm_mul, Complex.norm_I, one_mul]
          exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ K * enorm2 u * (2 * enorm2 a ^ 2 + 2 * enorm2 b ^ 2 + enorm2 (a + b) ^ 2) := by
          nlinarith
      _ ≤ K * enorm2 u * (4 * cnorm2 w ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hK hu)
      _ = _ := by ring
  calc ‖T ![w, w, w]‖ = ‖T ![ofReal a + Complex.I • ofReal b, w, w]‖ := by rw [← hw]
    _ = ‖T ![ofReal a, w, w] + Complex.I * T ![ofReal b, w, w]‖ := by rw [Z6b_T3_expand_out]
    _ ≤ ‖T ![ofReal a, w, w]‖ + ‖T ![ofReal b, w, w]‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 4 * K * enorm2 a * cnorm2 w ^ 2 + 4 * K * enorm2 b * cnorm2 w ^ 2 :=
        add_le_add (inner a) (inner b)
    _ ≤ 4 * K * cnorm2 w * cnorm2 w ^ 2 + 4 * K * cnorm2 w * cnorm2 w ^ 2 := by
        gcongr
    _ = 8 * K * cnorm2 w ^ 3 := by ring

theorem Z6b_D2_cplx {d : ℕ} (T : ContinuousMultilinearMap ℂ (fun _ : Fin 2 => Fin d → ℂ) ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hT : ∀ v : Vec d, ‖T ![ofReal v, ofReal v]‖ ≤ K * enorm2 v ^ 2)
    (w : Fin d → ℂ) : ‖T ![w, w]‖ ≤ 4 * K * cnorm2 w ^ 2 := by
  set a := Z6b_re w
  set b := Z6b_im w
  obtain ⟨hA, hB, hAB⟩ := Z6b_parts_le w
  have hW := Z6b_cnorm2_sq w
  have hw := Z6b_decomp w
  conv_lhs => rw [hw, Z6b_T2_expand, ← ClassA_ofReal_add]
  have t1 := hT a
  have t2 := hT b
  have t3 := hT (a + b)
  calc _ ≤ ‖T ![ofReal a, ofReal a]‖ + ‖T ![ofReal b, ofReal b]‖ +
        (‖T ![ofReal (a + b), ofReal (a + b)]‖ + ‖T ![ofReal a, ofReal a]‖ +
          ‖T ![ofReal b, ofReal b]‖) := by
        refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
        rw [norm_mul, Complex.norm_I, one_mul]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ K * (2 * enorm2 a ^ 2 + 2 * enorm2 b ^ 2 + enorm2 (a + b) ^ 2) := by nlinarith
    _ ≤ K * (4 * cnorm2 w ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hK
    _ = _ := by ring

theorem Z6b_D1_cplx {d : ℕ} (T : ContinuousMultilinearMap ℂ (fun _ : Fin 1 => Fin d → ℂ) ℂ)
    (hT : ∀ v : Vec d, T ![ofReal v] = 0) (w : Fin d → ℂ) : T ![w] = 0 := by
  rw [Z6b_decomp w, Z6b_T1_add, hT, hT, mul_zero, add_zero]

/-! ## Standard summands: covariance and the quadratic bound on the complex ball -/

theorem Z6b_int_xx {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} {φ : (Fin d → ℂ) → ℂ}
    (hL : IsLogLaplace τ F φ) (i j : Fin d) : Integrable (fun x : Vec d => x i * x j) F := by
  have e : ∀ k (x : Vec d), dot (Pi.single k 1) x = x k := by
    intro k x; simp [dot, Pi.single_apply]
  have hi := ClassA_int_sq hL (Pi.single i 1)
  have hj := ClassA_int_sq hL (Pi.single j 1)
  simp only [e] at hi hj
  refine (hi.add hj).mono' ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]

theorem Z6b_covQuad_id {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F) (hc : HasCovId F)
    (v : Vec d) : covQuad F v = enorm2 v ^ 2 := by
  unfold covQuad
  rw [ClassA_mean_dot_zero hL hm v, Z6b_enorm2_sq]
  have e : (fun x : Vec d => (dot v x - 0) ^ 2) =
      fun x => ∑ i, ∑ j, v i * v j * (x i * x j) := by
    funext x
    rw [sub_zero, sq, dot, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (Z6b_int_xx hL i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (Z6b_int_xx hL i j).const_mul _]
  simp_rw [integral_const_mul, hc i]
  simp [sq]

theorem Z6b_phiX_bound {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F]
    {φ : (Fin d → ℂ) → ℂ} (hτ : 0 ≤ τ) (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F)
    (hcov : ∀ v, covQuad F v = enorm2 v ^ 2)
    (hb : ∀ z, cnorm2 z * τ < 1 → ∀ u v : Vec d,
      ‖iteratedFDeriv ℂ 3 φ z ![ofReal u, ofReal v, ofReal v]‖ ≤ enorm2 u * τ * covQuad F v)
    (w : Fin d → ℂ) (hw : cnorm2 w * τ < 1) :
    ‖φ w‖ ≤ 2 * cnorm2 w ^ 2 + 2 * τ * cnorm2 w ^ 3 := by
  have h1 : iteratedFDeriv ℂ 1 φ 0 ![w] = 0 :=
    Z6b_D1_cplx _ (fun v => ClassA_d1_zero hL hm v) w
  have h2 : ‖iteratedFDeriv ℂ 2 φ 0 ![w, w]‖ ≤ 4 * 1 * cnorm2 w ^ 2 :=
    Z6b_D2_cplx _ zero_le_one (fun v => by
      rw [ClassA_d2_zero hL v, hcov, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), one_mul]) w
  have hK : ∀ s ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℂ 3 φ ((s : ℂ) • w) ![w, w, w]‖ ≤ 8 * τ * cnorm2 w ^ 3 := by
    intro s hs
    refine Z6b_D3_cplx _ hτ (fun u v => ?_) w
    have := hb _ (ClassA_seg_mem hw hs) u v
    rw [hcov] at this
    linarith
  have ht := ClassA_line_taylor' hL.1 w hw 0 _ _ hL.2.1 h1 rfl hK
  rw [sub_zero] at ht
  have e : ‖φ w‖ ≤ ‖φ w - iteratedFDeriv ℂ 2 φ 0 ![w, w] / 2‖ +
      ‖iteratedFDeriv ℂ 2 φ 0 ![w, w]‖ / 2 := by
    have := norm_add_le (φ w - iteratedFDeriv ℂ 2 φ 0 ![w, w] / 2)
      (iteratedFDeriv ℂ 2 φ 0 ![w, w] / 2)
    rw [sub_add_cancel, norm_div] at this
    simpa using this
  have hW := ClassA_cnorm2_nonneg w
  have : 0 ≤ τ * cnorm2 w ^ 3 := by positivity
  nlinarith

/-! ## `Ψ(F) = L(μX) * L(K)` -/

/-- the law of `μX` (Definition 6.3 with `α = 1/2`): `⅞ δ₀ + ⅛ L(2X)`. -/
def Z6b_mix {d : ℕ} (F : Measure (Vec d)) : Measure (Vec d) :=
  ENNReal.ofReal (7 / 8) • Measure.dirac 0 + ENNReal.ofReal (1 / 8) • F.map (fun x => (2:ℝ) • x)

theorem Z6b_meas_smul {d : ℕ} (c : ℝ) : Measurable (fun x : Vec d => c • x) :=
  measurable_const_smul c

theorem Z6b_psi_eq (H : SmoothH) {d : ℕ} (F : Measure (Vec d)) [IsProbabilityMeasure F] :
    Psi H F = convV (Z6b_mix F) (Klaw H d) := by
  have hKP : IsProbabilityMeasure (Klaw H d) := by unfold Klaw; infer_instance
  set K := Klaw H d with hKdef
  have : SFinite (muLaw (1 / 2)) := by unfold muLaw; infer_instance
  have hin : (fun x : Vec d => (muLaw (1 / 2)).bind fun m => K.map fun k => m • x + k) =
      fun x => ((muLaw (1 / 2)).prod K).map (fun p => p.1 • x + p.2) := by
    funext x
    exact ClassA_bind_eq_map_prod _ _ (fun (m : ℝ) (k : Vec d) => m • x + k)
      ((measurable_fst.smul measurable_const).add measurable_snd)
  have e1 : Psi H F = (F.prod ((muLaw (1 / 2)).prod K)).map (fun q => q.2.1 • q.1 + q.2.2) := by
    rw [Psi, Wlaw, ← hKdef, hin,
      ClassA_bind_eq_map_prod F _ (fun (x : Vec d) (p : ℝ × Vec d) => p.1 • x + p.2)
        ((measurable_snd.fst.smul measurable_fst).add measurable_snd.snd)]
    rfl
  have hΦ : Measurable (fun q : Vec d × (ℝ × Vec d) => q.2.1 • q.1 + q.2.2) := by fun_prop
  have hsl : ∀ (c : ℝ) {s : Set (Vec d)}, MeasurableSet s →
      Measurable (fun x : Vec d => K {k | c • x + k ∈ s}) := by
    intro c s hs
    exact measurable_measure_prodMk_left
      (s := {p : Vec d × Vec d | c • p.1 + p.2 ∈ s}) (by
        have : Measurable (fun p : Vec d × Vec d => c • p.1 + p.2) := by fun_prop
        exact this hs)
  ext s hs
  rw [e1, ClassA_convV_eq, Measure.map_apply hΦ hs, Measure.map_apply ClassA_meas_add hs,
    Measure.prod_apply (hΦ hs), Measure.prod_apply (ClassA_meas_add hs)]
  calc ∫⁻ x, ((muLaw (1 / 2)).prod K) (Prod.mk x ⁻¹'
          ((fun q : Vec d × (ℝ × Vec d) => q.2.1 • q.1 + q.2.2) ⁻¹' s)) ∂F
      = ∫⁻ x, ∫⁻ m, K {k | m • x + k ∈ s} ∂(muLaw (1 / 2)) ∂F := by
        refine lintegral_congr fun x => ?_
        rw [Measure.prod_apply (measurable_prodMk_left (hΦ hs))]
        rfl
    _ = ∫⁻ x, (ENNReal.ofReal (7 / 8) * K {k | (0:Vec d) + k ∈ s} +
          ENNReal.ofReal (1 / 8) * K {k | (2:ℝ) • x + k ∈ s}) ∂F := by
        refine lintegral_congr fun x => ?_
        rw [muLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac, lintegral_dirac]
        norm_num
    _ = ENNReal.ofReal (7 / 8) * K {k | (0:Vec d) + k ∈ s} +
          ENNReal.ofReal (1 / 8) * ∫⁻ x, K {k | (2:ℝ) • x + k ∈ s} ∂F := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (hsl 2 hs),
          measure_univ, mul_one]
    _ = ∫⁻ y, K (Prod.mk y ⁻¹' ((fun p : Vec d × Vec d => p.1 + p.2) ⁻¹' s)) ∂(Z6b_mix F) := by
        have hm : Measurable (fun y : Vec d =>
            K (Prod.mk y ⁻¹' ((fun p : Vec d × Vec d => p.1 + p.2) ⁻¹' s))) :=
          measurable_measure_prodMk_left (ClassA_meas_add hs)
        rw [Z6b_mix, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac, lintegral_map hm (Z6b_meas_smul 2)]
        rfl

theorem Z6b_mix_prob {d : ℕ} (F : Measure (Vec d)) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (Z6b_mix F) := by
  constructor
  simp only [Z6b_mix, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem Z6b_mix_int {d : ℕ} (F : Measure (Vec d)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Vec d → E} (hf : Continuous f)
    (hi : Integrable (fun x => f ((2:ℝ) • x)) F) : Integrable f (Z6b_mix F) := by
  refine Integrable.add_measure ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
  rw [integrable_map_measure hf.aestronglyMeasurable (Z6b_meas_smul 2).aemeasurable]
  exact hi

theorem Z6b_mix_integral {d : ℕ} (F : Measure (Vec d)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Vec d → E} (hf : Continuous f)
    (hi : Integrable (fun x => f ((2:ℝ) • x)) F) :
    ∫ x, f x ∂(Z6b_mix F) = (7 / 8 : ℝ) • f 0 + (1 / 8 : ℝ) • ∫ x, f ((2:ℝ) • x) ∂F := by
  have i2 : Integrable f (F.map (fun x : Vec d => (2:ℝ) • x)) := by
    rw [integrable_map_measure hf.aestronglyMeasurable (Z6b_meas_smul 2).aemeasurable]
    exact hi
  rw [Z6b_mix, integral_add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    (i2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_map (Z6b_meas_smul 2).aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]

/-! ## The log-Laplace transform of `L(μX)` and its bound on a larger complex ball -/

/-- `log(⅞ + ⅛ e^{φ(2z)})`. -/
def Z6b_phiM {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  Complex.log (7 / 8 + 1 / 8 * Complex.exp (φ ((2:ℂ) • z)))

theorem Z6b_cnorm2_two {d : ℕ} (z : Fin d → ℂ) : cnorm2 ((2:ℂ) • z) = 2 * cnorm2 z := by
  rw [ClassA_cnorm2_smul]; norm_num

section Std

variable {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} [IsProbabilityMeasure F] {φ : (Fin d → ℂ) → ℂ}

theorem Z6b_two_mem (_hτ : 1 ≤ τ) {z : Fin d → ℂ} (hz : cnorm2 z * (64 * τ) < 1) :
    cnorm2 ((2:ℂ) • z) * τ < 1 := by
  rw [Z6b_cnorm2_two]
  have := ClassA_cnorm2_nonneg z
  nlinarith

theorem Z6b_phiM_small (hτ : 1 ≤ τ) (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F)
    (hcov : ∀ v, covQuad F v = enorm2 v ^ 2)
    (hb : ∀ z, cnorm2 z * τ < 1 → ∀ u v : Vec d,
      ‖iteratedFDeriv ℂ 3 φ z ![ofReal u, ofReal v, ofReal v]‖ ≤ enorm2 u * τ * covQuad F v)
    {z : Fin d → ℂ} (hz : cnorm2 z * (64 * τ) < 1) :
    (7 / 8 + 1 / 8 * Complex.exp (φ ((2:ℂ) • z)) =
      1 + 1 / 8 * (Complex.exp (φ ((2:ℂ) • z)) - 1)) ∧
    ‖1 / 8 * (Complex.exp (φ ((2:ℂ) • z)) - 1)‖ ≤ 3 * cnorm2 z ^ 2 ∧
    3 * cnorm2 z ^ 2 ≤ 1 / 2 := by
  have hZ := ClassA_cnorm2_nonneg z
  have hφ := Z6b_phiX_bound (by linarith) hL hm hcov hb _ (Z6b_two_mem hτ hz)
  rw [Z6b_cnorm2_two] at hφ
  have hZτ : cnorm2 z * τ < 1 / 64 := by nlinarith
  have hZ1 : cnorm2 z < 1 / 64 := by nlinarith
  have h3 : τ * (2 * cnorm2 z) ^ 3 ≤ (2 * cnorm2 z) ^ 2 / 32 := by
    have : τ * (2 * cnorm2 z) ^ 3 = (cnorm2 z * τ) * (8 * cnorm2 z ^ 2) := by ring
    rw [this]
    have : 0 ≤ 8 * cnorm2 z ^ 2 := by positivity
    nlinarith
  have hφ' : ‖φ ((2:ℂ) • z)‖ ≤ 12 * cnorm2 z ^ 2 := by nlinarith
  have hφ1 : ‖φ ((2:ℂ) • z)‖ ≤ 1 := by nlinarith
  have he := Complex.norm_exp_sub_one_le hφ1
  refine ⟨by ring, ?_, by nlinarith⟩
  rw [norm_mul]
  have : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  rw [this]
  nlinarith

theorem Z6b_phiM_slit (hτ : 1 ≤ τ) (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F)
    (hcov : ∀ v, covQuad F v = enorm2 v ^ 2)
    (hb : ∀ z, cnorm2 z * τ < 1 → ∀ u v : Vec d,
      ‖iteratedFDeriv ℂ 3 φ z ![ofReal u, ofReal v, ofReal v]‖ ≤ enorm2 u * τ * covQuad F v)
    {z : Fin d → ℂ} (hz : cnorm2 z * (64 * τ) < 1) :
    7 / 8 + 1 / 8 * Complex.exp (φ ((2:ℂ) • z)) ∈ Complex.slitPlane := by
  obtain ⟨e, h1, h2⟩ := Z6b_phiM_small hτ hL hm hcov hb hz
  rw [e]
  exact Complex.mem_slitPlane_of_norm_lt_one (by linarith)

theorem Z6b_phiM_bound (hτ : 1 ≤ τ) (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F)
    (hcov : ∀ v, covQuad F v = enorm2 v ^ 2)
    (hb : ∀ z, cnorm2 z * τ < 1 → ∀ u v : Vec d,
      ‖iteratedFDeriv ℂ 3 φ z ![ofReal u, ofReal v, ofReal v]‖ ≤ enorm2 u * τ * covQuad F v)
    {z : Fin d → ℂ} (hz : cnorm2 z * (64 * τ) < 1) :
    ‖Z6b_phiM φ z‖ ≤ 5 * cnorm2 z ^ 2 := by
  obtain ⟨e, h1, h2⟩ := Z6b_phiM_small hτ hL hm hcov hb hz
  rw [Z6b_phiM, e]
  have := Complex.norm_log_one_add_half_le_self (h1.trans h2)
  have := sq_nonneg (cnorm2 z)
  linarith

theorem Z6b_phiM_analytic (hτ : 1 ≤ τ) (hL : IsLogLaplace τ F φ) (hm : HasMeanZero F)
    (hcov : ∀ v, covQuad F v = enorm2 v ^ 2)
    (hb : ∀ z, cnorm2 z * τ < 1 → ∀ u v : Vec d,
      ‖iteratedFDeriv ℂ 3 φ z ![ofReal u, ofReal v, ofReal v]‖ ≤ enorm2 u * τ * covQuad F v) :
    AnalyticOnNhd ℂ (Z6b_phiM φ) {z | cnorm2 z * (64 * τ) < 1} := by
  intro z hz
  have h1 : AnalyticAt ℂ (fun z : Fin d → ℂ => (2:ℂ) • z) z := by
    have := ((2:ℂ) • ContinuousLinearMap.id ℂ (Fin d → ℂ)).analyticAt z
    exact this
  have h2 : AnalyticAt ℂ φ ((2:ℂ) • z) := hL.1 _ (Z6b_two_mem hτ hz)
  have h4 : AnalyticAt ℂ (fun z => Complex.exp (φ ((2:ℂ) • z))) z := (h2.comp h1).cexp
  have h5 : AnalyticAt ℂ (fun z => 7 / 8 + 1 / 8 * Complex.exp (φ ((2:ℂ) • z))) z :=
    analyticAt_const.add (analyticAt_const.mul h4)
  exact h5.clog (Z6b_phiM_slit hτ hL hm hcov hb hz)

end Std

/-! ## Cauchy estimate for the third derivative -/

theorem Z6b_step {d : ℕ} (y : Fin d → ℂ) (t : ℂ) (x : Vec d) :
    cnorm2 (y + t • ofReal x) ≤ cnorm2 y + ‖t‖ * enorm2 x := by
  refine (ClassA_cnorm2_add_le _ _).trans ?_
  rw [ClassA_cnorm2_smul, ClassA_cnorm2_ofReal]

theorem Z6b_cauchy3 {d : ℕ} {τ : ℝ} (hτ : 0 < τ) {f : (Fin d → ℂ) → ℂ}
    (han : AnalyticOnNhd ℂ f {y | cnorm2 y * (64 * τ) < 1})
    (hB : ∀ y, cnorm2 y * (64 * τ) < 1 → ‖f y‖ ≤ 5 * cnorm2 y ^ 2)
    (z : Fin d → ℂ) (hz : cnorm2 z * (40000 * τ) < 1) (u v : Vec d) :
    ‖iteratedFDeriv ℂ 3 f z ![ofReal u, ofReal v, ofReal v]‖ ≤
      enorm2 u * (40000 * τ) * (enorm2 v ^ 2 / 2) := by
  have hA0 := ClassA_enorm2_nonneg u
  have hB0 := ClassA_enorm2_nonneg v
  rcases hA0.eq_or_lt with hu | hA
  · rw [ClassA_eq_zero_of_enorm2 hu.symm, ClassA_ofReal_zero,
      ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 3) rfl, norm_zero]
    exact mul_nonneg (mul_nonneg (ClassA_enorm2_nonneg _) (by positivity)) (by positivity)
  rcases hB0.eq_or_lt with hv | hBv
  · rw [ClassA_eq_zero_of_enorm2 hv.symm, ClassA_ofReal_zero,
      ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 3) rfl, norm_zero]
    exact mul_nonneg (mul_nonneg (ClassA_enorm2_nonneg _) (by positivity)) (by positivity)
  set A := enorm2 u with hAdef
  set Bv := enorm2 v with hBdef
  set r0 : ℝ := 1 / (40000 * τ) with hr0
  have hr0p : 0 < r0 := by positivity
  have hr0τ : r0 * τ = 1 / 40000 := by rw [hr0]; field_simp
  set ρ : ℝ := 200 * r0 with hρ
  have hρp : 0 < ρ := by positivity
  have hz' : cnorm2 z ≤ r0 := by
    rw [hr0, le_div_iff₀ (by positivity)]; linarith
  have hV : ∀ y : Fin d → ℂ, cnorm2 y ≤ 601 * r0 → cnorm2 y * (64 * τ) < 1 := by
    intro y hy
    have : cnorm2 y * (64 * τ) ≤ 601 * r0 * (64 * τ) := by gcongr
    have e : 601 * r0 * (64 * τ) = 601 * 64 * (r0 * τ) := by ring
    rw [e, hr0τ] at this
    linarith
  set B0 : ℝ := 5 * (601 * r0) ^ 2 with hB0def
  have P0 : ∀ y : Fin d → ℂ, cnorm2 y ≤ 601 * r0 → ‖f y‖ ≤ B0 := by
    intro y hy
    refine (hB y (hV y hy)).trans ?_
    have := ClassA_cnorm2_nonneg y
    rw [hB0def]
    gcongr
  have hR2 : 0 < ρ / Bv := div_pos hρp hBv
  have hR1 : 0 < ρ / A := div_pos hρp hA
  have hmv : ∀ (y : Fin d → ℂ) (t : ℂ) (c : ℝ), cnorm2 y ≤ c → ‖t‖ ≤ ρ / Bv →
      cnorm2 (y + t • ofReal v) ≤ c + ρ := by
    intro y t c hy ht
    refine (Z6b_step y t v).trans ?_
    have : ‖t‖ * Bv ≤ ρ := by rwa [le_div_iff₀ hBv] at ht
    linarith
  have P1 : ∀ y : Fin d → ℂ, cnorm2 y ≤ 401 * r0 →
      ‖iteratedFDeriv ℂ 1 f y ![ofReal v]‖ ≤ B0 / (ρ / Bv) := by
    intro y hy
    have := Z6b_cauchy_dir han y (ofReal v) 0 ![] hR2
      (fun t ht => hV _ ((hmv y t _ hy ht).trans (by rw [hρ]; linarith)))
      (fun t ht => by
        rw [iteratedFDeriv_zero_apply]
        exact P0 _ ((hmv y t _ hy ht.le).trans (by rw [hρ]; linarith)))
    exact this
  have P2 : ∀ y : Fin d → ℂ, cnorm2 y ≤ 201 * r0 →
      ‖iteratedFDeriv ℂ 2 f y ![ofReal v, ofReal v]‖ ≤ B0 / (ρ / Bv) / (ρ / Bv) := by
    intro y hy
    have := Z6b_cauchy_dir han y (ofReal v) 1 ![ofReal v] hR2
      (fun t ht => hV _ ((hmv y t _ hy ht).trans (by rw [hρ]; linarith)))
      (fun t ht => P1 _ ((hmv y t _ hy ht.le).trans (by rw [hρ]; linarith)))
    exact this
  have P3 : ‖iteratedFDeriv ℂ 3 f z ![ofReal u, ofReal v, ofReal v]‖ ≤
      B0 / (ρ / Bv) / (ρ / Bv) / (ρ / A) := by
    have hmu : ∀ t : ℂ, ‖t‖ ≤ ρ / A → cnorm2 (z + t • ofReal u) ≤ r0 + ρ := by
      intro t ht
      refine (Z6b_step z t u).trans ?_
      have : ‖t‖ * A ≤ ρ := by rwa [le_div_iff₀ hA] at ht
      linarith
    have := Z6b_cauchy_dir han z (ofReal u) 2 ![ofReal v, ofReal v] hR1
      (fun t ht => hV _ ((hmu t ht).trans (by rw [hρ]; linarith)))
      (fun t ht => P2 _ ((hmu t ht.le).trans (by rw [hρ]; linarith)))
    exact this
  have E : B0 / (ρ / Bv) / (ρ / Bv) / (ρ / A) =
      (5 * 601 ^ 2 / 200 ^ 3) * (A * Bv ^ 2) * (40000 * τ) := by
    rw [hB0def, hρ, hr0]
    field_simp
  rw [E] at P3
  refine P3.trans ?_
  have : 0 ≤ A * Bv ^ 2 * (40000 * τ) := by positivity
  nlinarith

/-! ## `L(μX) ∈ A_d(40000 τ)` -/

theorem Z6b_dot_smul_right {d : ℕ} (v : Vec d) (c : ℝ) (x : Vec d) :
    dot v (c • x) = c * dot v x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Z6b_mix_classA {d : ℕ} {τ : ℝ} {F : Measure (Vec d)} (hτ : 1 ≤ τ)
    (hF : StdSummand d τ F) : ClassA d (40000 * τ) (Z6b_mix F) := by
  obtain ⟨⟨-, hP, φ, hL, hb⟩, hm, hc⟩ := hF
  have hcov : ∀ v, covQuad F v = enorm2 v ^ 2 := Z6b_covQuad_id hL hm hc
  have hτ0 : 0 < τ := by linarith
  have hsub : ∀ z : Fin d → ℂ, cnorm2 z * (40000 * τ) < 1 → cnorm2 z * (64 * τ) < 1 := by
    intro z hz
    have := ClassA_cnorm2_nonneg z
    nlinarith
  have hmix := Z6b_mix_prob F
  -- covariance of the mixture
  have hcovM : ∀ v, covQuad (Z6b_mix F) v = enorm2 v ^ 2 / 2 := by
    intro v
    have i1 : Integrable (fun x : Vec d => dot v ((2:ℝ) • x)) F :=
      ((ClassA_int_dot hL v).const_mul 2).congr
        (Eventually.of_forall fun x => (Z6b_dot_smul_right v 2 x).symm)
    have hmean : ∫ x, dot v x ∂(Z6b_mix F) = 0 := by
      rw [Z6b_mix_integral F (ClassA_dot_cont v) i1]
      simp_rw [Z6b_dot_smul_right]
      rw [integral_const_mul, ClassA_mean_dot_zero hL hm v]
      simp [dot]
    have i2 : Integrable (fun x : Vec d => (dot v ((2:ℝ) • x) - 0) ^ 2) F :=
      ((ClassA_int_sq hL v).const_mul 4).congr (Eventually.of_forall fun x => by
        simp only [Z6b_dot_smul_right, sub_zero]; ring)
    unfold covQuad
    rw [hmean, Z6b_mix_integral F (f := fun x => (dot v x - 0) ^ 2)
      (((ClassA_dot_cont v).sub continuous_const).pow 2) i2]
    have e : ∫ x, (dot v ((2:ℝ) • x) - 0) ^ 2 ∂F = 4 * covQuad F v := by
      unfold covQuad
      rw [ClassA_mean_dot_zero hL hm v, ← integral_const_mul]
      congr 1; funext x
      rw [Z6b_dot_smul_right]; ring
    rw [e, hcov]
    simp [dot]
    ring
  refine ⟨by positivity, hmix, Z6b_phiM φ, ⟨(Z6b_phiM_analytic hτ hL hm hcov hb).mono
    (fun z hz => hsub z hz), ?_, fun z hz => ?_⟩, fun z hz u v => ?_⟩
  · simp [Z6b_phiM, hL.2.1]
    norm_num
  · have hz64 := hsub z hz
    have hz2 := Z6b_two_mem hτ hz64
    obtain ⟨iF, eF⟩ := hL.2.2 _ hz2
    have key : ∀ x : Vec d, Complex.exp (∑ i, z i * ((((2:ℝ) • x) i : ℝ) : ℂ)) =
        Complex.exp (∑ i, ((2:ℂ) • z) i * (x i : ℂ)) := by
      intro x; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have iF' : Integrable (fun x : Vec d =>
        Complex.exp (∑ i, z i * ((((2:ℝ) • x) i : ℝ) : ℂ))) F :=
      iF.congr (Eventually.of_forall fun x => (key x).symm)
    refine ⟨Z6b_mix_int F (ClassA_cexp_cont z) iF', ?_⟩
    rw [cLaplace, Z6b_mix_integral F (ClassA_cexp_cont z) iF']
    simp_rw [key]
    rw [Z6b_phiM, Complex.exp_log (Complex.slitPlane_ne_zero
      (Z6b_phiM_slit hτ hL hm hcov hb hz64))]
    change _ = _ + (1 / 8 : ℝ) • cLaplace F ((2:ℂ) • z)
    rw [← eF]
    simp [Complex.real_smul]
  · rw [hcovM]
    exact Z6b_cauchy3 hτ0 (Z6b_phiM_analytic hτ hL hm hcov hb)
      (fun y hy => Z6b_phiM_bound hτ hL hm hcov hb hy) z hz u v

/-! ## The `C^∞` density of `Ψ(F)` -/

/-- the density `k(x) = ∏ w(x_i)` of `L(K)`. -/
def Z6b_kd (H : SmoothH) {d : ℕ} (x : Vec d) : ℝ := ∏ i, H.w (x i)

theorem Z6b_kd_nonneg (H : SmoothH) {d : ℕ} (x : Vec d) : 0 ≤ Z6b_kd H x :=
  Finset.prod_nonneg fun _ _ => H.nonneg _

theorem Z6b_kd_smooth (H : SmoothH) (d : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Z6b_kd H (d := d)) :=
  contDiff_prod fun i _ => H.smooth.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)

theorem Z6b_kd_cont (H : SmoothH) (d : ℕ) : Continuous (Z6b_kd H (d := d)) :=
  (Z6b_kd_smooth H d).continuous

theorem Z6b_kd_hcs (H : SmoothH) (d : ℕ) : HasCompactSupport (Z6b_kd H (d := d)) := by
  refine HasCompactSupport.intro
    (isCompact_univ_pi fun _ => isCompact_Icc (a := (-1:ℝ)) (b := 1)) fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) (H.support _ ?_)
  simp only [Set.mem_Icc, not_and_or, not_le] at hi
  rcases hi with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact h

theorem Z6b_klaw_density (H : SmoothH) (d : ℕ) :
    Klaw H d = volume.withDensity (fun x => ENNReal.ofReal (Z6b_kd H x)) := by
  unfold Klaw
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hint : ∀ i, Integrable ((s i).indicator H.w) := fun i => (Z6a_wint H).indicator (hs i)
  have hnn : ∀ i y, 0 ≤ (s i).indicator H.w y := fun i y =>
    Set.indicator_nonneg (fun y _ => H.nonneg y) y
  have e1 : ∀ x : Vec d, (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (Z6b_kd H x)) x =
      ENNReal.ofReal (∏ i, (s i).indicator H.w (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [e1]
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun i => (s i).indicator H.w) hint)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => hnn i _),
    integral_fintype_prod_eq_prod (f := fun i => (s i).indicator H.w),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hnn i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [SmoothH.law, withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hint i)
    (ae_of_all _ (hnn i)), ← lintegral_indicator (hs i)]
  congr 1
  funext y
  by_cases hy : y ∈ s i <;> simp [hy]

theorem Z6b_conv_density (H : SmoothH) {d : ℕ} (M : Measure (Vec d)) [IsFiniteMeasure M] :
    convV M (Klaw H d) =
      volume.withDensity (fun x => ENNReal.ofReal (∫ y, Z6b_kd H (x - y) ∂M)) := by
  obtain ⟨C, hC⟩ := (Z6b_kd_cont H d).bounded_above_of_compact_support (Z6b_kd_hcs H d)
  have hcont := Z6b_kd_cont H d
  have hint : ∀ x : Vec d, Integrable (fun y => Z6b_kd H (x - y)) M := fun x =>
    (integrable_const C).mono' (hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y => hC _)
  have hKP : IsProbabilityMeasure (Klaw H d) := by unfold Klaw; infer_instance
  ext s hs
  rw [ClassA_convV_eq, Measure.map_apply ClassA_meas_add hs,
    Measure.prod_apply (ClassA_meas_add hs), withDensity_apply _ hs]
  have step : ∀ y : Vec d, Klaw H d (Prod.mk y ⁻¹' ((fun p : Vec d × Vec d => p.1 + p.2) ⁻¹' s)) =
      ∫⁻ x in s, ENNReal.ofReal (Z6b_kd H (x - y)) := by
    intro y
    have hmeas : MeasurableSet (Prod.mk y ⁻¹' ((fun p : Vec d × Vec d => p.1 + p.2) ⁻¹' s)) :=
      measurable_prodMk_left (ClassA_meas_add hs)
    rw [Z6b_klaw_density H d, withDensity_apply _ hmeas, ← lintegral_indicator hmeas,
      ← lintegral_indicator hs]
    conv_rhs => rw [← lintegral_add_left_eq_self _ y]
    congr 1
    funext k
    by_cases hk : y + k ∈ s
    · rw [Set.indicator_of_mem (show k ∈ Prod.mk y ⁻¹' ((fun p : Vec d × Vec d => p.1 + p.2) ⁻¹' s)
        from hk), Set.indicator_of_mem hk, add_sub_cancel_left]
    · rw [Set.indicator_of_notMem (show k ∉ Prod.mk y ⁻¹' ((fun p : Vec d × Vec d => p.1 + p.2) ⁻¹' s)
        from hk), Set.indicator_of_notMem hk]
  rw [lintegral_congr fun y => step y, lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hint x)
      (ae_of_all _ fun y => Z6b_kd_nonneg H _)).symm
  · exact ((hcont.comp (continuous_snd.sub continuous_fst)).measurable.ennreal_ofReal).aemeasurable

theorem Z6b_density_smooth (H : SmoothH) {d : ℕ} (M : Measure (Vec d)) [IsFiniteMeasure M] :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∫ y, Z6b_kd H (x - y) ∂M) := by
  have h := (Z6b_kd_hcs H d).contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (f := fun _ : Vec d => (1 : ℝ)) (μ := M) (n := ⊤) (locallyIntegrable_const 1)
    (Z6b_kd_smooth H d)
  convert h using 1
  funext x
  rw [convolution_def]
  simp

/-! ## Claim (6.14) and (6.15) -/

theorem Z6b_psi_classA (H : SmoothH) {c : ℝ} (hK : ∀ d, ClassA d c (Klaw H d)) {d : ℕ} {τ : ℝ}
    {F : Measure (Vec d)} (hτ : 1 ≤ τ) (hF : StdSummand d τ F) :
    ClassA d (max c 40000 * τ) (Psi H F) := by
  have := hF.1.2.1
  have hc : 0 ≤ c := (hK 0).1
  rw [Z6b_psi_eq H F]
  refine classA_conv _ _ _ _ (classA_mono _ _ _ _ ?_ (Z6b_mix_classA hτ hF))
    (classA_mono _ _ _ _ ?_ (hK d))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · calc c ≤ max c 40000 := le_max_left _ _
      _ = max c 40000 * 1 := (mul_one _).symm
      _ ≤ max c 40000 * τ := mul_le_mul_of_nonneg_left hτ (by positivity)

/-- **Claim (6.14)** (p. 71) together with **(6.15)**: `L(K) ∈ A_d(c₁₄)`,
`Ψ(L(X)) ∈ A_d(c₁₅ τ)` (`c₁₅ ≥ 1`) with a `C^∞` density, and sums of independent `Ψ`-type
vectors stay in `A_d(c₁₅ τ)`.

FAITHFULNESS NOTE: as in Def. 6.3, `X` has mean 0 and covariance `I` (`StdSummand`);
constants depend on the fixed `H`. -/
theorem _root_.Zaitsev.claim_6_14 :
    ∀ H : SmoothH, ∃ c₁₄ c₁₅ : ℝ, 0 < c₁₄ ∧ 1 ≤ c₁₅ ∧
      (∀ d : ℕ, ClassA d c₁₄ (Klaw H d)) ∧
      (∀ (d : ℕ) (τ : ℝ) (F : Measure (Vec d)), 1 ≤ τ → StdSummand d τ F →
        ClassA d (c₁₅ * τ) (Psi H F) ∧
        ∃ p : Vec d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p ∧ (∀ x, 0 ≤ p x) ∧
          Psi H F = volume.withDensity (fun x => ENNReal.ofReal (p x))) ∧
      (∀ (d : ℕ) (τ : ℝ) (m : ℕ) (G : Fin m → Measure (Vec d)), 1 ≤ τ →
        (∀ i, ∃ F, StdSummand d τ F ∧ G i = Psi H F) → ClassA d (c₁₅ * τ) (sumLaw G)) := by
  intro H
  obtain ⟨c, hc, hK⟩ := Z6b_klaw_classA H
  refine ⟨c, max c 40000, hc, le_max_of_le_right (by norm_num), hK,
    fun d τ F hτ hF => ⟨Z6b_psi_classA H hK hτ hF, ?_⟩, fun d τ m G hτ hG => ?_⟩
  · have := hF.1.2.1
    have := Z6b_mix_prob F
    refine ⟨fun x => ∫ y, Z6b_kd H (x - y) ∂(Z6b_mix F), Z6b_density_smooth H _,
      fun x => integral_nonneg fun y => Z6b_kd_nonneg H _, ?_⟩
    rw [Z6b_psi_eq H F, Z6b_conv_density H]
  · refine ClassA_sumLaw (by positivity) m G fun i => ?_
    obtain ⟨F, hF, hG⟩ := hG i
    rw [hG]
    exact Z6b_psi_classA H hK hτ hF

end Zaitsev.Proved
