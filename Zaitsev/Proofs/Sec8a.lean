import Zaitsev.Proofs.Sec6c

/-!
# Zaitsev (1998), Section 8, part a: the construction (8.8) and Claim 8.0

* `Z8a_psi_ac`: `Ψ(E) ≪ volume` for every probability law `E`.
* locality of the dyadic scheme and of the §8 construction (`Z8a_schemeU_congr`, `Z8a_Xt_congr`);
* the shift of the §8 data by one level (`Z8a_shift`, `Z8a_Xt_shift`), i.e. the paper's
  "good coordination" (p. 99): the construction for `2^N` vectors restricted to block starts is the
  construction for `2^{N-p}` vectors started from `Y_*`;
* the splitting of a product law into block starts and the rest (`Z8a_unblk_law`);
* `claim_8_0` (and measurability of the §8 map).

Helper lemmas are prefixed `Z8a_`.  See `Sec8_plan.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

variable {d : ℕ}

/-! ## `Ψ(E)` is absolutely continuous -/

theorem Z8a_klaw_ac (H : SmoothH) (d : ℕ) : Klaw H d ≪ volume := by
  unfold Klaw SmoothH.law
  exact Z6c_ac_pi d _ _ fun _ => withDensity_absolutelyContinuous _ _

theorem Z8a_psi_ac (H : SmoothH) (E : Measure (Vec d)) [IsProbabilityMeasure E] :
    Psi H E ≪ volume := by
  have hKP : IsProbabilityMeasure (Klaw H d) := by unfold Klaw; infer_instance
  rw [Z6b_psi_eq H E, ClassA_convV_eq]
  exact Measure.conv_absolutelyContinuous (μ := Z6b_mix E) (Z8a_klaw_ac H d)

/-! ## Locality of the dyadic scheme -/

theorem Z8a_blockSum_congr {N : ℕ} {y y' : ℕ → Vec d} (h : ∀ i < 2 ^ N, y i = y' i)
    {m l : ℕ} (hl : (l + 1) * 2 ^ m ≤ 2 ^ N) : blockSum y m l = blockSum y' m l := by
  unfold blockSum
  refine Finset.sum_congr rfl fun i hi => h i ?_
  rw [Finset.mem_Ico] at hi
  exact lt_of_lt_of_le hi.2 hl

theorem Z8a_schemeU_congr (SG SF : CDFSystem d) (N : ℕ) {y y' : ℕ → Vec d}
    (h : ∀ i < 2 ^ N, y i = y' i) : ∀ t, t ≤ N → ∀ k, k < 2 ^ t →
      schemeU SG SF N y t k = schemeU SG SF N y' t k := by
  intro t
  induction t with
  | zero =>
    intro _ k _
    simp only [schemeU]
    rw [Z8a_blockSum_congr h (by simp)]
  | succ t ih =>
    intro ht k hk
    have hk2 : k / 2 < 2 ^ t := by rw [pow_succ] at hk; omega
    have hb : (k / 2 + 1) * 2 ^ (N - t) ≤ 2 ^ N := by
      calc (k / 2 + 1) * 2 ^ (N - t) ≤ 2 ^ t * 2 ^ (N - t) := Nat.mul_le_mul_right _ hk2
        _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ (N - t) = 2 * 2 ^ (N - t - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hb2 : ∀ l, l ≤ 2 * (k / 2) + 1 → (l + 1) * 2 ^ (N - t - 1) ≤ 2 ^ N := by
      intro l hl
      calc (l + 1) * 2 ^ (N - t - 1) ≤ (2 * (k / 2) + 2) * 2 ^ (N - t - 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (k / 2 + 1) * 2 ^ (N - t) := by rw [h2]; ring
        _ ≤ 2 ^ N := hb
    simp only [schemeU]
    unfold blockDiff
    rw [ih (by omega) (k / 2) hk2, Z8a_blockSum_congr h hb,
      Z8a_blockSum_congr h (hb2 (2 * (k / 2) + 1) le_rfl),
      Z8a_blockSum_congr h (hb2 (2 * (k / 2)) (by omega))]

theorem Z8a_schemeX_congr (SG SF : CDFSystem d) (N : ℕ) {y y' : ℕ → Vec d}
    (h : ∀ i < 2 ^ N, y i = y' i) {i : ℕ} (hi : i < 2 ^ N) :
    schemeX SG SF N y i = schemeX SG SF N y' i :=
  Z8a_schemeU_congr SG SF N h N le_rfl i hi

/-! ## Shifting the §8 data by one level -/

/-- the §8 data for `2^{N-p}` vectors started from `Y_*` (levels shifted by one). -/
abbrev Z8a_shift (D : S8Data d) : S8Data d :=
  ⟨fun l => D.SG (l + 1), fun l => D.SF (l + 1), D.N - D.p, D.p, D.K - 1⟩

theorem Z8a_sub_eq (D : S8Data d) (l : ℕ) :
    D.N - (l + 1) * D.p = (Z8a_shift D).N - l * (Z8a_shift D).p := by
  simp only [Z8a_shift]; rw [Nat.sub_sub]; congr 1; ring

theorem Z8a_Ylev_shift (D : S8Data d) (y : ℕ → Vec d) :
    ∀ l, D.Ylev y (l + 1) = (Z8a_shift D).Ylev (D.Ylev y 1) l := by
  intro l
  induction l with
  | zero => rfl
  | succ l ih =>
    funext k
    show schemeX (D.SG (l + 1)) (D.SF (l + 1)) (D.N - (l + 1) * D.p) (D.Ylev y (l + 1))
        (k * 2 ^ D.p) =
      schemeX ((Z8a_shift D).SG l) ((Z8a_shift D).SF l) ((Z8a_shift D).N - l * (Z8a_shift D).p)
        ((Z8a_shift D).Ylev (D.Ylev y 1) l) (k * 2 ^ (Z8a_shift D).p)
    rw [Z8a_sub_eq, ih]

theorem Z8a_Zlev_shift (D : S8Data d) (y : ℕ → Vec d) (l : ℕ) :
    D.Zlev y (l + 1) = (Z8a_shift D).Zlev (D.Ylev y 1) l := by
  show schemeX (D.SG (l + 1)) (D.SF (l + 1)) (D.N - (l + 1) * D.p) (D.Ylev y (l + 1)) =
    schemeX ((Z8a_shift D).SG l) ((Z8a_shift D).SF l) ((Z8a_shift D).N - l * (Z8a_shift D).p)
      ((Z8a_shift D).Ylev (D.Ylev y 1) l)
  rw [Z8a_sub_eq, Z8a_Ylev_shift]

theorem Z8a_find_congr {p q : ℕ → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    (hp : ∃ n, p n) (hq : ∃ n, q n) (h : ∀ n, p n ↔ q n) : Nat.find hp = Nat.find hq :=
  le_antisymm (Nat.find_mono fun n hn => (h n).2 hn) (Nat.find_mono fun n hn => (h n).1 hn)

theorem Z8a_find_eq_zero {p : ℕ → Prop} {_ : DecidablePred p} (hp : ∃ n, p n) (h0 : p 0) :
    Nat.find hp = 0 := (Nat.find_eq_zero hp).2 h0

theorem Z8a_find_succ {p q : ℕ → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    (hp : ∃ n, p n) (hq : ∃ n, q n) (h0 : ¬ p 0) (h : ∀ n, p (n + 1) ↔ q n) :
    Nat.find hp = Nat.find hq + 1 := by
  have h2 : ∃ n, p (n + 1) := by obtain ⟨n, hn⟩ := hq; exact ⟨n, (h n).2 hn⟩
  rw [Nat.find_comp_succ hp h2 h0]
  congr 1
  exact Z8a_find_congr h2 hq h

theorem Z8a_level_zero (D : S8Data d) {r : ℕ} (h : D.K = 0 ∨ ¬ 2 ^ D.p ∣ r) : D.level r = 0 := by
  unfold S8Data.level
  refine Z8a_find_eq_zero _ ?_
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using h)

theorem Z8a_level_shift (D : S8Data d) (hK : 1 ≤ D.K) {r : ℕ} (hr : 2 ^ D.p ∣ r) :
    D.level r = (Z8a_shift D).level (r / 2 ^ D.p) + 1 := by
  unfold S8Data.level
  have h0 : ¬ (0 = D.K ∨ ¬ 2 ^ ((0 + 1) * D.p) ∣ r) := by
    push Not; exact ⟨by omega, by simpa using hr⟩
  have hiff : ∀ n, ((n + 1) = D.K ∨ ¬ 2 ^ ((n + 1 + 1) * D.p) ∣ r) ↔
      (n = (Z8a_shift D).K ∨ ¬ 2 ^ ((n + 1) * (Z8a_shift D).p) ∣ r / 2 ^ D.p) := by
    intro n
    simp only [Z8a_shift]
    have e : 2 ^ ((n + 1 + 1) * D.p) = 2 ^ D.p * 2 ^ ((n + 1) * D.p) := by
      rw [← pow_add]; congr 1; ring
    rw [e, Nat.dvd_div_iff_mul_dvd hr]
    constructor
    · rintro (h | h)
      · left; omega
      · right; exact h
    · rintro (h | h)
      · left; omega
      · right; exact h
  exact Z8a_find_succ _ _ h0 hiff

theorem Z8a_Xt_shift (D : S8Data d) (hK : 1 ≤ D.K) (y : ℕ → Vec d) (r : ℕ) :
    D.Xt y r = if 2 ^ D.p ∣ r then (Z8a_shift D).Xt (D.Ylev y 1) (r / 2 ^ D.p)
      else D.Zlev y 0 r := by
  split_ifs with hr
  · unfold S8Data.Xt
    rw [Z8a_level_shift D hK hr, Z8a_Zlev_shift]
    congr 1
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    simp only [Z8a_shift]
    congr 2; ring
  · unfold S8Data.Xt
    rw [Z8a_level_zero D (Or.inr hr)]
    simp

theorem Z8a_Xt_zero (D : S8Data d) (hK : D.K = 0) (y : ℕ → Vec d) (r : ℕ) :
    D.Xt y r = schemeX (D.SG 0) (D.SF 0) D.N y r := by
  unfold S8Data.Xt
  rw [Z8a_level_zero D (Or.inl hK)]
  simp [S8Data.Zlev, S8Data.Ylev]

theorem Z8a_Ylev_one (D : S8Data d) (y : ℕ → Vec d) (k : ℕ) :
    D.Ylev y 1 k = schemeX (D.SG 0) (D.SF 0) D.N y (k * 2 ^ D.p) := by
  simp [S8Data.Ylev]

theorem Z8a_Zlev_zero (D : S8Data d) (y : ℕ → Vec d) :
    D.Zlev y 0 = schemeX (D.SG 0) (D.SF 0) D.N y := by
  simp [S8Data.Zlev, S8Data.Ylev]

theorem Z8a_div_lt {N p r : ℕ} (hp : p ≤ N) (hr : r < 2 ^ N) : r / 2 ^ p < 2 ^ (N - p) := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hp]; exact hr

theorem Z8a_mul_lt {N p k : ℕ} (hp : p ≤ N) (hk : k < 2 ^ (N - p)) : k * 2 ^ p < 2 ^ N := by
  calc k * 2 ^ p < 2 ^ (N - p) * 2 ^ p := Nat.mul_lt_mul_of_pos_right hk (by positivity)
    _ = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hp]

theorem Z8a_p_le (D : S8Data d) (hK : 1 ≤ D.K) (hKN : D.K * D.p ≤ D.N) : D.p ≤ D.N :=
  le_trans (Nat.le_mul_of_pos_left _ hK) hKN

theorem Z8a_shift_KN (D : S8Data d) (hKN : D.K * D.p ≤ D.N) :
    (Z8a_shift D).K * (Z8a_shift D).p ≤ (Z8a_shift D).N := by
  simp only [Z8a_shift]
  rcases Nat.eq_zero_or_pos D.K with h | h
  · simp [h]
  · have : (D.K - 1) * D.p + D.p = D.K * D.p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
    omega

/-- locality of the §8 construction. -/
theorem Z8a_Xt_congr : ∀ K (D : S8Data d), D.K = K → D.K * D.p ≤ D.N →
    ∀ y y' : ℕ → Vec d, (∀ i < 2 ^ D.N, y i = y' i) → ∀ r < 2 ^ D.N, D.Xt y r = D.Xt y' r := by
  intro K
  induction K with
  | zero =>
    intro D hK _ y y' h r hr
    rw [Z8a_Xt_zero D hK, Z8a_Xt_zero D hK]
    exact Z8a_schemeX_congr _ _ _ h hr
  | succ K ih =>
    intro D hK hKN y y' h r hr
    have hK1 : 1 ≤ D.K := by omega
    have hp := Z8a_p_le D hK1 hKN
    rw [Z8a_Xt_shift D hK1, Z8a_Xt_shift D hK1]
    split_ifs with hdr
    · refine ih (Z8a_shift D) (by simp only [Z8a_shift]; omega) (Z8a_shift_KN D hKN) _ _
        (fun i hi => ?_) _ (Z8a_div_lt hp hr)
      rw [Z8a_Ylev_one, Z8a_Ylev_one]
      exact Z8a_schemeX_congr _ _ _ h (Z8a_mul_lt hp hi)
    · rw [Z8a_Zlev_zero, Z8a_Zlev_zero]
      exact Z8a_schemeX_congr _ _ _ h hr

/-! ## Splitting a product law into block starts and the rest -/

section Split

variable {V : Type*} [MeasurableSpace V]

/-- reassemble a family from its block starts `a` and the rest of `b`. -/
def Z8a_unblk {N p : ℕ} (hp : p ≤ N) (q : (Fin (2 ^ (N - p)) → V) × (Fin (2 ^ N) → V)) :
    Fin (2 ^ N) → V :=
  fun r => if 2 ^ p ∣ (r : ℕ) then q.1 ⟨r / 2 ^ p, Z8a_div_lt hp r.2⟩ else q.2 r

/-- the block starts of a family. -/
def Z8a_sub {N p : ℕ} (hp : p ≤ N) (z : Fin (2 ^ N) → V) : Fin (2 ^ (N - p)) → V :=
  fun k => z ⟨k * 2 ^ p, Z8a_mul_lt hp k.2⟩

theorem Z8a_measurable_unblk {N p : ℕ} (hp : p ≤ N) : Measurable (Z8a_unblk (V := V) hp) := by
  refine measurable_pi_iff.2 fun r => ?_
  unfold Z8a_unblk
  by_cases h : 2 ^ p ∣ (r : ℕ)
  · simp only [h, if_true]; exact (measurable_pi_apply _).comp measurable_fst
  · simp only [h, if_false]; exact (measurable_pi_apply _).comp measurable_snd

theorem Z8a_measurable_sub {N p : ℕ} (hp : p ≤ N) : Measurable (Z8a_sub (V := V) hp) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem Z8a_sub_unblk {N p : ℕ} (hp : p ≤ N) (a : Fin (2 ^ (N - p)) → V) (b : Fin (2 ^ N) → V) :
    Z8a_sub hp (Z8a_unblk hp (a, b)) = a := by
  funext k
  simp only [Z8a_sub, Z8a_unblk]
  rw [if_pos (Dvd.intro_left _ rfl)]
  congr 1
  exact Fin.ext (Nat.mul_div_cancel _ (by positivity))

theorem Z8a_unblk_unblk {N p : ℕ} (hp : p ≤ N) (a c : Fin (2 ^ (N - p)) → V)
    (b : Fin (2 ^ N) → V) : Z8a_unblk hp (c, Z8a_unblk hp (a, b)) = Z8a_unblk hp (c, b) := by
  funext r
  simp only [Z8a_unblk]
  split_ifs <;> rfl

theorem Z8a_unblk_law {N p : ℕ} (hp : p ≤ N) (A B : ℕ → Measure V)
    [∀ k, IsProbabilityMeasure (A k)] [∀ k, IsProbabilityMeasure (B k)] :
    ((Measure.pi fun k : Fin (2 ^ (N - p)) => A k).prod
        (Measure.pi fun r : Fin (2 ^ N) => B r)).map (Z8a_unblk hp) =
      Measure.pi fun r : Fin (2 ^ N) => if 2 ^ p ∣ (r : ℕ) then A (r / 2 ^ p) else B r := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (Z8a_measurable_unblk hp) (MeasurableSet.univ_pi hs)]
  have hpre : Z8a_unblk hp ⁻¹' (univ.pi s) =
      (univ.pi fun k : Fin (2 ^ (N - p)) => s ⟨k * 2 ^ p, Z8a_mul_lt hp k.2⟩) ×ˢ
        (univ.pi fun r : Fin (2 ^ N) => if 2 ^ p ∣ (r : ℕ) then univ else s r) := by
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro hw
      refine ⟨fun k => ?_, fun r => ?_⟩
      · have := hw ⟨k * 2 ^ p, Z8a_mul_lt hp k.2⟩
        simp only [Z8a_unblk] at this
        rw [if_pos (Dvd.intro_left _ rfl)] at this
        have ea : ∀ i : Fin (2 ^ (N - p)), (i : ℕ) = k → a i = a k := fun i hi => by
          rw [Fin.ext hi]
        rw [ea _ (Nat.mul_div_cancel _ (by positivity))] at this
        exact this
      · split_ifs with h
        · exact mem_univ _
        · have := hw r
          simp only [Z8a_unblk, h, if_false] at this
          exact this
    · rintro ⟨h1, h2⟩ r
      by_cases h : 2 ^ p ∣ (r : ℕ)
      · simp only [Z8a_unblk, h, if_true]
        have := h1 ⟨r / 2 ^ p, Z8a_div_lt hp r.2⟩
        have key : ∀ i : Fin (2 ^ N), (i : ℕ) = r → s i = s r := fun i hi => by rw [Fin.ext hi]
        rw [key _ (Nat.div_mul_cancel h)] at this
        exact this
      · have := h2 r
        simp only [h, if_false] at this
        simp only [Z8a_unblk, h, if_false]
        exact this
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have e2 : ∀ r : Fin (2 ^ N), B r (if 2 ^ p ∣ (r : ℕ) then univ else s r) =
      if 2 ^ p ∣ (r : ℕ) then 1 else B r (s r) := by
    intro r; split_ifs <;> simp
  have e3 : ∀ r : Fin (2 ^ N), (if 2 ^ p ∣ (r : ℕ) then A (r / 2 ^ p) else B r) (s r) =
      if 2 ^ p ∣ (r : ℕ) then A (r / 2 ^ p) (s r) else B r (s r) := by
    intro r; split_ifs <;> rfl
  simp_rw [e2, e3]
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, one_mul]
  congr 1
  refine Finset.prod_nbij' (fun k => ⟨k * 2 ^ p, Z8a_mul_lt hp k.2⟩)
    (fun r => ⟨r / 2 ^ p, Z8a_div_lt hp r.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Dvd.intro_left _ rfl
  · intro r _; exact Finset.mem_univ _
  · intro k _; exact Fin.ext (Nat.mul_div_cancel _ (by positivity))
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Fin.ext (Nat.div_mul_cancel hr)
  · intro k _
    simp only
    rw [Nat.mul_div_cancel _ (by positivity)]

end Split

/-! ## Claim 8.0 -/

theorem Z8a_measurable_schemeMap {N : ℕ} {SG SF : CDFSystem d} (hG : ZQ_Good N SG)
    (hF : ZQ_Good N SF) : Measurable (schemeMap SG SF N) :=
  measurable_pi_iff.2 fun r => ZQ_measurable_schemeU hG hF (fun y : Fin (2 ^ N) → Vec d => ext0 y)
    (fun i => ZQ_measurable_ext0 i) N le_rfl r r.2

theorem Z8a_e0 (D : S8Data d) : D.N - 0 * D.p = D.N := by simp

/-- Claim 8.0 together with the measurability of the §8 map, by induction on the number `K` of
mixed levels. -/
theorem Z8a_main (H : SmoothH) : ∀ K (D : S8Data d) (F E : ℕ → Measure (Vec d)), D.K = K →
    1 ≤ D.p → D.K * D.p ≤ D.N →
    (∀ k, IsProbabilityMeasure (F k)) → (∀ k, IsProbabilityMeasure (E k)) → D.Valid H F E →
    Measurable D.map ∧ (piLaws D.N fun k => Psi H (E k)).map D.map = piLaws D.N F := by
  intro K
  induction K with
  | zero =>
    intro D F E hK hp hKN hF hE hV
    obtain ⟨hSG, hSF⟩ := hV 0 (by omega)
    have hsrc : D.srcLaw H E 0 = fun k => Psi H (E k) := by funext k; simp [S8Data.srcLaw]
    have htgt : D.tgtLaw H F E 0 = F := by funext k; simp [S8Data.tgtLaw, hK]
    rw [Z8a_e0, hsrc] at hSG
    rw [Z8a_e0, htgt] at hSF
    have hmap : D.map = schemeMap (D.SG 0) (D.SF 0) D.N := by
      funext y r
      simp only [S8Data.map, schemeMap, restr]
      rw [Z8a_Xt_zero D hK]
    have hPs : ∀ k, IsProbabilityMeasure (Psi H (E k)) := fun k => by
      haveI := hE k; infer_instance
    refine ⟨?_, ?_⟩
    · rw [hmap]; exact Z8a_measurable_schemeMap (ZQ_good_of hSG) (ZQ_good_of hSF)
    · rw [hmap]
      exact claim_5_0 d D.N F _ hF hPs (fun k => by haveI := hE k; exact Z8a_psi_ac H (E k))
        _ _ hSF hSG
  | succ K ih =>
    intro D F E hK hp hKN hF hE hV
    have hK1 : 1 ≤ D.K := by omega
    have hpN := Z8a_p_le D hK1 hKN
    let F' : ℕ → Measure (Vec d) := fun k => F (k * 2 ^ D.p)
    let E' : ℕ → Measure (Vec d) := fun k => E (k * 2 ^ D.p)
    have hV' : (Z8a_shift D).Valid H F' E' := by
      intro l hl
      have hl' : l + 1 ≤ D.K := by simp only [Z8a_shift] at hl; omega
      obtain ⟨h1, h2⟩ := hV (l + 1) hl'
      rw [Z8a_sub_eq] at h1 h2
      have e : ∀ k, k * 2 ^ ((l + 1) * D.p) = k * 2 ^ (l * D.p) * 2 ^ D.p := by
        intro k; rw [mul_assoc, ← pow_add]; congr 2; ring
      have es : D.srcLaw H E (l + 1) = (Z8a_shift D).srcLaw H E' l := by
        funext k; simp only [S8Data.srcLaw, Z8a_shift, E', e]
      have hc : (l + 1 < D.K) ↔ (l < D.K - 1) := by omega
      have et : D.tgtLaw H F E (l + 1) = (Z8a_shift D).tgtLaw H F' E' l := by
        funext k; simp only [S8Data.tgtLaw, E', F', e, hc]
      rw [es] at h1
      rw [et] at h2
      exact ⟨h1, h2⟩
    have hF' : ∀ k, IsProbabilityMeasure (F' k) := fun k => hF _
    have hE' : ∀ k, IsProbabilityMeasure (E' k) := fun k => hE _
    obtain ⟨hm', hl'⟩ := ih (Z8a_shift D) F' E' (by simp only [Z8a_shift]; omega) hp
      (Z8a_shift_KN D hKN) hF' hE' hV'
    obtain ⟨hSG, hSF⟩ := hV 0 (by omega)
    have hsrc : D.srcLaw H E 0 = fun k => Psi H (E k) := by funext k; simp [S8Data.srcLaw]
    rw [Z8a_e0, hsrc] at hSG
    rw [Z8a_e0] at hSF
    have hPs : ∀ k, IsProbabilityMeasure (Psi H (E k)) := fun k => by
      haveI := hE k; infer_instance
    have hT : ∀ k, IsProbabilityMeasure (D.tgtLaw H F E 0 k) := by
      intro k; simp only [S8Data.tgtLaw]; split_ifs
      · exact hPs _
      · exact hF _
    have h50 := claim_5_0 d D.N (D.tgtLaw H F E 0) (fun k => Psi H (E k)) hT hPs
      (fun k => by haveI := hE k; exact Z8a_psi_ac H (E k)) (D.SF 0) (D.SG 0) hSF hSG
    have hS0 : Measurable (schemeMap (D.SG 0) (D.SF 0) D.N) :=
      Z8a_measurable_schemeMap (ZQ_good_of hSG) (ZQ_good_of hSF)
    let G : (Fin (2 ^ D.N) → Vec d) → (Fin (2 ^ D.N) → Vec d) := fun z =>
      Z8a_unblk hpN ((Z8a_shift D).map (Z8a_sub hpN z), z)
    have hG : Measurable G :=
      (Z8a_measurable_unblk hpN).comp ((hm'.comp (Z8a_measurable_sub hpN)).prodMk measurable_id)
    have hmap : D.map = G ∘ schemeMap (D.SG 0) (D.SF 0) D.N := by
      funext y r
      simp only [S8Data.map, restr, Function.comp, G, Z8a_unblk]
      rw [Z8a_Xt_shift D hK1]
      split_ifs with hr
      · refine Z8a_Xt_congr _ (Z8a_shift D) rfl (Z8a_shift_KN D hKN) _ _ (fun i hi => ?_) _
          (Z8a_div_lt hpN r.2)
        rw [Z8a_Ylev_one]
        have hi' : i < 2 ^ (D.N - D.p) := hi
        rw [show ext0 (Z8a_sub hpN (schemeMap (D.SG 0) (D.SF 0) D.N y)) i =
          Z8a_sub hpN (schemeMap (D.SG 0) (D.SF 0) D.N y) ⟨i, hi'⟩ from dif_pos hi']
        rfl
      · rw [Z8a_Zlev_zero]
        simp only [schemeMap, restr, ext0]
    refine ⟨hmap ▸ hG.comp hS0, ?_⟩
    rw [hmap, ← Measure.map_map hG hS0, h50]
    haveI := hT
    have hsplitT : piLaws D.N (D.tgtLaw H F E 0) =
        ((Measure.pi fun k : Fin (2 ^ (D.N - D.p)) => D.tgtLaw H F E 0 (k * 2 ^ D.p)).prod
          (Measure.pi fun r : Fin (2 ^ D.N) => D.tgtLaw H F E 0 r)).map (Z8a_unblk hpN) := by
      rw [Z8a_unblk_law hpN (fun k => D.tgtLaw H F E 0 (k * 2 ^ D.p)) (D.tgtLaw H F E 0)]
      unfold piLaws
      congr 1; funext r
      split_ifs with h
      · rw [Nat.div_mul_cancel h]
      · rfl
    rw [hsplitT, Measure.map_map hG (Z8a_measurable_unblk hpN)]
    have hcomp : G ∘ Z8a_unblk hpN = Z8a_unblk hpN ∘ Prod.map (Z8a_shift D).map id := by
      funext q
      obtain ⟨a, b⟩ := q
      show Z8a_unblk hpN ((Z8a_shift D).map (Z8a_sub hpN (Z8a_unblk hpN (a, b))),
        Z8a_unblk hpN (a, b)) = Z8a_unblk hpN ((Z8a_shift D).map a, b)
      rw [Z8a_sub_unblk, Z8a_unblk_unblk]
    rw [hcomp, ← Measure.map_map (Z8a_measurable_unblk hpN) (hm'.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hm' measurable_id, Measure.map_id]
    have hA : (Measure.pi fun k : Fin (2 ^ (D.N - D.p)) => D.tgtLaw H F E 0 (k * 2 ^ D.p)) =
        piLaws (Z8a_shift D).N fun k => Psi H (E' k) := by
      unfold piLaws; congr 1; funext k
      simp only [S8Data.tgtLaw]
      rw [if_pos ⟨by omega, Nat.mul_mod_left _ _⟩]
      simp [E']
    have hA' : Measure.map (Z8a_shift D).map
        (Measure.pi fun k : Fin (2 ^ (D.N - D.p)) => D.tgtLaw H F E 0 (k * 2 ^ D.p)) =
          Measure.pi fun k : Fin (2 ^ (D.N - D.p)) => F' k := by
      rw [hA]; exact hl'
    rw [hA']
    haveI := hF'
    rw [Z8a_unblk_law hpN F' (D.tgtLaw H F E 0)]
    unfold piLaws
    congr 1; funext r
    split_ifs with h
    · simp only [F']; rw [Nat.div_mul_cancel h]
    · have h' : ¬ (r : ℕ) % 2 ^ D.p = 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
      simp [S8Data.tgtLaw, h']

/-- **Claim 8.0** (pp. 87–88, "easily verified by induction"): the recursive construction
(8.8) produces independent `X̃_i` with `L(X̃_i) = L(ξ̃_i)`.

FAITHFULNESS NOTE: the independence of the family (8.20) is the level-0 instance of
`claim_5_0` and is not restated. -/
theorem _root_.Zaitsev.claim_8_0 :
    ∀ (H : SmoothH) (d : ℕ) (D : S8Data d) (F E : ℕ → Measure (Vec d)),
      1 ≤ D.p → D.K * D.p ≤ D.N →
      (∀ k, IsProbabilityMeasure (F k)) → (∀ k, IsProbabilityMeasure (E k)) →
      D.Valid H F E →
      (piLaws D.N fun k => Psi H (E k)).map D.map = piLaws D.N F := by
  intro H d D F E hp hKN hF hE hV
  exact (Z8a_main H D.K D F E rfl hp hKN hF hE hV).2

/-! ## "Good coordination" (p. 99): the level-`(N-p)` quantities are those of the shifted data -/

/-- `X_{*,k} = X̃_{(k-1)2^p+1}` is the §8 construction for `2^{N-p}` vectors started from `Y_*`. -/
theorem Z8a_Xstar_shift (D : S8Data d) (hK : 1 ≤ D.K) (y : ℕ → Vec d) :
    D.Xstar y = (Z8a_shift D).Xt (D.Ystar y) := by
  funext k
  unfold S8Data.Xstar
  rw [Z8a_Xt_shift D hK, if_pos (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ (by positivity)]
  rfl

/-- `δ_i(N-p)` is `δ_i` of the shifted construction applied to `Y_*`. -/
theorem Z8a_deltaNp_shift (D : S8Data d) (hK : 1 ≤ D.K) (y : ℕ → Vec d) (j : ℕ) :
    D.deltaNp y j = (Z8a_shift D).deltaN (D.Ystar y) (D.iIdx j) := by
  unfold S8Data.deltaNp S8Data.deltaN
  rw [Z8a_Xstar_shift D hK]

/-- `ρ_i(N-p)` is `ρ_i` of the shifted construction applied to `Y_*`. -/
theorem Z8a_rhoNp_shift (D : S8Data d) (P : S8Par) (y : ℕ → Vec d) (j : ℕ) :
    D.rhoNp P y j = (Z8a_shift D).rhoN P (D.Ystar y) (D.iIdx j) := rfl

/-- `Y_*` is the block-start part of the level-0 output. -/
theorem Z8a_Ystar_eq (D : S8Data d) (y : Fin (2 ^ D.N) → Vec d) (hp : D.p ≤ D.N) :
    ∀ k < 2 ^ (D.N - D.p), D.Ystar (ext0 y) k =
      ext0 (Z8a_sub hp (schemeMap (D.SG 0) (D.SF 0) D.N y)) k := by
  intro k hk
  rw [show ext0 (Z8a_sub hp (schemeMap (D.SG 0) (D.SF 0) D.N y)) k =
    Z8a_sub hp (schemeMap (D.SG 0) (D.SF 0) D.N y) ⟨k, hk⟩ from dif_pos hk]
  unfold S8Data.Ystar
  rw [Z8a_Zlev_zero]
  rfl

end Zaitsev.Proved
