import Zaitsev.Proofs.Sec7c

/-!
# Zaitsev (1998), Section 7 (part d): towards Lemma 7.2 — the algebra of (7.22)–(7.30)

Helpers are prefixed `Z7d_`.  See `Sec7_notes.md` (section `Sec7c.lean` / `Sec7d.lean`).
All quantities are normalised by `σ`: `t = τ'/σ`, `r = √J`, `m = max(‖U‖,‖u‖)/σ`,
`ε = (D + B)/σ`, `G = Γ/σ`, `L = Λ/σ`, `Y = |y|/σ`, `e = |u_i - v_i|/σ`, `ζ = |v_i - y₂|/σ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

theorem Z7d_m2 {x y s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ s) (hy : y ≤ s) (hs1 : s ≤ 1) :
    x * y ≤ s :=
  (mul_le_of_le_one_right hx0 (hy.trans hs1)).trans hx

theorem Z7d_m3 {x y z s : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ s) (hy : y ≤ s)
    (hz : z ≤ s) (hs1 : s ≤ 1) : x * y * z ≤ s :=
  Z7d_m2 (mul_nonneg hx0 hy0) (Z7d_m2 hx0 hx hy hs1) hz hs1

theorem Z7d_pow3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem Z7d_cube3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg hb hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg ha hc) (sq_nonneg (a - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - c))]

set_option maxHeartbeats 1000000 in
/-- **(7.22)–(7.30), the coordinate error bound, normalised.** -/
theorem Z7d_alg_aux {a4 a9 ρ C s : ℝ} (ha4 : 0 < a4) (ha9 : 0 < a9) (hρ4 : a4 * ρ ^ 2 ≤ 1 / 16)
    (hC : a4 + a9 + 1 ≤ C) (hs0 : 0 ≤ s) (hsC : s * (10 ^ 5 * C ^ 2) ≤ 1 / 16)
    {t r m ε G L Y e ζ : ℝ} (ht : 0 ≤ t) (hr : 1 ≤ r) (hm : 0 ≤ m) (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hL : 0 ≤ L) (hY : 0 ≤ Y) (hζ : 0 ≤ ζ)
    (h1 : t * r ^ 3 ≤ s) (h2 : t * r ^ 2 * m ≤ s) (h3 : t * r ^ 2 * ε ≤ s)
    (hGb : G ≤ r * (m + ε)) (hLb : L ≤ r * ε) (hYb : Y ≤ 3 * t * G ^ 2)
    (hζb : ζ ≤ m + e + Y) (htζ : t * ζ ≤ ρ)
    (heb : e ≤ a4 * (t ^ 2 * r ^ 4 + (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + ζ) + t ^ 2 * ζ ^ 3) +
      a9 * (t ^ 2 * G ^ 3 + t * L * G)) :
    e ≤ 10 ^ 5 * C ^ 2 * (t ^ 2 * r ^ 4 * (1 + m ^ 3)) + ε / 16 := by
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have ha4C : a4 ≤ C := by linarith
  have ha9C : a9 ≤ C := by linarith
  have hCs : C ^ 2 * s ≤ 1 / (16 * 10 ^ 5) := by linarith
  have hs1 : s ≤ 1 / 16 := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hC2)]
  have hs1' : s ≤ 1 := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr12 : r ≤ r ^ 2 := by nlinarith
  have hr23 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by norm_num)
  have hr24 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
  have hr34 : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
  have hr13 : (1:ℝ) ≤ r ^ 3 := one_le_pow₀ hr
  have hr1 : (1:ℝ) ≤ r ^ 2 := one_le_pow₀ hr
  -- basic smallness
  have st2 : t * r ^ 2 ≤ s := (mul_le_mul_of_nonneg_left hr23 ht).trans h1
  have st1 : t * r ≤ s := (mul_le_mul_of_nonneg_left hr12 ht).trans st2
  have st : t ≤ s := by nlinarith [mul_nonneg ht (sub_nonneg.2 hr13)]
  have stm1 : t * r * m ≤ s :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr12 ht) hm).trans h2
  have ste1 : t * r * ε ≤ s :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr12 ht) hε).trans h3
  have stm : t * m ≤ s := by nlinarith [mul_nonneg (mul_nonneg ht hm) (sub_nonneg.2 hr)]
  have ste : t * ε ≤ s := by nlinarith [mul_nonneg (mul_nonneg ht hε) (sub_nonneg.2 hr)]
  have p_trm : 0 ≤ t * r * m := by positivity
  have p_tre : 0 ≤ t * r * ε := by positivity
  have p_tr2m : 0 ≤ t * r ^ 2 * m := by positivity
  have p_tr2e : 0 ≤ t * r ^ 2 * ε := by positivity
  have p_tm : 0 ≤ t * m := by positivity
  have p_te : 0 ≤ t * ε := by positivity
  have p_tr2 : 0 ≤ t * r ^ 2 := by positivity
  -- powers of G
  have g2 : G ^ 2 ≤ 2 * r ^ 2 * (m ^ 2 + ε ^ 2) := by
    have k1 := pow_le_pow_left₀ hG hGb 2
    have k2 : (m + ε) ^ 2 ≤ 2 * (m ^ 2 + ε ^ 2) := by nlinarith [sq_nonneg (m - ε)]
    have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg r)
    linarith
  have g3 : G ^ 3 ≤ 4 * r ^ 3 * (m ^ 3 + ε ^ 3) := by
    have k1 := pow_le_pow_left₀ hG hGb 3
    have k3 := mul_le_mul_of_nonneg_left (Z7d_pow3 hm hε) (pow_nonneg hr0 3)
    linarith
  have g4 : (G ^ 2) ^ 2 ≤ 8 * r ^ 4 * (m ^ 4 + ε ^ 4) := by
    have k1 := pow_le_pow_left₀ (sq_nonneg G) g2 2
    have k2 : (m ^ 2 + ε ^ 2) ^ 2 ≤ 2 * (m ^ 4 + ε ^ 4) := by nlinarith [sq_nonneg (m ^ 2 - ε ^ 2)]
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0:ℝ) ≤ 4 * r ^ 4)
    linarith
  -- Q and its minorants
  set Q := t ^ 2 * r ^ 4 * (1 + m ^ 3) with hQ
  have hm2 : m ^ 2 ≤ 1 + m ^ 3 := by nlinarith [mul_nonneg (add_nonneg hm zero_le_one) (sq_nonneg (m - 1))]
  have p_m3 : 0 ≤ t ^ 2 * r ^ 4 * m ^ 3 := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have q1 : t ^ 2 * r ^ 4 ≤ Q := by rw [hQ]; linarith
  have p_P : 0 ≤ t ^ 2 * r ^ 4 := by positivity
  have q2 : t ^ 2 * r ^ 4 * m ^ 3 ≤ Q := by rw [hQ]; linarith
  have q3 : t ^ 2 * r ^ 4 * m ^ 2 ≤ Q := mul_le_mul_of_nonneg_left hm2 (by positivity)
  have q4 : t ^ 2 * r ^ 2 * m ^ 3 ≤ Q := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr24 (sq_nonneg t)) (pow_nonneg hm 3)) q2
  have q5 : t ^ 2 * r ^ 3 * m ^ 3 ≤ Q := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr34 (sq_nonneg t)) (pow_nonneg hm 3)) q2
  have q6' : t ^ 2 * m ^ 3 ≤ t ^ 2 * r ^ 2 * m ^ 3 := by
    have := mul_nonneg (mul_nonneg (sq_nonneg t) (pow_nonneg hm 3)) (sub_nonneg.2 hr1)
    nlinarith
  have q6 : t ^ 2 * m ^ 3 ≤ Q := q6'.trans q4
  -- the pieces
  have hβ0 : 0 ≤ t ^ 2 * G ^ 2 + t * L := by positivity
  have T2 : t ^ 2 * G ^ 2 + t * L ≤ 5 * s := by
    have k1 := mul_le_mul_of_nonneg_left g2 (sq_nonneg t)
    have k2 := mul_le_mul_of_nonneg_left hLb ht
    have k3 := Z7d_m2 p_trm stm1 stm1 hs1'
    have k4 := Z7d_m2 p_tre ste1 ste1 hs1'
    linarith
  have T3 : (t ^ 2 * G ^ 2 + t * L) * r ^ 2 ≤ 2 * Q + 3 * (s * ε) := by
    have k1 := mul_le_mul_of_nonneg_left g2 (by positivity : (0:ℝ) ≤ t ^ 2 * r ^ 2)
    have k2 := mul_le_mul_of_nonneg_left hLb (by positivity : (0:ℝ) ≤ t * r ^ 2)
    have k3 := mul_le_mul_of_nonneg_left (Z7d_m2 p_tr2e h3 st2 hs1') hε
    have k4 := mul_le_mul_of_nonneg_left h1 hε
    have k5 := mul_le_mul_of_nonneg_left (Z7d_m2 p_tr2e h3 h3 hs1') hε
    linarith
  have T4 : t ^ 2 * G ^ 3 ≤ 4 * Q + 4 * (s * ε) := by
    have k1 := mul_le_mul_of_nonneg_left g3 (sq_nonneg t)
    have k3 := mul_le_mul_of_nonneg_left (Z7d_m2 p_tre ste1 h3 hs1') hε
    linarith
  have T5 : t * L * G ≤ 2 * (s * ε) := by
    have k0 := mul_le_mul hLb hGb hG (by positivity)
    have k1 := mul_le_mul_of_nonneg_left k0 ht
    have k2 := mul_le_mul_of_nonneg_left h2 hε
    have k3 := mul_le_mul_of_nonneg_left h3 hε
    linarith
  have T6 : (t ^ 2 * G ^ 2 + t * L) * m ≤ 2 * Q + 3 * (s * ε) := by
    have k1 := mul_le_mul_of_nonneg_left g2 (by positivity : (0:ℝ) ≤ t ^ 2 * m)
    have k2 := mul_le_mul_of_nonneg_left hLb (by positivity : (0:ℝ) ≤ t * m)
    have k3 := mul_le_mul_of_nonneg_left (Z7d_m2 p_tre ste1 stm1 hs1') hε
    have k4 := mul_le_mul_of_nonneg_left stm1 hε
    linarith
  have T7 : (t ^ 2 * G ^ 2 + t * L) * Y ≤ 24 * Q + 36 * (s * ε) := by
    have k0 := mul_le_mul_of_nonneg_left hYb hβ0
    have k1 := mul_le_mul_of_nonneg_left g4 (by positivity : (0:ℝ) ≤ t ^ 3)
    have k2 := mul_le_mul_of_nonneg_left (mul_le_mul hLb g2 (sq_nonneg G) (by positivity))
      (sq_nonneg t)
    have k3 := mul_le_of_le_one_right p_m3 (stm.trans hs1')
    have k4 := mul_le_mul_of_nonneg_left (Z7d_m3 p_tr2e p_tr2e h3 h3 ste hs1') hε
    have k5 := mul_le_mul_of_nonneg_left (Z7d_m2 p_trm stm1 h2 hs1') hε
    have k6 := mul_le_mul_of_nonneg_left (Z7d_m2 p_tre ste1 h3 hs1') hε
    linarith
  have T9 : t ^ 2 * Y ^ 3 ≤ 864 * Q + 864 * (s * ε) := by
    have k1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY hYb 3) (sq_nonneg t)
    have k2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg G) g2 3)
      (by positivity : (0:ℝ) ≤ 27 * t ^ 5)
    have k3 := mul_le_mul_of_nonneg_left (Z7d_pow3 (sq_nonneg m) (sq_nonneg ε))
      (by positivity : (0:ℝ) ≤ 27 * t ^ 5 * 8 * r ^ 6)
    have k4 := mul_le_of_le_one_right p_m3 ((Z7d_m3 p_tm p_tm stm stm h2 hs1').trans hs1')
    have k5 := mul_le_mul_of_nonneg_left (Z7d_m2 (by positivity)
      (Z7d_m3 p_tr2e p_tr2e h3 h3 h3 hs1') (Z7d_m2 p_te ste ste hs1') hs1') hε
    linarith
  -- X'
  set X := a4 * (t ^ 2 * r ^ 4) + a4 * ((t ^ 2 * G ^ 2 + t * L) * r ^ 2) + a9 * (t ^ 2 * G ^ 3) +
    a9 * (t * L * G) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hsε : 0 ≤ s * ε := by positivity
  have hX : X ≤ 7 * C * Q + 9 * C * (s * ε) := by
    have x1 := mul_le_mul ha4C q1 (by positivity) hC0
    have x2 := mul_le_mul ha4C T3 (by positivity) hC0
    have x3 := mul_le_mul ha9C T4 (by positivity) hC0
    have x4 := mul_le_mul ha9C T5 (by positivity) hC0
    linarith
  have htQ : t * Q ≤ 2 * s := by
    have k1 := Z7d_m3 (by positivity) (by positivity) h1 st1 st hs1'
    have k2 := Z7d_m3 p_tr2m p_tr2m h2 h2 stm hs1'
    rw [hQ]; linarith
  have htX : t * X ≤ 1 := by
    have k0 := mul_le_mul_of_nonneg_left hX ht
    have k1 := mul_le_mul_of_nonneg_left htQ hC0
    have k2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hs0 (ste.trans hs1')) hC0
    have k3 := mul_le_mul_of_nonneg_right hCC hs0
    linarith
  have htX3 : t ^ 2 * X ^ 3 ≤ X := by
    have k : (t * X) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) htX
    have := mul_le_of_le_one_left hX0 k
    linarith
  -- step 1: absorb ζ
  have hab : a4 * (t ^ 2 * G ^ 2 + t * L) ≤ 1 / 32 := by
    have := mul_le_mul ha4C T2 hβ0 hC0
    have := mul_le_mul_of_nonneg_right hCC hs0
    linarith
  have z1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht hζ) htζ 2) ha4.le
  have z2 := mul_le_mul_of_nonneg_right (z1.trans hρ4) hζ
  have z3 := mul_le_mul_of_nonneg_right hab hζ
  have hζ2 : ζ ≤ 2 * (m + Y + X) := by linarith
  -- step 2
  have hW0 : 0 ≤ m + Y + X := by positivity
  have s1 := mul_le_mul_of_nonneg_left hζ2 (mul_nonneg ha4.le hβ0)
  have s2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hζ hζ2 3)
    (by positivity : (0:ℝ) ≤ a4 * t ^ 2)
  have s3 := mul_le_mul_of_nonneg_left (Z7d_cube3 hm hY hX0)
    (by positivity : (0:ℝ) ≤ a4 * t ^ 2)
  have hβ1 : (t ^ 2 * G ^ 2 + t * L) * X ≤ X := mul_le_of_le_one_left hX0 (by linarith)
  have hZ1 := mul_le_mul ha4C (show (t ^ 2 * G ^ 2 + t * L) * m + (t ^ 2 * G ^ 2 + t * L) * Y +
    (t ^ 2 * G ^ 2 + t * L) * X ≤ 26 * Q + 39 * (s * ε) + X by linarith)
    (by positivity) hC0
  have hZ2 := mul_le_mul ha4C (show t ^ 2 * m ^ 3 + t ^ 2 * Y ^ 3 + t ^ 2 * X ^ 3 ≤
    865 * Q + 864 * (s * ε) + X by linarith) (by positivity) hC0
  have f1 := mul_le_mul_of_nonneg_left hX hC0
  have f2 := mul_le_mul_of_nonneg_right hCC hQ0
  have f3 := mul_le_mul_of_nonneg_right hCC hsε
  have f4 := mul_le_mul_of_nonneg_right hsC hε
  have f5 : 0 ≤ C ^ 2 * Q := by positivity
  have f6 : 0 ≤ C ^ 2 * (s * ε) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- **The range condition of `Z7c_coord`, normalised**: with `R = ρ/(t r²)` (i.e. `t r² R = ρ`),
`m + Y + ϕ(R)/σ < R`. -/
theorem Z7d_range {a4 ρ C s : ℝ} (ha4 : 0 < a4) (hρ : 0 < ρ) (hρ4 : a4 * ρ ^ 2 ≤ 1 / 16)
    (ha4C : a4 ≤ C) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsρ : s * (13 + 6 * C + 5 * C * ρ) ≤ ρ / 2)
    {t r m ε G L Y R : ℝ} (ht : 0 < t) (hr : 1 ≤ r) (hm : 0 ≤ m) (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hL : 0 ≤ L) (hY : 0 ≤ Y)
    (h1 : t * r ^ 3 ≤ s) (h2 : t * r ^ 2 * m ≤ s) (h3 : t * r ^ 2 * ε ≤ s)
    (hGb : G ≤ r * (m + ε)) (hLb : L ≤ r * ε) (hYb : Y ≤ 3 * t * G ^ 2)
    (hR : t * r ^ 2 * R = ρ) :
    m + Y + a4 * (t ^ 2 * r ^ 4 + (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + R) + t ^ 2 * R ^ 3) < R := by
  have hr0 : 0 ≤ r := by linarith
  have hr12 : r ≤ r ^ 2 := by nlinarith
  have hr23 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by norm_num)
  have hr26 : r ^ 2 ≤ r ^ 6 := pow_le_pow_right₀ hr (by norm_num)
  have hr13 : (1:ℝ) ≤ r ^ 3 := one_le_pow₀ hr
  have hk : 0 < t * r ^ 2 := by positivity
  have hR0 : 0 ≤ R := by
    by_contra h; push Not at h
    nlinarith [mul_neg_of_pos_of_neg hk h]
  have st2 : t * r ^ 2 ≤ s := (mul_le_mul_of_nonneg_left hr23 ht.le).trans h1
  have st1 : t * r ≤ s := (mul_le_mul_of_nonneg_left hr12 ht.le).trans st2
  have st : t ≤ s := by nlinarith [mul_nonneg ht.le (sub_nonneg.2 hr13)]
  have stm1 : t * r * m ≤ s :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr12 ht.le) hm).trans h2
  have ste1 : t * r * ε ≤ s :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr12 ht.le) hε).trans h3
  have p_trm : 0 ≤ t * r * m := by positivity
  have p_tre : 0 ≤ t * r * ε := by positivity
  have p_tr2m : 0 ≤ t * r ^ 2 * m := by positivity
  have p_tr2e : 0 ≤ t * r ^ 2 * ε := by positivity
  have g2 : G ^ 2 ≤ 2 * r ^ 2 * (m ^ 2 + ε ^ 2) := by
    have k1 := pow_le_pow_left₀ hG hGb 2
    have k2 : (m + ε) ^ 2 ≤ 2 * (m ^ 2 + ε ^ 2) := by nlinarith [sq_nonneg (m - ε)]
    have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg r)
    linarith
  have hβ0 : 0 ≤ t ^ 2 * G ^ 2 + t * L := by positivity
  have T2 : t ^ 2 * G ^ 2 + t * L ≤ 5 * s := by
    have k1 := mul_le_mul_of_nonneg_left g2 (sq_nonneg t)
    have k2 := mul_le_mul_of_nonneg_left hLb ht.le
    have k3 := Z7d_m2 p_trm stm1 stm1 hs1
    have k4 := Z7d_m2 p_tre ste1 ste1 hs1
    linarith
  -- the pieces, multiplied by `t r²`
  have bY : t * r ^ 2 * Y ≤ 12 * s := by
    have k0 := mul_le_mul_of_nonneg_left hYb hk.le
    have k1 := mul_le_mul_of_nonneg_left g2 (by positivity : (0:ℝ) ≤ 3 * t ^ 2 * r ^ 2)
    have k3 := Z7d_m2 p_tr2m h2 h2 hs1
    have k4 := Z7d_m2 p_tr2e h3 h3 hs1
    linarith
  have bP : t * r ^ 2 * (t ^ 2 * r ^ 4) ≤ s := by
    have := Z7d_m3 (by positivity) (by positivity) h1 h1 st hs1
    linarith
  have bB : t * r ^ 2 * ((t ^ 2 * G ^ 2 + t * L) * r ^ 2) ≤ 5 * s := by
    have k1 := mul_le_mul_of_nonneg_left g2 (by positivity : (0:ℝ) ≤ t ^ 3 * r ^ 4)
    have k2 := mul_le_mul_of_nonneg_left hLb (by positivity : (0:ℝ) ≤ t ^ 2 * r ^ 4)
    have k3 := Z7d_m3 p_tr2m p_tr2m h2 h2 st2 hs1
    have k4 := Z7d_m3 p_tr2e p_tr2e h3 h3 st2 hs1
    have k5 := Z7d_m2 (by positivity) h1 h3 hs1
    linarith
  have bR : (t ^ 2 * G ^ 2 + t * L) * (t * r ^ 2 * R) ≤ 5 * s * ρ := by
    rw [hR]; exact mul_le_mul_of_nonneg_right T2 hρ.le
  have bR3 : t * r ^ 2 * (t ^ 2 * R ^ 3) ≤ ρ ^ 3 := by
    have k : t ^ 3 * R ^ 3 * r ^ 2 ≤ t ^ 3 * R ^ 3 * r ^ 6 :=
      mul_le_mul_of_nonneg_left hr26 (by positivity)
    have k2 : (t * r ^ 2 * R) ^ 3 = ρ ^ 3 := by rw [hR]
    nlinarith
  have hin : t * r ^ 2 * (t ^ 2 * r ^ 4 + (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + R) + t ^ 2 * R ^ 3)
      ≤ 6 * s + 5 * s * ρ + ρ ^ 3 := by linarith
  have hA := mul_le_mul_of_nonneg_left hin ha4.le
  have hA2 := mul_le_mul_of_nonneg_right ha4C (by positivity : (0:ℝ) ≤ 6 * s + 5 * s * ρ)
  have hA3 := mul_le_mul_of_nonneg_right hρ4 hρ.le
  have key : t * r ^ 2 * (m + Y + a4 * (t ^ 2 * r ^ 4 + (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + R) +
      t ^ 2 * R ^ 3)) < t * r ^ 2 * R := by
    rw [hR]; nlinarith
  exact lt_of_mul_lt_mul_left key hk.le

/-- **(A) The algebra lemma of (7.22)–(7.30).** -/
theorem Z7d_alg {a4 a9 ρ : ℝ} (ha4 : 0 < a4) (ha9 : 0 < a9) (hρ : 0 < ρ)
    (hρ4 : a4 * ρ ^ 2 ≤ 1 / 16) :
    ∃ K s : ℝ, 0 < K ∧ 0 < s ∧ s ≤ 1 ∧
      (∀ t r m ε G L Y e ζ : ℝ, 0 ≤ t → 1 ≤ r → 0 ≤ m → 0 ≤ ε → 0 ≤ G → 0 ≤ L → 0 ≤ Y →
        0 ≤ ζ → t * r ^ 3 ≤ s → t * r ^ 2 * m ≤ s → t * r ^ 2 * ε ≤ s →
        G ≤ r * (m + ε) → L ≤ r * ε → Y ≤ 3 * t * G ^ 2 → ζ ≤ m + e + Y → t * ζ ≤ ρ →
        e ≤ a4 * (t ^ 2 * r ^ 4 + (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + ζ) + t ^ 2 * ζ ^ 3) +
          a9 * (t ^ 2 * G ^ 3 + t * L * G) →
        e ≤ K * (t ^ 2 * r ^ 4 * (1 + m ^ 3)) + ε / 16) ∧
      (∀ t r m ε G L Y R : ℝ, 0 < t → 1 ≤ r → 0 ≤ m → 0 ≤ ε → 0 ≤ G → 0 ≤ L → 0 ≤ Y →
        t * r ^ 3 ≤ s → t * r ^ 2 * m ≤ s → t * r ^ 2 * ε ≤ s →
        G ≤ r * (m + ε) → L ≤ r * ε → Y ≤ 3 * t * G ^ 2 → t * r ^ 2 * R = ρ →
        m + Y + a4 * (t ^ 2 * r ^ 4 + (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + R) + t ^ 2 * R ^ 3) < R) := by
  set C := a4 + a9 + 1 with hCdef
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  have hC2 : 1 ≤ C ^ 2 := by nlinarith
  have hD : 0 < 13 + 6 * C + 5 * C * ρ := by positivity
  set s := min (1 / (16 * 10 ^ 5 * C ^ 2)) (ρ / (2 * (13 + 6 * C + 5 * C * ρ))) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsa : s ≤ 1 / (16 * 10 ^ 5 * C ^ 2) := min_le_left _ _
  have hsb : s ≤ ρ / (2 * (13 + 6 * C + 5 * C * ρ)) := min_le_right _ _
  have hsC : s * (10 ^ 5 * C ^ 2) ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_right hsa (by positivity : (0:ℝ) ≤ 10 ^ 5 * C ^ 2)
    have e : 1 / (16 * 10 ^ 5 * C ^ 2) * (10 ^ 5 * C ^ 2) = 1 / 16 := by field_simp
    linarith
  have hsρ : s * (13 + 6 * C + 5 * C * ρ) ≤ ρ / 2 := by
    have := mul_le_mul_of_nonneg_right hsb hD.le
    have e : ρ / (2 * (13 + 6 * C + 5 * C * ρ)) * (13 + 6 * C + 5 * C * ρ) = ρ / 2 := by
      field_simp
    linarith
  have hs1 : s ≤ 1 := by nlinarith
  refine ⟨10 ^ 5 * C ^ 2, s, by positivity, hs0, hs1, ?_, ?_⟩
  · intro t r m ε G L Y e ζ ht hr hm hε hG hL hY hζ h1 h2 h3 hGb hLb hYb hζb htζ heb
    exact Z7d_alg_aux ha4 ha9 hρ4 le_rfl hs0.le hsC ht hr hm hε hG hL hY hζ h1 h2 h3 hGb hLb
      hYb hζb htζ heb
  · intro t r m ε G L Y R ht hr hm hε hG hL hY h1 h2 h3 hGb hLb hYb hR
    exact Z7d_range ha4 hρ hρ4 (by linarith) hs0.le hs1 hsρ ht hr hm hε hG hL hY h1 h2 h3 hGb
      hLb hYb hR

set_option maxHeartbeats 1000000 in
/-- **One coordinate of (7.22)–(7.30)**: from the Lemma 4.1 sandwich, (2.16) and (2.22) at
`x₁ = (U, u^{<i})`, `x₂ = (V, v^{<i})`, with `‖x₁‖ ≤ M`, `‖x₁ - x₂‖ ≤ E`, `|u_i| ≤ M`:
`|u_i - v_i| ≤ σ K t² r⁴ (1 + (M/σ)³) + E/16`. -/
theorem Z7d_coord {a3 a4 a9 : ℝ} (ha3 : 0 < a3) (ha4 : 0 < a4) (ha9 : 0 < a9) :
    ∃ K s : ℝ, 0 < K ∧ 0 < s ∧ s ≤ 1 ∧
    ∀ (j : ℕ) (τ' σ : ℝ) (x₁ x₂ : Vec j) (T₁ T₂ : ℝ → ℝ) (y₁ y₂ v M E : ℝ),
      0 < τ' → 0 < σ → ZQ_IsCDF T₁ → Monotone T₂ → T₂ v ∈ Ioo (0:ℝ) 1 →
      |y₁| ≤ 2.88 * τ' * enorm2 x₁ ^ 2 / σ ^ 2 → |y₂| ≤ 2.88 * τ' * enorm2 x₂ ^ 2 / σ ^ 2 →
      |y₁ - y₂| ≤ Z7_ydiff a9 τ' σ x₁ x₂ →
      (∀ w : ℝ, |w - y₂| ≤ a3 * σ ^ 2 / (((j : ℝ) + 1) * τ') →
        T₁ (w - y₂ - Z7_phi a4 τ' σ j x₁ x₂ (w - y₂) + y₁) < T₂ w ∧
        T₂ w < T₁ (w - y₂ + Z7_phi a4 τ' σ j x₁ x₂ (w - y₂) + y₁)) →
      ‖x₁‖ ≤ M → ‖x₁ - x₂‖ ≤ E → |quantile T₁ (T₂ v)| ≤ M →
      τ' / σ * Real.sqrt ((j:ℝ) + 1) ^ 3 ≤ s →
      τ' / σ * Real.sqrt ((j:ℝ) + 1) ^ 2 * (M / σ) ≤ s →
      τ' / σ * Real.sqrt ((j:ℝ) + 1) ^ 2 * (E / σ) ≤ s →
      |quantile T₁ (T₂ v) - v| ≤
        σ * (K * ((τ' / σ) ^ 2 * Real.sqrt ((j:ℝ) + 1) ^ 4 * (1 + (M / σ) ^ 3))) + E / 16 := by
  set ρ := min a3 (1 / (4 * (a4 + 1))) with hρdef
  have hρ : 0 < ρ := lt_min ha3 (by positivity)
  have hρa3 : ρ ≤ a3 := min_le_left _ _
  have hρ4 : a4 * ρ ^ 2 ≤ 1 / 16 := by
    have h := min_le_right a3 (1 / (4 * (a4 + 1)))
    rw [← hρdef, le_div_iff₀ (by positivity)] at h
    nlinarith [sq_nonneg ρ, mul_pos hρ hρ]
  obtain ⟨K, s, hK, hs, hs1, Hm, Hr⟩ := Z7d_alg ha4 ha9 hρ hρ4
  refine ⟨K, s, hK, hs, hs1, ?_⟩
  intro j τ' σ x₁ x₂ T₁ T₂ y₁ y₂ v M E hτ hσ hT₁ hT₂ hsv hy1 hy2 hyd hsw hM hE hu h1 h2 h3
  set u := quantile T₁ (T₂ v) with hudef
  have hJ0 : (0:ℝ) < (j:ℝ) + 1 := by positivity
  obtain ⟨t, htdef⟩ : ∃ t, t = τ' / σ := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt ((j:ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = M / σ := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = E / σ := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = max (enorm2 x₁) (enorm2 x₂) / σ := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = enorm2 (x₁ - x₂) / σ := ⟨_, rfl⟩
  rw [← htdef, ← hrdef] at h1 h2 h3
  rw [← hmdef] at h2
  rw [← hεdef] at h3
  rw [← htdef, ← hrdef, ← hmdef]
  have ht : 0 < t := by rw [htdef]; positivity
  have hr2 : r ^ 2 = (j:ℝ) + 1 := by rw [hrdef]; exact Real.sq_sqrt hJ0.le
  have hr4 : r ^ 4 = ((j:ℝ) + 1) ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
  have hr1 : 1 ≤ r := by rw [hrdef, Real.one_le_sqrt]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hr0 : 0 ≤ r := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hm : 0 ≤ m := by rw [hmdef]; positivity
  have hε : 0 ≤ ε := by rw [hεdef]; positivity
  have hn1 : 0 ≤ enorm2 x₁ := Real.sqrt_nonneg _
  have hn2 : 0 ≤ enorm2 x₂ := Real.sqrt_nonneg _
  have hn3 : 0 ≤ enorm2 (x₁ - x₂) := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G := by rw [hGdef]; positivity
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have hx2 : ‖x₂‖ ≤ M + E := by
    have := norm_sub_le x₁ (x₁ - x₂)
    rw [sub_sub_cancel] at this; linarith
  have e1 : enorm2 x₁ ≤ r * M :=
    (Z3_enorm2_le x₁).trans (by rw [← hrdef]; exact mul_le_mul_of_nonneg_left hM hr0)
  have e2 : enorm2 x₂ ≤ r * (M + E) :=
    (Z3_enorm2_le x₂).trans (by rw [← hrdef]; exact mul_le_mul_of_nonneg_left hx2 hr0)
  have e3 : enorm2 (x₁ - x₂) ≤ r * E :=
    (Z3_enorm2_le _).trans (by rw [← hrdef]; exact mul_le_mul_of_nonneg_left hE hr0)
  have hGb : G ≤ r * (m + ε) := by
    have : max (enorm2 x₁) (enorm2 x₂) ≤ r * (M + E) :=
      max_le (e1.trans (mul_le_mul_of_nonneg_left (by linarith) hr0)) e2
    rw [hGdef, hmdef, hεdef, div_le_iff₀ hσ]
    calc max (enorm2 x₁) (enorm2 x₂) ≤ r * (M + E) := this
      _ = r * (M / σ + E / σ) * σ := by field_simp
  have hLb : L ≤ r * ε := by
    rw [hLdef, hεdef, div_le_iff₀ hσ]
    calc enorm2 (x₁ - x₂) ≤ r * E := e3
      _ = r * (E / σ) * σ := by field_simp
  have hGs1 : enorm2 x₁ ≤ σ * G := by
    rw [hGdef, mul_div_cancel₀ _ hσ.ne']; exact le_max_left _ _
  have hGs2 : enorm2 x₂ ≤ σ * G := by
    rw [hGdef, mul_div_cancel₀ _ hσ.ne']; exact le_max_right _ _
  have hYb : ∀ y : ℝ, ∀ x : Vec j, enorm2 x ≤ σ * G → 0 ≤ enorm2 x →
      |y| ≤ 2.88 * τ' * enorm2 x ^ 2 / σ ^ 2 → |y| / σ ≤ 3 * t * G ^ 2 := by
    intro y x hx hx0 hy
    rw [div_le_iff₀ hσ]
    have k : 0 ≤ t * G ^ 2 * σ := by positivity
    calc |y| ≤ 2.88 * τ' * enorm2 x ^ 2 / σ ^ 2 := hy
      _ ≤ 2.88 * τ' * (σ * G) ^ 2 / σ ^ 2 := by gcongr
      _ = 2.88 * (t * G ^ 2 * σ) := by rw [htdef]; field_simp
      _ ≤ 3 * t * G ^ 2 * σ := by linarith
  have hY1 := hYb y₁ x₁ hGs1 hn1 hy1
  have hY2 := hYb y₂ x₂ hGs2 hn2 hy2
  have hphi : ∀ z, Z7_phi a4 τ' σ j x₁ x₂ z = σ * (a4 * (t ^ 2 * r ^ 4 +
      (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + |z| / σ) + t ^ 2 * (|z| / σ) ^ 3)) := by
    intro z
    rw [hr4, hr2, htdef, hGdef, hLdef]
    unfold Z7_phi
    field_simp
  have hydf : Z7_ydiff a9 τ' σ x₁ x₂ = σ * (a9 * (t ^ 2 * G ^ 3 + t * L * G)) := by
    rw [htdef, hGdef, hLdef]
    unfold Z7_ydiff
    field_simp
  -- the range
  obtain ⟨R', hR'def⟩ : ∃ R', R' = ρ / (t * r ^ 2) := ⟨_, rfl⟩
  have htr : 0 < t * r ^ 2 := by positivity
  have hR' : t * r ^ 2 * R' = ρ := by rw [hR'def]; field_simp
  have hR'0 : 0 ≤ R' := by rw [hR'def]; positivity
  have hR0 : 0 ≤ σ * R' := by positivity
  have hRa3 : σ * R' ≤ a3 * σ ^ 2 / (((j:ℝ) + 1) * τ') := by
    have e : σ * R' = ρ * σ ^ 2 / (((j:ℝ) + 1) * τ') := by
      rw [hR'def, htdef, hr2]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hρa3 (sq_nonneg σ))
      (by positivity)
  have hrange := Hr t r m ε G L (|y₁| / σ) R' ht hr1 hm hε hG0 hL0 (by positivity) h1 h2 h3
    hGb hLb hY1 hR'
  have hphiR : Z7_phi a4 τ' σ j x₁ x₂ (σ * R') = σ * (a4 * (t ^ 2 * r ^ 4 +
      (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + R') + t ^ 2 * R' ^ 3)) := by
    rw [hphi, abs_of_nonneg hR0, mul_div_cancel_left₀ _ hσ.ne']
  have hphiR' : Z7_phi a4 τ' σ j x₁ x₂ (-(σ * R')) = Z7_phi a4 τ' σ j x₁ x₂ (σ * R') := by
    unfold Z7_phi; rw [abs_neg]
  have hMσ : M = σ * m := by rw [hmdef]; field_simp
  have hyσ : |y₁| = σ * (|y₁| / σ) := by field_simp
  have hrσ := mul_lt_mul_of_pos_left hrange hσ
  have hb1 : |u| < σ * R' - Z7_phi a4 τ' σ j x₁ x₂ (σ * R') - |y₁| := by
    rw [hphiR]; linarith
  have hb2 : |u| < σ * R' - Z7_phi a4 τ' σ j x₁ x₂ (-(σ * R')) - |y₁| := by
    rw [hphiR']; exact hb1
  obtain ⟨hvR, hbd⟩ := Z7c_coord hT₁ hT₂ hR0 hsv (fun w hw => hsw w (hw.trans hRa3)) hb1 hb2
  -- the main estimate
  have hraw : |v - y₂| ≤ M + |u - v| + |y₂| := by
    have a1 := le_abs_self u; have a2 := neg_abs_le u
    have b1 := le_abs_self (u - v); have b2 := neg_abs_le (u - v)
    have c1 := le_abs_self y₂; have c2 := neg_abs_le y₂
    rw [abs_le]; constructor <;> linarith
  have hζb : |v - y₂| / σ ≤ m + |u - v| / σ + |y₂| / σ := by
    have := div_le_div_of_nonneg_right hraw hσ.le
    rw [add_div, add_div, ← hmdef] at this; exact this
  have htζ : t * (|v - y₂| / σ) ≤ ρ := by
    have k1 : |v - y₂| / σ ≤ R' := by
      rw [div_le_iff₀ hσ, mul_comm]; exact hvR
    have k2 := mul_le_mul_of_nonneg_left k1 ht.le
    have k3 : t * R' ≤ ρ := by
      have : 0 ≤ t * R' * (r ^ 2 - 1) :=
        mul_nonneg (by positivity) (by have := one_le_pow₀ (n := 2) hr1; linarith)
      linarith
    linarith
  have heb : |u - v| / σ ≤ a4 * (t ^ 2 * r ^ 4 + (t ^ 2 * G ^ 2 + t * L) * (r ^ 2 + |v - y₂| / σ) +
      t ^ 2 * (|v - y₂| / σ) ^ 3) + a9 * (t ^ 2 * G ^ 3 + t * L * G) := by
    rw [div_le_iff₀ hσ]
    have := hbd.trans (add_le_add_right hyd _)
    rw [hphi, hydf] at this
    linarith
  have hfin := Hm t r m ε G L (|y₂| / σ) (|u - v| / σ) (|v - y₂| / σ) ht.le hr1 hm hε hG0 hL0
    (by positivity) (by positivity) h1 h2 h3 hGb hLb hY2 hζb htζ heb
  have k := mul_le_mul_of_nonneg_left hfin hσ.le
  have e1 : σ * (|u - v| / σ) = |u - v| := by field_simp
  have e2 : σ * (ε / 16) = E / 16 := by rw [hεdef]; field_simp
  rw [mul_add, e1, e2] at k
  exact k

/-- `‖x₁ - x₂‖ ≤ D + B` for `x₁ = (U, u^{<i})`, `x₂ = (V, v^{<i})`. -/
theorem Z7d_xdiff {d : ℕ} (i : Fin d) (U V u v : Vec d) {D B : ℝ} (hD : ‖U - V‖ ≤ D)
    (hB : ∀ l : Fin d, l < i → |u l - v l| ≤ B) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B) :
    ‖(Z6e_join U u) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega) -
      (Z6e_join V v) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega)‖ ≤ D + B := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, Function.comp_apply, Function.comp_apply]
  unfold Z6e_join
  by_cases ha : ((Fin.castLE (show d + (i : ℕ) ≤ d + d by omega) a : Fin (d + d)) : ℕ) < d
  · rw [if_pos ha, if_pos ha]
    have := norm_le_pi_norm (U - V) (Z6e_pi (Fin.castLE (show d + (i : ℕ) ≤ d + d by omega) a))
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith
  · rw [if_neg ha, if_neg ha]
    have hl : Z6e_pi (Fin.castLE (show d + (i : ℕ) ≤ d + d by omega) a) < i := by
      unfold Z6e_pi
      rw [dif_neg ha, Fin.lt_iff_val_lt_val]
      simp only [Fin.coe_castLE] at ha ⊢
      have := a.isLt
      omega
    have := hB _ hl
    linarith

set_option maxHeartbeats 4000000 in
/-- **(B) The pair core (7.22)–(7.30)**: for the Rosenblatt image `u` of `v` with target
first component `U` and source first component `V`, under the identifications of the
conditional d.f.s with the density d.f.s and `G'_i(v_i) ∈ (0,1)`, (7.2) holds at `(n,k)`. -/
theorem Z7d_core (h214 : Imported.Lemma214) (h215 : Imported.Lemma215) (H : SmoothH) :
    ∃ c43 c44 c45 : ℝ, 0 < c43 ∧ 0 < c44 ∧ 0 < c45 ∧
      ∀ (d N p : ℕ) (τ : ℝ) (F E : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ p → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) → (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k)) →
        ∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
        τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((n : ℝ) - p) ≤ c43 →
        ∀ (G' F' : Fin d → Vec d → ℝ → ℝ) (U V v : Vec d),
          (∀ (i : Fin d) (q : Vec (d + (i : ℕ) + 1) → ℝ),
            IsContDensity (Z6e_PL (piLaws N fun k => Psi H (E k)) n k
              (show d + (i : ℕ) + 1 ≤ d + d by omega)) q →
            G' i (truncBelow i v) = Z6c_cd q ((Z6e_join V v) ∘
              Fin.castLE (show d + (i : ℕ) ≤ d + d by omega))) →
          (∀ i : Fin d, G' i (truncBelow i v) (v i) ∈ Ioo (0:ℝ) 1) →
          (∀ (i : Fin d) (q : Vec (d + (i : ℕ) + 1) → ℝ),
            IsContDensity (Z6e_PL (piLaws N fun k => if k % 2 ^ p = 0 then Psi H (E k) else F k)
              n k (show d + (i : ℕ) + 1 ≤ d + d by omega)) q →
            F' i (truncBelow i (rosenblatt G' F' v)) =
              Z6c_cd q ((Z6e_join U (rosenblatt G' F' v)) ∘
                Fin.castLE (show d + (i : ℕ) ≤ d + d by omega))) →
          max (max ‖U‖ ‖V‖) ‖rosenblatt G' F' v‖ ≤
            c45 * 2 ^ n / ((d : ℝ) ^ ((3 : ℝ) / 2) * τ) →
          ‖rosenblatt G' F' v - v‖ ≤
            c44 * (d : ℝ) ^ 2 * τ ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 2) *
              (1 + (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) *
                max (‖U‖ ^ 3) (‖rosenblatt G' F' v‖ ^ 3)) + ‖U - V‖ / 8 := by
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
  intro d N p τ F E hd hp hτ hF hE n k hn hnN hk hsm G' F' U V v hSG hsrc hSF hb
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
  set σ := Real.sqrt (2 ^ n) with hσdef
  have hσe : σ = (2:ℝ) ^ ((n:ℝ) / 2) := Z6c_sqrt_two_pow n
  have hσ0 : 0 < σ := by rw [hσe]; positivity
  have hσsq : σ ^ 2 = 2 ^ n := Real.sq_sqrt (by positivity)
  rw [← hσe]
  rw [← hσsq] at hb
  set τ' := c34 * τ with hτ'
  have hτ'0 : 0 < τ' := by positivity
  set X := dd * τ with hX
  have hX0 : 0 < X := by positivity
  -- κ ≤ λ
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h2p : (1:ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hκ2 : (X / σ) ^ 2 ≤ lam ^ 2 := by
    have e : (X / σ) ^ 2 = τ ^ 2 * (d:ℝ) ^ 3 / 2 ^ n := by
      rw [div_pow, hσsq, hX, mul_pow, hdd2]; ring
    have hpow : (2:ℝ) ^ ((n:ℝ) - p) = 2 ^ n / 2 ^ p := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
    have h1 : τ ^ 2 * (d:ℝ) ^ 3 / 2 ^ n ≤ τ ^ 2 * (d:ℝ) ^ 3 * p / (2:ℝ) ^ ((n:ℝ) - p) := by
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
  -- the norms
  set M := max ‖U‖ ‖u‖ with hMdef
  have hM0 : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hMb : M ≤ lam * σ ^ 2 / X :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hb)) ((le_max_right _ _).trans hb)
  have hVb : ‖V‖ ≤ lam * σ ^ 2 / X := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  obtain ⟨D, hDdef⟩ : ∃ D, D = ‖U - V‖ := ⟨_, rfl⟩
  rw [← hDdef]
  have hD0 : 0 ≤ D := by rw [hDdef]; exact norm_nonneg _
  have hDb : D ≤ 2 * (lam * σ ^ 2 / X) := by
    rw [hDdef]
    have := norm_sub_le U V
    have : ‖U‖ ≤ M := le_max_left _ _
    linarith
  obtain ⟨A, hAdef⟩ : ∃ A, A = σ * (K * ((τ' / σ) ^ 2 * (2 * (d:ℝ)) ^ 2 * (1 + (M / σ) ^ 3))) :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  -- normalised facts
  have Ft : τ' / σ * dd = c34 * (X / σ) := by rw [hτ', hX]; ring
  have Ftd : τ' / σ * d ≤ c34 * (X / σ) := by
    rw [← Ft]; exact mul_le_mul_of_nonneg_left hddd (by positivity)
  have Fμ : X / σ * (M / σ) ≤ lam := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    have := (le_div_iff₀ hX0).1 hMb
    linarith
  have Fδ : X / σ * (D / σ) ≤ 2 * lam := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : D * X ≤ 2 * lam * σ ^ 2 := by
      have := (le_div_iff₀ hX0).1 (show D ≤ (2 * lam * σ ^ 2) / X by
        rw [mul_div_assoc] at hDb ⊢; linarith [hDb, show 2 * (lam * σ ^ 2 / X) =
          2 * lam * σ ^ 2 / X by ring])
      linarith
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
  obtain ⟨Eb, hEdef⟩ : ∃ Eb, Eb = D + (2 * A + D / 8) := ⟨_, rfl⟩
  have hE0 : 0 ≤ Eb := by rw [hEdef]; positivity
  have Fη : X / σ * (Eb / σ) ≤ (9 / 4 + 16 * K * c34 ^ 2) * lam := by
    have e : X / σ * (Eb / σ) = 9 / 8 * (X / σ * (D / σ)) + 2 * (X / σ * (A / σ)) := by
      rw [hEdef]; ring
    rw [e]; linarith
  have hk4 : 3 * c34 * lam ≤ Γ * lam := by
    rw [hΓ]; have : 0 ≤ c34 * (K * c34 ^ 2 * lam) := by positivity
    linarith [mul_pos hc34 hl0]
  have hk3 : 3 * c34 * (X / σ) ≤ Γ * lam :=
    (mul_le_mul_of_nonneg_left hκ (by positivity)).trans hk4
  have hk6 : 3 * c34 * ((1 + (9 / 4 + 16 * K * c34 ^ 2)) * lam) ≤ Γ * lam := by
    rw [hΓ]; have : 0 ≤ c34 * (K * c34 ^ 2 * lam) := by positivity
    linarith [mul_pos hc34 hl0]
  -- the coordinate induction
  have hind := Z7b_induct (fun i => |u i - v i|) hA0 hD0 (fun i hi => by
    have hi' : ∀ l : Fin d, l < i → |u l - v l| ≤ 2 * A + D / 8 := hi
    show |u i - v i| ≤ A + (D + (2 * A + D / 8)) / 16
    rw [← hEdef]
    have hjd : d + (i : ℕ) + 1 ≤ d + d := by omega
    have hH := hhyp d N p τ F E hd hp hτ hF hE n k hnN hk (hsm.trans (min_le_left _ _))
      (d + (i : ℕ)) hjd
    obtain ⟨hJ32, hJ⟩ := Z6e_D32 (d := d) i.isLt
    rw [← hdd] at hJ32 hJ
    have hid : ((i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast i.isLt
    have hJ0 : (0:ℝ) < ((d + (i : ℕ) : ℕ) : ℝ) + 1 := by positivity
    have hJ2d : ((d + (i : ℕ) : ℕ) : ℝ) + 1 ≤ 2 * d := by push_cast; linarith
    have hn1 : τ' * (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) ≤ W * σ := by
      have k1 := mul_le_mul_of_nonneg_left hJ32 hτ'0.le
      have k2 : τ' * (3 * dd) = 3 * c34 * (X / σ) * σ := by
        rw [hτ', hX]; field_simp
      have k4 := mul_le_mul_of_nonneg_right (hk3.trans hlW) hσ0.le
      linarith
    have ha1' := hn1.trans (mul_le_mul_of_nonneg_right hWa1 hσ0.le)
    have he1' := hn1.trans (mul_le_mul_of_nonneg_right hWe1 hσ0.le)
    obtain ⟨p₁, hp₁⟩ := (H14 _ τ' σ _ hH.2.1 he1').1
    obtain ⟨p₂, hp₂⟩ := (H14 _ τ' σ _ hH.2.2 he1').1
    set x₁ := (Z6e_join U u) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega) with hx₁
    set x₂ := (Z6e_join V v) ∘ Fin.castLE (show d + (i : ℕ) ≤ d + d by omega) with hx₂
    have hx1M : ‖x₁‖ ≤ M := (Z6c_norm_comp_le _ _).trans (Z6e_join_norm U u)
    have hEb : ‖x₁ - x₂‖ ≤ Eb := by
      rw [hEdef]
      exact Z7d_xdiff i U V u v hDdef.symm.le hi' hD0 (by positivity)
    have hx2 : ‖x₂‖ ≤ M + Eb := by
      have := norm_sub_le x₁ (x₁ - x₂)
      rw [sub_sub_cancel] at this; linarith
    have hn2 : (M + Eb) * ((((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) * τ') ≤ a2 * σ ^ 2 := by
      have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ32 hτ'0.le)
        (by positivity : (0:ℝ) ≤ M + Eb)
      have k2 : (M + Eb) * (3 * dd * τ') =
          3 * c34 * (X / σ * (M / σ) + X / σ * (Eb / σ)) * σ ^ 2 := by
        rw [hτ', hX]; field_simp
      have k3 : 3 * c34 * (X / σ * (M / σ) + X / σ * (Eb / σ)) ≤ Γ * lam := by
        have := mul_le_mul_of_nonneg_left (add_le_add Fμ Fη) (by positivity : (0:ℝ) ≤ 3 * c34)
        linarith
      have k4 := mul_le_mul_of_nonneg_right ((k3.trans hlW).trans hWa2) (sq_nonneg σ)
      linarith
    have hxa : ∀ x : Vec (d + (i : ℕ)), ‖x‖ ≤ M + Eb →
        ‖x‖ ≤ a2 * σ ^ 2 / ((((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) * τ') := by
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
      rw [← hui, ← Real.norm_eq_abs]; exact (norm_le_pi_norm u i).trans (le_max_right _ _)
    have hsq2 : Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 2 = ((d + (i : ℕ) : ℕ) : ℝ) + 1 :=
      Real.sq_sqrt hJ0.le
    have hsq3 : Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 3 =
        (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ ((3:ℝ) / 2) := by
      rw [Z3_rpow hJ0.le, show Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 3 =
        Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 2 * Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1)
        by ring, hsq2]
    have hsq4 : Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 4 = (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 2 := by
      rw [show Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 4 =
        (Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 2) ^ 2 by ring, hsq2]
    have htJ : τ' / σ * (((d + (i : ℕ) : ℕ) : ℝ) + 1) ≤ 3 * c34 * (X / σ) := by
      have := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ τ' / σ)
      linarith
    have n3 : τ' / σ * Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 3 ≤ s := by
      rw [hsq3]
      have k := mul_le_mul_of_nonneg_left hJ32 (by positivity : (0:ℝ) ≤ τ' / σ)
      linarith
    have n4 : τ' / σ * Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 2 * (M / σ) ≤ s := by
      rw [hsq2]
      have k := mul_le_mul_of_nonneg_right htJ (by positivity : (0:ℝ) ≤ M / σ)
      have k5 := mul_le_mul_of_nonneg_left Fμ (by positivity : (0:ℝ) ≤ 3 * c34)
      linarith
    have n5 : τ' / σ * Real.sqrt (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 2 * (Eb / σ) ≤ s := by
      rw [hsq2]
      have k := mul_le_mul_of_nonneg_right htJ (by positivity : (0:ℝ) ≤ Eb / σ)
      have k5 := mul_le_mul_of_nonneg_left Fη (by positivity : (0:ℝ) ≤ 3 * c34)
      have : 0 ≤ c34 * lam := by positivity
      linarith
    have hc := Hc _ τ' σ x₁ x₂ (Z6c_cd p₁ x₁) (Z6c_cd p₂ x₂) _ _ (v i) M Eb hτ'0 hσ0
      (Z6c_cd_cdf hp₁.1 hp₁.2.1 x₁) (Z6c_cd_cdf hp₂.1 hp₂.2.1 x₂).1 hsrc' hy1 hy2 hyd hsw
      hx1M hEb hule n3 n4 n5
    rw [← hui, hsq4] at hc
    refine hc.trans (add_le_add_left ?_ _)
    rw [hAdef]
    have : (((d + (i : ℕ) : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * (d:ℝ)) ^ 2 :=
      pow_le_pow_left₀ hJ0.le hJ2d 2
    gcongr)
  -- conclusion
  have hfin : ‖u - v‖ ≤ 2 * A + D / 8 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Pi.sub_apply, Real.norm_eq_abs]; exact hind i
  refine hfin.trans (le_of_eq ?_)
  have h3 : (2:ℝ) ^ (-(3 * (n:ℝ) / 2)) = 1 / σ ^ 3 := by
    rw [Real.rpow_neg (by norm_num), hσe, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      one_div]
    congr 2; push_cast; ring
  have hMc : M ^ 3 = max (‖U‖ ^ 3) (‖u‖ ^ 3) := by
    rcases le_total ‖U‖ ‖u‖ with h | h
    · rw [hMdef, max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 3)]
    · rw [hMdef, max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 3)]
  rw [h3, ← hMc, hAdef, hτ']
  field_simp
  ring

/-- **(C) (7.2)**, assembled from `Z7d_core` and the a.e. identifications. -/
theorem Z7d_7_2 (h214 : Imported.Lemma214) (h215 : Imported.Lemma215) (H : SmoothH) :
    ∃ c₄₃ c₄₄ c₄₅ : ℝ, 0 < c₄₃ ∧ 0 < c₄₄ ∧ 0 < c₄₅ ∧
      ∀ (d N p : ℕ) (τ : ℝ) (F E : ℕ → Measure (Vec d)), 1 ≤ d → 1 ≤ p → p ≤ N → 1 ≤ τ →
        (∀ k, StdSummand d τ (F k)) → (∀ k, ClassA d τ (E k) ∧ SameMom123 (F k) (E k)) →
        let src : ℕ → Measure (Vec d) := fun k => Psi H (E k)
        let tgt : ℕ → Measure (Vec d) := fun k => if k % 2 ^ p = 0 then Psi H (E k) else F k
        ∀ SF SG : CDFSystem d, IsCDFSystem N (piLaws N tgt) SF → IsCDFSystem N (piLaws N src) SG →
          ∀ᵐ y ∂(piLaws N src),
            let X := schemeX SG SF N (ext0 y)
            let Y := ext0 y
            let dt := (d : ℝ) ^ ((3 : ℝ) / 2) * τ
            (∀ n k : ℕ, 1 ≤ n → n ≤ N → k < 2 ^ (N - n) →
              τ ^ 2 * (d : ℝ) ^ 3 * p / (2 : ℝ) ^ ((n : ℝ) - p) ≤ c₄₃ →
              max (max ‖blockSum X n k‖ ‖blockSum Y n k‖) ‖blockDiff X n k‖ ≤ c₄₅ * 2 ^ n / dt →
              ‖blockDiff X n k - blockDiff Y n k‖ ≤
                c₄₄ * (d : ℝ) ^ 2 * τ ^ 2 / (2 : ℝ) ^ ((n : ℝ) / 2) *
                  (1 + (2 : ℝ) ^ (-(3 * (n : ℝ) / 2)) *
                    max (‖blockSum X n k‖ ^ 3) (‖blockDiff X n k‖ ^ 3)) +
                ‖blockSum X n k - blockSum Y n k‖ / 8) := by
  obtain ⟨c43, c44, c45, h43, h44, h45, hcore⟩ := Z7d_core h214 h215 H
  refine ⟨c43, c44, c45, h43, h44, h45, fun d N p τ F E hd hp hpN hτ hF hE => ?_⟩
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
  filter_upwards [Z7_SG_ae src hS SG hSG, Z7_SF_ae tgt src hT hS hac SF SG hSF hSG,
    Z7c_src_unit src hS hac SG hSG] with y hG hF' hU
  intro X Y dt n k hn hnN hk h1 h2
  simp only [X, Y, dt] at h1 h2 ⊢
  rw [(eq_5_12 d SG SF N (ext0 y) n k hnN).1, (eq_5_12 d SG SF N (ext0 y) n k hnN).2 hn] at h2 ⊢
  exact hcore d N p τ F E hd hp hτ hF hE n k hn hnN hk h1
    (fun j v => SG.diff n k j (blockSum (ext0 y) n k) v)
    (fun j x => SF.diff n k j (schemeU SG SF N (ext0 y) (N - n) k) x)
    (schemeU SG SF N (ext0 y) (N - n) k) (blockSum (ext0 y) n k) (blockDiff (ext0 y) n k)
    (hG n k hn hnN hk) (hU n k hn hnN hk) (hF' n k hn hnN hk) h2

end Zaitsev.Proved
