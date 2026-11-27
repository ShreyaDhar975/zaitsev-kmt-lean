# Blueprint: Zaitsev (1998), "Multidimensional version of the results of Komlós, Major and Tusnády for vectors with finite exponential moments", ESAIM P&S 2, 41–108

Target: Lean 4 v4.36.0 / Mathlib v4.36.0, lake lib `Zaitsev` (directory `Zaitsev/`).

**Sources used.** `paper_text.txt` is badly garbled: Greek letters come out as `/`, so τ, λ, σ, δ, β and Λ cannot be told apart. I rendered the original PDF page by page with a PDFKit Swift script (no pdftoppm needed; the script can be re-run) and read the statements off the page images. Every statement below was checked against the page images, not the text dump. Paper page numbers are 41–108. PDF page = paper page − 40.

Notation: |x| = max_j |x_j| (max norm), ‖x‖ = Euclidean norm, L(b) = max{1, log b}. Unindexed c, c_1, c_2, … are **absolute** constants: they do not depend on d, n, τ, λ or the distributions. Constant numbering restarts in each section, except that Sections 6–9 share one numbering (c_1,…,c_71).

---------------------------------------------------------------------

## 0. Executive summary (honest assessment)

* **The paper is not self-contained.** Its analytic core is **Lemmas 2.14 and 2.15**: non-uniform local limit theorems for *conditional* densities of smooth distributions in A_d(τ). They are proved in Zaitsev (1996b, Sib. Math. J. 37, Lemmas 6.1 and 7.1), not here. Formalizing them is a separate research-size project. **Recommendation:** state them as `Prop`s (`Imported.Lemma214`, `Imported.Lemma215`), specialised to the covariance σ²·I (the only case the paper ever uses). Pass them as explicit hypotheses to everything downstream. Do **not** use `axiom`.
* Other imported facts. Most can be proved inside the project:
  * Lemma 2.4 (from Zaitsev 1986): easy to reprove.
  * Lemma 5.1 (from Einmahl 1986/89): combinatorial, reprovable.
  * Correctness of the multivariate Rosenblatt/dyadic scheme (Section 5): only referenced (KMT p.117, Sakhanenko pp.30–33, Einmahl Thm 6). It must be proved, and it is the largest piece of measure-theoretic infrastructure.
  * The Berkes–Philipp gluing lemma: doable with Mathlib kernels.
  * The "Bernstein-type connection" used for (6.14) and for L(η) ∈ A_d(c_70) in Lemma 9.2: the proofs are "elementary and omitted". This is a real soft spot; see §4.
* Everything else (Sections 3, 4, 6, 7, 8, 9) is elementary but very long epsilon-management. It is formalizable. Section 8 is the biggest single block (≈ 20 pages of nested inequalities with random indices).
* Corollary 1.4 is "easily derived". It needs (i) the claim F ∈ A_d(c(F)), (ii) normalisation, and (iii) a blocking argument that is **not** in the paper. Naive dyadic blocks give only O(log² n). Doubly-exponential blocks work; see §4.
* Effort estimate. With 2.14/2.15 as hypotheses: ~14 work packages, roughly 15–25k lines of Lean, dominated by WP7 (dyadic scheme), WP8 (characteristic-function verification) and WP11–12 (Section 8). Proving 2.14/2.15 too probably at least doubles that.

---------------------------------------------------------------------

## 1. Complete list of definitions, notation and results

Format for each item: **Id** (page). Statement. *Deps*: … *Proved in*: … *Difficulty*: … *Sketch*: …

### Section 1 (Introduction)

**(1.1) Δ(X,Y)** (p.41). Δ(X,Y) = max_{1≤k≤n} |Σ_{i≤k} X_i − Σ_{i≤k} Y_i|, in the max norm. Sometimes written Δ(X̃,Ỹ).

**Notation 1.1** (p.42).
* z ∈ ℝ^d or ℂ^d, with ⟨x,y⟩ = Σ x_j ȳ_j. For real x and complex z, ⟨z,x⟩ = Σ z_j x_j.
* ‖z‖ = ⟨z,z⟩^{1/2}; |z| = max_j |z_j|.
* L(b) = max{1, log b}; L(ξ) is the law of ξ; cov ξ is its covariance operator; I is the identity.

**Definition 1.2 (class A_d(τ))** (p.42). Let τ ≥ 0. F ∈ A_d(τ) iff φ(z) = φ(F,z) = log ∫ e^{⟨z,x⟩} F(dx), with φ(0) = 0, is defined and analytic on {z ∈ ℂ^d : ‖z‖τ < 1}, and
|d_u d_v² φ(z)| ≤ ‖u‖ τ ⟨Dv,v⟩ for all u, v ∈ ℝ^d and ‖z‖τ < 1, where D = cov F. *(1.3)*
Here d_u is the directional derivative.

**Claim 1.2a** (p.42–43, unnumbered). Laws concentrated on the ball B_τ = {‖x‖ ≤ τ} are in A_d(cτ). So are Bernstein-type laws and infinitely divisible laws with spectral measure on B_τ.
* *Proved in*: Zaitsev (1986), pp. 205–207. Not used downstream except through (6.14) and Lemma 9.2.
* *Difficulty*: medium (bounded case).
* *Sketch*: |E e^{⟨z,ξ⟩}| stays away from 0 on a smaller ball. Then a Cauchy estimate on d_v²φ gives the third-derivative bound.

**Theorem 1.3 (main)** (p.43).
* Hypotheses: τ ≥ 1, α > 0; ξ_1,…,ξ_n with L(ξ_k) ∈ A_d(τ), E ξ_k = 0, cov ξ_k = I.
* Conclusion: on some probability space there are independent X_1,…,X_n with L(X_k) = L(ξ_k), and independent Gaussian Y_1,…,Y_n ~ N(0,I), such that
E exp( c_1(α) Δ(X,Y) / (τ d³ L(d)) ) ≤ exp( c_2(α) d^{9/4+α} L(n/τ²) ). *(1.4)*
* c_1(α), c_2(α) > 0 depend only on α.
* *Deps*: Thm 9.1, Lemma 9.2, Lemma 2.11, Lemma 2.5, closure of A_d under convolution.
* *Proved in*: §9 (p.105–106).
* *Difficulty*: easy given 9.1 and 9.2.
* *Sketch*:
  1. WLOG n = 2^N: pad with extra summands, e.g. N(0,I) vectors. This costs only constants.
  2. Choose M with τ² ≤ 2^M < 2τ².
  3. Case M ≤ N. Take block sums ξ̃_m = 2^{−M/2} Σ_{block} ξ. These are in A_d(τ 2^{−M/2}) ⊂ A_d(1), with mean 0 and cov I.
  4. Lemma 9.2 gives η̃_m with |η̃_m| ≤ c_69(1+log d) a.s., in A_d(c_70), with the same moments up to order 3.
  5. Apply Thm 9.1 with τ_1 = τ, τ_2 = 1, τ_3 = c_70, λ = c_69(1+log d). Then (λ d^{3/2} c_70)^{3/2+α} ≤ C(α) d^{9/4+2α}; rename α.
  6. Case M > N (so n < 2τ²). Take X ⟂ Y. Then X_k − Y_k ∈ A_d(τ) with cov 2I. Lemma 2.11 with t = 1/(3τ) and B² = 2n gives E e^{Δ/(3τ)} ≤ 3de². Conclude by Jensen.

**Corollary 1.4** (p.43). If E e^{⟨h,ξ⟩} < ∞ for h in a neighbourhood V of 0, there exist i.i.d. X_1, X_2, … ~ L(ξ) and independent Gaussians Y_k (same mean and covariance) on one probability space, with Σ_{j≤n} X_j − Σ_{j≤n} Y_j = O(log n) a.s.
* *Deps*: Claim 1.4a, Thm 1.3, an infinite product of probability spaces, Borel–Cantelli.
* *Proved in*: not proved ("one can easily derive").
* *Difficulty*: medium-hard.
* *Sketch (supplied here)*:
  1. Prove Claim 1.4a.
  2. Normalise: ξ' = D^{-1/2}(ξ − m) on range(D). If D is singular, ξ − m ∈ range D a.s.; reduce the dimension.
  3. Use blocks of lengths n_k = 2^{2^k}. Apply Thm 1.3 independently on each block. Glue the blocks with `Measure.infinitePi`.
  4. P(Δ_k > C·2^k) is summable, so Δ_k ≤ C·2^k eventually. Also Σ_{j≤k} 2^j ≤ 2^{k+1} ≤ 2 log₂ n for n inside block k+1. This gives O(log n).
  5. Dyadic blocks 2^k would only give O(log² n).

**Claim 1.4a** (p.43, "one can easily verify"). If E e^{⟨h,ξ⟩} < ∞ near 0, then L(ξ) ∈ A_d(c(F)).
* *Difficulty*: medium.
* *Sketch*:
  1. The mgf is analytic on a complex tube and ≠ 0 near 0, so log is analytic on a small ball.
  2. For nondegenerate D: by compactness, |d_u d_v² φ| ≤ C‖u‖‖v‖² ≤ (C/λ_min)‖u‖⟨Dv,v⟩.
  3. For degenerate D: ⟨Dv,v⟩ = 0 forces ⟨v,ξ⟩ to be constant, so d_v²φ ≡ 0.

**Theorem 1.5** (p.44).
* Hypotheses: τ ≥ 1, λ ≥ 1, α > 0; ξ̃_1,…,ξ̃_n with L(ξ̃_k) ∈ A_d(τ), E ξ̃_k = 0, cov ξ̃_k = I. Assume there exist η̃_k with the same moments of orders 1–3 as ξ̃_k, L(η̃_k) ∈ A_d(τ), and P{|η̃_k| ≤ λ} = 1 (max norm).
* Conclusion: one can construct independent X̃_k ~ L(ξ̃_k) and independent Gaussians Y_k ~ N(0,I) with
E exp( c_3(α) Δ(X̃,Y) / (λ d³ τ²) ) ≤ exp( c_4(α) (λ d^{3/2} τ)^{3/2+α} L(n) ).
* *Deps*: Thm 6.4, the §8 construction, Lemmas 8.1–8.3, Hölder.
* *Proved in*: §8 (p.100).
* *Difficulty*: very hard (it is the whole of §8).
* *Sketch*:
  1. WLOG α ≤ 1/5 and n = 2^N. Set v = 2/(3+α).
  2. Thm 6.4 couples the Gaussians Y with Ỹ_k ~ Ψ(L(η̃_k)).
  3. §8 constructs X̃ as a measurable function of Ỹ, with E exp(εΔ(X̃,Ỹ)) ≤ exp(aN(λd^{3/2}τ)^{1/v}) and ε = a_1²/(512 λ d³ τ²).
  4. Use N ≤ c log n + p and p ≤ a_7(λ d^{3/2} τ)^{α/2}. Combine the two couplings with Cauchy–Schwarz.

**Theorem 1.6** (p.44).
* Hypotheses: as Thm 1.3, plus E⟨ξ_k,u⟩⟨ξ_k,v⟩⟨ξ_k,w⟩ = 0 for all u,v,w *(1.6)*.
* Conclusion: E exp( c_5(α) Δ(X,Y)/(d³τ) ) ≤ exp( c_6(α) d^{9/4+α} L(n/τ²) ) *(1.7)*.
* *Deps*: Thm 9.1, Def 6.3 (the vector K), (6.14).
* *Proved in*: §9 (p.106).
* *Difficulty*: easy given 9.1.
* *Sketch*: same as Thm 1.3, but take η̃_m = √2·K. It is symmetric, has cov I, satisfies |η̃| ≤ √2, and lies in A_d(√2 c_14). Its third moments are 0, matching those of the block sums.

**Remark 1.7** (p.44). Symmetric laws satisfy (1.6). Further remarks are discussion only.

**(1.8)** δ_j(N) = |Σ_{k≤j} Ỹ_k − Σ_{k≤j} X̃_k|. Defined formally in (8.28).

### Section 2 (Notation and auxiliary results)

**Notation 2.1** (p.47).
* F_d: all Borel probability laws on ℝ^d. G_d: the Gaussian ones. θ: a generic quantity with |θ| ≤ 1. E_a: Dirac mass at a. F̂: characteristic function. FG = F∗G (convolution).
* Φ(F): the Gaussian law with the same mean and covariance as F. Φ_σ, φ_σ: the N(0,σ²) distribution function and density.
* **Conjugate (Cramér) transform** (2.1): F̄(h){dx} = (E e^{⟨h,ξ⟩})^{-1} e^{⟨h,x⟩} F{dx}, for ‖h‖τ < 1. ξ̄(h) denotes a vector with law F̄(h).
* **(2.2)**: the conjugate of a convolution is the convolution of the conjugates.
* *Difficulty of (2.2)*: easy (Fubini).

**Definition 2.2 (pairs R_d(τ,ε))** (p.47). (F_1,F_2) ∈ R_d(τ,ε) iff both F_k ∈ A_d(τ) and, for all u, v ∈ ℝ^d,
|d_u d_v² g_1(0) − d_u d_v² g_2(0)| ≤ ε‖u‖τ⟨Dv,v⟩ and |d_v² g_1(0) − d_v² g_2(0)| ≤ ε²⟨Dv,v⟩. *(2.3)*
Here g_k = φ(F_k, ·), D_k = cov F_k, D = D_1 + D_2.

**Remark 2.3**. ε = 0 means identical cumulants of orders 2 and 3. *Only ε = 0 is ever used.*

**Unnumbered facts (p.48)**:
* (a) monotone in τ;
* (b) A_d(τ) is closed under convolution;
* (c) A_d(0) = G_d;
* (d) Prokhorov stability π(F, Φ(F)) ≤ c d² τ L(τ^{-1}) — **not used**, skip.
* *Difficulty*: (a), (b) easy. "G_d ⊂ A_d(τ) for all τ" is easy. Equality in (c) is medium and only ⊇ is used.

**Lemma 2.4** (p.48; from Zaitsev 1986, Lemma 2.1). τ ≥ 0, F = L(ξ) ∈ A_d(τ), ‖h‖τ < 1, Eξ = 0, D = cov ξ, D(h) = cov ξ̄(h). Then:
* a) ⟨D(h)u,u⟩ = ⟨Du,u⟩(1 + θ‖h‖τ) *(2.4)*;
  log E e^{⟨h,ξ⟩} = ½⟨Dh,h⟩(1 + θ‖h‖τ/3) *(2.5)*;
  log E e^{i⟨h,ξ⟩} = −½⟨Dh,h⟩(1 + θ‖h‖τ/3) *(2.6)*.
* b) If ‖h‖τ ≤ ½, then F̄(h) ∈ A_d(2τ).
* *Deps*: Def 1.2, plus differentiation under the integral (∇φ(0) = mean, ∇²φ(0) = D).
* *Proved in*: external, but easy to reprove.
* *Difficulty*: medium (mostly Lean analytic infrastructure).
* *Sketch*:
  * Taylor along t ↦ φ(th) with an integral remainder; the third derivative is bounded by (1.3).
  * (2.4): D(h) = ∇²φ(h), and the difference with ∇²φ(0) is bounded via d_h d_u².
  * b): φ_{F̄(h)}(z) = φ(z+h) − φ(h), then use (2.4).

**Lemma 2.5** (p.48).
* Hypotheses: F = L(ξ) ∈ A_d(τ); A: ℂ^d → ℂ^m linear with A(ℝ^d) ⊂ ℝ^m; y ∈ ℝ^m.
* Conclusion: L(Aξ + y) ∈ A_m(‖A‖τ); L(αξ) ∈ A_d(|α|τ); any coordinate sub-vector ξ̃ ∈ ℝ^k has L(ξ̃) ∈ A_k(τ).
* *Proved in*: §2.
* *Difficulty*: easy-medium.
* *Sketch*: ρ(z) = φ(A*z) + ⟨z,y⟩, and the chain rule (2.8).

**Corollary 2.6** (p.49). The same transformations applied to a pair in R_d(τ,0) give a pair in R_m(‖A‖τ,0), R_d(|α|τ,0) or R_k(τ,0). *Difficulty*: easy.

**Lemma 2.7** (p.49). If ξ^{(1)} ⟂ ξ^{(2)} with laws in A_{d_k}(τ), then L(ξ^{(1)}, ξ^{(2)}) ∈ A_{d_1+d_2}(τ). *Difficulty*: easy. *Sketch*: φ splits as a sum.

**Lemma 2.8** (p.49). The analogue of 2.7 for pairs in R(τ,0). *Difficulty*: easy.

**Remarks 2.9, 2.10**. Finite-product versions; 2.7 also follows from 2.5 plus convolution closure. *Difficulty*: easy. Lean: state with `Fin m`-indexed products directly.

**Lemma 2.11 (maximal exponential inequality)** (p.49).
* Hypotheses: X_i independent with L(X_i) ∈ A_d(τ) and E X_i = 0; S_i partial sums; 0 ≤ hτ < 1, 0 ≤ tτ < ½; ξ = max_i |S_i|; B² = λ_max(cov S_n).
* Conclusion:
  * E e^{h|S_n|} ≤ 2d e^{h²B²};
  * E e^{tξ} ≤ 3d e^{4t²B²};
  * P{ξ ≥ x} ≤ 2d max{exp(−x²/4B²), exp(−x/4τ)}. *(2.9)*
* *Deps*: Lemma 2.5 (coordinates), convolution closure, (2.5), Doob's maximal inequality (Mathlib `MeasureTheory.maximal_ineq`).
* *Proved in*: §2.
* *Difficulty*: medium.
* *Sketch*:
  1. Reduce to d = 1 by a union bound over coordinates (factor d).
  2. (2.10): E e^{±hS_n} ≤ exp(⅔h²B²).
  3. exp(h|S_i|) is a nonnegative submartingale. Doob gives P ≤ 2exp(h²B² − hx).
  4. Optimise: h = x/2B² if that is < 1/(2τ), else h = 1/(2τ).
  5. Integrate the tail bound with h = 2t.
* *I verified all constants.*

**Definition 2.12 (smooth subclass A*_d(τ,δ,ρ))** (p.50). F ∈ A_d(τ) such that, for all h with ‖h‖τ < 1 and all v:
(2π)^{-d} ∫_{ρ‖t‖τd ≥ 1} |F̂_h(t)| dt ≤ τ²d² / (σ²(2π)^{d/2}(det D)^{1/2}) *(2.12)*
(2π)^{-d} ∫_{ρ‖t‖τd ≥ 1} |⟨t,v⟩ F̂_h(t)| dt ≤ ⟨D^{-1}v,v⟩^{1/2} / (δ(2π)^{d/2}(det D)^{1/2}) *(2.13)*
* Here F_h = F̄(h), D = cov F, and σ² is the minimal eigenvalue of D.
* (2.14): F̂_h(t) = E e^{⟨h+it,ξ⟩} / E e^{⟨h,ξ⟩}.
* Only (δ,ρ) = (4,4) is used.

**Notation 2.13** (p.50–51). x' = (x_1,…,x_{d−1}); D' is the top-left (d−1)×(d−1) block; F' = L(ξ').

**Lemma 2.14 [IMPORTED: Zaitsev 1996b, Lemma 6.1]** (p.51).
* Hypotheses:
  * τ ≥ 0, F = L(ξ) ∈ A*_d(τ,4,4) and, if d ≥ 2, F' ∈ A*_{d−1}(τ,4,4) *(2.15)*;
  * Eξ = 0; ξ_d uncorrelated with ξ'; σ² = ⟨De_d,e_d⟩ is the minimal eigenvalue of D;
  * p = density of F, p' = density of ξ', p^{(d)}(x_d|x') = p(x)/p'(x'); G = the conditional law of ξ_d given ξ' = x'.
* Conclusion: there are absolute c_1,…,c_6 such that the following hold whenever τd^{3/2}/σ ≤ c_1 and |(D')^{-1/2}x'| ≤ c_2σ/(d^{3/2}τ). **Note the max norm here.**
  * For d ≥ 2 there is h' = h'(x') with E ξ̄'(h') = x'. Put h = (h',0) and y_0 = E⟨ξ̄(h),e_d⟩. Then
    |y_0| ≤ 2.88τ‖(D')^{-1/2}x'‖² ≤ 2.88τ‖x'‖²/σ². *(2.16)*
  * If |w| ≤ c_3σ²/(dτ), the density v of G E_{−y_0} satisfies
    v(w) = φ_σ(w) exp(θc_4 (τ/σ)(d^{3/2} + d‖(D')^{-1/2}x'‖(1 + w²/σ²) + |w|³/σ³)) *(2.17)*
    (1/(2√(2π)σ)) e^{−w²/σ²} ≤ v(w) ≤ (2/(√(2π)σ)) e^{−w²/4σ²}. *(2.18)*
  * For all w: v(w) ≤ (c_5/σ) exp(−min{w²/4σ², c_6|w|/(dτ)}). *(2.19)*
  * For d = 1, all the x' quantities are 0.
* *Difficulty*: very hard (multivariate saddle-point local CLT). Not proved in this paper.

**Lemma 2.15 [IMPORTED: Zaitsev 1996b, Lemma 7.1]** (p.51–52).
* Hypotheses:
  * (F_1,F_2) ∈ R_d(τ,0), each F_k satisfying (2.20) (= (2.15)); means 0; common D = D_k; last coordinate uncorrelated with the rest; σ² = ⟨De_d,e_d⟩ minimal.
  * x'_1, x'_2 are conditioning points; h'_k, h_k, y_k = E⟨ξ̄_k(h_k),e_d⟩ are as in 2.14.
  * Λ = ‖(D')^{-1/2}(x'_1 − x'_2)‖ and Γ = max_k ‖(D')^{-1/2}x'_k‖ *(2.21)*.
* Conclusion, under τd^{3/2}/σ ≤ c_7 and |(D')^{-1/2}x'_k| ≤ c_8σ/(d^{3/2}τ):
  * |y_1 − y_2| ≤ c_9(τ²σ^{-1}Γ³ + τΛΓ). *(2.22)*
  * For |w| ≤ c_10σ²/(dτ):
    v_1(w) = v_2(w) exp(θc_11(τ²/σ²)(d² + (Γ² + στ^{-1}Λ)(d + w²/σ²) + w⁴/σ⁴)). *(2.23)*
  * For 8σ ≤ w ≤ c_10σ²/(dτ): (d/dz) log v_k(z)|_{z=w} ≤ −w/(8σ²) and (d/dz) log v_k(z)|_{z=−w} ≥ w/(8σ²). *(2.24)*
* *Difficulty*: very hard. Imported.

### Section 3 (quantiles under Lemma 2.14)

**Lemma 3.1** (p.52). Under Lemma 2.14's conditions there are absolute c_1,…,c_4 such that
Φ_σ(z − γ(z)) < ∫_{−∞}^z v(y) dy < Φ_σ(z + γ(z)) *(3.1)*
for τd^{3/2}/σ ≤ c_1, |(D')^{-1/2}x'| ≤ c_2σ/(d^{3/2}τ) and |z| ≤ c_3σ²/(dτ), where
γ(z) = c_4τ(d^{3/2} + dδ(1 + |z|/σ) + z²/σ²) and δ = ‖(D')^{-1/2}x'‖. *(3.2)*
* *Deps*: Lemmas 3.2, 3.3, (2.17), (2.19).
* *Proved in*: §3.
* *Difficulty*: medium (pure real analysis, long).
* *Sketch*:
  1. For |z| ≥ 4σ use Lemma 3.3.
  2. For |z| ≤ 4σ, (2.17) gives v = φ_σ(1 + θc(d^{3/2} + dδ)τ/σ) on |y| ≤ 4σ. Integrate.
  3. Absorb the additive error into a shift ψ = c_23τ(d^{3/2} + dδ) ≤ σ, using φ_σ ≥ e^{−8}/(√(2π)σ) near z (3.54)–(3.58).

**Lemma 3.2** (p.53). For 4σ ≤ z ≤ b = c_7σ²/(dτ) (and the small-parameter conditions):
∫_{z+β(2z)}^{b} φ_σ ≤ ∫_z^b v ≤ ∫_{z−β(z)}^{∞} φ_σ, and symmetrically on [−b,−z] *(3.4)–(3.5)*,
where β(z) = c_8τ(d^{3/2} + dδ + z(dδ/σ + z/σ²)) ≤ z/8 *(3.6)*.
* *Deps*: (2.17).
* *Difficulty*: medium.
* *Sketch*: substitutions y = f_±(u) = u ± β(u). Use the monotonicity facts (3.12)–(3.20): f'_± ∈ [½, 3/2] and inverse-function bounds. Compare the exponents.

**Lemma 3.3** (p.55). For 4σ ≤ z ≤ c_13σ²/(dτ):
∫_{z+β(2z)}^∞ φ_σ < ∫_z^∞ v < ∫_{z−β(z)}^∞ φ_σ (3.32), and the left tail likewise (3.33), with β(z) = c_14(…) ≤ z/4 (3.34).
* *Deps*: Lemma 3.2, (2.19).
* *Difficulty*: medium.
* *Sketch*: the tail beyond b is ≤ (c_15dτ/c_17)exp(−c_17c_7σ²/(d²τ²)) (3.36). This is dominated by the Gaussian mass gained from the shift ((3.40), (3.41)).

### Section 4 (quantiles under Lemma 2.15)

**Lemma 4.1** (p.59). Under Lemma 2.15's conditions:
∫_{−∞}^{z−ϕ(z)} v_1 < ∫_{−∞}^z v_2 < ∫_{−∞}^{z+ϕ(z)} v_1 *(4.1)*
for τd^{3/2}/σ ≤ c_1, |(D')^{-1/2}x'_k| ≤ c_2σ/(d^{3/2}τ) and |z| ≤ c_3σ²/(dτ), where
ϕ(z) = c_4(τ²/σ)(d² + δ(d + |z|/σ) + |z|³/σ³) and δ = Γ² + στ^{-1}Λ. *(4.2)*
* *Deps*: Lemmas 4.2, 4.3, (2.18) (from 2.14, applied to v_1), (2.23).
* *Difficulty*: medium.
* *Sketch*: as for 3.1, but with threshold 10σ and the comparison measure v_1 dy instead of φ_σ. Uses (2.18) as a two-sided Gaussian envelope for v_1.

**Lemma 4.2** (p.59). For 10σ ≤ z ≤ b = c_7σ²/(dτ):
∫_{z+β(5z/4)}^b v_1 ≤ ∫_z^b v_2 ≤ ∫_{z−β(z)}^∞ v_1, and the negative side likewise *(4.4)–(4.5)*,
with β(z) = c_8τ²σ^{-1}(d² + dδ + z(δ/σ + z²/σ³)) ≤ z/8 *(4.6)*.
* *Deps*: (2.23), (2.24).
* *Difficulty*: medium.
* *Sketch*: substitutions y = g_±(u). Here log v_1(y) − log v_1(u) is controlled by the log-concavity bound (2.24); see (4.25), (4.28).

**Lemma 4.3** (p.62). The tail version of 4.2 on [z, ∞), with β ≤ z/4 (4.32)–(4.34). *Deps*: 4.2, (2.19), (2.18). *Difficulty*: medium.

### Section 5 (dyadic scheme)

**Setup (5.1)–(5.6)** (p.66).
* Inputs: independent ξ_1,…,ξ_{2^N} (targets) and independent Y_1,…,Y_{2^N} (given, absolutely continuous), all with laws in A_d(cτ).
* Partial sums S̃_k; block sums U*_{m,k} = S̃_{(k+1)2^m} − S̃_{k2^m}; differences Ũ*_{n,k} = U*_{n−1,2k} − U*_{n−1,2k+1}.
* The same notation for Y: T_k, V_{m,k}, Ṽ_{n,k}.
* r.c.d.f.s:
  * F^{(j)}_{N,0}(·|x_1..x_{j−1}): law of the j-th coordinate of U*_{N,0} given its first j−1 coordinates.
  * F̃^{(j)}_{n,k}(·|y; x_1..x_{j−1}): law of the j-th coordinate of Ũ*_{n,k} given U*_{n,k} = y and its first j−1 coordinates.
  * G^{(j)}, G̃^{(j)}: the same for V.
* Rosenblatt construction:
  * U^{(j)}_{N,0} = (F^{(j)}_{N,0})^{-1}(G^{(j)}_{N,0}(V^{(j)}_{N,0} | V^{(<j)}_{N,0}) | U^{(<j)}_{N,0}), with the quantile function F^{-1}(t) = sup{x : F(x) ≤ t}.
  * Ũ^{(j)}_{n,k} by (5.8)–(5.9).
  * U_{n−1,2k} = ½(U_{n,k} + Ũ_{n,k}), U_{n−1,2k+1} = ½(U_{n,k} − Ũ_{n,k}) *(5.10)*.
  * X_k = U_{0,k−1} *(5.11)*.

**Claim 5.0 (correctness of the scheme)** (p.68). The joint law of (U_{n,k}) equals that of (U*_{n,k}). In particular the X_k are independent with L(X_k) = L(ξ_k). Consequently (5.12): Ũ_{n,k} = U_{n−1,2k} − U_{n−1,2k+1} and U_{n,k} = U_{n−1,2k} + U_{n−1,2k+1}.
* *Proved in*: **not proved**. "Can be justified with the help of KMT p.117, Sakhanenko pp.30–33, Einmahl Thm 6". The given hint, reducing to Gaussian Z with independent coordinates, is only heuristic.
* *Difficulty*: very hard (infrastructure).
* *Sketch for Lean*:
  1. (a) One-step Rosenblatt lemma. If V is ℝ^d-valued and every conditional d.f. G^{(j)}(·|V^{<j}) is a.s. continuous, then the vector (G^{(j)}(V^{(j)}|V^{<j}))_j is i.i.d. uniform. Applying the conditional quantile maps of a target kernel then produces exactly the target law. Do this with kernels: `condDistrib`, `ProbabilityTheory.condCDF`, and a measurable quantile of a kernel CDF, which must be written.
  2. (b) Induction over levels n = N, N−1, …, 1. At each level, the conditional law of (Ũ_{n,k})_k given the coarser σ-field equals the product over k of the conditional laws given U_{n,k}. This uses the Markov/independence structure of the block sums: Ũ_{n,k} depends on the past only through U_{n,k}.
  3. (c) Continuity of the G's follows from absolute continuity of the Y's.

**Lemma 5.1** (p.68). For 1 ≤ m = (2s+1)2^r ≤ 2^N:
S_m = (m/2^N)S_{2^N} + Σ_{n=r+1}^N γ_n Ũ_{n,l_{n,m}}, with γ_n ∈ [0,1] and l_{n,m}2^n < m ≤ (l_{n,m}+1)2^n. *(5.13)*
* *Proved in*: external (Einmahl 1986 Lemma 5; Massart 1989 geometric proof).
* *Difficulty*: medium (combinatorics on binary expansions).
* *Sketch*: induction on N, splitting the top block in halves using (5.10)/(5.12). γ_n is determined by the binary digits of m.

**Remark 5.2**: citations only.

**Corollary 5.3** (p.68). |S_m − T_m| ≤ |U_{N,0} − V_{N,0}| + Σ_{n=r+1}^N |Ũ_{n,l_{n,m}} − Ṽ_{n,l_{n,m}}|. *Deps*: 5.1 applied to S and T with the same γ_n. *Difficulty*: easy.

**Remark 5.4**: U_{n,l_{n,m}} is the 2^n-block containing X_m.

### Section 6 (first step: smooth vectors with matching moments up to order 3)

**Lemma 6.1** (p.69).
* Hypotheses: 0 < α < 1; μ ∈ {0, α^{-1}} with P(μ = α^{-1}) = α³. **This α is NOT the α of the theorems; rename it in Lean.** X ⟂ K ⟂ μ; E X = E K = 0; cov X = D; cov K = (1−α)D; K symmetric; third moments finite.
* Conclusion: W = μX + K has mean 0, cov D, and the same third moments as X.
* *Proved in*: omitted (elementary).
* *Difficulty*: easy.
* *Sketch*: Eμ² = α and Eμ³ = 1. Cross terms vanish because E K = 0, E X = 0 and K is symmetric. *I checked this.*

**Fixed law H** (p.69). A symmetric law on [−1,1] with C^∞ density w and E η² = ½. Also η* = (η*_1, η*_2) with i.i.d. H coordinates, ζ = (η*_1 + η*_2, η*_1 − η*_2), H* = L(ζ); H_h, H*_h are the conjugates.
* *Lean note*: an explicit H with variance exactly ½ is fiddly. **Recommendation:** allow any fixed symmetric smooth compactly supported H with variance s_H ∈ (0,1), and use α := 1 − s_H in Def 6.3. Only absolute constants change, e.g. |Y_k| ≤ (α^{-1} + 1)λ instead of 4λ.

**Lemma 6.2** (p.69). Absolute c_1,…,c_10 with
* sup_{|h|≤c_1} sup_{|t|≥c_2} |Ĥ_h(t)| ≤ c_3 < 1 (6.2);
* |Ĥ_h(t)| ≤ e^{−t²/6} for |t| ≤ c_2 (6.3);
* sup_{|h|≤1} ∫|Ĥ_h| ≤ c_4 and sup_{|h|≤1} ∫ t²|Ĥ_h| ≤ c_5 (6.4);
* the analogues (6.5)–(6.7) for H* on ℝ² (with ‖t‖² and exponent 1/3).
* *Deps*: Lemma 2.4 (for (6.3)/(6.6)); integration by parts (8 derivatives) for (6.10)–(6.11); continuity plus compactness and |Ĥ_h(t)| < 1 for t ≠ 0 (absolute continuity) for (6.13).
* *Difficulty*: medium-hard (concrete Fourier analysis).

**Definition 6.3 (Ψ)** (p.70). Lemma 6.1 with D = I, α = ½ and K having i.i.d. H coordinates. Ψ(L(X)) := L(W) = L(μX + K).

**Claim (6.14)** (p.71). L(K) ∈ A_d(c_14), and if L(X) ∈ A_d(τ), τ ≥ 1, then Ψ(L(X)) ∈ A_d(c_15τ), c_15 ≥ 1. Ψ(L(X)) has a C^∞ density.
* *Proved in*: "use the Bernstein-type connection" (Zaitsev 1986/87/88). Omitted.
* *Difficulty*: medium-hard; see §4 for a direct route.
* *Sketch (direct)*:
  1. L(K) ∈ A_d(c) because K is bounded with independent coordinates (Lemma 2.7).
  2. Ψ(L(X)) = L(K) ∗ [⅞E_0 + ⅛L(2X)]. It suffices that the mixture M = ⅞E_0 + ⅛L(2X) is in A_d(cτ).
  3. Its log-Laplace is log(⅞ + ⅛e^{φ_X(2z)}). Since cov X = I, |φ_X(2z)| ≤ C‖z‖² is small on ‖z‖ ≤ 1/(Cτ), so there is no zero there.
  4. d_v² of the log is bounded by C‖v‖² on that ball, and a Cauchy estimate gives the third derivative ≤ Cτ‖u‖‖v‖².
  5. **Caveat**: membership needs ≤ ‖u‖τ'⟨D_M v,v⟩, and D_M = ½I is fine. Only the case cov X = I is needed.

**(6.15)**. All L(X_k) and L(U_{n,k}) are in A_d(c_15τ). *Difficulty*: easy (closure).

**Theorem 6.4** (p.71). Setup:
* τ ≥ 1; ξ̃_k ∈ A_d(τ), mean 0, cov I, k ≤ 2^N, N ≥ 1; ξ_k ~ Ψ(L(ξ̃_k));
* Y_k ~ Φ(L(ξ̃_k)) = N(0,I);
* X_k built from Y by the §5 scheme.

Conclusion: E exp(c_16Δ/(d^{3/2}τ)) ≤ exp(c_17 N L(d)), where Δ = max_{i≤2^N} |S_i − T_i|.
* *Deps*: Lemma 6.5, Cor 5.3, Lemma 2.11, (6.15).
* *Proved in*: §6.
* *Difficulty*: hard.
* *Sketch*:
  1. Tail bound P(Δ ≥ x) ≤ (15d)^N exp(−x/(c_39d^{3/2}τ)) (6.48). Integrating it gives the claim (p.78).
  2. Put y = c_40/(d^{3/2}τ) and choose M with x < 4y2^M ≤ 2x.
  3. Split Δ ≤ Δ_1 + Δ_2 + Δ_3: within-block oscillations of S and T, and the error at block endpoints.
  4. The event A = {max(Δ_1,Δ_2) < x/4} has 1 − P(A) ≤ 2^N 4d e^{−cx/(d^{3/2}τ)} by Lemma 2.11.
  5. On A every |U_{n,l}| ≤ y2^n for n ≥ M, so Lemma 6.5 applies along the path. This gives (6.61): |S_{k2^M} − T_{k2^M}| ≤ c_42d^{3/2}τ(N + W_{M,path} + Σ_{n=M}^{N−1} W_{n,sibling}).
  6. **The paper says "exactly the same arguments as in KMT pp.120–121".** The missing step is (a+b)² ≤ (1+ε)a² + (1+ε^{-1})b² with ε < 1, which makes the path terms decay geometrically.
  7. The W's are independent and E e^{W/8} ≤ 2d+1 (6.63) via Lemma 2.11 (requires c_40 ≤ c_15^{-1}). Chernoff finishes.

**Lemma 6.5** (p.71).
* a) If τd^{3/2}/2^{N/2} ≤ c_18 and |U_{N,0}| ≤ c_20 2^N/(d^{3/2}τ), then |U_{N,0} − V_{N,0}| ≤ c_19 d^{3/2}τ(1 + 2^{−N}|U_{N,0}|²) *(6.17)*.
* b) If 1 ≤ n ≤ N, τd^{3/2}/2^{n/2} ≤ c_21 and max(|U_{n,k}|, |Ũ_{n,k}|) ≤ c_23 2^n/(d^{3/2}τ), then |Ũ_{n,k} − Ṽ_{n,k}| ≤ c_22 d^{3/2}τ(1 + 2^{−n}max(|U_{n,k}|², |Ũ_{n,k}|²)) *(6.18)*.
* *Deps*: Lemma 3.1, (2.16), Lemma 2.14's hypotheses verified by (6.19)–(6.20)/(6.43)–(6.44), Lemma 6.2, (2.2), Lemmas 2.5 and 2.7.
* *Difficulty*: hard.
* *Sketch*:
  1. Verify that L(U^j_{N,0}) ∈ A*_j(c_24τ,4,4) for each j. Use the product bound |F̂_h(t)| ≤ Π_j |Ĥ_{h_j}(t_j)|^{2^N} (6.22). Split the integration region T into |t_j| ≤ c_2 and > c_2 (6.23)–(6.37).
  2. Then apply Lemma 3.1 coordinate by coordinate, (6.39)–(6.41). The conditional G is exactly Φ_σ because V is Gaussian with cov 2^N I.
  3. Remove the shift y_0 with (2.16).
  4. For b) work in ℝ^{2d} with L_{n,k} = (U_{n,k}, Ũ_{n,k}) = A·(U_{n−1,2k}, U_{n−1,2k+1}), ‖A‖ = √2. The coordinates j = d+1..2d are conditioned on the first j−1 ((6.42)–(6.47)). The 2-dimensional H* enters through the rotation ζ.
* **Gaps**: the A*-verification for b) is "omitted, does not differ", and the shift removal is done "by a suitable choice of constants".

### Section 7 (dyadic estimates with matching moments up to order 3)

**Setup** (p.79).
* p ≤ N; ξ̃_k ∈ A_d(τ) with mean 0 and cov I; η̃_k ∈ A_d(τ) with the same moments of orders ≤ 3; Y_k ~ Ψ(L(η̃_k)).
* The targets are ξ_l ~ L(Y_l) for l = (m−1)2^p + 1 (the first summand of each 2^p-block) and ξ_l ~ L(ξ̃_l) otherwise.
* X is built from Y by §5.

**Remark 7.1**. ξ_k, X_k and Y_k all share moments of orders 1–3. Deps: Lemma 6.1. Easy.

**(7.1)**. L(X_k), L(Y_k) ∈ A_d(c_15τ). Easy.

**Lemma 7.2** (p.79).
* a) If 1 ≤ n ≤ N, τ²d³p/2^{n−p} ≤ c_43 and max(|U_{n,k}|, |V_{n,k}|, |Ũ_{n,k}|) ≤ c_45 2^n/(d^{3/2}τ), then
  |Ũ_{n,k} − Ṽ_{n,k}| ≤ (c_44d²τ²/2^{n/2})(1 + 2^{−3n/2}max(|U_{n,k}|³, |Ũ_{n,k}|³)) + ⅛|U_{n,k} − V_{n,k}|. *(7.2)*
* b) If τ²d³p/2^{N−p} ≤ c_46 and |U_{N,0}| ≤ c_48 2^N/(d^{3/2}τ), then
  |U_{N,0} − V_{N,0}| ≤ c_47d²τ²2^{−N/2}(1 + 2^{−3N/2}|U_{N,0}|³). *(7.3)*
* *Deps*: Lemma 2.8, Cor 2.6 (giving (7.4): (L(L_{n,k}), L(R_{n,k})) ∈ R_{2d}(c_15√2τ, 0)), the A*-verification (7.5)–(7.20) and (7.32)–(7.35), Lemma 4.1, (2.22), (2.16).
* *Difficulty*: hard.
* *Sketch*:
  1. The smoothness now comes only from the 2^{n−p} Ψ-type summands per block (7.6), hence the condition τ²d³p ≲ 2^{n−p}.
  2. Apply Lemma 4.1 coordinatewise; the conditioning points x'_1 = L^{j−1} and x'_2 = R^{j−1} differ.
  3. (7.21) → (7.24) "estimate each summand separately", with Λ_{j−1} and Γ_{j−1} from (7.22).
  4. Induct on j ((7.25)–(7.30), and (7.40)–(7.45) for b), keeping |R^{(j)}| (resp. |V^{(j−1)}|) small so that the hypotheses keep holding.

### Section 8 (proof of Theorem 1.5)

**Parameters (8.1)–(8.7)** (p.86).
* 5/8 ≤ v < 2/3, u = 1 − v, w = 2 − 3v (so 3u − w = 1).
* c_66, c_67, c_68, a_1, a_2 from (8.3).
* p = the minimal integer with p ≥ 4 and a_1 2^{vp}/(d^{3/2}τ) ≥ 4λ.
* M = the maximal integer with τ²d³p/2^{M−p} ≥ a_2.
* N with τ²d³p/2^{N−p} < a_2 and p | N − M.
* Then N ≥ M + p and N ≥ 2p (8.7).

**Construction (8.8)** (p.87–88). Recursive in l = 0, …, (N−M−p)/p:
1. Start with Y^{[N]}_k = Ỹ_k ~ Ψ(L(η̃_k)).
2. Apply §5 + §7 to obtain Z^{[N]}. In each 2^p-block the first vector keeps a Ψ-law and the other 2^p − 1 are final X̃'s.
3. Recurse on the first vectors of the blocks (2^{N−lp} of them).
4. Finally (Y*_k = Y^{[M]}_k, 2^M of them) apply the §5 scheme to get X*_k ~ L(ξ̃_{(k−1)2^{N−M}+1}).

**Claim 8.0** (p.87–88). The final family (X̃_i) is independent with the right marginals. The family (8.20) is mutually independent.
* *Deps*: Claim 5.0.
* *Difficulty*: medium given WP7. "Easily verified by induction".

**(8.9)–(8.10)**. |Y_k| ≤ 4λ a.s. and |T| ≤ 4λ2^N a.s. Deps: Def 6.3, |η̃| ≤ λ, |K| ≤ 1. Easy.

**(8.11)–(8.14)**. Decomposition S = S^{(s)} − S^{{s}} along the dyadic path, and
|S − T| ≤ |U^{(N)} − V^{(N)}| + Σ_{n>s} |Ũ^{(n)} − Ṽ^{(n)}| + |S^{{s}}| + |T^{{s}}|.
Deps: Cor 5.3. Easy.

**Random indices** (p.89–91):
* ν (8.15)/(8.16), β_j(N) (8.31)/(8.32), β_i(N−p) (8.33)/(8.34), and μ (8.35)/(8.36). Each is the first level m from which on certain path sums stay below thresholds a_1 2^{um+vn}/(d^{3/2}τ).
* (8.21) U_0^{(n)} = U^{(n)} − V_*^{(n−p)}: the part of the block made of already-final X̃'s.
* (8.22)–(8.30): S_0, S_*, T_* and δ_j(N) ≤ δ̄_j(N) + δ_i(N−p).
* (8.37)–(8.39): ρ_j(N) = 5λ2^{β_j(N)}; γ_j(N) = 10λ2^μ if μ ≤ N, and U + 22λ2^N otherwise.

**Lemma 8.1** (p.92).
δ_j(N) + ρ_j(N) ≤ δ_i(N−p) + ρ_i(N−p) + γ_j(N) *(8.40)*, and
E exp(ε(δ_j(N)+ρ_j(N))) ≤ E exp(ε(δ_i(N−p)+ρ_i(N−p))) · E exp(εγ_j(N)) *(8.41)*.
* *Deps*: Lemma 7.2 (a) and (b), (8.43)–(8.60), independence of (8.71) and (8.72).
* *Difficulty*: very hard (bookkeeping).
* *Sketch*: downward induction n = N−1, …, μ proving (8.58)–(8.60) with Lemma 7.2(a). This is the core estimate. I spot-checked (8.45) and (8.54)–(8.60): consistent.

**ε** (8.73): ε = a_1²/(512λd³τ²) ≤ a_1/(16d^{3/2}τ).

**Lemma 8.2** (p.96). E exp(εγ_j(N)) ≤ exp(a_3p(λd^{3/2}τ)^{1/v}) *(8.74)*.
* *Deps*: Lemma 2.11, Hölder, the definition of μ.
* *Difficulty*: hard.
* *Sketch*: split on χ = 1{μ = N+1} (8.76)–(8.81) and sum over μ = m (8.83)–(8.88).

**Lemma 8.3** (p.98). If N = M then E exp(ε(δ_j(M) + ρ_j(M))) ≤ exp(a_4p(λd^{3/2}τ)^{1/v}) *(8.89)*.
* *Deps*: Lemma 2.11, ρ_j(M) ≤ 10λ2^M.
* *Difficulty*: medium.

**(8.94)–(8.100)**. b(N) = max_m E exp(ε(δ_m(N) + ρ_m(N))) and r(N) = max_m E exp(εγ_m(N)).
* b(N) ≤ b(N−p)r(N), so b(N) ≤ exp(a_5N(λd^{3/2}τ)^{1/v}) (8.97).
* E exp(εΔ(X̃,Ỹ)) ≤ Σ_m E exp(εδ_m) ≤ exp(aN(…)^{1/v}) (8.98).
* The case N ≤ M is (8.100).
* *Difficulty*: medium given 8.1–8.3.
* *Note*: Δ is controlled only at the very end, by a union bound over m. This is why there is no sup inside δ_j.

**Proof of Theorem 1.5** (p.100). (8.101)–(8.104) as summarised under Thm 1.5.

### Section 9 (proofs of Theorems 1.3 and 1.6)

**Theorem 9.1** (p.100–101).
* Hypotheses: τ_1 ≥ τ_2 ≥ 1, τ_3 ≥ τ_2, λ ≥ 1, α > 0; ξ_k ∈ A_d(τ_1), mean 0, cov I; n = 2^N ≥ τ_1²τ_2^{−2}; M ≤ N with τ_1² ≤ 2^Mτ_2² < 2τ_1² (9.1); ξ̃_m = 2^{−M/2}(block sums of length 2^M) (9.2); η̃_m with the same moments of orders ≤ 3, L(η̃_m) ∈ A_d(τ_3) and |η̃_m| ≤ λ.
* Conclusion: there is a coupling with
E exp( c_7(α) τ_2 Δ(X,Y) / (λd³τ_1τ_3²) ) ≤ exp( c_8(α)(λd^{3/2}τ_3)^{3/2+α} L(nτ_2²/τ_1²) ).
* *Deps*: Thm 1.5, Lemmas 2.5 and 2.11, Berkes–Philipp gluing, Hölder.
* *Difficulty*: medium.
* *Sketch*:
  1. Apply Thm 1.5 to the ξ̃_m.
  2. Gluing: realise the individual X_k and Y_k with the given block sums. X_k comes from a kernel conditional on its block sum; Y from Gaussian conditioning. Use Mathlib `Kernel.exists_measurable_map_eq_unitInterval` plus independent uniforms.
  3. Δ ≤ Δ_1 + Δ_2 + Δ_3 with Δ_3 = 2^{M/2}Δ(X̃,Ỹ).
  4. Lemma 2.11 with t = b = c_3/(λd³τ_3²2^{M/2}) (so bτ_1 < ½; checked) gives E e^{bΔ_l} ≤ 2^{N−M}·3de.
  5. Hölder with exponent 3.

**Lemma 9.2** (p.102). If F = L(ξ) ∈ A_d(1), Eξ = 0 and cov ξ = I, there exist η and absolute c_69, c_70 ≥ 1 with
Eη = 0, cov η = I, |η| ≤ c_69(1 + log d) a.s., L(η) ∈ A_d(c_70) *(9.13)*,
and equal third moments *(9.14)*.
* *Deps*: Lemma 9.3, Lemma 2.11 (tail (9.20)), Def 6.3 (K), (6.14)-type membership.
* *Difficulty*: hard (the A_d(c_70) part is very hard as written; see §4).
* *Sketch*:
  1. Use cubic layers A_j = {R(j−1) ≤ |x| < Rj} with R = 4c_71(1 + log d), and write F = Σ q_jG_j.
  2. Rescale layer j ≥ 2 by s^{1/3}/(dj) with weight d³j³q_j/s, and multiply by an independent μ from Lemma 9.3 with γ = 1 − 1/(8d). This preserves third moments and keeps |η_1| ≤ 3R.
  3. The covariance D_1 of η_1 satisfies 1 − 1/(4d) ≤ D_1 < 1 (9.31)–(9.33).
  4. Add η_2 = √2 D_2^{1/2}K with D_2 = I − D_1 (symmetric, ‖η_2‖ ≤ 1).
* *Checks*: I verified (9.24), (9.31)–(9.34) and the support bound.
* *Typos*: p.103 says "Lemma 9.2 with γ = 1 − 1/(8d)", which should be Lemma 9.3; (9.26)'s sum should start at j = 2.

**Lemma 9.3** (p.102; Yurinskii). For 0 < γ < 1, let μ take the values (1 ± (1+4γ³)^{1/2})/(2γ) with probabilities ½ ∓ 1/(2(1+4γ³)^{1/2}). Then Eμ = 0, Eμ² = γ, Eμ³ = 1.
* *Difficulty*: easy. μ solves γμ² = μ + γ². Verified.

**Proofs of Thm 1.3 and Thm 1.6** (p.105–106): see their entries above.

---------------------------------------------------------------------

## 2. Proposed Lean modelling

**Ambient type.** Use `Vec d := Fin d → ℝ`. **Mathlib's norm on `Fin d → ℝ` is already the sup norm, i.e. the paper's |·|.** Define the Euclidean norm `enorm2 x := √(Σ x_i²)` and the inner product `∑ i, u i * x i` (or `dotProduct`). Use EuclideanSpace only where a Hilbert structure is really needed (e.g. `stdGaussian`). Complex points are `Fin d → ℂ` with `cnorm2 z := √(Σ |z_i|²)`.

**Laws, not random variables.** Model distributions as `F : Measure (Vec d)` with `IsProbabilityMeasure F`.
* "There exist random vectors on some probability space" becomes an existential **coupling measure**: `∃ μ : Measure ((Fin n → Vec d) × (Fin n → Vec d))`, probability, with `μ.map Prod.fst = Measure.pi F` and `μ.map Prod.snd = Measure.pi (fun _ => stdGauss d)`.
* This avoids universe-polymorphic `∃ Ω`. It is equivalent, since `Measure.pi` encodes independence plus the marginals.
* Intermediate results (§§5–8) are best stated as **measurable maps**: X̃ = Φ(Ỹ) with `(law Ỹ).map Φ = Measure.pi (targets)`. The whole Thm 1.5 construction is a deterministic function of the Gaussian vector. Only Thm 9.1 (gluing) needs extra randomness, which is supplied by `Kernel.exists_measurable_map_eq_unitInterval`.

**A_d(τ)** (definitions below type-check against this Mathlib; checked with `lc.sh`):
```lean
abbrev Vec (d : ℕ) := Fin d → ℝ
noncomputable def enorm2 {d} (x : Vec d) : ℝ := Real.sqrt (∑ i, x i ^ 2)
noncomputable def cnorm2 {d} (z : Fin d → ℂ) : ℝ := Real.sqrt (∑ i, Complex.normSq (z i))
noncomputable def Lg (b : ℝ) : ℝ := max 1 (Real.log b)
noncomputable def cLaplace {d} (F : Measure (Vec d)) (z : Fin d → ℂ) : ℂ :=
  ∫ x, Complex.exp (∑ i, z i * (x i : ℂ)) ∂F
noncomputable def covQuad {d} (F : Measure (Vec d)) (v : Vec d) : ℝ :=   -- ⟨Dv,v⟩
  ∫ x, (∑ i, v i * x i - ∫ y, ∑ i, v i * y i ∂F) ^ 2 ∂F
def ofReal {d} (u : Vec d) : Fin d → ℂ := fun i => (u i : ℂ)
def ClassA (d : ℕ) (τ : ℝ) (F : Measure (Vec d)) : Prop :=
  IsProbabilityMeasure F ∧
  (∀ z, cnorm2 z * τ < 1 → Integrable (fun x => Complex.exp (∑ i, z i * (x i : ℂ))) F) ∧
  ∃ φ : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ φ {z | cnorm2 z * τ < 1} ∧ φ 0 = 0 ∧
    (∀ z, cnorm2 z * τ < 1 → Complex.exp (φ z) = cLaplace F z) ∧
    ∀ z, cnorm2 z * τ < 1 → ∀ u v : Vec d,
      ‖iteratedFDeriv ℂ 3 φ z ![ofReal u, ofReal v, ofReal v]‖ ≤ enorm2 u * τ * covQuad F v
```
Notes:
* (i) `{z | ‖z‖τ < 1}` handles τ = 0 (then the whole of ℂ^d) without division.
* (ii) The analytic log φ is *existential*. On the ball (connected, φ(0) = 0) it is unique; prove a uniqueness lemma early, because all the closure lemmas need "the" φ.
* (iii) Mathlib's `complexMGF` is 1-dimensional only (vertical strip), so the d-dimensional analytic theory must be built: analyticity of the parametric integral, plus derivatives under the integral, giving ∇φ(0) = mean and ∇²φ(0) = cov. This is a substantial foundation package (WP1).
* (iv) The quantity ⟨Dv,v⟩ is `covQuad`. Mean and covariance hypotheses can be stated through coordinate integrals: `∫ x, x i ∂F = 0` and `∫ x, x i * x j ∂F = if i = j then 1 else 0`.

**R_d(τ,0).** Only ε = 0 is used. Define
`PairR d τ F₁ F₂ := ClassA d τ F₁ ∧ ClassA d τ F₂ ∧ (∀ v, covQuad F₁ v = covQuad F₂ v) ∧ (∀ u v, third cumulant equal)`.
Here the third cumulant is `iteratedFDeriv ℂ 3 φ_k 0 ![u,v,v]`, or equivalently the central third moment ∫⟨x−m,u⟩⟨x−m,v⟩² (prove the equivalence once). Provide the general ε version only if wanted for fidelity. Prove that "same moments of orders 1–3" ⇒ `PairR τ 0` (used in Remark 7.1 / (7.4)).

**A*_d(τ,δ,ρ).** The paper only uses covariance D = σ²I. Specialise: `ClassAstar d τ δ ρ σ F` assumes cov F = σ²I and states (2.12) and (2.13) with det D = σ^{2d}, ⟨D^{-1}v,v⟩ = ‖v‖²/σ² and the minimal eigenvalue σ². Write the integrals as `∫⁻ … ‖…‖ₑ` (lintegral) to avoid integrability side conditions. The conjugate F̄(h) is `F.tilted (fun x => ∑ i, h i * x i)`; Mathlib's `Measure.tilted` exists and is exactly (2.1). The characteristic function is Mathlib `charFun`, or the explicit integral (2.14).

**Imported lemmas.** Use `def Imported.Lemma214 : Prop := ∃ c₁ … c₆ > 0, ∀ d τ σ F, …` with D = σ²I. Its conclusion:
* F and F' have continuous densities p, p';
* define `y₀ F x' := ∂_d φ_F (h'(x'), 0)`, where h'(x') solves ∇φ_{F'}(h') = x' (existence and uniqueness are part of the import; define h' by `Classical.choose`);
* for each admissible x', the function `v w := p (x', w + y₀)/p' x'` satisfies (2.16)–(2.19).

Lemma 2.15 likewise, *reusing the same y₀*: Lemma 4.1 uses (2.18) for v_1. This specialisation is implied by the paper's general statements, so it is faithful.

Downstream theorems take `(h214 : Imported.Lemma214) (h215 : Imported.Lemma215)` as arguments. Keep the import statements in one file, `Zaitsev/Imported.lean`, for audit.

**Conditional distributions / Rosenblatt (§5).**
* Implement `quantile (G : ℝ → ℝ) (t) := sSup {x | G x ≤ t}` (or sInf), and its measurability for kernel CDFs (`ProbabilityTheory.condCDF`, `Kernel` CDFs).
* Define the scheme for arbitrary measurable conditional-CDF families. Prove (a) the law is correct when they are versions of the true r.c.d.f.s, and (b) the estimates when they are given by the density formulas on the region used. Since (b) needs pointwise bounds at realised values, the scheme must use a *specific* version: the density-based one wherever the densities exist.
* Mathlib tools: `condDistrib`, `condCDF`, `Kernel.exists_measurable_map_eq_unitInterval`, `IndepFun`, `iIndepFun`, `Measure.pi`, `Measure.infinitePi` (for Cor 1.4).

**Constants.** Every "absolute constant" is existentially quantified *before* all of d, n, τ, λ and the laws. Example for Thm 1.3:
`∀ α > 0, ∃ c₁ c₂ > 0, ∀ d n τ (F : Fin n → Measure (Vec d)), 1 ≤ τ → (∀ k, ClassA d τ (F k)) → mean 0 → cov I → ∃ μ coupling, ∫ exp(c₁ Δ/(τ d³ Lg d)) ∂μ ≤ exp(c₂ d^{9/4+α} Lg(n/τ²))`.
This form is type-checked; see below. Constants from 2.14/2.15 are existential, so nothing downstream can be explicit. Exceptions: the explicit numbers that appear (2.88; 1/8; 4λ; 15d; 22λ; 5/8 ≤ v < 2/3; c_3(α) < ½; …) can be kept literally. a_1,…,a_7 depend only on v, i.e. on α: quantify them as `∃ … ` after `α`. In proofs, "choose c small enough" is best handled by stating each lemma as `∃ c > 0, ∀ c' ≤ c, …` (monotone in the smallness constants) or by explicit min-formulas as in (8.3).

**Δ.**
```lean
noncomputable def Delta {d n} (x y : Fin n → Vec d) : ℝ :=
  Finset.sup' (Finset.univ : Finset (Fin (n+1))) Finset.univ_nonempty
    (fun k => ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < k), (x i - y i)‖)
```
The k = 0 term is 0, which is harmless. N(0,I) is `Measure.pi (fun _ => gaussianReal 0 1)`.

**Type-check status.** `ClassA`, `Delta`, `stdGauss`, `Lg` and the full `Thm13 : Prop` statement were compiled against this Mathlib via `lc.sh`, from a scratch file (not added to the lib). The lemma names checked were `Kernel.exists_measurable_map_eq_unitInterval`, `MeasureTheory.maximal_ineq`, `condDistrib` and `Measure.infinitePi`. `Measure.tilted`, `charFun`, `gaussianReal` and `multivariateGaussian` exist.

---------------------------------------------------------------------

## 3. Recommended order of attack (work packages, one agent each)

Strategy: **top-down skeleton first, then bottom-up.**
* WP0 writes every statement with `sorry` so that the final theorems compile against the intermediate ones.
* "Easy reductions" (WP13) can then be closed early, which validates the statement shapes before the expensive lower layers are built.
* Files: `Zaitsev/Defs.lean`, `Imported.lean`, `ClassA/*.lean`, `Quantile3.lean`, `Quantile4.lean`, `Dyadic/*.lean`, `Sec6.lean`, `Sec7.lean`, `Sec8/*.lean`, `Main.lean`.

| WP | Content | Depends on | Size / difficulty |
|----|---------|-----------|-------------------|
| **WP0** | `Defs.lean` (Vec, norms, Lg, ClassA, PairR, ClassAstar specialised, Delta, Ψ, H as a structure/assumption, quantile), `Imported.lean` (2.14, 2.15 as Props), and statements with `sorry` for every item in §1 | – | medium; **critical**: fix statement shapes and constant quantifiers |
| **WP1** | A_d foundations: analytic log uniqueness; ∇φ(0) = mean, ∇²φ(0) = cov, third derivative = third cumulant; monotonicity; convolution closure; Gaussians ∈ A_d(τ); Lemmas 2.4, 2.5, 2.7, Cor 2.6, Lemma 2.8, Remark 2.9 (finite products); (2.2) conjugate of convolution (`tilted`) | WP0 | **hard** (multivariable complex analysis under the integral: the main foundation) |
| **WP2** | Lemma 2.11 (Doob + Chernoff), plus a reusable "tail ⇒ exponential moment" integration lemma (used in 6.4, 2.11, 8.x) | WP1 (only (2.5) and coordinates) | medium |
| **WP3** | §3: Lemmas 3.2, 3.3, 3.1 from `Imported.Lemma214` | WP0 | medium, long real analysis |
| **WP4** | §4: Lemmas 4.2, 4.3, 4.1 from `Imported.Lemma214/215` | WP0 (shares tooling with WP3: run after it or in parallel) | medium |
| **WP5** | Fixed H (existence of a symmetric C^∞ density on [−1,1]; generalised variance s_H) and Lemma 6.2 (6.2)–(6.7) | WP1 (2.4 for (6.3), (6.6)) | medium-hard |
| **WP6** | Lemma 6.1, Lemma 9.3, Def 6.3 Ψ, claim (6.14) via the direct Cauchy-estimate route, (6.15) | WP1 | medium-hard |
| **WP7a** | Measurable quantile for kernel CDFs and the one-step (multi-coordinate) Rosenblatt lemma | WP0 | hard |
| **WP7b** | Dyadic scheme (5.1)–(5.11), Claim 5.0 (joint law), (5.12) | WP7a | **very hard** |
| **WP7c** | Lemma 5.1, Cor 5.3, Remark 5.4 (pure combinatorics on (5.10)/(5.12)) | WP0 | medium |
| **WP8** | A*-verification lemmas: (6.19)–(6.37), (6.43)–(6.44), (7.5)–(7.20), (7.32)–(7.35). One generic lemma: "a convolution containing ≥ K factors of Ψ-type has its conjugate characteristic function bounded by a product" ⇒ A*_j(cτ,4,4) when τ²j³·(stuff) ≲ K | WP1, WP5, WP6 | hard |
| **WP9** | Lemma 6.5 (from 3.1 + WP8) and Theorem 6.4 ((6.48), the (6.61) KMT step, (6.63)) | WP2, WP3, WP7b/c, WP8 | hard |
| **WP10** | Lemma 7.2 (a), (b) (from 4.1 + WP8; inductions (7.25)–(7.30), (7.40)–(7.45)) | WP4, WP7b/c, WP8 | hard |
| **WP11** | §8 construction (8.8), Claim 8.0 (independence), (8.9)–(8.39) definitions, Lemma 8.1 | WP7b, WP10 | **very hard** (split into 11a construction/independence and 11b inequalities (8.40)–(8.70)) |
| **WP12** | Lemmas 8.2, 8.3, (8.94)–(8.100), proof of Thm 1.5 (with Thm 6.4) | WP2, WP9, WP11 | hard |
| **WP13** | Gluing lemma (Berkes–Philipp via kernels), Thm 9.1, Lemma 9.2 (incl. L(η) ∈ A_d(c_70)), Thms 1.3, 1.6 | WP2, WP6, Thm 1.5 statement | hard (the Lemma 9.2 A_d part is the risk) |
| **WP14** | Claim 1.4a, normalisation, Cor 1.4 (doubly-exponential blocks, Borel–Cantelli, `infinitePi`) | WP1, Thm 1.3 statement | medium-hard |
| WP-X (optional) | Prove Lemmas 2.14/2.15 from Zaitsev (1996b). Requires that paper (Sib. Math. J. 37 (1996) 807–831) | WP1, WP5-like Fourier tools | research-level, several agents |

Suggested schedule:
1. WP0.
2. In parallel: WP1, WP3, WP7c, WP7a.
3. WP2, WP4, WP5, WP6.
4. WP7b, WP8.
5. WP9, WP10.
6. WP11, WP12.
7. WP13, WP14. WP13 and WP14 can start right after WP0 against the sorry'd Thm 1.5 / Thm 1.3, as statement-validation exercises.

---------------------------------------------------------------------

## 4. Gaps, soft spots and possible errors

1. **Lemmas 2.14 and 2.15 are imported.** All the quantitative content of the paper rests on them, and I cannot check them from this paper.
   * In their hypotheses the smallness condition on x' uses the **max norm** |(D')^{-1/2}x'| ≤ cσ/(d^{3/2}τ), while the conclusions use the Euclidean ‖(D')^{-1/2}x'‖ (p.51–52).
   * The downstream uses ((6.40), (7.21)) are consistent with exactly this mix, e.g. jδ ≤ j^{3/2}|U^{j−1}|/2^{N/2}.
   * Any mis-import (for example Euclidean in place of max norm) silently changes the powers of d. Import verbatim, then specialise to D = σ²I.
2. **Claim 5.0 (correctness of the multivariate dyadic Rosenblatt scheme) is not proved.** It is only referenced, and the "start from Gaussian Z with independent coordinates" hint is heuristic. A real proof needs:
   * the conditional-independence (Markov) structure of block sums: given U*_{n,k}, Ũ*_{n,k} is independent of everything outside the block;
   * the uniformity of the G-transforms (a.s. continuity of the G's).
   This is standard but long. It is the biggest infrastructure risk besides 2.14/2.15.
3. **(6.14) and the claim L(η) ∈ A_d(c_70) in Lemma 9.2 are "elementary, omitted", via a "Bernstein-type" connection** (Zaitsev 1986/87/88).
   * A_d is *not* closed under mixtures in general, because the mixture Laplace transform can vanish.
   * For (6.14) a direct proof works: the mixture ⅞E_0 + ⅛L(2X) has log-Laplace log(⅞ + ⅛e^{φ(2z)}), which is nonvanishing on ‖z‖ ≲ 1/τ when cov X = I; then use Cauchy estimates.
   * For Lemma 9.2 the situation is worse. η_1 is bounded only in the *max* norm, by 3R ~ log d. Its Euclidean norm can be ~√d·log d, so the cheap "bounded ⇒ A_d(c·radius)" argument gives only A_d(c√d log d). That would destroy the d-dependence of Thm 1.3.
   * An absolute c_70 needs the layered scaling 1/(dj) together with Bernstein-type moment bounds inherited from ξ ∈ A_d(1). The paper gives no argument. **Treat it as a genuine gap.** Either (a) import the A_d ↔ Bernstein-class equivalence (Zaitsev 1987/1988) as a further imported Prop, or (b) prove a Bernstein-moment ⇒ A_d lemma and verify the moment bounds for η_1 by hand. This is plausible, but I have not checked it in detail.
4. **(6.61): "exactly the same arguments as in KMT pp.120–121".** It needs (a+b)² ≤ (1+ε)a² + (1+ε^{-1})b², ε < 1, to make the path terms decay geometrically. A naive bound loses a factor N. The step is fixable, but it must be written out.
5. **Lemma 6.5(b) and Lemma 7.2** have several steps that are only sketched:
   * "the rest … does not differ … therefore omitted": the A* verification in 2d dimensions with the rotated pair H*;
   * "possibility to write … without shift is ensured by a suitable choice of constants": the removal of y_0 via (2.16);
   * (7.21) → (7.24) "estimate each summand separately".
   None looks wrong, but each needs explicit work.
6. **Corollary 1.4 is not derived.** Three ingredients are missing:
   * the claim F ∈ A_d(c(F)) ("easily verify");
   * normalisation for nonzero mean and singular covariance (Thm 1.3 needs cov I);
   * a blocking scheme. Dyadic blocks give only O(log² n); doubly-exponential blocks n_k = 2^{2^k} plus Borel–Cantelli give O(log n).
7. **Berkes–Philipp lemma (Thm 9.1)**: used to replace block-sum couplings by individual-summand couplings "without loss of generality". It requires extra randomisation. Fine with kernels, but it means the final coupling is not a function of Y alone.
8. **Lemma 6.2 / fixed H.** The paper asserts that a symmetric smooth density on [−1,1] with variance exactly ½ "can be easily constructed". True, but constructing it in Lean is annoying. Generalise to an arbitrary variance s_H ∈ (0,1) with α = 1 − s_H in Lemma 6.1; only constants change. (6.9) is garbled ("sup_x … dx").
9. **Notation clashes and typos (harmless, but they matter for a formalizer):**
   * α is used both as the theorem exponent and as the Lemma 6.1 parameter, and σ means different things in Lemmas 2.14 and 2.15. Rename in Lean.
   * p.103: "Lemma 9.2 with γ = 1 − 1/(8d)" should read Lemma 9.3.
   * (9.26): Σ_{j=1}^∞ should be Σ_{j=2}^∞.
   * The Prokhorov stability inequality on p.48 is never used.
10. **Section 8 bookkeeping.** Spot-checks of (8.45), (8.54)–(8.60) and (8.63) and the parameter relations (8.1)–(8.7) found no error. The argument is long enough, though, that an off-by-one in level indices (p vs p+1, ν vs ν−1) is plausible. Formalize with level indices as `ℕ` and keep the paper's inequalities as separate lemmas, so that failures can be localised.
11. **Rosenblatt quantile convention** (sup{x : F(x) ≤ t}). It is the right-continuous inverse. It works because G(V) is uniform a.s. and the targets need no continuity. Record this explicitly.
12. **Measurability of the random indices** ν, β, μ and of the conditional densities as functions of the conditioning point: needed for the expectations in §8. Never mentioned; routine but nontrivial in Lean.
13. **Things I checked as correct:**
    * Lemma 2.11's constants;
    * Lemmas 6.1 and 9.3;
    * Lemma 9.2's covariance and support computations;
    * the parameter bookkeeping of Thm 9.1 (bτ_1 < ½, (9.12));
    * the reductions Thm 1.5 → 9.1 → 1.3 and 1.6, including the exponents (λd^{3/2}τ_3)^{3/2+α} ≤ C(α)d^{9/4+2α}.
