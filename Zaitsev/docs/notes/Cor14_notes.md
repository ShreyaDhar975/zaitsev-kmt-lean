# WP14 notes: Claim 1.4a and Corollary 1.4 (`Zaitsev/Proofs/Cor14.lean`)

## Status

- **`Zaitsev.Proved.claim_1_4a` is proved.** Its type is exactly that of `Zaitsev.claim_1_4a`; this is checked by `example … := rfl`.
- **`Zaitsev.Proved.cor_1_4_of_thm_1_3 (H : ZC_Thm13)` is proved.** It is Corollary 1.4 *conditional on the statement of Theorem 1.3*. `ZC_Thm13` is literally the conclusion of `Zaitsev.thm_1_3`, again checked by `example … := rfl`.
- **`Zaitsev.Proved.cor_1_4_reduction`** proves `(Lemma214 → Lemma215 → ZC_Thm13) → type_of% @Zaitsev.cor_1_4`.
- **The unconditional `cor_1_4` is NOT claimed.** Theorem 1.3 is not proved here, and it itself depends on the imported Lemmas 2.14/2.15.
- **Axioms.** `#print axioms` (checked on a copy) gives `[propext, Classical.choice, Quot.sound]` for all three theorems. There is no `sorry`.

## Proof outline

- **Claim 1.4a.**
  - The exponential moment gives ∫ e^{δ‖x‖₁} < ∞.
  - Analyticity: Mathlib has no Hartogs/Osgood theorem. Instead, at each point z₀ of a small polydisc there is an explicit `HasFPowerSeriesOnBall` for z ↦ ∫ G e^{⟨z,x⟩}, for G polynomially bounded. This also gives the line derivatives.
  - The third derivative of log L is written as E_z[(U−b)(V−a)²]/A₀.
  - The bound (1.3) uses Cauchy–Schwarz and a comparison of quadratic forms, E[H⟨v,x−m⟩²] ≤ C·Var⟨v,ξ⟩. The comparison uses `LinearMap.BilinForm.exists_orthogonal_basis`, so degenerate covariance is covered.
- **Corollary 1.4.**
  - **Normalisation.** Let S = cov F. Using the real CFC, X = S^{1/2}, T = pseudo-inverse of S^{1/2}, P = projection onto range S, and Q = 1 − P. Then F′ = law of T(ξ−m) + Qζ, where ζ ~ N(0,I) is independent noise. F′ is in A_d(τ′) (by convolution closure), has mean 0 and cov = I, and satisfies X·F′ + m = F. No dimension reduction is needed. For d = 0 the conclusion is trivial.
  - **Blocking.** Theorem 1.3 is applied with α = 1 on blocks of length n_k = 2^{2^k}. The blocks are glued with `Measure.infinitePi`, `infinitePi_map_piCurry_symm` and `infinitePi_map_piCongrLeft`, using an explicit bijection ℕ ≃ Σ k, Fin n_k.
  - **Borel–Cantelli.** Markov's inequality gives P(Δ_k > K·2^k) ≤ e^{−k}. Borel–Cantelli then gives Δ_k ≤ K·2^k + R pathwise.
  - **Conclusion.** For n in block b, Σ_{k≤b} Δ_k ≤ 2^b(2K+R) ≤ C·log n, because log n ≥ 2^{b−1} log 2.

## Faithfulness

- **No statement found unfaithful.** `claim_1_4a` allows any c depending on F, as the paper does ("c(F)").
- **`cor_1_4`'s "O(log n) a.s."** is modelled with a path-dependent C. This is the paper's meaning.
- **Dyadic blocks.** I confirm the blueprint's remark that dyadic blocks would only give O(log² n). The proof uses doubly-exponential blocks.
