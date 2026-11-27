import Zaitsev.Proofs.Sec7

/-!
# Zaitsev (1998), Section 7 (part b): towards Lemma 7.2 — inductions (7.25)–(7.30), (7.40)–(7.45)

Helpers are prefixed `Z7b_`.  See `Sec7_notes.md`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace Zaitsev.Proved

/-- **The coordinate induction (7.25)–(7.30) / (7.40)–(7.45), abstract form.**
If each coordinate error satisfies `e_i ≤ A + (D + B)/16` whenever all earlier errors are
`≤ B := 2A + D/8`, then all errors are `≤ 2A + D/8`. -/
theorem Z7b_induct {d : ℕ} (e : Fin d → ℝ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h : ∀ i : Fin d, (∀ l : Fin d, l < i → e l ≤ 2 * A + D / 8) →
      e i ≤ A + (D + (2 * A + D / 8)) / 16) :
    ∀ i, e i ≤ 2 * A + D / 8 := by
  suffices H : ∀ m, ∀ i : Fin d, (i : ℕ) < m → e i ≤ 2 * A + D / 8 from
    fun i => H _ i (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    have := h i (fun l hl => ih l (by have := Fin.lt_iff_val_lt_val.1 hl; omega))
    linarith

end Zaitsev.Proved
