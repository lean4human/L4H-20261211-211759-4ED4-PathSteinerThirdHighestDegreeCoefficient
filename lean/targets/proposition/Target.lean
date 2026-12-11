import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 5 < n →
    let basis : Fin (2 * n - 3) → Finset ℕ := fun t =>
      if t.val % 2 = 0 then
        {t.val / 2 + 1, t.val / 2 + 2}
      else
        {t.val / 2 + 1, t.val / 2 + 3}
    let steiner : Finset ℕ → ℕ := fun vertices =>
      sInf {k | ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ n ∧ b - a = k ∧
        ∀ v ∈ vertices, a ≤ v ∧ v ≤ b}
    let matrix : Matrix (Fin (2 * n - 3)) (Fin (2 * n - 3)) ℤ :=
      fun t u => (steiner (basis t ∪ basis u) : ℤ)
    let nInt : ℤ := (n : ℤ)
    6 * matrix.charpoly.coeff (2 * n - 5) =
      -((nInt - 1) * (nInt - 2) * (2 * nInt ^ 2 + 6 * nInt - 15))
