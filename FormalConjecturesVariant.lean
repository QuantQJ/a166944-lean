import A166944

/-!
# `twin_of_gap` in the definitions of Formal Conjectures

The definitions `a`, `d` and `IsGreaterTwinPrime` below are copied from
`google-deepmind/formal-conjectures`, file `FormalConjectures/OEIS/166944.lean`, namespace
`OeisA166944` (commit `cd7eb4d653bce6ebc93280bd447895372ae17fc3`). They differ from the ones in
`A166944.lean` only at index 0 (`a 0 = 0` there, `a 0 = 1` here) and in writing `d` as a
difference. `a_eq` and `d_eq` identify them for `n ≥ 1` and `n ≥ 2`.
-/

namespace OeisA166944

/-- Defining recurrence for $a(n)$. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
    let prev := a (n + 1)
    let idx := n + 2
    if idx % 2 = 0 then prev + Nat.gcd idx prev
    else prev + Nat.gcd (idx - 2) prev

/-- The difference sequence $d(n) = a(n) - a(n-1)$ for $n \ge 2$. -/
def d (n : ℕ) : ℕ := a n - a (n - 1)

/-- A prime $p$ is the greater of a twin prime pair if $p$ and $p - 2$ are both prime. -/
def IsGreaterTwinPrime (p : ℕ) : Prop := p.Prime ∧ (p - 2).Prime

theorem a_succ_succ (k : ℕ) :
    a (k + 2) = a (k + 1) + A166944.step (k + 2) (a (k + 1)) := by
  show (if (k + 2) % 2 = 0 then a (k + 1) + Nat.gcd (k + 2) (a (k + 1))
    else a (k + 1) + Nat.gcd (k + 2 - 2) (a (k + 1))) = _
  unfold A166944.step
  split_ifs <;> rfl

theorem a_eq {n : ℕ} (hn : 1 ≤ n) : a n = A166944.a n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [a_succ_succ, ih]
    rfl

theorem d_eq {n : ℕ} (hn : 2 ≤ n) : d n = A166944.d n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : a (k + 2) = A166944.a (k + 2) := a_eq (by omega)
  have h2 : a (k + 1) = A166944.a (k + 1) := a_eq (by omega)
  have h3 : A166944.a (k + 2) = A166944.a (k + 1) + A166944.d (k + 2) :=
    A166944.a_succ (n := k + 1) (by omega)
  show a (k + 2) - a (k + 1) = A166944.d (k + 2)
  omega

/-- A local form of the mechanism of Shevelev (arXiv:0911.5478). Let `n₀ ≥ 1` be an index with
`a(n₀) = n₀ + 1 + u`, `u` odd, `u ≥ 5`, `n₀ < u + 4`, and let `n₁` be the first index after `n₀`
with `d(n₁) > 1`. If the stretch between them is longer than `2 √(u + 2)`, then
`d(n₁) = u + 2`, `n₁ = u + 4`, and `d(n₁)` is the greater of a pair of twin primes. -/
theorem conjecture.variants.twin_of_gap {n₀ n₁ u : ℕ} (h₀ : 1 ≤ n₀)
    (hval : a n₀ = n₀ + 1 + u) (hodd : Odd u) (hu : 5 ≤ u) (hroom : n₀ < u + 4)
    (hlt : n₀ < n₁) (hflat : ∀ m, n₀ < m → m < n₁ → d m = 1) (hjump : 1 < d n₁)
    (hgap : 4 * (u + 2) < (n₁ - n₀) ^ 2) :
    d n₁ = u + 2 ∧ n₁ = u + 4 ∧ IsGreaterTwinPrime (d n₁) := by
  have S : A166944.State n₀ u := ⟨h₀, by rw [← a_eq h₀]; exact hval, hodd, hu, hroom⟩
  have J : A166944.NextJump n₀ n₁ :=
    ⟨hlt, fun m h1 h2 => by rw [← d_eq (by omega)]; exact hflat m h1 h2,
      by rw [← d_eq (by omega)]; exact hjump⟩
  obtain ⟨hp, hp2, hn, hd⟩ := A166944.twin_of_gap S J hgap
  have hd' : d n₁ = u + 2 := by rw [d_eq (by omega)]; exact hd
  refine ⟨hd', hn, ?_⟩
  rw [hd']
  exact ⟨hp2, by simpa using hp⟩

end OeisA166944

#print axioms OeisA166944.conjecture.variants.twin_of_gap
