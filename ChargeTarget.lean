import A166944

/-!
# Charge definitions for a proposed target on A166944, and the provable fragments

A proposed route to the twin prime conjecture through this sequence (communicated 2026-12-24,
author unknown) attaches a charge to each jump and asks for an amortized bound. This file
records, in the terminology of `A166944.lean`:

* the provable fragments of that proposal — the potential `H(n) = a(n) - n`, the identity
  `H(n₁) = H(n₀) + (d(n₁) - 1)` across a jump, the gcd-input identity restated through `H`
  (`d_eq_H`), and the wait bound `n₁ - n₀ ≤ 2p` for every prime divisor `p` of `d(n₁)`
  (`wait_le_of_prime_dvd`), all proved;
* the proposal's definitions `prior`, `wait`, `R`, `C`, `T`, verbatim and computable; and
* the proposed statement itself (`Target`), **left as a definition: it is open**, and the
  proposal's claim that it implies the twin prime conjecture is also unproved. See the
  docstring of `Target`.

The twin-prime certificate itself is `A166944.twin_of_gap`.
-/

namespace A166944

section Fragments

variable {n₀ n₁ u : ℕ}

theorem d_pos (m : ℕ) : 1 ≤ d m := by
  unfold d step
  have := a_pos (m - 1)
  split_ifs <;> exact Nat.gcd_pos_of_pos_right _ this

theorem lt_a {n : ℕ} (hn : 1 ≤ n) : n < a n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have := d_pos (m + 1)
    rw [a_succ hm]
    omega

/-- The potential `H(n) = a(n) - n`. On a state, `H(n₀) - 1 = u` and `H(n₀) + 1 = u + 2` are
the two candidate twin primes of `twin_of_gap`. -/
def H (n : ℕ) : ℕ := a n - n

theorem H_state (S : State n₀ u) : H n₀ = u + 1 := by
  have := S.val
  unfold H
  omega

/-- Across one jump the potential grows by `d - 1`. -/
theorem H_jump (S : State n₀ u) (J : NextJump n₀ n₁) : H n₁ = H n₀ + (d n₁ - 1) := by
  have h₁ := (next_state S J).val
  have h₂ := S.val
  have := J.jump
  unfold H
  omega

/-- `d_eq` restated through the potential: on a quiet stretch the gcd inputs are
`(m, H(n₀) - 1)` for even `m` and `(m - 2, H(n₀) + 1)` for odd `m`. -/
theorem d_eq_H (S : State n₀ u) (hflat : ∀ m, n₀ < m → m < n₁ → d m = 1) {m : ℕ}
    (hm0 : n₀ < m) (hm1 : m ≤ n₁) :
    d m = if m % 2 = 0 then Nat.gcd m (H n₀ - 1) else Nat.gcd (m - 2) (H n₀ + 1) := by
  have h1 : H n₀ - 1 = u := by have := H_state S; omega
  have h2 : H n₀ + 1 = u + 2 := by have := H_state S; omega
  rw [h1, h2]
  exact d_eq S hflat hm0 hm1

/-- If a prime `p` divides `u`, the next jump comes within `2p` steps of the state. -/
theorem jump_le_of_dvd_left (S : State n₀ u) (J : NextJump n₀ n₁) {p : ℕ}
    (hp : p.Prime) (hpu : p ∣ u) : n₁ ≤ n₀ + 2 * p := by
  by_contra hcon
  push Not at hcon
  have hb : 0 < 2 * p := by have := hp.pos; omega
  set m := 2 * p * (n₀ / (2 * p) + 1) with hm
  have hm0 : n₀ < m := Nat.lt_mul_div_succ n₀ hb
  have hm1 : m ≤ n₀ + 2 * p := by
    have := Nat.mul_div_le n₀ (2 * p)
    rw [hm, Nat.mul_add, Nat.mul_one]
    omega
  have hmn : m < n₁ := by omega
  have hflat := J.flat m hm0 hmn
  have hmeven : m % 2 = 0 := by
    rw [hm, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
  rw [d_eq S J.flat hm0 hmn.le, ite_eq_left hmeven] at hflat
  have hpm : p ∣ m := Dvd.intro_left 2 rfl |>.mul_right _
  have := Nat.dvd_gcd hpm hpu
  rw [hflat] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- If a prime `q` divides `u + 2`, the next jump comes within `2q` steps of the state. -/
theorem jump_le_of_dvd_right (S : State n₀ u) (J : NextJump n₀ n₁) {q : ℕ}
    (hq : q.Prime) (hqu : q ∣ u + 2) : n₁ ≤ n₀ + 2 * q := by
  by_contra hcon
  push Not at hcon
  have hu := S.odd
  have hu2 : Odd (u + 2) := by rcases hu with ⟨i, rfl⟩; exact ⟨i + 1, by ring⟩
  have hqodd : Odd q := by
    obtain ⟨k, hk⟩ := hqu
    exact (Nat.odd_mul.mp (hk ▸ hu2)).1
  have hq3 : 3 ≤ q := by
    rcases hqodd with ⟨i, hi⟩
    have := hq.two_le
    omega
  have hb : 0 < 2 * q := by omega
  set j := (n₀ + q - 2) / (2 * q) with hj
  set w := q * j with hw
  have e1 : 2 * q * j ≤ n₀ + q - 2 := Nat.mul_div_le _ _
  have e2 : n₀ + q - 2 < 2 * q * (j + 1) := Nat.lt_mul_div_succ _ hb
  have e3 : 2 * q * j = 2 * w := by rw [hw]; ring
  have e4 : 2 * q * (j + 1) = 2 * w + 2 * q := by rw [hw]; ring
  set m := 2 * w + q + 2 with hm
  have hm0 : n₀ < m := by omega
  have hm1 : m ≤ n₀ + 2 * q := by omega
  have hmn : m < n₁ := by omega
  have hflat := J.flat m hm0 hmn
  have hmodd : ¬ m % 2 = 0 := by rcases hqodd with ⟨i, hi⟩; omega
  rw [d_eq S J.flat hm0 hmn.le, ite_eq_right hmodd] at hflat
  have hqm : q ∣ m - 2 := by
    have h' : m - 2 = q * (2 * j + 1) := by
      have : q * (2 * j + 1) = 2 * w + q := by rw [hw]; ring
      omega
    rw [h']; exact Dvd.intro _ rfl
  have := Nat.dvd_gcd hqm hqu
  rw [hflat] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-- **A prime divisor of the jump bounds the wait**: if the prime `p` divides `d(n₁)`, then
`n₁ - n₀ ≤ 2p`. This is the proposal's wait bound, and the reason short waits cannot certify
twin primes: `twin_of_gap` needs the wait to beat every `2p` with `p² ≤ u + 2`. -/
theorem wait_le_of_prime_dvd (S : State n₀ u) (J : NextJump n₀ n₁) {p : ℕ}
    (hp : p.Prime) (hpd : p ∣ d n₁) : n₁ - n₀ ≤ 2 * p := by
  have hd := d_eq S J.flat J.lt le_rfl
  split_ifs at hd with hpar
  · have hdu : d n₁ ∣ u := hd ▸ Nat.gcd_dvd_right n₁ u
    have := jump_le_of_dvd_left S J hp (hpd.trans hdu)
    omega
  · have hdu : d n₁ ∣ u + 2 := hd ▸ Nat.gcd_dvd_right (n₁ - 2) (u + 2)
    have := jump_le_of_dvd_right S J hp (hpd.trans hdu)
    omega

end Fragments

section Charges

/-- The last index strictly before `j` where the difference exceeds 1 (`0` if there is none). -/
def prior (j : ℕ) : ℕ := Nat.findGreatest (fun s => 1 < d s) (j - 1)

/-- The wait since the last jump. -/
def wait (j : ℕ) : ℕ := j - prior j

/-- Between consecutive jumps the global `prior` recovers the state index. -/
theorem prior_eq {n₀ n₁ : ℕ} (J : NextJump n₀ n₁) (h₀ : 1 < d n₀) : prior n₁ = n₀ := by
  have hlt := J.lt
  unfold prior
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, fun _ => h₀, ?_⟩
  intro n hn hn'
  have := J.flat n hn (by omega)
  omega

theorem wait_eq {n₀ n₁ : ℕ} (J : NextJump n₀ n₁) (h₀ : 1 < d n₀) : wait n₁ = n₁ - n₀ := by
  unfold wait
  rw [prior_eq J h₀]

/-- The global form of the wait bound: at a jump out of a state that is itself a jump,
`wait n₁ ≤ 2p` for every prime divisor `p` of `d(n₁)`. -/
theorem wait_le {n₀ n₁ u : ℕ} (S : State n₀ u) (J : NextJump n₀ n₁) (h₀ : 1 < d n₀) {p : ℕ}
    (hp : p.Prime) (hpd : p ∣ d n₁) : wait n₁ ≤ 2 * p := by
  rw [wait_eq J h₀]
  exact wait_le_of_prime_dvd S J hp hpd

/-- The phase correction `R(j)` of the proposed target, verbatim. -/
def R (j : ℕ) : ℤ :=
  if H j % 3 = 1 then 9 * (6 - ((j % 6 : ℕ) : ℤ)) - 8
  else if H j % 3 = 2 then 9 * (6 - (((j + 1) % 6 : ℕ) : ℤ)) - 7
  else 0

/-- The charge `C(j)` of the proposed target, verbatim: positive only when `d(j)` is a prime
at least 5 and the wait is long relative to the jump. -/
def C (j : ℕ) : ℕ :=
  if (d j).Prime ∧ 5 ≤ d j then
    (9 * (wait j : ℤ) - 4 * ((d j : ℤ) - 1) + R j - R (prior j)).toNat
  else 0

/-- The charge total `T(m)` of the proposed target, verbatim: the charges of the indices
`9 < j ≤ m` whose difference value already occurred at some index `9 < i < j`. -/
def T (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ioc 9 m, if ((Finset.Ioo 9 j).filter fun i => d i = d j).Nonempty then C j else 0

/-- **The proposed target. This is open; it is a definition, not a theorem.**
It asks for a fixed `k` such that infinitely many jump indices `m` satisfy
`k·T(m) + m ≤ k·m`, that is, `T(m) ≤ (1 - 1/k)·m`. Numerically `T(m)/m ≈ 0.0025` at the
jumps up to `10⁷` (computed 2026-12-24), so the inequality holds empirically with a wide
margin for every `k ≥ 2`; no unconditional proof is known, since any proof must control how
often `d` is a repeated prime at least 5 — the factorization statistics of `H(s) ∓ 1` along
the orbit, which is the open content of Shevelev's conjecture.

The proposal's claim that this statement implies the twin prime conjecture is also unproved,
and no derivation is recorded here. Each charge `C(j)` is nondecreasing in the wait, so an
orbit with no long waits — one where the certificate `twin_of_gap` never fires — makes `T`
smaller and this inequality easier, not harder; an implication would need the unproved
converse lemma that short waits force `T(m)/m` toward 1. -/
def Target : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ N : ℕ, ∃ m, N ≤ m ∧ 1 < d m ∧ k * T m + m ≤ k * m

end Charges

end A166944

#print axioms A166944.H_jump
#print axioms A166944.d_eq_H
#print axioms A166944.wait_le_of_prime_dvd
#print axioms A166944.prior_eq
#print axioms A166944.wait_le
