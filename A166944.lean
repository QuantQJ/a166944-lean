import Mathlib

/-!
# OEIS A166944: the structure of the jumps

`a(1) = 2`, `a(n) = a(n-1) + gcd(n, a(n-1))` for even `n` and
`a(n) = a(n-1) + gcd(n-2, a(n-1))` for odd `n`. Write `d(n) = a(n) - a(n-1)`.

The sequence and the conjecture that every record of `d` above 5 is the greater of a pair of twin
primes are due to V. Shevelev (arXiv:0910.4676). In arXiv:0911.5478 Shevelev shows that the
conjecture follows from an unproved observation: the last stretch before each main increment is
free of other increments. The theorems below are a local form of that mechanism, with the
hypothesis placed on a single stretch.

A *state* is an index `n₀` with `a(n₀) = n₀ + 1 + u`, `u` odd, `u ≥ 5` and `n₀ < u + 4`.
Index 6 is a state (`u = 5`), and the next index with `d > 1` after a state is again a state.
For that next index `n₁`:

* `dichotomy`: either `n₁ = u + 4` and `d(n₁) = u + 2` (then `a(n₁) = 3 d(n₁)`), or
  `3 d(n₁) ≤ u + 2`.
* `full_of_record`: a jump larger than an earlier difference `d(m)` with `u + 2 ≤ 3 d(m)` is the
  full one.
* `twin_of_gap`: if `(n₁ - n₀)² > 4 (u + 2)`, then `u` and `u + 2` are both prime,
  `n₁ = u + 4` and `d(n₁) = u + 2`.
-/

namespace A166944

/-- The amount added at index `n` when the previous value is `x`. -/
def step (n x : ℕ) : ℕ := if n % 2 = 0 then Nat.gcd n x else Nat.gcd (n - 2) x

/-- OEIS A166944 (`a 0 = 1` is a dummy value). -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | (n + 2) => a (n + 1) + step (n + 2) (a (n + 1))

/-- First differences `d(n) = a(n) - a(n-1)`. -/
def d (n : ℕ) : ℕ := step n (a (n - 1))

theorem a_succ {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = a n + d (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rfl

theorem a_pos (n : ℕ) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | (k + 2) =>
      have := ih (k + 1) (by omega)
      show 0 < a (k + 1) + step (k + 2) (a (k + 1))
      omega

/-- A state: `a(n₀) = n₀ + 1 + u` with `u` odd, `u ≥ 5`, `n₀ < u + 4`. -/
structure State (n₀ u : ℕ) : Prop where
  pos : 1 ≤ n₀
  val : a n₀ = n₀ + 1 + u
  odd : Odd u
  five : 5 ≤ u
  room : n₀ < u + 4

/-- `n₁` is the first index after `n₀` with `d > 1`. -/
structure NextJump (n₀ n₁ : ℕ) : Prop where
  lt : n₀ < n₁
  flat : ∀ m, n₀ < m → m < n₁ → d m = 1
  jump : 1 < d n₁

theorem state_six : State 6 5 := ⟨by norm_num, by decide, by decide, le_rfl, by norm_num⟩

section
variable {n₀ n₁ u : ℕ}

theorem a_flat (h0 : 1 ≤ n₀) (hflat : ∀ m, n₀ < m → m < n₁ → d m = 1) :
    ∀ m, n₀ ≤ m → m < n₁ → a m = a n₀ + (m - n₀) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp
  | succ m hm ih =>
    intro hlt
    rw [a_succ (by omega), ih (by omega), hflat (m + 1) (by omega) hlt]
    omega

/-- Between a state and the next jump (inclusive), `d` is a gcd with `u` or `u + 2`. -/
theorem d_eq (S : State n₀ u) (hflat : ∀ m, n₀ < m → m < n₁ → d m = 1) {m : ℕ}
    (hm0 : n₀ < m) (hm1 : m ≤ n₁) :
    d m = if m % 2 = 0 then Nat.gcd m u else Nat.gcd (m - 2) (u + 2) := by
  have hpos := S.pos
  have hprev : a (m - 1) = m + u := by
    rw [a_flat S.pos hflat (m - 1) (by omega) (by omega), S.val]
    omega
  unfold d step
  rw [hprev]
  split_ifs with h
  · exact Nat.gcd_self_add_right m u
  · have h3 : 3 ≤ m := by omega
    have : m + u = (m - 2) + (u + 2) := by omega
    rw [this]
    exact Nat.gcd_self_add_right (m - 2) (u + 2)

theorem le_room (S : State n₀ u) (J : NextJump n₀ n₁) : n₁ ≤ u + 4 := by
  by_contra h
  push Not at h
  have hodd : (u + 4) % 2 = 1 := by have := S.odd; rcases this with ⟨k, rfl⟩; omega
  have h1 := J.flat (u + 4) S.room h
  rw [d_eq S J.flat S.room h.le, ite_eq_right (by omega)] at h1
  have : u + 4 - 2 = u + 2 := by omega
  rw [this, Nat.gcd_self] at h1
  omega

/-- Every jump is the full one (`n₁ = u + 4`, `d = u + 2`) or at most a third of `u + 2`. -/
theorem dichotomy (S : State n₀ u) (J : NextJump n₀ n₁) :
    (n₁ = u + 4 ∧ d n₁ = u + 2) ∨ 3 * d n₁ ≤ u + 2 := by
  have hle := le_room S J
  have hd := d_eq S J.flat J.lt le_rfl
  have hjump := J.jump
  have hu := S.odd
  have h5 := S.five
  have hpos := S.pos
  have hlt := J.lt
  by_cases hpar : n₁ % 2 = 0
  · right
    rw [ite_eq_left hpar] at hd
    set g := d n₁ with hg
    have hgu : g ∣ u := hd ▸ Nat.gcd_dvd_right n₁ u
    have hgn : g ∣ n₁ := hd ▸ Nat.gcd_dvd_left n₁ u
    obtain ⟨k, hk⟩ := hgu
    have hgk : Odd g ∧ Odd k := Nat.odd_mul.mp (hk ▸ hu)
    have h2g : 2 * g ∣ n₁ := by
      have hc : Nat.Coprime 2 g := (Nat.coprime_two_left).mpr hgk.1
      exact hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hpar) hgn
    have hn1 : n₁ ≤ u + 3 := by rcases hu with ⟨j, rfl⟩; omega
    have h2 : 2 * g ≤ n₁ := Nat.le_of_dvd (by omega) h2g
    have hk3 : 3 ≤ k := by
      rcases hgk.2 with ⟨j, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at hk; omega
      · omega
    calc 3 * g = g * 3 := by ring
      _ ≤ g * k := Nat.mul_le_mul_left g hk3
      _ = u := hk.symm
      _ ≤ u + 2 := by omega
  · rw [ite_eq_right hpar] at hd
    by_cases hfull : n₁ = u + 4
    · left
      refine ⟨hfull, ?_⟩
      rw [hd, hfull]
      have : u + 4 - 2 = u + 2 := by omega
      rw [this, Nat.gcd_self]
    · right
      set g := d n₁ with hg
      have hgu : g ∣ u + 2 := hd ▸ Nat.gcd_dvd_right (n₁ - 2) (u + 2)
      have hgn : g ∣ n₁ - 2 := hd ▸ Nat.gcd_dvd_left (n₁ - 2) (u + 2)
      have hglt : g < u + 2 := by
        have := Nat.le_of_dvd (by omega) hgn
        omega
      obtain ⟨k, hk⟩ := hgu
      have hu2 : Odd (u + 2) := by rcases hu with ⟨j, rfl⟩; exact ⟨j + 1, by ring⟩
      have hgk : Odd g ∧ Odd k := Nat.odd_mul.mp (hk ▸ hu2)
      have hk3 : 3 ≤ k := by
        rcases hgk.2 with ⟨j, rfl⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp at hk; omega
        · omega
      calc 3 * g = g * 3 := by ring
        _ ≤ g * k := Nat.mul_le_mul_left g hk3
        _ = u + 2 := hk.symm

/-- At a full jump the value is three times the jump. -/
theorem full_value (S : State n₀ u) (J : NextJump n₀ n₁) (h : n₁ = u + 4) (hd : d n₁ = u + 2) :
    a n₁ = 3 * d n₁ := by
  have hpos := S.pos
  have hlt := J.lt
  have hprev : a (n₁ - 1) = n₁ + u := by
    rw [a_flat S.pos J.flat (n₁ - 1) (by omega) (by omega), S.val]
    omega
  have := a_succ (n := n₁ - 1) (by omega)
  have e : n₁ - 1 + 1 = n₁ := by omega
  rw [e, hprev, hd] at this
  rw [this, hd]
  omega

/-- The next jump index is again a state, with `u` replaced by `u + d(n₁) - 1`. -/
theorem next_state (S : State n₀ u) (J : NextJump n₀ n₁) : State n₁ (u + d n₁ - 1) := by
  have hpos := S.pos
  have hlt := J.lt
  have hle := le_room S J
  have hj := J.jump
  have hprev : a (n₁ - 1) = n₁ + u := by
    rw [a_flat S.pos J.flat (n₁ - 1) (by omega) (by omega), S.val]
    omega
  have hs := a_succ (n := n₁ - 1) (by omega)
  have e : n₁ - 1 + 1 = n₁ := by omega
  rw [e, hprev] at hs
  have hgodd : Odd (d n₁) := by
    have hd := d_eq S J.flat J.lt le_rfl
    have hu := S.odd
    split_ifs at hd with hpar
    · have hgu : d n₁ ∣ u := hd ▸ Nat.gcd_dvd_right n₁ u
      obtain ⟨k, hk⟩ := hgu
      exact (Nat.odd_mul.mp (hk ▸ hu)).1
    · have hgu : d n₁ ∣ u + 2 := hd ▸ Nat.gcd_dvd_right (n₁ - 2) (u + 2)
      obtain ⟨k, hk⟩ := hgu
      have hu2 : Odd (u + 2) := by rcases hu with ⟨j, rfl⟩; exact ⟨j + 1, by ring⟩
      exact (Nat.odd_mul.mp (hk ▸ hu2)).1
  refine ⟨by omega, by omega, ?_, by have := S.five; omega, by omega⟩
  rcases S.odd with ⟨i, rfl⟩
  rcases hgodd with ⟨j, hj'⟩
  exact ⟨i + j, by omega⟩

/-- A next jump exists. -/
theorem exists_nextJump (S : State n₀ u) : ∃ n₁, NextJump n₀ n₁ := by
  classical
  have hd1 : ∀ m, 1 ≤ d m := by
    intro m
    unfold d step
    have := a_pos (m - 1)
    split_ifs <;> exact Nat.gcd_pos_of_pos_right _ this
  have hex : ∃ m, n₀ < m ∧ d m ≠ 1 := by
    by_contra hno
    push Not at hno
    have hflat : ∀ m, n₀ < m → m < u + 5 → d m = 1 := fun m hm _ => hno m hm
    have hodd : (u + 4) % 2 = 1 := by rcases S.odd with ⟨k, rfl⟩; omega
    have h1 := hno (u + 4) S.room
    rw [d_eq S hflat S.room (by omega), ite_eq_right (by omega)] at h1
    have : u + 4 - 2 = u + 2 := by omega
    rw [this, Nat.gcd_self] at h1
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, ?_⟩
  · intro m hm hlt
    by_contra hne
    exact Nat.find_min hex hlt ⟨hm, hne⟩
  · have := (Nat.find_spec hex).2
    have := hd1 (Nat.find hex)
    omega

/-- **Twin primes from a long gap.** If the stretch without jumps before `n₁` is longer than
`2 √(u + 2)`, then `u` and `u + 2` are twin primes and the jump is the full one. -/
theorem twin_of_gap (S : State n₀ u) (J : NextJump n₀ n₁) (hgap : 4 * (u + 2) < (n₁ - n₀) ^ 2) :
    u.Prime ∧ (u + 2).Prime ∧ n₁ = u + 4 ∧ d n₁ = u + 2 := by
  have hu := S.odd
  have h5 := S.five
  have hpos := S.pos
  have hlt := J.lt
  -- a prime `p` with `p² ≤ u + 2` has `2p < n₁ - n₀`
  have hsmall : ∀ p : ℕ, p ^ 2 ≤ u + 2 → n₀ + 2 * p < n₁ := by
    intro p hp
    by_contra hcon
    push Not at hcon
    have h1 : n₁ - n₀ ≤ 2 * p := by omega
    have h2 : (n₁ - n₀) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (2 * p) ^ 2 = 4 * p ^ 2 := by ring
    omega
  have hup : u.Prime := by
    by_contra hnp
    set p := u.minFac with hp
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    have hpu : p ∣ u := Nat.minFac_dvd u
    have hsq : p ^ 2 ≤ u := Nat.minFac_sq_le_self (by omega) hnp
    have hb : 0 < 2 * p := by have := hpp.pos; omega
    set m := 2 * p * (n₀ / (2 * p) + 1) with hm
    have hm0 : n₀ < m := Nat.lt_mul_div_succ n₀ hb
    have hm1 : m ≤ n₀ + 2 * p := by
      have := Nat.mul_div_le n₀ (2 * p)
      rw [hm, Nat.mul_add, Nat.mul_one]
      omega
    have hmn : m < n₁ := lt_of_le_of_lt hm1 (hsmall p (by omega))
    have hflat := J.flat m hm0 hmn
    have hmeven : m % 2 = 0 := by
      rw [hm, Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
    rw [d_eq S J.flat hm0 hmn.le, ite_eq_left hmeven] at hflat
    have hpm : p ∣ m := Dvd.intro_left 2 rfl |>.mul_right _
    have := Nat.dvd_gcd hpm hpu
    rw [hflat] at this
    exact hpp.one_lt.ne' (Nat.dvd_one.mp this)
  have hu2p : (u + 2).Prime := by
    by_contra hnp
    set q := (u + 2).minFac with hq
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqu : q ∣ u + 2 := Nat.minFac_dvd (u + 2)
    have hsq : q ^ 2 ≤ u + 2 := Nat.minFac_sq_le_self (by omega) hnp
    have hu2 : Odd (u + 2) := by rcases hu with ⟨j, rfl⟩; exact ⟨j + 1, by ring⟩
    have hqodd : Odd q := by
      obtain ⟨k, hk⟩ := hqu
      exact (Nat.odd_mul.mp (hk ▸ hu2)).1
    have hq3 : 3 ≤ q := by
      rcases hqodd with ⟨j, hj⟩
      have := hqp.two_le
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
    have hmn : m < n₁ := lt_of_le_of_lt hm1 (hsmall q hsq)
    have hflat := J.flat m hm0 hmn
    have hmodd : ¬ m % 2 = 0 := by rcases hqodd with ⟨i, hi⟩; omega
    rw [d_eq S J.flat hm0 hmn.le, ite_eq_right hmodd] at hflat
    have hqm : q ∣ m - 2 := by
      have : m - 2 = q * (2 * j + 1) := by
        have : q * (2 * j + 1) = 2 * w + q := by rw [hw]; ring
        omega
      rw [this]; exact Dvd.intro _ rfl
    have := Nat.dvd_gcd hqm hqu
    rw [hflat] at this
    exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
  refine ⟨hup, hu2p, ?_⟩
  have hd := d_eq S J.flat J.lt le_rfl
  have hj := J.jump
  rcases dichotomy S J with h | h
  · exact h
  · exfalso
    split_ifs at hd with hpar
    · have hgu : d n₁ ∣ u := hd ▸ Nat.gcd_dvd_right n₁ u
      rcases (Nat.dvd_prime hup).mp hgu with h1 | h1 <;> omega
    · have hgu : d n₁ ∣ u + 2 := hd ▸ Nat.gcd_dvd_right (n₁ - 2) (u + 2)
      rcases (Nat.dvd_prime hu2p).mp hgu with h1 | h1 <;> omega

/-- A jump that exceeds an earlier difference `d(m)` with `u + 2 ≤ 3 d(m)` is the full one. -/
theorem full_of_record (S : State n₀ u) (J : NextJump n₀ n₁) {m : ℕ} (hrec : d m < d n₁)
    (hu : u + 2 ≤ 3 * d m) : n₁ = u + 4 ∧ d n₁ = u + 2 ∧ a n₁ = 3 * d n₁ := by
  rcases dichotomy S J with h | h
  · exact ⟨h.1, h.2, full_value S J h.1 h.2⟩
  · omega

/-- After a full jump the new state has `u' = 2 d(n₁) - 3`. -/
theorem state_after_full (S : State n₀ u) (J : NextJump n₀ n₁) (hd : d n₁ = u + 2) :
    State n₁ (2 * d n₁ - 3) := by
  have := next_state S J
  have e : u + d n₁ - 1 = 2 * d n₁ - 3 := by omega
  rwa [e] at this

end

end A166944

#print axioms A166944.dichotomy
#print axioms A166944.twin_of_gap
#print axioms A166944.next_state
#print axioms A166944.exists_nextJump
#print axioms A166944.full_value
#print axioms A166944.state_six
#print axioms A166944.full_of_record
#print axioms A166944.state_after_full
