# a166944-lean

Lean 4 theorems and a verified table of records for OEIS [A166944](https://oeis.org/A166944):

    a(1) = 2,   a(n) = a(n-1) + gcd(n, a(n-1))    (n even),
                a(n) = a(n-1) + gcd(n-2, a(n-1))  (n odd).

Write d(n) = a(n) - a(n-1). V. Shevelev conjectured in 2009 that every record of d above 5 is the
greater of a pair of twin primes ([arXiv:0910.4676](https://arxiv.org/abs/0910.4676), Conjecture 1;
OEIS A166944, [A166945](https://oeis.org/A166945)). The conjecture is open.

## What is here

**1. Records.** `records.txt` lists the first 137 records of d, up to

    476713095666782771786287772077957456552303   (42 digits).

OEIS A166945 lists the first 35 (largest 94014363763); the first 35 lines agree with it. For
every record R from the third on (R = 7): R and R-2 are prime, the record occurs at index
n = R + 2, and a(n) = 3R. Primality is proved (PARI/GP `isprime`), not probable. Columns:

    k   R   n   [R prime]   [R-2 prime]   [n = R+2]   [a(n) = 3R]

The table was computed twice with independently written programs, `verify.gp` (PARI/GP, about
three minutes) and `search.py` (Python with SymPy), which agree on all 137 lines. Both use the
state description below to skip the stretches where d = 1, and `search.py check N` compares that
shortcut with the literal recurrence.

**2. Lean theorems** (`A166944.lean`, Lean 4.35.0 with Mathlib; axioms `propext`,
`Classical.choice`, `Quot.sound` only). Call an index n₀ a *state* with parameter u when
a(n₀) = n₀ + 1 + u, u is odd, u ≥ 5 and n₀ < u + 4. Index 6 is a state with u = 5. Let n₁ be the
next index after a state with d(n₁) > 1.

| Theorem | Statement |
|---|---|
| `exists_nextJump`, `next_state` | n₁ exists and is again a state, with parameter u + d(n₁) − 1 |
| `d_eq` | for n₀ < m ≤ n₁: d(m) = gcd(m, u) for even m and gcd(m − 2, u + 2) for odd m |
| `dichotomy` | either n₁ = u + 4 and d(n₁) = u + 2, or 3·d(n₁) ≤ u + 2 |
| `full_value` | in the first case a(n₁) = 3·d(n₁) |
| `full_of_record` | if d(n₁) exceeds an earlier d(m) with u + 2 ≤ 3·d(m), the first case holds |
| `twin_of_gap` | if (n₁ − n₀)² > 4(u + 2), then u and u + 2 are prime, n₁ = u + 4 and d(n₁) = u + 2 |

So every index with d > 1 from 6 on is a state, a jump is either the full one or at most a third
of it, and a full jump that follows a stretch of ones longer than 2√(u + 2) is the greater of a
pair of twin primes.

## Relation to Shevelev's work

In [arXiv:0911.5478](https://arxiv.org/abs/0911.5478) Shevelev shows that the twin-prime property
of the main increments follows from an unproved observation (his observation 6): the smaller
increments between two consecutive main ones all occur before the last stretch of length about the
square root. `twin_of_gap` is a local form of that mechanism, with the hypothesis on one stretch and
no induction, and `dichotomy` separates the main increments from the others by a factor of three.
The theorems here do not prove the conjecture: that needs the long stretch to occur before every
record, which is a statement about how twin primes are distributed.

## A proposed charge target (`ChargeTarget.lean`)

A route to the twin prime conjecture through this sequence was proposed to the author
(2026-12-24, source unknown): charge each jump j with
C(j) = max(0, 9w − 4(d(j) − 1) + R(j) − R(s)) when d(j) is a prime at least 5 — where s is
the previous jump, w = j − s, and R is a phase correction depending on j mod 6 and
(a(j) − j) mod 3 — and let T(m) sum the charges of the jumps up to m whose value d already
occurred at an earlier jump. The proposed target asks for a fixed k with k·T(m) + m ≤ k·m at
infinitely many jumps m.

`ChargeTarget.lean` records what of this is provable and what is not (axioms `propext`,
`Classical.choice`, `Quot.sound` only; no `sorry`):

| Item | Status |
|---|---|
| `H_jump` | proved: H(n₁) = H(n₀) + (d(n₁) − 1) across a jump, for H(n) = a(n) − n |
| `d_eq_H` | proved: `d_eq` restated through H |
| `wait_le_of_prime_dvd`, `wait_le` | proved: a prime p dividing d(n₁) forces n₁ − n₀ ≤ 2p |
| `prior_eq`, `wait_eq` | proved: the computable `prior` and `wait` match the state description |
| `R`, `C`, `T` | definitions, verbatim and computable |
| `Target` | **open** — a definition, not a theorem |

Two warnings stand in the docstring of `Target`. The target itself is unproved: a proof must
control how often d is a repeated prime at least 5 — the factorization statistics of
a(s) − s ∓ 1 along the orbit, which is the open content of the conjecture — although
numerically T(m)/m ≈ 0.0025 up to 10⁷, so the inequality holds empirically with a wide margin.
And the proposal's claim that the target implies the twin prime conjecture is also unproved:
each charge is nondecreasing in the wait, so an orbit with no long waits — one on which
`twin_of_gap` never fires — makes T smaller and the target easier, not harder.

## Build

    lake exe cache get && lake build      # Lean
    gp -q -s 4000000000 verify.gp         # writes records.txt (delete the old one first)
    python3 search.py check 2000000       # shortcut against the literal recurrence

`records.txt` SHA-256: `6d6a6f4c4b8442005f6f67b9007f6d92c18d0873a9b02c8ee76e8babd1ae2d0c`

## Paper

*The jumps of Shevelev's sequence A166944: a dichotomy in Lean 4 and 137 twin-prime records*,
[`paper/a166944.pdf`](paper/a166944.pdf), https://doi.org/10.5281/zenodo.24900660

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/a166944-lean/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## Licence and citation

Apache-2.0. James C. R. S. Kerr, *a166944-lean: the structure of the jumps of OEIS A166944 in
Lean 4, and 137 twin-prime records*, v1.0.0, Zenodo, 2026.
https://doi.org/10.5281/zenodo.24899966

## The Formal Conjectures form

`FormalConjecturesVariant.lean` restates `twin_of_gap` for the definitions `a`, `d` and
`IsGreaterTwinPrime` of `google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/166944.lean`),
as `OeisA166944.conjecture.variants.twin_of_gap`. The conjecture of that file is not proved.
