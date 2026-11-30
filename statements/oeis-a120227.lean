import Mathlib

/-!
# A120227: Numbers k such that 5 + k and 5*k + 1 are prime

Source: https://oeis.org/A120227

Charles R. Greathouse IV (April 16, 2012) gives infinitude under Dickson's
conjecture. The hypothesis below uses the finite-family formulation for linear
polynomials in FormalConjectures/Wikipedia/Dickson.lean at the project's pin.

Conventions:
- Offset: `1`; first terms: `2, 6, 8, 12, 14, 26, 36, 38, 42, 48, ...`.
-/

namespace OMA.S_oeis_a120227

/-- The set of natural numbers `k` such that `5 + k` and `5 * k + 1` are both prime
(OEIS A120227). -/
def S : Set ℕ :=
  {k : ℕ | Nat.Prime (5 + k) ∧ Nat.Prime (5 * k + 1)}

/-- Dickson's conjecture for finite families of positive-leading linear integer
polynomials. The local condition rules out a fixed prime divisor of their product. -/
def DicksonConjecture : Prop :=
  ∀ fs : Finset (Polynomial ℤ),
    (∀ f ∈ fs, f.degree = 1 ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (n : ℤ)) →
    Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

/-- Under Dickson's conjecture there are infinitely many terms of A120227. -/
theorem main : DicksonConjecture → Set.Infinite S := by
  sorry

end OMA.S_oeis_a120227
