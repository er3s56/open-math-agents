import Mathlib

/-!
# A308816: Primes r of the form p^2 - 2*q^2 with p and q prime

Source: https://oeis.org/A308816

The generalized Dickson conjecture implies that for every prime `q`, there are infinitely many
primes `p` such that `p^2 - 2 * q^2` is prime. For these polynomial values the
generalization is Schinzel's Hypothesis H.
-/

namespace OMA.S_oeis_a308816

/-- Schinzel's Hypothesis H, in the finite-family formulation in the pinned
Formal Conjectures library. No prime may divide the product of the values at every input. -/
def HypothesisH : Prop :=
  ∀ fs : Finset (Polynomial ℤ),
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ ℓ : ℕ, ℓ.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (ℓ : ℤ) ∣ f.eval (n : ℤ)) →
    Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

theorem main : HypothesisH →
    ∀ q : ℕ, q.Prime →
      {p : ℕ | p.Prime ∧ 2 * q ^ 2 < p ^ 2 ∧ (p ^ 2 - 2 * q ^ 2).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a308816
