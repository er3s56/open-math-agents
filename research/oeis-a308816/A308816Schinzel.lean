import FormalConjecturesForMathlib.Algebra.Polynomial.Basic
import Mathlib

/-!
# The conditional infinitude assertion in OEIS A308816

The comment in https://oeis.org/A308816 assumes the polynomial generalization of
Dickson's conjecture. The hypothesis below has the type of
`Schinzel.schinzel_conjecture` in the pinned Formal Conjectures library.
We use it as an explicit premise throughout. The construction in fact works
for every positive integer parameter.
-/

namespace A308816

open Polynomial

/-- Schinzel's Hypothesis H in the formulation used by Formal Conjectures. -/
abbrev HypothesisH : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

noncomputable def quadratic (q : ℕ) : ℤ[X] := X ^ 2 - C (2 * (q : ℤ) ^ 2)

noncomputable def family (q : ℕ) : Finset ℤ[X] := {X, quadratic q}

theorem irreducible_quadratic (q : ℕ) (hq : 0 < q) : Irreducible (quadratic q) := by
  have hm : (quadratic q).Monic := monic_X_pow_sub_C _ (by decide)
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).2
  have hr : Irreducible (X ^ 2 - C (2 * (q : ℚ) ^ 2)) := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hs : (b / (q : ℚ)) ^ 2 = 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hq')]
      exact hb
    have hns : ¬ IsSquare (2 : ℚ) := by norm_num
    exact hns ⟨b / (q : ℚ), by simpa [pow_two] using hs.symm⟩
  have htwo : C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat C 2
  simpa [quadratic, htwo] using hr

theorem family_bunyakovsky (q : ℕ) (hq : 0 < q) :
    ∀ f ∈ family q, BunyakovskyCondition f := by
  intro f hf
  simp only [family, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · exact ⟨by simp, irreducible_X, by simp⟩
  · refine ⟨?_, irreducible_quadratic q hq, ?_⟩
    · rw [quadratic, degree_X_pow_sub_C (by decide)]
      norm_num
    · rw [quadratic, (monic_X_pow_sub_C (2 * (q : ℤ) ^ 2) (by decide : 2 ≠ 0)).leadingCoeff]
      decide

/-- At primes dividing q use the input 1. At all other primes use q, where
the values of the two polynomials are q and -q². -/
theorem family_admissible (q : ℕ) : SchinzelCondition (family q) := by
  intro ℓ hℓ
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  by_cases hd : (ℓ : ℤ) ∣ (q : ℤ)
  · refine ⟨1, ?_⟩
    intro f hf
    simp only [family, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · simpa using hp.not_dvd_one
    · simp only [quadratic, Nat.cast_one, eval_sub, eval_pow, eval_X, one_pow, eval_C]
      intro h
      have hd' : (ℓ : ℤ) ∣ 2 * (q : ℤ) ^ 2 := dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) 2
      exact hp.not_dvd_one (by simpa using dvd_add h hd')
  · refine ⟨q, ?_⟩
    intro f hf
    simp only [family, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · simpa using hd
    · simp only [quadratic, eval_sub, eval_pow, eval_X, eval_C]
      rw [show (q : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2 = -((q : ℤ) ^ 2) by ring, dvd_neg]
      exact fun h ↦ hd (hp.dvd_of_dvd_pow h)

theorem infinite_of_hypothesisH (hH : HypothesisH) (q : ℕ) (hq : 0 < q) :
    {p : ℕ | p.Prime ∧ 2 * q ^ 2 < p ^ 2 ∧ (p ^ 2 - 2 * q ^ 2).Prime}.Infinite := by
  have hInf := Set.infinite_coe_iff.mp
    (hH (family q) (family_bunyakovsky q hq) (family_admissible q))
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨p, hp, hbound⟩ := Set.infinite_iff_exists_gt.mp hInf (max bound (2 * q))
  have hp1 := hp X (by simp [family])
  have hp2 := hp (quadratic q) (by simp [family])
  have hlarge : 2 * q < p := (le_max_right _ _).trans_lt hbound
  have hsq : (2 * q) ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hlarge (by decide)
  have hpos : 2 * q ^ 2 < p ^ 2 := by nlinarith
  have heval : (quadratic q).eval (p : ℤ) = ((p ^ 2 - 2 * q ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hpos.le]
    simp [quadratic]
  exact ⟨p, ⟨by simpa using hp1, hpos, by simpa [heval] using hp2⟩,
    (le_max_left _ _).trans_lt hbound⟩

theorem oeis_statement (hH : HypothesisH) :
    ∀ q : ℕ, q.Prime →
      {p : ℕ | p.Prime ∧ 2 * q ^ 2 < p ^ 2 ∧ (p ^ 2 - 2 * q ^ 2).Prime}.Infinite :=
  fun q hq ↦ infinite_of_hypothesisH hH q hq.pos

end A308816
