import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3
import Mathlib

/-!
# Bounded prime support in the simultaneous quadratic system

Separate the nontrivial square-class twists. In the untwisted system three
square conditions handle any three primes in the denominator after bounded
scaling. The companion proof works with arbitrarily many varying primes.
Credit: @er3s56.
-/

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1

/-- Fixed squarefree twists in which at least one twist is nontrivial. -/
def H1 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    let q (h : ℚ × ℚ) (t : ℚ) := (t - h.1) ^ 2 + h.2
    let good (h : ℚ × ℚ) (t : ℚ) (d : ℕ) :=
      ∀ k : ℕ, k ∣ t.den → (h.1.den * h.2.den).Coprime k → IsSquare (d : ZMod (k ^ 2))
    ∀ d e : ℕ, Squarefree d → Squarefree e → (d ≠ 1 ∨ e ≠ 1) →
      {t : ℚ | good a t d ∧ good b t e ∧ ∃ r s w : ℚ,
        q a t = (d : ℚ) * r ^ 2 ∧ q b t = (e : ℚ) * s ^ 2 ∧
        q c t = (d : ℚ) * (e : ℚ) * w ^ 2}.Finite

/-- The remaining untwisted points have at least four distinct denominator
primes after multiplication by every positive integer up to B. -/
def H2 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    ∃ B : ℕ, {t : ℚ |
      ¬ (∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ((m:ℚ)*t).den.primeFactors.card ≤ 3) ∧
      (∃ r : ℚ, r ^ 2 = (t - a.1) ^ 2 + a.2) ∧
      (∃ s : ℚ, s ^ 2 = (t - b.1) ^ 2 + b.2) ∧
      (∃ w : ℚ, w ^ 2 = (t - c.1) ^ 2 + c.2)}.Finite

/-- For n+1 arbitrary primes, max(2, 2^n) distinct distance conditions suffice.
For n = 2 the product of the three roots improves the threshold to three.
The prime divisors, their exponents and the bounded multiplier may all vary. -/
def H3 : Prop :=
  ∀ n B : ℕ, ∀ A : Fin ((if n = 2 then 2 else max 1 (2^n-1))+1) → ℚ × ℚ, Function.Injective A → (∀ i, 0 < (A i).2) →
    {t : ℚ | (∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ((m:ℚ)*t).den.primeFactors.card ≤ n+1) ∧
      ∀ i, ∃ r : ℚ, r ^ 2 = (t - (A i).1) ^ 2 + (A i).2}.Finite

theorem main : H1 → H2 → H3 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3.H2 := by
  intro twisted outside family a b c ha hb hc hab hac hbc
  dsimp only
  intro d e hd he
  by_cases same : d = 1 ∧ e = 1
  · obtain ⟨rfl, rfl⟩ := same
    obtain ⟨B, fin⟩ := outside a b c ha hb hc hab hac hbc
    let A : Fin 3 → ℚ × ℚ := ![a,b,c]
    have inj : Function.Injective A := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [A,hab,hac,hbc,hab.symm,hac.symm,hbc.symm] at h ⊢
    have pos : ∀ i, 0 < (A i).2 := by intro i; fin_cases i <;> simp [A,ha,hb,hc]
    apply ((family 2 B A inj pos).union fin).subset
    rintro t ⟨_, _, r, s, w, hr, hs, hw⟩
    have ar : r ^ 2 = (t - a.1) ^ 2 + a.2 := by simpa only [Nat.cast_one, one_mul] using hr.symm
    have bs : s ^ 2 = (t - b.1) ^ 2 + b.2 := by simpa only [Nat.cast_one, one_mul] using hs.symm
    have cw : w ^ 2 = (t - c.1) ^ 2 + c.2 := by simpa only [Nat.cast_one, one_mul] using hw.symm
    by_cases eligible : ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ((m:ℚ)*t).den.primeFactors.card ≤ 3
    · refine Or.inl ⟨eligible,?_⟩
      intro i
      change Fin 3 at i
      fin_cases i
      · exact ⟨r,ar⟩
      · exact ⟨s,bs⟩
      · exact ⟨w,cw⟩
    · exact Or.inr ⟨eligible, ⟨r, ar⟩, ⟨s, bs⟩, w, cw⟩
  · apply twisted a b c ha hb hc hab hac hbc d e hd he
    by_cases h : d = 1
    · exact Or.inr (fun h' => same ⟨h, h'⟩)
    · exact Or.inl h

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1
