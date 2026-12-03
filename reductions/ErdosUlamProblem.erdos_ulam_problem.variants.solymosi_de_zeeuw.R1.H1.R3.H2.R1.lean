import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3
import Mathlib

/-!
# Bounded cofactors in the simultaneous quadratic system

Separate the nontrivial square-class twists. In the untwisted system two
square conditions suffice for denominators dividing m p^e with bounded m.
The companion proof is uniform in the prime and in its exponent.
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

/-- In the untwisted triple only denominators outside a bounded cofactor
times a prime power still require a finiteness argument. -/
def H2 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    ∃ B : ℕ, {t : ℚ |
      ¬ (∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ∃ p e : ℕ, p.Prime ∧ t.den ∣ m * p ^ e) ∧
      (∃ r : ℚ, r ^ 2 = (t - a.1) ^ 2 + a.2) ∧
      (∃ s : ℚ, s ^ 2 = (t - b.1) ^ 2 + b.2) ∧
      (∃ w : ℚ, w ^ 2 = (t - c.1) ^ 2 + c.2)}.Finite

/-- Unconditional pair theorem. The prime and the exponent may both vary. -/
def H3 : Prop :=
  ∀ a b : ℚ × ℚ, 0 < a.2 → 0 < b.2 → a ≠ b → ∀ B : ℕ,
    {t : ℚ | (∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ∃ p e : ℕ, p.Prime ∧ t.den ∣ m * p ^ e) ∧
      (∃ r : ℚ, r ^ 2 = (t - a.1) ^ 2 + a.2) ∧
      (∃ s : ℚ, s ^ 2 = (t - b.1) ^ 2 + b.2)}.Finite

theorem main : H1 → H2 → H3 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3.H2 := by
  intro twisted outside pair a b c ha hb hc hab hac hbc
  dsimp only
  intro d e hd he
  by_cases same : d = 1 ∧ e = 1
  · obtain ⟨rfl, rfl⟩ := same
    obtain ⟨B, fin⟩ := outside a b c ha hb hc hab hac hbc
    apply ((pair a b ha hb hab B).union fin).subset
    rintro t ⟨_, _, r, s, w, hr, hs, hw⟩
    have ar : r ^ 2 = (t - a.1) ^ 2 + a.2 := by simpa only [Nat.cast_one, one_mul] using hr.symm
    have bs : s ^ 2 = (t - b.1) ^ 2 + b.2 := by simpa only [Nat.cast_one, one_mul] using hs.symm
    have cw : w ^ 2 = (t - c.1) ^ 2 + c.2 := by simpa only [Nat.cast_one, one_mul] using hw.symm
    by_cases eligible : ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ∃ p e : ℕ, p.Prime ∧ t.den ∣ m * p ^ e
    · exact Or.inl ⟨eligible, ⟨r, ar⟩, s, bs⟩
    · exact Or.inr ⟨eligible, ⟨r, ar⟩, ⟨s, bs⟩, w, cw⟩
  · apply twisted a b c ha hb hc hab hac hbc d e hd he
    by_cases h : d = 1
    · exact Or.inr (fun h' => same ⟨h, h'⟩)
    · exact Or.inl h

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1
