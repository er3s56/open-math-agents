import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3
import Mathlib

/-!
# Bounded prime support in the simultaneous quadratic system

Separate the nontrivial square-class twists. In the untwisted system three
square conditions allow six varying denominator primes, or seven in any
fixed bounded interval, including in reciprocal coordinates.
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

/-- Uncovered points for the untwisted triple, allowing one extra
denominator prime on the bounded part of each coordinate. -/
def H2 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    let sq (x : ℚ × ℚ) (t : ℚ) := ∃ r : ℚ, r ^ 2 = (t - x.1) ^ 2 + x.2
    let test (H x : ℚ) := x.den.primeFactors.card + 1 < 8 ∨ (x.den.primeFactors.card < 8 ∧ |x| ≤ H)
    let small (B : ℕ) (H t : ℚ) := ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ test H ((m:ℚ)*t)
    ∃ (B : ℕ) (H : ℚ) (U : Finset ℚ), (∀ s ∈ U, sq a s ∧ sq b s ∧ sq c s) ∧
      {t : ℚ | ¬ (small B H t ∨ ∃ s ∈ U, small B H (t-s)⁻¹) ∧ sq a t ∧ sq b t ∧ sq c t}.Finite

/-- With r = n+1 positive distance quadratics, allow 2^r−2 varying
denominator primes everywhere, or 2^r−1 within a bounded interval.
The coordinate and the bounded multiplier may vary from point to point. -/
def H3 : Prop :=
  ∀ n B : ℕ, ∀ H : ℚ, ∀ A : Fin (n+1) → ℚ × ℚ, Function.Injective A → (∀ i, 0 < (A i).2) →
    ∀ U : Finset ℚ, (∀ s ∈ U, ∀ i, ∃ r : ℚ, r ^ 2 = (s - (A i).1) ^ 2 + (A i).2) →
    let test (x : ℚ) := x.den.primeFactors.card + 1 < 2^(n+1) ∨
      (x.den.primeFactors.card < 2^(n+1) ∧ |x| ≤ H)
    let small (t : ℚ) := ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ test ((m:ℚ)*t)
    {t : ℚ | (small t ∨ ∃ s ∈ U, small (t-s)⁻¹) ∧
      ∀ i, ∃ r : ℚ, r ^ 2 = (t - (A i).1) ^ 2 + (A i).2}.Finite

theorem main : H1 → H2 → H3 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3.H2 := by
  intro twisted outside family a b c ha hb hc hab hac hbc
  dsimp only
  intro d e hd he
  by_cases same : d = 1 ∧ e = 1
  · obtain ⟨rfl, rfl⟩ := same
    obtain ⟨B,H,U,base,fin⟩ := outside a b c ha hb hc hab hac hbc
    let A : Fin 3 → ℚ × ℚ := ![a,b,c]
    have inj : Function.Injective A := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [A,hab,hac,hbc,hab.symm,hac.symm,hbc.symm] at h ⊢
    have pos : ∀ i, 0 < (A i).2 := by intro i; fin_cases i <;> simp [A,ha,hb,hc]
    have centers : ∀ s ∈ U, ∀ i, ∃ r : ℚ, r ^ 2 = (s - (A i).1) ^ 2 + (A i).2 := by
      intro s hs i
      fin_cases i
      · exact (base s hs).1
      · exact (base s hs).2.1
      · exact (base s hs).2.2
    apply ((family 2 B H A inj pos U centers).union fin).subset
    rintro t ⟨_, _, r, s, w, hr, hs, hw⟩
    have ar : r ^ 2 = (t - a.1) ^ 2 + a.2 := by simpa only [Nat.cast_one, one_mul] using hr.symm
    have bs : s ^ 2 = (t - b.1) ^ 2 + b.2 := by simpa only [Nat.cast_one, one_mul] using hs.symm
    have cw : w ^ 2 = (t - c.1) ^ 2 + c.2 := by simpa only [Nat.cast_one, one_mul] using hw.symm
    let test (x : ℚ) := x.den.primeFactors.card + 1 < 8 ∨
      (x.den.primeFactors.card < 8 ∧ |x| ≤ H)
    let small (u : ℚ) := ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ test ((m:ℚ)*u)
    by_cases eligible : small t ∨ ∃ s ∈ U, small (t-s)⁻¹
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
