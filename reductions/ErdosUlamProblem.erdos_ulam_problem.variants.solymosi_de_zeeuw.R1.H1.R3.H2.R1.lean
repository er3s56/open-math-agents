import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3
import Mathlib

/-!
# Height and prime support in the simultaneous quadratic system

Separate the nontrivial square-class twists. In the untwisted system three
square conditions allow six or seven varying denominator primes after
rescaling, with explicit power growth in the height.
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

/-- What remains after applying a height test in finitely many coordinates. -/
def H2 : Prop :=
  ∀ a b c : ℚ × ℚ, 0 < a.2 → 0 < b.2 → 0 < c.2 → a ≠ b → a ≠ c → b ≠ c →
    let sq (x : ℚ × ℚ) (t : ℚ) := ∃ r : ℚ, r ^ 2 = (t - x.1) ^ 2 + x.2
    ∃ (B : ℕ) (H : ℚ) (U : Finset ℚ), (∀ s ∈ U, sq a s ∧ sq b s ∧ sq c s) ∧
      let small (u : ℚ) := ∃ q : ℕ, 0 < q ∧
        ((((q:ℚ)*u).den.primeFactors.card + 1 < 8 ∧
           (q:ℚ)^(8*B+1) ≤ H * ((u.den:ℚ)*max 1 |u|)^B) ∨
         (((q:ℚ)*u).den.primeFactors.card < 8 ∧
           ((q:ℚ)*max 1 |u|)^(8*B+1) ≤ H * ((u.den:ℚ)*max 1 |u|)^B))

      {t : ℚ | ¬ (small t ∨ ∃ s ∈ U, small (t-s)⁻¹) ∧ sq a t ∧ sq b t ∧ sq c t}.Finite

/-- For N = 2^(n+1), let d denote the denominator of x and L = max(1,|x|).
One may remove all but N−2 denominator primes with a multiplier q growing
as (d L)^(B/(N B+1)), or all but N−1 at the same growth rate for q L.
The coordinate and the multiplier may both vary from point to point. -/
def H3 : Prop :=
  ∀ n B : ℕ, ∀ H : ℚ, ∀ A : Fin (n+1) → ℚ × ℚ, Function.Injective A → (∀ i, 0 < (A i).2) →
    ∀ U : Finset ℚ, (∀ s ∈ U, ∀ i, ∃ r : ℚ, r ^ 2 = (s - (A i).1) ^ 2 + (A i).2) →
    let small (x : ℚ) := ∃ q : ℕ, 0 < q ∧
      ((((q:ℚ)*x).den.primeFactors.card + 1 < 2^(n+1) ∧
         (q:ℚ)^(2^(n+1)*B+1) ≤ H * ((x.den:ℚ)*max 1 |x|)^B) ∨
       (((q:ℚ)*x).den.primeFactors.card < 2^(n+1) ∧
         ((q:ℚ)*max 1 |x|)^(2^(n+1)*B+1) ≤ H * ((x.den:ℚ)*max 1 |x|)^B))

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
    let small (u : ℚ) := ∃ q : ℕ, 0 < q ∧
      ((((q:ℚ)*u).den.primeFactors.card + 1 < 8 ∧
         (q:ℚ)^(8*B+1) ≤ H * ((u.den:ℚ)*max 1 |u|)^B) ∨
       (((q:ℚ)*u).den.primeFactors.card < 8 ∧
         ((q:ℚ)*max 1 |u|)^(8*B+1) ≤ H * ((u.den:ℚ)*max 1 |u|)^B))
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
