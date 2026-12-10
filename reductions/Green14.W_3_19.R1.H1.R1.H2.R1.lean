import OMAReductions.R_Green14_W_3_19_R1_H1_R1

/-!
# The red endpoint test by number of asymmetric pairs

On the board from 0 through 348, reflection pairs sites about 174. The first
step retains the private-row and mixed-triple witnesses of the original
red endpoint test and requires two distinct asymmetric pairs. The second
step is the finite one-pair theorem. It applies directly to a prefix with
no red triple and needs no minimality assumption.
-/

namespace OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1

/-- The remaining red endpoint problem with at least two asymmetric pairs. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ S : Finset ℕ, S ⊆ Finset.range 348 →
    0 ∈ S → 174-j ∈ S → (∀ x ∈ S, 174-j < x → x < 174+j → False) →
    (∀ a d : ℕ, 0 < d → a ∈ S → a+d ∈ S → a+2*d ∉ S) →
    (∀ a d : ℕ, 0 < d → a+18*d < 348 → ∃ t : Fin 19, a+t.val*d ∈ S) →
    (∀ x ∈ S, x ≠ 0 → x ≠ 174-j → ∃ a d : ℕ, 0 < d ∧ a+18*d < 348 ∧
      (∃ t : Fin 19, a+t.val*d=x) ∧ ∀ t : Fin 19, a+t.val*d ∈ S → a+t.val*d=x) →
    (let R (x : ℕ) := x=348 ∨ x ∈ S
     ∃ a d : ℕ, 0 < d ∧ a+2*d ≤ 348 ∧
       (R a ∨ R (348-a)) ∧ (R (a+d) ∨ R (348-(a+d))) ∧
       (R (a+2*d) ∨ R (348-(a+2*d))) ∧ ¬ (R a ∧ R (a+d) ∧ R (a+2*d)) ∧
       ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d)))) →
    (let R (x : ℕ) := x=348 ∨ x ∈ S
     ∃ u v : ℕ, 0 < u ∧ u < v ∧ v ≤ 174 ∧
       ¬ (R (174-u) ↔ R (174+u)) ∧ ¬ (R (174-v) ↔ R (174+v))) →
    ∃ a d : ℕ, 0 < d ∧ a+2*d=348 ∧ a ∈ S ∧ a+d ∈ S

/-- The finite red endpoint test with at most one asymmetric pair. -/
def H2 : Prop :=
  ∀ (S : ℕ → Prop) (j k : ℕ), (1 ≤ j ∧ j ≤ 2) → (0 < k ∧ k ≤ 174) →
    (let R (x : ℕ) := x=348 ∨ S x
     ∀ x ≤ 348, x ≠ 174-k → x ≠ 174+k → (R x ↔ R (348-x))) →
    S (174-j) → (∀ x, 174-j < x → x < 174+j → ¬ S x) →
    (∀ a d : ℕ, 0 < d → S a → S (a+d) → ¬ S (a+2*d)) →
    (∀ a d : ℕ, 0 < d → a+18*d < 348 → ∃ t : Fin 19, S (a+t.val*d)) →
    ∃ a d : ℕ, 0 < d ∧ a+2*d=348 ∧ S a ∧ S (a+d)

lemma symmetric_outside_one (R : ℕ → Prop)
    (none : ¬ ∃ u v : ℕ, 0 < u ∧ u < v ∧ v ≤ 174 ∧
      ¬ (R (174-u) ↔ R (174+u)) ∧ ¬ (R (174-v) ↔ R (174+v))) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 174 ∧ ∀ x ≤ 348, x ≠ 174-k → x ≠ 174+k → (R x ↔ R (348-x)) := by
  let bad (v : ℕ) := ¬ (R (174-v) ↔ R (174+v))
  have choose : ∃ k : ℕ, 0 < k ∧ k ≤ 174 ∧
      ∀ v : ℕ, 0 < v → v ≤ 174 → v ≠ k → ¬ bad v := by
    by_cases some : ∃ k : ℕ, 0 < k ∧ k ≤ 174 ∧ bad k
    · obtain ⟨k,hk,bk,sk⟩ := some
      refine ⟨k,hk,bk,?_⟩
      intro v hv bv ne sv
      by_cases less : v < k
      · exact none ⟨v,k,hv,less,bk,sv,sk⟩
      · exact none ⟨k,v,hk,by omega,bv,sk,sv⟩
    · exact ⟨1,by decide,by decide,fun v hv bv _ sv => some ⟨v,hv,bv,sv⟩⟩
  obtain ⟨k,hk,bk,unique⟩ := choose
  have same (v : ℕ) (hv : 0 < v) (bv : v ≤ 174) (diff : v ≠ k) :
      R (174-v) ↔ R (174+v) := Classical.byContradiction (unique v hv bv diff)
  refine ⟨k,hk,bk,?_⟩
  intro x hx lo hi
  by_cases left : x < 174
  · have h := same (174-x) (by omega) (by omega) (by omega)
    simpa only [show 174-(174-x)=x from by omega,show 174+(174-x)=348-x from by omega] using h
  by_cases right : 174 < x
  · have h := (same (x-174) (by omega) (by omega) (by omega)).symm
    simpa only [show 174-(x-174)=348-x from by omega,show 174+(x-174)=x from by omega] using h
  rw [show 348-x=x from by omega]

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R1_H1_R1.H2 := by
  intro many one j hj hmax S bound zero anchor gap free hit minimal mixed
  let R (x : ℕ) := x=348 ∨ x ∈ S
  have result : ∃ a d : ℕ, 0 < d ∧ a+2*d=348 ∧ a ∈ S ∧ a+d ∈ S := by
    by_cases two : ∃ u v : ℕ, 0 < u ∧ u < v ∧ v ≤ 174 ∧
        ¬ (R (174-u) ↔ R (174+u)) ∧ ¬ (R (174-v) ↔ R (174+v))
    · exact many j hj hmax S bound zero anchor gap free hit minimal mixed two
    obtain ⟨k,hk,bk,agree⟩ := symmetric_outside_one R two
    exact one (fun x => x ∈ S) j k ⟨hj,hmax⟩ ⟨hk,bk⟩ agree anchor
      (fun x lo hi hx => gap x hx lo hi) free hit
  first | exact result | exact fun _ => result

end OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1
