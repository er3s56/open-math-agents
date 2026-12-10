import OMAReductions.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1

/-!
# Red endpoint test with two same-side exceptional pairs

The preceding reduction bounds the nearer distance by 87 and the sum by
240. Split the remaining range 59 through 87 into two finite intervals.
The first hypothesis retains the other configurations. Both orientations
of the red sites reduce to the same two interval checks by reflection.
-/

namespace OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1

/-- The remaining minimal red prefixes. -/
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
    (let R (x : ℕ) := x=348 ∨ x∈S
     ¬ ∃ (f : Bool) (u v : ℕ), 58<u ∧ u<v ∧ v<174 ∧
       (let T (x : ℕ) := if f then R (348-x) else R x
        T (174-u) ∧ T (174-v) ∧ ¬ T (174+u) ∧ ¬ T (174+v) ∧
          ∀ x ≤ 348, T x → ¬ T (348-x) → x=174-u ∨ x=174-v)) →
    ∃ a d : ℕ, 0 < d ∧ a+2*d=348 ∧ a ∈ S ∧ a+d ∈ S

/-- The nearer distance ranges from 59 to 71, inclusive. -/
def H2 : Prop :=
  ∀ (R : ℕ → Prop) (j u v : ℕ), (1≤j ∧ j≤2) → (58<u ∧ u≤71 ∧ u+v≤240) → u<v → v<174 →
    (R (174-u) ∧ R (174-v) ∧ ¬ R (174+u) ∧ ¬ R (174+v) ∧
      ∀ x ≤ 348, R x → ¬ R (348-x) → x=174-u ∨ x=174-v) →
    R 0 → R 348 → R (174-j) → R (174+j) → (∀ x, 174-j<x → x<174+j → ¬ R x) →
    (∀ a d, 0<d → a+2*d≤348 → R a → R (a+d) → ¬R (a+2*d)) →
    (∀ a d, 0<d → a+18*d≤348 → ∃ i : Fin 19, R (a+i.val*d)) →
    (∃ a d, 0<d ∧ a+2*d≤348 ∧ (R a ∨ R (348-a)) ∧ (R (a+d) ∨ R (348-(a+d))) ∧
      (R (a+2*d) ∨ R (348-(a+2*d))) ∧ ¬ (R a ∧ R (a+d) ∧ R (a+2*d)) ∧
      ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d)))) →
    let privateRow (x : ℕ) := ∃ a d, 0<d ∧ a+18*d≤348 ∧
      (∃ i : Fin 19, a+i.val*d=x) ∧ ∀ i : Fin 19, R (a+i.val*d) → a+i.val*d=x
    privateRow (174-u) → privateRow (174-v) → False

/-- The nearer distance ranges from 72 to 87, inclusive. -/
def H3 : Prop :=
  ∀ (R : ℕ → Prop) (j u v : ℕ), (1≤j ∧ j≤2) → (71<u ∧ u≤87 ∧ u+v≤240) → u<v → v<174 →
    (R (174-u) ∧ R (174-v) ∧ ¬ R (174+u) ∧ ¬ R (174+v) ∧
      ∀ x ≤ 348, R x → ¬ R (348-x) → x=174-u ∨ x=174-v) →
    R 0 → R 348 → R (174-j) → R (174+j) → (∀ x, 174-j<x → x<174+j → ¬ R x) →
    (∀ a d, 0<d → a+2*d≤348 → R a → R (a+d) → ¬R (a+2*d)) →
    (∀ a d, 0<d → a+18*d≤348 → ∃ i : Fin 19, R (a+i.val*d)) →
    (∃ a d, 0<d ∧ a+2*d≤348 ∧ (R a ∨ R (348-a)) ∧ (R (a+d) ∨ R (348-(a+d))) ∧
      (R (a+2*d) ∨ R (348-(a+2*d))) ∧ ¬ (R a ∧ R (a+d) ∧ R (a+2*d)) ∧
      ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d)))) →
    let privateRow (x : ℕ) := ∃ a d, 0<d ∧ a+18*d≤348 ∧
      (∃ i : Fin 19, a+i.val*d=x) ∧ ∀ i : Fin 19, R (a+i.val*d) → a+i.val*d=x
    privateRow (174-u) → privateRow (174-v) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro rest lower upper j lo hi S bs z aj gap sf cover minimal mixed two previousBounds
  let R (x : ℕ) := x=348 ∨ x∈S
  let orient (f : Bool) (R : ℕ → Prop) (x : ℕ) : Prop := if f then R (348-x) else R x

  let LeftOnly (R : ℕ → Prop) (u v : ℕ) : Prop :=
    R (174-u) ∧ R (174-v) ∧ ¬ R (174+u) ∧ ¬ R (174+v) ∧
    ∀ x ≤ 348, R x → ¬ R (348-x) → x=174-u ∨ x=174-v

  let Large (R : ℕ → Prop) : Prop :=
    ∃ (f : Bool) (u v : ℕ), 58<u ∧ u<v ∧ v<174 ∧ LeftOnly (orient f R) u v

  let Free (R : ℕ → Prop) : Prop :=
    ∀ a d, 0<d → a+2*d≤348 → R a → R (a+d) → ¬R (a+2*d)

  let Hits (R : ℕ → Prop) : Prop :=
    ∀ a d, 0<d → a+18*d≤348 → ∃ i : Fin 19, R (a+i.val*d)

  let Private (R : ℕ → Prop) (x : ℕ) : Prop :=
    ∃ a d, 0<d ∧ a+18*d≤348 ∧ (∃ i : Fin 19, a+i.val*d=x) ∧ ∀ i : Fin 19, R (a+i.val*d) → a+i.val*d=x
  by_cases big : Large R
  · by_contra miss
    have zero : R 0 := Or.inr z
    have edge : R 348 := Or.inl rfl
    have anchor : R (174-j) := Or.inr aj
    have blank (x : ℕ) (lx : 174-j<x) (rx : x<174+j) : ¬R x :=
      fun h => h.elim (by omega) (fun r => gap x r lx rx)
    have free : Free R := by
      intro a d hd he x y w
      have ax := x.resolve_left (by omega)
      have ay := y.resolve_left (by omega)
      exact w.elim (fun eq => miss ⟨a,d,hd,eq,ax,ay⟩) (sf a d hd ax ay)
    have hits : Hits R := by
      intro a d hd he
      by_cases endAt : a+18*d=348
      · exact ⟨⟨18,by decide⟩,Or.inl endAt⟩
      obtain ⟨i,ri⟩ := cover a d hd (by omega)
      exact ⟨i,Or.inr ri⟩
    have priv (x : ℕ) (pos : 0<x) (bx : x<348) (nx : x≠174-j) (rx : R x) : Private R x := by
      obtain ⟨a,d,hd,he,onRow,sole⟩ := minimal x (rx.resolve_left (by omega)) (by omega) nx
      refine ⟨a,d,hd,by omega,onRow,?_⟩
      intro t rt
      have bt := Nat.mul_le_mul_right d (show t.val≤18 from by omega)
      exact sole t (rt.resolve_left (by omega))
    obtain ⟨f,u,v,hu,uv,bv,side⟩ := big
    have prior : ¬(87<u ∨ 240<u+v) :=
      fun h => previousBounds ⟨f,u,v,h,uv,bv,side⟩
    have total : u+v≤240 := by omega
    cases f with
    | false =>
      change LeftOnly R u v at side
      obtain ⟨l,r⟩ := anchors ⟨lo,hi⟩ hu uv bv side (Or.inl anchor)
      by_cases small : u≤71
      · exact lower R j u v ⟨lo,hi⟩ ⟨hu,small,total⟩ uv bv side zero edge l r blank free hits mixed
          (priv _ (by omega) (by omega) (by omega) side.1) (priv _ (by omega) (by omega) (by omega) side.2.1)
      · exact upper R j u v ⟨lo,hi⟩ ⟨by omega,by omega,total⟩ uv bv side zero edge l r blank free hits mixed
          (priv _ (by omega) (by omega) (by omega) side.1) (priv _ (by omega) (by omega) (by omega) side.2.1)
    | true =>
      let T (x : ℕ) := R (348-x)
      change LeftOnly T u v at side
      have a : T (174+j) := by change R (348-(174+j)); rwa [show 348-(174+j)=174-j from by omega]
      obtain ⟨l,r⟩ := anchors ⟨lo,hi⟩ hu uv bv side (Or.inr a)
      have pr (k : ℕ) (hk : 58<k) (bk : k<174) (rk : T (174-k)) : Private T (174-k) := by
        have e : 348-(174-k)=174+k := by omega
        change R (348-(174-k)) at rk
        have q := rev_private (priv (174+k) (by omega) (by omega) (by omega) (e ▸ rk))
        simpa only [show 348-(174+k)=174-k from by omega] using q
      by_cases small : u≤71
      · exact lower T j u v ⟨lo,hi⟩ ⟨hu,small,total⟩ uv bv side edge zero l r
          (fun x lx rx => blank (348-x) (by omega) (by omega)) (rev_free free) (rev_hits hits)
          (rev_mixed mixed) (pr u hu (by omega) side.1) (pr v (by omega) bv side.2.1)
      · exact upper T j u v ⟨lo,hi⟩ ⟨by omega,by omega,total⟩ uv bv side edge zero l r
          (fun x lx rx => blank (348-x) (by omega) (by omega)) (rev_free free) (rev_hits hits)
          (rev_mixed mixed) (pr u hu (by omega) side.1) (pr v (by omega) bv side.2.1)
  · exact rest j lo hi S bs z aj gap sf cover minimal mixed two big

end OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1_H1_R1
