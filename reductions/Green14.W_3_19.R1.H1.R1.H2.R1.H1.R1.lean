import OMAReductions.R_Green14_W_3_19_R1_H1_R1_H2_R1

/-!
# The two-defect red endpoint problem with two distance bounds

Reflect about 174 so that the two red members of the exceptional mirror
pairs lie to the left. The second step isolates pairs with nearer distance
above 87 or total distance above 240. Its inputs include the two private rows and the mixed triple inherited
from the minimal prefix. The first step retains the other configurations.
-/

namespace OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1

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
     ¬ ∃ (f : Bool) (u v : ℕ), (87<u ∨ 240<u+v) ∧ u<v ∧ v<174 ∧
       (let T (x : ℕ) := if f then R (348-x) else R x
        T (174-u) ∧ T (174-v) ∧ ¬ T (174+u) ∧ ¬ T (174+v) ∧
          ∀ x ≤ 348, T x → ¬ T (348-x) → x=174-u ∨ x=174-v)) →
    ∃ a d : ℕ, 0 < d ∧ a+2*d=348 ∧ a ∈ S ∧ a+d ∈ S

/-- Two exceptional red sites to the left of the midpoint, with nearer distance above 87 or sum above 240. -/
def H2 : Prop :=
  ∀ (R : ℕ → Prop) (j u v : ℕ), (1≤j ∧ j≤2) → (87<u ∨ 240<u+v) → u<v → v<174 →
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

lemma rev_free {R : ℕ → Prop} (f : (
    ∀ a d, 0<d → a+2*d≤348 → R a → R (a+d) → ¬R (a+2*d))) : (
    ∀ a d, 0<d → a+2*d≤348 → R (348-a) → R (348-(a+d)) → ¬R (348-(a+2*d))) := by
  intro a d hd he r0 r1 r2
  let b := 348-(a+2*d)
  exact f b d hd (by dsimp [b]; omega) r2
    (by rwa [show b+d=348-(a+d) from by dsimp [b]; omega])
    (by rwa [show b+2*d=348-a from by dsimp [b]; omega])

lemma rev_site {a d : ℕ} (he : a+18*d≤348) (i : Fin 19) :
    348-(a+18*d)+(18-i.val)*d=348-(a+i.val*d) := by
  have small := Nat.mul_le_mul_right d (show i.val≤18 from by omega)
  rw [Nat.sub_mul]; omega

lemma rev_hits {R : ℕ → Prop} (hit : (
    ∀ a d, 0<d → a+18*d≤348 → ∃ i : Fin 19, R (a+i.val*d))) : (
    ∀ a d, 0<d → a+18*d≤348 → ∃ i : Fin 19, R (348-(a+i.val*d))) := by
  intro a d hd he
  obtain ⟨i,ri⟩ := hit (348-(a+18*d)) d hd (by omega)
  let k : Fin 19 := ⟨18-i.val,by omega⟩
  refine ⟨k,?_⟩
  have eq := rev_site he k
  rw [show 18-k.val=i.val from by dsimp [k]; omega] at eq
  exact eq ▸ ri

lemma rev_private {R : ℕ → Prop} {x : ℕ} (privateRow : (
    ∃ a d, 0<d ∧ a+18*d≤348 ∧ (∃ i : Fin 19, a+i.val*d=x) ∧ ∀ i : Fin 19, R (a+i.val*d) → a+i.val*d=x)) :
    (
    ∃ a d, 0<d ∧ a+18*d≤348 ∧ (∃ i : Fin 19, a+i.val*d=348-x) ∧ ∀ i : Fin 19, R (348-(a+i.val*d)) → a+i.val*d=348-x) := by
  obtain ⟨a,d,hd,he,⟨i,hi⟩,sole⟩ := privateRow
  let b := 348-(a+18*d)
  refine ⟨b,d,hd,by dsimp [b]; omega,⟨⟨18-i.val,by omega⟩,?_⟩,?_⟩
  · change 348-(a+18*d)+(18-i.val)*d=348-x
    rw [rev_site he i,hi]
  · intro t rt
    let k : Fin 19 := ⟨18-t.val,by omega⟩
    have e := rev_site he k
    rw [show 18-k.val=t.val from by dsimp [k]; omega] at e
    have bound := Nat.mul_le_mul_right d (show k.val≤18 from by omega)
    have rk : R (a+k.val*d) := by
      change R (348-(348-(a+18*d)+t.val*d)) at rt
      rwa [e,show 348-(348-(a+k.val*d))=a+k.val*d from by omega] at rt
    change 348-(a+18*d)+t.val*d=348-x
    rw [e,sole k rk]

lemma rev_mixed {R : ℕ → Prop} (m : (
    ∃ a d, 0<d ∧ a+2*d≤348 ∧ (R a ∨ R (348-a)) ∧ (R (a+d) ∨ R (348-(a+d))) ∧
    (R (a+2*d) ∨ R (348-(a+2*d))) ∧ ¬ (R a ∧ R (a+d) ∧ R (a+2*d)) ∧
    ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d))))) : (
    ∃ a d, 0<d ∧ a+2*d≤348 ∧ (R (348-a) ∨ R (348-(348-a))) ∧ (R (348-(a+d)) ∨ R (348-(348-(a+d)))) ∧
    (R (348-(a+2*d)) ∨ R (348-(348-(a+2*d)))) ∧ ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d))) ∧
    ¬ (R (348-(348-a)) ∧ R (348-(348-(a+d))) ∧ R (348-(348-(a+2*d))))) := by
  obtain ⟨a,d,hd,he,x,y,z,h,f⟩ := m
  refine ⟨a,d,hd,he,?_,?_,?_,f,?_⟩ <;>
    simp only [show 348-(348-a)=a from by omega,
      show 348-(348-(a+d))=a+d from by omega,
      show 348-(348-(a+2*d))=a+2*d from by omega]
  · exact x.symm
  · exact y.symm
  · exact z.symm
  · exact h

lemma anchors {T : ℕ → Prop} {j u v : ℕ} (hj : 1≤j ∧ j≤2) (hu : 58<u)
    (uv : u<v) (bv : v<174) (side : (
    T (174-u) ∧ T (174-v) ∧ ¬ T (174+u) ∧ ¬ T (174+v) ∧
  ∀ x ≤ 348, T x → ¬ T (348-x) → x=174-u ∨ x=174-v)) (one : T (174-j) ∨ T (174+j)) :
    T (174-j) ∧ T (174+j) := by
  have back : 348-(174-j)=174+j := by omega
  have fore : 348-(174+j)=174-j := by omega
  have both : T (174-j) ↔ T (174+j) := by
    constructor
    · intro hx; by_contra hn
      have e := side.2.2.2.2 _ (by omega) hx (by rwa [back])
      omega
    · intro hx; by_contra hn
      have e := side.2.2.2.2 _ (by omega) hx (by rwa [fore])
      omega
  exact one.elim (fun x => ⟨x,both.mp x⟩) (fun x => ⟨both.mpr x,x⟩)

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1.H1 := by
  intro rest large j lo hi S bs z aj gap sf cover minimal mixed two
  let R (x : ℕ) := x=348 ∨ x∈S
  let orient (f : Bool) (R : ℕ → Prop) (x : ℕ) : Prop := if f then R (348-x) else R x

  let LeftOnly (R : ℕ → Prop) (u v : ℕ) : Prop :=
    R (174-u) ∧ R (174-v) ∧ ¬ R (174+u) ∧ ¬ R (174+v) ∧
    ∀ x ≤ 348, R x → ¬ R (348-x) → x=174-u ∨ x=174-v

  let Large (R : ℕ → Prop) : Prop :=
    ∃ (f : Bool) (u v : ℕ), (87<u ∨ 240<u+v) ∧ u<v ∧ v<174 ∧ LeftOnly (orient f R) u v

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
    obtain ⟨f,u,v,zone,uv,bv,side⟩ := big
    have hu : 58<u := by omega
    cases f with
    | false =>
      change LeftOnly R u v at side
      obtain ⟨l,r⟩ := anchors ⟨lo,hi⟩ hu uv bv side (Or.inl anchor)
      exact large R j u v ⟨lo,hi⟩ zone uv bv side zero edge l r blank free hits mixed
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
      exact large T j u v ⟨lo,hi⟩ zone uv bv side edge zero l r
        (fun x lx rx => blank (348-x) (by omega) (by omega)) (rev_free free) (rev_hits hits)
        (rev_mixed mixed) (pr u hu (by omega) side.1) (pr v (by omega) bv side.2.1)
  · exact rest j lo hi S bs z aj gap sf cover minimal mixed two big

end OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1
