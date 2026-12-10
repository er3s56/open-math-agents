import OMAReductions.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Same-side exceptional pairs at nearer distance 59 through 71

Both near-center anchors are checked. Each private row forces at least one
blue site at every mirror distance it visits. The finite tables use the
resulting common-red exclusions and the parity of the two distances.
-/
namespace Green19OuterKernel

/-- A bit in the mask records a distance that cannot be red. -/
def bit (k : Nat) : Nat := 1 <<< k

def distancesBlue (P : Nat → Prop) (mask : Nat) : Prop :=
  ∀ k, mask.testBit k = true → ¬ P k

/-- Work in signed coordinates about the center. Both signs of a red distance are red. -/
def tripleFree (P : Nat → Prop) : Prop :=
  ∀ x y z : Int, x ≠ z → x + z = 2 * y →
    P x.natAbs → P y.natAbs → P z.natAbs → False

def folded (x : Nat) : Nat := ((x : Int) - 174).natAbs

def hitsRows (P : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → a + 18 * d ≤ 348 →
    ∃ t : Fin 19, P (folded (a + t.val * d))

theorem emptyBlue (P : Nat → Prop) : distancesBlue P 0 := by
  intro k h
  simp at h

theorem blueBit {P : Nat → Prop} {k : Nat} (h : ¬ P k) : distancesBlue P (bit k) := by
  intro i hi
  simp only [bit, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
  exact hi ▸ h

theorem blueOr {P : Nat → Prop} {m n : Nat} (hm : distancesBlue P m)
    (hn : distancesBlue P n) : distancesBlue P (m ||| n) := by
  intro i hi
  simp only [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (hm i) (hn i)

def middleBit (x y : Int) : Nat :=
  if (x + y) % 2 = 0 then bit ((x + y) / 2).natAbs else 0

def pairMask (x y : Int) : Nat :=
  bit (2 * x - y).natAbs ||| bit (2 * y - x).natAbs ||| middleBit x y

theorem pairMask_sound {P : Nat → Prop} (hf : tripleFree P) {x y : Int}
    (hne : x ≠ y) (hx : P x.natAbs) (hy : P y.natAbs) : distancesBlue P (pairMask x y) := by
  unfold pairMask
  apply blueOr
  · apply blueOr
    · exact blueBit (fun hz => hf y x (2*x-y) (by omega) (by omega) hy hx hz)
    · exact blueBit (fun hz => hf x y (2*y-x) (by omega) (by omega) hx hy hz)
  · unfold middleBit
    split
    · exact blueBit (fun hm => hf x ((x+y)/2) y hne (by omega) hx hm hy)
    · exact emptyBlue P

def twoRed (u v : Nat) : Nat :=
  if u = v then 0 else pairMask (u : Int) (v : Int) ||| pairMask (u : Int) (-(v : Int))

theorem twoRed_sound {P : Nat → Prop} (hf : tripleFree P) {u v : Nat}
    (hu : P u) (hv : P v) : distancesBlue P (twoRed u v) := by
  unfold twoRed
  split
  · exact emptyBlue P
  · apply blueOr
    · exact pairMask_sound hf (by omega) (by simpa using hu) (by simpa using hv)
    · exact pairMask_sound hf (by omega) (by simpa using hu) (by simpa using hv)

/-- The symmetric pair at distance u rules out the center, 3u and, if integral, u/3. -/
def oneRed (u : Nat) : Nat :=
  if u = 0 then 0 else
    bit 0 ||| bit (3*u) ||| (if u % 3 = 0 then bit (u/3) else 0)

theorem oneRed_sound {P : Nat → Prop} (hf : tripleFree P) {u : Nat}
    (hu : P u) : distancesBlue P (oneRed u) := by
  have third (k : Nat) (hk : 0 < k) (hr : P k) : ¬ P (3*k) := by
    intro ht
    apply hf (-(k : Int)) (k : Int) ((3*k : Nat) : Int) (by omega) (by omega)
      (by simpa using hr) (by simpa using hr) ht
  unfold oneRed
  split
  · exact emptyBlue P
  · rename_i nonzero
    apply blueOr
    · apply blueOr
      · apply blueBit
        intro h0
        exact hf (-(u : Int)) 0 (u : Int) (by omega) (by omega)
          (by simpa using hu) h0 (by simpa using hu)
      · exact blueBit (third u (by omega) hu)
    · split
      · apply blueBit
        intro hr
        have eq : 3*(u/3) = u := by omega
        exact third (u/3) (by omega) hr (by rw [eq]; exact hu)
      · exact emptyBlue P

def markRed (red : List Nat) (old v : Nat) : Nat :=
  red.foldl (fun m u => m ||| twoRed u v) (old ||| oneRed v)

theorem markRed_sound {P : Nat → Prop} (hf : tripleFree P) {red : List Nat} {b v : Nat}
    (hr : ∀ u ∈ red, P u) (hb : distancesBlue P b) (hv : P v) :
    distancesBlue P (markRed red b v) := by
  have aux (xs : List Nat) (hxs : ∀ u ∈ xs, P u) (m : Nat) (hm : distancesBlue P m) :
      distancesBlue P (xs.foldl (fun s u => s ||| twoRed u v) m) := by
    induction xs generalizing m with
    | nil => exact hm
    | cons x xs ih =>
      apply ih (fun u hu => hxs u (List.mem_cons_of_mem x hu))
      exact blueOr hm (twoRed_sound hf (hxs x (by simp)) hv)
  exact aux red hr _ (blueOr hb (oneRed_sound hf hv))

end Green19OuterKernel

namespace Green19OuterPair

open Green19OuterKernel (bit twoRed markRed oneRed pairMask middleBit)

def gap (a b : Nat) : Nat := if a ≤ b then b-a else a-b

def pair (u v : Nat) : Nat :=
  if u = v then 0 else
    let even := (u+v)%2 == 0
    (bit (gap (2*u) v) ||| bit (gap (2*v) u) ||| (if even then bit ((u+v)/2) else 0)) |||
    (bit (2*u+v) ||| bit (2*v+u) ||| (if even then bit (gap u v/2) else 0))

private theorem abs_gap (a b : Nat) : ((a : Int)-(b : Int)).natAbs = gap a b := by
  unfold gap
  split <;> omega

theorem pair_eq (u v : Nat) : pair u v = twoRed u v := by
  by_cases same : u=v
  · simp [pair,twoRed,same]
  simp only [pair,twoRed,same,if_false,pairMask,middleBit]
  have d1 : (2*(u:Int)-(v:Int)).natAbs = gap (2*u) v := by
    simpa using abs_gap (2*u) v
  have d2 : (2*(v:Int)-(u:Int)).natAbs = gap (2*v) u := by
    simpa using abs_gap (2*v) u
  have plus1 : (2*(u:Int) - -(v:Int)).natAbs = 2*u+v := by omega
  have plus2 : (2*(-(v:Int)) - (u:Int)).natAbs = 2*v+u := by omega
  rw [d1,d2,plus1,plus2]
  by_cases even : (u+v)%2=0
  · have sum : ((u:Int)+(v:Int))%2=0 := by omega
    have diff : ((u:Int) + -(v:Int))%2=0 := by omega
    have half1 : (((u:Int)+(v:Int))/2).natAbs = (u+v)/2 := by omega
    have half2 : (((u:Int) + -(v:Int))/2).natAbs = gap u v/2 := by
      unfold gap; split <;> omega
    simp [even,sum,diff,half1,half2]
  · have sum : ((u:Int)+(v:Int))%2≠0 := by omega
    have diff : ((u:Int) + -(v:Int))%2≠0 := by omega
    simp [even,sum,diff]

def mark (red : List Nat) (blue v : Nat) : Nat :=
  red.foldl (fun m u => m ||| pair u v) (blue ||| oneRed v)

theorem mark_eq (red : List Nat) (b v : Nat) : mark red b v = markRed red b v := by
  simp only [mark,markRed,pair_eq]

end Green19OuterPair


namespace Green19OuterFast

open Green19OuterKernel (bit folded distancesBlue tripleFree markRed markRed_sound blueOr blueBit)

/-- The two bit strings are the original progression and its reflection.
After shifting to the right half, a bit represents an unsigned distance. -/
def lattice (d : Nat) : Nat := ((1 <<< (19*d))-1) / ((1 <<< d)-1)

def rowMask (a d : Nat) : Nat :=
  ((lattice d <<< a) ||| (lattice d <<< (348-(a+18*d)))) >>> 174

private theorem lattice_bit (d t : Nat) (hd : 0 < d) (bd : d ≤ 19) (ht : t < 19) :
    (lattice d).testBit (t*d) = true := by
  have test : (List.range 20).all (fun s => (s == 0) ||
      (List.range 19).all (fun i => (lattice s).testBit (i*s))) = true := by rfl
  have h := (List.all_eq_true.mp test) d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact List.all_eq_true.mp (h.resolve_left (by omega)) t (List.mem_range.mpr ht)

private theorem shifted {d t base : Nat} (hd : 0 < d) (bd : d ≤ 19) (ht : t < 19) :
    (lattice d <<< base).testBit (base+t*d) = true := by
  rw [Nat.testBit_shiftLeft]
  simp [lattice_bit d t hd bd ht]

theorem rowMask_bit {a d t : Nat} (hd : 0 < d) (he : a+18*d ≤ 348) (ht : t < 19) :
    (rowMask a d).testBit (folded (a+t*d)) = true := by
  have bd : d ≤ 19 := by omega
  have last := Nat.mul_le_mul_right d (show t ≤ 18 from by omega)
  simp only [rowMask, Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true]
  by_cases south : 174 ≤ a+t*d
  · left
    have e : folded (a+t*d) + 174 = a+t*d := by unfold folded; omega
    simpa only [Nat.add_comm 174, e] using (shifted (base := a) hd bd ht)
  · right
    have e : 174+folded (a+t*d) = (348-(a+18*d))+(18-t)*d := by
      rw [Nat.sub_mul]; unfold folded; omega
    simpa only [Nat.add_comm (folded _), e] using
      (shifted (base := 348-(a+18*d)) (t := 18-t) hd bd (by omega))

def Impossible (extra : Nat → Nat) (allowed : Nat → Nat → Bool) (red : List Nat) (blue : Nat) : Prop :=
  ∀ P, tripleFree P → (∀ v, P v → distancesBlue P (extra v)) →
    (∀ a d, 0 < d → a+18*d ≤ 348 → allowed a d = true →
      ∃ t : Fin 19, P (folded (a+t.val*d))) →
    (∀ u ∈ red, P u) → distancesBlue P blue → False

def add (extra : Nat → Nat) (red : List Nat) (blue v : Nat) : Nat :=
  Green19OuterPair.mark red blue v ||| extra v

theorem branch {extra allowed red blue} (v : Nat)
    (yes : Impossible extra allowed (v::red) (add extra red blue v))
    (no : Impossible extra allowed red (blue ||| bit v)) :
    Impossible extra allowed red blue := by
  intro P free more hit hr hb
  by_cases hv : P v
  · apply yes P free more hit _ ?_
    · simpa using And.intro hv hr
    · simpa only [add,Green19OuterPair.mark_eq] using blueOr (markRed_sound free hr hb hv) (more v hv)
  · exact no P free more hit hr (blueOr hb (blueBit hv))

theorem leaf {extra allowed red blue} (a d : Nat) (valid : 0 < d ∧ a+18*d ≤ 348 ∧ allowed a d = true)
    (covered : rowMask a d &&& blue = rowMask a d) : Impossible extra allowed red blue := by
  intro P _ _ hit _ hb
  obtain ⟨t, redSite⟩ := hit a d valid.1 valid.2.1 valid.2.2
  have present := rowMask_bit (t := t.val) valid.1 valid.2.1 t.isLt
  rw [← covered, Nat.testBit_and, Bool.and_eq_true] at present
  exact hb _ present.2 redSite

/-- On this board an isolated bit is determined by its residue modulo 179. -/
def bitPosition (x : Nat) : Nat :=
  (0x595a135b3114525c7f32681519539d5d4d808f330c692e16091a39541d9e975e224e2a813c908534420da96a572f7d174b0a071b203a4055491e479fa198785fa323004f9a2b94827a3d759161866435a543710e25aa896b00581230517e67189c4c8e0b2d08381c9621293b8441a8567c4a061f3f4846a077a2ae999379746063a4702488001150669b8d2c37952883a77b053e4576ad9273626f8710658c3627a60444ac726e0f8b2603ab6d8a026c010000 >>> (8*(x%179))) % 256

theorem bitPosition_correct (i : Nat) (hi : i < 175) : bitPosition (bit i) = i := by
  have ok : (List.range 175).all (fun k => bitPosition (bit k) == k) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

/-- The least surviving distance supplies a binary color split. Its blue
alternative keeps the same row, and a red alternative reads the next row. -/
def visit (extra : Nat → Nat) (sub : Nat → List Nat → Nat → Option Nat)
    (mask : Nat) (red : List Nat) : Nat → Nat → Nat → Option Nat
  | fuel, code, blue =>
    let known := mask &&& blue
    if known = mask then some code else
      match fuel with
      | 0 => none
      | f+1 =>
        let rem := mask - known
        let v := bitPosition (rem - (rem &&& (rem-1)))
        match sub code (v::red) (add extra red blue v) with
        | none => none
        | some next => visit extra sub mask red f next (blue ||| bit v)

theorem visit_sound {extra allowed red} (sub : Nat → List Nat → Nat → Option Nat)
    (hs : ∀ p rs b, (sub p rs b).isSome = true → Impossible extra allowed rs b)
    {a d : Nat} (valid : 0 < d ∧ a+18*d ≤ 348 ∧ allowed a d = true) (fuel code blue : Nat)
    (ok : (visit extra sub (rowMask a d) red fuel code blue).isSome = true) :
    Impossible extra allowed red blue := by
  induction fuel generalizing code blue with
  | zero =>
    simp only [visit] at ok
    split at ok
    · exact leaf a d valid (by assumption)
    · contradiction
  | succ f ih =>
    simp only [visit] at ok
    split at ok
    · exact leaf a d valid (by assumption)
    · split at ok
      · contradiction
      · rename_i next e
        exact branch _ (hs _ _ _ (by rw [e]; rfl)) (ih _ _ ok)

/-- A token decodes to a physical row and the unread part of its certificate. -/
def replay (decode : Nat → Nat × Nat) (extra : Nat → Nat) (allowed : Nat → Nat → Bool) :
    Nat → Nat → List Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f+1, code, red, blue =>
    let (w, next) := decode code
    let d := w % 32
    let a := w / 32
    if 0 < d ∧ a+18*d ≤ 348 ∧ allowed a d = true then
      visit extra (replay decode extra allowed f) (rowMask a d) red 19 next blue
    else none

theorem replay_sound {decode extra allowed} (f code : Nat) (red : List Nat) (blue : Nat)
    (ok : (replay decode extra allowed f code red blue).isSome = true) : Impossible extra allowed red blue := by
  induction f generalizing code red blue with
  | zero => contradiction
  | succ f ih =>
    simp only [replay] at ok
    split at ok
    · exact visit_sound _ ih (by assumption) _ _ _ ok
    · contradiction

end Green19OuterFast


/-
# Two outer mirror defects on the same side

The board has sites 0 through 348. In the chosen orientation the two red
members of the exceptional pairs are to the left of 174. A mixed red triple
then forces both cross-pair midpoints red. A row on which one exceptional
site is the only red site must meet a reflected exceptional site. If it
meets the opposite pair, its two indices have odd separation.
-/

namespace Green19Outer

def Free (R : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → a+2*d ≤ 348 → R a → R (a+d) → ¬ R (a+2*d)

def Hits (R : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → a+18*d ≤ 348 → ∃ i : Fin 19, R (a+i.val*d)

def OnRow (a d x : Nat) : Prop := ∃ i : Fin 19, a+i.val*d=x

def Private (R : Nat → Prop) (x : Nat) : Prop :=
  ∃ a d, 0 < d ∧ a+18*d ≤ 348 ∧ OnRow a d x ∧ ∀ i : Fin 19, R (a+i.val*d) → a+i.val*d=x

def UnionRed (R : Nat → Prop) (x : Nat) : Prop := R x ∨ R (348-x)

def Mixed (R : Nat → Prop) : Prop :=
  ∃ a d, 0 < d ∧ a+2*d ≤ 348 ∧ UnionRed R a ∧ UnionRed R (a+d) ∧ UnionRed R (a+2*d) ∧
    ¬ (R a ∧ R (a+d) ∧ R (a+2*d)) ∧ ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d)))

structure LeftDefects (R : Nat → Prop) (u v : Nat) : Prop where
  redU : R (174-u)
  redV : R (174-v)
  blueU : ¬ R (174+u)
  blueV : ¬ R (174+v)
  locate : ∀ x ≤ 348, R x → ¬ R (348-x) → x=174-u ∨ x=174-v

theorem reverse_hits {R : Nat → Prop} (hit : Hits R) : Hits (fun x => R (348-x)) := by
  intro a d hd he
  let b := 348-(a+18*d)
  obtain ⟨i,hi⟩ := hit b d hd (by dsimp [b]; omega)
  have bound := Nat.mul_le_mul_right d (show i.val ≤ 18 from by omega)
  refine ⟨⟨18-i.val, by omega⟩, ?_⟩
  change R (348-(a+(18-i.val)*d))
  rwa [Nat.sub_mul,show 348-(a+(18*d-i.val*d))=b+i.val*d from by dsimp [b]; omega]

private theorem exclusive {A B : Nat → Prop} {a b c : Nat}
    (ha : A a ∨ B a) (hb : A b ∨ B b) (hc : A c ∨ B c) (miss : ¬ (B a ∧ B b ∧ B c)) :
    ∃ x, (x=a ∨ x=b ∨ x=c) ∧ A x ∧ ¬ B x := by
  by_cases ba : B a
  · by_cases bb : B b
    · have bc : ¬ B c := fun h => miss ⟨ba,bb,h⟩
      exact ⟨c,.inr (.inr rfl),hc.resolve_right bc,bc⟩
    · exact ⟨b,.inr (.inl rfl),hb.resolve_right bb,bb⟩
  · exact ⟨a,.inl rfl,ha.resolve_right ba,ba⟩

/-- The two midpoint sites have distance (v-u)/2 from the center. -/
theorem outer_midpoints {R : Nat → Prop} {u v : Nat} (hu : 58 < u) (uv : u < v) (bv : v < 174)
    (sides : LeftDefects R u v) (center : ¬ R 174) (mixed : Mixed R) :
    let h := (v-u)/2
    v=u+2*h ∧ R (174-h) ∧ R (174+h) := by
  obtain ⟨a,d,hd,he,ha,hb,hc,noR,noF⟩ := mixed
  obtain ⟨x,hx,rx,nx⟩ := exclusive (A := R) (B := fun t => R (348-t)) ha hb hc noF
  obtain ⟨y,hy,ry,ny⟩ := exclusive (A := fun t => R (348-t)) (B := R) ha.symm hb.symm hc.symm noR
  have ux := sides.locate x (by omega) rx nx
  have uy := sides.locate (348-y) (by omega) ry (by rwa [show 348-(348-y)=y from by omega])
  have ex : x=a ∧ y=a+2*d := by omega
  let h := (v-u)/2
  have nc : a+d ≠ 174 := by
    intro e
    apply center
    have red : UnionRed R 174 := e ▸ hb
    exact red.elim id (fun k => k)
  have middle : v=u+2*h ∧ (a+d=174-h ∨ a+d=174+h) := by dsimp [h]; omega
  have bb : 348-(174-h)=174+h := by dsimp [h]; omega
  have ff : 348-(174+h)=174-h := by dsimp [h]; omega
  have both : R (174-h) ↔ R (174+h) := by
    constructor
    · intro l
      apply Classical.byContradiction
      intro r
      have pos := sides.locate (174-h) (by omega) l (by rwa [bb])
      dsimp [h] at pos; omega
    · intro r
      apply Classical.byContradiction
      intro l
      have pos := sides.locate (174+h) (by dsimp [h]; omega) r (by rwa [ff])
      dsimp [h] at pos; omega
  have red : R (174-h) := by
    rcases middle.2 with eq | eq
    · change R (a+d) ∨ R (348-(a+d)) at hb
      rw [eq,bb] at hb
      exact hb.elim id both.mpr
    · change R (a+d) ∨ R (348-(a+d)) at hb
      rw [eq,ff] at hb
      exact hb.elim both.mpr id
  exact ⟨middle.1,red,both.mp red⟩

def Fits (s : Nat) : Prop := ∃ n d : Nat, 0<n ∧ n≤18 ∧ 0<d ∧ d≤19 ∧ s=n*d

def OddFits (s : Nat) : Prop := ∃ n d : Nat, 0<n ∧ n≤18 ∧ n%2=1 ∧ 0<d ∧ d≤19 ∧ s=n*d

private theorem row_separation {R : Nat → Prop} {a d x y s : Nat} (hd : 0<d) (he : a+18*d≤348)
    (xy : x<y) (diff : y=x+s) (first : OnRow a d x) (last : OnRow a d y)
    (sole : ∀ i : Fin 19, R (a+i.val*d) → a+i.val*d=x) :
    Fits s ∧ ((∃ m, x+y=2*m ∧ R m) → OddFits s) := by
  obtain ⟨i,hi⟩ := first
  obtain ⟨k,hk⟩ := last
  have ord : i.val < k.val := by
    apply Classical.byContradiction
    intro bad
    have le := Nat.mul_le_mul_right d (show k.val ≤ i.val from by omega)
    omega
  let t := k.val-i.val
  have prod : s=t*d := by dsimp [t]; rw [Nat.sub_mul]; omega
  have tt : 0<t ∧ t≤18 := by dsimp [t]; omega
  refine ⟨⟨t,d,tt.1,tt.2,hd,by omega,prod⟩,?_⟩
  rintro ⟨m,hm,rm⟩
  have odd : t%2=1 := by
    apply Classical.byContradiction
    intro no
    have et : t=2*(t/2) := by omega
    have twice : t*d=2*((t/2)*d) := by calc
      t*d = (2*(t/2))*d := congrArg (fun n => n*d) et
      _ = _ := Nat.mul_assoc _ _ _
    let idx : Fin 19 := ⟨i.val+t/2,by dsimp [t]; omega⟩
    have atMid : a+idx.val*d=m := by change a+(i.val+t/2)*d=m; rw [Nat.add_mul]; omega
    have e := sole idx (atMid.symm ▸ rm)
    omega
  exact ⟨t,d,tt.1,tt.2,odd,hd,by omega,prod⟩

private theorem private_pair {R : Nat → Prop} {u v k : Nat} (uv : u<v) (bv : v<174)
    (which : k=u ∨ k=v) (sides : LeftDefects R u v) (hit : Hits R) (priv : Private R (174-k))
    (mu : v=u+2*((v-u)/2)) (left : R (174-(v-u)/2)) (right : R (174+(v-u)/2))
    (positive : 0<u) : Fits (2*k) ∨ OddFits (u+v) := by
  obtain ⟨a,d,hd,he,pos,sole⟩ := priv
  obtain ⟨i,ri⟩ := reverse_hits hit a d hd he
  let y := a+i.val*d
  have bound := Nat.mul_le_mul_right d (show i.val ≤ 18 from by omega)
  have by' : y≤348 := by dsimp [y]; omega
  have ny : ¬ R y := by
    intro red
    have e : y=174-k := sole i red
    rcases which with w | w
    · exact sides.blueU ((show 348-y=174+u from by omega) ▸ ri)
    · exact sides.blueV ((show 348-y=174+v from by omega) ▸ ri)
  have loc := sides.locate (348-y) (by omega) ri (by rwa [show 348-(348-y)=y from by omega])
  have endPos : OnRow a d y := ⟨i,rfl⟩
  rcases which with w | w <;> rcases loc with e | e
  · left
    exact (row_separation hd he (by omega) (by omega) pos endPos sole).1
  · right
    exact (row_separation hd he (by omega) (by omega) pos endPos sole).2 ⟨_,by omega,right⟩
  · right
    exact (row_separation hd he (by omega) (by omega) pos endPos sole).2 ⟨_,by omega,left⟩
  · left
    exact (row_separation hd he (by omega) (by omega) pos endPos sole).1

/-- Both private rows use their own mirror diameters, or a cross row uses an odd number of steps. -/
theorem private_shapes {R : Nat → Prop} {u v : Nat} (hu : 58<u) (uv : u<v) (bv : v<174)
    (sides : LeftDefects R u v) (hit : Hits R) (pu : Private R (174-u)) (pv : Private R (174-v))
    (mid : v=u+2*((v-u)/2) ∧ R (174-(v-u)/2) ∧ R (174+(v-u)/2)) :
    OddFits (u+v) ∨ (Fits (2*u) ∧ Fits (2*v)) := by
  have a := private_pair uv bv (.inl rfl) sides hit pu mid.1 mid.2.1 mid.2.2 (by omega)
  have b := private_pair uv bv (.inr rfl) sides hit pv mid.1 mid.2.1 mid.2.2 (by omega)
  rcases a with x | cross
  · exact b.elim (fun y => .inr ⟨x,y⟩) Or.inl
  · exact .inl cross

end Green19Outer



namespace Green19Outer

open Green19OuterKernel (bit folded distancesBlue tripleFree twoRed pairMask middleBit markRed_sound
  emptyBlue blueBit blueOr)

def extra (u v x : Nat) : Nat := Green19OuterPair.pair u x ||| Green19OuterPair.pair v x

def touches (a d x : Nat) : Bool := decide (a≤x ∧ x≤a+18*d ∧ (x-a)%d=0)

def allowed (u v a d : Nat) : Bool := !(touches a d (174-u) || touches a d (174-v))

def seed (j u v : Nat) : Nat :=
  let b := ((1 <<< j)-1) ||| bit u ||| bit v ||| pairMask (u : Int) (v : Int)
  let b := Green19OuterFast.add (extra u v) [] b 174
  let b := Green19OuterFast.add (extra u v) [174] b j
  Green19OuterFast.add (extra u v) [j,174] b ((v-u)/2)

def Checked (j u v : Nat) : Prop :=
  Green19OuterFast.Impossible (extra u v) (allowed u v) [(v-u)/2,j,174] (seed j u v)

private def SignedFree (F : Int → Prop) : Prop :=
  ∀ x y z : Int, x ≠ z → x+z=2*y → F x → F y → F z → False

private theorem forbidden_pair {P : Nat → Prop} {F : Int → Prop}
    (free : SignedFree F) (lift : ∀ x : Int, P x.natAbs → F x) {x y : Int}
    (hne : x ≠ y) (hx : F x) (hy : F y) : distancesBlue P (pairMask x y) := by
  unfold pairMask
  apply blueOr
  · apply blueOr
    · exact blueBit (fun hz => free y x (2*x-y) (by omega) (by omega) hy hx (lift _ hz))
    · exact blueBit (fun hz => free x y (2*y-x) (by omega) (by omega) hx hy (lift _ hz))
  · unfold middleBit
    split
    · exact blueBit (fun hm => free x ((x+y)/2) y hne (by omega) hx (lift _ hm) hy)
    · exact emptyBlue P

private theorem single_extra {P : Nat → Prop} {F : Int → Prop} {k : Nat}
    (free : SignedFree F) (lift : ∀ x : Int, P x.natAbs → F x) (red : F (k : Int))
    (t : Nat) (ht : P t) : distancesBlue P (twoRed k t) := by
  unfold twoRed
  split
  · exact emptyBlue P
  · apply blueOr
    · exact forbidden_pair free lift (by omega) red (lift _ (by simpa using ht))
    · exact forbidden_pair free lift (by omega) red (lift _ (by simpa using ht))

private theorem touched {a d x : Nat} (i : Fin 19) (eq : a+i.val*d=x) : touches a d x=true := by
  have bound := Nat.mul_le_mul_right d (show i.val≤18 from by omega)
  apply decide_eq_true
  refine ⟨by omega,by omega,?_⟩
  rw [← eq,Nat.add_sub_cancel_left]
  simp

/-- Interpret a successful folded search on the 349 physical sites. -/
theorem close_with_blue {mask : Nat} {R : Nat → Prop} {j u v : Nat} (hj : 1≤j ∧ j≤2) (hu : 58<u) (uv : u<v)
    (bv : v<174) (sides : LeftDefects R u v) (edge0 : R 0) (edge : R 348)
    (aj : R (174-j)) (bj : R (174+j))
    (gap : ∀ x, 174-j<x → x<174+j → ¬R x) (free : Free R) (hit : Hits R)
    (mid : R (174-(v-u)/2) ∧ R (174+(v-u)/2)) (known : distancesBlue (fun t => t≤174 ∧ R (174-t) ∧ R (174+t)) mask)
    (cert : Green19OuterFast.Impossible (extra u v) (allowed u v) [(v-u)/2,j,174] (seed j u v ||| mask)) : False := by
  let P (t : Nat) := t≤174 ∧ R (174-t) ∧ R (174+t)
  let F (z : Int) := ∃ x : Nat, x≤348 ∧ (x:Int)=174-z ∧ R x
  have lift (z : Int) (hz : P z.natAbs) : F z := by
    cases z with
    | ofNat t =>
      obtain ⟨b,r,_⟩ := hz
      change t≤174 at b
      exact ⟨174-t,by omega,by change ((174-t : Nat) : Int)=174-(t:Int); omega,r⟩
    | negSucc t =>
      obtain ⟨b,_,r⟩ := hz
      change t+1≤174 at b
      exact ⟨174+(t+1),by omega,by omega,r⟩
  have sf : SignedFree F := by
    intro x y z ne avg rx ry rz
    obtain ⟨a,ha,ea,ra⟩ := rx
    obtain ⟨b,hb,eb,rb⟩ := ry
    obtain ⟨c,hc,ec,rc⟩ := rz
    have ordered (p q r : Nat) (lt : p<r) (e : p+r=2*q) (lim : r≤348)
        (hp : R p) (hq : R q) (hr : R r) : False :=
      free p (q-p) (by omega) (by omega) hp (by rwa [show p+(q-p)=q from by omega])
        (by rwa [show p+2*(q-p)=r from by omega])
    by_cases lt : a<c
    · exact ordered a b c lt (by omega) hc ra rb rc
    · exact ordered c b a (by omega) (by omega) ha rc rb ra
  have tf : tripleFree P := fun x y z ne e rx ry rz => sf x y z ne e (lift _ rx) (lift _ ry) (lift _ rz)
  have fu : F (u:Int) := ⟨174-u,by omega,by omega,sides.redU⟩
  have fv : F (v:Int) := ⟨174-v,by omega,by omega,sides.redV⟩
  have ex (x : Nat) (hx : P x) : distancesBlue P (extra u v x) := by
    simp only [extra,Green19OuterPair.pair_eq]
    exact blueOr (single_extra sf lift fu x hx) (single_extra sf lift fv x hx)
  have cov (a d : Nat) (hd : 0<d) (he : a+18*d≤348) (allow : allowed u v a d=true) :
      ∃ i : Fin 19, P (folded (a+i.val*d)) := by
    obtain ⟨i,hi⟩ := hit a d hd he
    let x := a+i.val*d
    have b := Nat.mul_le_mul_right d (show i.val≤18 from by omega)
    have bx : x≤348 := by dsimp [x]; omega
    have rr : R (348-x) := by
      apply Classical.byContradiction
      intro nr
      rcases sides.locate x bx hi nr with e | e
      · simp [allowed,touched i e] at allow
      · simp [allowed,touched i e] at allow
    refine ⟨i,?_⟩
    change folded x≤174 ∧ R (174-folded x) ∧ R (174+folded x)
    by_cases l : x≤174
    · have f : folded x=174-x := by unfold folded; omega
      rw [f,show 174-(174-x)=x from by omega,show 174+(174-x)=348-x from by omega]
      exact ⟨by omega,hi,rr⟩
    · have f : folded x=x-174 := by unfold folded; omega
      rw [f,show 174-(x-174)=348-x from by omega,show 174+(x-174)=x from by omega]
      exact ⟨by omega,rr,hi⟩
  have ep : P 174 := ⟨by decide,edge0,edge⟩
  have ar : P j := ⟨by omega,aj,bj⟩
  have mr : P ((v-u)/2) := ⟨by omega,mid⟩
  have blank : distancesBlue P ((1 <<< j)-1) := by
    intro z b h
    have lt : z<j := by simpa [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] using b
    exact gap (174+z) (by omega) (by omega) h.2.2
  have bu : ¬P u := fun h => sides.blueU h.2.2
  have bv' : ¬P v := fun h => sides.blueV h.2.2
  have b := blueOr (blueOr (blueOr blank (blueBit bu)) (blueBit bv'))
    (forbidden_pair sf lift (by omega : (u:Int)≠(v:Int)) fu fv)
  have add {l : List Nat} {m x : Nat} (hr : ∀ y∈l, P y) (hb : distancesBlue P m) (hx : P x) :
      distancesBlue P (Green19OuterFast.add (extra u v) l m x) := by
    simpa only [Green19OuterFast.add,Green19OuterPair.mark_eq] using blueOr (markRed_sound tf hr hb hx) (ex x hx)
  have b1 := add (l := []) (by simp) b ep
  have b2 := add (l := [174]) (by simpa using ep) b1 ar
  have b3 := add (l := [j,174]) (by simpa using And.intro ar ep) b2 mr
  exact cert P tf ex cov (by simpa using And.intro mr (And.intro ar ep)) (blueOr b3 known)

end Green19Outer



/- A private row leaves every folded distance it visits outside the common red set. -/

namespace Green19Outer

open Green19OuterKernel (folded bit distancesBlue emptyBlue blueBit blueOr)

def witnessOK (j u v k other a d : Nat) : Bool :=
  let h := (v-u)/2
  decide (0<d ∧ a+18*d≤348) && touches a d (174-k) &&
    (touches a d (174+u) || touches a d (174+v)) &&
    !(touches a d (174-other) || touches a d 0 || touches a d 348 ||
      touches a d (174-j) || touches a d (174+j) || touches a d (174-h) || touches a d (174+h))

def witnessRows (j u v k other : Nat) : List (Nat × Nat) :=
  (List.range 19).flatMap fun s =>
    let d := s+1
    ((List.range 19).map fun i => (174-k-i*d,d)).filter fun r => witnessOK j u v k other r.1 r.2

def maskOf (xs : List Nat) : Nat :=
  xs.foldr (fun x b => bit x ||| b) 0

def markedRow (a d : Nat) : Nat :=
  maskOf ((List.range 19).map fun i => folded (a+i*d))

def commonMask (rows : List (Nat × Nat)) : Nat :=
  rows.foldr (fun r m => markedRow r.1 r.2 &&& m) ((1 <<< 175)-1)

def forcedMask (j u v : Nat) : Nat :=
  commonMask (witnessRows j u v u v) ||| commonMask (witnessRows j u v v u)

def PrivateChecked (j u v : Nat) : Prop :=
  Green19OuterFast.Impossible (extra u v) (allowed u v) [(v-u)/2,j,174] (seed j u v ||| forcedMask j u v)

private theorem mem_touches {a d x : Nat} (i : Fin 19) (hi : a+i.val*d=x) : touches a d x=true := by
  have bound := Nat.mul_le_mul_right d (show i.val≤18 from by omega)
  apply decide_eq_true
  refine ⟨by omega,by omega,?_⟩
  rw [←hi,Nat.add_sub_cancel_left]
  simp

private theorem of_touches {a d x : Nat} (hd : 0<d) (touch : touches a d x=true) : OnRow a d x := by
  have valid : a≤x ∧ x≤a+18*d ∧ (x-a)%d=0 := of_decide_eq_true touch
  let i := (x-a)/d
  have eq : i*d=x-a := by
    have e := Nat.mod_add_div (x-a) d
    rw [valid.2.2,Nat.zero_add,Nat.mul_comm] at e
    exact e
  have small : i≤18 := by
    apply Classical.byContradiction
    intro bigger
    have greater : 18 < i := by omega
    have lt := Nat.mul_lt_mul_of_pos_right greater hd
    omega
  exact ⟨⟨i,by omega⟩,by change a+i*d=x; omega⟩

private theorem witness_mem {j u v k other a d : Nat} (hd : 0<d) (he : a+18*d≤348)
    (on : OnRow a d (174-k)) (valid : witnessOK j u v k other a d=true) :
    (a,d)∈witnessRows j u v k other := by
  obtain ⟨i,eq⟩ := on
  apply List.mem_flatMap.mpr
  refine ⟨d-1,List.mem_range.mpr (by omega),?_⟩
  simp only [show d-1+1=d from by omega]
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,by rw [show 174-k-i.val*d=a from by omega]⟩,valid⟩

private theorem maskOf_sound {P : Nat → Prop} (xs : List Nat) (h : ∀ x∈xs, ¬ P x) : distancesBlue P (maskOf xs) := by
  induction xs with
  | nil => exact emptyBlue P
  | cons x xs ih =>
    exact blueOr (blueBit (h x (by simp))) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem common_sound {P : Nat → Prop} {r : Nat × Nat} {rows : List (Nat × Nat)}
    (mem : r∈rows) (marked : distancesBlue P (markedRow r.1 r.2)) : distancesBlue P (commonMask rows) := by
  induction rows with
  | nil => simp at mem
  | cons a rows ih =>
    intro k hk red
    change ((markedRow a.1 a.2) &&& commonMask rows).testBit k=true at hk
    rw [Nat.testBit_and,Bool.and_eq_true] at hk
    rcases List.mem_cons.mp mem with eq | tail
    · subst a; exact marked k hk.1 red
    · exact ih tail k hk.2 red

private theorem both_sites {R : Nat → Prop} {x : Nat} (hx : x≤348)
    (h : R (174-folded x) ∧ R (174+folded x)) : R x ∧ R (348-x) := by
  by_cases le : x≤174
  · simpa only [show folded x=174-x from by unfold folded; omega,
      show 174-(174-x)=x from by omega,show 174+(174-x)=348-x from by omega] using h
  · have t := h.symm
    simpa only [show folded x=x-174 from by unfold folded; omega,
      show 174-(x-174)=348-x from by omega,show 174+(x-174)=x from by omega] using t

theorem private_common {R : Nat → Prop} {j u v k other : Nat} (hj : 1≤j ∧ j≤2) (hu : 58<u)
    (uv : u<v) (bv : v<174) (s : LeftDefects R u v) (choice : k=u ∧ other=v ∨ k=v ∧ other=u)
    (z : R 0) (endRed : R 348) (aj : R (174-j)) (bj : R (174+j))
    (mid : R (174-(v-u)/2) ∧ R (174+(v-u)/2)) (hits : Hits R) (priv : Private R (174-k)) :
    distancesBlue (fun t => t≤174 ∧ R (174-t) ∧ R (174+t)) (commonMask (witnessRows j u v k other)) := by
  obtain ⟨a,d,hd,he,on,sole⟩ := priv
  have bk : k<174 := by omega
  have blue : ¬R (174+k) := by rcases choice with ⟨rfl,_⟩ | ⟨rfl,_⟩; exact s.blueU; exact s.blueV
  have otherRed : R (174-other) := by rcases choice with ⟨_,rfl⟩ | ⟨_,rfl⟩; exact s.redV; exact s.redU
  have avoid (x : Nat) (rx : R x) (ne : x≠174-k) : touches a d x=false := by
    cases h : touches a d x with
    | false => rfl
    | true =>
      obtain ⟨i,e⟩ := of_touches hd h
      exact (ne (e.symm.trans (sole i (e.symm ▸ rx)))).elim
  have opp : (touches a d (174+u) || touches a d (174+v))=true := by
    obtain ⟨i,red⟩ := reverse_hits hits a d hd he
    let x := a+i.val*d
    have limit := Nat.mul_le_mul_right d (show i.val≤18 from by omega)
    have bx : x≤348 := by dsimp [x]; omega
    have no : ¬R x := fun rx => blue ((show 348-x=174+k from by have h := sole i rx; change x=174-k at h; omega) ▸ red)
    have loc := s.locate (348-x) (by omega) red (by rwa [show 348-(348-x)=x from by omega])
    rw [Bool.or_eq_true]
    rcases loc with l | r
    · exact Or.inl (mem_touches i (show x=174+u from by omega))
    · exact Or.inr (mem_touches i (show x=174+v from by omega))
  have good : witnessOK j u v k other a d=true := by
    obtain ⟨i,atK⟩ := on
    have inside : decide (0<d ∧ a+18*d≤348)=true := decide_eq_true ⟨hd,he⟩
    simp only [witnessOK,inside,mem_touches i atK,opp,
      avoid _ otherRed (by omega),avoid _ z (by omega),avoid _ endRed (by omega),
      avoid _ aj (by omega),avoid _ bj (by omega),avoid _ mid.1 (by omega),avoid _ mid.2 (by omega)]
    rfl
  apply common_sound (witness_mem hd he on good)
  apply maskOf_sound
  intro t mem jt
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
  have ii : i<19 := List.mem_range.mp hi
  have bound := Nat.mul_le_mul_right d (show i≤18 from by omega)
  let x := a+i*d
  have rs := both_sites (R := R) (x := x) (by dsimp [x]; omega) (eq.symm ▸ jt.2)
  have loc : x=174-k := sole ⟨i,ii⟩ rs.1
  exact blue ((show 348-x=174+k from by omega) ▸ rs.2)

theorem close_private_board {R : Nat → Prop} {j u v : Nat} (hj : 1≤j ∧ j≤2) (hu : 58<u)
    (uv : u<v) (bv : v<174) (s : LeftDefects R u v) (z : R 0) (e : R 348)
    (aj : R (174-j)) (bj : R (174+j)) (gap : ∀ x, 174-j<x → x<174+j → ¬R x)
    (free : Free R) (hit : Hits R) (mid : R (174-(v-u)/2) ∧ R (174+(v-u)/2))
    (pu : Private R (174-u)) (pv : Private R (174-v)) (cert : PrivateChecked j u v) : False := by
  have bu := private_common hj hu uv bv s (Or.inl ⟨rfl,rfl⟩) z e aj bj mid hit pu
  have bv' := private_common hj hu uv bv s (Or.inr ⟨rfl,rfl⟩) z e aj bj mid hit pv
  exact close_with_blue hj hu uv bv s z e aj bj gap free hit mid (blueOr bu bv') cert

end Green19Outer

namespace Green19MiddleLower

open Green19Outer

def batch0 : List (Nat × Nat) := [(59, 61), (59, 67), (59, 71), (59, 73), (59, 77), (59, 85), (59, 91), (59, 95), (59, 97), (59, 103)]
def batch1 : List (Nat × Nat) := [(59, 111), (59, 117), (59, 121), (59, 123), (59, 139), (59, 145), (59, 149), (59, 151), (60, 64), (60, 66)]
def batch2 : List (Nat × Nat) := [(60, 68), (60, 70), (60, 72), (60, 76), (60, 78), (60, 80), (60, 84), (60, 88), (60, 90), (60, 94)]
def batch3 : List (Nat × Nat) := [(60, 96), (60, 98), (60, 102), (60, 104), (60, 108), (60, 110), (60, 112), (60, 114), (60, 116), (60, 120)]
def batch4 : List (Nat × Nat) := [(60, 122), (60, 126), (60, 128), (60, 136), (60, 138), (60, 144), (60, 148), (60, 150), (60, 152), (60, 162)]
def batch5 : List (Nat × Nat) := [(61, 65), (61, 69), (61, 71), (61, 75), (61, 83), (61, 89), (61, 93), (61, 95), (61, 101), (61, 109)]
def batch6 : List (Nat × Nat) := [(61, 115), (61, 119), (61, 121), (61, 137), (61, 143), (61, 147), (61, 149), (61, 173), (62, 64), (62, 68)]
def batch7 : List (Nat × Nat) := [(62, 70), (62, 74), (62, 82), (62, 88), (62, 92), (62, 94), (62, 100), (62, 108), (62, 114), (62, 118)]
def batch8 : List (Nat × Nat) := [(62, 120), (62, 136), (62, 142), (62, 146), (62, 148), (62, 172), (63, 65), (63, 67), (63, 69), (63, 73)]
def batch9 : List (Nat × Nat) := [(63, 75), (63, 77), (63, 81), (63, 85), (63, 87), (63, 91), (63, 93), (63, 95), (63, 99), (63, 105)]
def batch10 : List (Nat × Nat) := [(63, 107), (63, 113), (63, 117), (63, 119), (63, 133), (63, 135), (63, 141), (63, 145), (63, 147), (63, 153)]
def batch11 : List (Nat × Nat) := [(63, 171), (64, 66), (64, 68), (64, 70), (64, 72), (64, 76), (64, 78), (64, 80), (64, 84), (64, 86)]
def batch12 : List (Nat × Nat) := [(64, 88), (64, 90), (64, 92), (64, 96), (64, 98), (64, 102), (64, 104), (64, 106), (64, 108), (64, 112)]
def batch13 : List (Nat × Nat) := [(64, 114), (64, 116), (64, 118), (64, 120), (64, 126), (64, 128), (64, 134), (64, 136), (64, 140), (64, 144)]
def batch14 : List (Nat × Nat) := [(64, 146), (64, 152), (64, 162), (64, 170), (65, 67), (65, 71), (65, 75), (65, 77), (65, 79), (65, 81)]
def batch15 : List (Nat × Nat) := [(65, 85), (65, 89), (65, 91), (65, 95), (65, 97), (65, 99), (65, 105), (65, 111), (65, 115), (65, 117)]
def batch16 : List (Nat × Nat) := [(65, 119), (65, 133), (65, 135), (65, 139), (65, 143), (65, 145), (65, 153), (65, 169), (65, 171), (65, 173)]
def batch17 : List (Nat × Nat) := [(66, 68), (66, 70), (66, 72), (66, 76), (66, 78), (66, 80), (66, 84), (66, 88), (66, 90), (66, 96)]
def batch18 : List (Nat × Nat) := [(66, 98), (66, 102), (66, 104), (66, 108), (66, 110), (66, 112), (66, 114), (66, 116), (66, 120), (66, 126)]
def batch19 : List (Nat × Nat) := [(66, 128), (66, 132), (66, 136), (66, 138), (66, 142), (66, 144), (66, 152), (66, 162), (66, 168), (66, 172)]
def batch20 : List (Nat × Nat) := [(67, 69), (67, 77), (67, 83), (67, 87), (67, 89), (67, 95), (67, 103), (67, 109), (67, 113), (67, 115)]
def batch21 : List (Nat × Nat) := [(67, 131), (67, 137), (67, 141), (67, 143), (67, 167), (67, 171), (67, 173), (68, 70), (68, 72), (68, 76)]
def batch22 : List (Nat × Nat) := [(68, 78), (68, 80), (68, 82), (68, 84), (68, 86), (68, 88), (68, 90), (68, 94), (68, 96), (68, 98)]
def batch23 : List (Nat × Nat) := [(68, 102), (68, 104), (68, 108), (68, 112), (68, 114), (68, 120), (68, 126), (68, 128), (68, 130), (68, 136)]
def batch24 : List (Nat × Nat) := [(68, 140), (68, 142), (68, 144), (68, 152), (68, 162), (68, 166), (68, 170), (68, 172), (69, 75), (69, 81)]
def batch25 : List (Nat × Nat) := [(69, 85), (69, 87), (69, 93), (69, 101), (69, 107), (69, 111), (69, 113), (69, 129), (69, 135), (69, 139)]
def batch26 : List (Nat × Nat) := [(69, 141), (69, 165), (69, 169), (69, 171), (70, 72), (70, 74), (70, 76), (70, 78), (70, 80), (70, 84)]
def batch27 : List (Nat × Nat) := [(70, 86), (70, 88), (70, 90), (70, 92), (70, 96), (70, 98), (70, 100), (70, 102), (70, 104), (70, 106)]
def batch28 : List (Nat × Nat) := [(70, 108), (70, 110), (70, 112), (70, 114), (70, 120), (70, 126), (70, 128), (70, 134), (70, 136), (70, 138)]
def batch29 : List (Nat × Nat) := [(70, 140), (70, 144), (70, 152), (70, 162), (70, 164), (70, 168), (70, 170), (71, 73), (71, 79), (71, 83)]
def batch30 : List (Nat × Nat) := [(71, 85), (71, 91), (71, 99), (71, 105), (71, 109), (71, 111), (71, 127), (71, 133), (71, 137), (71, 139)]
def batch31 : List (Nat × Nat) := [(71, 163), (71, 167), (71, 169)]

def pairList : List (Nat × Nat) := (batch0 ++ (batch1 ++ (batch2 ++ (batch3 ++ (batch4 ++ (batch5 ++ (batch6 ++ (batch7 ++ (batch8 ++ (batch9 ++ (batch10 ++ (batch11 ++ (batch12 ++ (batch13 ++ (batch14 ++ (batch15 ++ (batch16 ++ (batch17 ++ (batch18 ++ (batch19 ++ (batch20 ++ (batch21 ++ (batch22 ++ (batch23 ++ (batch24 ++ (batch25 ++ (batch26 ++ (batch27 ++ (batch28 ++ (batch29 ++ (batch30 ++ batch31)))))))))))))))))))))))))))))))

private def ordinary : Nat := 0x4000180005000320014401908144132107105948510f25174191b543a5535d8d33795793df35df5f7fffff
private def oddSteps : Nat := 0x80004000220014000808144022007104808510e24164181b443a1534c8d33695693df359e5f7fffff

private theorem inOrdinary {s : Nat} (w : Fits s) : ordinary.testBit s=true := by
  obtain ⟨n,d,_,hn,_,hd,rfl⟩ := w
  have h : (List.range 19).all (fun i => (List.range 20).all (fun z => ordinary.testBit (i*z)))=true := by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp h n (List.mem_range.mpr (by omega))) d (List.mem_range.mpr (by omega))

private theorem inOdd {s : Nat} (w : OddFits s) : oddSteps.testBit s=true := by
  obtain ⟨n,d,_,hn,odd,_,hd,rfl⟩ := w
  have h : (List.range 19).all (fun i => (i%2 != 1) || (List.range 20).all (fun z => oddSteps.testBit (i*z)))=true := by decide +kernel
  have t := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
  simp only [odd, bne_self_eq_false, Bool.false_or] at t
  exact List.all_eq_true.mp t d (List.mem_range.mpr (by omega))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
theorem onList {u v : Nat} (zone : 58<u ∧ u≤71 ∧ u+v≤240) (uv : u<v) (bv : v<174)
    (even : v=u+2*((v-u)/2)) (shape : OddFits (u+v) ∨ Fits (2*u) ∧ Fits (2*v)) : (u,v)∈pairList := by
  have valid : oddSteps.testBit (u+v)=true ∨ ordinary.testBit (2*u)=true ∧ ordinary.testBit (2*v)=true :=
    shape.elim (fun h => Or.inl (inOdd h)) (fun h => Or.inr ⟨inOrdinary h.1,inOrdinary h.2⟩)
  have table : (List.range 174).all (fun x => (List.range 174).all (fun y =>
      decide (((58<x ∧ x≤71 ∧ x+y≤240) ∧ x<y ∧ (y-x)%2=0 ∧
        (oddSteps.testBit (x+y)=true ∨ ordinary.testBit (2*x)=true ∧ ordinary.testBit (2*y)=true)) →
        (x,y)∈pairList)))=true := by decide +kernel
  have row := List.all_eq_true.mp table u (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row v (List.mem_range.mpr bv)) ⟨zone,uv,by omega,valid⟩



private def rowBlock : Nat → Nat
  | 0 => 0x1c96843b20ec73928e4827a852e0b402b101cd3824d891043120ba92a2884c1e3072d18384ef0f40192498d1444094f063a98de7332096b
  | 1 => 0x135a82698978445850413f04f8a3d20eea3b0ce853a0ce63388ce05380cde53720dc33708cc5329cc052f1cba72b1ca0727149072324090
  | 2 => 0x24288e9231888a21ac8271f387c61ea87a91e2874a1ca8689191860b18285ab122c44b0f383ca0c381ce063814e044811004380cb022004e
  | 3 => 0x3294c873214c64311cc25301cc042f90bca2e1cb852da0b652d14b272c24b052c10ae72a1ca842828a092814a0427a49e727289c7259c965
  | 4 => 0x4004fe13f14fa23e84f813d08f413c30f093c14ee13a94e863a08e813994e613908e02361cd82359cd633514d433508d273494d033394cc7
  | 5 => 0x21806e013004a00b9d027385c026f0db426c09aa268099c26589884601166459196244b8528147851a1460514143850c142850814189021
  | 6 => 0xeb838e0e3436a0d3834b0c202ec0b3828a0a2024e092822e083820807bc191063c18d05b816d05b014d053014a04b810a03480c9024808e
  | 7 => 0x17a85d0172c5c616b858e162058615a454e153452d14a8528143850d142850613ac4d013384cd13284ad12ac4aa124048e11b044d112440a
  | 8 => 0x1f247ab1e2c7841db076b1da074b1d1872b1ca070b1c287061c106d01b346a61a2c68a1a1c68619a8668199c64c192c64a18b062b17b45eb
  | 9 => 0x26a89a7269498a2624985261096a25a094624a0927249490b241490423a88e8239c8ca231c8c522ac88b221c886221086a21a084a211c7ca
  | 10 => 0x328cc8331a0c67310cc283090be72f94be32ea0ba42d9cb642ca4b282c90b072aa4aa82a94aa429a0a652928a49291ca462914a2828949cc
  | 11 => 0x3e08f653d88f613d14f223c84f0a3c1cf023c04eeb3b88ec53b04ea23988e413894e223804de23728dc63714da33688d853594d47339cce3
  | 12 => 0x5b196a6599962554914e553193a54d193084c153014b052a1490522148212014705126448510644050e2428906641850054008fe53f30fa5
  | 13 => 0x7389cc27285c827189c617109c227005bc26e89b826d89b226c11ae26b09aa36919a4268119a266199846609942648d90464098c65c19704
  | 14 => 0x5c015204c413004b4129043410b04200f203c00ea03a00cf02c80b0023408b01c006d014c052014404b011803200c002c00a9d827511d01
  | 15 => 0xca83290c4030d0c2c3090bb82e80b342ca0b182b00ab42aa0a4028d0a18252094424f092c20d083020b08181ee07a41cd072c190062c188
  | 16 => 0x122048711ac46a11a4468111842d10ac42910a040e10183ee0fa83cf0eb43ac0e3c38c0e2c38a0e203860db436b0d283460cb832d0cb032b
  | 17 => 0x18a060d180c60217b05e617305a9169c5a61624587161056e15a054a151c50c142050713b84ed13a04e7132c4c612b84ac12a048d1228489
  | 18 => 0x1e987871d9c7661d307491d1c7451c9c7071bb06eb1ba86e91b946cf1b2c6c71b0c6ac1aa46a81a3868c1a1066d19ac6631934647191462d
  | 19 => 0x24248ec23ac8e623908af22a08a422148692194864211484220b082a20a4828202480620108021fac7ea1fa07e71f307cb1f147c21eb07a8
  | 20 => 0x2b2cac92b18ac52b0caa72a30a6a2990a6328a8a272890a06280c9e827909a926989a4268c98e26309862590949251c92b24a8929249090e
  | 21 => 0x3418ce83328ca83230c8a3224c8631a8c45308cc0c2fa0be62f18bc32e28b892e18b842e0cb6a2da4b662d38b2a2c8cb0a2c18ae82b94ae4
  | 22 => 0x3ca0eec3b98eca3aa8e893a1ce673998e4c391ce273898e243884e0c3818de937a0de1371cdc136a0da73684d8c35a4d643528d283488d0a
  | 23 => 0x561956455195455399464511540a50193ca4f193854d952e54b1528649851e7471d1c645a1107411d042409d02240290073f9cfe23cb0f2a
  | 24 => 0x690da2267899a4668d983652192263918c3628d843609182360197e45f197c35d917635d217235c217035ba16e45aa16a35a2168557915a4
  | 25 => 0x7e0de427809dc27589d617489d047305ca27219c84720dc817105c26708dc217011be26f85bc66f11bc16e85b816d8db446c19b036b11a84
  | 26 => 0x6b0184060c17205c416a054414f052c132044410c03c40ee03b00cd03280c602bc0ab02a808c01bc06b01a0063013c04800c402d00ac028
  | 27 => 0xc1c3030bb42eb0b302b20abc2a80a9c2910a3c28409c026e09b02680924246090c23008b022a08a021108401ed07ac1e7078c1b106bc1ad
  | 28 => 0x113042a109c424108c40d102c40710083ec0fa03e70f343cb0f1c3c30eac3a70e983870e103820dc036f0da43680d9834d0d303490d10328
  | 29 => 0x168c58c162c58215b056b15a85671598549150c52c14a4526142c50914084e6138c4cc13144a9129048f1210483120846e11b44671198464
  | 30 => 0x1ba06e61b906e21b246c21ab46aa1a9c68d1a206851a086661994649190863018a4626189060f182060417a05ca171c5c216a85a816945a4
  | 31 => 0x220486c219c84e212c84320b882620888071f947e41e9c7a51e8878f1e387891e207851e0c7691d8874e1d087251c8c7091c207051c086ed
  | 32 => 0x288c9eb27989e327849ce27249c327089c126a09a12604963258494e253094b250c926243090223948e323388cb23088ae22a48a22224882
  | 33 => 0x30a8c0a2fb0bea2f30bc92e8cb632d30b4a2d24b432c98b0e2c30b032ba8ae92b8cace2b30aca2ab8aaa2a98aa329b0a692998a4e2910a43
  | 34 => 0x3828e0737a8de43730daa36a4da4362cd8a3604d6a35a0d623530d4b3524d483518d2b34a8d2433a4ce63390ccc3308ca63290c4a3118c2c
  | 35 => 0x44a110a43a90e943a10e7431d0a942a10a6419d04c41190284018fe93fa0fe63da0f4c3d28f493d1cf273ba0ee73b24ea839a8e6838a8e28
  | 36 => 0x52a148852194675199428509942550213c54ea13a64e293884da13674d993254b992ca4aa12a64a2924648a120747a11e646a11a7459914a
  | 37 => 0x62918886219866619184661158035f997e35f117a65e917a35e0d7445d0d7265c916e75b116c35a956a4598d5e6579558555a552954254e4
  | 38 => 0x768dd817591d437505ce37311c647111c247019be46e91b846d91b616d05b246c85ae16a91a8668199e36711946651194364198e363898a6
  | 39 => 0x43c10704180e9039c0d102c40ae02b00a8029808401b006600cc02f009e142840e082810a0027f8dfc27e09f427c8dec2798de62780ddc4
  | 40 => 0xbc82f00ba82e90b9c2e60b2c2c70ab82a60a9024708ac229089820a0824207081020207a81e807981e407241b006a816b05181280498123
  | 41 => 0x1494524148851013884cf13244c713104a21214465111042e103040910103ef0fa43c40f083af0ea43a80e243640d8c3420cc032f0c18304
  | 42 => 0x1db87241c4070e1c306ee1b386c41ac06a51a906a21a4066e19a4664198864418145e717945e417385c917145ad15b4565153c5451510542
  | 43 => 0x2884a0127b89ec272c9832608944250894124b8923240c8e223348c4228c88e220c8662188844210482b2090823200c7e21f107a41e34782
  | 44 => 0x3598d413484d013388ccb32a8c623124c263034c0b2fa4bce2f2cbc22ea8b822d04b2c2b10ac22ab0aa12a38a8d2a0ca8129b8a6d2908a2b
  | 45 => 0x4c192e94b2528749a122a489920947a51874619109429d08241a90684128fac3ea8f8c3da8ecc3aa4ea43a30e6c3990e2b38a4e093698d6c
  | 46 => 0x640d8e563118c2620d848611182660217c75e957665d196e65b956c5599d60856a55a6549d52654154e9529542950153a74d1d3294c85309
  | 47 => 0x8b8e1638409f047c09e447805de47789dc17619ca46d95b436b91ac56b0da666991a2568919e667959e467199c3659996565919266491908
  | 48 => 0x90823108141f107c01d107301c707181c2061816805981490520144050810904100ef03b40eb03980e4031408f01c406a0190044010a343
  | 49 => 0x118844210bc426104040f10143b00e903900e143650d883270c943240c883020b942e40b482cf0b242c20a4828c0a1427209b42640920244
  | 50 => 0x18405f017bc5ee17a45e217345c416c05af1688590163c58515c0564158853014ac521144450514104e113444c313084af12984a51218470
  | 51 => 0x248892124048ee23308c323048a1223486e2184825208480e203080520047e91f847cd1f0c7a31db47641cb87261c886ef193862e1894623
  | 52 => 0x2eb8bab2e30b6c2d84b4d2d2cb2e2cacb212c2caee2bb4acd2b04aa22a2ca6b2984a4128a4a0b27889cd27109ae26b49ac263496d258892c
  | 53 => 0x3ca4ea73a2ce8a39ace4b3834e0b37b4deb372cd8935acd613434d0c3408cec33a8cc932b4cac32a4c82318cc4c3108c293024c033008bcd
  | 54 => 0x4fa13aa4da53284b1d2a74a212674915229489d225472d1ca47251aa462916944a9129442d0c9431908a42250693fb0fea3f1cfa83e1cf2b
  | 55 => 0x6615963651592863a18e763998a562897e85f9d7865d957295c257055b1d6a95a2566959156095819568559d4e853294c552914695125424
  | 56 => 0x7c85ee17b11ec37a85e827991e617905e227885e047689da17519d247399ce47319ca5710dc036f99b866c99b016b99ac66a15a636911a26
  | 57 => 0x208067011c0260096622930a48290864028f863a38e8a3828c8a2c28a0a242880a1c28612182858a14484120e2830a0848011f847d85f22
  | 58 => 0xd1c3450c982f10b882c40aac283099c2320890212083c1cf07101ab06a01a606881870614182059c147049c124041410203200c3029c089
  | 59 => 0x18bc62718885e1173c5c31704531148c50f13944e412c04a711c446f113c44510c4430109442210203e60f943e40f883c60f043a30d8434f
  | 60 => 0x2b84aab2834a0c28089ed268896f24b48e1223c863213482d203c7ef1fb87ed1eb87a11d847441d0c7411cbc70d1c0c6c51ab868119c066f
  | 61 => 0x39a4e2c36b4dac360cd2d34a4d23342cccd330cc4b30acc222fb8beb2f04ba22e84b8e2e34b8b2e04b6e2dacb622d08b222c08b012bacae2
  | 62 => 0x559546551293e94f9d3874c292e84aad28549ad26a4929249482d1eb479518b462514b449d0cb422d06c40b0fc93f08f893c2cee93b2ceab
  | 63 => 0x6b95ae36b1daa66a0da45680d9c76699987649d8a8629d885619d8285f957c85f157885e157685d1d7455b25668591d628589d6075621587
  | 64 => 0x818604481060227f91fe27f15fa27d11f017b89ea27a05e247799de57785dc3760dd667595d457499d23728dc637119c056f8dba66d99b46
  | 65 => 0x2542918e4428f0a3c18e063428c863028b8a2c18a862818912223888a20487921c4868a16482920a2
  | _ => 0

private def wordAt (idx : Nat) : Nat := (rowBlock (idx/32) >>> (14*(idx%32)))%16384

private def readCode (data pos : Nat) : Nat × Nat :=
  let w := (data >>> pos)%65536
  if w < 45568 then
    if w < 32256 then
      if w < 16384 then
        (wordAt (0 + ((w >>> 11) - 0)),pos-5)
      else
        if w < 29696 then
          (wordAt (8 + ((w >>> 10) - 16)),pos-6)
        else
          (wordAt (21 + ((w >>> 9) - 58)),pos-7)
    else
      if w < 33536 then
        (wordAt (26 + ((w >>> 8) - 126)),pos-8)
      else
        if w < 37632 then
          (wordAt (31 + ((w >>> 7) - 262)),pos-9)
        else
          (wordAt (63 + ((w >>> 6) - 588)),pos-10)
  else
    if w < 63560 then
      if w < 54016 then
        (wordAt (187 + ((w >>> 5) - 1424)),pos-11)
      else
        if w < 60112 then
          (wordAt (451 + ((w >>> 4) - 3376)),pos-12)
        else
          (wordAt (832 + ((w >>> 3) - 7514)),pos-13)
    else
      if w < 64656 then
        (wordAt (1263 + ((w >>> 2) - 15890)),pos-14)
      else
        if w < 65284 then
          (wordAt (1537 + ((w >>> 1) - 32328)),pos-15)
        else
          (wordAt (1851 + ((w >>> 0) - 65284)),pos-16)

def good (j u v depth pos data : Nat) : Bool :=
  let rs := [(v-u)/2,j,174]
  let b := seed j u v ||| forcedMask j u v
  rs.any (fun x => b.testBit x) ||
    (Green19OuterFast.replay (readCode data) (extra u v) (allowed u v) depth pos rs b).isSome

theorem replayCase {j u v : Nat} (depth pos data : Nat) (ok : good j u v depth pos data=true) : PrivateChecked j u v := by
  unfold good at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with bad | tree
  · obtain ⟨x,hx,bit⟩ := List.any_eq_true.mp bad
    exact fun _ _ _ _ hr hb => hb x bit (hr x hx)
  · exact Green19OuterFast.replay_sound _ _ _ _ tree

def Both (z : Nat × Nat) : Prop := PrivateChecked 1 z.1 z.2 ∧ PrivateChecked 2 z.1 z.2

def Group (xs : List (Nat × Nat)) : Prop := ∀ z∈xs, Both z

theorem consGroup {x : Nat × Nat} {xs : List (Nat × Nat)} (hx : Both x) (tail : Group xs) : Group (x::xs) := by
  intro z hz
  rcases List.mem_cons.mp hz with e | h
  · exact e.symm ▸ hx
  · exact tail z h

theorem joinGroup {xs ys : List (Nat × Nat)} (a : Group xs) (b : Group ys) : Group (xs++ys) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (a z) (b z)



set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v61 : Both (59,61) :=
  ⟨replayCase 8 827 0xfd0fc9993df3dae727e98d73acd77bdb7c99a83c99c98fb22be7a2e4cd707b5db1e872742e45ce5067bb9d3033ef2837a1fe597a2e85fd2be87612388ffd34e77dc98f76a0e5d9183726418af9429d829f020b16cc1b31c9906981efa1d87dae15ad77304c1ee60000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v67 : Both (59,67) :=
  ⟨replayCase 8 1060 0x68fc6bcbfb1646397ebe0beb85b2aa0ba22d06e71142bd5c7c5f4e94b95e45b087caf502e76157678b84f532e7aa942f1a8ab0b90e86be1fab86ec58b82a3b5f010aafb843bd585ca522e7f8a8eb04eba47aa0e7e35e17def3c3f6fca2cce523d02ffcac8c7521f119f18c93494625b60e4c5a711582b088c4b8301288a9d26ba8874ae020000 (by decide +kernel),
   replayCase 7 1492 0x7804d1ed20e9d5db898a2622b03f60b6ef5bcad946ec506a750b92c6b7887f591482c2057dcda5f622e8e5e28cb373b1b6574db782b0836ecbc8025c455f0d561868f7cf6340d9dde583e1089b652b7b8e7144d72e1011cabc9d88aa5abd700494d2fbe622b0b2e53b64584aa681630bffbee105764e7afbf84729626af7faf3e5bfe3451aeb26984884a8b800be103826e76b165af10375bb646ce0a157cb0517f1a5392b71d88c37cdaa31fb4fd86a15b1377908ecbadedc6170000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v71 : Both (59,71) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v73 : Both (59,73) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 454 0x72fb06a831479213e238516a93f399ce736634cfcb47fae87c6477da9077c6e7a374517129bd05a43cc86d3ff326f17fcc1bd825addf51c50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v77 : Both (59,77) :=
  ⟨replayCase 4 49 0x1c5fe87c9fedb0000 (by decide +kernel),
   replayCase 8 217 0x1c5fe87175d8bedb7de87e8a170ff5efd49f5e7b0787f93feefce060000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v85 : Both (59,85) :=
  ⟨replayCase 7 244 0x7a7c8bedaf775d8e24e24b7031148731899c89c495cf3b9c1860a749868a70000 (by decide +kernel),
   replayCase 7 322 0x4c545ff3e70e47fbbfbce42b27febe6395764fdd3f99cf8859024f18333dc5de6dd548d597717e670000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v91 : Both (59,91) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 499 0x7d6426df65c3ff276cfc3eeeec36edb237e72fa832e7b09b11df6609168a6d83b6dbb607d3e3638c8efb4536de361f40742beb69ae1c7f24137cda7c06dbe0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v95 : Both (59,95) :=
  ⟨replayCase 8 1306 0xa230770436efdd46f6276f7e81df9307d8811a58937e7dcdddad410a5ec4da7eed6a1709e88083cf42c8bb518bc793d4fb68793e383cbb2cf27983974754a42f9ade86be98344688c8a27a6b8f6ef16fb0717ce6ef0bf19645e8bc602c2ff26c7173563c278bc57a85a5327cc03f736d6608933c1e21cb62f60d9e36f20c7c9ff3c745fee6ec1ed6760dddc2af8d2de0a129d83fdcdfb9b0bcc1bcb300ebe13df5b5d40000 (by decide +kernel),
   replayCase 7 670 0xdd2b51510110b9b784f46edc8445e13f5287d4aa2df540577852f09ae93c11962ae51884d98a2abfd894f06af6c456c5545652bbcf143697742a24f5aa99e1348332a5c269eb52edf751b0a8dd44bb63c55e080000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v97 : Both (59,97) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 752 0x28cd58645264511ce7c073c0807200c765109f150459fdf0f5986f9e6450810d773bc76058d3c0189ad8e20796f84a3ce0f04c9f57f7e78a4f7f3a8fdf9d8cc421261d3ed11d604f67bc8755e2f3ded2aeec8acf643f11819519ac278e290000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v103 : Both (59,103) :=
  ⟨replayCase 8 602 0xa3179e8db9cf8f89475cf9658f9e20df3c6d61ccc25cb5f74a4386842ed3491dbf5ffde83b9d8ae60535060dbdfb9d06d31c3fb9cf8471e25566063b07e7a614161f7beda70fb9c37b5f3d0000 (by decide +kernel),
   replayCase 7 742 0xe61072abefba44c8afea706eee7773e85dfd0897b4c54d72e2a172514a11670f50ee37dd2b0bc48631134f719416e3a78aedbfa7b3868af59f6015227c95b90dbefbb6fc942d8e14c4f6bb09bec1e35c5b20dc28462bef68c29f2deb30000 (by decide +kernel)⟩

theorem group0 : Group batch0 := by
  unfold batch0
  apply consGroup c59v61
  apply consGroup c59v67
  apply consGroup c59v71
  apply consGroup c59v73
  apply consGroup c59v77
  apply consGroup c59v85
  apply consGroup c59v91
  apply consGroup c59v95
  apply consGroup c59v97
  apply consGroup c59v103
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v111 : Both (59,111) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 250 0x37c3ed013780fc7bc649fabdb6f7f7ed06c0731086c9124e2f926c175d92dac0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v117 : Both (59,117) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 738 0x1f00eccd036d74d93bc3ed3b7f4a6001f7434fcef3c7bbd3f20fd2bfd0fa6738690e0f6f6df10ff23c43b20dddece1de76dbfe4657baf63dfafe4f7e407cffbd2264a5a746db054c47eea7b9ba53e50a742560a56cff4a1ca42b0db670000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v121 : Both (59,121) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 623 0x8789342ed6617b8fbf277dc5ebfb119458fe19bbd067c76fd485f526ef3e3ed6376c7ba836fa04fd145b8ef77bb68c6db60c00f8f303185ee3837e5b6fa2cfff86f3b35bbda66f0a0b8e5df9dac0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v123 : Both (59,123) :=
  ⟨replayCase 7 1034 0x147c7920ff9f0bf9f144c2b817c3bb5a7c5efba245e325e0cc3924fd9106f6b38832c3b1c92ec3b926694bdca218f17bee892bd61db4c7004c8ed8c8a471c618b700d1bee56921bb20b2ebec4ac3d2b5240519c9efb125525c464973c278a5c134d02b7920dadf2280724f09be61ebbd21d16e769c4c3b68a32bd6312c1bb2cc3400000 (by decide +kernel),
   replayCase 7 639 0x3601c2992fcd257c7256cc42942dc4d255f1edbbe00b385b88516ec7acf93215373e13bdac7c2a23d3cfb93f38522f4b3c3d8529e9ea444485665ccc03e0367493eef0bd7ddbd2beef08df15f0d462640000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v139 : Both (59,139) :=
  ⟨replayCase 8 2249 0xa08c76467588cb3f5410f87ff5961fbf5eed980ffd3076ef69f93a64e4eda37dd83d6edacb77add890587f794c60312dfbc396b5300e7adbde18960d86e60ec96a9dea7d6d3c61860106ce4f40f7d327a8287983526ddf271c182a0cf5f5bb7d7c3da31c6aeb5e37d64354e647778defb9af1bdc147f60b582addde3f9dfdd106adb6a3ff4af53477db59add501f0c50e76b80043c48d4700e6247afa73ec18f2977b2f56d1e0a1d6522381f760dafb6b5b9ac0a3c491c21b395bb10fd05ec103b00eae3cc0039c0763e951de3993b990619fd6d7abc27b58b472a9e53e4ef5b78cc7ee67ad7db582b2e348fb9a387c108e058e749c73ab781660d6149519d3c706bcc07d85f7bba2c5a83f12deada3bd43e0018d81dea159a0000 (by decide +kernel),
   replayCase 7 908 0x3e50ef58537a4e6c542c06c4c074b7a5efb34ec8927c63290a2099605f74a8dfd57e225768106e14da8f853c7fab3e83544c8b2389f661db99228caca617cc3edab926fe67e5eb92b13c7dbd3bb696d61ccf52dac923e7c73e42c842fb688b4a2444966ed82d2a329545f6d29f6d25bd260000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v145 : Both (59,145) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 348 0xee77f0c7c7c55f44ec962aed5b7fa97d820467576205a0f3d806dbdfe18316edbafde8edb7adefefc507d960000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v149 : Both (59,149) :=
  ⟨replayCase 9 1152 0xfd2af6d89f4fbe2de4bfa3b4ceb83ffa37c2bb93307a6739699f6137bed8fec6ee6287abad8f03ea0d5de99efb699f7dbe2cf6cf90fd33d74f4ca87f4cf6134cd4532ee72155da80a1cd74aaed7ed4041716998ad8a8f4eef66350b397cc3dbb7470ef7e72f08aeabade2ad65aba9b31e9976089bdab967bb30787982b65db3c29805d847bc97d8496ce46b92fb09e430000 (by decide +kernel),
   replayCase 8 1023 0x7e956d4c542ee99a88e4717aa0440bddf8333ee5dfadfd675efb0af7b99dccda8ee67847e59d40ee1dd45392be55fe55c1e23837e943f4c698590526e3e903d229fb07b24a3dc55bcdfca8f4737e129bbabb377f233e1607f2731ccf0f371dbff39d41178b84703d5c5f38f5b37eb7ead8bc173bb604f7ebe3ac3bbf42f8ea6b0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c59v151 : Both (59,151) :=
  ⟨replayCase 8 1152 0xd921bd0e87509d1385f67cd8a51c2faa7e7a7ca3840e8f0b324a33b7a60a7d1222ba1f82df782ca1227f5732c146b908f4175acabd7cc7eee45aec9a09a84beaf7f7131d28f77385adba2373a2ad4192dce72fafb2027910c2f541f873b6c5fd8c1830e7f481ddfee2788c8a8574984d759a777d1776d764c048d8f0a75d1944e4408069255f7ee2ec9f64d2e9e911920000 (by decide +kernel),
   replayCase 8 947 0x6c90c3e94e4cab5160c4c2cc0bd282077500c76cdd2ac198ff30fac18f4a36fbf3ffe7fdcdef0be7876c2d8b6f130a6474448454970104932bfeb7588dca87e6d03e787f9a5e09b41bce1df96c4659d7e9413159fd12d9009880bb1b78de0636a2b0eb954edfb077f55d45dfd36a2ab670af2fcf27e040000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v64 : Both (60,64) :=
  ⟨replayCase 8 816 0x31108f27eca9a53afe538f2134a1025ac76d9394f6dad42742bc42af4d0b7c481819e9394e8578042731c1aff50aaa6a6dd311efc1c6a7ecfe8721e7a280b2538102ed2c0a607679ea53912b77d58fc88e0792503b3cb4ac88b39a716dec4e7392aaaed07efb0000 (by decide +kernel),
   replayCase 9 2489 0x1024423c9fb2a694ebf95a3c816b06c08279e2c256d5023c85e40748dc9418a6ebf0684b337450cf7ac4db1267dcdb79e7862f2678153718ee120ab0352c2a3819eddbaedfb65507dbfb5c5fe9bcf3d1cd8c7f278a3d2adae17951463de7fa325feb95b3564be54bfd3dbbe1f424ba44c44088656b7d91fcf04cf9b6c5ad71cda82f25176d842553576da5cac4d91d5047ddf2bf2bb673ca67911e45843eb5b8604cf3d4f93d4f93d59cf2a69e08b6ba8529ee07299538fce67c0a79ceb5fe96a0aefc8be8bc0a68fdc3e113ce191c0f104cc3d64e97b4b3998525dd83526ed5d089f2a3603fb78fef5c1bfa435924b28eec4e7a1395cbac8df9d93914ee5e5714f49f2a2be6b4f3b1f32f58b19c1c864f3b49670425557eecc0bea8a153ad64a6cf644d3409ea8367b4edf2169489e7bcac4e49b676f900000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v66 : Both (60,66) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 1313 0x111490792e91248a4a52411794f2d75998529ec7647d2acab042cf12583951b9a562c5d93c617b53475173c732a085c6828f23cc11eb8d07423ec730415dfe76533c7751df32c7a47cc0592e33836d5a725635d208cc0a90b16d85c425a5af734767b34f67b1e190ea062d25634814b5709860557e5ca41e2758da4c7dd34c30f0a87bc733d8b8fac5d44ccf62e8e8fa9487bc7fc9fa63f7c5214563e8ff86b3ee67c7850000 (by decide +kernel)⟩

theorem group1 : Group batch1 := by
  unfold batch1
  apply consGroup c59v111
  apply consGroup c59v117
  apply consGroup c59v121
  apply consGroup c59v123
  apply consGroup c59v139
  apply consGroup c59v145
  apply consGroup c59v149
  apply consGroup c59v151
  apply consGroup c60v64
  apply consGroup c60v66
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v68 : Both (60,68) :=
  ⟨replayCase 8 959 0x344439e3a18fa9e7253d6cd85243728a1c31728af188bf23108aa8508a8128ab0792cc86590f23563d96d9a4c5c8c983c9f5894238fd439591d7cc57ab3b7e3c608fdff58078063fb35f5f7495a40e17ac62644113f6063fa681268b3e673e6a610636a869c474105f0b58ffc4ab77dade2da7ecf0acf8900000 (by decide +kernel),
   replayCase 8 559 0x48f1197b1dbec2080134d0cf604c4ae3bee5111cadcf087ca0dee1ca283c432c1f64cedcf4af3c4a2c72ad5f659597ba1be4e0562a8cac26aee7ca20ef4979e1553dbbb27070000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v70 : Both (60,70) :=
  ⟨replayCase 9 850 0x4e34187c5e271760cc469a698879ccc0d00fe32d07367e26151c8bc45c50e350c13352e22161518614377dfadecc0eece38be248dc6f9f83989ae6ca6e93f67b43bc0d23c3cd35fa4cc01f29c8421bbf616eca8f29dd32e530a3b9e171a8b82f0b51e71def2921dff2610000 (by decide +kernel),
   replayCase 8 903 0x120f34a94f6768f3ce70b039c2dd20082458164af6fe76eef3192a7b47b371ecf1c702eb8f4c23d31b9ac0ba61812982295558fe9ba0ac01d236076d3e3b47c71db4623dc477f3a1c5d31f14b11ee8774282402683fc60f2c08f594cacf2c5328f031ed05601ba5a7652c5b150329d53230000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v72 : Both (60,72) :=
  ⟨replayCase 10 3155 0xfd93ed233ba7a37c33946ac4628a3b8a482291c9044277fbdbb27d77778167f50d79be230282a00dbe94068b8a778b4fcca01ea98227717483b8a69fbdbf1b3d14bd09bb8a08139d6da7f4495ecffae459dd3522b7c8514aab1c0a77a27824d1b51dbe7d554511e19f227ded3ba94f6a6f0ca975cbd752d373bfb4b8efa0fb85d600289f0b1a7f8a4ff20cadcfddaa8a53de834f76725df6375dd18f9afd9ab1b6e636d11adbdf6a6f046ac7fa1993be381786416dd4eb2296dfaef14cf9b65d77d47bf40c53ead347a9ee19e61045277d088f78ae1e84bcd14e3be3b01a6fe1a462b15a138d4ceeaa7714c0f15523ddaa9a31c64c463fc3469a3261a3f152e5a8a27c3389e4fac0c9c7c1142e51d35ba404cc99918402aa315dd55145333d89cfc2e578dc5637144fa5f7651df5e19b73b894a748031c5c2c4fcfd148a0939a05cb9610bb8b2c80d37a3c351b347a3f218f6c4279e36e26fc7142705e9b3bc71e9c8f6d76273509c6a9e848fc7361bc692947809f91253bf77c782e73e35c71d7a7714c68ee6dc05e040000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v76 : Both (60,76) :=
  ⟨replayCase 6 508 0x688ef9179174723fe190e3d0b1e8f43885451147842f280a9ea6e93a7a938f166f157f65453129655db11e4df57efb557915139e983f22b1997acc89d195a8f0000 (by decide +kernel),
   replayCase 6 242 0x88d4599634c47988f1ebf1545514ad5147944114e569f9592cad1e5789d80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v78 : Both (60,78) :=
  ⟨replayCase 10 4049 0x440d1eafc517acf3adb588a7a9f15f7481e45c38711d479b2cac7f0ca3110d816a6c0014515ad8428f666fbdbdc468ba668bbe749866c9b2d15a2f6484127881dea88df3353c029a2aea2a509a47ec9347a2e00162a107fdac44c2164b43d99c67dc77608722d14b7aaea71981a478cfa0cb3c83dd3a2e980bad3682ad5a6a98e332b41ec3faf7d7bd98bd5d28e9a4f917a3d0e33ecc3bf7ebd117b1ce6a3b5232c945172bd88ffc344741b55e0a2f172bd46c46b488a2f172bdf6c6a3e7ab45da203911cb4d45642eaaaebef68bac1f24391e822cd8d67a76e607a845fb3da969ec79cf7489c82e331678957dd5efde2ae2a71cbfcd7d7ae479ccf5d18288c7bb64e38e5cb167888c2a439e1a76e681af1a8fb55e4d923b65c55b7f110768b033ebeb9e281a0681a1dd39665a703eca1665463d0ea96e95510e46d142fab3917556df891421da025394fd948f22e66476c026e9088f47dfbe1c37555f5791b9b21c2a6e1d177c9bbaa9de2674fbecce33d07a8ff0af581c0882188d5593d16bb8eeac9fd7766a8c7110f50f50853d97a300f5ab44edc08a53d078bc20ec36a3a22702e71505c7af9dfc57f24f813b1544e62f3cfe4fc71e83ec2513423e2883c66e0b67bf30b9caed63877f12588e3414c28fc734223dc77bbf7448a79b1bdf1c67f6deadea3f19f19bb2844271a7ad04250b4e3a285c71ad470000 (by decide +kernel),
   replayCase 9 1351 0x4925ea19485e83b9b079c1047328112e8efb310e33ecc7bf60e9f382622c7f51ca9c8d18292c14953bdbff189e838fe7d4e4a8c953af2c4d231f0222e704e4b9eb51ed1768b3dff1f4c17f93bcfa8e0b00b56229c793cf72f719e7b94538fee1ca3d579ec58db44c2b3d746276aa55453473e82475e679d039eb44e898f12884ed44156cf2c0df3bb3b87997dd44f6616af46882e5ee33e33d47ee46d2f93fb8e9c7ddd3128e7903a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v80 : Both (60,80) :=
  ⟨replayCase 8 575 0x6f08b3c5929dc57d6c91101c5e23be58b4d74983551bb16ba82b4209d50c6e69bef49c8612722267cc95da95702d92d5c8bce6350d1c37e5e56cd9bbe9a6bee9e94bcdb266988840000 (by decide +kernel),
   replayCase 8 313 0x124e09e7b6d0b251ef3103a3a7ab4a99323b7ab8dab9d2d2fc5fbd9696d2da5d80b9aaaa4abe620000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v84 : Both (60,84) :=
  ⟨replayCase 9 639 0x219dc651a2307c015615e832b4145a07466acf5f5555a0df6284a1ebeaa1523ed6a36b009a2942d35a33567b30d142544be07122d3450f61f47bafbff950616b3daa8b55a7dffac0d2bd7deb1b4894210000 (by decide +kernel),
   replayCase 6 207 0x5e748d852ad85a3ac06f570a255028ac0d028aac5442bf8c6770000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v88 : Both (60,88) :=
  ⟨replayCase 8 1521 0x63911a7adcdb98fe760e2376ed1aa981943c1ca29c3b8c54778114f27e600918aa837295422f1f5488963ca050464bac5551f0e66e39e87ba44859108b9efd5f5609e163ce68232554b1f8b968c2bb55d623beb39c7f3779548806ca86e18436158b2a58bad48a85d5e455bf51f3df654218f9ee287c2d70d0dd8c1c146fd290f95943abaf92b5fa95bdfc785d6939f48691beb63fc0b4b7bf8f7d4f616963f152b55715230beebeaf6e57bf9444a347372bb907ad3c2d7e91fe1e8c7e730000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v90 : Both (60,90) :=
  ⟨replayCase 10 3498 0x9c42d4e1ca9f5a87d629fdff6a03cb68c7f767e17c3214f40d316a11cc800bd63a1fa335642d3c6ab46946a989714e8763a704a44314f2dbbe98d1ed34efdf76902f1a6a3fa8c8ee0a8d58fac1dc8b490677ca806a9845acfb06009a6b3c8a20a4f2d09177ca806a40245adb6cf79f79fba735658762d19b08269861da89d309b5cb755c1ad23be5b4c4d03c19effb48069314ac2684a09dfa0f96d36ba1d8e8c638858ecc28d09ec7bf3d54f0f8f6cbb82f1e7c90e9c8f09471a138d291ef1b5e9cf1e3c71c726f8f5042a532575e9c523f4a53ae34f63d413106d47eb0761da0496f6d3788fe23035413428aecbb5a8e071a8f358d6391569e81c69aa762a2c95545dd164a07ba7fcf76794035b1620302a3e22d359e055e03f16147f9da26262aba9e2355c62d175030a382888a3d55a9c328b5ef3888980359e2bc92d799f2bcea070329fd000dae9ea7aa173ecac285edb48a2d06858abca320da0fe246a6fc711fe07089e6384eefc3f3cd05ff24214bf41606e21daf9170e8a0d6c414662d768e7dd8eb8a9d3b5e5dfdc8cf3228348be3c749d55f02dc8c650b8b861f715a60ce397d84e393d19d8b8866f73d06e28e391e0000 (by decide +kernel),
   replayCase 10 2827 0x1035163962984786d4e214edf5688cc30edf363887a72a2d1d1fc72a4e1ab38e635a89510ba711a7b43654ca94f47ed447fa366197aecf10e7b129e3c4e3c8fe7563dfa9c7e51d44ed647c5695163b59f2f824b1f8f31cf1f2fa79e138331f400b4f13d97613cf39e39d915240046f176cee1ba00bb9428f014d978f033c6841467a1e7bd97cf7d0fd71154ea678efe094cf608f47d89073c67892c7e4aa319e3a7059e24aa6a26d9edc5a1778976cf3d6b5268a698aacb176cd8ea0d97ed9fc771ec75d3106d07258fc7fb3c9c7f41851b81428af3cf49d0b29bcc202d07e83b45ca80fa013bbe08348a0c9fcbfb6d28fd002ee32322b39ad42bbf22a4fafd229145ba375abb91f03d5b00b6d9112722d48916d223dd27429fa1785eee8378651db6d3cc45be7fa0fe24d5b1297fefff468379651db6d5ba29177d90768da5b380530b01df97b0783693ab8662b4cb11fe21e21bc52889d8a6995f00b1457a0e8f0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v94 : Both (60,94) :=
  ⟨replayCase 6 373 0xd10289555431e45001b1e8c3581823353e1e19523d2190b8e0f5544fb9918381d62b8f7e01fc8112274eb8826e3840000 (by decide +kernel),
   replayCase 5 109 0x40a342eb12a1aff844c84791e110000 (by decide +kernel)⟩

theorem group2 : Group batch2 := by
  unfold batch2
  apply consGroup c60v68
  apply consGroup c60v70
  apply consGroup c60v72
  apply consGroup c60v76
  apply consGroup c60v78
  apply consGroup c60v80
  apply consGroup c60v84
  apply consGroup c60v88
  apply consGroup c60v90
  apply consGroup c60v94
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v96 : Both (60,96) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v98 : Both (60,98) :=
  ⟨replayCase 8 1919 0x70a08a33046f8231b4141c220e657768fe559d74d75082d3453c47c08ec6f31985c7616a77219dd0ed799ddd0ee28d04ad0da408815da8776e219e31da36d5033b1e45e257143353a95c10f950c58e345688529eb20e3368c5d58a150606d23e83708d3b9d62f4f1c6d3c25801b03be260b8ee1fd6671db4d6576b65c2ee87682425a5465eb4b17439f86129478a766b66b560e471dbb0b98674485cdbf1887ca850b85c76d10a53a1a08a171f0c88682a14c52bcc6bd56effd6e1e169db450b517437b03fbdc2740a1dec36ac0c3da977daa087a40ca7ff7b43889e79c4910250a4d9dd038edc244679909c71724f260000 (by decide +kernel),
   replayCase 6 414 0x819c2781c7c5381453705e5819f678d44cf7604bcf34017479a9e9790473df0a4bd6067bbe80455e14e14d93d93949e5801d0010000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v102 : Both (60,102) :=
  ⟨replayCase 10 1520 0x220c589159a138f028d35cad98521ff11c5f713acd1f0746800ea3e178f28787b08703741940d70315a0fbf7f41b5c8a50293051fd38d743f037af7818b3463ae5b02972781b818a9b53cc6a5369a470ca6d3529faf5ad57e06418723d07a536562e06a3d9ebb84071a51a5284f8f584106381ba71070a50190300ae38a39f4f38a47ba34d4797f91512d00c870374e3868f4840a423e0aa7ff374e28d5cae0e374e70319ac46981ccfae01cfa7be15e064f48a8e01c694e064c0e01c6940000 (by decide +kernel),
   replayCase 10 1199 0x10256d84381ba71e5629ced66584ca060b2e4d2dd3dc0c8309b6de78d039ebb849e78cf77f1b75a063d659bf6fb0820c703205376b4dd386abe3f57f46813a24a650d1e374e74e1aaf8fa91f780b170921c0dd38d994abf1550868ff4c6128f487a368a3707edde2a355e052fa296283a738193f7f6f31ba340d801d1a6f857818d57c7e5a4c0d823f9f7818d57c7c0f1307ede8fe7d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v104 : Both (60,104) :=
  ⟨replayCase 8 1722 0xc88908fdb9e78e0976993eff2f7ab858820c7c9f9069be9ba71fd342145a6f1f1ab6a4a7a62a73888c4784c0f19b134d3129babf57285b617e89e5cb94c0a142f0dc28aab1739362560f9725c15369f85aa8fad4716f2e317298f41dca15be458b7c8b11c092f31650986d63842748e8bdcabf59df56fcb8e43a3f20fd6a444b7ea3f50ef915c28d03922dbb1bb14111c29138f211f8f68e548988b1eb58e6db142110e1c987c53f023f355f13861e21f7a953891eb496e542d53c2ee51fa7ce3d168c7e3e2f0d89d8af05ca7a2da4f127c005b9554dca0000 (by decide +kernel),
   replayCase 11 586 0x89e848feb8963e58f9581559a111f882cca0a969d10e3ca8b28fbd747e74d37f14a1a1342211e9d8334a15420239ac07583e7b62c0c8e1afc37035c7086b8a3ba57eb3a7a8cd91cb1e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v108 : Both (60,108) :=
  ⟨replayCase 9 3199 0x2a3633f456684f5c359411f0231faab6bec4f83fe479f8a04e94047a2bfe179fb16d1808a96220cfd8b6940454b8600c67ef81f58268a1fa4c42c5b1eb133f022ef8a9c6f17f077084793513b537b01f3647938fe78046f6add78af675188c6f6fa3c24681c5b1bd35a52231f9be93dc4e01463d1fb87656109e7cdf5bc33bef96821b88a6ed1f716524e3d71a3c37114fdd517a968185786d38f5b38f30c39ac171a231b8bbac3fb8972e3c98d8720f1e6a508b830c35278222571aa50ad455adc4a05c63ac006aaa4dd606d9dfdb5c02e9c4fe07346b80354dc10be060e0e7354cb8a5ad9d8d97bcb17a1da72508f3907939d478127279e1a9425005548c6f711116d776477cb6fad4c5d18f487f68ee223d78c62d47bfb2349c9c883072377e4e145e73b87417b86d603e6b50b6a5ec44139ccb2118f81188bc7dc130e02e5a91fcf18d3a8048c7919cf4b47818191523d7d62e5e0e8fa9f4e01a181cc31862aad9d2b51746549f3c009b8d23786d9dc669469c680a15a700a345e0e52d1283281ec7dc4e220733e580e4a8e23d890000 (by decide +kernel),
   replayCase 10 786 0x15026a682a4544d16d3473c15bd5c9e06df49a2dd112717fb2678cf0c5115c41e7889a38d809c9d9e2c590a205051e89c9c0956ccf4b78354ff15ed9c9c04ec5cf08dcb9b91176f76f146278dbcede4dc9e7889a8c75031ff8368740c7e3f9ee786d80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v110 : Both (60,110) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v112 : Both (60,112) :=
  ⟨replayCase 8 1719 0x189362013c3caa942847fbc6194ffa416c7792f8e75fe31f4d6da65d060f072bc7fbc6575ab56cf3dbc76256fd94581ec042cdca71fb176d2fdc21e69142fdc7de5da2ca782ed75b3db4be329e0bdb4625389bbd0529fc05085c9f1f425593d5194569395ff616b159bdf7b379ee4f2faf4b1fb36385926c410772ab813fa0d5e57173e46ffe725f26b110e411157082ae8a8454a3607893be038fea7c3c451b18c88afc0457ecb1ac0b1fb4b1f0b9ae50e563e32d8cf4f15d72c17fe64372fbca63d4f561ea8dddf1f1264576ab87280a7e577356c10f0000 (by decide +kernel),
   replayCase 8 1346 0x868f5b3b0de4ab6c07f66068ab3762f6b0016e8abc5e1ff78e7c196742d75a4686b00286fbe76e8ee7c92aaac7f3b6ec033defbf8a2d2de28f6fbd0c2dbbf79efbe7be918f585e556e59e9fb3943365ff0dfccd6bafe5859ee7d8f676dbbefe4b5ef3563f9ef512e347a55b098067b0aa7017b5a52b7456fbd94b37cf8539fcedbb1bee0dc3da6c0a81b9e2553de28f47cc761502bb6cdaa859bb16d758bef1dd806673ca67ccf1f0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v114 : Both (60,114) :=
  ⟨replayCase 9 2132 0xf1294ddfa0a2a54f2dcb72869b0848e775051e128884dd0fc259dc346be4661a0a8d0d0546f467497566ade77454f0d4c372811e8f02d919de77deccacf6743605ee5d89d4195941077fbf21c0595bbeb95b7b106a708f1a5eb506451b7d7afd352a6ae7604c68f47d1474d1c723ee47bbc6e4788d1421fb31dbc105c45073924d1f36ae26d09e351e17eb9f7efa58cedcaadc71efa58c273915ceebb9c926109a8f3d235382212a69a214d383c1e51693463f0b4d1f51a6891a8f15416780014dfe295f5ac524f8f5eb06cc8b3e6a8b85b22e1a61c033b02ab04c2f0b5bebc60153edb98440d638b703b4234f5ac73d2044f865a2e0b8fb56cec023572c2a27d1e5e878f87a18a2fbf530000 (by decide +kernel),
   replayCase 9 1979 0x78942f23c2b0e5500b6ef2c95e47842dc5b0d4d1266ea29ef45fa6aa24118f6ebb71fb511e29b1cda89c0d2a031847eb7856e2db37ceeb7760eb1f8b8dcf1dac20519f9e206799605c92f3c35e9a78f23fefdf4b1a0f482907f4b1a51a439260e67948724bcf825c9241fd359f11b868ce0d8a9e9c130c7c29967e9593decf81a71fd809460e8fe5e103522eff5cfb1240373dede295678a325291e9ecb206d414f76ba3c285230a51317438a5e9ef777be05c619ec51efdf0df989b51bae1b9ee3c6144e7af8eed915b2f6b31cd453b362a3fb580d54985e74ffe4eb174d5e521805e0a150acb2408b23a72e4ed72fefdcf8510a3ed9500000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v116 : Both (60,116) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v120 : Both (60,120) :=
  ⟨replayCase 7 157 0x7321f80201060694c5818d3657ee531ad4119980000 (by decide +kernel),
   replayCase 7 204 0xcc360271e9e23c81c4c1e3c86b1665fefa73272bdbe42ec8d80000 (by decide +kernel)⟩

theorem group3 : Group batch3 := by
  unfold batch3
  apply consGroup c60v96
  apply consGroup c60v98
  apply consGroup c60v102
  apply consGroup c60v104
  apply consGroup c60v108
  apply consGroup c60v110
  apply consGroup c60v112
  apply consGroup c60v114
  apply consGroup c60v116
  apply consGroup c60v120
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v122 : Both (60,122) :=
  ⟨replayCase 7 416 0x68264efb90d7d6faa2a9ef407c2ca26540334b8c16382723d9ad817ef7cd609951cd67500c319ae6a13cdfff13dc44dcb94a026a0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v126 : Both (60,126) :=
  ⟨replayCase 11 4435 0x1c858f1ae51b067461948f64dd0595b63511748ccc6328288666c194de4dc18e42f6351138e042e2aedc683448b7a2c9aa651eba1382a24a551cad8bfef1a30ca72d89c128e9c7d7d9e3828f2b9df4141bab36ebc15b63b62ec4114a9335e01221bb32aa2ed1b948a25752a3b93ec4285e222768dcbd7d287a33581df7ffc14c756530a3b0a9b69d2e151d7b3e6985d30a3c75337f7cb118b481fcc73495a618db1684a4b6251445a105ae576a70985e705285cc5b0baaa128a9df0572dbb68a5bad44c98d6ecf7f6eb6626bd4cee66e709994f53314c4cd98ac4468517859a8ffd6b8045333b69d8a7061868410c9e199a0c4cadd25b6220fcd6884dd19b746085ea22576ebab35f7a495eac632b7493bc2ea74b844a749782ba49576e74be8376e228b93310aecc150465119394b8506d8d307fbf6c6ffff7481910f96c543a8f741854371619d536f14118552863df4e5862e9777a245a3adcbe30b19a9f58794bfa09bfa0dac33e7660a97e2c4c198314b99b3db1aebbff62682d7d305f3e99ba320dd59b75e0adb13044a4d28c7be6bbff334cd620b2b1a938f49933470d615d1f5c677833bd5bed94cc68f49868f5fa952c4cef95b6c7b428f72c5958ca4cde00ed0ec6da4cadb6214442bb2461db8d2a886892cf3ca852b9e830a2e35c1be4070a576d05a2bb55874e16d594b11d84575f76ebab3fb195efb9c2f5a472b28895cc9a10b9d2446825104bd58f84e7e42e8ae6698f135f445e54bc8e29f90be704a1bf23e5b34f440000 (by decide +kernel),
   replayCase 10 3584 0x20670c8ef0a28fb6c4cd30d81965b545a45bc73512ac31f91ed8d44dedd8b6c75f581373dbca2a90fc8d59c33e7f72db6f53237ca66cf995051ff6c67c8fa391e7d2d3d4f41e3fb9e1791e77d2b7fdd4ddd6de96a7949f9dc7a9eddf8fccd91caeee6d44ee6917cdd34d811fb96f26183eec1be9c950e1632c89f094d186a4341183997064d3433cdbae8c0ce11edb4d604678e8ccadb6219c370dda33c6560ce12ba9b77a4580d14a6622dff2cfcf0aef9c3feba7351dab2b4f4df491eefbbe1de963eadc1845a2845a2af5bef90347cccaec6c1be2c55514ef33231ff2f6adc19bf7fead17dff0654e662e5c7f2b4ab480518f97dcfdada298a3bf8b31afbd2459ba2ddb434fadc79b77d3747bbd7dfec6f23cdb75bbac78ebc1e50cd395a3c8be2edda2a4f26987a4953b1d58c373ebc99a6e34cd333beacf890c5dd57d334cd7fe906cc5c0f334cd335154836734c3383cb154c253d68e2a9f37ff8cfe43cb9454cd1e9a4d3729988598aecba536927bb170929ad6a526f2b62ccdafbffe3a38dd3f79262e9fe7031546e6298a66bc8a545f90fc482dbe50bf91bca28c55051e13ca42fb14ec5a4347f954598aecd8b62cc3a6bfb3d42a9f9156c58f47980000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v128 : Both (60,128) :=
  ⟨replayCase 7 503 0x1881196f4c7f2b29f2d96a952fafeaa6133870caa9cac9a72b170cc7e3fde37084bea70e382389e81c771e415bc3b3b7d6cca01244584357b76252e872a9070000 (by decide +kernel),
   replayCase 7 519 0x53bb7a06320d031e424b25e8e31154256cc49edb2bdc631693dcf8fdae83cac629c92891352edd37dc626adddbf6efc41c3b7af76373e7b94c849584483fc41070000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v136 : Both (60,136) :=
  ⟨replayCase 8 2245 0x81adcdf14512a658c17da68da92dac1a934a9a6d32a947cdfecf088b1a52745330696f474cb27a6295e50dafb5858f29b5e445598a614d395d59955069b2898dcee0913b8832df20a8c23cb72bd698d11b568b1fc8a57f474ed796f2eb40833e74397a7ee217424c3bfe295ec598ef2caee0812f8140236a451e70e639b3300d1eece391e940813231fa0ac89a500c79345c70468f38754d1e54330e9b288e84f657b2bd9fc15aece747b86d362232bb16585fe80c0ab3f16f2de9693c468f38e10c7623db17654814ef2e84efa5a9b53cfc631940595553d2cc4bde8e0fb3cdeca4e3d7113734d88987bf72ba2ab11ff00a32bdb262b6b2d6dd50fb3dc574147851f62ce0adcc5f7100036568f26885cd3654c7623d6565c0000 (by decide +kernel),
   replayCase 8 848 0x543a3ae27ca49daa9a669423d72ec2d05349aa2dd7310456110cae24c3d1c22fd98534789314ec8a765acb0a95b9b7d144fb51a8b6173c52bc3000596b2c9f32dcd0a68e84d088d149d15454a5e55bcb1e118b98b471139890613b551ffa6a3e2a384d88d1f3b02cc51e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v138 : Both (60,138) :=
  ⟨replayCase 9 231 0x2a43da2fb6ddb8d14a1c2807bf6d830be04a1c4ee2f85ad17f28fe51060000 (by decide +kernel),
   replayCase 6 71 0x2a4fe681475a1bba470000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v144 : Both (60,144) :=
  ⟨replayCase 9 2803 0x1c6c77ff2b6560d29b4463018cadd2f62293f8400ebd75c0385a8d8f3b9ae943293f85df2b843b5e6cad62040a3c03b500ef8680a3b5020005e5896231d2f62758ec4ef23410bb501de41f791d8617e83ba6d143f98e5c2fa0fa5c6533c8f86261525031bb43626acc1bbc9de433b296d77ed077ab2ec3c2450f77ec3299d85d9ba5fbc81771ea368d33bed919dd61623b080c1080ce8d623b71a2f05edc6449fda70053528e14d695c2c400a47801b0cdd5b6a3c5636e80e2983e6f8f86e9c78ad479e29dfc35a8730b30d38c6dd6bbb91e723cec0fb7bbcd8e341db8317695cc6fd2bae6f9d38d1af5f672d428f7c1e68f15ce93bcdde473b3c5305437a6a8df8d7d352a385b29da5f519a3d4ac6bb42d47ae9ec0c7ae9ca1e9a35c4b29de4da5ee3fc1fa5f6ab6e9f7fbb39bf2e8bfb75cf8383fdb4bb54e47a3d665cee000c5a35a7908d772fe52ed9394c38d1a8db0fa575676e80fb65dcfe6ea479c0000 (by decide +kernel),
   replayCase 9 3094 0xe60cf75b4b8c3175ee9dbec8f86a3da254c34f2e947cb1fd236ba56fa0de6baeca47e56eeb3cc5961bc62860dd3bf995b23ced86af94b92a4e145792a5cd13de2b519a7e212e56b50f0b0a953ea1bae579dc9cad626d4d1dde25386f34f5107475d3b0ed46475032e36f254b9b91e86ff729ec660b6f3c48f1b8ff4b072394af23d91fe638f647ed0d89ab306ef27792863163c59ef5642f20dfa13ea9750aa183db5368978db791fadbd2e1a19be058447ac4287ea9a1a3c09b81ee76006c0ea6e2ed54dc6373c59697aca5b39ba5c062007d53b15384ec6da0086c33058dba6d8536e8361fd52ec17fc0a7d066ea46fea9ee3edd6fed2bd2a006f377ae113062a35d3305e748b6e8bffc174c161bac45d27b8b0a759a2c3e782d6fd44ea151fcd10a8f96fe5d32b71e9732395b853cb8161b7b531e95a3da3ae047ef586e05d3ea2ba7764bb8bd452e4f6e9b9c25c2dff771e953bad3f47f6ee5e79ddeb511f6dbeff5cb8fd6f95a3f2a3cda9a414da0a3b1e6f06b4749c7f682fb7516acdffbae10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v148 : Both (60,148) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v150 : Both (60,150) :=
  ⟨replayCase 7 290 0x2e011041039a3d3d380fc8945548bd6b15e57b84d47a7443bc64229ab6d6dc3579cd1ee190000 (by decide +kernel),
   replayCase 7 271 0x12e027a39e41fdb0aa9079f919fbe760f381ff945c0423c6410b813b1ac54ec536010000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v152 : Both (60,152) :=
  ⟨replayCase 8 1418 0x2d120e4444ecb1e7b7b8885c1c38d2024e377b2d86918f61cbeb1e688d21cfda69f2d154ba4355aa523c9b4700c89c7b45dec52943d02e61c690466cbd96a458cef647afaabe4cc3917b7233126c470cdcb4745e77715d5bba28f7d0977dc4535637c3ce194f2600f0620c07f26231f536d07648ad49ed211f52b1f94ee9592554db41823ff2b47e555216471073c98a6f9285bfe39676351303681c2b8335d255c3b9b1a9923e7c66654a236d011335920000 (by decide +kernel),
   replayCase 7 388 0x83aa12269995db4218ec2a0347a8a0a9707bf62e1ded2c9c13cf0040844000e5560814ee8b11f29c0662af372a81362510000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c60v162 : Both (60,162) :=
  ⟨replayCase 10 2032 0x230ab41b64116f1044278d56dcb72e1530863eab41b641128a6b075f6b64d5d054c5e0c48f93443c1579c38653e54fca2d0530d99eb15990a7a06b596828f81da0ea304ba8c5b3e1513f03abd45b74c38a23118dd5353c7a3772d87351a3d11bee8c794aff44de78bdcbb7fa098723e215fe463c2a9febd1162356e5aa0622d09c52e634e3985a351a931a72fbd95a51ea8f582fd7ad0a8160121fcf85fce8e502d781da14e6288daa03542c79a69d35e07680c081f9e36f9c993bb5f0cb82c52e5cc039b7f1a6bbd6e5e46bbde763b8fdcfcaddcfea2d04e051123b5e29e74d9560c5165e704e60ebed1f8889c60c22e5e2ceee5b571cdb6d22e0ab6dd80000 (by decide +kernel),
   replayCase 9 1242 0x814de2b6f95d0579134651956624ec59558ad1362b5295457a8b6e944d16d8e3fd235fb748b7a0ae322df67acb47f3c6a35e4623f9ee3f9e35113b5562c851030a0a5a53efa169c299e1beb8d929498122a4ef2f6a2b7a27b7a8cefa267714ef1e8ffd351acf11e3e56ea260c0cb3d7d789cae6970c1794331dc7ee7e56ee7f516820cc49d80ab06ad0a9a8553e9a94d360dcab5a96b3cbdb6c9bc0000 (by decide +kernel)⟩

theorem group4 : Group batch4 := by
  unfold batch4
  apply consGroup c60v122
  apply consGroup c60v126
  apply consGroup c60v128
  apply consGroup c60v136
  apply consGroup c60v138
  apply consGroup c60v144
  apply consGroup c60v148
  apply consGroup c60v150
  apply consGroup c60v152
  apply consGroup c60v162
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v65 : Both (61,65) :=
  ⟨replayCase 8 2108 0x1c7595c8314a6242e167a0090b65564ff720e8028b67abbb7b069d6cd59aab70f52d9ca722c211c3c22044c0c55955dd056c98174096af8974a14c6b892a87a06db087ed08d536328d8ae3f32d37af4319ca291083d285e7fd3fbe1bd6ea493697b56ee3a5d0b76f64b52b68a6b308e5e823c20a7adfa06c11efe61e874685ee763ae95c593b3451a2c0ecf8ed3f5c07971e2b6fd82ea3c24767f6c32e0ee80e80de196d9df48ebad42885d0bbc23e7329f398aa9bff3c84c48ca31911674b3506b902d3015c8fe7b3908c7d7a29a2c7ea32c64c726e51eb4d7a168a3dc91aae91bb32ce682232d9ebb4897248c9ae49ce5179b4f3c90f1a9ad70909092ce267b7c342902bd5e60000 (by decide +kernel),
   replayCase 10 14119 0xa33efe9986593d60724ec7ecb303331c1ec4fd60bd307a531b61aa445b07afdc1eebd13de7c95e89e0f7beba33c743312866286efcf1d119f449f7f77f5e1dd3d74c56b5b0eb53b1ed0f185653c56c31d6548d6deba3f07b13c109d76ad77aff4bd6d8686c522ec7c1fc04690e14e023acf78e8d213c20e6cb2f7d67de1d96b4c144596d95f69bda024f490b70137b427dd5cc1cdcb876991b4d76d395991771972e5be4a2fa6f78e805ed30bdb9cd3cd3cd3ff2f840d65b9a778ca6312a132dc36e84624ecca196f71d7f445ee8cf4f3333918de310a326f8f8d96d617a6e58ca615892c653dddf0c735d31483d3722790856e1eec936317106eeb3ec612eca697774a3629d28e9dfba98eee8f77594ec61d33fbb1be2011a98179204c94c622f1611f329b061714627c6dcebceb481bcf8cd20cd23374658eeeeeef3ab352b7e88317edcc594c163266515e988cf22423167251e90e8bfdc7fb8d8d616ff8df6326d9f42ab77fd64bd6a12b6d877032aee01d8a429098c3512c7627d846cb4ddb2de1cdd365832f99583e636e2dce316eeeb2f4e5ed6f3db78b10fe36dcbac62065ba41643bcede365d1bb61c592985b9b427dc0fdea69f4af7b199a60d888b833b186d29dbe599fa591c6ccd8c4e71ec66c3b2462ffb6de20c4139763345171650b29e4b5f06fa23b177ba71459dc0d87c25c89c8969dbf035ff6d9b198dae6cf4014c6098d48323c349079ae641235918dad66c19593ded865298fe9ffcc4ce94c1954763f060a63ee4694a039105c048f7551a0047f210c74832be2c830f278c48f5f3bcfb3dc89db0b35e9efc53b4164e0d08c59cce8b06acdd32caff58e328462cc64c3a55eb3636e15636f5d6d2790bc3164e10338feeac09a53ecb606c8f5f8640a0bc49bcb229e0791d8a8b83c5129e0a512e9b73f3a4a5728c7a287f3287bdc8bc95224bc48690625c40d86246950b29374f32ba36ae510856785486da7841beeea25e7589218db5e1b10878daa5f9439ad898e7d9e1bae07b2ec627c20c5e28b7efa0b11a153a26c5cf626f161a55593950eb36d8527bbfb74bdd3edb2d0893d837b1bd36f2457fcfcff89f8812084a5c268e0f497f86ca708bc3bc1e70f499b954fb8ec2edb7df94db39ce2605cf6c9ed1bdd969958e7b6c4d9509fa7ecc27396c1498ec5f3c9118b33f894fbce38891eb91be57f86ee131069a181f07ecb0f837f56b23c066f298d83239818c88dd5791d8c2720a9bc5d530f07f57a9ae5ec029fc5e9c82540f5798c34af30048c26dc81b658edf65b8ef861bcc3e23cc319f0675bf99d36fc28e99205db6936ddfad18de5b611e5e220db27ad9b0e616f490b929397aedb7735b4b30a6ee2dfeb8eb51fd4f76c5ea7ecea6ea7a748bade33738b0f27930a715fbfd88971734b18c8c6c454ef38b19122160f2520f17fcceb99e1bc606cc3a85bf9fc6fd7f10ee5077cc9ff9045f78d76116267dfcff24677cccbb3cc1be7fba213e32d3df8c7d7f98641bbb346bfddebc4cb06f9dfc5196eee999de3f0c3be71c45bc79843bb9bc758566c59e664198792b22f35f35e45d42c8967b222f9ffd7f9fc3ce310dd6f872dedadfc4b57de7370f13c93b159a77d03fa8d2b5b5c6c5501d0bd9fedf6226db61e1b93cd5b98787b227eaf9e0f77853c7b6ffc24599b32e5bc4f9132dcc8336a160361e510de0361e1beeae6e483d8ce6ec0031b63c3d3ea5ebf9928049d734d002350dedbf57660a03babee7e9b1e031ba6dee03c4fb2cce5b231aab22ef0f754fc40cd09e4f7a43e65308c5b77c63327986b6ccb80cef4fc635f3d1e45f3e111a86a260f4e603e71e4ae4a6322133febf375f37b2d80f7535f8c2aa2602f8b841fdddce3cb0d88440a013b6d9f01fda7a1fced19c58b79b7cf8a91b6301bde68f54fa238c7cf9cd25e69b90260b7c397b9798fba98abf9791656e9ec07c9eb27399b2399e2615d3fab447dcafab6c914ef64509df3df33a6be036ffa2da69e9284ffd936bd396985bc522b4d5a75c9b45e8b22b7a1d7871e44f74f3b69162ed30b3414f22159c40f9a323992d8dcd1cbdebf32c549e2e76db616cce660bcab768bd7c1369b67e3ad19a8bdacfc5586c42849f97a7a6cebb3f4e1ca833ba9cd256ded0980f65b01c7684d1b96eb1265bd1aae276301d7d1dd0fff67de13f105c230cc2c0fec01d09c41427f477a6f246cb7101f2f56d58e329e4de87c8f8c872fce064866e88f447aa45a77ff0331d01d0b16f53979a704ebf61e2cc930603aac5bb93c9b6924437a3e31af85ce28ee3c3b71e9aebe2358e5bdfced76bf67fbe1e88be1c941c1c8e61c13be70e47aa3d5787a7191754482680ae625f0f4bd5796fd3da231942399edc3780dee857bc407c8e61dc231f027a7d27a7c8be87e6bc8b91f9ae5fa70d86b92bd53401a60e717bd67f870ace03155a667227420f227a7bd4e2b90f73ff33f257225b80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v69 : Both (61,69) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 751 0x1fcf95912cd3d83733b1a8db9ca6b728a104c5dd79b23e7ddd6f20fd723de652b002de8f7944ac200c4df39a0bb7fc053436013e752b7d6a410facfdd2a363e7312fbc1e40eb50c4d9039a05ce62278bfc5f5f7d9c9635c6a5fbd17f3ebe0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v71 : Both (61,71) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 1084 0xf8d9465713dabb10ef371b5b1db7db7b7bcda7abb2d329bdd3c39942291afb6555155141f38aef3ba9ceb572df188fd00aede55dcebe80bb83db7b62a071ddbd4a0c2f211a9346cd667dc03745738cb37a443c43e2f1e2aa479831dd37dd41303993227b9f221cdec27b59488448d22b112f75e638d46bd84653457368871aa738d8dcdb99cc20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v75 : Both (61,75) :=
  ⟨replayCase 4 64 0xf36b1923930e3e4f0000 (by decide +kernel),
   replayCase 6 129 0x1e6df63f261f933a2ec99cea60d75cd260000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v83 : Both (61,83) :=
  ⟨replayCase 7 161 0xf47920fecd1ff0bf859f0c7ef7114f9398d6e7c20000 (by decide +kernel),
   replayCase 6 339 0x146638981e52a1bbd81f24983e49ef6707fcd0165833ef5d09f3edd41a9982ec126e5ab5bb097ae85b4820000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v89 : Both (61,89) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 713 0xa1ca6ad4bbfa635586649e56c94361bf5ab14df4cb631fd9d06ef614ac3b639afcadf6f36009ddb7299fd21cebbd8eb571994dbdfd6322491f240fd5a7dfdaf8ff670c6fb2257d1ac4f913d2156f33d586e6bc65e566f9cebe0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v93 : Both (61,93) :=
  ⟨replayCase 8 1212 0x25183d14a5640532d4dbd26a33582f59258cba9bef716c52f0f909745560c8e7f2bdd8a03e605d4d2db1fa83a99818ba8c552b238ab092e0504b2493428cc20ba52e64c635105ca3614c9d498ba9862031ebb19727d40cc230633749713279e77f1ef42b4bd1806a77152cd14e85f363a1578730c57682cbafb28d28bb3749db5fce97c0ed3e58ed32559996cb70965eeb896ba4fa8cde10000 (by decide +kernel),
   replayCase 7 895 0x3607de2f2f453a28bd36c7547544188bb0255ef42964184842f1478dcf4317d74b78bcab13c5ece352145928f10e9b168d76248ac9cf93844033190561ccfd50c29a23aa3ff77aa37775041a8205d4d74525f6377799f4a632c59089a00a6e630be83f43badccf1bf2413aa2444ac8e30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v95 : Both (61,95) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 1246 0x1430cf123cdc00f442cc966e8d50c3c899fc0994f451c07fc54ebcdc63d6225f9c6594d728c045f0608e43929bc1822d50163ab7e4a07b9e61e69e320a7210a614fcad48900110402c79d1459ba7d639d454df30263fba38c840e325fb421250cc5f8590020bfb9ffe008728b84ef76eedeeddd19ba2d9d602f389b2180607a0d87f5ff098cd830dad85fba01580cdfb8f8cb5b0262e0cd6ce582df80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v101 : Both (61,101) :=
  ⟨replayCase 8 1484 0x7a362f801a8838ac5c185b2801447cafa352da89275c350ae41ee424a1ed7aba95b51b51e5748f46737eb31c0edaecbbbc4f89d46b3935506cf79f1f357c359859487edb1ffbf439f0ceeddbeb35f8a0e0d9c813e73cdbce0d830c7d1794bc0b7fd85a6b3827c03479e7f45c3a6cb990d70f3e2a37c97c6ec794c51520fdb7e7c3bb506ed5029a2bf34df36b6a07d8ac0985bd915f3e63e37dbe51cd87ac38d5ae94716383fa05dd6365dada8708726721d5c3567f887fea3440000 (by decide +kernel),
   replayCase 8 1479 0x3d005b3b795490b456d3cb30b5a65b4f1674a733b7fe441542f06dbc51251b6e1194d4274fdb68d738848e82ebc85a34708f5ab637d06b5bcd1e9760f6b6f861effcb07fed564a5f98378dfc83a85e411f8df02418fd8be687d913d1121dc2e15ac51de2062cf447d47ce7c2be880dbc063c1b6dd21b8559538fbd6bcfbf69b7cd1f64795bad7e9bf36deff446441d20145b8d7f356fedd6fedd59bc0c06d66feddf6009b3f8dffeb0efb2af7569c77d6cec5baa726b7cdb600000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v109 : Both (61,109) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 340 0xc1bf6701b76c0b5aef7733bd7a31df86c62fb718c8836fe1c53ece1d83f5ca1e0cb3fa8606d3d3a6f661b0000 (by decide +kernel)⟩

theorem group5 : Group batch5 := by
  unfold batch5
  apply consGroup c61v65
  apply consGroup c61v69
  apply consGroup c61v71
  apply consGroup c61v75
  apply consGroup c61v83
  apply consGroup c61v89
  apply consGroup c61v93
  apply consGroup c61v95
  apply consGroup c61v101
  apply consGroup c61v109
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v115 : Both (61,115) :=
  ⟨replayCase 8 1057 0x2d0a503ef2d7f6df74036c8a975d3e75af9f17f97b84aefd57d797db98f4a08b11a2df605765f5b7aac0f74c75a4af54d3150bbb40d927c05373015f3e2d7654be75af9ee735d953fd217731df4cf45ee61a5bf9d65b7afacd7aadf6e6141fe0acff6d29364be75e4ec77d742ef47c5966be2ceb8037877854aaf731f68d8cd9aeb839100000 (by decide +kernel),
   replayCase 7 826 0x1b008c1b4cbe2ade3de648448d1b42e88c55db0cd1ce644b21d9f290de4a8462a332f9ef7e77f7b5fd767b8843df933a53aedeba17f2f51d13d75858cfbd740f1bdbd876f1a8a7aafcada51eee00a33b802f4478df99fccb08f55f995e91611378fba9faf7469160000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v119 : Both (61,119) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 766 0x3c3037de612e669c6dda8ddd4367f6cef87acd77b7852fb4635cd377bed1e0df30fda3acd6ef7f39e73fddcb35a16ef6046df0f01efee87e1b1694167fd49f538b7f06203e3b6d9eeefd1db21b203184beb5189b3fba7a526398df3ef5ab7ea70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v121 : Both (61,121) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2475 0x7ebd50d91cf8b0e700d8c79e00f000442eb9b6fbcc5cddf511ef703006f1baf3146b99f70827a700265ba706c1987cf9d7b9f88b7986661ed39faa32af803346d802ce81ea281b517257d89a31b7dbfa7ba96740ca8fb3fee652cc79f7225394e0eebb2eb79a90dfcdd41e3c39846e8ac42df905837359f782eedee12dbc08798aef5eefa3ddf8ac2de1e3b191e34ce3c11cef9be20dd46df63c61b330fa9c6df18cb516db1b2dc0860f729f1b83c7cb00d11dd9f923fd7cf7b87c1fba8f8fb756c44ce32c64b21f226dd3ad663005d7603a41967960795798147423be3985a95e2f7793c6d9bc839a0fcd77baf73eef38af75ee75f793617681e0e278f9e9db74d98e78d087689ef079b5ccdad2dfeaf14c0f58d4a61be6b39e182fe5be9b67f357fd78ed8be077290ee5622619fd51a80f7c85df90000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v137 : Both (61,137) :=
  ⟨replayCase 8 2050 0xa030c5afbb676fc8cb1ce2233df0e6fa3defc1aa031eb48d087ce6c887b67bd84e7110f138ebe60e63a8e20a3dd15f9a4c47167bae679f1ecd027db0e0676059f50091e56b85fca4d798c11199be6cbe4af81b42df047ef210abb12dea01aa019ef8f1aa871d7c95d8c28a68df858031f388d663e627b7cd2f963d40e02ae3ff297ce02cebb39fbe3fca612ec7ef763455adf2beb2eb8614bb17c2ec5a0ff02ec097f1daed749c31179f01ab53e24e017670a6d8614489fb31d9b037da9fb309503dbe1f39fce40eb0dc2641fec67ec555db2aa0313b2a3befc7f40b41f9a7456c3d5dd8a0738dd605f0d87ffd5ab8fb7dabfa92a56fa2a34270fdbc53e95d400000 (by decide +kernel),
   replayCase 9 2247 0x7f3539404a1a86ecbbd649d977ad838809cffcfe54db1aecb2a09505fc3bb60ec4aab468f6abe836654b5581b6eed5127d6ddd236ad104fbb5cc3e16e688fa8a7540cf6dd3955677de24ef3217993fa0ed578924e4d7673175a1302e7640bb299d73ae0e69eb42edff85209900bd66a1d96f670c62136ee7d657ea44d793ad5264b56ba25fa697540b31fea9db76eee7eb6bf92b993ef11c41f6adc6955b51b7bed5eb89f1e21436e0789134d3436a54b899a5440ccd0c524fb2bf5c53502daef09b769a09ede0992045b769f75943089711dfee82edda7b760f36953daeff3ffd57d7165467eadfd23d7105fc1738d9952345027f980e16f31d9b979b479702f5b0cda6289e936ecaf9428942a0565b28125d97ac2e638a570000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v143 : Both (61,143) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 270 0x3babf68be189df38f9b5eeb60deb672fda23bf05f4ddded73d4cf4de1e7ac3676ce50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v147 : Both (61,147) :=
  ⟨replayCase 8 500 0xfd3106d7f008a32bee587c3e581e5c1be07398f64bf8bf4cff17e5800bb2dcb0052cd01f11f59a63f6472c3ed7fe5807f172be3bee4638b838ac3eff49db10000 (by decide +kernel),
   replayCase 7 568 0xfd303830bcacde2a836886ed3bed7fd6c833638376c3b600ff4c3977718c6a3501eabf08e8c272c0be69f87fc31ad69835ffe1f837e507bd6bf0c795b99c6fb627ad7d6bd11d650000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v149 : Both (61,149) :=
  ⟨replayCase 8 1076 0xd981befd0fc05f6f685fd0f7e2ea5b1bf1062e85ba9a20b6c6fcefe29d8d7bbe9a75fa1eaeec6e998547a78d34acc031384879a1ac70b4fec4b6c7c83c093472c77e2eebdc65347fe05097e48d4cf1592162bb3ce1372b898c4dc1777e76137c62ab3ebe1afc47bd4dcea7318f981a36fe73c9f7f0ed6a15f0e04abb4ceae7d4265c7bf0b7f500000 (by decide +kernel),
   replayCase 8 1254 0x366069198a21678a31eb5fa89ebdfb24b5af7720db23d0bf14a8dbefa3fc30deeefd1e6ba9de6f1affc89bea2ddd1a5ac2f7c07b23e0ee0417d45b85e0ef4dec8fa23b24661ec69679a84f76df584c4ad3c075a7ed45bc23cfbf7bfb5796185fc281557f213bef9fed4e0416eb1302bd63f7afd44c4cef770327ddd13df216e77a23b2591799d86264cb476e35e0b9bb303ddb7f05f90a725976f7766e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c61v173 : Both (61,173) :=
  ⟨replayCase 9 1243 0x7e6b7ae8b346be6a05f398e6872f9b8a23bf85b5bdf8535014370768d9a1c51a297503f257e50b77fa86ddec3a8a6a1a9852f9fe4ada8fd0da8115b7785350746e8dd43ce63d41f9cf39cc037c3f9b6eee8dd40f3e7ce7a7445aeef069da1be1d7ddec2e9d147061ddd1ff87f068df57ddf8d417dfa72c9f9b58f6e31ff3dff40e24c501df8d0ba755f5add3af36ff975655f61e1d5ba7530644e8b0000 (by decide +kernel),
   replayCase 1 15 0x7e6b0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v64 : Both (62,64) :=
  ⟨replayCase 10 3880 0x11ccbd345ac205e17bb05654297f992cb53ebb31c5d666475e26cb39b2e05e8799b1781a7da812fa2e069a5d3b332b4c2eca940fd9a9fa2d737a2d95eba2a7eec940be8b5fb4a9aee32bf9ac0b81c343095b979d566996a2065d839c84212bf94ef4208689590947dba7815ceb54bed4249c4d588122b0e7538d7875a1cb9c8cb24657326e32e7a2fa61c6ac264df2a32c3458c166178e351aa7f4e4cb38d26565879bc0079c09ac86786841b977adccfa2de02a70495679f3f19c87b8b4081a6a71201ae5db339f1c961acbee10af0aee09e2c55cf8265c5ddcb93820d108badcc230317d1d784316e7c1d4e7e5f24b64d5897c1ff6048169e40aeb34e19e4697baac56b2ed30c40a70302f087e9f3b0464044ce9917ece2ca9e1dd4b0c8124149a05eff0d365955966ba815e4d7874fa94ed1205755a5ce622a0275fc80cae3c5acdfe6a069a5d3b332b6bbbc63dc103e8b06aafa2d793494634d2e82ece165dc81a7fbf74fb34fe5e8d560d53fc12e6a7d955a9f0163158563cbacd3fe6b72311c725078d01d9eaecd9c134fb8667974c45faddf3f7ae1501d869a68055e06df534bd3526829a5346731580f35de04ac4413dad95ae740fa2d664076894d10a070040730c358d2bdabb156799d53d099ef3da74d487434de765c5ed439665671c4bc3600000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v68 : Both (62,68) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group6 : Group batch6 := by
  unfold batch6
  apply consGroup c61v115
  apply consGroup c61v119
  apply consGroup c61v121
  apply consGroup c61v137
  apply consGroup c61v143
  apply consGroup c61v147
  apply consGroup c61v149
  apply consGroup c61v173
  apply consGroup c62v64
  apply consGroup c62v68
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v70 : Both (62,70) :=
  ⟨replayCase 8 644 0x6becf92bf8bb7f86d4b7507fb2a50b741b164bb028d8b5ec96c392da9943ecfb0becaf9d9059e2986ff46081fced40085507b13bc07bdb13ed4b161a1da4b1431bf4c2027687cec147e76ced9d98a82bf0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v74 : Both (62,74) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v82 : Both (62,82) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v88 : Both (62,88) :=
  ⟨replayCase 4 105 0xe1da5fcb0721844099a21575950000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v92 : Both (62,92) :=
  ⟨replayCase 7 342 0x246b3db408cb4cb2e0051965a5c515f2c31bfcbb4c32ba225cc4b096411ef7f9608b22bb89b582cd3e5f40000 (by decide +kernel),
   replayCase 7 259 0x19159740204c2042a6cf08ae9ae14ff1e65742d32a4433c41010644aa3c2b9e130000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v94 : Both (62,94) :=
  ⟨replayCase 8 101 0xd2f9d7ecf9616535aec34fecf0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v100 : Both (62,100) :=
  ⟨replayCase 6 543 0x2e16a9abd04238768ef1c10ea0a83f721d3b158dff47bb0d4b0130bf026a19fc78ffc7a964dc739895f517a8930d357a0dcc5805e3240d347a31a4ebae0af706bbb8d19c0000 (by decide +kernel),
   replayCase 7 119 0x494f5be78663dfded4c03aee4a7910000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v108 : Both (62,108) :=
  ⟨replayCase 1 13 0x1e850000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v114 : Both (62,114) :=
  ⟨replayCase 6 183 0x2685cd5cccae1581ae582fd58cac4cf650fab1c0a2e1d80000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v118 : Both (62,118) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group7 : Group batch7 := by
  unfold batch7
  apply consGroup c62v70
  apply consGroup c62v74
  apply consGroup c62v82
  apply consGroup c62v88
  apply consGroup c62v92
  apply consGroup c62v94
  apply consGroup c62v100
  apply consGroup c62v108
  apply consGroup c62v114
  apply consGroup c62v118
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v120 : Both (62,120) :=
  ⟨replayCase 7 808 0xfa457553af64e939931d9d26e226322cacc95a55164f309d6bcecdbeb020bbb050ac8fd1b61587dd8b7d2e2e99ce8b863ac6bce9f0d341648a57aca6ca26d2243b32e73557a635a9679a951554530990aec9abd0a6cac2cfc10aac9c6e399edc0a69a247100000 (by decide +kernel),
   replayCase 7 221 0x608174d7b7d6a195945c0baa8a90a4574d9cf09cb8458973c845ca10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v136 : Both (62,136) :=
  ⟨replayCase 7 923 0x2ee00e0388e809120509611528b9d705a77a01378b53534f3c2c239030b68e03cc6e6d9b119adcf15ae03795074140cca61b9e135dc3f808da3d96b639cbd1eb73c2ef6c89545aefa34ac173298899bed85936550cb0d380bd0d4a0a38d5e570d9e08e04a29ad397939d77f8c2209a680287b420000 (by decide +kernel),
   replayCase 8 784 0xaeb2acca8cb39e01b908a19d33c7ffee744f9959604ca2bdb04d9673c27f66a6cddb5d94d34d7fcb1e3c61be65e38ce8cfb114c11ec475db3e655208bb77ff377357ce8ca979f3a5fc635176c15420b71a7b754ede9f62188873810da8abde502e20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v142 : Both (62,142) :=
  ⟨replayCase 6 63 0x7763ecf71a65359a0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v146 : Both (62,146) :=
  ⟨replayCase 8 284 0x6b7fff4dafeec43f4df5285cf727d23eacfc7d0fa4434c528bb8821eec665f94dda1eec0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v148 : Both (62,148) :=
  ⟨replayCase 6 209 0x17182bac4419bb8d7e7d2925b21ccb7911a9dbed822e4d4e21ca60000 (by decide +kernel),
   replayCase 6 99 0x5c632c19d91588cae9925c4560000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c62v172 : Both (62,172) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 1 15 0x7e6e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v65 : Both (63,65) :=
  ⟨replayCase 10 21354 0x272b54b62b9f2a986025d84a5aab09db866028fa8414de6677da6a87862a85a5a051f492399a1bace46a96c4d5ae26e94d28bb338a4cb4ce6680cbdadbaf444497f9a499ac88d172e772c14af3ba29c9975a03305ff4643e2b8855231fcb7b93b190052aa3b6954e7286ab3e3b182133a2f4ad5ceb71ba5378a03e279d2b9a48756f924b0ba5a959f3bdf35d468694077bc754e14a3e7580fa85dce9b37ceeeeae96a95ea6ca439762147c06dc56b0038627f59cf9f49a3575fe8501799c65016671c06261db749deb46609b66bad272fd173a6c974a769d2c4dfb3ba517a56ea4e8544b415cc640ca5dcb640359996965ab102d01eaabfde9ca57747d396bca06579be6f1e51e18c04ce18c045f551295f1fbb062bd3eae69bd15c2589b9dea7bed53ccfab10dae72778565ae77fb1b56382eeb52cbb5eaa56d135eaa680b52c5665a2cb5e9ce1867f9d33c1c4a5a01647482c0a56bb5b6c715d36b5b48851faabfa47e3b806a1c55f82caba45591e03e03025afa0856f54356804f7f966595d65dd0e009915a26f8e519c77c6a8aedddf9e72d6b80f2c9e3678df51fb64fe0b03245e714cba55754af2006bf532443ce566863a03530fe3b3a7b60cce251c07525b18040e45d0fa6f862e6a69ee859d9c61101983b4d6c25464bf46d0eba65d78650787fc3e01624e2bdebb95a3e75c4dc105b718999849d22ae83339401e72e18657846f8c014f894f0d5a3bd4d19ce4d34d7b1c092d36a649b495cc40b1d9e637919af1fb38d1a881d2cdbf89dd286929699f5af84aebe46a5bc7e9af31f53012674d53065056a3676a3726962b47ed1fbb679a2e7203278ec756a8fb119bf4ac763bd7d68e09d1722c5acf63b5fd96bf4d57287e9ae18da1d2bdab9c963d55b67b891bda1cd47cdf7badc5ee4329551544e48353a4eb9bda8eb2d008d0328324046c65c96359342fbce51b1d67162e4b80f33169da77c2b00548716d111d68b0192a110d8869b42337f99955d0efec026ab401ae5ee96d5c034944ae8b512a167ab6b364040778e9256746973b51b5909b4054b5f40d1c720c247aa4790753372769cfb923aa222b46edde1477ac354c75922e8436b0a8cbf4394e97336e568f8058a722eb2cb407fa88ee846f5fe8bace809ae3652e5cce5743af700d16de8e3be06656a8c7971d90ad3577364a373cb51b5d3dd1dd1809cb15b232b30120df580a5a96648ec9541e03355b6b8c780df13c07f9b5b5b9c9dade93cd57d6921e8c1c5bc1f366ecb355524d101318d91cc69db05c09977e20e03800767350cacd660068ad84e93fe62586a11c8466fae4036799a0272646c968743258d00400f9eb1317441201507d2711675699d7a656b7ecf673350e1bb3d3ac5a20080052daab89819bf46701d5d5ccab72bf6052c8407d49011687493e1ebea7a07aeac9f137334e4cea6400e635998b200aa8789b495bfeb0ac038194fcbe5fd9dd4878d96219aa0320e41b43d3d9aa6bed0a4c91680cd44b98baa5a2d624f389a1073cceb6f10daba96c5dd41d914a411b8dc6c85656dadcfeca59be36976462316a5a019beab46e02e6458945e178dd3754472724287c9712a5a1b5448156a411ca5a2d1bfc3fa7a231bc83b93b88f213b66d4423379b36c2d64109b6a36bf2fb4524c6aa51d8de6a8446cb9a8b35c76379ab7ae379aab9b21392b27d9ebe76408c9491ddeb4a969ae9b784e3e9aedc5c7afacf672afb7e2d3d9ece59c81102d8364359abedf12bb882d35bb80dc180fc2350d62940f346e7206f5ec11e87802fec59c99ba85e956508dd0f85f52018519395ae7dbb9f0f54771f6cf2e79bb2e6e4aed52cd35d919ae6beb3c47abaab3d9c808db3971967eb4038d46e3a375119bf942aa88d535deb08dac7aed3a8f896e355238dd2ba8c8d05005dd02e9de3d2b2b8fcdd53c033756cd59ae7d96b9eae850ed1603063933e1499fe5ecf4e46cb94663b3f31e7a57f0549aae2a0c197511c31c828c039b331b80499b3f51c025d6869580b795458dd7ba072ea254d2406e329e40a8dc896698067ff1d9cd32d272d32d6ccd95b2b7dd98eeb196ad888ea32b284034569065942a38eb858b6312faf9dd77769973519c80c8100569a931d96383c62c97724b545a98ee52ae318a2380bab1188a3907a16ead0ae69ad1eaa7c7d7f9c6bf04aa31a4763719c698d0b5c95a6aa3ae4b5c634afa037e335231cfadbba4ef84b80f664bee5c8caf83eaef37405d6ae25de9eae5a8e65dcbb56c0552580aa1c8e249f05e69d49dc9802a30147ee4b3754a9d71b44923e6ed1f5cee4ec3fb9767ab89762dadab96de3943b48d02bb55c8d55d7c6901504a28339a974574d9cd49d954d7e934951e1818e030c3ba055ff28e12aa2a3808e6d58ddd5ad404f916e94e82bfd8f57464237740b3c318f6812e31457808e22c98f9a9aaa966a36d4da480ccfa3733e9077da94c0b26b0d2ad51ac95695f24c0641fceed565e66acab49c793fb475952d5ac5926aa3d7c07e1775320f5715d1990704b55cc36968ed93a8f6cad6f05b5e5702b0d85e1955ab694b429a770119bf1752155945a746a392d4e9ecbabab28cfb67c17beb0181e746b896eb2501b6b0159729f9ba3b54db8aca38d76df7452a8facd3a40729a56bf29250aae6b2b78d431c3c321b1b392aa3a2b591c0b8164cc0bbebe9c8e59b07ea75a6adf57089395db9f37765d63e6dd1b2b6384a031c271b4681025aa1e9c80d2b6472ecdbb63aa09ee88018626a492da9a05caa9ccdbbf7006272080754c866d1e34a1cb809645a3d559b4b609f1ba279bce75905eb301715b5bf0896eb5fb5e18bdcba9d79d1503538af31a00ace6b9c9a98e5d5e755e75d2b27cd6bc32a5b2e01827ce2c9d07d62bad47fc3d3e69b838634de741d1f47d732af056da6d0dc49747def6901800efc0e84f80cc00f875a9c6e215dc3274cdf9becbcf9b2975ae2569f1fe95281786550edaa3f278fafd737e54975ad6ab99f2a7164f9c15b180a8fe2a97727d921dcc9766386cc7c145cc00ab64259d2be93ebe690f03b53adcc753aebc49ed3b2ff04ae41c14d4c73cdc2eb9c9f278e796a1ad69b5dafd7c5a9dacdf5cab3c82a89e6190dca350cf327f9b9dce5aaaeffcae8fb1ac498eaeb12ffbbebfcabfafafa436a89c5507ca754f72ec66b8b2ed16b3ad371a79ac1c44f31ce36da8b580e89ba079d0f32e6a8ed73b923c835ce264968651608610e9009551d123bd0a35c1ba39052fb0c7438ec19c8b75287e414663bff976a99b5659c560f291dc3ee54e76369dc2d1bff2d5cc861715e30a2f99a21d4f0b2ae8aea9e168effe9507f3fe1a224be17374ae4f04261a898c9c25786720f99b99a9a9c41fb56374d220db2ac4d5cf33027135fb32e52ce23053a51c77f82625868069c76415cce265cb015cd500aa3a1240d0eb380ed1dad86f406bfebfcebd09ff7b392eaefaa35db5096baf88e8c04e9a9959f9980d7d69ff3ad234d02699e60219f5a59755299c7af009c6cbd1fd2bbffbff38ae39256ba6c0eed815760fc14775347b5f10c22eb6a94c5c31ddbd366ba661401d375af64662c0faf8bc056aefccd70b03b4aae077a6a89b904a32c70c3ac53ab297015754e07336a5b4a91fb8072bac56e7ce8ecbccc5da5fc36c9c057701c31c24d7627fabd9345d7618fdc7491740bbf0074ced1ff0d80c0b5dda35f861172e2ea3a301f826ba27bb091dc3192017821cda5b48e5dc0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v67 : Both (63,67) :=
  ⟨replayCase 7 1484 0x1f17c92a8d3176536418c025a97d434beec36bfdd467c6c1585fa164803054c2eec3200b20e80ead726c8bdb8153b3593d18ccda48cf2286ad553ae67c5026661d18e45508ec24776f0b395c24fb25c90faec7798a1589c8a4ab75cf91795d15b28d89cae1c7751a6146eaf8da72219593ec81b93720dd8759ff92081c5fc9b391cc13851803860231adb5702aee5780773e404f81aba333e5bc8003baba32a4867280057009cab8b78faa929e7cd60e4d800cf901c919cfe8a0000 (by decide +kernel),
   replayCase 8 3287 0x367a1aad591e4d00793d66513266a4406cb4b98804d44595f922413ed0dddc77a539231503bb98a806e29a182b246d745b1b736f240c18db5a2fe2351fcd0cc040629bf90157727a9c9a53065da9f28c029b28eeb1dac53385699015ab72d4dd6f3a151c8792b385af22cce7137dab913a1540ae1ad39154c9ea127c59ded6717f89b930393b4ef2079079219e8ac8788b2071119df11264f137429b12e70072446406ce269f4dd0aef383bce1d0aa798b9356479316f99b8be481ba460bea443c8bfc8b3874a3cf757bab227d726526efb72d7cfb24d8a5e7df34f5275776471476fad7939142f2b61978d94ab49a90b24f89ec3f619b274f9c53c6c8e4aa8d9db7c43c6db6f3193a0ecfe2150a7387922de15f798b93393417aba17a28150f8facff9e83109cb3fee17407404939508bc820241cb6eed0e7f9246393419c6eaf246c867f06e14433ff26fedbf3970a841c90a114f39280fab3edc92671e48f397d5918f3975ca497fbecb2171b55b92f73405062ae295b8db921df26f900db9aeca69000de3afa3f1084f884e1e369f38d87c9bc9b8dbc813c3e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v69 : Both (63,69) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v73 : Both (63,73) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 304 0xf40f1b0fcb37e648704c19c6fcf1b7398024f2caff79e51d3c3286fe7e4aa120bb80c26b55c40000 (by decide +kernel)⟩

theorem group8 : Group batch8 := by
  unfold batch8
  apply consGroup c62v120
  apply consGroup c62v136
  apply consGroup c62v142
  apply consGroup c62v146
  apply consGroup c62v148
  apply consGroup c62v172
  apply consGroup c63v65
  apply consGroup c63v67
  apply consGroup c63v69
  apply consGroup c63v73
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v75 : Both (63,75) :=
  ⟨replayCase 9 3401 0x80c3ccc50161b86d4f3a436219b71b961bef62c354790dd7388017bf49cb0a2f7ffba21d07ec7da485f9d221a54b8ad477fd1bce98bf46d73e74f752fc7939af8630dbbe92b441e662f53ba054187f5251ef6dd2f3a753eb972e68828333e2980c4bad1ccc5f3a024568317c8bce9109e6795f2805777e3a5c35cd548fe2ca0372f134079d394f15c079d32907296b446f17e48ee1ee52dd681fbd065083378c25cdf101f703aee50814861aaa1ba65d50ec86a00d0fb97e4a50cbe6f9c4abebcc8240302204f866ebcee3b3bfae3867d7c98fad383b1beec0c03f64c36366fe29c01fc50b96a198a60346debdf988779b9ca20080e53808865c322bd62bd5126ce7134e27f1fd2f12935dae305fd5c63e1919a205acb94fccde7467f6ad55b9461f41cf25ab17c281e879e41205ca11e6daaa369c6cbd2b7ad9fcf19b5d7fe9fee7bd75f66d9c41551762ae962f671742e03b22bba8e7c6f8ba87f7173348075502a88da35f7b26aa0deb9e43b283e83096e9440184911e2ea368dd10a6242eac50f5bbcd79796b2383df2e8c58cb5a32d58a1788a415cac1dca85d32f2163e830996e5c528731a9d0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v77 : Both (63,77) :=
  ⟨replayCase 7 103 0xdf577ca65fc5ca73386bdddcc0000 (by decide +kernel),
   replayCase 7 800 0x39afc5518d31cc321de5ddc2f38c8bbab38e0dd6cc4c8eff7976a1c59837447f5af6b7c39c6522c59ed6b41776454e7bd31007de8664a35d1e38a1b8e31a23816c92e30e0cc6589a7ef38846ad465c6cbcdd3eae816a9e73f38d4efbcbbbb9d80c6594550000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v81 : Both (63,81) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 778 0x1f6c8dbb31bcb36ecde59f8e81d0bf835100525fbab995d7f2eccdcf497dce4bd4a5d45b9eae61b96d6bfcec86229ad32d17709dee11adef0a98c45998080535a416b6ddfcaa5d83d9c78eb6b0a6267076b66653857baa45b60fe23768dbd5b96d60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v85 : Both (63,85) :=
  ⟨replayCase 9 2842 0xe580682a69252417583d017e6d8e5ae806b88b303518bdf18a9d1b6f6f2f7d4e18c06ac6aa80c00c32bc4c74a87297127b3540d5186518c404f9538ebed32eb1e52e24d32aa295fdd63b1ac4aa66996901de01df1eb35f1ce3beb4fdfe8c407bdaddd9ed2947c638934c83c49dbab13a8078a6a31d53636711eb6defbde3ef3597e0a1ed77e2eebf70b43ce336c06995650154d6531799a037914cdf96afcfb67fcc739e60fdd7d510127d2ae13244de1e01c5335637d3280e35914076b836fdd57c6b7e4371ad5518099635bf80689f5a1336c6c8ce48cdb93b24602526f33a2f1a9aa9e240d041344ea94786af89a038f3c95c4b01de6f66e2df668778bc3b968d43e2d8c191dd09bfba1e6eef31ae2c62870f12b95524af123acd5f58e6aa4dd0fcdd118bc4e4c5222d4044599b14c5d863e6e8d8dd0ca48071d2ce28e1b14c025a7bed5afa01acda977d78934f52fdab9cf4c4bf5a34e321e24699afa01c6b9c9c0000 (by decide +kernel),
   replayCase 7 2884 0x310ebf8e95d95d50a3f19e342a672d6cb3272ba52b52b320bf25bad8a291e85fc1b10065c4a741a2bdfd0e2295efeae9622aa2a60e1390de4a207e720bceb1e20a1830148c0764ade4f9188c79fbeedc4388202a3a22a1ad878a2a39ea6da471450d4378fbeeda1bcc8a6a47642a3b88a78026da22037707bb9447124e948e7180557c42a05d56d3a4b8bd6157e20a197cc14346286cb53a2b3a1ca4590672f6202404856802e201a89634d741a96ede32caebd2f92a008c9174962799162d7c92c81028f9a4ab1f10543687892f9641f2ebcbaf3804f78319ce98d83445c4d2b48eca511fc2710eb03c48272e0557cd37f57c405c26a9c21591c0279da76b505f34919785805bafd00b778a0203afde2fd8bf1d6c5ad928f48d434ddd9e7ae24c9101e72de6590e24b3dadcb216a19b5013af803102318bfeeb6cd7a3e318ad4e24d41e84b40ea017553c27b86f293d508c167ca4fd9aa568b9de1f890f00a978915ce255ed1c03a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v87 : Both (63,87) :=
  ⟨replayCase 9 1334 0x3937cb3b51c01c0101a8735dd8d28fad00f27e41b35905f79671365dd8205723e9d5360803aa3d9a8ccf64146b6baa3a8d22e7fc0f3900700bce2a5bfcfea590ea8d66c9e51f84c65ef2eb37d143495f5efaf5dc35786dda5d5415415065d77a5202c4be6ed7b110b101a53b77fe319774a7f6780d2957268cc7977ae1e59cbbfd9e72ea08406aee2cb110f2ce5d77624234a79672ece4fbfabbec4c97e2eeaa3de5dc9aa602a90000 (by decide +kernel),
   replayCase 8 775 0x7965b4a8651144207d547b33a0fac08a19fd4cff9fd7a46305aa202915c65f6ccdd017c201d61eac428a01b93d061a2a9cf325eae4dfb2cb3950daab48f26b60d2954d4e1bd5892f725ed9c6d8ab484f039bba000882fc762e11fd69b1b7b6fd8b0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v91 : Both (63,91) :=
  ⟨replayCase 8 1515 0x7d708996a8efad47fac7a0edb83240f0b91e2f646c8847844b6dd2d6eb8e83eaa6ec54696a4257dcf761d9aaab2343f6b8c43438e1a8f3d7b89df5a7a9ec899635f5870c31b2e41f7b195870ea3552b23b8ccc6cafa375c85f0eb9fa06ec248d731b28d1c0554c607f827b1ff451e1c658d57de732c8915d848d9bc2e63146b22629c8b1c88546419123e5a28ce89885ab01981f562722c0b6e8155b22cd46440c137e858d8236ed7a8d228d91ffdd1838442457dec34920aa731cbbde70000 (by decide +kernel),
   replayCase 7 586 0x8546415352df5c59ca580af41b63a86e9363ef36cfec10ca36e866df22cea237b85f5c373733f5c2aba4dc24e12af39fcb6bc24a7d8a47209d9745a44cb14d868d848cbac6300b82570000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v93 : Both (63,93) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v95 : Both (63,95) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v99 : Both (63,99) :=
  ⟨replayCase 9 811 0x706230019c281596d9c2a9b398de70e352caa62e600effcb462fcddbdca4df47ee6332f9545b67305e95fcda1a696844b9c4b309970c0054898eb1e355a032f7ca979d65c69cb501fe5a9ad79d49be00375acde5df87705e0b0e0ef13adff2ab1702df30e050000 (by decide +kernel),
   replayCase 7 150 0x3830334c0510dcd2897876029ec8089bf7b6510000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v105 : Both (63,105) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group9 : Group batch9 := by
  unfold batch9
  apply consGroup c63v75
  apply consGroup c63v77
  apply consGroup c63v81
  apply consGroup c63v85
  apply consGroup c63v87
  apply consGroup c63v91
  apply consGroup c63v93
  apply consGroup c63v95
  apply consGroup c63v99
  apply consGroup c63v105
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v107 : Both (63,107) :=
  ⟨replayCase 8 207 0x726e14cfe62492a3cda93a664862d525c9fbf23fa16a8b343df90000 (by decide +kernel),
   replayCase 7 321 0x1c9ad9df62ad90c29e4de8ac2fc8938e146f910c5378dcfe912f5e5f048be17b3fff17c2b09eb56170000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v113 : Both (63,113) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1905 0xd820146780fe5c5c34d929b5fd5e8c8564b2ab269ee9cae2012d97a8ea34a7e22c65c896eafba2e9613f617b97527d5fa1fdd7e57fc6fbcfb146b41d8df75ff8fe68caba7548fb3094e2ff867b0a49019a0e0801ac01a9dd453d5fb13018ee02a3a2140129c80483dd421003af83ddd3d2096ea87216c49e903baa72e3e3bb8ea510434fa0c64625439c03b16bd117a81a7600a3542567ee9523e57b065dc95e6e67380338492cf32097738019253748d220ba9f47d23d842690c4b08c65678d5459f9f7a17381c701ac0a526a620d60c35ae748ecc7ff0d9e5203276a9ec107103c59275004afb1adbdafb1adfc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v117 : Both (63,117) :=
  ⟨replayCase 8 733 0x1f4a40345784260122a97ba8abce25e017d5f77103c7ddc4b3fc7d7f6772e9222c08438e11603e6b35358c00ba417cae836ba1c8e344c48ebd5644a798c39136bc2e52b34b7811a0919561457c0d64861809165f7dfc0b897dd4ab840000 (by decide +kernel),
   replayCase 7 414 0x3e94805c8a855642dc29b54a40acd90990093f2d3f63c599480e9b087521e048adc6401789bcd0402d9a15d382195e226f6ec10b0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v119 : Both (63,119) :=
  ⟨replayCase 7 2653 0xa3475ab9daf1807d27e3a217ca5d2872f4dcdab6e55721f2977975b9c8825107cd0687ba5ad1dcb4b42deb01ea339eec688ef2ce40c5bb05d27c447c5a9066f6b42b97cc1d46d50fde5bd7379169bc3d47d293914e0de5225bd4bfcf5b89c90b58cba0bbe86e26d55fcc8b4d68fe641a3d3e15f0295a1eca3eb3db335ceca04ed7e18d387726b70ef9c4966a62689092aebf4d9e1859d8fd2ba302b802b83849047e903d7dc241bb03ae7a4f5a381e224defc801d19b4a88432058e42c456285122f11ba4b80b81d2393a5020268c192757842ef77b31e35a33a6d5449097d5cd724a151d60d9945758b780e129481a48bd27dc55f0c0179dec8ecca3c33d2b3b9763f7bd78704120b7fe48e8956a8bb44407c7dbb55cbacbb5cada488b23bdfa326fcff3790679d4278717a6f3d2d7dba7ce4457591faccb5c977bd7476bf8f8bd281e9f45144b52eed2e50000 (by decide +kernel),
   replayCase 8 1543 0x5b22dad3386b029710ab1ca439565ee937df33cfc5841f5d1b220bcfd29fd487dab2364bb3ecca41147146f17e1986bc5b382b8e41452ddaee9b51f521381f1e668516c35baf81d6bc0fb5a7381338283ec85276b7f381d138ff26547803c4472237f5ba417a1576e909ebf2b2ad8e7dba567e7a591a2a752ad455bf39edfd23ac17c9bc8344597051491caaae42b78e6905115e6e44b3e14ea9677c0bb57572abdab6f88b7ab124ea7ccf3ae39ede97f0cc4319eb517e8bcd33e96b79c0a8d990000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v133 : Both (63,133) :=
  ⟨replayCase 8 2308 0x1c35a509c039b718ae9c9369eaa59c9279bb663dcb439279e009af134d6625686c3666a112be264dc45470d24876267735a989b69d9e129ae2135b96f48d3c25df9d3802a3fc149b59a75b59a7468892ea444864d9530c46c8abb683d47ee84a8755a092966a110be8385d47f32a59b55874914366dfce71b361899f0c46f369948dc2287448946f36d4668db5080e9dce3bf1d66886ad6fdd2da3efcf926e54926b9e6aa043b185413c87646216fd50aee5fd716c31a4b7ed9fac1a5520c9249550547031b8877ec1d9176e06cbf68830e591c311869cba965c924bafae77daea694ba843a551e85db1aaac8751ea9e23c48803a8fdd0e3551b49428f51a5b24d56b732cfc37acd66a1be6e56670a54b46f5a75a5457a83ffaf69ff1757125f90000 (by decide +kernel),
   replayCase 8 2532 0x1a9b9bc01b13c0b24c426026ca5bcdad24a2955d5c016f63097976fef8376271262abfb90b7903bf57f53d91362ad55f92d7c429dbcd90c3a0dd50eea92ebd381d69c55dd3e99856ff6e1f596f9019a6f1462adf0b5bbcde5d8465348cbfcb9631a1065eebcd7803be5e5d6438a809583f25e2aa719fd3d4e7de7b213aa531dbd4bad98a7e2eda7cab6f569c6108a71aa7213a0c318b19323c24e30e467109024d6dff643132aafe1a84427dac69afbbb3f06cf4415b3e4790e09955f7557419ba3096d3f1db205b154901da2b27acdafeca9c7ca002a3c4ba79e753902ca8cd2b9c4d764308776f0d6f70a019bfab27f4752dee5fc5f4878ede2cec98877e679927c33249e5b3a8ce209bb41ac976e3ba751a9dc7654a8ffa51f1e54788315aeb546b653e8c09d9dd3f7a25874e16f151f1579f8f9543b21887108160000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v135 : Both (63,135) :=
  ⟨replayCase 9 572 0xdbd38fa49f6fc943a8e180d8f74fb41c45dfc1ddfbd02e8aebb9f6887b1bd2415d4775cec1edd3a0ae9e85016ddf5077d5f6885dce00c53d17669af0ed825c52ea03a80a50f4a3b0000 (by decide +kernel),
   replayCase 8 329 0x1b7abc01d5c0a8e406e7509db9b42ea00274557c0fd327ff4d394f0009b731d3830cfd63750714d6f0c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v141 : Both (63,141) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v145 : Both (63,145) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1587 0x7e9e6f7aa7ef4e9517da23447a75f7a74ba23babae700b9173ef5688f4e930a7f0bd0e976ec6bffe5784bb77da37c3de953c5c8e88b6252e0c45f0f44019ff6b876b61e90d6df4ef597599b017ad7a237ab6e42f1f7ca2a1028bebfaed475594e85c41d6bb41b3fd6bd6cb8b6834a5d75d244bd61f9a48f92d955164a00bade93ed11eaff61688f4e9f7ab447a74951c00fc6bad8bdfda8ee96ca835fff0ddb9addf29bf5f09ef4ea82fd6b46cd3efa041a1ffbd3ad0e0fef438710f3c9cf66ad06b602c9ff2a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v147 : Both (63,147) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v153 : Both (63,153) :=
  ⟨replayCase 10 1608 0xfd1c70626dad8d9bb6f1b80ddfcbbb3c8402fb0065dd630c4d5cc3166a03841193c327ceaa5a4ab94ee06d129594db001db89ca035f6e57c4f013e58df13d73bc5d884202d259752c4d94b114d73055d6228046d1f70200313e9407fb6589d635150753588b02756650b1380718fbdbad1d88468780fdcf01af38d42bc04d6a7ee79add0544d34f7fa81fa726d3029eae4158281a0655ae557203dec86d55888b3e31f7b407621c07ec675c0fddbdf2034c81a7527f03a2827b960c0df4ec6e5d8003943b80a81a65a0000 (by decide +kernel),
   replayCase 1 15 0x7e8e0000 (by decide +kernel)⟩

theorem group10 : Group batch10 := by
  unfold batch10
  apply consGroup c63v107
  apply consGroup c63v113
  apply consGroup c63v117
  apply consGroup c63v119
  apply consGroup c63v133
  apply consGroup c63v135
  apply consGroup c63v141
  apply consGroup c63v145
  apply consGroup c63v147
  apply consGroup c63v153
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c63v171 : Both (63,171) :=
  ⟨replayCase 8 2846 0x277ca666de49e620943a0217824bd83d243a61f69b34a3e525f67be3763655a6785aeace368bc23ef5c134c2d8eeadf1b531018edf2f8ef85b123eead3e4a717cf9a19f94cf17c82cc02945b3116698034b46edfc03cb2354792633dd16a8b905dcac5980a8240cddca2e019888e36d3208db4749938e371ba1f0bd40580c12cd50d46cb1b2c014acb27aa8a08068b71ebedf9edd83c66b0201f3586d9dbf9a9c89a63522fe0fc9cca75ca793ab9f979c52ff24a3300a2834bd9d5032e16ee0d953c929ccaa33e4a809ad24f676007d686b67594b65eea9a2276a016d24a6c1be5945296ad216f9a1b4d52c3afa024c71439c100f80954133ac0736fd6dad3ac752f03895f53a90bbecf1c3aca66d6942c60a948147dd0aeccb98c7ed7551fa9cf2d438cb98cd16a6ab37d6ee3e9039ac8e6dfee5e2429c101361e44fb82ddbe3980a3911c2f1873b34f9c84463049962b4768ea7e8f2a6d2f4c285c13fc11ca2cf7d160000 (by decide +kernel),
   replayCase 9 5594 0x1602854709cfa5dc74709bede42eca951bf9be612a8b9545eb45d19ed1f9bdbb41aabb76dd9fb3abf7a544b93de4a8a65580de418612b8eb10b7b8a94037bc943425e67f5d3de4a19be1ff0904bd0bbab1afbce03c25c317d8b5322349f5fe9eed1a8de59a99779b0d5328f2b16d2b501c72dcb5019672a86e1c2541be85d63faa2a67d595a1cb359b7df36409b6bee98ca9773faef4415b7c9b7e7eb7e5c9cde30c3aef1824bed5eebbef7a00aa7bd3f302716f996d0fe7c6ed09544e558d37751bc0ca2f5c25ece5e5a4d70711d9dcd3e315d1b32d820388e679f528c971b5d297e5aae17c6d00efe22037c460069c5dc1ed825b425d25fd13080ef6f11835a1bb77b8567fc1b3ed924e409a8dfce16f1bb9adef9a7be72759fdf3b3e15db3fd4891cf68bea4b8a8d16d814d835e012b445eb56b2251999db522d095c08cb09606a3cff331cffea00494cc7223f64770d46f38b60bd8bbeb42f1e5ec80b45ef46df3bc42f2d17b59e42645674e6a21766017511497ad9765e16df692a1b1170dee19413c361a1a4094faf19491bb460af53172a339519c254b1b2a5be2eaadd5298d9052d83edaaef2415604de91f9d192e100be005bcb2f0c5317bbc63e6302ff6ad697f288d45b7ff6aca8bc029d750a95a78da4805eb2095f6f9b700f994e9680ac5b51250ede9a1e017acd7acea6a9948065764b5996b3d6c64153ea41d2a9ead0a4052d1c0760943c24edee53c80d518403e5d6d4304b868f58a716b43599d377b00a6927876d4b867bb47a20f3c54cca2dcbd4b1c08c0567007f18ae9f86913e66282127f3f26bd5a8c9d58b757a938957d7166b33ddc7901e31b30ba72a14edec56e19c00e18ddc44e080b1b2ae92e8af99762b656cbf8c7ef3ed6b775018880a0764c39383848f6d8fc7e0e1b4cf637d10caf6f9e4abe31c452adbef18ef99f4940655df34edf70dcbcd972aeb8ee1817956e9178625e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v66 : Both (64,66) :=
  ⟨replayCase 10 4211 0x1104ec05f371a2ea2f9d7c203c8755af9d66fa0aed67cf011b3af3248eaae9b86c98c997340d802f46a9ca2b964f796b1e40f082ef1e5785e8db2a5f8ca2386547bcb8ca6262476b2b65992e7c932054d4bb525613b23fa094315837f4b3248160451a5f2ffa36069e5c4ed7dd7149fe8d17dfcd41272c2f2c27d1abcb0ba702be6b4f40f364613e6fabafed7ffae1a69a5e4d956a4e52cd7e8dcbffae1e34c173e2e5811a4be815206e53102d40af05cfcbaff9be4d815d3c9bc926b72f352d3815c5037b207bd34f6f97b17764a909dd585d57d5d812bb28be4ad7c1bbb302b72cbbca252db2c9b49b29d26a5277284caf4ce4d528265d3226565ec076b2cc97a437117b72ef3ee5fb729d9850435ec6f042ebe954b8974af3d8f4aaf283a1a89598f04512f12b30253df7d921945d1fddfb3034bb55d44381513178eadc970cd84fb72fdf7d20381dcb2e18f33ec08cbdb5b72349c6646ba7049af052363de6ba74cc12f236acaaf46cab43de1b52826cc5d8b2acda98be1c65052ab61d5023f7097dc311889634845ec041c92c9af332bc819365ae4277996e7d94977908cc9f32f28f73790acfd9fee972178b7b9bdcd8c7e9d7aa279af433b332b26b724a7ca29a8b3cbeba01caa9c3c8d7814f3ef31dbd5e07b4b255e0609de0f5d786411ddb50f289db5b1c7151998e0731584ee6abd063b0d09a2e5a684e411cec20771782b150d19c9272bc841d85e4d0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v68 : Both (64,68) :=
  ⟨replayCase 7 951 0x188fc9c9ab408178b46231e8efb362d1a5c4c50a04cb4c0391e3126dafd3bcbd59dbe9c13ae81c8e7d6dda7e827d02411e983d2c4ed5817b3a3abaebbf26c4b59a5fb9d60f39aafd167e2cb502422f2c2cf24b79bdc7032c2fea35fdc0bc9bcebf8c69ddaa9624bcf8f012d2af2fd4ee78b51745d6fecb0000 (by decide +kernel),
   replayCase 11 4015 0xc45d5cb195204a47e815e585634563eecce3d90aa2a6c9738654815955bb6326d8fdb142e011e2d253e468178be935e4d8c7e30a6ebc94e5ad66b1613289e17099d28c5a1388aa1a05623f40ad0e597f704a726c091631167942aa7dbceb47f15f939bd48ce35bd16ebf8aea4178e536e73bf4af93ccbadd884d014595240aa9fc61961621537916d19f2ef3a8fe315502fe706105bec5b2d03ed4579e2afa6564e788b132354cfc4a9a0576ecef9e2437f45c62c79e06db1e86b2cc2b9c652fb350a67c432c2ebca75315bcbcdf9529c5eb1ec73763ab383cf10bf7a3bd0cbf4749532ae9a19d348aa9e915d04fbf6aa7a07ca907ee0d964d5a390eeb7623f830d35ec341563a622d02b1c8c538bad63f641d15f69ae95fd32bf6210f9fc8f163c961384fa4eb781961e574bd96b1eba92bce7cbfd108b442211984c63fd1ed0a657991bd507f5840bf2c44e4d254c622d69a5cb0ac5c8ff62d39b8e4b7cb1ab115c25378d06dd3a2d6edde99a32f1faa53961829442855636a2589c0562f31fe5ce75e4762df4b0bfa8d7ae8cddd7a9a3558b1b42f729d6392cbca4bdf2a62a656a8ca74e54cae5eca7e78c5f530d8638ca432c0fe175eb05ae03a3e229609545752c13d6150cf34e30d9d79617936f37952585a70cb36fa4af126fb5a73baed695d275d465e516f3230bb5a7505c7cf0d21ff8e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v70 : Both (64,70) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 521 0x68103094f0c54d4e628b1d5a9ac7d2d29d5957e479c32396569c25243cf18e72cd4cf09348323d59fbfeace7b599240ade7863a21679385cf5a4db9fd90817fe110000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v72 : Both (64,72) :=
  ⟨replayCase 7 458 0x1a813938c13bf5ec5e43253cbf181d75f90fc89ec581765c6255e50027ec52ecd2fe101c09c8bfe67f9c0a44d7bf5ec5240de881f652653ff380000 (by decide +kernel),
   replayCase 7 373 0x10204cb9185194f3dafe215d56fa5e88b0df60fe2e136f9315b2cf65e979e3a49b954bf9209c87f9a0eec5e21966b20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v76 : Both (64,76) :=
  ⟨replayCase 7 629 0x6d60f46a1d6442040c4e2063865694e434cdcff8cc7d64f8ce06fba1784098e9d5e393bd334fbee75f3440f0cae5add75c7a9aeea5b875702fc3c9dfe6c92f0cc0f12e634e4d76bde85ef44d8ee500000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v78 : Both (64,78) :=
  ⟨replayCase 7 581 0x731595d0cf882f168158a3b58bd8e35d7df19f2b75901e4e2c095aa590a5816dcac314b3406a180686fb0cb49b5fc81c5d90332a82faf152e07218564182179348cac9a7382ecb30c0000 (by decide +kernel),
   replayCase 8 1047 0x194d7218cba6b91e1e0a4d3127122cf38ce09dd744813910226b2e75a18efee55c9d566e7b5cd950fc67029e92cfb02c9e13997fc6fcc70c6489bc8292949059f6ba33a911de4977906eeba399676f3389de1ca6769a503389a4509489fbefbebbd902442a29372a60a5b03568698cc491a790e5333bd3b59e3b81afd9664d9eccb3c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v80 : Both (64,80) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v84 : Both (64,84) :=
  ⟨replayCase 8 851 0x1a04e4940e414b4720b280281419050563e480256b0141300ca1ee1a0a771c44697fabea6b36f1856de54a93a6551a5f03974009de23410fb7935618d443f9c09353c81793d1e0731dfa552777e9e4f4ac9763a4b7a28c1242819e95da6e6378a89dc8a5a81c0af3235b90000 (by decide +kernel),
   replayCase 8 660 0x813f9c19254c024809e60020cb1dbfb863774cd4f801963d0120573dabe78d02624e081b94b9f2a6415c96c539584a44f30127093b23c8153a4ecf83fe9d3cf5b9165321ea26469cf294e663ce1271bf1ed770000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v86 : Both (64,86) :=
  ⟨replayCase 7 287 0x38768b4f1542d3c995921a05a130f85e6a69af2e64df2e3caffd1a5a7b4dabf8c1b9768d0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group11 : Group batch11 := by
  unfold batch11
  apply consGroup c63v171
  apply consGroup c64v66
  apply consGroup c64v68
  apply consGroup c64v70
  apply consGroup c64v72
  apply consGroup c64v76
  apply consGroup c64v78
  apply consGroup c64v80
  apply consGroup c64v84
  apply consGroup c64v86
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v88 : Both (64,88) :=
  ⟨replayCase 9 1490 0x2057aff4b35f925a6beb56bd9e9c639b3d153cdca94a1518abb9ee75f39f366c2f2bff3a94b4b314c7a2a3084a538708e8162bf9c384699b7cd345f802fc796653975a6a9fd2dcc8d28d5ca1ffefb56bea1e75e64698e755d0ff66ff7c6ad1ceb6c9a6b2fb52ac3755e7c627c6ae74aad729212aeab3194755a5db64c54ff9cb4b4ab7eafa2f4cf0816619a93cbea41d5fc92d7c4dc794ccc25906c65be9661b9f1a42776a52cbc5c1ca0873fe5fb6797f5de52b6da33b9397e550000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v90 : Both (64,90) :=
  ⟨replayCase 7 959 0xe52184e43a20998659845e5c3088d6ac96044fa210309be5098184996c3022b2f96882ce38768e5c4e57ce11a1df2be53cc0a7771c58fb7f02e34221a059a0e05629c94e96ebdb7315959c81afe4d36805b78aa595a1340b942e43dca6969e5cb7cd1c77bda39ce46a056b2f75c6d40c86bf7cd4f25dca0000 (by decide +kernel),
   replayCase 7 860 0x202067b2b1c7227cfa5c4cb0bb51209c25c669a4e056a0c09d32b2d56565eb035a8a0ec0816619757c81956efd81a0392595adf581e54326678ee1925961381790341d0af2053d277b1d9df6a80b5b4b4e49415d2c72d306a0c0c9658a0cf53c0dc096133272680c73c84e50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v92 : Both (64,92) :=
  ⟨replayCase 6 127 0x326f2afa634bc6bd0d7dd733bbefcf660000 (by decide +kernel),
   replayCase 7 188 0x66057f4301e574bd67629579597f78fb5010a2c80c0a6570000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v96 : Both (64,96) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v98 : Both (64,98) :=
  ⟨replayCase 8 1980 0x281a32d97eaf366c1e448d0b977975c20e84e2e68d58386685c17d5bc11f36d65216a84ca3820744c62599a3a4f509e9daf8f45fec5921eb8e19e9d43eb2bd38d90623361cd2f88e43d1b8dfab60c6e93dc46ccef469b9e7f610dee3718f240e6f3580d00e4842c0a6452ffef7e14d6b1a82bfbaaf6d86097c6390d32a0f2d4ff39e3714fe02384959c31d95d5033c797cb975d317b8c82e639b18e5f71902a66896d70e118648d08db2accebf894e53e2ea1b51afc1ab30608e0b8d4ebaf1b8bfb92fa32b567085fd6fb9788f74782595f2fe2d14d10327c0c854e75fe70baf399975b1bd606a7f66bd1bb34e6bc42b0cafdfddb83cea00000 (by decide +kernel),
   replayCase 7 828 0x32e4a656b660ea961f6a28e143630e9f498ae590e4ea5267b254c753e22cf6458f53290af88962327ca995205704f7858084a40f3c653843197a72ca76a0b9457a6699793dce1385bea65922c45d63e5e2116c723cb531d7502c81828a88f915705339d38e525d50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v102 : Both (64,102) :=
  ⟨replayCase 7 729 0x620a995d6055f4cb5439e0622d2cbac42b429f195d650b59532832a32b9d49e4ad67ca610a61aa6074c0df408c8b033e6864c7d2b037df3e3878638cae08888a82f9f946451c28c8ba11178f3b9683c5bb64b2d28390278738b81c0000 (by decide +kernel),
   replayCase 6 455 0x120409af83d7e06078598ff231d592b79e01b956a0b20a657a6adf209bcb7d4d532bb34cae04d74d0332b40b2703ca98eb2729cad2b2c99aa60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v104 : Both (64,104) :=
  ⟨replayCase 8 708 0x580d72940fd7a86af43a12d7dfd02d5966a06dbc0b5cc92c352c4a6d20e1e212c03762200760860bbc10ee479f010eb81a5a7c4a07efefa95dffdf46ce224a63a6409e6e001cabe18068f024aeae02676a192c13bc04865f70000 (by decide +kernel),
   replayCase 8 682 0x4814dde5ade4d64a1554f4b1d3d2c7862646296ac56d2c74a9cd2ceddd335d1c84585c93029909b8d57acb105592dca54c5632c6b42b1a9cad7723f23cb0e9325304e23abe71c8eee9999e7aac6985a4b45e9e3670000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v106 : Both (64,106) :=
  ⟨replayCase 7 159 0x64d9c192310e41a71acd6e19a58b38196038ee700000 (by decide +kernel),
   replayCase 6 82 0x270c9ace4daff26c092ba0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v108 : Both (64,108) :=
  ⟨replayCase 8 458 0xc416f91604f02f36330afb1595f44d7f73b6335de992aa9a852c3b0a914b9d7c49854e58179aeff04aff6313576818764c2af2e1e0e81717810000 (by decide +kernel),
   replayCase 8 273 0xca648179969426a8121502bfb8299f1440e153c394a8618f0d8553359932fc46dd940000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v112 : Both (64,112) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group12 : Group batch12 := by
  unfold batch12
  apply consGroup c64v88
  apply consGroup c64v90
  apply consGroup c64v92
  apply consGroup c64v96
  apply consGroup c64v98
  apply consGroup c64v102
  apply consGroup c64v104
  apply consGroup c64v106
  apply consGroup c64v108
  apply consGroup c64v112
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v114 : Both (64,114) :=
  ⟨replayCase 7 1016 0x3125081dd1774caf70ddd32d3b81232ee611d58a0e9eb65cd8e1f1c267c70ca13d39e257018c7c4b9f340bb1b917e25928a5a717038801c1c44117709e4f5b7a8e82546a97ad7779f171ef567cd024c86ecf3d51be253f08bb1b8bfed6bc2e26e73e087bd1c45c4bfef3e48b20e6be79a93a1dc38e73dabe25bf5357fae8d20000 (by decide +kernel),
   replayCase 7 636 0x8120135d9a67e10cbb43ca6bb14cc97cd6430398cd72c0b4e1eec5b73c825f3e67c3639f12a5e1d7729ff6a77fdc9ddc301c4777ea832e78b49af1677e25a765ae7c92ac21f1ca125f12a68757bd5040000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v116 : Both (64,116) :=
  ⟨replayCase 5 66 0xd02f1594f77d755c0000 (by decide +kernel),
   replayCase 2 20 0xfd8460000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v118 : Both (64,118) :=
  ⟨replayCase 8 811 0x7885a655b02bf272edb94ccce6c50cc9252f5640d3f3533e1f4f559c5cd4fc0df14f77ef899a238cb3aee4f0d77dd5328a40bc690813354ffb148620a064c814f3b34d15769781b6e0de44a5ce5d81e3da7e61ef7bc25fa59969971771c24c25ee5f86966570000 (by decide +kernel),
   replayCase 6 295 0x32ba1e2122644ec3bc8b3c5a0535bfbb2cad80bcb9c22bd4de21f10afaa9ac4bac437804c40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v120 : Both (64,120) :=
  ⟨replayCase 11 1817 0xe12064d2c3ad74b2aaf9f270a14e72ce0b5d1818169681240c0ac45a22b40ae055dfd11a9d88ed9c0a0bd039f222b2e870cc3ac8ca6bae34105c7ab18e0120c678eb17d5d8df65e7ccf9aedac5fdbfa55efd11417e412976040a74aca7fdbf077ca983a53424bc336456cf96a565bdc739a18666ab22bafbb327619d12be8139188e2b11a3716f711581dd9c71037e94f5dc726f4376e07b336ff8460761b5340ee41ab1ab1115b6cad082233d51b119cd01ef7fe0e84466aa050b23fed1fdd3fac503de2a0986bcb930c0d3b0303ee15f0c9222aae86f78fd77037025359788aebe320000 (by decide +kernel),
   replayCase 8 878 0x205624e1b9e4b4cc2b3d538ab0dd4ebaec50bca52c2c7d2aeed0de6fcbad82e9695bcc81e91c0df6cb11052a1a21dcf0c2b42ca649c0b26aead983cb1b5675d79c373ca79ee7022ab109253f5c8f6615069e4ebaaaacf5a55dda1d1909568592dfa83c94beb058879e288b6f45bb0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v126 : Both (64,126) :=
  ⟨replayCase 8 1962 0xc42c0e3116abe3b5e9e5bd70d1cf0f3b45815d46963b5022813b476b0d92665d884ce0bb50905ca77dead6069a2d7ec7a9952b50964abe31b52a0a9b28c1e1bc6ffa800b245f0d2c5777c7a86662eda15958f5f816b95334e0ec1c227159f635a669e113c2407ccad3279a525c165794acac0b54fafaad97f66d884c9b7c9eb14fdce0345999a5f5f387b8f1a07111666636306d3c06fdb459cc5a3266b9ce43de8df0f0b8d29dc14eac081e93a76665b534e462f8c09cee2e3e93c2502b40da92ef7aceb421c8bcac0721f994be671d6e518843e9f8114cd98cf1c99a6a3e9cd3e22d043d697d7fb6c25af0be9c8121f8317d56810000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v128 : Both (64,128) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v134 : Both (64,134) :=
  ⟨replayCase 8 1035 0x1c3bc51a3d69be443ee76f913d8a68bef9108ccd57d5675fd2de4d4755a5cf03b9f26ee426baf77dc661702b9105fe63df25ee759f6576616b5fa71978bacf08d2f0e969e2ace0e78ce0877b8d744c7caf9419d4dba2b917789f1e5e6e10ca0773f99529c793538f17e1e8710fda171a5d6f62d91f03c5cea1998aaec92faacd3a0000 (by decide +kernel),
   replayCase 8 574 0x623c815204ecaef1921365205e574bb302c90902bbc4d86f7186a795606df19957c516128649360dc7287f6979edfbbff8fb3a319eb4533f8ffe5cbd34cca4f3cab7455a659de00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v136 : Both (64,136) :=
  ⟨replayCase 8 2516 0x7207a393b38acf80f122eb83dbc7d2b7c64dbe345825a5e5d3f7057936589eb98d73ee46e450b7b13e633a742a7e6b04b47e9e92abcf779762e8b9eaf8f31bad503825aa2cf1638a05a5d3d8e6b63a504ef2c97639738af6277ea504dabf503e02cc69cd51bbc34fcd90e97d4876b956ebeefd914b6926a9df876109aebcd9281712f9ae38eb88a8dbc2bc9d354726a2c737d681def5cabd1b3bf1e5863b733526fb8f3235f6a34e28adbc06c74724598a053d8e9aaaa7d9881031ca085111454188e6a145c5c7379a2de105763a6a7bfb5b11e0a94051c14a1cf3410857ea04404d2b302dcfee6dacb5c2170eddff1d4d492911a368d027d229fbea234faf7c775f7664e4fbdbbb1037b3e43ebc6c0e6c00b21e05be329167c2c6a5f5e062d8145bea0df54bc2fadbada075feffc4b43a690284cbfaf2bf99e500000 (by decide +kernel),
   replayCase 11 3163 0x40f4727671754f699b962109606a2c145e9e03f484a55d57507ee4cf93e73dee841e589d798cf84e1969af35cfbe5f3561e86462f95f2ccbffef842f8ed049de24a2ed351784fc49cebe8e94abaf71c32f6d74aed05e69d67557d6118fbb3d1d8025fcd1ffcfd6829f342922a1798d5866003a47cd3802b405397c9d254e6e1c8beec8d7aa2d79ca5e6356f31d296a45c62eab4e75d50501b865c7f0907ac26b57fed1d5392c4f9dd02e682f319cb6bbbf8bee4277b15d62d7554ea8156dd2742ab69800aebfc06b16b15e2962f6265d62e63a17d47ea33c8b72398cf7f6ca27794145e8cd2a7ccde6b75e6bff4f4bdbc5f5803cd6ebcd7d3cd9fe68e79bcb25c0a90b79a8ba2d5a1559eb7627cb31ac92d5d52c8b5423345e9e6137516a2c4086527695f7741d53b788b90e9d8c5e2de0fb1454eea269ae0fd5075b43dc2fd1f6975a1592eec4f80524a7d1979a8bc00eab497eeafeab2c62ea9ff2f8b8038fcb9a4b19baa084e69de097c15ac964b3beec7ac01eb092ba3d172297e6b52d1b7bc0d8383ce549b554a76510000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v140 : Both (64,140) :=
  ⟨replayCase 5 52 0xf4318cbd74ed00000 (by decide +kernel),
   replayCase 4 42 0x3d0db4c65d30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v144 : Both (64,144) :=
  ⟨replayCase 7 250 0x164d9e91c3939ab7dd86a81655024a33ddf65271a138d65031089a90bf958840000 (by decide +kernel),
   replayCase 8 212 0x599b0fe56f4027e214e7350037ca828e6d457ca9fdfd4b4a623240000 (by decide +kernel)⟩

theorem group13 : Group batch13 := by
  unfold batch13
  apply consGroup c64v114
  apply consGroup c64v116
  apply consGroup c64v118
  apply consGroup c64v120
  apply consGroup c64v126
  apply consGroup c64v128
  apply consGroup c64v134
  apply consGroup c64v136
  apply consGroup c64v140
  apply consGroup c64v144
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v146 : Both (64,146) :=
  ⟨replayCase 6 414 0x2e5b4b58e6410d27f7e32b10d02bb8cacc82050bd12932834caf63a66211364902b1eb154c9905ac68327708e3397f04b1ed771c0000 (by decide +kernel),
   replayCase 7 217 0x172f44b3639c8c2849e4865d625d181240d8eb019cf718ba26815d30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v152 : Both (64,152) :=
  ⟨replayCase 8 1018 0xc4814d75feaa59ad1cba726a118ef4a9f298b9b3c61e1f5e110397d07d1a5e30be96fff2d9bb6ceda6a5fdb54d5b9ed0e17dfdf77a77055632f42a552b4369a42d465f56f8f7ef82f71bdc1706e0b573a556a5559c4e58d9dc0a4c1c9f3277605d11037d5c3dfa26b6a0451c4f44acbb92c2f03baf0302becec0af79b2fe5f0000 (by decide +kernel),
   replayCase 6 234 0x20565d6960cc373c4616f0fe967b1822c64c89a6b9e7bd7a2cf6ba0b5c10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v162 : Both (64,162) :=
  ⟨replayCase 7 447 0x12075dc0d7ed46bbe8d26d3454988601a076234b53ed78165c4da8577eed234f1acbed799ccb27aef34d3076269700b2d02d14ab7b29c59c0000 (by decide +kernel),
   replayCase 8 486 0x2048cad28acb4d2cafd884fa4693003ae6c240c005eb9aa0ef67d4fdf074fbfd2fbd8bd33e55dd3f6f8175748a76cd3d22b188b3192d72c318312f8e590000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c64v170 : Both (64,170) :=
  ⟨replayCase 1 15 0x7e720000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v67 : Both (65,67) :=
  ⟨replayCase 10 8849 0x1e48aeded5bd86ac39428ce418370bdc8d5faa5e9deeafe48f66bd8365729894604920e413d7746473da02e4f3dfa8e727a6e91c8b85c2145ef7a3933a273955734672f21e17afaaba62e82f4c45b2269ed77922793440d4c625afaf53070c71e985896b9e4c3519c5e27571eb988309d53ca9c96cd25f2d985b947e54833de54af873c987b663fb927f1e3f7b71f5963b10b7af698afb9debe7719b8f85c4762a938f950215d23725ba0dce5661f032e188725a77418d5ad1ffbda98dfb1fd6dc04c443eeea6d708e9bc11f7213942df27ca0c9432074413290fa247d1356c76abc8bce97220cc64cc7e87a4b1fff0db047dc81c92de72873cd7c3b06a961147acfd741f44d5b70b9e7d09548b5e19afac1356873c6529169ee923f5be41b4b5825cf3930833493940ced8f69fd6cd3b75a7da7dc9c6b43cfecc4f8bf1fd7da7b1875947bf918afa206aaf22e57aaf1faf13e619932bf2febfe4c3551c5f5f3bafb8bfa26da0b4fb95181c92b9363fae71ff723dcae877bc62cd39a674d618c54ecbba50d609e2aef328ef7870786b88c1c7ca6ea3babf74393b9feaed3ed65b90d0e315a490cef4f5d9e303bdb95eb4899f97dc3c6076f0fa3c313f9e621a486efe79bff5cecfea17f4ed408cea15908c86ae106640dc870ced938a432126a9c4da6aae8c38289fd8cf4bf5e6bf463a10350556c720cc8c74241b394558a8536bcbed7fd4113e7fa5e98739ec975d0212e924462a826379cbb04b396e67cbe215a82d4a8c11827e6163eb3ec139138ac5b52a3218e86321c05d094a32660d542de058ac619875fea6ddf1bdcc35731865ddd50862716662a9babeb7d7eeb363da7d78d3446a6f77816e67a4d848860b54a063532351c3468cbdc29a243f5e2eae4c67261965bebceebb93411c70f5c0ea0e616039322699adb421dfd8dcbf8dedb529930cba5088ad2fa954146a347687c6e768e425cc48f24ba0d06db443eb6966271a63e77e548d4aa189daf89dcce543ae95d58add58d24b96abef4625e89e176b12c1bc1f85f93397ce3ab823682cd18c45ba9ffa2e8c62943466d1f75dcb475777a2e3b90e766eb99a2d571da8e6e0857666869a0ee09fd652dc67808cb9f0bd77d83b69740a29b44610cf3a08b54604db2aeee38eaba86fd08b55e17e4c30f1fd5ccaf5ccb6d10ad057aee39d7a55ab851caa3696ef94c48d4b71888582c887210bae37c7f9112d73bd6bd73576bd6723952aa2a919eae3acd45b18f3b9f97ff95b48a58bc771cb55d51107a5e17d7e8c74ac57a1038ffcef91264c7fd3183f865d5d672ff12e2e0e733970bdc8fcfd5cdd0d7e8e863ac06a7374274cfe29c2f5f4631ffbbaff70be72f776cf87905776670d5ce0a316bbff88aac75cc74754f6db94f17d77549abb198b70aabab4c4157678ced29a332cbcfe9d5d9b932ab0b118c15183e3f1306b0475cd93c15575721ac3c08eeb9e4eea8160429eaeaa62710485824771ff1bc9164f9f6a9ab85f234e5c995763f8efdf670d9034b571f17e6562aeae42bfdf7ef71604ffb80000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v71 : Both (65,71) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 6 289 0x1e7ee3a923de6ea7333e5cfc25ecc7fb34daf7573d98e3bc75ec2631fd4fe56aa60df98980000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v75 : Both (65,75) :=
  ⟨replayCase 7 398 0x75cc1a6083020dce8c741af2024f32ddb17bce764fa27a66c9800cfdf1558394e603bd644c1f280aa97b5cc1bf040768ead0000 (by decide +kernel),
   replayCase 8 1078 0x1e1c8bb2c9975640b82d1b3ae6bef1ff53051f3f58d7fdd32f46006feafba980dd78d595f80c7fd97fa98c92047c4e4abe27459d5a3cfd7c8664211ea503a3dcd5d594ad2d94b4a43e1d23a5701c1b7f77c0e0f30efc2ae9ebbc598b36982b90f80d6e03226cf89fd960749ac7830a9c4ccbeea8ab7a73a6565c1fd4cc4e8360865eca1ff479130000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v77 : Both (65,77) :=
  ⟨replayCase 8 1859 0x19786c704c258665bac849b1bb2c1671abc538b181d0602eeb3c97ba3a8de7128696a121b27f084261b1c0b14b3b8e53f2c87f88c9f219921b3f945ba25fada7f761c4f191146c4661a9ce3152d2c94568bd764e961eb2c568c1b2542801e161d0157b0cb10d83756e80662093357ad4a567c13111a039d07d694071565dffec7d25e9c1251ca5308e57c4f11762a1195e231cd60b229eb93133ae9f9c585fcb7de08e79c789471caae8bfb1a59a9ebbb058636cb39255bbbade590aebc5b01162c5d68e5c5c2ef1c06e42fe710a05421e58808799e2c1ca05770bf21e5c8cc568449210429ae96670000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v79 : Both (65,79) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 775 0x1f2914c4dc2361eedf4776e7df9878c52ed1fb1f6e40064c9a7670c63521516391db6051c36714171832bae1a8968b5b7a28ab5b704f783c7218cb23f3db1162f35eb0477c7db3385b8147fa8e14ce1d60b47642e05adfb610ae6bee9fd64625b20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v81 : Both (65,81) :=
  ⟨replayCase 8 760 0x3946bfa4eadf49d5b413dc3d7c0026574674e04f047aa8587b12c619e18dd1bce5234b6a52d52b529eb3d5b7e7a98967896f3a9b9070235eaa5ef85f9f1fe3fdc105f9e84b27743a112777af950846b1a46bd26426b3af743f79f4cc91d59e0000 (by decide +kernel),
   replayCase 7 583 0x1c189777919cbccba559a4370997b486dc93f79921dcfb45b22b44ac2d667ab8bf6d0558d66d96b0c0791bf099addfb46f6f1d10a567cec5d0fefcffc5fa601fbcf1a157010a4296a60000 (by decide +kernel)⟩

theorem group14 : Group batch14 := by
  unfold batch14
  apply consGroup c64v146
  apply consGroup c64v152
  apply consGroup c64v162
  apply consGroup c64v170
  apply consGroup c65v67
  apply consGroup c65v71
  apply consGroup c65v75
  apply consGroup c65v77
  apply consGroup c65v79
  apply consGroup c65v81
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v85 : Both (65,85) :=
  ⟨replayCase 9 1627 0x24f4940010f683c06570dfa916f4034c37d3b09a7a033a003e736458fe80aaf22e44c8a4623960988ea94f43d595d8855f687e99841bcaf55830641b3987240b7a066a50511ab70c4767fe4fea30c8857c83b4a154243759bc1c7c0cf5e9894a32389013a746e998e9e331d18a2356cba0c2956b2f65da3c164c16545f995ee18222b3afded0639c27caf98c5f8aec33c8e4c8f1e8cf401a3b401e23bf6701a6091128c0ef61f0a0cdd61d41da310f0f55bfcf77b07f49706b2cf94c595d5aac7e0018071deb8706b2c0eab0000 (by decide +kernel),
   replayCase 9 3522 0x120514c32465908b543da62ee79966054f1913308b32037574ce85d73313309099519c9623563c818fcdfbd754faecc4599a3a80e77d64f2f3ae3fd3d42d099d33985890501228cdbfc2de47d1eafdf36d34f58acd960395097729bfc4897729b17a7b1f9b3ff62f57cd56a3c8167a444ab426269c7e2b4f1a7b7559928ecab39567fcb48162afcbcae399c13b292af44027b00989ce8f545aebdb9b4a8fcbbf734f49a7ad0c70c05b44f06c61ff1a8ce8aeb17b2d09d8cd9e8a79b26cb7c0b1d4686c114451d94c1ffa00aae72c6d5a654ad32a477298f25b0c4763a4bfaf355027467a47316c36e94f5b0c04dbd94bd87b7e01488e16e8fc8d7142ddecd759ebb737f74e34e3f3af5bc11d076578df4618e71b0ebed9fb67c8e3dc5a1af693cbf4788008951e23475b7be95e44fecdc89547a7fd679567267d3e732396fd2594829b260facf62a63b25df32324a2867ac06cc82ad601ac84648447552e8b7987ec23b3831b399946861043bc4615144a94641e4b1b7e9f3ffd08d96c1823e4047047f90cf158564a8a3382075f07046551b046e74fbe347ea8ce0db7a3c3a782cc38ffd3ddd279bafa71f7c083f7c6e96a898ed9c026e550000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v89 : Both (65,89) :=
  ⟨replayCase 8 1983 0x305162fc9f5f7767c29b63a376b2c9e1edacd4cf1fc772460cea6d0bb4f830750cbb1daec75de0c4918e0f6c87fe23793047538f7465b8b5c9dd100e5b8e3ddb21fddd2ca32600b5f6f446457da3828677f1a9043695d6b2ef46e89728d7ddd9dc1ed542ee56dd6d8ee8ef443459475bc4f6bbbc7ce91c9c6e3c777ac5bd764cb93efcefa6fe0f29080925d4d2ddc29e4621b5f774b63bf03bf05dfc96c1d4d2df0163fc9036a5b4e8fd4e05da02565e8f6857692c5e299d3dffea696fb9173063fe643f9cd74a97d9ce391f4a0c72debe7d13f33a4ba43fd7cba492ba3f47e014dabf430492cbe9cc1a676872d8a390d0238055156a3dc10000 (by decide +kernel),
   replayCase 8 1072 0x14794b244fc1607bfb443d62b6f0909d3d9fa88950621bafecc97f65d9ca22f1db38c510ec3fe1d3f2f219f179085b627ba43817eb2ca795511d6996d8a3858e6f00730e94e05458dd07b423790a84e0f0a72aca9126e25200a4db7e4d130962ca43d8db29ec66e7bca797a3b96d8a3b1cd605aae5be3acaab8e3396ee87e17f26661ea3e400000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v91 : Both (65,91) :=
  ⟨replayCase 9 1079 0x14c700ea13d424c8c7c918fc1538991d563c7f408e5dda5180facb40c1b9f460a86a16a200a2c94ed82461ca755621c469cc638ffa60f0dc90e6481180863fc4ece4e761874b4e1a2c1751666794cd8fdd1d8330e0e32cb8e8ec0d218a320a12c1721b860d263940b008738d0e74073ef5438c0daad4c7ac9a00c739b5b0a47003830eda4dbe9c0000 (by decide +kernel),
   replayCase 8 3244 0x14c7177e63aeb78f7f5d41b019bcc7b0633ac7c07883d03c9d3f603c06b51fdf939b29a32b07c48ae5364a15d7f68610a603487fc5188b857f1214f48143757b5fdaf0d098b2848e9b4fb2aa296b6b34252169cb50963b8b3a7834dc2578b51c28b64ee8299fa0a71c59d37e63e8b8b4bbf62996c58aae65f1a2350f98c2b274833484db3f2659a7cec56192f98cc6c45ddd8b168f094991aa1262ca78ef17fed0638b7585f62b1514cb94d3e2ba3ce579bc547aff5bc8a8aa268a192a8f3194f221e594b63eb4ba4724491895ae84f8745e1d3f5ecc391645afbccb9ffa273ffc8dfabb8af78caea8e1f453052d56e8b6d0795571eea6532c424550f90bc843da33f0693d2a7544775b0658848b1fd381f31af799d9fcc6984f1688047c57a8509088e530644cf1590ccf15e3fe9b8cb26ea8dd4e3135131df30ef571d0f8ae4819ef46fa571c93a67484f7954f7be9cdd43e55c067a38bfda18cb31dfe0d69e8ead69ca88d1d8848b9a0cc5666aacdfb62d399d313d9f5ff469f9a3fb29b469e458d2b2de3c824caa5672a8e8e0e395c35ac40c10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v95 : Both (65,95) :=
  ⟨replayCase 8 1713 0xf660c897c3026a65b1837dddb3df9dc36d20d67a0dc0906348801c6f6e368f8120d67ac9fc30885adb2ba15f52bc0960b8cfbb4d221775c535e4cf69b934116c71da9bdd609b4c0d19d3ac2d7cf9d268876f8e4eb5b608633ce985b9d19c2d8599c89b46c764c360e3f834c18ff9eabbd1164cd93802aec06ce57c39417c8a615d4b857ceea12af62397525bbe191279aee6bc8b812bbba01030cd417b95bdc2a551242ef75ee348addb8b80c435172ef5fd6ffd126449a08c5ee06381644c5f87b025b1254a6f4255a8fa1158cb9f812f60b8d756d10000 (by decide +kernel),
   replayCase 8 1774 0x627c9a2f142ea8a2c8896a97195204961594e984729d4b6f30bbdb47c09bc74b2ecaac5570af9359fadd785a32c2b69938cbc8344f90321521baa16570f7ff1860789a2c64b637179034f219b4dba4f730fd84bc4e27d95674f3ead45e1a7ea62e3f45afc81a9971ee3d93a417309865162acfadd9dd695cd76a2d47d62baf92d962ce2171a401d7808625f26c1b0ee61fabf4f7757e40cc3f57e22c1bbf4be2bdfa91233cf3731be08e5bdd5cc360ed1fedb162bde3b19df0248b81387cd59c60516d87e1fc7ef2b3c9ccd638ff9bb30b0690324671ff9785743b410e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v97 : Both (65,97) :=
  ⟨replayCase 7 1571 0x476382470d6354b6179f595d82b0bcce558a75b7196e1728d9a00538afa9031bd8ab2c55236a7f8ae09c9e2b4f69c4d11d979de949fcb3fd7dedaa52a8a518f2bb4539183f54132f159c4d59d663eed95861e9f2420f6a87b4a3daf98923515ee47ff23471e1638ec1d661eb36bfd536b79de2b54b51db7b06c8a2e77a6fdb4eba074531156ae63515d765e9b4feeb56dad28b7e74fbae33c1ac34d31a4aa77b06eadbbaed7a05622e763b05409182455a9fea084457281e117f702540cae767eeb3e340000 (by decide +kernel),
   replayCase 7 1535 0x826db657ab8e25ff7d2e5291b10d94ff9cba4d7c3dea417e6a1264a69dfa7bf25e5bd821b6937f8d10bfc732953d129053ccb73c459b5a7ec3422a548c4a916ce5fe39f817cf7be0df06e8aff04ff10294a3c838a37f31fe28c516b759a0db1396dd65b1b6d8ed3b65f60137f393f7f245bb8f71ffe10291467755eef9d9ecc1be13c119df023d3e03de31fb03f8e3d647fe899237f2e463ff3bdf038974c7df927cc45f408a4471c82cd17881ec76d68a444cb782a32ae5bc5e4a1b0253450000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v99 : Both (65,99) :=
  ⟨replayCase 8 1743 0xe89afba13de1a7bfdc3fcd63ba7beb4f5a17ff8f727227733b6dffd5fd0bff7bfa14639416f5a7e7efeaac39c18d637c88b35f7a7a7030feacfbd1a0f063849f3a0b8331bb812b0ada2210ae9eecfd7ddcc2f7334fbdb5f847b57f0d116f1ed2d7ded56af1fc4a5be74a98dc07c186afa9593354de9b051f54ee3d90d532dea3f69fb1b390b1a3d37a67139eb039e59a13c87ac3d3bf1ede3f908e7c2d4209af8f6f1f658faf1c19585667c4c2e0cfc6e84f7b8a599d170f01fde978f243da1284d9f33dcc17a846e0cbb5f1a7bdcc53e2ff463d33d3bd8ee600000 (by decide +kernel),
   replayCase 8 1805 0x639048ac2a9841acc5340631823a6c7c185c4a2d789643f7a788a9a2930ea7877c44b0893410e2ab6a864a4a56a8f466551324471cd664c84410b2117304803405ea1660c274309514f77a47bd2f7f6196a87b3dd4cc23f28a28842b857f23f067064fb3917f8fcc630b1211636a45e6549ee72c7220ed097f61946c653bb5c18922c5979e31915d4ee960ea188ccfc758ff5961395502a0c9f3008f97a883ba2642e0c0a52fa32b8d310e7e58e159198d8a40419ecfc198e67299453df060b02e4216eb1c994e8a468a0e53c6d454f78038333fd443c91450f0d23af031e42c8440000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v105 : Both (65,105) :=
  ⟨replayCase 8 3591 0xed316d3812ea082c648a82a01f285d61df9d7fc9fcfbcf5740543d61bb7b59dba62fcc57a103b95a95b8df1ab984a71fd9ce516d10946128ca1da72966981577cfbb117e6cd5539cb526c9d77f53604aec5971898082c7ed0aa7c259fe94be18ff61da96c9305089ea17546f5d128b5ba144eff85aff29a6b7fd369372fa4e873b44a2c78d13966acb07a647d74eba274ecb68b52bc3131b42f5ea3f80b47ab28b3b830d3b460a8b2204238e88459108509fee1cb7594c13b84543d289f4f274a5cca691e82db4a77b514eea57e03f1d8b5dbf01a527386a29c86d1cd191a94421fe399052fe39a305b1098692a3352a94f9b2dae9bea72340b4ac3423ef7310d0cb2c4c08d2ec7eefb89e32bae8a21089dd0fc6ee518e540c53be5f558a5b839c583a316c8dff9e9f4af7bfe1d9e7a54f15c7fa954b1ef857626ad3c57f148c6f5f3a593fa9bf08e731583a8443bbfa996a3d6d941adb1189b69484f91a6b926449aebbb0458d38f89341211899899c3426fc4cf339f7137e02b135d89c737c7b053927c6e196c22e371df3fb9631ba12d87f389e60770cabb025b8fb0ddb42bdf44ef17076f17075f96279fa8e60b78d455cfc2ce88783afa6093fd4c4be040000 (by decide +kernel),
   replayCase 8 3209 0x3f1192cb2c8e53b4649624d44396457aad1f6af76e98758402b54a19ec29fe6f26b14ce720a90fc43106cbb152b1486bdda3fc41bf77521f4aef5eeee8af068b186dc84342b0dec4b7b13f2b86a5a9454d3621108c7e1f791856f26ede4eca752c4e0cb26de429a625695b244d5836a0eef78fae4ebdf603cedcd1e3e5b7e3c418d2792419ba568a1593a3882209ba418ddef59ebdd57c47cddd85a2a72ddedde6087c8419a27ec4bbe1cd7fd9c67c85480e8ebe6454425b0290ec6087488bf1a830467c11c7f7d984533da395f5a9e70437bf0c51f7d0f32d627c61453c1da317eb2bf3c11736b1995d314531e1aa2b18514ea57ab49120d4a40a6c514c3671639be638c55b7a477a7750955fbcad1d135f7c35ec8638825b16ead7c4a70fcd790776e90bd58225fc118e65fdd5e6b112da6ea5f0dd4f7931e76e20c7ff96af7b1f229f9f471df795f0d203f75ef59f1c9298458ab4308ab11c72b5352f8bf0f593b46ea98870581308b02bb9821d462add92ac695b90e918c56368e2768ecc091ab163b0acd7f51883c5768c71d0aa30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v111 : Both (65,111) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 1274 0x1b6054850c6c418b2865e749d0bbe18fff6fd399a743831671cd394e0762b34e69e05dabdf0dfa7bfb7c8512b528a88a1854d971fe13cd2cf0c6697a7df0a44661338031408c07a07a30098fb42e15f319e9006f8018c1a0f954b8fdedef7bf8319913333d009a2bb312c2733def3704174423f9544eeeaa324dfac3dbf587a3b755edefde9fc2f4467fe7aea8e7ad92c3dda73d2256121c18652ba3e55b4e30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v115 : Both (65,115) :=
  ⟨replayCase 6 316 0x1e1ec4f243456639249342ef5d09b3f467274c0e3560831fc93dd130037acf8328c658150f326140000 (by decide +kernel),
   replayCase 8 723 0x36f7658347669caa65f7afbe414ab8754db0ae55e4e5d2cb2ec1cd189fbc20debe4ec4fbd7df2e057aba54880810abb1542f2706ff7277fdcfba313f0261edebc3dbd076370e8811171ef5eb2e8ded7e2c3f029c07a10fbb8968d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v117 : Both (65,117) :=
  ⟨replayCase 10 3166 0xc787bb25e75d3203a578116c877e6f86cf5bcfb0c450c7568ef7eb5327ffd87df7bb423946ec75f3245a8f86f45019e39e39a3e12cc3195d13fd352e9cabf89ca48d333e6abdf09d2490c6755f7449eaa216e6627e02a240524e36d88b420b7bcb7bcf38c2403d851f8fefcaebc211d57fa4e1b7bef8435e9476f6aed87bde758a3be00993da3afda2beab3e72674505886975ae3abf850b89a7f042611d961167f78512faa4399e712807b3d89d0fbba34bb0bf9df0a436db2ff0a27d7af3bb08afdfab6dc04593d777f4b78c9eeda78163bffeb947ae76db61405d6986c74be39d0b1ab3d38a57c24f7bb0bdfa9ffde57beae7747fbba7f2db65ed7ebe0a7f2afa9daa533ae35e2538ebe2e89d905282d6b1300111ebb76422048ed28c94092ecd58e00f7327121edb1003878694596905170f8624039debd39c0702f7007151bd8aa4116e0c2ded760c19bd17bbbefbe9ed377dae798330f60f84f6bbe3e0606143f27c2f07aae4ea5d2af74281ea5a16c6be2efbc5b6895ee1faa937aee1e5b98e24229431d4a3bbc020000 (by decide +kernel),
   replayCase 8 1962 0x172329f6e777f61a9dd51615b8c24b8ac4dd2f6f2a96f20044dceaf1bd19f483781afd2bb0cf01bb1815bc813af6e6e2eba08c7d866ced9029fd5bdd005cc6017cce125e214e2297c929800708923cbe30a6b1db37cdf3a013ffbfcd24a296dcfddf001039887599390fbbffa048cb651d24aa14bd714bca8764052f4aed598db56db3ac856596e88392245d7414272dc278fb349e5a949b92737737065f310e5c8386b5d16330722779cad9c88b2b4bef34aad5096e632dd14dd14601a7ec35848c06192a602fcba54405d516e5a6d9fab40ca6ded10cb5c15bcd2888b2f94e88bbe70b84e1e3099995b394f99f33cfc0fa43550e00000 (by decide +kernel)⟩

theorem group15 : Group batch15 := by
  unfold batch15
  apply consGroup c65v85
  apply consGroup c65v89
  apply consGroup c65v91
  apply consGroup c65v95
  apply consGroup c65v97
  apply consGroup c65v99
  apply consGroup c65v105
  apply consGroup c65v111
  apply consGroup c65v115
  apply consGroup c65v117
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v119 : Both (65,119) :=
  ⟨replayCase 9 7335 0xa9082b6f63978fa542eba2bfbc739ea61a215f4f2432d462a887fdb85e6a12499831022f33f9abfe24cbb8ebcd4e2c286c661a6133161042c89c0dd7bae94e35db38ac8f03105b6cbbf9f4b185765386aa44a1f344670b043b178df7ab1b99386c3c462d58bd2c5661f0fd8b143e82d8bf87c390d386b319318a28b071bad930b26096d525f1a17262d76726075496138bc98cb4d2ee5954abba5743de373dd7b88545aa0b13161e9b8cf096c5d2bb16cc3c4ca13a394affcb740fe05fa24224568671bd2dc6eb63470d99e8c168d0b2b71b8b1a634a321e28b1b33d189787abbbc790dac6f90eceb8d7f456b5bdd5bdfc6c4d17daad4323a2088b1d878ada89cd8e309a42b76ba06338deabb46d4259b6cbc98cb93a7416fc55696dc7c28e56ff196ccc585b3f108cb960d908cf4c18ad74dce8520633773fbf2c9136ce2df09923316d18b7a12d3f938990c28ed858c5c99387d8d6fff07965d4b3c82193e2cbe9acb774a124e81d992a54afe2fcefeedf7807045d0afbe188b740f57ebea57904c147d09f1ad83b7136df3652f76e9efff634cae68d5bdb212ddb45adead4ad71c83ffe119da5b21b3ff3d477fb69924b6cb58679668c4a33e15750e689be36434f4d66ac805c2d9edf18e99a254e5f19f57d6fc1c8529295fd5fb4fad34ad8dfff11db7bf097ebb22d4aecfe3d9c4b3a16a1fffa2ff83a2bc263560ce8d7c256d35a5affab26e363d66f0cb31d7326382483d36cf1b9a3266a3378e115bcd119a54dc82e121b5f1a2c5aef4674db8568aab4d465232da4bcd54674f074da496362b8832b381b1a8c709342f36ac187ceeb79a9c6969a0b559b74721e0ee99be169ec12c7747d9ed1fd33ba3d33d3d634748cb8d0574292421bd5b9def35f24b6cbc3c8e050abb604fe1aae43466a456562c4fad96f42116c872cfc4db0c5900569c259bb2b064ff427c6d931c5d52258d2e639f61d2abc22f846a10d442e868f9a8d69f9d1a92435a87ecfd9dca9103437ec3d97b705656c7a1fd35eda8b76a6d21910c3d7d19ef873667b8bfac1c5dcd6bf2b868cd18e56fa379cac87855c8ce3d9fdc73fb839b32622eb351ab19a47b50ceda916d366994a3b0ddd1d4322fa871a6a74afb072f1dfa5a4fbffbd550d9068b9ca353a57cbfeb0a33c3d5f6a1c35c721f8f6c9a55dafce642ec197dd7e1eedb6983ad304a71be1ec8d30f0f73a57d6d3a67e34b07a12d6ec159a48da434c03d33a4b48756b48692b8f38b5ce5a1ebbeb8690f64687ba1d4df968da43defda70000 (by decide +kernel),
   replayCase 10 4548 0x6c13daa9057c0b2b25908bb5b472d190d71474c7bab47176b520996a419e2b9f8db665264220b7531011d7fa7177c16b7e628452bda34cb8d224cc4ab8fcc8f0b9a3c3c4d45096959ec35bfa063a626ea429d7a0695b21477c354756f3d9a8ef0f7a56491d74b6b25b8157deebf57e88b5a264290b778d5bd6fdce371d6ff6ff498c838238eab7261df3df1d1046098dfa885f37c5b7755ec3f627b121bafc11eeb401d8945d238e5d1bf512b75bfbe6c9439e6ff5e212b5b8057278dfb71130938debee8bbc74b1304f878da8d4b739f39b32632489803dfec844ade90ddcc69126424591252a4c200c3b8409fd46e87616e871d2f99f21702e078578f82b10bb8b0ac0f88bf4a2da52c86222170efe94c3be7be6b0d7d1db260d46c1ac93698c81bda0b98184094760d2b25fc9964ca8a09ed325128b25b32ce0df94124f4e3161268290a1ed61a181aaca03655211787055f3ded45f030a145851438345e95d29faba32cc2cd451b74a15fb4acd6d6c428ea3bc7d19161d8c9441c685880a202be180ec9daddcaead5b8152b84387e1db4c10622ddc441e7bb35987e28d66c68e906775a338357bc4037729034f6e83b54b003e5ecc374271dd6df3d1bb2538e8d8cfa7acf8308326c45d73ff5e75d7667a78c8dbddadd92de18706e81aac0cf6c82ab7567acf7b1aabb701f1ee42e7706c933bbbb73c3e4c580fd59e1cbb8bba05f47566b06ef4edc926de1fc845a6884103ba0992f4816b61b338345bd3f205b4014242b37cb1613c444218022256da8e21826997eb70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v133 : Both (65,133) :=
  ⟨replayCase 9 3793 0x3b01e4171688d778fcb410cc131b9045809c88d40be571cc75dd0431f803a7f03692dabf0e6a432ad52c18472946beae9ea91aecb1bc0ab373ce52c3951317983bbf33aeac2e59b951c1abb0b2ca4459964795e381d4a8a9ea9a80b0d6057cc5b3db3d338d26104fc0ac22ba535a764f4e6f7a421c6696ecb0f93cee5d0c0896388aa48b8918e8cd6c0b6661e621e207ccd1518ecd3140cb488fca6e14c238c3577299e235c303b85198ec7427850fb6e91cb5494e2de4ad7fd817d534b792da2ec5fe65722b338a383e5328534a595fc33ddbd556304e9eaa925aaf358fb1b81f54d899c7b321c8d35bcd395e321da9610b84163c33bc9bc81f8d8618b7c731d1c76f9f83c7824828e1469d28c0f5953a6d943bb7103adde33a47a2cacb8c322be75c45a674a322f8ee5b1466b885570c944c64c5694c043c0494b2c7b4f264dfb3b6f701470a8a5930a63af43e0a08c5f33d0f95c8bdc25d18ad02312fe105d914f9e5f58ecae19a85b28c2719dd916cf5efc32a8928527d3ca8a38aa1af81842372a6a46ce61962e532baa7a056a056a065b22a8277b138a8ff98ed11d815029dd1593bc282faa37162aab8832beeca6caecfe8812282ac50492e28e2e159119ebb253a8b84710b2b7b28718718a2e5034121ba01e41c0c30000 (by decide +kernel),
   replayCase 9 2815 0xe52044b337f081bf84adab631165be7d649dde11b457b47ddd5b142a99e11e31df9be1e899837acdc1fe3f5573a38bfe9c3b6cb2728d34ce9910dd7dd85c28dd10d9c0eec195332db6ba3f3ee2f58f665beff639efd9c288427b5f093dbced6a3670ec976ef49222fd81401bf5a501b0f773a2c255d348cdccedae5fe72510990a45582893f765c041b12255ff6241c8784ae9ef99022da647716ce6229ecfd3f6358c184cd61137a99c63fae8c26fa7990917dd841b1227308825fc4f0745b2327de4f101ca51ac567b7224e9864596f30aeaa6cb699d74b698ebb2963955323708845af4b068eee793d5672def058d85b308ec666d7acdfeec1ee8377d3f301890a6ce76e8e18d70c65e59c9ee8e9eece3c796f0cca22e3f142d7c816f2148c408b23c7e8e61cc2c31b47634644c6f0fb4d8fddfc7f98621986ce6b20430b0f8fb87f87db28d5852a3b79e818e9835b91616102b6465923799ef9b35bb650000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v135 : Both (65,135) :=
  ⟨replayCase 9 3873 0x365aad6117fa639c696c0f89b9ebbf54b7efdc4c0bff5a6048469406506a96c4c0bdfb7ae6dedd5f16626bd4d01684650bfd5a665c6924e7a83ca3b158d110f1f2fe2799ef6b50efa31db97b5a776f0c47750ba03a6ab4069b51f1188828fa6d19339e9dfe44ef1a536affec988ee716894a422ff6b4cc6e20bf1bbb73f168958d67ef6d40c5f0c4d18346a49df7e84776eea0c60106386a118d032d0302554bded874ff0eea44ff5d5fee02e84b9518d3905bbfc159b7718d4a06385f494eae638dbd981aa825b0529301195fb2ce13f0572637789b9d178c420965fd266c2d3193d8d6ee7f98f266c2ae83a36ded2d4ac6220edc352971ea1b206a5215b67ce46a3f6ebee4aeff0db8ffd32da344d88428ff633ac119336a3135a4a6ddfe450e926d9d9096e63548d616b99363b570b5288442963119be178fe428787adeed557f64fdc90d0d76cd2c0c8765fa6249aa64e74db3a58d38d324fdded669ed422cbbfa4172384c05faf1afa33c9eaf86734bae99e99b8eee1ebfd62e2bf7234bc3ece6025d5b355de87edb3cd82d1ab989ff35f8b21f8b39281d8ec9c3ef52db7b7230231b7b3231d93d49efffeacf05ff56b919419b5b318183edeac843f2821106731cfe666de31aa533b1c0765d9736f51eb16dee69d6d575b76f55631a31769c62820000 (by decide +kernel),
   replayCase 9 4319 0x36c01d715cdcbcfaf28aa3a63a71e3af4ae08b71db8c11fe796e3040762b34dccddd9d57d2b5a02c69eb316deaf3d6c501d7e975ec6d2aef5cddfcba09eb63fae4beb44f5ec6b98cd11b7bc0b0adbdcb3ad00846b4027da408cf11d71f14737520ad3802711f374fbb13d9a9f5927b1ab8f2f928eb466a7211b7acae440e09f4d996f566531a7d373d5cc77d62edbe65d11cf5510c1be03a3b06f5433be1d62c84ec13261465d604ed6ac8df63604256acd6b085f8e6dc4281327016fd523a74cee1e1aa47c7b86ab4b915a5b8a7a31d6cb71b7a99835a5c3b556cbef9430d69c69d5ad31b0d6badaaf1878c086ad2f7ac99b141afe54cca72d7589e65896ba637fbef904fb4d4230d69aded323e474f091b4e231c7398814cb2b20bfe2bfb4fc9c0b3d376f4ea4f5b19fa3b001b43e88d8a0e9c1910e9c4c708b3ddbb378f679bd599594d7fac565a85470387c51fba42b8775950a1baeb4f5c7d8d01e28a160e0ffe2c0fb7a1d75fbe6ce5efa4611090041e0f9e83074f5517a151eca815a6d5078c1584e62f1ee9e2eade6a167a351e4026eb2c134f00877ffc1b4dcdc9927804fa6dbde9825695b1333794d7dbdfdfa0f1e82925663b777f897fef69c7374c777b8ae7d7518de99fa7e79bfbc75779898e31e95f448f0413754d483cdbdf141c345316d83452c7c841c11ff2194e9c1fa566e9f6ef6049f648c838adddd4d43033750c421b2c1aa63c218c113eade5fa4829b1f37b3ef59f7f100000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v139 : Both (65,139) :=
  ⟨replayCase 8 273 0x1b51c9d60d087de8e77da574c4774f48768e5f1109526d28e8438ecd519fde22dc9c30000 (by decide +kernel),
   replayCase 7 295 0x6d437c9c779fd3be6d1eb2eb2fc81c9c3ec6653ed7f7ccaf7753d3ddaffdbf1d6cfc747e0f0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v143 : Both (65,143) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 2497 0x1fa9516cb06bae0c50f6f958ce9ecc98a314614f86ca73ec193a52996005233f5862b05f3674531bf1e9fe03b18fc30cb026380dbe033d6cdbdc567851fd662851ff5fb282c83332b24ddcdc78556c26d3237f3497d3e79a2f9efc5f37bf1cfc37324eb1d6f7e8fe2dd88ad76e3d3edf376f4bd3ffeb2765ef9bd39c0db3e228574c52b7093df8ba9bd29fa7fd677d0c015d4f9c8ef4ac33b8658c7530992fcceb3676d7fe8d67128edd73788d748dba6c96147adde90d4d7c8097c8adbdd3ed8ad7347e18d4816e17ef160022fa7b9bbd529310644ba17c4e5d0bc31ae7fc9a3bc811dcd3a140f4f34238a1d62b7b06eeaee4f5b3e34b90f7e1af8d3f935c8fc1810a3f35adf0d23cd7894e529d6f868a7f68dd4debdd3eff9d6f6888ec1deb1e2e953b79bd7a2bda3753d6653dde331ba64d41edf307dd30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v145 : Both (65,145) :=
  ⟨replayCase 10 1816 0xd9f48f19a81877798cef9dff308e841df8cafcefc1c08ef51ed3b99fe2ce6e30988cf3b8bbef1d9b5c84b4734b6206fc56eac980a82332dd192df3bcd14203db5b4e05aaea1ef9c704b38223033d0f5db4f596b5496724cf9d1575821a3ba8e8f786f7037847191ea53b65a6a7fdd18ed18724747dbbd3daf8693d332cc6713f45783b46ee4dd56767b2be04668c03b5be39398ffac84ef541d8e843e50b5f949eb27724c6bc6bd70ea3f07751addc7f4e75378389461a8cd3016e4eafee4faa99208e238d810a7fc4e7a308c4758640f5ded8dc777a55a1389e5073e4fca07e043e920000 (by decide +kernel),
   replayCase 8 1230 0x367ce96537a67a0a188800068efb449ac96b788d66ffd9e9cec5ec19b1602591e429b5b8ca431f27f35f11b79089168cf6e3f4bfc51e0ec85b80c9db1c676ee3246e2cdc66153437d0291f298ae48bc6a40760c51d137f61370a6cc76f2e13592b221ce3a3b002404f775b24c2dd1cdcf663e4224aad8106d50208735ab3dfd203a38f6b5b30923e2c59b480463161db480813b944ef3acc51c40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v153 : Both (65,153) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v169 : Both (65,169) :=
  ⟨replayCase 8 2116 0xf909efcb208ec1bffba3b6ef1f97bed1dfc958de0cef506e47b2353239a83a996d34a6d43af4e6a07bdfb991d835d7836a64763b6ef509d477e60b771df982ddf732dd80f71dd0fb76186a6c6ad5c7bc7a753241acd0d8e7a981db973135cfe2b3c25231acaf7e983b14a35fe67733f436a169d0e7fbe1733bed732f85ccaabbef720706edd41b4ebe388ae9d1e2b78f597b75f0aaa14d0d7eefb387f2b8fa8e603ee49c7df6b983edd6e4f66adec92bbfa4be16f2bdad1d9e1f7decf6f441bc39f969d68dda38ee8df897ac3a363a23987bc306efb55c3aa7527bed406d18ed0ed9891bdb6f680c9076077236cc75df95fb47b4782b22b1ed5160a8316e3c1a3a2ca594b05652d530000 (by decide +kernel),
   replayCase 1 14 0x3e420000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v171 : Both (65,171) :=
  ⟨replayCase 9 3238 0x1e8efc6fa4c7db6f893c173180f36df458ed01a478228fe080925ba1361e10ecb64367831dea3e084579324c31243556bd6278ec69df0925426315ae49a412855b379684702c7093bb6db28c62770883955308e92d565f492a45daa1f2bf5d5a688cb36db55a5261daac24d35262ba4ac89aeb5093934bca0c38c1be2ddfc48bd75a26ad6b2b9b2bb0d350831713a540eb0421df01d4ae1a8466a5c2555efe1c6c4c6976515693693be96434fb5cfe14565b0032b8fa8c6c7518c750765157281b983300ad56a0eaeb49b540c89c47532b002bf96f2f561e03d3e07653b29f0c7e5bb63d94b6272b1d963d9038e3b44ce4ee4cabfb6c27629ca4caac830091d7a64d6c729335078baaa24e45bc795ca26a8f16ca48ab56842463bd66a1dcb6389cd500a728eefe7c71b10ccf3da79cbb4f7b84096fb46d025b0353182a8234217a1058e1abc7c07e93ab57847c318dd7a9672ea3ebab419bd7f21845f1ef5ee4c26bd044c2ce439c6417e0e53ce4269a930586153e5e9c9a5d764b2df019672abbfa1508706dc5b6d990790cf726d8dbbd9eb21e430000 (by decide +kernel),
   replayCase 8 4440 0x3d39b8ae630af0829cc154f800c4378731b6dc7cef7824c8e8cc74569e07dbc39bc6b1d5b5beb5eb64f03aa46cd67b7cc10c69fb7a2a966b2ac85d6cad4f5956079e182b3549d94f2ad14889222e8aa14f698414c93da6ca6aebdd8dd8520a9024b02cab6f05c80bf87d1545b4c9ed319365b46e1b232dd56db6f7545c401f246e037b81dd563c25b71757187c3ecad454c7d65d96d8989e1de23a4156690ae369bb195c33b5b486cb1de9bbaa289c4fbaaf70687069761f1394ccaa96e06c4e0c7bdce2bd765a19ebbec2efd6a675afb0a7a40b8e5ee0d6d9e0562cbeeefa268a7b643778531a7730b454c7d95db89f91913da2aeae6998f88c8856059f674327318f066e118a6a43701ef73a63472933bac6c3b544c6ed55d52f61462d3b7b8b3165f3a43816637bd85d7bec28b776f9dddef90b4a132f60cdd6fe5ac6d3228da3176175eed1b2f59bbb487e34ce2cdb8777775edd9ab023c1ee00bb607d29ad6f5e62c8476f089b748210844ad884da747b2dcc65bfdc31d4680bc4edaebde7c00de6997d71e00c584b5d53b77fcf800c8924592d120e247a3ced8f7fa845ccd92908954a6a95b9fb0036721078035802b908cca53f59ce3a17cc9e4d3c2104e906f01c205569aad1550cfd855b3d252b8a0df617a07c9bc56766b0c503f84be21ebf08556e2c30c5c7518dd4a27903002ba76993b79a76c8b5eeb2ede56af462fd5ccd501223e76e20e3ae20851fd03df910a3156def579037f3e1aab58fa8a112d92b3092a8212ad0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c65v173 : Both (65,173) :=
  ⟨replayCase 8 577 0x1aa6e99e503f7bbb8201ce4bbb701dee7260133391d20571df7f8b5eefe1cecccfb4543ae93be50104d3035180461a6566addfc7b151f2801ae03a5564855f345c578af0424d57d180000 (by decide +kernel),
   replayCase 7 601 0x1aa6d94c0b8bb6796f500017796c200ac0079341b44b570ca6bc66f63ad8a3777632665de51e44f06ea0737333ed71dddde938d92b3c478741cd66e6b9ef069fd12e8c529b834f8341b2d0a0000 (by decide +kernel)⟩

theorem group16 : Group batch16 := by
  unfold batch16
  apply consGroup c65v119
  apply consGroup c65v133
  apply consGroup c65v135
  apply consGroup c65v139
  apply consGroup c65v143
  apply consGroup c65v145
  apply consGroup c65v153
  apply consGroup c65v169
  apply consGroup c65v171
  apply consGroup c65v173
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v68 : Both (66,68) :=
  ⟨replayCase 10 4917 0x4413346d75d77e5d14511c9b234b24f2319f9732e64c2bae9f605e7add778fcf04c56febecd4c31bca9aff7d0b3aaefdb02b2464de06d4854789c553b94934141760504bcca8a132aeba132a159af63942bd5b66f25051a7a24bc9e9c36bf0aec14b0dab21b0da68492e1410089e592167d6355f5e3b3a8dfb89209d9bb03efd4ec00a01753a69beb4ca32a6b4c2468dfb6254e0a5e1888530f914c55d1089d07c08ea421b5d6a43b0014c312442bacbd954ec57e5d1ecda28945765452b1a3c454d7b561591e90b23b53616d4e79eb777a777e84bb39d1d5c45259bb3fc5abd9551b88b9640b72b1757bdf4b5c483af4e94b192a21493b313a5ee511f040d4830e0dacea62f5de59b2f96d7b1d7bf7abdded5d049c288431444b1147a5bb372570baf4273a5b4739645a1146fd048bf225b9b12895927e91cca8bf3f27b1e895f7e80d8fb2b87137553db5f04bf6e9581bf68b1d30fc3a74b8d305c44a32e0bd7ad712e7ce2a2fd08a61c72fa8921b89bf4b57865188a6c389e40945f984f51b65dc7e725a491684272bc61fbc12b89c14457b9abbf38e66a61fa759d51684272463138c5789b923704e0d77e6069b4c348b48dcd4c4d3864427d3b0ac10dcfd2a7bdb2c6b8cea1413afec279fcc1358f9ad31667fe002c37289960dfbea141fa127dc64cfa0336e8013acd47cd7c395fc9a7593bea9b814573af9f6583af32a27b1b7b4fa55169747c047387368b31a798abccfbe7948414e6c91ba92ba3ae8de7bc212f155985ecc2573757bcf35205109799b36f1bd983347617c7169175d34fe4f7e3aea35d3cd658b369a87fe007d5d637e1051315570425cfe1b8270ec3932b8fd82d70000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v70 : Both (66,70) :=
  ⟨replayCase 8 940 0x3119d127cca84a5e504276aff43430f2bc1050827fe767f895753b58f04245886236cac2829d9ff9d9fd862c795eba248d89c856da0890523650cfd2976c756bb4b7b4b2641579cec8c1eba949fd028e0b254e4c416baee4732d9482af05d6d607ebb91c4abfec75c3b656774ddfeca12dd738415ab0000 (by decide +kernel),
   replayCase 10 2923 0x12bd4032bcc4c510f2d3549a1b9db9d828a559a28dbaa92d36011179c39c11a2833c73496a40d748d15315756998a65e3f978e0b33a15a5bc93725a3f2721daba64af025dc3ad1e41208c85fde5bab75ce0cdc3b30b594445c4f93426897e06b57b5ea0cc15848f6ffb7f9dacb649b0a094b86dede5fcdbcaacadc8116fb7f5d3778b996cb4144b58941596673f41fbdaa4a5435946f529283f3b1478da521f7bbb1f0454abfec74170dee8579a1b9c34be76b1fe43e76a651a21897fe4e7faea52fba2fa71a16ba6581faed0306c2b6688bf59a3da466e257fcec7fdc0a4a51ae76ebc79414a8ad586883f3b695865c4b2929296eac7b74f3e43948f3c517651e668b28b067653ca1e827dffb9315ba33276038f1e684fdc1fb803d900e84d86f85de18dcab5e3fe97a92e1e5e77be6762c52a997b19c131788e7dcf827f6ce23d6e76257654d2f233bfc148e76b56c625ca763a0858af2dd30958bdb43b6f28ae76b4d073cae856f4e374e6420000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v72 : Both (66,72) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1659 0x138eec4ff61b4965ea4465782952d9897eaa9557b1ef92e8a56911ebec531f5488d63a894e73f5a4b2fafa8caea4a9afb9f9195e476ce54cc097b48cce4dcefd068d65660b144ad751562d14ca5a1208a2296b84e470422afb00bc15c31732af6cd115e211728892e9ca93b3025d792d48bc52469c1272582eec897a9334c15153f3da3fe48b305d1d0428a59891885257791a472382b4d9a7426b9d157f4d8fa0a47f62696b3763e53d2d32fb0f8ef26af0562c9b937de36bb1f414af99cbafaeb4d7de25aaf2497903adfafb62e3e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v76 : Both (66,76) :=
  ⟨replayCase 7 1160 0x104eb9c8f3cd1da54ba38eb13371f0d9075698f1a5e7f6a94ab42be4461378b874ba61a839743cbbb35e688d2ef235b02f17b58637129b66974d14ead8d1185c2e05a5de073aa1bb2178e1de4a2e1c71a234d68f27ec1d60f342523919cd2391b1c84a7a506d04fc853a6dfbbc36d43491369af3448da433f79a1291b91bc6681b313538eccc6dc9c5c919888af12ceb230000 (by decide +kernel),
   replayCase 8 577 0xf246c5223c68312fe68e1bf342fd6de60454d99895fcf3422bae3490605ab5071c110d99eb739fc8c15c899348ae6a90eef7b4c44c354060ac540e6ccf6b8d5bd487b5cc1ab73e4d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v78 : Both (66,78) :=
  ⟨replayCase 10 866 0x1030d94c7c389f0e2eeaf94d6f13a31d0e2e9e1cbbf4f5ec1a21865acceb1bbcf871d55556518193282c2490fd936a64c0d6eba218884a165778e93a37be3df11ad9f921b0cd54f5f2e9afe1060c9f155b50bcb5311e5cd36a53521e7e93f5f5fb4f8287f333b284a1a9780520000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v80 : Both (66,80) :=
  ⟨replayCase 8 1421 0x740c98fb2fc5b5b60be2dcf2cd6e51a9809930c312fbf3af59d53ac99c229e11adcb8b4a3a368d28ca31fd3c9c8f72ccce1ce255861e5c6126a62c7d12ac865ac8a1bb3ca2c0ff298e96c0284c5ecfcc89bc50a3b12b6ea1e2d79ff6e1f67ca866665b595ecae55ad615418c77ba4cb93263ab22a5ff522cee740e375a8db5639b7adb663d6d8cb804aee27ef5c7be08ea29d0bdf1f0438cc130995082688666e25cdaff35c98e05a82095c9d99ade5765a0000 (by decide +kernel),
   replayCase 8 989 0x4a88d315983515694d5ebcb167ea71082a913772529524f4e3f370f460f09e0082664032f303254ef3de7653678b52b0a54662504cb05c261cb27368b95163dcfb886a20dad46cca678676658e5cfa1b30ee181ccca6f6c22093fc7b4b878b53e9ae2d09d836594ea2ed63369a659da0be9ed8f4ea2374d7f6166b70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v84 : Both (66,84) :=
  ⟨replayCase 10 2579 0x10ad210c4651d16921d40a569eccf9e2cfae8f3f7506d1b4b87d4c15e4c6854b254b257e5aaceb57c8e27e4f485eb6982b23144cf9831f32887927bb05d8b2ec5f13f13e8eaf79257cf9d1a276fb57ebdcf36e7df56b90ee17661c91a339606d6d8db3d7ebeba39aeb68afad4ae9ce34e3e72478191a77825d5412374e67ad3f4bd779e859f1a7312624779ebb44edce8df7cbb730654bfedecd411169c5fa5bdf3a7fdaa76e746bdfc1ee5a8e9cca352b422db5931c91e18e8ced169fb2e6a4d50570ad0859f38d1c2cbaef3f7506d1b3c1d5034570bb16d222bdb9f90e901042f11e51d417028a3d1ee6914794510f5a6f433e94aab40cc66ccbca2899173908dc856612ff82753048ab6c28168ba768a2edec8a60d41de8b354495cff777d222864544b497eead06edc085a2857105ddeaa25c6bb84924eff7538b87f753450b850000 (by decide +kernel),
   replayCase 9 1460 0x224895714a285599ea912a9981008ac791f1c08af8b8f8b20cb5f005eac1217350e83ceffd8d1a443ecc0a9cfdd41b4615f25ae60a3563cf3022ba41e27cfbe28e495d0459907e3ae85e362d3305c71d93132ed9e95773048cb566eb63264b396de46ae6c8c4cf32c49991af4454f20a1b035f24609916864b3d50c96979551167977b8737679b9b6c10e900da692a3aabf8ec9af2f676ce9de51e5ae8f0e89451514bbe89a8ba85e4f068d53a15c2959883852b31dc20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v88 : Both (66,88) :=
  ⟨replayCase 7 546 0xed315fcc49f3f169a0857bbe29fcb85073e209cbb9ad19d088554ce29f717829c717ab1a32e470227d87e6de1d13298a94704d15db58dfc802c53465a1c498dd2309a71c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v90 : Both (66,90) :=
  ⟨replayCase 10 6354 0x2a42d07c3c2e34dfb4654a4c6277c15ba4208654444ee4ccef314c58fabdaca599514ddaa4e628e6778e473766effa9abddd9cefa5d3ee6fe069a7596770a2278253ca127b1a0839ac5e024d39953affc7783c429d3f335b2d37b1f1ee0fcd72f5c695f60335ccb65fc1562094c93a8585bc156226eb8d30b07e89e34c1f62597f7b044a4ba9e8412965c4a43213ae7633bd94454ab941e82ec3a90c4696e004735f37f82b410619da04696a5b946654741597b4836a83b608dc6e650ca85f9f130a741a6f3e8d2d061ec0b0a431a6a96fa4d82b541a7049d97693eb6d0792946bc14c30168b38a8d52dafb0645a2c8213eb184fcf941fc1b573c052a664d5c6b32098ecdbc61a12908b98f21141fcc97368397ae53cb362f82c9f2f6bc0b6176166ae6fe1e75992fddd9bf7120eae3416a54e271e792d06d63ecc54b414318c1f6177f58170f291cd99152ddfd53a3696c92e83e5b6b326f6e64086fec4b32713c273231cfc5761b7ed06d77be42a09ab94d5b2684a341c1ed341128d3c4f68449f8ee18d410bd98d50763b41170278f24f95e83464f9da834de05e44a257ed34f437a994d78149faf177f3206834eb6086db684952cbb59820aac9524df58c304a426199913a0c6ef21b45c92d42703c25aa0e74931a830fdfe3f8591a0fd62d0a83b65f4beae16b593469b5045f036862db22d079e47dc81c1a83b92d3d1616b64599fdfed1608526e86cfb41e862e644da82a0e83b65f4bb19f8aec3bc4d075bfe7c0e646ab3531a8ae556a251a0e0fed03527a616afefcf8d68e74d58f41fcb0d448b992b3a0f45c17f967f955c6f1d9740b4d06d90b9fb6613cc541ccbde34c312eaf60f894e927f604214f45a7c3da882538d0399332750a6f13a0d4173f507992e65663e7eebeda4521909b628d67eff52195a237b218d2359f661486355949909748d67d870bca0fe21f58a2d355a746d2c8ccbe0ab48a4324d770c47305a42e62e6f86294b23989aa5bc2bcfc5acd469a45a514e426a96479094866ca5bc52195926d35c4f41c14149bd43eb1a0f5d7fb667989433bc7b012f50712d0d41eeca65e1e15069d069e644d42de747ffa0b79c75a6b8e640000 (by decide +kernel),
   replayCase 9 1639 0x22c5482947e00dd072c521cbdcbd7314fba283a420a65cc5525074cdaeceed9474cb09d398a3e00f1b15edd0569b97bc1565e99a0de3141a9395076ba58a668390bcabe83a6539458c9b9353a0e4326c1654af2d3279372a27fa1683fed29d07314a95fe844ec2afe54086a418ebcb0afe4493b8d63a70579136ee34c563d48de4bb8db0141d0795225cd39fb3f301b1fe50a1b4106c2a5b1f78f399731315a677af4218963e95c341dcdacd4962e6b7dc6cf4c5069c4ae307e02a72f098e5ec7d8fbe0141e4b9514e279964610000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v96 : Both (66,96) :=
  ⟨replayCase 9 756 0x220bb26af13a6b3e279d637f789934ccca6a638bb98bf3a9980afafb893b2f9f1e6844daa594ad29698a9686f3f568bb56dd843b459eb3d768946842ab595d915bcef589c6bd40d3504a32e38e44edbf03d2887b8981381d1ee3016534cc60000 (by decide +kernel),
   replayCase 8 441 0x4610a9032bd78be4b789f3f2f9503070f61f5f574d37948308768b3d67a5c5234fb4579054cb31252f22f4ca9e64e39de540c2a884a3210000 (by decide +kernel)⟩

theorem group17 : Group batch17 := by
  unfold batch17
  apply consGroup c66v68
  apply consGroup c66v70
  apply consGroup c66v72
  apply consGroup c66v76
  apply consGroup c66v78
  apply consGroup c66v80
  apply consGroup c66v84
  apply consGroup c66v88
  apply consGroup c66v90
  apply consGroup c66v96
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v98 : Both (66,98) :=
  ⟨replayCase 9 1185 0x1c28d48c84d6afcbd6b98f96862419f969076ea24c8eaa66c0c9312a2d6cfdfa09e5f5261cfe1f53c488ba16ce24b69743872faacd12d2c1337d0b05ad539216033f9bff2bf50ff54fea9a88bd34f34be8e5bef1bd3645e7c049605b079a03a8735de179f4deb8d91afffd9502534c945d5e534d1d09967f2bb338a8d5cb23421b22ca24d2fab94f0b57246d2f12743656599bea40000 (by decide +kernel),
   replayCase 9 483 0x129eb4a2e14cfaf16c0dab9c28beb53c795e97a697d2ef167923b4bab8c0aa4e3fb5dc282a19b10b8538fc684a5525fc2a9c2880e09e2fa5d7a917e140000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v102 : Both (66,102) :=
  ⟨replayCase 8 980 0x586598bea1d1d7fedfeb4d659dc454f3bd5b1ac899dd3cef7e59796e4b924a25f2496871de7a3687c258c657bb25a34c9ae515b61fc64f05311761a358c579bf59d9447509718f8cea1c865c8c8d98ee833547bfe622e312e312a2941acc25d0fd1facef4d8b75f724bc67176c178212e8f0bd652484f68d2d8060000 (by decide +kernel),
   replayCase 7 374 0x13cfb6eae24233e36b514f257e70cf9c3af3e9eb16e22d9f1959b5e6d5dbb1d9b86b64dbbecdba7990836ea65fc0d70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v104 : Both (66,104) :=
  ⟨replayCase 9 2451 0x3b604f8d5914d7ed60a3c928ea3382588269035ed726b70fe5b9ac2d6643edc1dac6ae1c91b88b47c3fb988b4543326642b478d8865d18e1b4652c7354a4e3ec94c3379ca31ac71a2c348677417d9945afabb9bfea5d7e378cca1b48b979bfc67e080e331f5139c8446ac27d466e6387997949740e45e75461834194596506a751f2921ca4584e6464eb35091f0071f756b7321959464d87dac61b33c845c57d8df9879bf2552dc7da82d3e88ffb8640ec26e6770cf5918392791ff68ae1fa97ca5e331899458bcf5090ce12af6386b12641faf9a86b3a0322f006c108ba31c70c67cd526d526d39a67e82f417746e3f794ad68cd576be412ffb4e9f1b4fbf6bbdd573a092226a0a656106a18b950e6f11748d85c4e8145f5f2c9e91c302089c9f1aa1dee14d7c39b7d05df7c71265ca982640000 (by decide +kernel),
   replayCase 8 635 0x117ca88862516b61234509942814223274f2ebac15855e8d95d35d182131ae312d091242bf5d0d5c9189064523afd95e465cfac886c899674be74305039b1f24216de41219e74b08d960a6127e94dd60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v108 : Both (66,108) :=
  ⟨replayCase 9 1689 0x4c2ac7cccc43d4a1cc6f8b694b44c7be582b41975a6a269741b59df3bc192286c296f3cce9f81f50142ee352623f50943616ed741c99d0650f7377c73cf56e6dc2a55cd5599283329d57b60bd04cbaba98c59d22c869a3225af789f6d4cb9682c2ac19da94dd3750a7713d63e824e94f7cfc0ddb97fc29b9764de82722c69336c114d47335b9eb171d85ca5294bfec2613335fb3d8e729577eb165db93a38cd28171c70cce01cb0be3e8251e41171f6b5dae6b81d74d7e8dd345ef62f729ae07a09467ca09b165ca932bb2ebde7d53992fd9970000 (by decide +kernel),
   replayCase 7 964 0x230f0a8ff74a9325f21787ca98425cef9df0abc314a9f4f7c00a64d4319e04b4cb21c2a16d4a3d394980d7fa1af936cdf24d8be5ba66336f0d3c5e4fee86af1e658f0d7f6494609995f2c5cd4f4bd639e72c157abd7524747e3e7962fc01b91a963c8d878daf28caea2f9f62cc72d2f27fe8949dc5a84d1c50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v110 : Both (66,110) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v112 : Both (66,112) :=
  ⟨replayCase 8 1505 0x433384589b0723745422482f6a436e7f90e845cbc8435145f17f212fb02515ac118a21878757ab4ac88bb021288ae32582928d791ba63fb9fbcd7b86c30289fffa416d18c512df7153b9e8a268a52b56168b7d13b43c6052ca2bd95b53befc60875a75ebb02832ce8fba22499b2be985d966c5cf8eb3e4d9122b4c325d085a1c5df03999e51d9ce5153574313a84ce09f3bc92153c81e40c3fc847285a5e09c73909c5dc2bb6b8744d469a5cc7134b95f64964ed7289e26e3a5d7e420000 (by decide +kernel),
   replayCase 8 1569 0x45f2a378d986f9a6468510c412963d21e94758fad9e8c6e76439a4590c6dfd42362764348d8e1c02821125cccd116c1b52bda23f38069ec40f02b57bf0431a241b4ba6eb5a564a3164342c282b0b71e4b04596b7dcb2ec141d891d0db422a1badb927e03f025f7df1b6366d814faa75754c9305234043e6041bf5d8d78946986cbd8f2f7c33d2016e4b1392c60f7b709c9bbeef1d643bd86df79e0380169e361965c370e0a0a9dcedfdc435259b79e0675fbe1d1c2ec41b4c7820fc21b82823efb943f080000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v114 : Both (66,114) :=
  ⟨replayCase 9 367 0x209548345c15f5289dfbe4706189170b117063ef66831444b771c7341a2d39f38d40ba7f3de83d068b82bea513850000 (by decide +kernel),
   replayCase 9 306 0x104aa46d383ddfa776739db09c1cbef91c19b505b150584e08635d3d07254e4ba0d792c95bdc60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v116 : Both (66,116) :=
  ⟨replayCase 7 307 0x10c8a89499bfe85c90b13784c7424b2effb985c3a2112fbda75dad576a7cd5764ec38650eb9da0000 (by decide +kernel),
   replayCase 9 420 0x222148563a132ca328aea3194c532ca26c8e792e596184db582ede3cc9a1a4d4ef8674085da2bbb48275e0ae6ef6af456c9e79ded0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v120 : Both (66,120) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v126 : Both (66,126) :=
  ⟨replayCase 9 2167 0x1d6e90f83bbdb1d690a37de4b3339998326c9a8baf96afae4977d9377335fbccde0c766331a09184cdaf724bb5266bb362597bf61bf79264d0e81535f43a066677333a99abffa6f45ca88caf3355dcdfd403f05288d8f4b60ae000a909afddce509a591e4252121dc10bec488ee0e820bcea1d048d8ffb056306bf662f086362d16433357f6152928a3331a66d0065bdf306e90770f4778324e8363df2b39e820a32508b33f94b33e40f2923b1c8f2d649a564bcb5e82de0bef33185e52e22999ee49b89b0bb61f29f941d89d282c6a2a6fca1cde2c6a275a974a09ebcb488cdace49d600d6ea3d72c4b2f3323901c768bbfd1bdb70be67e4a46cbb9d36277a076861fee2b2ee28277336d0ccccd970000 (by decide +kernel),
   replayCase 7 659 0x5645b9364b25d0cd9e9bf25515337c408ec04f93365963df3e50651aff8631e22cd21481a51b0b4ba3966c2d05616596397b24d8551096a8a86531f22b37d21994d4850c6cb2dc9ab31484f8693724a8b3670000 (by decide +kernel)⟩

theorem group18 : Group batch18 := by
  unfold batch18
  apply consGroup c66v98
  apply consGroup c66v102
  apply consGroup c66v104
  apply consGroup c66v108
  apply consGroup c66v110
  apply consGroup c66v112
  apply consGroup c66v114
  apply consGroup c66v116
  apply consGroup c66v120
  apply consGroup c66v126
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v128 : Both (66,128) :=
  ⟨replayCase 8 1296 0xae44daf8fd8ffedded69893534340a099eff73b1f32b29fc54c49b72740ce824da211a2325a0966a0907132de128e2e3be5871972507192897f1a32c349946c310f88c5cc9b59dd0dd0b652bb5dd8955a610af5a14e8214ff9d44e1e9459c8e0f8d24c73bddfc393e1e73a40cbb1052ec120c4ab72d8af48741c2b92ab93791335cdaf21f26f0d4caba7c4f92755dacc94d18e9c3d7d44f0638fae2ff0fa91ca91c0000 (by decide +kernel),
   replayCase 8 651 0x11791b087f804f2584563d78c4bac449814fd444ae2121046e2708560aeb05789262625d4194e24995897504f48f481dbc5863b35fe86be4293458b1814ae15032a1ec40c8ca7388f6604baedf0dbbfc9a50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v132 : Both (66,132) :=
  ⟨replayCase 9 721 0x45ba41244a2108aa3b28974b6a947abd08b85d261fb80a275f5de277ceb41ae611ae308c54f5c5164fd209549f703a2b48b8d25a0ea4a9341a5b6290576bb2ee15c09747b4576d1422177bbdedd5897567483812bbd122ed1e830000 (by decide +kernel),
   replayCase 9 430 0x1676bc8d14ef9042ddfd520e905b3d48dbc82d6a0af236f6af3c9d7a91b6f192e74aa4eac4888b2b9aa55f1f25fa77ee0288ce9d9abd0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v136 : Both (66,136) :=
  ⟨replayCase 10 4417 0x44135eaa46bc32e8e75533acdf9d46bb323ceb95d997a7165932e61b0a0574d7464fbcb120b29f076115f47afd3f6da8d8da3c1c1b529e110dacceabd1bcb946a384ad4a7c34ce2365d5acbcab67e63a1d2d22ba7f2c6b9675d72ea9d2290d38944b16a864c2ead11af2a4c3414eb4f41432188ce2bde58944fc461979395535c28a509f94f32341a3e0bc3f0c4d05f6a6bff0378663415f3e87f295cdf7d4bd1284e7d4d184a1094335ae9a219ab3273f5481bfe3521bb05902fa4e39afd2979505d00f7b79082d210d0a70d5126829664457dd9690d52494ee7c31286b49c4f35a48b5e19f0cd694af3f2f927c329ae8efff2127a19a45a8626d6014e4ddea491494dff9c6252de01c8712e37713a3c792bebb5ff650faf635f63d41dc71c8eb85344b28732e695399585ef632bf6559b4ac4d7aa11ab65926099417e764b2bf04b36566f664baea3754627bf68b37b5d5cceae8f24a155623ca0bec768e88a8bcde3fd958c73f77d186994d9fa357c24bb81a5995a8f4d039a126a5a12832b1d83a7acf9af359f77e27c856d9344fc85a010d6759050fa6ca1d8d360b3083e2ba52f2cd49a6b66bf589dc0c12f07864c6d51998c215e1ed397960a189afad58ae8bc6015eefaed780b78235baf8c570a5f4343f15c3f4feaae0153f5a2572b7821ed74afd10e057825ef2e7d697f0178228cc6e968fcfbdd06a8cbd9af49629332b9d06ae53499e1396103d05ff47960e844e577247734f0479bcec38be37714adfa79c675d590000 (by decide +kernel),
   replayCase 9 3121 0x1794884275a8f94d4653c0da3143d45a1165bd057113d5491af66f7b6c59f37417b56ba3d34ccaf9618cb0be34a3cec5ab4d745b428fedcee437488ff6ba9926f537ee0a664acb0cc12e82377dbf8c28f8282460b432512ffff6d21a4a6a36e9f5ed718d74916743732f3032ba8a6e1aedfbd60995e4762eefec3339eb3f5a51e3492f4feaa7c8aca0cebaf32e8f6d8fa33f5b288732badbc82dc863618777f983996d2de4dbb43996dbcfb92675439daefc15ec659e9fb2d2567c517b5b75b8cdb3d95522547b2cf657a7e5d6c88e014d2d2ea48fbe8c199af7c356516456bbf86973315a2192d2a22474e10885210443e59a2d1cf2836747161f2cac813dc643539b42c1d6c0109525fa2cfd6a83e86652629cf0fd4952787ed593c35710e65acc549df4cc569665b57694f7fd953dc64b892fca52ff2e2c8e59468aad2cdda6092cc2f661392c97b1e643c3ec72f6015e513e7df16a0a2f62e34b16f6a06493a64cb993249a1331cbcde01512c9aa1f031e576eb7c849914508b12e7a1b0c4a650324640c60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v138 : Both (66,138) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v142 : Both (66,142) :=
  ⟨replayCase 10 370 0x3f53549a1b7fd0948ab994c70a1b24c202594b322172dcd0da19e5fb5fd63f8f934307eaeb6ceedb11c25fb797ed70000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v144 : Both (66,144) :=
  ⟨replayCase 10 3267 0x11258dcb8bf00af98fb8414efadb57baf0f0d37f071aaacbc9857b6ccae2dcb63b84514d860deaa1e94a52595b3f7479994f08af638797125bbb3d45dd9b2fd45661d144c88b26199668f304b808b80acbb25ba6264ba54a5c09da8833b5acbadd1ee8ba761f0a977e2e9f0757b37f743facdd30f00be315774ecabeb541d7109d959305dcdecae5feb2213b4b6ab4130c30e32591b5ac76570c5549b25c5bab49b5901a6bb85f90b8c89a7523c0d8b98daae8ff7de9fb4b8b0c5b9b2a5a1fa3fdf6bd55ab5ad2d26cdd32b343d499f992b574d7a1d3c5abb974e87ec9aeccf9463374dc678d1a58fa7eea60ba61c2974d3a33969cd8beda85cdaaf7df701c0c943613be5aba774e4a9baba6e05373d46e72d19d0422e6f1667ba69f2d27711edcd7549a77d4f551ea4753062b916146970dd3a335cd7b9ee16d14192f7cb4570b0fa91d38d2ee35d1fdc0a92d17be7a43b9ed142e1707ba49ca6fba02df98785ac52d1429068c70bd9afca6f5a2852a3036d6a4a90386dc5f96b7b5c5dc3a5db5daa63e0ec54893a72466d4e65cd5274589a7dd972466d780000 (by decide +kernel),
   replayCase 9 1735 0x1125bbb3d45dd9b2fd4566132dc46f1998b6dcc678dd970c4a862c1acbd3374d6b2eba7ad4ea516ee9c4bf033362b6128dae2a779f51176526c523127ccbd3fb55a098619b0ae9a774ca9b374d9b1450504dc4996e86fcd0b1fb6ba7ee8599b17bdba620d8d07bbbaabb55a7f74de5f2dd34f7b4373ee7ba0f807b9e1ccbea3c65ba7997ae2ede07423774de56edbb3074bdfcba78fbd34b84f236d3cfb2379bbe9ff7d6d2795e3c3853a9029dd3995bb18a1d23dca4e51285e41db0f700e76124bb6bb54c7c1d8a912d525c59f53cf36ba76327a5f9d8cf190000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v152 : Both (66,152) :=
  ⟨replayCase 8 2659 0x1462addee1fadcec182235c1fda014b803e2560465f05d647413cd6d3423b0338598be1c3316e46ce63c932efb26e6189abafa387c6e763b52b132f3214d2d8f38d2b2efbba323648621ae63165493619edf3220ba7fc859331fb7671cea9e975362ee0a615d888f28a2caec4e2145a46097b9ab991c6e1af42bf9303a5f16ac18e5b6457be9604eb8de87b8c15e59644ec5661a653b997313504c41d070d3621cdfd6e65370cd0cf9f90321f702d71eb876ba0c5b2d9f7a762e3d0e770d819477e3595194c39979459e5a4d3c0ca221bd182d315c1437899610da10a0ccaa9a6e4d919addf0ab7193d93707097a092f6625b47b468341bd538f66adfb8a6124bf3625a82edcbf77b5a0fd57c8417c23d6ccf37f114e2d23e36684c395bc59969a988f5bc707314c46223590e5b27d4ed39da9134c56ed4c5c3ab18888f5bcf7407e2b73b9798ba416addad7f0000 (by decide +kernel),
   replayCase 10 2133 0x9af706a42175c7aea531021b82a37a6e551b6c6a6126ff3637ab86af1b52e0b6836c943259635c4f22ef958b2c2862f7c2e09143ad25afd7825a6243c3f5163e5e51213c0cbca44cf97d31f0575f1f2e82e4450c9792d8c93ed29759c0cc99122d33e5347c3f4e119af73c910651962089045b5e124ec7d94d94c7ccec9b3235e47696a49519679951b4a823926d7732a0a6bd44af6af076224434a8ecc65e47706c5657248c8832b5ec658e6517aee5dc922d37129927e13120cf32c17e6e5045532073b2ec18884ec45293de2642b909258b1a4726c8d7321953a40496e3e68b30125985e4b16dc8319731119d97af6621a991ee0ae66d9b319f57962c5388e191dc15cdcaaa6b8d2070000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v162 : Both (66,162) :=
  ⟨replayCase 9 866 0x2a460f65fafabba737d0d21e0771a5dcb1fe6469cdfc9bda65a71a6533a4bb932be69a66ac71adf2a2c6c399f53d0db01266a2356553944b6504cb4bf8b574e4c69476f9d09931927d809ed5624b6ab6aa6f65d9d236c217f2934eddb8571c5f1f52cd17b04551776f175fe710000 (by decide +kernel),
   replayCase 8 532 0xa9183ae64f26a79e7b69cbc6f232eca6dc124bb29e794f26fd5271e7d5d3eaa326589eebc4f7213d44ea194585d3adf511f7329b2c0946f6ab1f5e4a88e964dd442bb0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v168 : Both (66,168) :=
  ⟨replayCase 7 99 0x2c4289932e61326132cd9bd790000 (by decide +kernel),
   replayCase 7 147 0x2c432619459965b9557169be9b85146575e570000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c66v172 : Both (66,172) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 112 0xb4c441179f2776fc3a260970af070000 (by decide +kernel)⟩

theorem group19 : Group batch19 := by
  unfold batch19
  apply consGroup c66v128
  apply consGroup c66v132
  apply consGroup c66v136
  apply consGroup c66v138
  apply consGroup c66v142
  apply consGroup c66v144
  apply consGroup c66v152
  apply consGroup c66v162
  apply consGroup c66v168
  apply consGroup c66v172
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v69 : Both (67,69) :=
  ⟨replayCase 8 207 0x79f3cf4fb20e3aaa3a2aa81f9e86f74f98c907d6de793084c65d0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v77 : Both (67,77) :=
  ⟨replayCase 7 223 0xf1d560eeb9f3bd60d41b80ab06bfc5bc075879df80b9cf1d7bb7e2c0000 (by decide +kernel),
   replayCase 7 664 0x607c1eb4c9d8bf646e6f9c710844689f9c77757324ee8ea1a7d3096132bf832867577a6479cf22c3a2e73c2cbf1f122df2d86b7add53326e55161d3327e6d75433388ba1264c55b9a6c6ccf0df3c8e7dc6ccba0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v83 : Both (67,83) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v87 : Both (67,87) :=
  ⟨replayCase 8 1026 0x787df6c8c6ff693df50f0169d73cf5346f0b99f7d5915d6ebb1c9954bdab70f80c4c5b982ab7badca6449a36b5f61f96eab9a048f1abce7948c036fc87e36061f01a8d542620b9e43e96fb33732aba3482c75fb1f7e6d01d28330b3e618ea0046f7b988ab0c5511be7942504adfbe5596381f81c47c5af9f72651aa617480ed80000 (by decide +kernel),
   replayCase 7 980 0x6d8c55bcc2203d80704592646435a83f0bb273138e5f6360d6b54cf9980d3e118072633371b447ab9f56c6e17e44e027a236164307ce4f344190d0feae670b76c1ebee156062b43983303cbb479768eeb16531e5a118cecc4c740e17c5ef791040e15e158cddae15e44e1563150bd3be72d90fb2ce7a1a7c392b00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v89 : Both (67,89) :=
  ⟨replayCase 7 503 0xd47b5848b16f01660e80f2d7e0df8370b8b1d4d17cfcb5e5ac52f5ce80f68bec539cc45504a5a07bc9695045c49df53eafe247b54d53923d9a77cf8a7362d0000 (by decide +kernel),
   replayCase 7 546 0xa733e7dc1f8ab7514ab70b2b8ab8085c44f82a1ce6eb61ec1c74334fabe4beb6078f84efb00fa107e2077373cbdf1851e5d537df63841ab6773ebbe4b22c65148c62ae200000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v95 : Both (67,95) :=
  ⟨replayCase 7 2270 0x3d781248716e2d3d4dc275551b9448b1f289ce5255f980fcbf5a462aa29f289f97ce43e4f2ea15f6e35778c6e4175ba48bb2731f273ca94cb16f9285f19e4f3049150aeb9066a9f12637df91e17c75c267d5f1e52c7571f84f223dd3ddf92fedbfb9de8c754e5c5cf943246517a304ff7c920818facf65634a814267263284396786658c9418aed9cd85d7e331d730492d97ee551850ca70ef03b2f4b0f1fc6e5310eca85dee1e4e7b6c8be6f7a0be56caf46e4141c3bf19e0b3c921e1232b956fcf273d6888182b2b8c7d7f2bdd5fd5fe1363d6592397f7cbeac90fad2fab2bf2f81766d97ac97d6f66f3f098f05ae04a34b9f7ca2aa977c8ef0e787bc21fefe9319581f432c706fda2658d0e5cfc275455264162498b6b1908bd910000 (by decide +kernel),
   replayCase 8 1140 0x280d0eee9b3adea31e900c2fd206e8bf3d745a810f74d8517ab54267fab5b3bd78c5b23b64c9c66547bb595419147f81073879ebf8162537af26e51eb01c9cc71a760087c9447a7f59bc6d45ef6f8e81fb957dbbdea675bc616ddb1d80f5e1d46d4d158867d061d5d4f5e19bc3bdd30e5c5fd78679b727356a7f63e10f482ea79042f7e86faaeec28f4ef4d2135b20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v103 : Both (67,103) :=
  ⟨replayCase 7 309 0x1c05c903e2f7769cbc5f8e9da8fbb25d922d72a0785aae7749af577b67921ee5dc15e99de51e850000 (by decide +kernel),
   replayCase 8 350 0x3923808611291876ef8ff1d37b8406f10b7c04ef913e1b0bcf31717b7b86dcfb92a31e2c6579f5bb262c89240000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v109 : Both (67,109) :=
  ⟨replayCase 8 1100 0x14d8eab0230cb9e04837017ad31d7ad3a0380ad063a7732796b4cd8b41eb4fb52ec194669b658d9cf2d68f7db9983d1836d53e0f7fe0d68bc0a5c750675a152ab74fab989e99dc8de5ee441ae47ad09cbeed8537b98837ad1d76df1d3eeba6e65a0bfe4ae6ebdc97cfae4b18c6b9deebb1c0555b0f9f3ae8a0c4fa2ba29933a8305952d02183ea1e8a0000 (by decide +kernel),
   replayCase 8 1257 0xd8089a8c5561514328bd4b8a83cdba1fe9fd33d332419263b5dd31a159ffe9d3ed7ffa7e7de22edee99bb79dbedbb4bbf3a7dfcba64f8a77358f0e79dfba2c3becf9b5cf4cd453feb7f4575af737baaee643685e6d26cca865eb1512ac4be4198ef7f0ada1538570b28fb8d0bbfa94f88f011b1d6c8e3ab68a3c7816197ddca8c19f30ec3de774fbd87c2aed8594fa7c1e1cd43993f10bb106e40018800000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v113 : Both (67,113) :=
  ⟨replayCase 9 729 0x1fb1c787f14e297cd1ac133ee4b1725f258f9e71d60ac5d8a7e827de526bb5207c71bee007ce258a5f3e0699b0c690487c018a705629397528efb9e4782b1d5c7049382f173ee4b7248d4d0f441d352ff36e7f7b60bd7d8b8457d060000 (by decide +kernel),
   replayCase 7 521 0xd80b8b9ebeff58dc060b56d2093e344cdfb1ff087da15f0b1709dfab85a17a98bb58fb1d6c128f5f3ba870fe85d0a33e55011915ea0745f992a2c4b06d20f5de2e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v115 : Both (67,115) :=
  ⟨replayCase 9 1321 0xa0df64fc82e63a7d06c49c2e57dafd9cea9134effe15f6294b71343be7af7e9813801e29a9f62df7795a2b93e6e255257d53b8f8787f85d89907cc360e8828b27cc9f9adf6436a2ba21a7cc4938bf4e9865a71cb84500e2621a4ca3d9249f4679859e7fe88638bee1418517fc6bb6fd8ffa63521efd31d8dd82041bae919d647bac893193f1d6f73989397f1d717b428ce24c9f91319bddb3b90ab0371aaa6a969d3e14e400000 (by decide +kernel),
   replayCase 8 1211 0x36060587594f9e71b636617619ff6ae392a88ae05c1f2661de2fe9961763cdf13c3a8633f933e4ce89edc624c75df2e99f7683c396dc7c7dbaaa08b1a7b8d59f3d29b15dc54af6debbda97657380385df17911d8385f5b534eca6df771692f7868752cfcb4a2742fab818da113ea7dec4b0fe98ded61dae09046451390794ecfee2eb7f98b46a9204c5c7da3649a7b24db0d6ffb9e0ddc50000 (by decide +kernel)⟩

theorem group20 : Group batch20 := by
  unfold batch20
  apply consGroup c67v69
  apply consGroup c67v77
  apply consGroup c67v83
  apply consGroup c67v87
  apply consGroup c67v89
  apply consGroup c67v95
  apply consGroup c67v103
  apply consGroup c67v109
  apply consGroup c67v113
  apply consGroup c67v115
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v131 : Both (67,131) :=
  ⟨replayCase 7 1111 0xaf7a6727c1b17779b1768861a1be1c186938429f12beb07053dc1582be4613eaa46f773bc17f6a63adeec478bb176dff1aedfe0ac7582be4638c424ab9c2e74f11af50aece7327d59a1742f5189a22b13b6fd6f621482eb1d71a8e15739eb91c4fe97991a23ef086a72cbacaebf44e26a463172ef4ed0dac5dc1785c70618f175c296fbf02155ddf8d5f0000 (by decide +kernel),
   replayCase 8 1073 0xd9f123ed15d85ec67caa02827b6535d8575192fa5d0c6cbaba28b47154f8bba2f775de0dade8edb903b217c1bc6e52def13e2c4f1fbef6f2eb2f7c678d6ed1efbc222ce0fbd20cf0dbef13171b6652bb9f7edc991f0925738295b2ffe409958fbcb5c143bb61e4686c89e1ddb0f36dc7c40f87e3753c4c0dcc77a7a383603bdf0678f47890070000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v137 : Both (67,137) :=
  ⟨replayCase 7 195 0x5d8e4b3e1f1dc8e4b1dc79269f3a9249360b42dc7a30ee6570000 (by decide +kernel),
   replayCase 6 161 0x176392c6efe85c5d246f8a792c6efe85c3fb04dbc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v141 : Both (67,141) :=
  ⟨replayCase 8 804 0x1bef50bdfa054ae757fbd8f757fbd1ea171d981dc353ffd8b06b27de6d427df24f79bbd007ce81f15be75068af7a20d6086c1ff2fb06c1f8ac06ae7bfef85d79dccb04057ba61d79dfb3c192590db1ef477a124bbd106f50bd832890bbd0fab869040bea10000 (by decide +kernel),
   replayCase 6 342 0x1b389e4dc018c6ee7def43ece1de853d9becd00b6714008a2d3b07907671e1cea3e75de8b7a3141bd43ea10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v143 : Both (67,143) :=
  ⟨replayCase 8 1529 0x17402363f7f673de5dceb40c727f96b243d19582fefece72c8eb9830eb936d9ca07c0435d6764de5475e1efc54a7e32a2493d1fe51d781d97276a716eda19219779563a6b3851901ab2539b0fe1fc04f9ee293111942d4ae804be0f0b2c946f6e4b0f878a7ba3907934f548c290d860b981370a7712e7bf9d1f62960cf4b31db260a3cff5ce1f7b8a74877460da4314eede2f7dba2a1a30f70fbe926737c93eebc8eb93e92492175227065f14f26be2e4810f14eedf96b1497b258bfaf25dcc0000 (by decide +kernel),
   replayCase 7 1054 0x2e83663cd0ed8780831f7c0d636b66c1fe4b61d9c1a40f763b8745119f31655105db0f1deb7360609884e3d386360eb436f814e7a28fd4de2660dae1f1cbd638ffd4eef5bf85eef71ff1f81ee8db426074000c0511e8020df1e7d61df739f3e0904dd369d1cda456fe87d6c6ddec49ddf9d8fde177be1c80bfdce7679b59280fcda364e60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v167 : Both (67,167) :=
  ⟨replayCase 8 2513 0xa1c0237a4bee1117824de926636633260146b1627fe753fbedce7227fe2e67139fc46efc63aee8cff69ec85d87d996e3e2573ab48bebec5f6e17055ea2f0bf649ec1b1741b85f5a3e613c54ef79e7732d023f709caed62f74b4c773a277ab4523b9de924c0d128d45aca0703499c6d27f70b4c9c536feb1642d11e3a0260d510269acc81a4d173e9b7c3dccec375e47dc3c2df0cfa48dd79831f0b6f727a633fc6c7e2328f7abc2f54cc9923914ed106137b72a8efc44cbe92f5e2b6451d63b85fba466b85dd26161880158c711806482767d87cbfeb2218ef7b0d913d697cfd79d86f8941f12e6007da9a93fe4dabf913e2bc14d118123e0c54e88a2be927db951af5e3e4537156111d72cbdc4be8cae7732d03de353fa4b54f732ec023113be7df87617115882be69fa49a098917177cdaf493380960df3dc40000 (by decide +kernel),
   replayCase 8 2025 0x1e924d4236a91b455911d8ab1523653b6776151b39effbb6cfa9c728162598448b6c5a87f6f2bb168ac4d8b11fed554ada80abc9961e2a023c9444f82c367505f5c874d0e5525139df7af0a46c2454d561140aaacc4158fb40c9e2064f682762125324ec694db26bbad31207f169e627873c69460a53b053b1f70bb0108cb0f1e053d682207cb07958a45a7e22046eae0194d35be652ed041d403c839ed5c1de514ad6a23469be4eb6ec169c01db591614b3e4ffbb7881937628c2899bbf864d643e633036502a2c8f8de14b110619161d01ce514895e5756444793f757164278ac14462607d896a89e0863a0f808900895e090377f0c2efe4f6a101ec20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v171 : Both (67,171) :=
  ⟨replayCase 9 1129 0x169fb298934c12f967b3fd5af0b83e67e012a4623de540bb083e5ea9fc19f7bfe76dce1ef2870569883b0780b2407b1bc0ed7637126f2fe862cb57bfe5eec6f6372e699dc7f98416d32471af27dd7cb8f47bb7afd8ebf3f0d8778e8b9ccd27983abfafc3ddb627ce5463aba7231d5d7a3cb997347b41778dc1ca9cb9241e48ce7460f5bb056bf7df7829edead330000 (by decide +kernel),
   replayCase 10 842 0x2d3f651b7691c8107cdfdce5b57d3f23803e0d5cd9446f7ef7d0fd65e6ddf0edc03fcd0fc5e7f3d79885df2a3bae80d90f5a491dbbc3b761d8181317bdbd5f61b0042f7b7033fa6fa03ae9c5ec36f47ad9a1facbb21cdbcdac7526eaf179fcf5ca7be1d0124d6e9262f0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c67v173 : Both (67,173) :=
  ⟨replayCase 6 215 0x76186f7d420ce7f9dfb6dae0f750ab0f907e61cbafa0c0f463de010000 (by decide +kernel),
   replayCase 8 724 0xec33d6ceb3c1bc78519d411177446faa1e365d3b2b1b81e8c76531403f463c133fc618975b1532cae7d3bd8d6c6f04eede1bd5df98bd217bfbe4eff11fea037d9c0b5a88b3e7a846eff41a9e8c7d7bcaf0a2797bfd19a7be90d900000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v70 : Both (68,70) :=
  ⟨replayCase 10 10818 0xe60e5e629aa7befca7d8a60b4c5cfe3c78541e30f1fc1e867e8dd59209b1ffaa7ddeb3ff4b5919b1e21eb788de15a379d5fee0061b4c0e6c5bdbab70e53345a0fd97edaea5ea5bf52fee3b23118e675fd6797edaf4b6a5ea5d7f8f42b3ce628e24fea3ff5a1078ffa9ba9fcd5655e7e920fdb1a02e7e79f00a57dae7fa166c4b404a65a2c4f38f1c312767e5208a20e7182165a46bad13ad37f7f6cf588b758afd048c6bac519bf3b5dd5f2bf73841c1b5da6e02e06c9d832ddf191169702458b6fa08a57e289668aa6b692b47ec364e6cd502bf285219f8586c490af0d33a5c1157e91de15558abcb539b52ad836f015e6a845455b5b50bc973c54b18d1b583871a29420e26296987fcd99bf3649e60921c48b97a978abda140c8405c941cdd0b2c2f376aeb44b9d1b145b27648a6f2798b92bca6fd610162d43bec8db768256056ebdd82067182e32c022951e57458228abad273b5c4b9f92edd3197a9f2efb41e9a5299909432741caf2f4a3ab41b505a62acb9c1bb373832e314c241c538202a4412e62cdf100abcd88d2e8c34684a8f10cd97090d0113cdf9b340313a4d057f469f62e74585ecbaff37ba95221c0191abfc943afebf70c460407e1566b4ac1a608c22fd1a102ce80418d91a0091aa22d540a9d13115cecd65062316fe271761822cb13c12d20f2b041abfcd31e20f105584bfcd11e65ee1c0918c8cf3537537d419ab27d43af1ad350c665b16d6e1ce46e56d8820b45c9557988d097086ddf33cb3b53939aa38b7356a793b12a8352de2b1ca3458a644a0bb4d2d18815350be4185c56348b0c66d515ef8df6b1b706fb6237e206168e6ed00d12e746c38f722a2ff50d8761f23e2da7fc548d3e6ebc68031b402d9e5431b8f0cff90058b8c5308316ac16965e02319222c35ab05243e3390eabde9594a9e421e16a7e2cfdc4c0e8e161b03f63ba0458f7c554fd5ca09e6460ff074b1da5da0d5ef6c41c5aae17fbc1abaa3d1ff4afd00149ff1dc9dd78fe6fc7b16492d5d4b1e8795a39d1d86ea7abac37ec0ea4856b67d78b8c3a34c68e3ca36ff729bc341c5abb8edf0401a1c39d9f53f07d012771efdb02022133f23d9bddf51fac2d1d1c4852d240591b0bbbc9679fe9fbbfcc5fb714e62bfe3bb33a25c7b1c47b3716d5dd5d7bbe82473ced4f1ec187065057286a7c6fde9da9473cf1ea3dedf913f2a28b53e01234bd32fded0cdc0fcf925058c1a7dff8f75760f16a34d58bd09a74c5afcb72350f167e07f3303f63d469f5b1ef2b1b6fa97b5eb4c8fc1f27a3c8d8f7bb707a6652f6c2c27ed5e5aae7be7f9824346980fd218cd2bb7cb5dda1cd8f6845b959faaec7b975f9d3855a984ac77c94104868b752daa022fd5fbf41dfb1dee969ae079c00fe6241674c777a49962439d3ab86ce3136b28114b5e542311527b2839aa26c650414f39c5da228fda5df8882860c962a42162ac7527025bcd2f5e01fba965562d5457287c94fded8564aac574bc5c0ffc4cb66eebfa9d485cdafcb3c23f66db5f2529799b6fc2ff9b9a230c3f5916802af1febad512d756aa0e3ebc57455502a3f5d571ba1c64fc2e8190f408ece886a314be267e60505b7d8eeceb15c76cb388abc8b152ae2b8541cad1b88abcd4fdecbcd5157eb3b9aa75a8588e75712c378ef89a5bbc3257ea66222c37d5cbc35e084ad2fba59a87167492525fcbec72b7e19ea0e5654727a0ad4e93f0df3f17283fc547d1dc54afb633722feaeceab9bbddfea0ffa242dac5ec5b6f17f92981a28b0ae2dd2e872b1463cddc395e31676bfc9d15cdc541cca08810ae3f6220fd786d838432c540cf0d052b8a0815b856285a22c42233668b584a342adc8522cf166a6ce1c69a220a888a85e114568df261009497c12448840000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v72 : Both (68,72) :=
  ⟨replayCase 7 1944 0x291fa2c09e914f25223b0e28af4b9d2d8092da534ed6a2d43f5b0abc423464068a2764b255633843089e4aa5dfa9820135f5aa4a8bf3f239281c8e2a76331485c4c40044115fb333a4cabaa9c967792e054cf14a16af46f927d0c0abc04564338e0eb4714d80f6192858a531f51a3c877701389c825e42bc66322ce2b8977e8caefc8cf5194d35c4bce771673183a0440ff4590ffa12e95813d0e5e322fc9bf10783b459007ca828d08c45f5a934ff24cee238849ddb7e31d7be4fcbc8515cebcdb3a8bef927be9f8dc8fd03ec620ba05f9fb80c8bc515efa9d17e3452ebe548b7b18f773863a07f5a91fb38ef0eb819fb5e130000 (by decide +kernel),
   replayCase 11 5413 0x48a22be81890acca764aedaea482ed4a93d0340c876e3dbfc3765bdbe9e96f22e815d7950452df2a98a8c8677b2dc373bdf2b8957d1532c874b4efa59790d5f9551ac65e6e5e5670ca8297a578927908cbc5138a276b8b124d3b9b20b5c8d35f23f7265ed447e2d5b4f2f4d52edede16e6daeb5c9a314970714ee845328bf2e9dc64515e5e2d0df854a9713a4790ecda6fd32a2bea25cd4686063089580bbf360e3bb0c607eb0fa47a5d145f81f238fe5ced23779e27a3388f547e5c7e5f9e119eb25232f228af205468fd8859eb8e2d769fc834fecb0ed72312905cd6ef16815eedd2ebaf32bf2eadb00592995554b717b49f23a2dff1292a342b7fc491137aa294cabaaacf051f06f11aeba3ef36e7ad341970e97fef114556f603603603b490ad8005ae029dbfb24ab6090cbd2f45115c42994ebaa9b6aba9e954925dbd1673dc53ba578635d28fd1771579613995b996189d0a094cbd9dd673eb3f6753a1454c458bec3960f222ddb9e85702440914bc8af2b5c0b253a439754fc6e976b4a06c1a78e9d0334367485daaf7ea85d3ffa8f4ffdfb8a9274e924fb49d60df36e19451738e13a75bf0efce96944a66848f254e2c216664e4b714400465d7de545ef615d41db92c97b3b3f6693d0a26cb3f425392d0b6953d713a764a85a753b25078c9fb849a472f8768b32fc867ea9c3598f0d6c6d86f80ea15c7df44e688503f48bf4ed6a11d803afc873b232f4525cdcfc033b5a8e38e43d71d80b51a69694ba3368ad44bd2a2efd8ff650dcab979757aae5ea1554eb1567a4d39ebdbbe203e106df933d0bc7755cb132d1f58dae95d5f00cca0995bb1e5756589866556ccca603ce009c24e177a6b1ffb1170dd64dd6332d6207e5cf0a5eaf13f4bc6f199f2abf2720b8cfc8da81024e177a7602f92628a035c4f93b86df84237219407be5ef64cd160000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v76 : Both (68,76) :=
  ⟨replayCase 7 357 0xb26bd87f95e36ba3cf028bc55aa82bf45a8dd32f04a3405fe1d3a6c2e25fb88a34d3c4c240969df0486a63df50000 (by decide +kernel),
   replayCase 7 210 0x2b3ce78473b64a5d34711262afd307e5d5ebf79cf02574dd75560000 (by decide +kernel)⟩

theorem group21 : Group batch21 := by
  unfold batch21
  apply consGroup c67v131
  apply consGroup c67v137
  apply consGroup c67v141
  apply consGroup c67v143
  apply consGroup c67v167
  apply consGroup c67v171
  apply consGroup c67v173
  apply consGroup c68v70
  apply consGroup c68v72
  apply consGroup c68v76
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v78 : Both (68,78) :=
  ⟨replayCase 7 1141 0x732f5643037f5012d5666a4d64b3aacf104d700e369afa9fa96852e191ad60079700fcbc55868629e57e33cde870554333cf2bb19bd84c1c1150d3e1bfb3c8c10c0818bfa1789e6f94d7f5bf3334e05671a5d30902d0f0da09da94504e8916fd83c4f23464683f220238171a4b8cf554225d6da5d8d757cc287825a702e34bf9e776b5383938c0c60205dc99d36960000 (by decide +kernel),
   replayCase 8 1119 0x4920fe15fd881f4cb0bd2e0ed9a79d127ecb43e38ce205a41c367fe1423a4fc9a6b81782411ce39c7ed9f37fe7beb50d1fbcd8c6c824eb388e093997c42391df2160d7e4d27e62409614444c3f30ba6ba694824097573e684e41121a49a2ba63638e1fb82175f1b23736ed916b967613d00fcb2c981778bdcb3acbeada26f9fc963d1481890c32f536f99970000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v80 : Both (68,80) :=
  ⟨replayCase 10 1860 0x4c2b21e6f068c53fea41b1eb4efd55f713ce2da775739ab603077e3dae9f7170cdcf0f16ea5acfcfc95fb41f8cc2034b98baa8db02637169b6fcdbfe0c81c8d1bbb7ebee2d00e6ce2d9dc3a4e18f3573c8c1f9283f8ea01e2d9de738af051b05d8b3bfa8b8b0cfd20a5e97cd53bccb3bec0259aa659ccc1590d34c39c5a60e1cb2b272906d4f8b5f20bc58269b0c19df8b434d49ba4e5290bcea91608c17bffbff21caf3bfe1573e77dffdff32da445945fafafa14cb68e7ec1d816e7fa1749f5519e61c7edff936f918326bce0a7ef2299fa7731b82bc8bc33e4c7ee19eb77ade4e7ee2ca6b02e050000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v82 : Both (68,82) :=
  ⟨replayCase 7 282 0xc47e438a1e7addd7f035b3ab4e1dc7e46bf8e7f0345f975ebf7e4570b9f6c3875f8f1c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v84 : Both (68,84) :=
  ⟨replayCase 8 939 0x14ed4a77ee97a6171a08f43437f1e6a98f3022b93072134bf12264bf6fc2f30117e3768e890956430e34697d270dbf72b12183a2e8bb807234fcd2ebb0abf34ba2d7981a3d3092f8220df1c2a445fbcc1bb447e4117e7e49f8e8a401f5fd748e03bf1d747fc688bf741f9a2348e8e21119e953b1efa0000 (by decide +kernel),
   replayCase 7 403 0x1115e539964d1731e935cf452fea35d25f4d17eabb8a76d4f77bf15147cc05ac108720fd960a29eab355f913d4edd59f802e70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v86 : Both (68,86) :=
  ⟨replayCase 7 559 0xa64cc1f683862bf56c248c23190260c7289338e9751c5850c69ca04c42b5c1ce0502088e042e2e18af86c4f93797d9642bc2c41a22bcdea3f10c20df54bc411509884094c10000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v88 : Both (68,88) :=
  ⟨replayCase 10 2044 0x91fa9a432d2787104f49f54aa9e6a55fb477b84424961258705a4fd0a879324b61d1eaf556c0a4966ae564a37a4e734d1f155917eeaab228d4fcd5a97a4f0dc6fd0afd6a760557ee6ab5da4795b3578253c1da9624a7313a7e23f7af93eaa92a7a2e77554bcdccc97af85ccdee4cd4fcb2d6c2d99888adf2224a930760e21d3545612295f544c459124ea4474bac78e7357552746de1145528ae638e605d48f15277153f9079abc12a092439a8c731bb338c8c9989cd5a964313cf28a3805210d44fdba9d9b9739f2974f68888e0ee6af77ea5ea5939ab53f8de9db32ad99f8bfda87ec173575ebdde7d4e55252b4e46cd438af351f7691b568a6a73325e790000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v90 : Both (68,90) :=
  ⟨replayCase 8 2011 0x1ca2abc2d5508d8f5406dbb55605aafe656337e26cde8e2693c419358c4d50e6bd2d2c279c51a7e31d7faa14fbf7ac765f82a65aa2fed9fa7d81bcaffdbff7e3c18839038f14df91359dd490d62d2727bc0c9f27d06d485a45aa0da0a6f33698592a83ca3e3caa391910ceab11ae56a9d8a9e22e3cfdf911cf2178b7f07d27ecb7139eb58f283995c4c1a8325f5516aa029c6d64eaccd4413a3265372b54e213f2d20e56198d979617235069bf26fdc58fd96936b886229f043a4c7c07171c6f3578f18f70fbcea7d8f1fb4223a0716f2b45e2efd82f884b212c478868328d87137e7223ecbd63209c71fb58d359f9670424c2d54f41e1c2d4ee1560000 (by decide +kernel),
   replayCase 7 831 0x4941a279e8fad5f2f8b2c3f129e2bf2d419caf445a9dd1269fa4683b17886c0986d5bf276aceb2d434c3349df8a7150742d0665847df322c5398c238b4b9cd41ddb350759d067312a64656b8963ccb58f10d07535c45065a1981ce928dc4591a0ec7f1e125346c70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v94 : Both (68,94) :=
  ⟨replayCase 6 601 0xe0488ae55cead7526d74d1d1e6c617a5d3311f8034456d52fe02708da0f1e153e640af76fde2a857d4f947f8826f029af73d3f517f2069e5b0bc29ec610afc14cbf71157838a39c79918c50000 (by decide +kernel),
   replayCase 6 188 0x9115e775e4e253d272eb7c1a54273e314864b4575fe0c60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v96 : Both (68,96) :=
  ⟨replayCase 8 1274 0x1723f44403a5ec8baa5ece8fbe28581870e157c521a77e3c06f7e6dfdf3c1176ce60d58f3ca26f28ea69aa6f6a04f15c8d25268bbc3edd78494699b534ccac4246f2348305ab814c1bc3c3863bf44468591fcad646daa1c3813c3952c6e2a195b60081bf4aca213c2e5e0ddb3849b3b603f7b51fac8d2fa27f59d2fa27d400b5e518c00b452f74707a5aedf0584326c942f356c382c36bfca27354cfc734ac10000 (by decide +kernel),
   replayCase 7 410 0x81893655ecb71c316bde7f480681c96bb0af55b757cbcb82cb52f7b5fbda807e89580fdb1efc1958eb9a78ec74aa6a9d7354c60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v98 : Both (68,98) :=
  ⟨replayCase 8 1553 0x1c282732843985df811545a43fb9a1a39a8d30f221dc4696d1e4bea686d56141a68355922357acd3809e4c8c72a89e42ab5f082638cb51159659145a209803c8daf4c3c4179020fc845735fdf8b57f646bff65bf4369d8dd16442c8b5158c097728f71a41e4bc661e426716bb3ad346ac58582e746d856157ee1a5469c8d7e67704e46421083288239f3f35d499be2b4ec558562a6688ba1d9e9e5174d02419c5d380a611738f3f5238bb81f3ca2ea384ac884a8166ab1969c370e049f0471ceceaa60000 (by decide +kernel),
   replayCase 8 475 0x49c28bab29a2fcb42c50e969723ca5d7623320101e70a3a45092f0a5c592ba063b7ea5ec2957853c41e4e0765d07e97974254ce3dc607938c8ca840000 (by decide +kernel)⟩

theorem group22 : Group batch22 := by
  unfold batch22
  apply consGroup c68v78
  apply consGroup c68v80
  apply consGroup c68v82
  apply consGroup c68v84
  apply consGroup c68v86
  apply consGroup c68v88
  apply consGroup c68v90
  apply consGroup c68v94
  apply consGroup c68v96
  apply consGroup c68v98
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v102 : Both (68,102) :=
  ⟨replayCase 6 290 0x8fd4c8791bc2c65cb39f1620f0cb8ac0a69a6049ae010cb8b5c3b47e66a25a5046702f1a0000 (by decide +kernel),
   replayCase 3 30 0x3818cfc40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v104 : Both (68,104) :=
  ⟨replayCase 8 2137 0x65c3abc24e2d628bde379ed4ac997adde2a593f02786fc365f9fbbd5d6ed9aa5e5e2bf228a2b53397a30b4c3b02ba34f88bcc458c7556af4b85ee6c9fdea5f5581c79b35b356c3e7c2f165aea3e54e525fb621e52db4953b636c3868327ae9e91f04f2b793348e30f1570d23a3b8b2f3a62f0df86cbff285477911fc33de68f05056bf48fe411cd2e8f4f50363a3617edcf9fb4bcb9f3e1791aa8f152dcac8dfa5f72965a0ebce7c8dcad27ebba25fcac52c651b7cb86fd778914f6820e97e33dea4531a5d6ef807c1766934f4dd2fff3eb775b934766be0bf8ef81674fd41a557a7efd695bf7d543e0afcb92f7052f7eaf3f0d53f07e1ab1d1bcfc357ef86b8f3c13cad1c5c458c2f91970000 (by decide +kernel),
   replayCase 8 1168 0xac2d515ef152edc86cb2f9d1b1e5ed197173a53512b5cbf6c57d805c0fc2c0fe7545fa2d16f3aa779c0fdaa1254d197917e323a393d37f6efbf8765bb958e6c25965b3a7e15c71a5ed74c26137138b5609fc455594b8697f7f0ca9b65eab6d32a730fa6be09edd0731c4ec51610d1d79e0fef1c21d0d29731afa3ac71755896e525ecb6c99515ec746f3b689915f64d7d930000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v108 : Both (68,108) :=
  ⟨replayCase 8 1016 0x34721c950864d56fdd2ee070ac6f356ffdce45cd5989b9288dd1f2b8462c2ae35210d5ed0437f5ac1315693dc6dc61d5c30dcee866a2b150b44e4790c9a89c7572a78652ed61521ebf9b0826bcdeaa979d3f103942b89de7d34d68709092615935c5665792c425a1626c2a8b51369857fbaa909d2c4466c4487f80d8e4db40000 (by decide +kernel),
   replayCase 8 1049 0x7872126257e048e15f81558438ad4064d784453f0d6152111f814869095f4b1d87b21ab180a3854874f0aa76068bfe91d0dbd4afc1364f4d2c778f2853e9395d36c9fb6b86d157477bf9396f4761522af13ac759fe0bb26dbe4eab49e4b1fe1132a7a4d4ac6afe8217c03e09fdc764e6561e6d0a8977f924eaf39fa6d1608a93628e40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v112 : Both (68,112) :=
  ⟨replayCase 8 914 0x172182b077dd5df7f8171bf67821b5260e818b7b2f2030c6fbe40863191b5da12fd5febb397c64db54194fa06f364f52c6aa4c47e55f89d524589cc41708543c136a7b02c66d75df1537dcdcc4e1a1c6b53dd72ce8e7314e1e29318242916a65f8a9701fc7f4b90b0c904312f5f53383967160000 (by decide +kernel),
   replayCase 8 326 0x150adf06f77bc437dfdc9f06f7059935e6934cb5f1936d51970acb5a694d6934cb49cb10373c9299900000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v114 : Both (68,114) :=
  ⟨replayCase 7 821 0x1e255f5e10bea826fd7872551662a69a28a713a3cd86cc01e460c94c838d49a6029c6fff332aace3f05e38a38e002e39900e8907f1b3087c6c938d1c89a04010801b08b82705bf6d08a8dae2ea85f5a5d19e91b6ae0ec8b8129da470598e2049ad26e38441a5d00000 (by decide +kernel),
   replayCase 6 402 0x8142c05fc4be3e61e05e0297102554537e929808ac823649844143265a19b0669068102e14536fc4a72ae82c6b7d61bf4ec60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v120 : Both (68,120) :=
  ⟨replayCase 9 1187 0x18e756975d3c8cc6ae4ad0c1a766ecdb09d3abd3a9bf22b9530e0b5d7404aa0bd8084a7ef3b3766ecdaabcb08af29d8e82e860bc1764b05a34becd272a9463bfe2ee22a9e0b56c92eba7d9d70e40b01a810a80595fde60a2d875fe0d171e1c23843bf144bbf66df5f26c209913c0aaafe790dcf5cffd1029a3f050648f82ff6ceaad9a457f82957db42d3aa8b36b82384f2b39e850000 (by decide +kernel),
   replayCase 7 472 0x205f974d747e1065ac55b73ecdaeb2a87d54fc07e4e974d1445ff4a9bf52ff85268a29ff804d1faa9f902d924104c370154656416304c760ec14e20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v126 : Both (68,126) :=
  ⟨replayCase 9 2231 0x1d79e471bbf31b146c37e69a0235019fafb1a668dacfd334cd337164acfcfd2c2d7d9c2982410749666309a296962c41abf3c64d4368ffb1fd581fae859be8993da75b94fc4bec4bf51b88084b4d66295a13030c303d0c3b843cde30861bd0c084cf3d0dc6439e791c313860460981884e2bfd78f75841b8d107d4ff054a9c5918611d9bb9d2a4a9333cc9b29d31c79937268fe8c6320462eaf1e353cc1b048e35c1533041f3cc4e6bfb1fec7052c3fb1d4d611dc2fb1c6ba9f3cb41144c4bc62590ecaf75c2a043c78184f057c79eac149e2ff8389abfff60f5177cd5999786791570dca5e66299712c3153fe5bb9582c268c5fb34606058c25cca38129165885b60b17a91423f4c10b315a242d45f999a59a622afd150000 (by decide +kernel),
   replayCase 8 1453 0x12c2c4fcb1173b70c22cfcb08f8e484b8c5791278558e51165459756c099bfbb681a16619c254999fa6657fac1e5995e619858dcf9857f727729e7da4b96b727da5fdd6d808a25ffdd2665de1db291b06033ca9a44efc432c89254210530cccc6d0cb7dac58463e66966b7bc4a7d17331ef12e63b176fc8abcb0bdcd5ccc14adcccd82f003ad5c360d1932cccb997b2c599a61bc5a33dbb272b2b9bf1ffb497bc47ea59867a3658792c2e0e9eb16f058b329bed2dd20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v128 : Both (68,128) :=
  ⟨replayCase 7 436 0xa6fdb3b32bf46fc8b32f0d5997eb24e266321b4113b37a697eb862f3592b9d2bca373b68251d7695ec95b0621753f166c638849b6bd60000 (by decide +kernel),
   replayCase 7 391 0x5fabfb0ffb8ff79d3707621b144d462d808404f8e136fe4332c25000eff2dde99850331735bb2ca6969fa86616c7804160000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v130 : Both (68,130) :=
  ⟨replayCase 8 1251 0x1c5ce1978413944d2ea22ba075553d3ed4ca2f25ccabb4b9972d3ee08a7190ed102e26fd79e85467afc60cc69dee92efc645a2e1b390470ece9841f2dae1311e193398c1f9fad7eda77bfd44e45a5e8cb572bee244a373519cef566fcdfe04f0db9f2be9b39ea2682fcb15370f32ccae3f226bff66da994ee663ca84995ab5e1978cd7917d44bb8d07c96d381f5123f67f92cdc788b4e34afa89a7160000 (by decide +kernel),
   replayCase 8 892 0x9d77e591150b3d3f11759ba2885052fb79ee17e1309b009516f6bbf279c4e5382655f49d99951d76cd8412d45ed9f4b7dc6542e2f7efab89d997e4d7453bda3d955db4582f72b2552f76ec931928c04cabe015ecd813db69e9e5db34bdff9dfdaa0e0a9808817258f072232f5c0db60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v136 : Both (68,136) :=
  ⟨replayCase 7 258 0xc9e74f5106edfa1af2a005f98bc8b7940addce62f434b12c5e57e7ef22ee93850000 (by decide +kernel),
   replayCase 6 186 0x29af61ee93f2762e10f725e522054c5e0df14993bcbe450000 (by decide +kernel)⟩

theorem group23 : Group batch23 := by
  unfold batch23
  apply consGroup c68v102
  apply consGroup c68v104
  apply consGroup c68v108
  apply consGroup c68v112
  apply consGroup c68v114
  apply consGroup c68v120
  apply consGroup c68v126
  apply consGroup c68v128
  apply consGroup c68v130
  apply consGroup c68v136
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v140 : Both (68,140) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v142 : Both (68,142) :=
  ⟨replayCase 7 419 0x7cd8e34443bfaa94e468881c0fc805327ab6deece9adeaa93f38d116215844a721da29517e3c942fc804c49955bcf62fb924a76170000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v144 : Both (68,144) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v152 : Both (68,152) :=
  ⟨replayCase 8 2153 0xb8032e2dbaf7054f00d6de01b56fca2065bf98782768ae0e62fefffa9123beda2cc5b45315a87d8ef823e99ee0ecbf6d7ac665a5547f985ffec0caa78dbf23a4fa3af6caac5a5b3ec056be5707e6c3f5e9646f3459fbfcdf99bbdb6cd0e6add2b828fcd916bfa18d9f53cd7f6d4ec02293eb5d75cd6b8dfd46f577042635c1199efe7d9d78202b076fffced1fcb2fcf65b71a0a00fc27adda477ff53f378627c251be35185a934016b05f23b4c60b305107bc5063b56a6ebf89ce80c3f29f75ad85c1603e2b04cbf8edb00462e0beb5ec29bc9d88f0a30e01a004d7f7cb66e66b5df2938b236f903b051e6f883814502b5b26a19845cf2d98ce18ae0160f880a533579b0dea786fda067ea3c250000 (by decide +kernel),
   replayCase 7 447 0x2b23d5282ebd99952fe77edbc6d2aa36c175ae0982b20beebbede35db40efcfc89436f9795fad05b1dbca6823f10056951fadf51015e8a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v162 : Both (68,162) :=
  ⟨replayCase 8 755 0x11868a55ed7b420be8d0535f692fea21e320a20a3c3f152f782797dc01a6432e345d11ff9f345094c15a6c59816aeba79b5475a6cb61366bb57fff4c78dc2d8711bf41582b2f63bf3cfe32f1a94fb82b19c3aead0aa98c9aae18a66b512730000 (by decide +kernel),
   replayCase 8 1484 0x4489ce652aba883c1d3bdcdd44b60aacba6dcafa045b8edc6a5c4e5c2b7baf86977e4f71fbf779a7712a9d118417b1ca22b6761f857f373efe1deef31d43bd29de8892e5b06fe52152b3490f2e894a1b74f72b71d8c20bbc32e26d86378ec5f187814fbe698d8ddf572c487da913ce9659f93c03961394cac0956055ac295b4d29815613efa5e6183a8b7cd3c1cbb00582c61a7d434855ec40eb0faeb1e103f55182408535e5e5ec70762177eefdcbc4597b564fa0d827804840000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v166 : Both (68,166) :=
  ⟨replayCase 9 2397 0x3b455d1dd8542bdcdff1461c0924049026f0dfbf2451b6965f02a215cc30ce689943142e2e1c398ee38678142169c2c277d988d98a3864f1dc71437f19e82e86e82f92bbaf98a7ac76d2f697efdb4b062a3f17850ed92bf0a5e0fcf3ff8c9858f96f1dc71732c1d9ad9a2a2bf96f668cba8422e99273dd80ae884b974217177175e7a71368d569c322fddae42d17e50e953d82ef3b86e86b3613a8e1c34f1a2abaaa7eed68bd9dece99468a8b4fc16b76a7ac16d4cad4f4f15bb6d1943b4b9da2ae44d485af4c26f3c9090488ad817c105e4670af1c5d7417f04aca38e23cd4b9fbae3fcb3ac25442e5e75cb7829fd9a79c7939de15d2eccaea7f10e81dd26970d34b74127be49ce7ccdf9b69a4429d3cba21c0bc350735b30ae80cfbb4ba0af6c51d4f55c7145fd6e4d510000 (by decide +kernel),
   replayCase 7 672 0xa247e7e5ef3bf2c85e77e59424a89940763770ffe264951e20c759be4e7e07b7ec9216493d5146f12e8af7357414413956f3a6be934534504640998b66cd64989957fc63b3bba4637b2cab5c4b56c2f73ef3a260000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v170 : Both (68,170) :=
  ⟨replayCase 8 143 0x5a9682ad8f15b0d3b3a041d771895a113da20000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c68v172 : Both (68,172) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v75 : Both (69,75) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 910 0x18832defd79ff4ffd899177afc7cb2ca2cec3debf717debab2f01d4e5b7ff7abc008cf01fd7ca1d59fe69ed6fbd5676a1ab250c476f729bdcd3be1be0b2bd3af04a74e09637f05762caaebc7b065bce8efd857aef598a676f7ef55bdac0f11a9baa1b7eeccede6ee5a1454594ef97b09e68d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v81 : Both (69,81) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group24 : Group batch24 := by
  unfold batch24
  apply consGroup c68v140
  apply consGroup c68v142
  apply consGroup c68v144
  apply consGroup c68v152
  apply consGroup c68v162
  apply consGroup c68v166
  apply consGroup c68v170
  apply consGroup c68v172
  apply consGroup c69v75
  apply consGroup c69v81
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v85 : Both (69,85) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 6 268 0x390acd6d98f042cb68a84a8f59f308952a80adbf695122cb4de21292952cf852e210000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v87 : Both (69,87) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v93 : Both (69,93) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v101 : Both (69,101) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 128 0xe05f3ebd1b1246db3b7dcc52b2b35dcc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v107 : Both (69,107) :=
  ⟨replayCase 8 512 0x7a37c71b1be8a3032ce3be83f3bff43fcedf9e8aef586a7628cbbcd1f650fbdf8e0e7c706c766731dc18077272a1f024d67a1cf8e3cef8126b128c3e1eb314630000 (by decide +kernel),
   replayCase 8 1034 0x1f28c0ce304fa7670d3c9bb0d0f43f14bb007d9c3c427d0e320ef6a1ff487313d9d6bc7eccbdb123dd53f1480535bddcdf135dedea361dfabdeebf0058a9eef3099bbdb70ccbbe26c0db705f673df130f9ead3d931e041f8998c08c09d940f450618aac30ae40b5f981f37418e20032273730003d03273a67627dfe0a23b1cdde8f0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v111 : Both (69,111) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v113 : Both (69,113) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 541 0x7504660a47cee421e29caa658c22924e7dd146de1c7583cdbfbf7615467c5644d930962918328de2a6586f15583e0e5192a6ba6ab70a5c6849c9b3bfdbfc9b234ca36190000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v129 : Both (69,129) :=
  ⟨replayCase 8 297 0x3f7efe1bd3a251c67fae529b22a38e32f84e583ee2b07533c190b5bdc474165ba710e9ddaa0000 (by decide +kernel),
   replayCase 6 216 0x1fbf4391dba384dbe356fd8011bdc4f00f105bdc475ba710e9ddaa0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v135 : Both (69,135) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v139 : Both (69,139) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2128 0xff4a50f6686c69dd9afd39f85fe17a62ee49adc91a9c5bd2cc8f8a5b031a1c769d258fbe06203a9f9e966509bbf6c13b2da1fd9d06f6b6bf8f799d859bab7fad782d791739d883209714934efae036161a5a77c53a76c1c8d8627e3d8376136a3ce4d86d7dd527dbda53ed5d65ad2ef0fe6df007cdaa41b7c3480f7c39f47a377c1e7b5acd36c1bd506f544f809bbd506d661fcb3a1dde9e101e126429b3a78b5e3030c3b27e8d38fbb9373b0117d3b430e846f3555e4cfa76dc1bcb538f8f42875c123b7abe46ff7a78f71b05423c67f843b06de378681fc216641fc2107435903bb6e0ceb7a88c18e80751a795fe32c6dbfcce1d00d34279fb79d4f2409181e9eeb2ffedfea1ed7e210000 (by decide +kernel)⟩

theorem group25 : Group batch25 := by
  unfold batch25
  apply consGroup c69v85
  apply consGroup c69v87
  apply consGroup c69v93
  apply consGroup c69v101
  apply consGroup c69v107
  apply consGroup c69v111
  apply consGroup c69v113
  apply consGroup c69v129
  apply consGroup c69v135
  apply consGroup c69v139
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v141 : Both (69,141) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v165 : Both (69,165) :=
  ⟨replayCase 9 921 0x3f6774ed137e1ee1215fe7af709144adfe4a80e0d55ce0d35de118b595efca50da26892f9b1c2bec8a824918b77289f8c6b0677fcacbdebf99abdae61ea24ba82fa89a03730fd3bbf9b30653504c2c4cf70a0b6ca89d41fb97a77e485c40fa654644267a75543aeffded0504caee382a837a1c0000 (by decide +kernel),
   replayCase 10 779 0xfd9dd3be96400cdfc653ecbaa6cb0f17517792ba9d3880175de1b709ecbe6782fd8a0295da9a74aaeca89286c129605bbd77aea144f9935de427b975e5d0ca5779f4f65cc657af9f1907c6f1a9fee5e9d036a329aebcb3d3a0650ebba1fded44db0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v169 : Both (69,169) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 486 0x3b187280c9fa3cca12186fdbcef4566237a3dded43b23bf47bd53d1ed9586e346f47824328a7c53964206c3e8f9a627c53c52d95f1187660a9341986db0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c69v171 : Both (69,171) :=
  ⟨replayCase 8 421 0x1d8deca2d5777e3beddbafeadf0cf6ebfaeed38816c6ef1df7da70d26c955354d9afb4ecf75fce2159f7c07d54a467ce54efa60e7d0000 (by decide +kernel),
   replayCase 8 432 0xec6be63b28b3c04cea4d1a8e02426cd284f393604bf82f65143acf0ea73ebcd21b4e735adeca36deb330dbce6e39d651bec481b9ba670000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v72 : Both (70,72) :=
  ⟨replayCase 11 23268 0x7651d13911a87b4a297ad4c890fc8879a1a8a3544d64e1a59ab4ed1ef9e4864e6908f1bb23198514c6ea71310c2c6f76a5f2189415c6689348e5c3cb837dc77560313a93fcffaf3fa4a59a0a28a52bcc97adf504012896d7e3717325043644e3fdeb68e0692a036beee89472753cd6a19948ed08ccdb238d938c12e1066cbd0a31308f135b2c4ec919c028c995958431b846a1068c46004823ee2cebbe8a1b19cb30acbecd66ff21d8e8a1affe6c9bccc9ab3c1ec8a1e79fc927c5224757efccd84322a4361733c2ca30757b593793858159e1b8829fafd4e64c1fc6f0ccd90bd76f9a9494e29b1eeb1eb3c611b8d8b63a177df63afb8d2aae17d7ee61e61142e8baae17d7ecb5aad3cd190dc8ca03943e519fc14ade8ca155c42170b146d4e53132ff9312cea34b7d87d2d97f08f5a51e96d8ec2314cebaf2a0e1a3ed4f2e0e6fd76d4df45433986791fb4b8435601bed9d73ac9647eadb73bedc51eadd56ebdf0496794948dcff5e15ae7ba644972e8d189c4f80b9b267560cd462678a4529a85c82a55763295c9c8e84ef7a9cc9902eb72cd2ad02174d235654b048f3645347498d250bb9f14d54b9d4961bd5289f880712eafcbe8e6c0736255a72cfef2d5247965599da1601ada15348150565807523c0de7fc8334cc50bc36a8a15356c609568426bc0d9b2e37367d3b5b3ff367ef28247c0d29dfd53f60a3f4b8aeb35edf68504ca3bb5931d585fd3cbf6bfdbe3f7c76f0bf3571464cbb32bfcc7072ba18ff95facb3bff2cf1a5beaf790cb4954b4954aebd6452c9dd53792296b3a46e89ad6285116a5b37a18c5b8b2ba4fe24412667a45fc454b9ecae3227f82edec1574eba59fe559f014d974bc2be9dbf183f7d38ee0dede1d4a95299335d59a56378cf230a2e2e34e09d5a671c64c5559a99fb7fe9d6771289df4af04cc5d55352d2b7917fb7c7260f7d19c8150db2015ff18b4e3478d5125d8354fc1344a914e09c989646fb7e6a8a7184a1d1da975e453e6a94055b5f7d58dec3e1b11e174654144f30c2e7fb1b17f6bbd270b9fea0dbe8a3fb525c8d29b2e531561f5dc1d7c3c68e965a97f9f2df3905804ca1da2b823eb3ebbd6c66a577047e7b3528c9ced1e28e5595d531f28c52189451c722970f5619735dc868696299d699e3b4ba0c6a0d496df44149ff8ec695b986f9138ec126290bc703e434aafed4519557218a95d568a5280481feea928cc8dff7db1c3ff4b3fd2597fc888de947a7d1d8eb59e4413fc5355adcefb70848e6a7fdf65247cb9c69d67c7056b976c29731ec5224ff6066c85fc3ad410e18d6a7a58275351d527fa621765da9a452a4d2c945148b5a1b7363a3b3714941fe5c1bfd8552f465e02d7b142e4cc328bf8b66ec0b736e66236c37eb96997f47df55d575042e96af37205a6fc76a6ba8e094662523fd73350aa5d4db02dcf8d19e3b8be4a896311a5c1b7a2f47dbfc770ae3b7fc236e51891d2af198265a7fd27aa9054c5a3b46e38a3476694965185b8e482ba70c27147f86530d451c8a3207ccb51439042918b260895a1f8771990f9788a5698e0a51892d4ecbd14e16454c98ff8deb1c6ead87148a4b386cea1f449f3390ad2a59a45ad133825444b92cb3ac1684d68a56132b0a1429c20b042380470d52168fc428a2a425fe13cfd1451252131496f025648bfcac901f425f4cfad7092f2e8b6d66acc134a229564c52c25628386f06db7d8c2a5385248dcf8a2afe2cd828a424a29b5d7b5dfe5684bafc9bf9391156d34e847fd092acd3cc8add9b6708d35e6c55fe2658a7b3e4c8a2bcb2acced1e8babe19c44a8d2a2eaf9f3f01c133c8aafca58e2b251f641f227fc25173e4538c1453c890d079622990d487f912282e50cb80886507c0e0decc82f01c13e52a4fb02477dfc89c603e2257131349038c2ec01f4511225490f21c5e1c7c22aab26e6ed37eeb5f723849a5c21541cb9384ed0580515213cb9864b0d501cc23c7fc695097b52091d25f60ef7f4d17a7fd5b1451ff7d9ff8a35346ffe34bd3ead8a4538400d12628a2363fab47575432a4d53a834980fda927a4c7b10fa7020376893a8c1a138de7024e190ff28951b03d712df1a4eb19b7d610d4bb390eff9d48660f87947d998856914c663e3efd7635526ab671a4a1f44c3eb6bd0e351792f473ff30a2e495468b63ddc452134071c566a928a4b23d17d390ba31456fb495a87a8d5182524aa792b260d49d528dbff48a2083ab8cd18be312a2938d431412b90e299305148a78d9c15194abefb01f188a3827f82aea7255fcb0ae3045ff3f3843d6e791aa4118853b4aa8d145e445279bef21ac3cb0454a4110fcfefe88b8efe2607fd564c9430dea5eb959c064cfd543897e8c94387b08805414a0e5b973879ceb4b98451d9bed2a2e44948d13266071c687c00ffbb4516a70274e283be72f5b80732601c38802bb4645ac974c82ee567c77772b3a655be85188b126ae796fa4b926bfdcf863fbff137556fb5b7cea2a665c2dcf566ae261f7279915972ba9504284ab9e7536922e77ef497f38ec635c4d5a4335e72f5d68a2ad0ac2eef4992cabf8ca90ad62b29d23790186da86084acc5713a1e4fe7ebd2507ee165a8d886a554fa991be391a1c3d42d172c380f19904ac535d4fec393b548e7abc4faaca5704ffe14265f511d79843e1de90427ef6d72cea21f21d29ae5138d8229d571bc2314eb4df7f568c17a35592a2decf356650ca15543d2f0865049f5559705561f08c512f102b235419421e3bd11497ffadcb8425ace7cef5f75afbaaac9a44597384292c708f4b239d78a017d2829abcfe8c736201ee1728cbbfabd70f377185e847965ffb39d2dd2ddde441c617a38c2efee45e4ebc7c4dc61cf80b642572eec4396ab5c91b38071545cb38e5c3d8e45c2c167528e6a7fd79d58c0f357ecc9a8b0824d5c86ff9d7d5b9d7563840e0d8d72e7a5b1ae56f142453c6914eabd54fe585ee4f55c52297ddc861e9bd8e84e501a803b926b8a9dc7f722ce1e175e38fee75a51b58e5197de1ee238f7365f74b0139ae471d1666629ed2e61da1a9646ca9bdd495f4c4d1437b48ded296e79abf3abd514cdde98ca1a9cce5acea0f70525cff10cb587d4c5d1bcb54a71da4eb53a67f8dba1d2d4ecebaec5472d741ba980cce508a50402a53c9a9886a822d6e8945aac22f004378d3cb1d534ac536bfaab993b6ecd294ec312ade29890aa528cef24351e7ee10add1febd14176dd1e10a77d5aa66c14519c0f8124333839738421ecf08026a7fc0f1401b8c006c0eeb3f48cd8f4d81e10284cb77f72fb2ce75c0e046c4e5c04537901c2180929e6af6629e58c2d85e7ff4e33c77fd63b9f0b86c354c8c296df6501519cf9c125fc71efe38a9797787b55ed4533a73614d307f5c0f8965513420172f5ce96e1822efacac2d4e6b9b224ff731fd17fe64bb3cd88e6046559d255b6e8bff2cb48964d064b0450b4ca370f7d789acc8342228a334d69394ac3cf59eb03bd6a10090c1684281a8a6899a4a8dfdbb50946dfc6a0868e1bf7d66ccd832b42829c20b04238048ca2a64cab74582282023a9d8bbd27f6fe26dc48e5f4c98614e8e09907718108d6f69ecde2669db7eca34966ea322ed390f695eccb562d8b14566a8a0bd314edf4d075e0a1762ec22b8964b146a5892b86a6234d0adfdf38bdbf33226598a34ffa9de936a280abeba8a393ab9c3a67191d59a725e8349101759cb80ab0481eb2281ea48f0ebd2e40e1d0248a802d5114940659d5eec47d80fbab71c53e8ebe972fa473f24546dfc501db17c57c02cdface88d5699017e9d6629932c372c371473825c8d0196b2845227a9d0fd4e6ae0599eaf835de5b6ad1b4e11949c0380a53875c6880729467f7fc3f55da92b9ef571913fc2a08a356ba55fca0e1d10da49ee4c65f529e3ac98ce26e30479f11c71353dc99460ade3290d1cdda6e5a311059da33c80ac1f2602d934e13ac607ccb2ab3770028a14c0019f351403d15da8b08048a1744aa200096f958632a3f91a5090c69fd98a324b7cf7c74f9401a5fb7c0e22f4c3af4c4d44489d96bd0f5f59e2626e370000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v74 : Both (70,74) :=
  ⟨replayCase 7 382 0x156669eaa2c9faef34f4d52415a52b666788708a0c8a2d6679d993d99aeacccd35d1a9582f6c1abc220ffc220476da5c0000 (by decide +kernel),
   replayCase 10 1588 0x574053cca3f187c5e234b86a783aef4422ff4cad4f7384d2cf3853d4c88c15a612fb905ee4af4c159e73deddbbe9a403295996440b67f73bc970d34db36f336db6db045c22c994b01613c11a54e1194bdc9f0bca8d9a7bb666b25cec80794ac705b3a4bc7c7b1ccb080cc99e3ea4bb62c7d50cb1435fcee77835bd8bbf93ef08bc306fb5e4a8b86e54b1cc1f9111329435991054dbacedaef7d9be1f35748b266515ac7a55023c6fc9d919fc05a660b2c676827f79d54ff04fe495a0b84428c1370505c23b6c00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v76 : Both (70,76) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1072 0xf34313f2394c54565552ba2d580e7ca1b79b5b408cec50828e0d84158129cac891222c022215893f4ec45915b1e68e58966f10522646b8824858d95aeab8d12a7837fc76d54175e157fa3a8e78b3fac623c9f80c144a0bf4064a610da6ae10a56080c091023e50a3b89d854d6588b64a02c49581e386208b9392d8f62ce8a2dcf9ad2b514f150000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v78 : Both (70,78) :=
  ⟨replayCase 9 886 0x8d200d09a6fc662c63439718bfa3c67173a010d2561ac146e55288b082280beaef3ff0e06262e16f20790385b33e33bbfe40b0b45e67d9d3d18d3cc5d8c7c2e569e3c7fa31e05ae33473ea0f16387c77fc66b03fe38ef7656bc2f2e71dae2a787ab37643b18d5c339daca1c381e660000 (by decide +kernel),
   replayCase 10 794 0x80a5ecb208dcbcec8dc32e4e956ef8a2d05059da88633d3658b160b09a010ad6020b3fa3f920e7cc6f03583cba27765cc78d914b083fe337f854aa8e7647f2c2cff9dba95193a553a27cbc77853dd1ff8f7953596ea5fcb152b7684321a9b618ff6abc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v80 : Both (70,80) :=
  ⟨replayCase 7 938 0x2768786d5a77aaddd5d86dd59bdc1f67cc5cd9b6b30f0b21492bf805d9244d95a9871a025657f40c8695146d0a53675db2979d45cd5d4b86dacbfcb3eec541a6fcc98f6d4f12f1eb22feb6919a23534565c4b30b8e46e81feb86688d43453ff12cc2e2d97c140d027b22939644c9392026c50f97120000 (by decide +kernel),
   replayCase 7 492 0x32c0900d0c95edfcec94f11609c840d2492d52ce35d0667650e38825744cabf60f1182403c9df9a87169e2899e2867f6052db1648870f1c0670c7270da80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v84 : Both (70,84) :=
  ⟨replayCase 5 71 0x1ca32326f3799c72b70000 (by decide +kernel),
   replayCase 7 200 0x37980a7203499e88d75ecc874993cc0c1e14409cb5b128ede40000 (by decide +kernel)⟩

theorem group26 : Group batch26 := by
  unfold batch26
  apply consGroup c69v141
  apply consGroup c69v165
  apply consGroup c69v169
  apply consGroup c69v171
  apply consGroup c70v72
  apply consGroup c70v74
  apply consGroup c70v76
  apply consGroup c70v78
  apply consGroup c70v80
  apply consGroup c70v84
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v86 : Both (70,86) :=
  ⟨replayCase 8 578 0x1a83f940b61a9eb8fb28b6e78a146726fd75fced9fb2b9b06b5caf3544cbcdf5efc8966ebdb89d572953cce1bd5efb2a8be28021a96ec5629cec288ea5b350c438a2534058e94425d0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v88 : Both (70,88) :=
  ⟨replayCase 8 2105 0xe199590c8c946e36fa2428dd6627d36061b29a384af0ad10cddaf3af280b8716c388595cebc7a18e3f8749ebc9620ffc7bc3858b6800c726cccd1a143da214aca91344acdce67ac9e7f8771bdeb86a8ef6d54eb24a5f6074fdaafe3ab29c2cee9b7773aecac441964bd10264317c9442062ead686361ca53cfe431886cc75024a7d777be36c85259f663a312c67281909419218d8719354f86cc4569966f0b2d151d9b9863997ae557a50aafe5f7677267f7f14a8513ffc17d5912cd9c4c5a63e1ff457a28c48be4a4b58b8aa1a1662e5bd717e1cd37a078a8b0b56dacad0783b4cc6e6c5884656666cb60665149d5256b056e9195e69b7d070ac5a877d96aa03b6be4bd2ecdac0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v90 : Both (70,90) :=
  ⟨replayCase 8 792 0x11cc7668cbfb98f4d6476d4c4d67312257b4923668c1ebad81744cf19248eed1cc4659adb89b4bfd815b7133c91cb9b176d7b03bb26911307c708cee958af239c432e199a346676ec976bcffd52cf3e7c002464d12d9d651ba3747887677efa3752e110000 (by decide +kernel),
   replayCase 7 371 0x48f8849cf88f10f52fdf5f7d69330323ec3045c432e754839f119a494ca20bbf16a5ef5b376d8e38a5efed2ed8a880000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v92 : Both (70,92) :=
  ⟨replayCase 7 489 0xe3470bc3ea78441e288d9f198a6d3d5e5e6c68a59402d53ed08baf022ef015579d55d43aeed7f54f83680eb2327345fbc0c2d601b63838f4a8d1acd1a60000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v96 : Both (70,96) :=
  ⟨replayCase 7 1033 0x72b3847780931082a91a24482e04936330e778466cdb5beee3b14304ef27648034e0313b8ee45fb25c7646b0de6c61acc42bde204ed86f6143f572a2a7ef7ffe6f37f8e1acc54f4322031f9cdd52d122c306461c64ae6466199d3ca3a19def038d2a87947ca2e35c0e52d86c8fd41a4d21826a57d40562256021d4b7a19d0ccb420000 (by decide +kernel),
   replayCase 6 624 0x20789e8ac782615c97513ca772699963ca07b024ea8847f28b14eb0c544c9f89ce66789d90058ad10333e5037bb1037944e904553984c8aff33ada1154e6a9aa6a9ff13354ac8aa67c0f2899fcc60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v98 : Both (70,98) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v100 : Both (70,100) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v102 : Both (70,102) :=
  ⟨replayCase 8 1129 0xd121026186107f659b86764559dc35988db25885553c8a118440920b2ccd670fa314e30f95f9fe8c87e16435e69ef25ac0878d0a67cb19e76be1720bfecd3cb2de58429ec318252dafaa9949f1636b2cc8a94e3997f5e5687518510b25a153a0fe4e06144aefa1e585ae1ea6b24438198297a869921c8579ad7496405a3787191c804c536560885294046fcb020000 (by decide +kernel),
   replayCase 8 887 0x11958b6530d766e546c627fa65e532b3749154e8883d2fce0b7b5de03e11ed7b01683b1c0c850c0965fefec1e9717383626c0005ba95501b285243fed56a905a887f3e937fb8679e5958ec1d6670d1e553b2513fbc675d1fd9388167d9787d54cb428b6b1025415672a4ab59d983bc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v104 : Both (70,104) :=
  ⟨replayCase 8 2797 0x360d8deb02971fe07e049048387baaf55ffc716659f37b8d43ca1ab0c68c16c669a6a7f87b8e3518719be6e6ceb2c94d844b5835911ab6a470b8dcc491841558bb06f844f3990c60b4027d8219b31349a122a2703900c1f387daefad0fdc79b295ff38fb8cc41235eb50abb5b6ad5bf93da27973bebd4eb7e40e462e1703ecc7685ef82fc90b1bc2f8b5cb84d63768c72cded66013000cebca58f7ee3d8511587d4008bbc8cb5361d92f59dc56265daf0575b89393ec19b30e010a08f413e3d66ce5f40137b2632c134e86644d414d33a07c6004789a74f3835e307f0d872cddce59b0f966fc46b5f3d15cb3be3fc441f24b570b617e490bfe5a6bea593e74c7a1895253a2ad7d36d79d615cb3defcb559accf00c4f89b16cdf21940d58e02676bf016cc4e86d989d1a1723ba90e16667271971939724345cc19232472cb17ce4fa251e7f9cbac2c31f22076a855941dafb5eb2315a3b80c189012838960000 (by decide +kernel),
   replayCase 9 2741 0x644e28229cb58de24351470abb47be691565a97201fc3585257a69742090cecfe4f380a69c95495aa4459798c105ea9cbd0559c2957fb1ec7962a6a8b3a4b92e3ff5565e2d4d94e0900d2e2f3a8ac7b1f949855fc20a48590ca5b0e5395ac79c1fd5cbcc50cc5a8a9a472750c17f179c214ff3dab94c7f01fa97e1173d8297acefe0be8518609802bf01ea19c1ffe112b5cff8096978532b1e7ee38208b299e975894b8dd76c6433e8dfeb33d259d1540934a3628039e58405f98cf569c52c4c2833e75c8c5aeba973a64e7f6596458bfa96cb0b4f19ce9c8eca3c475d33e292a3b7904310910428a32b0562970415748f5c6c90abaa19fe8600860a4afe2b5d32cca54bb35d76c55ae9967aa697658a1842a491ae81e29ce8af8a697540cb13c015a1bceaaf9d42b134be74f387c060e82c42bfa076098f31b12dd78e085bf843ac42ec6a047f282789ec85f1c10b8f2ccfbb2e31e760000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v106 : Both (70,106) :=
  ⟨replayCase 9 1692 0x6416a5178a3b2fc9e1a3510ac5c0412f5594496c23bc47212aca17f5aee8c944b54a5efff7c74074d3b528d5942a9b37654362d7ba02e24c55d713f55db247aac581ffedb740a3eaaeaf55f6ded2171ec4efff1387c97c20b57b2ba8fe1d2fb376e56f25dcbf9fd12d0feb894b2e5b75adbfc1567f5ac8c22ecd91c7aa6e8f55a2fff435ef182521def2f77d174549dde0d0017ff6c755ff6b47fb5a3b03b376e45f433bd1dc4a0b23d568f558ddf6992df6f95b7475583a3a50a7cca094f25ad5ef12d8023420a015635eec0d9544af2c0c0e60000 (by decide +kernel),
   replayCase 8 1087 0x57ba002036baff6bb6f49fdfd2d1826b02c75b1e1acd9a7c9c2a20a94af4d2cf02a4fc69f8262e97f9fd644c6fc79995513337451e27ea159e07f3abc10421ceca0963750d8e8d96656fc90ce4d164d08b03a86a5c069c1b48acf384c4251dea2d56533fdd1375a25f328b332ade94597f6cbce05a7b00d336053c19c389de175504f19a66995a970000 (by decide +kernel)⟩

theorem group27 : Group batch27 := by
  unfold batch27
  apply consGroup c70v86
  apply consGroup c70v88
  apply consGroup c70v90
  apply consGroup c70v92
  apply consGroup c70v96
  apply consGroup c70v98
  apply consGroup c70v100
  apply consGroup c70v102
  apply consGroup c70v104
  apply consGroup c70v106
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v108 : Both (70,108) :=
  ⟨replayCase 8 1674 0x618be4a69ca1e926bc9ced8f27091d16c394c351734218721d8e8d857f74a99d704b8620a9d6a22f218d52d11736e0ae615043dffa21ff2191a8709a04bf0d064323939684378e70b6b44ff8a7792171977b0b2c6290e5f361b52bdf5c49828e350c7d9d597389543109855a8e61513fbf89ce593d415364b7ffde41aca2217bb1ea35338b7b7df1080d3fc50efca42db5e599fe4c9db88add466eaa92eabcd8195f4d6fec477185be973211055d08e22b419ca9f0f12c98562eb4d61a9c2d3edb5930a23182615655932e336cececc9110000 (by decide +kernel),
   replayCase 8 961 0xf09960accae09e255b676ceccc1ebaa20a31ee85222294b4cc9d2e8eceec7d9da677998eaeec4338d8b3acf7371b8e06c79198b1d8b9f53130a80ea9c948dcfed2db75419e424a7a92303957fb0daa57e083af62c5af4a7555bb26202afa67e5da9ad35356a252ed5870af1c10072f6b4a9458693fab96150000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v110 : Both (70,110) :=
  ⟨replayCase 8 143 0x35f656fb2d9d52b0fdea8675428b08353e560000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v112 : Both (70,112) :=
  ⟨replayCase 7 1373 0x159a2d26ea9660ac46811a2b0d51bb08a44f55ee53b8d3fe9c82e56f04324babb259e7e627713d39de092a9abb73a4d9348cc8292629867a7c8cd24cd25a254d5d53575df3ddefe7b7234c958a4ef4b4c5290fa5289a31a8d33494955bc90f77ae450314a487bc16cb08f4d6a69a94230c35b6b8d5d5cab95b2b793cd9aafaafddfbc8d43304eabbb7294219a5a8dd5722ac345c965873f97964b1a865591a59ce30d8172d5e3ddd7eaee3d0000 (by decide +kernel),
   replayCase 6 461 0x622ca5fcac42082a4a9250200e106e6850a45a929c18e389a0200be28435d53c1b3392d52d741580cb0dc4d8b198a44a86d35238a9ba57151590000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v114 : Both (70,114) :=
  ⟨replayCase 8 1025 0x1e25433cc9a917b030f50a287643937f531bfadfde3f78ad30951b091cf3fda7fb77f6ccf3f907b4d42d3a2cf39e43f907e076128a4b86d2fb9e611aa7a3700d4b783948b9045b9eca328166f0b3491ad61bfb758e8111a650703463c9a8f26c2c5aa9ab52691c79d81fee5aa96284ea4bba261dd8187e897926b8560ca3977d00000 (by decide +kernel),
   replayCase 5 101 0x46676176b3c4b806d321804c50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v120 : Both (70,120) :=
  ⟨replayCase 9 5675 0x3b19c46c04ced7b3d8fd015d20aed7814399940fd8abff77713bd39cdda0700710ef701a855eedf4e6cdf4b20a6233efa5ba3327228a1c94ec4680bdd32500cea432cb93fe9cc84944d12a92896b825a269cd126effc70cd1035ebad60fa124617f4379c24636ca8d212bde281e0c0bfdddfa120e8ba443257534fe3984b841c3988cb94fc122e01cfdb3fb67c8ee6317fdf447e0befa380c4bdc43038faea47236652eeea4471ff11d70e35bce0619941fd653c9d635ac95e500caf655fe5a46d62d5edac68f2ea8828ca2ca06dcba066f5963b247f654408e20e19c0b243a0440c61b2d397332559fb796b0ee34fea32a1c35032e2ac8822a1f129195b62f5a3eab398463b33f9d908193e310b8264119c63774ce4662f8b4149ef39be12ecd076bef59d1fa2a11bdc3a26f550003606e093518766899d20e2a025d002b8665a64c720ba9056322e9cb6c3343da133b6be327057abc8f7301ebbb1aa573c8e1a4c3a4bacfbcf635561b7bc5cce4687b1407d808cde6d69b1bc2a2f1ce92339c5cce166447a26f7e95d703056c2ccf77dc625d651688c1ec33e2d173e6d862d0d24d2c13903497d50c6a8adbc808cf91cd5d41f44a0610fc29aa20fe6ce2a3ea1ed03ff63b3f6a8e0f71561c7f332d1d8879f705a13442343232e48ec3fa4c0e6939a818c51b28e2bd2c82b672dd75a708cb4af5a40e752bfd910ce16ebaa5c4211281012fb8e10ecb36b15642e6b943e2d7772fdbd71945a2207b0eaa55858f2539311b0d0d8d5dc0d43ff92ec29f034a0a08fc0fc1ca91a8792c30703c5d8a495de06821688b5be06253842c675437642afd4e442c31dcbfc4d8203dc60591ef7785140e31b0f70669c4c3ea7de70e257b8c6d0b877030f17f59fc7143ec2daf685e323ea535b08a864b3648d40c6d5b0a1ed29efbde7d677be321f8caf56f38f796a1f19779bb4c650e460e4134d0c4d6cec1c6ea5fd136e9c32872215520aa082a441c0000 (by decide +kernel),
   replayCase 8 2766 0x88cf7b8fb8b5d60141d3fce0de22c038f18a215ea142d33b9ca9ca2278d609e29c82a72a8fa11d0041a5d016f3e01121445153f64b8291e4b05b76159599469e5ae88ecc57b07774cad21de750615a5c0a352cf73dcfd2e514fedf93910dff6c363868ad8383ddf3286b748ad493fbf98cff497f77feee0418a19ba1ac6a19b5556741235e22fe262c746c741582aebdae87f795652ae05bcf68788d110e0ad9f9bfc718dae90c6eb4ef79e8ede7f6ba2cc12282b9dacb3682a8d715e571e389eeba45b6e337775c297d51bd6c632a3a8e1cfb67779fc71adbe387f142379db518e3857ea851042866548cb2af1c37633b969bed02826e32de2766781b3cf8fedfe1ecf52b35d183619e88cb27b4cb2076288b6ecdcb5be0cb207332b4fd73d05b162986a860f54d153df7ee869ba8a760b7cb20645fede510ef6b1d86c35a860b34430b3267f032613a9e2cc58c6d74c50b7b80fc46733fddf0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v126 : Both (70,126) :=
  ⟨replayCase 8 545 0xd2a5b0c3619c92bbfdd10e75d769aac59e7a8af03051f1ebfdf67ffd3eff7d33ac3962bff1ead2c3ce3de102efabcbe83ceae2c7212c354a8bfaba9f61bf92ca87a69fd50000 (by decide +kernel),
   replayCase 5 131 0x2a1b0e763e89bbf6296089639209fcf070000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v128 : Both (70,128) :=
  ⟨replayCase 8 1781 0xe3203b040cb853856822cb82194f820f1350d2d1a10731679b54a11629ce05940d243c05180bb2f4f2c2c3188ca38c0d20ca051b401d87bc51bae0146b0a850065f7fa806cf077074f997cd84417dfd0b11cea340da4dff559fc1b8c39be22e8daadaed119e509e70e5b9c380bc037c63b2d34505f652ccc9ab14945dce2b5819952f0317d88cb4a1d90d05257d294b9a5c15ee790828216f17a1ac35042f76769babea187469a95300737e2dc302a504c46fc691b1c5ef08f81dd529d11356e5f5a2ceb30f41467faf325c47d103ea7f258611f1ae195adf72ef99cc5e5d0000 (by decide +kernel),
   replayCase 7 556 0x3041a1297268b04d178bf7cadafa407579fffff33b114b4cb516b49b767ff2595880008bda11f9bfec18444d5d26de06525a1b7b38fff9ed0fcf7ed3559bd34bd75ad2218560000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v134 : Both (70,134) :=
  ⟨replayCase 2 18 0x1adb50000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v136 : Both (70,136) :=
  ⟨replayCase 9 7462 0x143969672f43866453cb28508fb899c7d19a1361dcefc3136969f17ae2ca5276e056e0b8f5a9b6840f3dcdbc450d6a9385f901667f19e2628b1ae35f9edff72c45442ff6b2d649650f0be35bff8d7ce65f6e679a04d369456b2cb5ac6284a11f419c85f9cc9c1a838f8ae1587d2d25126505594387789960c355e6c8d61bbfead8684aa26181158455f164364f47615c0c30e5a84aa86f2eefab7a08640c45988378b3c58968615276e8bdff619d177d117fb585415dba72806744a2e38cea35d6e0e65c2a0c14def833862190320e35355e1087b1d287ce36e4f0c88861707bb8ca227349385352a42328dc34581390aa573715815ddb9370e23716b8b7577cc766fc30e14c220835b4e0660538c11152227a2fdeafa7134e549b14af52e17a4f3cab36dba33ef90d98224d24a5828591b2a2320b198e3943e33bc8c2cc4981490308c62b01863e86b02384ccdf73b1d567b6aaf55fc4f784e6344438d7ce7c73bb54ec734b9d863ac676032e763babecb1d63320660b189b693a571ec626d86b4a96958d35c3a145aa4d06ac2d12d4c549ecd96716a93841631e73f45182c5f685999c2fb8343b0c6c7df763e863f85c8a84e433111dc6f39db2f1cf53f4f57865b1ac45f16306c6bedc652c5e134da6ddb35ff67f19dae4bc2e61326150f90fb97b5336d0ed18934b33b216ea690c17382ba021945ada4e4e3ada5609f7c270713fb36e8334cda4596679f269241ecb2de0242c5cea86b97e8830a50098c832263788e43c8c3b43ac61a495615f71cb8443dc6760c4425cb726b8a420bb1cab37dc8c10c42c1d631383b5929e88db25919a35905bb52e75f299a4e9e2d26ff070cd376a93c7b36bfe8ea48c8ecd8add4dbbedbedb49dbde5d8c17e49161bf4533bdab5f67269d9be1ea7ef70a896b610c94d0e3496a7fd824e3e3d130ea252ed1ed3762bb14935e4a49945d52b188c66255ac6bae8cf1f39d6165a6b8f83d5cb38e59c33a60ab25fef6cdb87dc4ce352eec3fd7650f526992ccb944c47638ae04c4116e4e35de17dfd4bfa9593fb0719de0f1ca4d17c58d498b768f785f6c933d5fd2ae633eafad6e3647bef64cad2ce5b86a1af9c585848ecada38a297dcb4ecdddb26748cf597c2fe79ff99b481efbed24f3fcf18da472f79b19cd57d2335c1fc57e2cf95d914d69302395215bc7a74b76e0a87624acec430b23ffafe2cc6a51527e1748e5e347bd5df0be991e22f5f2db7c56bf5d971adc9930f8d5f07ab8cabfa216d48b3a572dca56b4bb93427d7d6b74f5f4d185ed95bc62c6a56cf617d4315ad0000 (by decide +kernel),
   replayCase 8 1917 0x6232b4e0de656109c11fff95196e765105a348514ca9989b628a9ef7b43ba144647ca6582c59967163110c58c57591c34522ad252aab455008cf143070031054f5155e647115958f7fe88616639ff44aca2a4408b4d330fda5e46f7c7b73ad568fad591c58e609895f2cab3878096f2349d52b733c6aba53c6fe02461c1f2320cbfa3670b91a10cdcb7f939fe4e7f7fee4ec349da2597fa195b554330256bc655fa5be7b9515d2e8cf1a184c233c58148f5bf0995b6278a44a8d79d528f54b045a8a97032e41edd17dc7a5d15a76cd019b83eecb9e1c8e1402b78095bb3052bacccaf385155b1269a2b9c270ccb80100000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v138 : Both (70,138) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group28 : Group batch28 := by
  unfold batch28
  apply consGroup c70v108
  apply consGroup c70v110
  apply consGroup c70v112
  apply consGroup c70v114
  apply consGroup c70v120
  apply consGroup c70v126
  apply consGroup c70v128
  apply consGroup c70v134
  apply consGroup c70v136
  apply consGroup c70v138
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v140 : Both (70,140) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v144 : Both (70,144) :=
  ⟨replayCase 9 4630 0xe6096b39333ac3a18285b126566393188749f27a8f24ce971db71c6cb3cbe87d9162fa52559b2a591f95fbc0ce8b91518b30f8a5874e8942d2526c0861ab0de46ff7731465917d0df87a1b0eba763fcacc061b45ea7e115987cf624fadadb9f083e96e6c0d8ef6c8d9517cad74c30db53260d866c8bfda9bd3232a5ee303bf9c72fdb5f993bc1d53aad8445c3d8f7bc008de3dd4badcb1cbad3959e082ca9753c6c2c5186dafe393fca7b1d0e87a90e13fbfe401144f9c33220136344932205eea268c69a76c800c81cccbe0e6ab6112896844cc6472b3e59a31c238d38e9ae0972f759e69c53ce6a627656f860a4a32895446a2553566d38688442362a4e12d01d12085f191420a7595742108d441c6546679773cb40718554df1c2da1af245bc9773f7445e4ba4ef253f824ad783f047c78d41152874ff262aa07427c7961d8ff1e6167742788edb6bcfd25da697c2ebeaef33dd3740b1b1ef99dd587d2e1cc5345d36a5f6bf4203f64b4d41079b24fada4fba62bacd15a18af24287a564cc6a31854d08d499a13413b57e706a39e73a4f6c5e44014975ee920f362b262a93e6a15102f3615f03f38dd671922a432aa9986719dcf0f63cacf526112de4207af6fefec518cb26ba65d63a33e7387d81c4c4698de087c59961c65528dfeba7452fd3305d520559d26cbada9b722b147466026451b16d6b3e108d8df3d6224cda9576a758a37d4a254578650cdd262bded8d8ef401fdf5b91a856708b05ec7e8665fd51bfdd3f9eda65c263365464a60aca98c466795304fc60d2b2e34a9b98c2408920000 (by decide +kernel),
   replayCase 8 2027 0x188cd44a2d713debb3974f2ca8b33bc072b27d1ca9d465ba19507facb01558c5019eeba015806282d6c5c2d7d27ba194753c5e05774e7d75e61d25634faea76560a08aa62862699704150b7d270570d083e230cfd6dfa9c34454d4404387405628656867fb1d8793efce005288a198601d8004ac1289958f3f1286394e37f214744420907b74483bfb605557f93895efa68374ec50360b752e584755566ba55fefa4a8af119744b7373fcf7c47b6006e2c59ecac4fb2ccf774ebaed0c2aba9f63374ecee2aa203381165aecab8f20baa8e7b9e7a1884e5c26e1ac4ba3293cb9f3c49ef096aaa2d9cdb0eaa648ff34916ae9b60afff41cc24282baed75ef0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v152 : Both (70,152) :=
  ⟨replayCase 8 3226 0x19388367e87f03446b4527f69805c1530de23a52cfe23df45b18b40bbad5ffe09c6e47640d0e4c36ee44a6e5b45c6377461152a2a571bf3dac0cba2c2543f8181be57e1a8bddf134459642e0b5704199ec5b824695c36d295b8165753ec3da92b8817bacd1437256f4516e0c38280681b96ac4563adfea7ef8ff52f5c6192ffad344d560ea79da7f52db951e88dd983bfed4f1429c51abcd4dfe73938a561828effe2d29e6f602b11a09c95e9ed5cb8183c1dce0985c243988bedc1a892876a12a3bcca583c1f5794cbad0b59fbd77db6d6e0d197b70d8b7895046d20abedeea59ab6066a5555756af46e4755dab084f0e8bc5c3e38cdd7da1788f12a3f3129b53fcb1ff57bf2a41ef41782548b9e8c85c6f6c1ae3d1070bef93d2e1750b2d63d83e3d2f0f63d47a7bac5e6753524c458fbb479e7e76c13b6b6aa0ed1d54096d56426c55a83b4e41c55d30ff86f82459bb2fc5c6ab039686470f86c4732876be6b241fac8ef57855ef92ce4ccda03579f7ed3b3fade000d8acf6b84c59f608741413937cd8e502361888bbe01600f84e4de8de10000 (by decide +kernel),
   replayCase 8 1767 0x1666583a067cf88cc9c8944ff7008664263da1b83745924c32c693131cf77056445275fd0ac85d1d2f6f885216e019622b07b82589c1edd46be6059fcc49a5098a9e615ba3ed72373f5c12ee4295e599edcddfedc92e5a3b5285aaae90b550794ab814a55d41d1296ba94b4bc1680b66b051d1326984194b44ac8228bf9ae01164596d92d3d2e04a8e5ea699ecda36a12fcd0ca280b3b676573b5b082ced77fe3e455bbff23fb5efe6d730a73e6cfa1da8d9863ae4517673e682d9dbfadd75f340bf7fdfd6efe2d07b7460b2b49cc94558b671235337b769337f03e3b0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v162 : Both (70,162) :=
  ⟨replayCase 8 380 0x234ab20cb9d34cdb506b1f0083b436aaf42b7a2dcaae005e10ae2931333638609efbcd87add99b1a0b3c02b04ecc6d60000 (by decide +kernel),
   replayCase 9 642 0x96aa0eb1a0fe01333b532ebc3895372a9d83b02bbefe013fbefc9ac02c794a5751b48e93c7ffcba7bda2fdf2fe72e66b545b74cd8b295df356758ddfbbe0d75a292c0f81ec5787bb4c5da7fbd27cc7070000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v164 : Both (70,164) :=
  ⟨replayCase 8 2245 0x50a02506b28c8d955e5eda30e250e200abc36d81eb03ab5e0b49ddb36a69f7656402e28d20d66c65ff7cbdf04584a2827bd4f7159330d6d66d86ecebcc604c439a730cdf661c859895603e17a790dd97fa9b0cb50bd54b6ec01459033b7871ed823aba45196192323d57730ca030830cb8c4bb6bd90a945891d393b3d64bb3e20ec1424d7df339d4fb5ee2792f553c03c3d70dcf96b0cbc414ec169373e17c7b2729d823219bae5347a514ad3b35b60a121fd67aa98974ca1e1dd6771cd54b9e7d62d5473589c3809124557ff993363e4adbb126024c47e5a6bf4fb82131ca6a629e1e3e661b98675740c68e450219ce63681f951418fe58eeb5cf31372e766a15596e5db262fb38753bd3782dab4e2b758620348328a3ef80000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v168 : Both (70,168) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c70v170 : Both (70,170) :=
  ⟨replayCase 3 35 0x34ade1d5e0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v73 : Both (71,73) :=
  ⟨replayCase 10 4043 0x3e118ec5738e8dce5ce9acc93593b922b06b1d73969f41bdf9ce5fd579c8692cf6dea1ce5f87190eefb5c5c0e745ded5c68aa9efcfc3b4ceb0aa79c98398661fbf2b97bce83f780f59bf27d5cc7177e1de39f780ff111f39e5177d47eed04c1597e73f8b3b3f96875c8e956070660d8b454e856e8b76a2dc022051be53c5b9144cd1b917c275df45ec8bdb5bb25b51f50744fd40f7ea0b69f5038a526d63ab218e8468b83306edace181188bf2407a022f910208db46ef8a9407406b872457791671c8b5ddd4ddbce55dc349b0881055682adaab0f19e98de49e80d537b8b6b9f66f44db8da8e74ce79cde9d513dd31ce7fa5bfb06738c29fc97395b8f9df39039d339db4e1610b6a019cf9cacf4f96e1edee9839234cf7beaee48bf39cc5f39673d918c287d91e16abada7e359ccca7e96fd09a7535ff47ce7b3d397bbb9d2fc59edb89aeaee72e48ac22b507bf3921ac46b271936fdbdb69ce8ec59bded73e13d32ff1e9cbe7518fc27b05a65a65a642297d0401f298ca92451bb36c256422b03c755cc1ab9c29fc973931b505c296e0093580856b6bbd32aeeda325a4e80d3e29a33bc5192e62c7736b519ae4eb29d84b3593bb15acdb9ca576f7391794f4cef2729f29ef88eb9c75d09ef2d91636618aef4cb39a46594e8bb696438bb399cd11bf0552f718225b610ca5f8f0a7686b814473995c17e21110000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v79 : Both (71,79) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 868 0xf3d8fa00560f995ee4f14891969efb22b7e2eff877dfc27ccad9c54a9fccad89ebd6f9b7d8026c473d2a26c62e2ea4eb7ab807909ff0439c03d46406fb45744fddef9211ca738bc103c187f32f405837779a28020249a6360da7d92b4f60ed86c909b2b6590fce8bd6e51164c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v83 : Both (71,83) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group29 : Group batch29 := by
  unfold batch29
  apply consGroup c70v140
  apply consGroup c70v144
  apply consGroup c70v152
  apply consGroup c70v162
  apply consGroup c70v164
  apply consGroup c70v168
  apply consGroup c70v170
  apply consGroup c71v73
  apply consGroup c71v79
  apply consGroup c71v83
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v85 : Both (71,85) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1416 0x31f06a9e69f2ef45e0cc85e5d50a42f9754e241f9941085320e0dc538354eb2e0d8679b3f789ea9ed6039a46c32ce5a297ed68b5b2679815a57ee6d46eb7d2bd02852a51f1760c2ae5669bc603aaedbf1779b2a740716a4d42d563f34f176a2c66a790abe651d2a5a4c78ef8bbcbbfbc19fe3ff64d8ded03942b43219b8dedab6f49f1c931dc314e81b5708b6f8f020294ab56fe5d28306c33317176320978bab5d6a39f17e0cc5872814f34ae107126290000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v91 : Both (71,91) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2208 0x336fb9a328d5a063d539545f56655f26f8bf77b5ef303ee31f365d87d85eada4643c63447260aab61f5643f3efccbcd03e68ab40f854eb1eaecb54031f82642c65e7ddd0f54d000b26d9ea8e6dab85e80013c91f768b28c8317b1938593b743a27af3e7dbb846df0024c25ea914e423be39fcd806df3e1612a4d8ff41c4b5653621371616ba258a1b7cdfa03f78b185bd33c63dbef2f5002da3635908703e0e61baeafb0bd80df7cfbe77f560fde16ba6247ef0080ff5387ef0bb827dd9d9793b56ae9aa76af7493782be8af719d9e11859b000fb6fb39a16fce166f68765139eafec8a45e4d915fd17f493e629c8f98b92b5d3183a6df3eee1e30d7e74deb25d7cc584f315d8b8ff5feba3604b194e5c31fd25b0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v99 : Both (71,99) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 6 325 0x1e42393cf7f625b80da3279938311e3fbd5e7b6f7e6aef26db448e6fd9793cc448e43f1fb1407173030000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v105 : Both (71,105) :=
  ⟨replayCase 7 485 0x3c7e536987176f76f7573ce5b31ffcb6837e75334c3b4106339ef02beead573ef2d32d4cd98fa9ab2f7e573b4f78c15cd73b4f7779c8e1bdd5cd73dbb0000 (by decide +kernel),
   replayCase 8 1402 0x60fba36f1167700442b19098671c994a4249e6561835e2a8ad0168ad70d7021bd7378fe2eab4b56976b7cd9247db2ecae62880666db991205722fb5b189273078498caab919c85e12030b60cf5ff541bc24c645a0306769f20e2ffee19571963ca003907703063ea03e2e3e422884fbd726c2687da106f5cb17a7e3a3b1c62fbccb4031cc1266e07ae4fa2b8c409ecc00f78f50ce1b41b73d70b41eb9ea8176fbec8bc7cda7d55f3e9f21653e6de990000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v109 : Both (71,109) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 941 0x1fb2df0f7e7cd9b6fc5db6f893ec92a5b107c5c336dc7c96f7ae0349dbd3967218315f88bfa03ddb7c29a1caef8bb42e2a023546e6a4be51f391bec9d33dcd1e2adb72be1e85db7ea3d29a1f734ec0fe98febbd9feee14ff64bdf6c806c3d40021be28f7e7bb9b46c087558c2c694014758e2b787dd30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v111 : Both (71,111) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 792 0x6c9965f3e169052a20e59516cb520c8ef8083151544f9ea2c2c8fbd54a2a5194c21a15545394f5c5538161ff0e4c62fb742b4aeb0921ac34a41c73f1f257a46486483f785f901c74e0610b24195cf94c7a34221e16061eea806f4e1e59f1df006c4e430000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v127 : Both (71,127) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1486 0x1b03d7dd797cfb14faa75edf6bdbd7536d20a745debe8b22e1443c719a109f17fb675902b7f245d6fc275d4b9a2cde5cdbe9ac9442ec5abcd21ab82f334af987c7b8814f52051c78fb7e8e0861310ea66ef56ff7500efb67beefdded7b2df87c1a891e381fa031e2d8831e5f8a8ab7fb437017a73e85e002178c78baec75e7d53761f661bb1a2afc5f8e31fb138c6ec661dfa7bf14e90bb17e218151eeef3d7b7e4a77d39543d79d4cc423bb1c5c7a21f3dbc689cec13cba89140000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v133 : Both (71,133) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 351 0x7d93b72dfcfa33b03c19a145f3ee0cd871edc8ddfc32fbbb45f867ae3f88e9efe23b31b3119b40f9b46fcb670000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v137 : Both (71,137) :=
  ⟨replayCase 8 1127 0x7cf4fac1e99ea3d1b407405ddae7486d3bd50fb4fda0b71a90a1d42a843d2a8d821da749139295385859047036c39d83be52eef797ec33fce4b1eb9eed3dda7eed5dd52d6ebfda7bd5e572b0440e85eaeed7e9ceed079c8eb593ce45634d8aa10fc07d8a48840f67ef55d83a5bb7d7a0b0b309382fa2be85fa28e66185af86e725790c4736bbe783ac6b6ed5e30000 (by decide +kernel),
   replayCase 8 1748 0xf9e9b7ced864d246163653c56a58d457853be0f5f493d2fa7d69fd2fda7f52fa5f624f242ec4f18e2067e8977fd83624fe4d923dc4bf45780f76fb0b6b7e82f981dfe650e9f68df4bf97a48ee95dc07db13fb37fdc5f4219fabd8389b7cc7a97b3fa2b627cca919133d7bddd7d24f01f82caf45ba07ba0fbe5ef4bbdd89f26d01247bf43bdfa0bd2fe7dfa0b701f7ae5f7d0efbb7df643e7dd9a0bd6debebb1ea5830528330ae53312f8655d89f52be7c77de0bf52f82ffb03df52fef0a41f3ef5295626bfa4f8ec780fc23e806715a172597be7dee77ea97bdce0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v139 : Both (71,139) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 1128 0xfd5277cf6ea2da87750ca1950e8d6c7f74639f57ae51b7b21325f3ee771b3ef3f79f8ef8017a97aa7d520fa1fbd8a07468db7c93688140040a3e4db2fea228d86df3e6c07307ff12b550aa5d80fd7fd33e7e29bae9a87c6caae7484753fd54dc62b99bd904906db3e25ec2aeae25e31a03ec822f070a27ad78c515ccd9fe4b1fb1f492e77c37dbbc7e60dfadcd0000 (by decide +kernel)⟩

theorem group30 : Group batch30 := by
  unfold batch30
  apply consGroup c71v85
  apply consGroup c71v91
  apply consGroup c71v99
  apply consGroup c71v105
  apply consGroup c71v109
  apply consGroup c71v111
  apply consGroup c71v127
  apply consGroup c71v133
  apply consGroup c71v137
  apply consGroup c71v139
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v163 : Both (71,163) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2096 0x4565e0f28a4d88e228898b32d15418195ceba8c9c65da836a2aaf173f2a8974de1c4dde27d5bcd072f25094cc4cafbae261751417eb7dd7cab7fbf89b6c660553fb997f2f564c4201fc904f2f109b56ea604e445176cfe1fef12ad97e52f90cf451571015a4cead2749fde1b41fc4e2c9955091903775053a81b6f02188a1d62544b19602cde253a908218b1612a7ba5f5faa9f18997310f8785bc5a78b65eb28157ef015c6bd7983c85979da99803f787d7f2291188b29515652a3be389e08dd441fe49f45caa2e1f241e0ffc4d5c78b04c40aeb097106b7adce45c89aeb49ca0bf5bf8bbc01d01fafdb7db11811f6a9882c3e5eaf4c245af1016263c5bd016dc240a8125cb0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v167 : Both (71,167) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 722 0x3e3a3be52ea6b5f56fb2d08eb15d4ad34697d8f87986eb3ca62a57ed6b47f658dd3b53ba8fb8dab0cbdf6b7ae474e553e2fbf3c6c37adf6b231320a9c4f2f0e9c7cf5f647f5cb7e2f993b9db6f397848cef8a74c3c5eed8297ed60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c71v169 : Both (71,169) :=
  ⟨replayCase 5 201 0x1ac23e8075d86ddbddbae6d8be75325b1f8e1f6a0df0fca6e960000 (by decide +kernel),
   replayCase 8 1286 0x358407e68fe8fdd47d7c1f7a46dc7a92f761e9c6cf16671b6dfa45b7d7c34c5d6a4f56bd4b67bf0ef785f0f4bfa9346ec8db8b70ead6e9975c481577832d5b00b732727db844da915830fbafcf9d780f9a17c845ed590f326905db30e64dceb4e4757a9875b9c8f613d481a02f54c938d56f9b7d8a1bdd63e285fae27d7fb35722d88eef59a7da43d227e4ff64665f647a47483ae80b27327345adf48b67d30e310000 (by decide +kernel)⟩

theorem group31 : Group batch31 := by
  unfold batch31
  apply consGroup c71v163
  apply consGroup c71v167
  apply consGroup c71v169
  intro z hz; simp at hz

theorem allPairs : Group pairList := by
  unfold pairList
  exact joinGroup group0 (joinGroup group1 (joinGroup group2 (joinGroup group3 (joinGroup group4 (joinGroup group5 (joinGroup group6 (joinGroup group7 (joinGroup group8 (joinGroup group9 (joinGroup group10 (joinGroup group11 (joinGroup group12 (joinGroup group13 (joinGroup group14 (joinGroup group15 (joinGroup group16 (joinGroup group17 (joinGroup group18 (joinGroup group19 (joinGroup group20 (joinGroup group21 (joinGroup group22 (joinGroup group23 (joinGroup group24 (joinGroup group25 (joinGroup group26 (joinGroup group27 (joinGroup group28 (joinGroup group29 (joinGroup group30 (group31)))))))))))))))))))))))))))))))

end Green19MiddleLower

namespace Green19Outer

theorem middle_lower_impossible {R : Nat → Prop} {j u v : Nat} (hj : 1≤j ∧ j≤2)
    (zone : 58<u ∧ u≤71 ∧ u+v≤240) (uv : u<v) (bv : v<174) (sides : LeftDefects R u v)
    (zero : R 0) (last : R 348) (aj : R (174-j)) (bj : R (174+j))
    (gap : ∀ x, 174-j<x → x<174+j → ¬ R x) (free : Free R) (hit : Hits R) (mixed : Mixed R)
    (pu : Private R (174-u)) (pv : Private R (174-v)) : False := by
  have hu : 58<u := by omega
  have m := outer_midpoints hu uv bv sides (gap 174 (by omega) (by omega)) mixed
  have member := Green19MiddleLower.onList zone uv bv m.1 (private_shapes hu uv bv sides hit pu pv m)
  have cases := Green19MiddleLower.allPairs (u,v) member
  apply close_private_board hj hu uv bv sides zero last aj bj gap free hit m.2 pu pv
  rcases (show j=1 ∨ j=2 from by omega) with e | e
  · subst j; exact cases.1
  · subst j; exact cases.2

end Green19Outer


theorem OMA.solution : OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro R j u v hj hu uv bv sides z e aj bj gap free hit mixed _privateRow pu pv
  exact Green19Outer.middle_lower_impossible hj hu uv bv ⟨sides.1,sides.2.1,sides.2.2.1,sides.2.2.2.1,sides.2.2.2.2⟩ z e aj bj gap free hit mixed pu pv
