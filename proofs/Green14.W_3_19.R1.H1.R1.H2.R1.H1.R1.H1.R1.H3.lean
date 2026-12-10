import OMAReductions.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Same-side exceptional pairs at nearer distance 72 through 87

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

namespace Green19MiddleUpper

open Green19Outer

def batch0 : List (Nat × Nat) := [(72, 76), (72, 78), (72, 80), (72, 82), (72, 84), (72, 88), (72, 90), (72, 96), (72, 98), (72, 102)]
def batch1 : List (Nat × Nat) := [(72, 104), (72, 108), (72, 110), (72, 112), (72, 114), (72, 120), (72, 126), (72, 128), (72, 132), (72, 136)]
def batch2 : List (Nat × Nat) := [(72, 138), (72, 144), (72, 152), (72, 162), (72, 166), (72, 168), (73, 77), (73, 81), (73, 83), (73, 89)]
def batch3 : List (Nat × Nat) := [(73, 97), (73, 103), (73, 107), (73, 109), (73, 125), (73, 131), (73, 135), (73, 137), (73, 161), (73, 165)]
def batch4 : List (Nat × Nat) := [(73, 167), (74, 76), (74, 80), (74, 82), (74, 88), (74, 96), (74, 102), (74, 106), (74, 108), (74, 124)]
def batch5 : List (Nat × Nat) := [(74, 130), (74, 134), (74, 136), (74, 160), (74, 164), (74, 166), (75, 77), (75, 79), (75, 81), (75, 85)]
def batch6 : List (Nat × Nat) := [(75, 87), (75, 91), (75, 95), (75, 99), (75, 101), (75, 105), (75, 107), (75, 117), (75, 119), (75, 123)]
def batch7 : List (Nat × Nat) := [(75, 129), (75, 133), (75, 135), (75, 153), (75, 159), (75, 163), (75, 165), (76, 78), (76, 80), (76, 84)]
def batch8 : List (Nat × Nat) := [(76, 86), (76, 88), (76, 90), (76, 94), (76, 96), (76, 98), (76, 100), (76, 102), (76, 104), (76, 106)]
def batch9 : List (Nat × Nat) := [(76, 108), (76, 112), (76, 114), (76, 120), (76, 122), (76, 126), (76, 128), (76, 132), (76, 134), (76, 136)]
def batch10 : List (Nat × Nat) := [(76, 144), (76, 152), (76, 158), (76, 162), (76, 164), (77, 79), (77, 81), (77, 85), (77, 91), (77, 93)]
def batch11 : List (Nat × Nat) := [(77, 95), (77, 99), (77, 103), (77, 105), (77, 117), (77, 119), (77, 121), (77, 127), (77, 131), (77, 133)]
def batch12 : List (Nat × Nat) := [(77, 135), (77, 153), (77, 157), (77, 161), (77, 163), (78, 80), (78, 84), (78, 88), (78, 90), (78, 92)]
def batch13 : List (Nat × Nat) := [(78, 96), (78, 98), (78, 102), (78, 104), (78, 108), (78, 112), (78, 114), (78, 120), (78, 126), (78, 128)]
def batch14 : List (Nat × Nat) := [(78, 130), (78, 132), (78, 136), (78, 144), (78, 152), (78, 156), (78, 160), (78, 162), (79, 83), (79, 91)]
def batch15 : List (Nat × Nat) := [(79, 97), (79, 101), (79, 103), (79, 119), (79, 125), (79, 129), (79, 131), (79, 155), (79, 159), (79, 161)]
def batch16 : List (Nat × Nat) := [(80, 82), (80, 84), (80, 88), (80, 90), (80, 96), (80, 98), (80, 100), (80, 102), (80, 104), (80, 108)]
def batch17 : List (Nat × Nat) := [(80, 112), (80, 114), (80, 118), (80, 120), (80, 124), (80, 126), (80, 128), (80, 130), (80, 136), (80, 144)]
def batch18 : List (Nat × Nat) := [(80, 152), (80, 154), (80, 158), (80, 160), (81, 85), (81, 89), (81, 91), (81, 95), (81, 99), (81, 101)]
def batch19 : List (Nat × Nat) := [(81, 105), (81, 117), (81, 119), (81, 123), (81, 127), (81, 129), (81, 133), (81, 135), (81, 153), (81, 157)]
def batch20 : List (Nat × Nat) := [(81, 159), (82, 88), (82, 94), (82, 98), (82, 100), (82, 116), (82, 122), (82, 126), (82, 128), (82, 152)]
def batch21 : List (Nat × Nat) := [(82, 156), (82, 158), (83, 87), (83, 93), (83, 97), (83, 99), (83, 115), (83, 121), (83, 125), (83, 127)]
def batch22 : List (Nat × Nat) := [(83, 151), (83, 155), (83, 157), (84, 86), (84, 88), (84, 90), (84, 92), (84, 96), (84, 98), (84, 102)]
def batch23 : List (Nat × Nat) := [(84, 104), (84, 108), (84, 112), (84, 114), (84, 120), (84, 124), (84, 126), (84, 128), (84, 136), (84, 144)]
def batch24 : List (Nat × Nat) := [(84, 150), (84, 152), (84, 154), (84, 156), (85, 91), (85, 95), (85, 97), (85, 99), (85, 105), (85, 113)]
def batch25 : List (Nat × Nat) := [(85, 117), (85, 119), (85, 123), (85, 125), (85, 133), (85, 135), (85, 149), (85, 153), (85, 155), (86, 90)]
def batch26 : List (Nat × Nat) := [(86, 94), (86, 96), (86, 112), (86, 118), (86, 122), (86, 124), (86, 148), (86, 152), (86, 154), (87, 89)]
def batch27 : List (Nat × Nat) := [(87, 93), (87, 95), (87, 111), (87, 117), (87, 121), (87, 123), (87, 147), (87, 151), (87, 153)]

def pairList : List (Nat × Nat) := (batch0 ++ (batch1 ++ (batch2 ++ (batch3 ++ (batch4 ++ (batch5 ++ (batch6 ++ (batch7 ++ (batch8 ++ (batch9 ++ (batch10 ++ (batch11 ++ (batch12 ++ (batch13 ++ (batch14 ++ (batch15 ++ (batch16 ++ (batch17 ++ (batch18 ++ (batch19 ++ (batch20 ++ (batch21 ++ (batch22 ++ (batch23 ++ (batch24 ++ (batch25 ++ (batch26 ++ batch27)))))))))))))))))))))))))))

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
theorem onList {u v : Nat} (zone : 71<u ∧ u≤87 ∧ u+v≤240) (uv : u<v) (bv : v<174)
    (even : v=u+2*((v-u)/2)) (shape : OddFits (u+v) ∨ Fits (2*u) ∧ Fits (2*v)) : (u,v)∈pairList := by
  have valid : oddSteps.testBit (u+v)=true ∨ ordinary.testBit (2*u)=true ∧ ordinary.testBit (2*v)=true :=
    shape.elim (fun h => Or.inl (inOdd h)) (fun h => Or.inr ⟨inOrdinary h.1,inOrdinary h.2⟩)
  have table : (List.range 174).all (fun x => (List.range 174).all (fun y =>
      decide (((71<x ∧ x≤87 ∧ x+y≤240) ∧ x<y ∧ (y-x)%2=0 ∧
        (oddSteps.testBit (x+y)=true ∨ ordinary.testBit (2*x)=true ∧ ordinary.testBit (2*y)=true)) →
        (x,y)∈pairList)))=true := by decide +kernel
  have row := List.all_eq_true.mp table u (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row v (List.mem_range.mpr bv)) ⟨zone,uv,by omega,valid⟩



private def rowBlock : Nat → Nat
  | 0 => 0x241c18e0138d48342852e01c89ea13bc2d00ac419201cd3824d891043a98ba9213078c1cb460e0f4126345110253c18de73320c482a2896b
  | 1 => 0x52812e043810a024008801b804d4a04fc13d04e853a0ce63388ce033794dc836a8d8c362cccc3324ca731a8c64301cba72c14b042b1c9ca
  | 2 => 0x279c9c526a898925a092723a88ca2324868209c7c61ea87a91e2c7681d2c74a1d1c72a191860b18285ab13404ca0f383ca0a2824a073814e
  | 3 => 0x338cce23314caa3294ca2321cc85320cc683188c473014c042f94be42f1cb682d9cb652d90b452c9cb092b9ca8729a0a25281ca0427a49e8
  | 4 => 0x3a04e653988e613930e423904e253808e013788dc5370cdc2368cda2361cd853608d673594d64358cd62350cd42349cd253488d03339cce5
  | 5 => 0x6e89684599966458912e1490520147851c146051614505121420506241050013f88fe13e88fa13e04f653d84f213c14f013b88ee13b14ec3
  | 6 => 0x5b0152054414d04b4112044010d04200f003a80d203340cb03240b0023408b01bc06b014804c012c04a00c803000b9d027389cc27089c02
  | 7 => 0x11b046a113444b10284060fb838e0e3436d0d3834b0cb830e0c343080bb82ec0b382ad0a2024e083820807bc1cd0644190063c18d05c016e
  | 8 => 0x1a1866b19a8667193464c192862b18a460d17b05eb17a85d0172c5aa169c587161854e14b452a1428506132c4c612b84ac12ac4aa123848b
  | 9 => 0x211482a20248041fac7ea1fa07e71f287ab1ea07a61e9478a1db076b1d9c7661d387461cac7281c2c7071c186e81b406cd1b2c6c71a24687
  | 10 => 0x269c98e2614984259c965252492b24a0926249490b242890524108ec23a48e8232c8c723148ab22a088b2228887221888421ac86a2194847
  | 11 => 0x2e14b842e0cb6a2ca8b292ca0b242ba0ae42b2cac62aa8aa92a94a8c2a10a692994a642928a472914a2a28a0a0a2824a0527989e4271c9a8
  | 12 => 0x3718d8135b0d473514d02331ccc23290ca33218c823124c45310cc423104c283098c253090c233088c022f9cbe32f28ba82e90ba32e88b87
  | 13 => 0x48a1221468510143890e143050a242850614089021401d0053f14fa53e08f453d08f223b04ea53a18e823888e213818e0537a8de93784dc7
  | 14 => 0x7609d447489ca27209c627109be26d89b446d09b226c09aa36a099a46611983651192362118245e117645c116c65a996884c052c14a85261
  | 15 => 0x5a814c04c813004a410c03c80ee033c0c602c80ae02b00aa024808e021807001b4051013c04600c402d00b002b00a9e827909e027789dc2
  | 16 => 0xc4030b0c242f00bb42eb0ba82cd0b282c60aa82a80a18268092c24608c022e084820b07c01ee07ac1ea07a41cb07181b006b418b062016d
  | 17 => 0x1220487120c46e11b446b11a0466111842e10b442a10a440e10343cf0f343cb0eb43ac0eac38a0e2036b0da83680d3034a0d1832d0cac32a
  | 18 => 0x16b85ad16a45a6163858415b856c15ac56915a05661534549151c52c14a050e1434509142050713b84ed13ac4d113344ad12a048f1234489
  | 19 => 0x1bac6ea1ba46e61b906cf1b386ae1ab06aa1aa06a71a9868b1a2868819b466919a0665192c62d18b0628189862418105ed17a45e817985c6
  | 20 => 0x21a4866212884320b082920a0826209080720187e51f907ce1f307cb1f247c51eb07a71e247871e1074c1d247451c9c7241c347041bb86ec
  | 21 => 0x27b09e327309cb26a49a526909a3262896a259094c252c947251892c24a892924908eb239c8e523908e323348cc23188ae2290889221486c
  | 22 => 0x2f88bc62f0cb8a2e24b822da4b622d38b4c2d28b432c98b0a2c1caea2b94ac92b0cac22aa0aa62a90a6c29a8a632938a492918a272890a06
  | 23 => 0x3830de43728dc136b0da73698da13628d6a35a4d613524d4134a0d243484d063404ce63390ce13328ca63284c81319cc613118c293030be6
  | 24 => 0x4b992c94b1d2a64a29268499d22748991a9461d128439d0a741a104240a10023fa0fe53da0f623c28f023b28ea23a24e683998e283898e24
  | 25 => 0x6c0dae26b11ac26a11a466911a0668119e3659190463918c361118045b916a5591962555a5428509942550193a74da13664d193284c21306
  | 26 => 0x7d11f427c8df027b89ec27a85e637989e22780ddc47705da37689d627519d43738dce1720dc447099c236f19bc46f0dbc26e11b826d99b06
  | 27 => 0x8a0210082820608101f107b41e706c41af06b0168053c14b042c0f103b40ec03a00ca02bc0ab02a008c0224084019c05301200287e89f81
  | 28 => 0xe183700d983630d3432c0ca03240c183030ba02e70b242b00ab82920a4428f0a3027009b826c09ac2520944249090823208c422c08ac22a
  | 29 => 0x138c4ce131c4a7129848a11bc467119044c112442f10ac428103040b102040710083ec0fa83e70f1c3c30ec03ae0ea03a60e4038f0e3038b
  | 30 => 0x17b85e717345cc17285c917145c216a05a4163058b162458815a856715945641528545150852b1498524143050b141450414084e8139c4e6
  | 31 => 0x1c947101c3870c1c287091c147021bc06ed1b946c91b086ad1aa46a51a9068e1a346851a1068219bc66e199064e191c642189c608180c602
  | 32 => 0x2698986260c982250c942243890c242490223b88e622bc8a9223886e219c864213c84e212c825208c80c1e907881e147831da47641d0872e
  | 33 => 0x322cc4a30a8c213028bec2facbea2fa0be12f2cbc22ea8b862d98b632d2cb232c38ace2b30ac52ab8aac2a9caa32a2ca6b2998a4b280c9ac
  | 34 => 0x4028fea3f1cf893d30f2a3c1cecc39a4e4b38b0e2a37acde83730dad36a0da435a0d663530d4a3518d2a348cd0c33b0ce933a0cc132b0c8c
  | 35 => 0x5199449511540a4fa53c64ea93a64e153474ca52e84b9d2ca4aa12884a191e9479d1e647191a84629168451d0e8431d08241a904c4129027
  | 36 => 0x5f117a65e917665d157445c997245c216e85b996a4591562958a1606569958655a1565551954554a152654254e653954ca53194c55219467
  | 37 => 0x6f91b636c91b046a99aa46991a626891a0367999e467119a36619926649190663218c663118a6622188661998646121845600d7e55f917c6
  | 38 => 0x840e0437f89f827d05f227c85f017b85ec47b0dea27a11e617911e417885e017785da17619d817585d417419d017391cc47305c867091c04
  | 39 => 0x7441cc07241aa069817205c414804c4126044410f041810203ac0b1029808f021c08201c406c01a80630124047011004200bc027870a182
  | 40 => 0xe1c3840dbc3690cc03260c1c2ef0b982cc0b1c2af0a902a30a4028d0a0826d0998264093c247090c22f08a42110834209081c1f207a01e6
  | 41 => 0x19986621924630183c60517905ce171c5c4169456d1588544150c52914884cc13244b0121048211a44301090423103c4040fa43e60f943a7
  | 42 => 0x27089c126b49a12584944248c90d240c8ce23108c3228c88220348021fbc7ee1f847c41f0c7a31e347821dc076e1d8c7441c206c41b0c68c
  | 43 => 0x3034c0b3024c033004bee2f38bae2eb4bab2e30b8b2d84b4d2d24b2c2c88b062c0caab2a38a8329b4a4328b8a232830a0227b89eb27249c4
  | 44 => 0x4619166449d10a43a90e942a108a422506b411d0093f24faa3da8f4a3ca0ee63aa8ea93a30e64382ce0a3724d8934accab32a4ca83224c2c
  | 45 => 0x6119826608d7c85f1d7a55e157485ca57065b9568559a566757995e556a158856155275415488521d3e74c852ea4a9d2294825208471d1aa
  | 46 => 0x7e85f847e0df627d85f047b91ec17a05e647891da47491d047291c847191b866d91ae46a0da43688d9c6669998565999636415903638d8a4
  | 47 => 0x60816f05ac149051c1440508128042410704100e903440c3029c06800cc0298e8e3438c0a28287121c3850a0e2818a0448105fe37f85fc2
  | 48 => 0xc9c3250c103020b902d20b2c2c50b082ab0a9c2a60a9428409bc269099c2480914226083c20c07901e307481cf06a01a506901860610183
  | 49 => 0x13084b112bc4a912904861214470118844f11144271098422104040910143ef0fa03e40f443c60f143c20e903910d903490d1c3450cbc329
  | 50 => 0x1cbc7261c8c7031b8c6e21ac06a21a0c670198c645191062e189462318045e517885a316885831608570153c5411494510143c503133c4c5
  | 51 => 0x2b34aca29b8a4d2910a2b2838a0d282c9ce2630963253894d22b488c220c863211084220b882b20848031fb47e91f8c7c21eb87a11d88743
  | 52 => 0x3c9cee93ba0ec93a90e8b39b0e6a3924e0d36a4d8335acd4b33acccb3234c8a31a4c633134c2b2f24bc12e84b422d04b2b2c08aee2ba4ae3
  | 53 => 0x50a94294ea13a54e293874c1d2e94a1d26a49191ea472d1ca47251a745ad169452d14a44a910743250ab41b10673f08fa83e1cf693cacf29
  | 54 => 0x652194664a190863998e562a188361a1863602180660157e65e217865da17465c957095b9d6c55aa56a85a25647559d529529d4a551a1447
  | 55 => 0x7f11fc17e91f247a91e047599d64740dce67319cc37295ca37205c066e99ba46d95b466c99b236b8dac56a89a866999a65698da42681d965
  | 56 => 0x3bc0e203100c20294085019406401880260094024990a5c2930a4828d8a2e38b0a283890a202878a184858a1028312042808a0218009fe4
  | 57 => 0xf043a90e243850e083650d083310c042e90b882c30a2428509c824408901e2071c1c407081b206ac187061416705981620518145049c123
  | 58 => 0x1e8878f1d8474d1d047221c046a31a8468118885e316bc5a1164058f161456f1518523148450113944e213104c1128c49011104420fc03c4
  | 59 => 0x2c30b0b2c04aeb2b88a822930a4228a49e1270c9af26b89a2262c98125b896d258894124b8921243c8c2223488121b484120b480f1f347c1
  | 60 => 0x432d069412502c3fa4fcb3dacf2c3c2ceec3aacea83a28e6b38a4dab3634d293434d0b33b4cea3334cc33130c2d2fa4b8e2e04b6c2dacb0d
  | 61 => 0x5ea17475c9d7075c156c95b1d649589d6075791547542150753a1489512942750213e84f293c74f152a949ad22a482d20747a118944ad109
  | 62 => 0x7199c637119be66f95ba76e8db676d1db056b9dae66b19ac3699da45689d9c5661d9686515943649d92563a18c5619d828609d8255fa17c5
  | 63 => 0x900a3428d062a28912224888a1a4868a1a1858e144849212284860c282920a2821206180120017f0dfa57c95e83788dde47499d237285c85
  | 64 => 0x9b0a602960a542918e461910a403
  | _ => 0

private def wordAt (idx : Nat) : Nat := (rowBlock (idx/32) >>> (14*(idx%32)))%16384

private def readCode (data pos : Nat) : Nat × Nat :=
  let w := (data >>> pos)%65536
  if w < 45248 then
    if w < 31744 then
      if w < 18432 then
        (wordAt (0 + ((w >>> 11) - 0)),pos-5)
      else
        if w < 28672 then
          (wordAt (9 + ((w >>> 10) - 18)),pos-6)
        else
          (wordAt (19 + ((w >>> 9) - 56)),pos-7)
    else
      if w < 32768 then
        (wordAt (25 + ((w >>> 8) - 124)),pos-8)
      else
        if w < 36224 then
          (wordAt (29 + ((w >>> 7) - 256)),pos-9)
        else
          (wordAt (56 + ((w >>> 6) - 566)),pos-10)
  else
    if w < 63632 then
      if w < 54464 then
        (wordAt (197 + ((w >>> 5) - 1414)),pos-11)
      else
        if w < 60560 then
          (wordAt (485 + ((w >>> 4) - 3404)),pos-12)
        else
          (wordAt (866 + ((w >>> 3) - 7570)),pos-13)
    else
      if w < 64704 then
        (wordAt (1250 + ((w >>> 2) - 15908)),pos-14)
      else
        if w < 65292 then
          (wordAt (1518 + ((w >>> 1) - 32352)),pos-15)
        else
          (wordAt (1812 + ((w >>> 0) - 65292)),pos-16)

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
private theorem c72v76 : Both (72,76) :=
  ⟨replayCase 6 856 0x2aa62241244670b5294453f5644499ea04034e1a877835f4efe1310311b9467f574e05d1026793813c1819c150b04950262249ce10527cb096b2a5acaaba0c46d9c4424444623edd41b57891188e929c30f486809ed8f383fdb1751188bfce01904814271841dfd20559110000 (by decide +kernel),
   replayCase 9 4026 0xb11483aca0f6ad21fd53dabe92a10ddfb4fd24ae9425daf11a5fc013dc7b58aa9b8e97b57a502a86057294b906d3f05680c060b08ab5aa4a689da765668a6031882f381a7005aa22b144c89902661fea8a7c2725b1b929e0c7fcf157c4667c3711abcf089a2236c5fd349ffe2e8c5339a7dbb341eaf7f3929988c46afa59fd8741492a8d28404e13fb766823f8529c2805283035b8fab0aee3dac69557b6e96e3aad014ab60b480230d103e0c4da05b155a244c093445411cbaedafd371549569825c854c46b491270201a0a44eeeabeba9fda57ab7fcafab7bbaf3b40674455e19d052b02e7cd93f414808e52b9198e398e55bc774a70312dc188025d76bde69b4c4a092ad54562a8326cb58a4fdb06ab763c162a7026daaa9ff99f5d81a4e0b05f561136a11e0c5416b1d7ca31c13560c1889154234935b09fbb20aab4897d5691f5b293a92d8bea25fbdaaa6aeeaeaf5b388d8c235ef788d8c9a3dbb34351188cd0607bdeb2829152487119c0ddb5220dabc4d25341c3116916411a86238ae67a64c675783de4ff3406e91baed1a7268d40d21d7b77db0a50b11bb5e08a666d0ee3d3210dedf5119ffc10d74a7775ffc11087f7fe770ee3ab7b70aaa4256f8ad018282bed046b1cace01afa410d46650240a29f88d188cf5004249c62231c3f85288f8a33779052b92982220f0a042923a51fd1b5870000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v78 : Both (72,78) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1911 0x161e6d15034dd4b9a35f2c758efcf40ab20c4fe8a488be4663e8c5795e6854c927a6941b9bf17e633447454ad11f69fb4e8c21331ff46113a6f4925f9c4dd2fa29309a269e85d0b66abc099e27a12bc33a01a9bba46cc66ae0dcf99dee7ba8fe3f4ed65e84e1e4b39f379abca949a802025784c666d155127488331a576e7f7c2558f80bb6f808abe0331f803a029afe7935c46bce978e7497b65324d15e5aa94ba6e1fa0e760c3f42e90751f26e8900af0864f4543cda16bc8e495e1342c3f4559ad1534626b6f6429ad066388d9e3ff1650888626eb51d18e1e6819a051d1c4123ca148f249fc53f1c4a314c80440000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v80 : Both (72,80) :=
  ⟨replayCase 7 712 0x64bfbc10453c2d05fb78924a705bd4aa781623c3c688d44f3a3c89d516155047ebbf30551832d8a9aa754584c3f3118bd1edc8893d13d1fe387ed413053370a99759f60388982ed33f7cdb11d7a471a96229bf22719250fd110000 (by decide +kernel),
   replayCase 8 2012 0x889734989187ea65fa3086ba6233f1d5329bf2a080c63c2668fcdfa260356c93dc082b5f177f8ac055f43461456640584a509f1328a809a1fe2e54d1fd213811fa3979669fbe26549811c4041a53e267e25998999aa0158e6cd6638c00d30687f8e9a352319a0014ee07bc80ee5838d3e260284cb6e29afb274a28f7523a2bf21532ad46bec9221afb1509bf3488d22998d1488a15c73b9932349abedeabd192c1f175bdb9dedecc60ec9a1fb43aaaabd62a468caec57f94266d48fdb14fd5f14ca585323f55eea99a66034cc61d55f4cd84d551b4ac5513856c850c874fcd7a19c23d0cfd831c69fc348f28c92fd4ce9f47a536b14cdd569b0f66e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v82 : Both (72,82) :=
  ⟨replayCase 9 495 0x3616592b2c24ea23a81d2485706540aea074888da3416a028588cc1ea8e977978524e2200319713cde788a19116441265114f11f59e920a0e1072aa44eb30000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v84 : Both (72,84) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v88 : Both (72,88) :=
  ⟨replayCase 7 197 0x164ba7105363adcf4e5913289119b668433fbf1931644523d0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v90 : Both (72,90) :=
  ⟨replayCase 8 1798 0xa66608ce46e2c88a5f20bae48825f1f3bf16022391ad9fb4a40f80e469b6ece7ecc511fb900ce8ccfded2267b825f3d41a533df1ae8c9009c189f54a5bf8a71ae7b4b465f3e45e45ebb8fbe85821018fd98882b1b26731a99c8d118c3ab5aeb8b5d6c36e3f8ba56e8f71bc1c58411bc7067b7a8dfd8f4608d016cc4acab4c8d6cf48120a4c8d383a93e667496464e2327c9f1182e90d21b35d7fdcc71d7e9d6d63e2d7b592446bedf88956ba436e6b5a7ab5e9b4eb2e9bad2b288a500f15f9eb23782d24b233269e4e4c8d5bb373c8db7059c1c57dd2adde113705e096c8dc15b0000 (by decide +kernel),
   replayCase 8 2011 0x162269c8927c6319a89e1c2608e484804f3b924ccf708bb5a525c0724646e6f355b57a556d5fedc3420d4c55b180480982af932ed5f3ab4e68ca52d532eaa2d844a723461288c222391b4871648fa536e45038e8dd47d45eec88ba04ab2fd0b11907363a756635eb235b388912e48749ce10bd260c3120ca5a49d690aca70df6f761205593aea290e0b11db9967923752e93eba93e49f8b64f74eb23724646c8c47499226489c839193e48d49662b6c8ffade4fe48da788a5b896a7dd9a431340bf95a75b49f167099227cd583270256fd7fe19e484b921c652173ae46dc7356db726933fb1c1b23724485385bbb0a439337b4dfd8e7d91e7095abe0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v96 : Both (72,96) :=
  ⟨replayCase 10 879 0x26cc464fb7d86c200c44d3369f0de588fc4e1b161e4ae4ad3ecea89b6b2c5769fe0c164c0b18194b9bd90ce00b66ce9febbe180b20926b3905564de3665f5d31c95d933625d8a0eb9f65cd24d93558cc711fbfb62a4921be0ca47b76be85fe7bef482130aeab33d7798d921223040000 (by decide +kernel),
   replayCase 7 619 0x447471154e746826268d0e0e9c033ae9f558cc6f2520827025da5608d697a153ebb4d56950e77aa28eb6d3b49ff6606a8ceb9ea928c4edcde6e6f68d78611720cc58b9a3309bb276cf3d079be3e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v98 : Both (72,98) :=
  ⟨replayCase 7 1210 0xac90d11a36907ac1a528fac9c10d9eeb4310186e7cab32be66da20ab24b0e8d24b1a4290c6b8d63e926230488b150d93c09c549314f71f0333e0e7b64d8812bb284be307ad0e6354a1a88551738984c1230c0056b88db24ab79860a0154405630c6d8f1f751052e18a438d4c0360664c874ab31198208caaaba660b11caf3744507311b6f182ad880d91b64220850c880f6a409db137070000 (by decide +kernel),
   replayCase 8 1305 0xe8b6ce3a0c47a8acd6928e55d25ca3114bf361d2e3e259bef71319f1f16061a7e70488f41663349c89475050c46af81244b02c03b82ab030a4e26094f349cd51690331118ea70708a00d0bd2511459b70140622590034ad2b015660e3ed43c7d1180e0821e23188c30614441d8b565454ce9036c8ce083102f08922d9a2d3c47f82f1f4921826928e51f5a0609a48814677888623b220f8e45f64a33ded4240cf68ec50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v102 : Both (72,102) :=
  ⟨replayCase 10 5141 0x5cc74c9e3317c198741a5001f7676bb0e9c548043514460f1b5c2a7630a07d4e1e59f699027fe8ca41c3070e94c60956795be3bace58a362381b2dda5ea3152a1c7e9d301f6ef3787364473de6f8bcc3e95fe6408db72ffa041f3bcc346e1d0773c1907346ff795e23e95fe65af144cd81ef4700751f95f0c829953da7d334ced4c4847085449453390625114b317f97e723c4854ca71139e9539027a67f320a229dae508150e150e4cb874c99d650dec9abbc5d32a13fc626a9c60e188dae88d31cdf2e92ea049074beee9aa5df69871fe7296224a2938b8debf798a99f698665cca74d3643114aed447dc6cce0a79bfcde1c5b898398f3d67a5120065d0fe33b97fb27cdf498318f9be50f69258b716e31674a5e8ab28d8ca5d471d2511a5e0911268d046d2e822242447b558d6232e44694c10cc1c848b631f01a54d42e0fa3d2c6398e9ac638c43019759c6b20413f140ea45331f0c406232ee8f2320d1e4674a722e3fb678d7a8fb5d048e9982704483830e944494f7a26990dd08882a8207c964a673efa5439f7111049694a892f44c592d29c554ec6022e18168dd70e8f7ca662396feec0c7303a7656f6e7f484bacfd13d1f11f7d5a8b50a6447d9e2cb8884cb61b85180dc2c63b52d91923398d4dec26756c5316b8cd4a36ce6b11331fadfe2a0923006d26fd4ed88818c012f53b6db21266c153bcc3fd51b6c0db29e8dd1e0cb8db6451b65f357b31eaf68ff5b8499b2487dfe079bd91324384970b5a3edeed656358f28b2ce65eb1bcb1b563c57f6f66fa01b976284abdb0e0153ff67c79efcff4183a8e3ac7c798063613646f8603c44d90f1165925bd4b8119a2440672e12934e24cc7fb68c902dcee9d5e188ecf6b46b476ba994bab7d4eddfe6c410000 (by decide +kernel),
   replayCase 9 1859 0x1623a3494ae8fbe998df318fe644f4a6314a3a902f05b9b6da152c63d6c1f8ebb2bc85ab18c4329063994b3752b46069f4f37508497372b18923f9020220c4409136b12d56a66a2a673ee28270f9004cfafb8109b660489a7c9d2b464442226310e8da8b6b36b029e31b6d6b259f7b043d2bb3198e3a8ffab6038c747d94ef06eb1038c731e63ef80b9dc39f6d65e8bcb2d1323e63054df8e64bc354675b42f17f2112ca27b3169badaca499384a52162890bc3d295189c8529758a7b149e31d0b48c8f8c44148844ac08e223b589274c83c3d4c9016653a914a2ad37f76fc83d0d526c8a7113869f0000 (by decide +kernel)⟩

theorem group0 : Group batch0 := by
  unfold batch0
  apply consGroup c72v76
  apply consGroup c72v78
  apply consGroup c72v80
  apply consGroup c72v82
  apply consGroup c72v84
  apply consGroup c72v88
  apply consGroup c72v90
  apply consGroup c72v96
  apply consGroup c72v98
  apply consGroup c72v102
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v104 : Both (72,104) :=
  ⟨replayCase 7 253 0x1f55b2208b87bb389a600275788a24e2febb4e9946bc1429ddf0751ca62084020000 (by decide +kernel),
   replayCase 7 169 0x20958faae84ed56d99a6727e80062b99cb4c6c561a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v108 : Both (72,108) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v110 : Both (72,110) :=
  ⟨replayCase 7 456 0x6d265875114198f59150c199602ea9b4a05335127503073841cb29e923d12106308ba0c46398d9160891351a8588a511330448e7608188b1030000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v112 : Both (72,112) :=
  ⟨replayCase 8 2739 0x3289c240d7d202afa56772c59c3eccd33015251a59c22207b2ece15602777b565490421623ed07199cb23822304520f17b0350f0c6a398260a6764355b0fcc14cfef08bb12edcfab655614cf18ed88058178b1fe3b88d3197255a662f6bb2dbca5e2f9720f4cff409828db5d4c108c447b371188dc961ee78c3fe5aa3a5f24449bf6c45e6088dc9ee8c0396fd2b1288d331c662e999e737dccf4ade1c256ba2387f64350c471831696d747682e92f3d2b87f5a0911cdf843075ca88e1003ca52d2ef4e0e5660f3d0307313cb1e168bdc9a015549e8c055aaeda65b889480563bbbb4048e4f6841405cbbe4bfff5ef62bed0711efb40a52e92ea357fc6f4a0337db8feffe7ad2f9718e04c0c0f947f44e5c6387a23c0900c0d1f368824ef04ea30411588ca6ac4609a52df22778b8335e1ff2d4f25a240d96e5751abd468d2da5a80e278b4449e36b5b11d1dd4654696f8658cf1b23e410000 (by decide +kernel),
   replayCase 9 3216 0x164390e8c8faa688a23a2762d3357ee123f22d3f1d5333bd32588c99a524f566d8fa3ecc7d294248f1188e5bd258c223384149382b347ca3385aac35ae90bc12488b48932708fa68a995e94a479824322b2d6ecf4a128c5750f7b956a9156e84c24909a814476449aad33471ef4a7d04d3fae969a168a99169ba5699b0af1c59f5aeb48fa556a3e474a6cb4c3deea7c9893a5699f436096a9925185a3223edca67184cd87e399c2224d91a66c2e94a7e66705a56ac903616e447d565c8441a438fb6451566c293c8e5a56224d2f0388d3e8a5e70aaf4945a0becbbc511248fd634fce05901ab557222d36fcdf1f3567a95f1548f11eb1cb74ff58db1a55545396aa174892436acf23494e0a54187d5a7d4cf5204c321a2c2eb6461582ee96e94e1855a422aad9185ecc13f81d9425334cecc45af167aabe8a27ec3edb53f87eac2c80d74cec7d5fd2957bca3232491e23d6396e9fb634aab9ea9f9025a46cc67b448e4ee8487a7e9f79b084467abe9e19a36acda1bb3b1f57c8187d19eec8676c01b3164fe92c508d96fd6fb42fb5251b160000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v114 : Both (72,114) :=
  ⟨replayCase 9 2637 0x1e48a6731e8f789876b8dad2f434afb4b1dc613d69ead7b4bdbda953a413b8ef2246848731fb85e74cbe7cacf9fdfbe560e26537fa227c3c6f16092cb79731ff9ead76bd07faa5fda26d31c21fe4499d3d8ada90a9dd1bbba58e238bf4a65d8eec50b31f4c98f4ca519ef0a41c3bc8a9f1af0c033ae66a97a9b2de5b1533d527a671174ca498835282aca671df4cf535df4a2a74b4a754e94e22c3a9d33d53b28264c098b3c0a2a774e84188f15a8dd32d9b2eb6188b62d2d9732e7849929a2348446903473114faff57933f370a04188b619c520dc70c92dc44a9859cc6cb31cbccc702cc76f5b4ef44741ebbf7a192f80b345d1204a52891993140dc48d15d25abc67c7c9b993271182ff7dedc6929c36a623a4bb5bfe29fa8b2fff29f7d3711d25bfb4ea738f8af497cc6564d4aa7074b2d9bb40f1f0c14f31e63a766264c2d2810ce0d9db1289e630000 (by decide +kernel),
   replayCase 11 2342 0x3c906144684a1695b62f3f1cb627a560711055f6c44188b51fdb937ed696a22d53303306409583d5508a67659af278240902d8f551a403d0a6098fd554c98f1f9f13b47cf1d736500535b1a5731d5f11b6348409aa55e75feaf35119dc3edd51d40be06a40ba0ba09d1b0f50bd943472f6e72610f377c4faadf106b9bbe27d5130822cf5d7f73cad1aafa54d038e647cc71191e062353539022b8575a5306634a85e25e3a9add5edcc7f157c39a0545f0e693b77672f0174699382de0d25054d2d6506af6d4a7a4ad3dd7d25afb05fa3c14bda3da9354af9da8059082d5896b2bde9534460ba481d2b024c173e0a088c160b2abd074aebee62b9f4eda9da9d250288c47d0d6aba0a7082a69c460be2abe3db8d2521ed494d4ab54a88d4b882d74acb5238540000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v120 : Both (72,120) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v126 : Both (72,126) :=
  ⟨replayCase 9 1051 0x6fc9548211c7048222403cc087d1e6d1ee22d0771073dd288f023d24d5acc088c4441090f9499f4c85549c1394697568d57d3367fe23f118f7d33267ea2f4c855542938c18193222a78d956cc4da8ba4f209f6f59fe0465e757eb136940b186d4321eaf8dc8db3f31fbdbc487815dd6e49811249136782076159da6cb82648065b489110000 (by decide +kernel),
   replayCase 8 270 0x37e4be9988855275fc44ce3ff95a36c7a4679babf8fc73a6b546be08a092634248840000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v128 : Both (72,128) :=
  ⟨replayCase 8 1727 0x444b00fbf82cc13dc610e9680b8bd4c29f06b6dee1c4da815983c200d7ad7a82d12c00113a269aa271352eafb8f113807b8fd12c44e9761ed138768b059da5d8f44b379660e3507897aeba3c1d5701a798eab6e890605330067aafa928b059deadf8352f1d622c83d5ba7d9d2ff80f5dc8e82965657c8e8a3f64b4bd328b4682e94518fc07d693040118068946bc229995ae6e975227eb4eabd2f780a1fe814cebd6bd7b4ec9e3f99b2ee9ff8fd909a0a6f1b0642ed7058eefe12dd67baf54c836e6fbb8e8f35f0c0ba83095e1629935e1d3fac31eea8dbb0000 (by decide +kernel),
   replayCase 7 323 0x444bd48146920c0f4bc7e5ebbd065ebbbb53b3debba64b2169f0c7f27e9fd7aa64d6ef4ffe5a68e1a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v132 : Both (72,132) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v136 : Both (72,136) :=
  ⟨replayCase 8 1833 0x984bd482c8367fb388afb490845d2998cb9735e05d41d63ca25fee31df6b78d7862cc6bfdc2ea4fd19dad8c501f9f70729319590ebc032dfa27e330158d78a6656fdacf51e0abe66efbeb0f82b5e3aeffb8c07ab6560b797d4107d13d57e318eee107c21b99dd16f4b7bcfb5cdc8f24a18fdad2b48260fa26f56b5773e12f35a5bcba6ed69845642d84b6bb6cb8618b9c60d32debc1a996e4190551663d2985789d40e35b7a162de86e16928ef3192b7d78bd4463d137aadeb6815ea42196098d40564373824221b64886cacdcaea3eab6ebe413a910464acc7f1fb7dcfbfbd576b821bfa20000 (by decide +kernel),
   replayCase 7 510 0x412a15415327501a28d1baacc6959380aa6bb46b5b76809c1934daed614c9f56a71fb5060fa67bf6824b854e82348f821368d94eb89c81ba400426dcee61a470000 (by decide +kernel)⟩

theorem group1 : Group batch1 := by
  unfold batch1
  apply consGroup c72v104
  apply consGroup c72v108
  apply consGroup c72v110
  apply consGroup c72v112
  apply consGroup c72v114
  apply consGroup c72v120
  apply consGroup c72v126
  apply consGroup c72v128
  apply consGroup c72v132
  apply consGroup c72v136
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v138 : Both (72,138) :=
  ⟨replayCase 8 910 0xadb3e7af0b612a252113aac9e16f35fa9dd6920facb861515133060637ac9988a1d4248e94afbc2c9bd50939c17c2def3253de16d25fbc275c97b1911f7b29e04f0b7bcfc2d5f5c74bc2c16dd3711d24879d0ad85974681f42d8e79f05f777859b3102f11f238953c16beb8e26594db4e440000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v144 : Both (72,144) :=
  ⟨replayCase 1 9 0x1110000 (by decide +kernel),
   replayCase 1 9 0x1110000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v152 : Both (72,152) :=
  ⟨replayCase 8 1982 0xe565243344d33c3daa2c913499d291fe948fe3f65223d7cfd0bfa534a47eae7df69112f02dbdfbbb6cadefd0595b3ef1ac804cfbb8fc459f6de919c516e1524175ebefd4bfeba36e22ad498972b3198fb271f25d76af64f5455620f98fc3b59e63e2bb7b98f0925d52424d5adccfddccb320a49335addafc994b9fd77ad8daa42ff77c3b9c938b914cd72c319ac85f53834a2426d34db23cd6cfbf7d68dfa9c4deb65b8fd8dc8944db8b71fc8934f4bf06371fd9fd2e2b3fcc799fefd6cb7692d28c3ce8f79a52037352f6e47f7cf4bc6d139c1130513ea7802addda446cdf2036db695ed117aa53b7bdfb4fc0a54e24c59df3bc4b0ee630000 (by decide +kernel),
   replayCase 9 1234 0xe9029998085d69d952920b4ce9aa6699b70546caa4d69483137bb90954f15a7202ac2706549a5138fe0a490b142a427877da5265f3549a8240bb044d8a7c178deb40253f411184e408fe0c5a7e9291ed882404ebe549f95e5320925409de46bff0124d484598f7d7d184620c92695acb58449256ed758b0f3bf60fc9a3a8d23e67461dafa3ad7afcacb21d3323d331f975062bec17ba5b4bc8020000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v162 : Both (72,162) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v166 : Both (72,166) :=
  ⟨replayCase 7 230 0x2d73a42413e0888b6dfa55864a066229c0caab6801d87066cb7b533a150000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c72v168 : Both (72,168) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v77 : Both (73,77) :=
  ⟨replayCase 7 1301 0x7e5d470e6ea56f9938733c72e22b79a4d31af9e3972c1cc86e5dcc8435515aae3633bfb497e783593cf6c4d3ba959e0ba28d2a57bc395de64257bcb8432ee3a4d7acedacbaa686b6b5ad5ce5721b3c0828cf6541b974916e78bcb15bd46713806da8b324919b4c112abd27ee8f4f1b36921c624a66af58330f6549a61cc53543e0b62bd5177af8f84719924861752bacc8bbd41aae12c2275991d18aa0bd8d991c5bd0000 (by decide +kernel),
   replayCase 9 3648 0xe5d6ba94943a92d0e874adac3af92a7eeca4942381b325f236337b8475ac6f315b8d67eebe6441ccc4508797b022b79ca1bf489790c633639fb9c97243ad1f03664b69cd494793a6d5e64c23f68789e3ca298a4d78ae78cc8d511ee8af7554949ed1df219cbd4b5eca8f8ba8c19d76ecdccec623f5c0e81a239d1a373a23a431c5fa7ad73a3183ebfdfada387620fe17cfd3e425ecbc863ce7362e5e57affc4ee36fb7ba1c725ddf11736badbed37cce4c46f7324a9d4a8d72af5eb047b544f9bce4e90e6a6b68f5579f8733b4c7a0a135ed5c7fe25ab7e73470e76f2bdd64d5bee6f3511e8d063c5188a70e76063b370e527c39f072e33af50c5033e79cf58f58d8a2368cdff73c5fc39da426b5ed043abfd6478e9c73f3ae74979ad5b6890eabb5bebd97bd05d21991aa4fa43b74971325c0fcfd59fba3a72bde8171d0359c3abdf3e7487137131288be5559b81fa42a9af7d04c109d4bccfcd531f33d26bbe118610a7486afa3899a5d179ebd478634d9fa1b78b843c7c394ef93da06bde7e41b84293af778bed0e725f95f6f9477cd48ef91bf86f4861c75fb8c8c57bcfd1e75ef487f4debdd5f26e1f3f7e13441281a06f95033e79cf9d3d048c40d582d748588bcf79ccf540000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v81 : Both (73,81) :=
  ⟨replayCase 7 939 0x22ba96e9bb41cc239b2f96e7c4b3c686bad31d49dfebad75b7d3344b3fa5dd71b994a3d8afc815831925839dea2aa98b0527a9679506b7ded5fe3764af3e4734b7e8ed3de32f7478cad0603d8d064daa618c30cb0e4d50f1c3067a4864322ef5f7ae286f9ef739e597214775bbac032c675ac5436980000 (by decide +kernel),
   replayCase 8 1543 0x348507fb700e920a59d48b5fcaa9359320f8dea451d2b14d76bef19b05e79cf4af3a17ce7ee8b06d16c6d96f79f59d9ee93501aedca4f1396c0a301ba3c34c11e5d1230f08eb86899b09bcfbc71a9f34120061bd0198863d7bcafb9ca5e4fbcb8171a70281d6b51687fbcb1a7dba02baef100d41bd1efa79d0a61d6ea3a4962903445d6e314a830191f7ff8e8b8cd08314d540d8aa0c8364e073f4b775ae2d9086283ba8ebee0c077c812d432c3f782ffcb3dcebadcc1be8fb50dfc322676187a80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v83 : Both (73,83) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1676 0x2229c055479bc0c55550a753f49d23c2d6ffa5b5cb4f0e314e749f4b7174bc83d4a8bf483826ef42a26e7d3fed8c70a3ee3378297a6e7cf3acfb8c82a29ec9b07fcb7d92a76ec4be1ba930e6adccea3e3aa91e3cb21da65725dd84ff0b9bf9d35afd93ec9cf160cdfe75cf147e4b9bec11e38026a6d9f9d36cd4740bfea22bd3a2807d633d282fe9ea66d538b90fa7cf15eee4ee2ee2bef7cb07ee4a80c38c1d183c0246380a0f48f3fa57311f8160f7c17b981fbec02a03f7dcdd3e5ff47716a41451070add97cf5fcf33fd5c1a738b8410000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v89 : Both (73,89) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 946 0x1a02032fcb854b39d05414cc835348c51fc468fd378412ff47e57f5fcc73f174d9b44f98654cd1ea88b0a00b28962e7d1259ff3ff986b6e3706ad81f50f65e978d49cf86fd3efa034de6e7ae65cea62953a3feff7a0f2022eb23a2cb45628e7a07dc1b9fe6df83fe43a6c1fd866397668c51451254e680000 (by decide +kernel)⟩

theorem group2 : Group batch2 := by
  unfold batch2
  apply consGroup c72v138
  apply consGroup c72v144
  apply consGroup c72v152
  apply consGroup c72v162
  apply consGroup c72v166
  apply consGroup c72v168
  apply consGroup c73v77
  apply consGroup c73v81
  apply consGroup c73v83
  apply consGroup c73v89
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v97 : Both (73,97) :=
  ⟨replayCase 7 244 0xe37cc845defba1ec8d49c79a26cb82f9022cbb0bbebdc30c5935ded93b2660000 (by decide +kernel),
   replayCase 6 181 0x1c6f991a055a4f3a507f22b06b438cb15f354f9ccebb060000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v103 : Both (73,103) :=
  ⟨replayCase 7 936 0xa6fdd15d1c3cf5c2f71b85fdd4fadfd4bc2efbec6aeb77eda4528efaf0f3e3ee99e1c9b3b79719f28924f8f9cf4fabff4a5eba8bff11ddfddffaf370ca5f756e1e04cd79afdd123000239dc28796cae62cb749e6b7dae812a575366bb62db8b863b4b362f6d332ef1fd527dbbe5dc5b6d1f4165a890000 (by decide +kernel),
   replayCase 9 1436 0x1d4705a683f7a7783e8cc4855f95d7e937dc9cf9f8f0834bef779348f85ce65ce8f84e317def850553ec72ae144f3a7030bef4de592eee759876fb6f940a4ba9caf4d6d8281ce99d381874d2b6aa76d8c7de68d59affafbb913e62de31c75bc75fecdd7f93f7967cc9e55e9c0d5894dfda9ab0f565fc1535809d6f706974a9f5d4276e795f5bdf5f5d7f59a5f89442b65fa4a954a9aba98eb6ef743de2e36cf872dff2fb94b39d04b9c9da9a09316759db7b930000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v107 : Both (73,107) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 996 0x2319a0d3e1e59c512cdffa4cc509e307cdc50d497ef89aa58346178c4b3a56a1d2a7370ea188a6180dfb966fc9970297ecc2728f0981c84c9044172660f88374b14561e857a802e8dd29bf1d7abe29c4d2ca9283ef132918b05f629e85625f7b499d148dd9497842ec422f129c4db9feaf31bd0b8a250350e57b439980000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v109 : Both (73,109) :=
  ⟨replayCase 8 1101 0xf4ea122953ee76f16fd06805893e6860c514a1bd6007dbb84782cd52305d44dd31430aa80a810d016b844de2de2528006fd759fcf7bf52a668a6e7425a09f2cbcf988ce7529aa804a1ce68a50ee98a6884225797e472198d923552eb7d92f5818988984b3e780e48608239a28c4f8e1c5cc9f1f4849f04431a488afbf7870c48a904670611a4d3387060000 (by decide +kernel),
   replayCase 7 1308 0x35089a1f6f3eeed0e2a086a50011a4327bcc23f79c7225168419f7dd1c3b345fbbe5f7ffac2fdd05514d178d6b27e749a327298eae05e915c058ea187f4ef705a625b5361276b047ce94163a6336e6dc759b523e7abeff576f930661d24d05e30f96d866cf620b0efc384533a8690cf6176926ef39c6775633be414a2cc347c75465e2a0a5062979bf1d3a3a86a3c6fa6514e81f544b731d7fe56bf919c07701f4ddf20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v125 : Both (73,125) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 735 0x8661052e2032d498556b61fbb9ade2c38815bf25232a717a26fbebe32c656ff1d126f26deaa1ee38d67695b969ca1a318f1fa3bf6b25e31384ad0c86234b9d8c9fc0bb1c8aab27ae5089c9c453882f0d6a5ef12d98990d7a5a68610000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v131 : Both (73,131) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 429 0x1bcfe8562bdece91f71181dfa925e4597b87b61e8569d6f71d8cc4c760749f9cc8f00c3047a8db0010c7e527b719f5c3e918ef93de370000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v135 : Both (73,135) :=
  ⟨replayCase 8 830 0x3c4efba77b61eef618eeb6ae307cb9b1df8da8b7d01ef551822dc9997365d49f0c7b1de11088bfcbbc85f4ab8fe5dd9ff54fb1a467de96db69f1efebffa02467dde2e5d47ed3f18232e2de3ee5dfeafec6feafec65ccf5f7ffc5c1002f123eef1f1bd74fbfcbbe5c0000 (by decide +kernel),
   replayCase 8 1905 0x1e277d0288ba826b8178c50f76771431c637525b4a5b50fd67b768481893bb8d733bd6bf69f707af76ffb5fea461e9d17e41ee9ed7f133d9f1ee28419860cae17dbbe675fa5b6effeb5f58525beb7c2f2ced1a8d785d4600a3d06d0246c9fb7ed3debd509b8b6d570d900a26412a6dc3967b748b1ed35fb2adaa18eb7f0b97dea85887cddcee8e310289088d4a6540856d76396b6a87d25d97d26cb238178c4dbc7abefbdfeeff6bcbef6eda4130c7707bb9f4075f7ecad6f68890f6fdf58fda7abfb30bef1fa93815ae05be370eeafa9113ffa917634e992221ac06c15c702a3bb9f2e6afcdea285b1ed7771adc00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v137 : Both (73,137) :=
  ⟨replayCase 8 1452 0xf0c2ef37e88f7b9bd71bf4e38437e9e92de990f166cc813a2919408a2b38f08c990628442c6ac9bfa55b73219409922ac7ba34cfad74cbef736f5ce8faf8f49f21b3f87f736c329bd80d2bf8793843841e91f7b9ab905e0d32cf3be210dfe79b4503b0dd34281be52f037bfb3e8713ecb3de77c7a2dd5130279aa177df612fb54dae78f760df40af715f5e686e10ef391e29d70cb2053f4b908f18418cdfdce6121e2dfb7d022bc70c05864c4608f0d6dcc8432f1020000 (by decide +kernel),
   replayCase 7 1160 0x6bc30b9287e96fbcf725cb8469eeebecee95b2127cd6c0aab2900c236ff6681cadb92c6e4b00dbb00beff41795bf11d5c2aebfc95f8011754ac6eeef2afbab60a8c4fcc218aaca24729315f927caaf4de9b7d9f10060cc7ba395c06e5651eb8019000237558cda02f8637957f897d615fb1fc3d87a8ce3feb0202338dcc60064318c000431e18dc9617c48c3a61eecee170000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v161 : Both (73,161) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2042 0xca20e57d3e8346045950a4e7f4adb62151880e50acc16602ff200c202b049837ce4a84697f204e39d86187f9014282d8741c6adb580fb99722a9ac5a98b65465901cbb23d1ccca62018f15bd755a0eb061ab6b721a62b4211569623d55e7d42a759c90f12babf9f5e7a915e8619539808928520d03bc4a2529f176a7ef38d04404e71a95eeddf170edc2372ced4dda57f4fe9b0be5f9e310a8a732eeea2c7854b6a5c40a9dc2aa71896dab445e34fb533d70a1d75095ba4b3d390f5be0ddb8db6228f628a70292e05a0f5c7771a0e82405a7db43e750f9f30b29836daa9573eb5687557ceb61b5bffe390440c375b99727718f9cf6c358df777518b6ffff0f0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v165 : Both (73,165) :=
  ⟨replayCase 8 849 0x16c1895171efd77592aebe4ef747735f4ffe39ea9f93bbe15d29dcde376d77cfd1be8eb41ee8f54f086c6c26d1425e93e44eb8e101fc895d1fbadcf4ebc4e5aebae34ad75c21680d65f68bcad3acb2fbf98bc2fc21e27269e33dfed2fbbb7b1a47a620c73ebde10f8b2590000 (by decide +kernel),
   replayCase 8 970 0x2d83432e04637cd49bc480d5e72a12215260f6fca3d95bf810301c278eab20456fe19ebe3184395c60b7fab26afcdfa7a8244544a88b6fd8aca2b7f106b7ebd67ceeed1fedc1064fda09f3270fee02455f663c07e617d2d04bedf1c6380c95de07079d95c06be4fe219db279c9a6e829dafe7dc193f4a91f6630000 (by decide +kernel)⟩

theorem group3 : Group batch3 := by
  unfold batch3
  apply consGroup c73v97
  apply consGroup c73v103
  apply consGroup c73v107
  apply consGroup c73v109
  apply consGroup c73v125
  apply consGroup c73v131
  apply consGroup c73v135
  apply consGroup c73v137
  apply consGroup c73v161
  apply consGroup c73v165
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c73v167 : Both (73,167) :=
  ⟨replayCase 8 348 0xd8378c7b5b5909feafde2e9627ebd7d7af687aeba5888388bdcdfa940c73d23f433d70c0ebacec0f1229e240000 (by decide +kernel),
   replayCase 8 428 0xd8361f7af5c1debdf57bcd637b9d9af4b04e07d27a58fe42f4b03eff306e8ffa069d7d219c2c5ba3b3ad3eb4e3b5fdbb6888795fe990000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v76 : Both (74,76) :=
  ⟨replayCase 8 613 0x366bc7fcb257fa13990218ec2ffcbcbd1bd47ecfea38fba8c9cc9f7204bd47cc8d91fccf8a4048dd78db75e1f9799d29f70abd11d3c9d78cff1c659af23e295baf0ecd786e94f4df2f578d99b0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v80 : Both (74,80) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 615 0x1c79cec070a5795f274671cec8a6fd3966eab409d31037eaf0457e299e14b5e71cad18c4c4f7da969aa62466ddc9324bda9b048d418076140df9dce5610edcbbaf330b99c967796ffe85fadcbb0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v82 : Both (74,82) :=
  ⟨replayCase 9 649 0xc8799895f3bfd6de764d600fd815f7e7953f72f975348dfb976e92fdcb635db1d10e799abe5b52fdf1f6f7337eb6b355f7333ab4ce93af9cf7ab5077a9cd23965c3b42fdeaf3b25ccd5f2805ff3cf4f2630000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v88 : Both (74,88) :=
  ⟨replayCase 7 565 0x11a0f4f49bebbd187ff71d19d37f708bd9f823d7dd48927c95cdcda7a847999be9ecccca34a57df70e08d191fe8c6f8e45e6266981b3a206ce88d10b79e7cc4dc76ddf8d11e620000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v96 : Both (74,96) :=
  ⟨replayCase 6 72 0xe39e641a193578bb270000 (by decide +kernel),
   replayCase 6 92 0xe39e643d78540895e7322a30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v102 : Both (74,102) :=
  ⟨replayCase 8 221 0x50f51096721c63818381be78c63f8238fd8a29ef18a170b9ea2ffab0000 (by decide +kernel),
   replayCase 6 165 0x50fc0f18d2ae4dd45ed90f4bb9ea27218fb1885070000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v106 : Both (74,106) :=
  ⟨replayCase 8 353 0x1ccccfd4ecd89e88d8bb357e1372cfe44e1db9bf0c89cb2e762efc7671cb2159dd81d11f53ec37b61912ccd9b0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v108 : Both (74,108) :=
  ⟨replayCase 7 448 0xb0cf122edf31a389c7e8f1a471fb0f2c93a218b4724f44606169244e3de1e24f1672533c48ef9bce76ca66469b6d945965033b75e3606530000 (by decide +kernel),
   replayCase 6 175 0x405554af0036141a482276047ea1c09bb188a8296bc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v124 : Both (74,124) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group4 : Group batch4 := by
  unfold batch4
  apply consGroup c73v167
  apply consGroup c74v76
  apply consGroup c74v80
  apply consGroup c74v82
  apply consGroup c74v88
  apply consGroup c74v96
  apply consGroup c74v102
  apply consGroup c74v106
  apply consGroup c74v108
  apply consGroup c74v124
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v130 : Both (74,130) :=
  ⟨replayCase 2 18 0x19e660000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v134 : Both (74,134) :=
  ⟨replayCase 9 583 0x78bba23a884e468cd69eb659b20fdf89ea1f94946d16f1346b0a7dbdc0c4ec9b6b0b587a23de1ffc62b3730ea8f6686da3fb6269fb005fe166dcb36307e2c1396fb38e449e0659bd610000 (by decide +kernel),
   replayCase 1 13 0x1e2e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v136 : Both (74,136) :=
  ⟨replayCase 7 400 0x6ce148ab0ad2151e1e4bdf00eb30947d0fede22c733250896492513b9c9fce9e1ed429395845f0f1503e04ef51d1b0c8b1270000 (by decide +kernel),
   replayCase 8 391 0x1c2848ab39f0f5842596288a2094422f87bc3c957929216e9f292522fb1fdf651a4ac93ab1292c5f7da0bfa2bc3c10c0d60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v160 : Both (74,160) :=
  ⟨replayCase 8 1224 0x643a288311f1601c9f92bcf3e7607139b1ae06190cc1fcf2441ede5bc5d2b13624bebb9ed27cd15fd1ec4e6f422b63e14d1451bcb78f137584de9918185f3a0d0a0bc1ac05e0819358e30c55749159b1b0a2421e827bb79f80e94ef090411aca7dc214c1f709fc5de79247633589c6a73589fdc411269a5773cf38a84eed590263b6473de1b02cd2121a1ef4459a4092ef0feeb9241ff35e6e0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v164 : Both (74,164) :=
  ⟨replayCase 7 84 0xb66b335e2042a444c85050000 (by decide +kernel),
   replayCase 6 84 0xb661af10b206d2c53d7870000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c74v166 : Both (74,166) :=
  ⟨replayCase 1 12 0xd860000 (by decide +kernel),
   replayCase 1 12 0xd860000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v77 : Both (75,77) :=
  ⟨replayCase 10 13760 0x320eb9031b662cc52c315a854ad6f656b3130c395ba5ba5a35cb3fd5a16e4414e79f7b30bc61c8495ab0f98a69b52a223332cb11653bdbe26e96d67a82a0e969954afc6bf04324f11336eb72237b11c457423753517febe4771e0a8a33ee9e0849d2ef95cd91ae637a86c45b0a84e4c7b4d8dd74cbaa042e98f91d8a171eb1cad3ee781d0ec572b3a62a2c32c57391f1ed5fc68174c79478d30da8e98fd9cc0630359874c6dc289077f03e5163f438b652f51185348b042728adb38123a2612b856bbb6fdf774c71a7139571c49bcf15cf968535372354e3656aa04f95cd0d12a93a58acd1fe5ed05a6678654b751abdf32ee36e315b6ea49e7ae051e46fb8cdb30ba92a8b64e9619ca7414997621c4438844d5d4dc338672efcf3c4510c339769eeb81eb4e15d8173ad4e471fa448879a69ecba35bebfd692b112881044b61a9eb39467222c2bb22daf6077fb60621b02b2a97bf92705bbf923625c285e7d9d76152a7ae97ea049035a9ee69f1fa83aedf221b44eb963043840dcb9cf354e76aa77dc6b6b4890a56cc318c26a6225c715ace24ada78be2ace35cc408452b974c284dd5578678e38e10482955ae48c440ac39da172e9871efa710ef26118e719e24746e0a15438bfb26222171cab31e77508c43a3f43940d3dd87494c1bd3b174f315a315b319ca7188730939cea9bbdce6eab395c6e38cf44d723629ee8f267662eff0cb0e986141ab7e3cab7b5c5bcdd8efea77e15db9fce5db371c13e55fdbcaa4e3cbd76713384d83e72292a589ed34e3cd7f17cf2cb249e2b99e1b2f40a95297f8a51c3ec06f5a9d7366d5d77fe4d52e296c85be252449d04446f9cf9b3e44715cf4e37779f31eb312e11ff1eceae8e1badf8b5733c7a4fa705a77deae8ecba66242d9fe11c167bad3179ab1ed735ccf56d1bdbaf498a9395fd26e36517e9942fbb7a769ea7b864ff68879cb9d9d1d49e14747e72f7aba47149c82e61cdf351eda10e2c907743bb8b7e87927edfe58be3bbe2ca9aa9b11c53976f2e5d75cb1cb16871dec420f3ce727532a7129973fd7538a51a1d5738a50bc299fe913c2dd385052be7fd66c53109954d5ce9574e2d8735b8cd19ff792abce5ce34992d80a795b6879ae17b4cd8f3fb89b628ee059c8782d8859286b696cae83a9aabab5fde4da4744dc88777efa77ae6ba744f2f6d23a27466d37e344b65baff8d5744b104995f2d846fcb1647d3110d63f977afd7d2bcb0bfba5f1ceaec1ed7cca7191d3e315fa991d823154c418d97130e9c5a3eb5aeb9e3ae5f33ce3e88771ec93ae78228f8a3861f349fe72aea9125f07cf9530ded2759244275e771e2182df2c93e2f69265a4f7694f49b70b3a63ae8671c69d38a294b429d14722d1a73a65ce82afe79aead82dd796a2162f51927d7510daba06d0bac4b5fdd9b65453abbfdf6b6977ed0cf332d757beba8591c42f04cc3b56c325ad68a51dbaa286e9470ace10b0ab0ba467a1523a567a95f448facb57225d033cf67744dde95cf683670b30aab4f128b78a7448f2a5bad13ece9e27a2c2ebad2a5505f221db76e0a2ebeb5ff54fc87d71a57ebcb22a4ca71b3bb6ddd618e78dc68d4f17c1bf9e6eb7dd3a0a8a74d97570748a2578906f84f270d6d65ef969bae90183e25747e2a156b787378af844af84c42c8e3994f9826af7b71a682742ad71daf5ac2e37a1e5883ccb07b88c86eeb30e61c72c66d66d87b4621f04aa6d8139e2d0442219ef3d9e3cae7dbfcd310272c4af1095e21594b1db3bc3d1f30ffc332e8f7c454da6a1d66d9aaf9c5d689a6aabe7667da310ae6eb4409f68da0c23f68cf5cf1cf1cd354f3c479cb04cdaceb1cf45f97621aebce2f95ce292e62713c440f646e646f10dc6a6e36714ddcbb118a67a2d372bd03b03b75d238a627d1f10bdf682eb5b02caf5cc6c4665c528f395c46c79860f1a8d616a1a58734f287a3e1ca0bcd3f23f0ff31d34a3abbff1bd3d1bd3cb2db030baeb0db6555464b0357fd826d8db822e66c0c8cb7f14717336056fdebeff5ba1765ff4e3ad815aefc2d56ff48db86dd5af562072ec96c96198748c59e44de91ee2b8d4c8dec8eefc6f68aeb7903f99fea4b45683dd75fe11ddfafd41682c2da0ba32bfdd5f72ea6576514b107bcacbad698da2177fd3d77ce251d36cd74a3252b38059e8ca299ddf8ded7f9010bc1d4ad3df9795485b310e588deb95fdd75a32aec959d5d9df7ddbdfc668551f16ebfddbe8552d41dd1dc7b216ef27b22782383ad10ebf50f4d1d6ae5650899c9a77afc8b233e5655b76997ae8f0b39279ae8e4875e5cf31b75ae79267924389b13f6cdb8883e6799eaf2be6763fc151cb19e73b67c26765d9be75cfb36f9679885e5cf6cf34a79ee37cfd794f9e61dcd24759e455c8a4ddb9ae7960910df2eb50000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v79 : Both (75,79) :=
  ⟨replayCase 7 1751 0x20061b1141cb86204cc3159c51f73e1944e6654920480ecca933d11570c5679d5f257a9577cb97be9b06e06fa7abe085c8904922284e30ed56ff0c7dcbc8848a7e06a06f0cc17560b7842002b68c9313b541806532523b0666072fbeeb6cbf7d4e7c3070311cec30d3abbaeaf45735ed927714586453d87ec30875b43ada753f493e809fa60069b46bd732bc94f8e07c4af9af66e202ec1d49bc75cdc3d3a01e95311d9dd98d4a7eea706364b342ca399629825dfeea8d1b6e609489e0851c9fc4a2a45c7b0e34308fb1066514afe207ca47dbd4e167290c68dc660000 (by decide +kernel),
   replayCase 9 5206 0x1a3817360736a2f3bccfc5c30d7ea6107d578c66432e4772e391af82e42f817c264f769fd543d6a49d47f4b2fc65646825f8c696883e798ea62edbc4010652fe5fc23eed57437345f6a580f830013fa778c7109a78e0a754a57f10a98a5a866b993416dbbee9e016bf182bf357fc2cba93c6e84f1c2fc6385c1c2e0af67e3178cab7015417db60773f60ae17f2c20e5ca7c5dcaeb8255a9aa1e57e57073b67b62a31d2ca52d10d805a9caaf36d4c606f1c6a7ea58c5776e141d0fdba73042e1528f177c0a968852deccf8af603d99ff6f8bbb74c19f3edbdaa8876c3d9be7ffb6f5386f8a7b354a19dd3be2fbcb14b1ba57c0d77bdc0f9e9a399c0ddfae077f085f83f7fc8b10da54d6e07da9e141e678a294d72bf9f86b29f1928534bfa575dbd70fba9832e6223be571f9fe801b81ba344112b90185d0744434afa6bcfe8f3fd1c8c2f41311e23cfe72d504a70a5a017714a5515454a4aa9f58e0563d35a632bcece07c4a5de3c2fc644eeac418d2bdca471471931ca4807189567d971427831dbe1e09245b3ddeecf7347176ef70b7fc13a3a85e76e76279f8f142878a06a4539fa77f01d6634967da1eb2386eac51f71d1c3890e5cfb82e55cf45c89fea8adc15522afe942d4c5f4a1fd29c63c5dbbd2fe44b2c3c2f8a3882c3ee7eef63a707cf59eb12064ab44add5d8ee2e7de76ac92e2e9d89c0128e171e17e69e2ee022af93e94e86a7276a7262512d318a1f0873f34addc6392f22ea109493eec1f6c03a2f9fa4ad3170fcf8a6b07960bb55892af9e0fc5ca5673c73f16b3f39094d30b698ace28376aced93cbb07c0a5bf7b9fc5dc9fdf8d2bc0a5ddec75d9ee68c9fd9ed3193393ecb698d17d9ee1622886010601a625f803996a66074b45380366f66cb4b418d6f4e69727e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v81 : Both (75,81) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1382 0x218031e68502a6761e535239ca645315ccf3791210963fb17b45792429a0f391864fda53418ca12c92ce2f3a97ea47884d0a4d061c0f6f8f7e8d103c42c97f4814d0b1c221406c93a26534a204002408cfb13f5e2698887119c40438ac808f879cc91022519806e10362aa7dc2e42a90110209d9bf9a06b605e709338980a3b2aa5b5003db23c846fed0753c4afba0b8ceb5118f533bbc64f623825a6d05b56eddeb553803ed59e066d039b67e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v85 : Both (75,85) :=
  ⟨replayCase 8 957 0x1413efc1b9d857d5fb032d8c1bc8c78ceb63888711c769ef68c852715919625bae6a883be3ea95cd87ae62c89e589a899125821df3155f07cdf23e7770344f2364b3bc5194ce37289a9b65b13633afd6ac30e5f709cc2439d7d78625b7de1565089958a5d9cd449a981b071a113ce6a3a95077b4916bc270000 (by decide +kernel),
   replayCase 8 1070 0x1da0a209c2afe10f91838b7aaacf78a813d397a37bb128aac7ca3707aa141c45096ac8a2b1f123204833e970b63213071551c3a4cefbcaf8e042e52526f39535762957da589f4b6c8e83e1d9f7b74111420a009acb1ac7c30956dee12fb0ab6f74fefb4c319e0b1f2b3f1334044b7fef84aab83f6e4f1f3841c28fbf0fb82bfdf872c7cb163e0000 (by decide +kernel)⟩

theorem group5 : Group batch5 := by
  unfold batch5
  apply consGroup c74v130
  apply consGroup c74v134
  apply consGroup c74v136
  apply consGroup c74v160
  apply consGroup c74v164
  apply consGroup c74v166
  apply consGroup c75v77
  apply consGroup c75v79
  apply consGroup c75v81
  apply consGroup c75v85
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v87 : Both (75,87) :=
  ⟨replayCase 9 1225 0x1ee5075c5def0f8b78df7ac2ae8911f714f58757baa27ba01890b0275a070259d4a6a7dd9cf136153adec2ce47e7beaff61615b3a13844b09227e7f7d0c68e15949c6e94e2c79dd6d279cb146ce1ea8f613afe580c51a4c069c525b391ccea890a4e9cf5a2dd69ec2042c3db3493d1fa3f47e8ff677b08107d1e1e28ee4eefc79f52d4b237622cb4e260c8cfb1a8cfbb8070ac2883ec1c2b68f0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v91 : Both (75,91) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v95 : Both (75,95) :=
  ⟨replayCase 7 1219 0x2060594ad456b84c12b59abac98256bad2fba604b9d3ad097fb49df862b3fb5c0bd1cfb99583b0401dd67ccfcb396099fb1c93537cbda9a53c42f512204890c128d65ce32d9c99ad83add0b976204c73b0310ae48718f1dbe628ed7ada9bf6cac0eb23905f6b80e3267c886391cf13c715ebd8ca3e2004f3f5fec1cf271949cfb68800569e1ec90df400e0f0615d4d28f607987a176075a560000 (by decide +kernel),
   replayCase 8 1116 0x20e52f913f72638f97e9d155872d3a4c143c4c85e9fc38a354b35410e96a1da38dd2eaf0453f10df329703dd75eb52fe47c1081977cc99f8ac546e9c917735612647720f37d664992b34875624f9105daaa1a453b47d1e4a511daa1c41d3bed54417a58e84347a72218bb6dd7a9b0595ce2e9d6b516eee1611d18b8a82218a4f22afedfc438bb22e2e41d80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v99 : Both (75,99) :=
  ⟨replayCase 9 3468 0x31170c6231ee0ae65b0d45188c635b24cae1a93313030ed73015e85e2a61caff26f81b852e1e7df03601cfd9e9c871b4b0c2818c45b02315170a33ab8e6a0621732c52a196217aecc3332c2e0932a72c26bd2b98ae7e3f520f352918488cd4104671b5d04b1b4d550442e85d0a82e849f1085af7c329679a85922e3bb2e6a19639a620fb72d8246f435b48ac6fb8d913bc9771d51cea2147597c6d7426a80eebd03b9eeaa58ded1afde4fc33ae6651b9d88ebc99a8fef642d4882f64be0bde47364be2a62f5cf1c1525695ba9c15ece5f5ba4af706c74af1bb3b8d913b33d7bd7b2342e789e2d07c631bf056b34b1912f786365f73f87ee1f81af5cb6183dc4c6d95b0f2f2c7cfecc91d6b242ba8b5bb12b359a7add0b5c9866376712e76bbebde552f2f9a7c3f6c1992b5525898975d4bcb25748c954beb4a97f636e91d33b257329b53a45756c92f5cd1507a6d9c6cc5cc532272b2efb78621d6fb7b15e7662ea495732e6c0d2fa092f0e63695b12a8aa5bf9ff0b796f2b180700f04af77d9cfb796f0af2c5e5b74c64fc0495f0fccca3ab739eef846cebf48a9ad38dbf0c749319fa17455697cd55217796179f2d7e7e0000 (by decide +kernel),
   replayCase 8 5114 0xd8d86d2f4fd3ebe2769a714fc1935531aa979192fa4b3edcd80e7d235106202c395ddc8326ba4b3840575dcd5f564c84edaa64920927bbb63325679c124863fbed41a5f9ada5ea8e6f55ca527b14fc1ae6b159d9171df2833583f7ec9e2269c5619c171fc5ce5c8f61713b527c158840dc7c75f176709330448ee7e341b9b63c27f1a6ab2eefa98789ddde0f8d3e35557912988e33848f4c34e4799ef9a63a631b12f85311f4c396ee4359662106bc38cf0bb4d4a6bdd96bf4b47caca494a5382a3a0a30d5f0902989beecfe9662828c3b56fb26383124fce24ffaa68906ba046b5cbe5bbc2be00832abd92f96da6a7e4d87235e4294921aed67aa6064a295776a87241151dce1b15310231caa173b1e9f4054615c8be36d8fd8f0af519073fe365431cdec1cab338d2a0dd50d778830b58db2de36dc9b71b9342546a4bfa46dc6e9cacd4fcd4fcd0f38b4d12925e67185ae586a0d804970c713844e4bb5395a1ddfb42be32b41055c93f717734f9039486c2ed0c9796f3ed8129c1cfd067646a92833b1c22a699d7b25f05ef239b25f150daa9b3f29ece718dbd9db1108fbee535189fb38d254b54cc4debfb39cb5e639f9de36627ec6cd2f534cebcce162a6976d185a0c84151dc1a4897648c6d244bb73e9fa7f3f4fcc6364f1b117844958aee629f4f644bf5f1976fd8f73cd76e6568ff17af392f01ac707f00de5ac30178ab0162fc56aa4c67bcd1ff79ac158668ac36c29222f5a355a42175e0cd54d51e2b6a82ac715e0b2560a601c57dcbaafe6abc3fb0211bad454ba4719f95ce2c274b30bb0c395e425d2c1bd974a3f51cc844ee1c21cc0b94b81be9ecf78ad46a1189f00ab77715ca7cb0afb3ab0531767160906cfc4633db10671ee7eff92a10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v101 : Both (75,101) :=
  ⟨replayCase 8 1054 0x18018a4fe29848f9a2a47de28ccfeb9b61505b035b067b888b6175ab9d44fbeb97df77f5c75c7e5184621f943e4f0f93c1ab9b4110d4565cc7e8522c7ae49f98fd72eab91beade25fca3ffbf51611f5c81f6bbd45eefcf7f0de61d45fc67ebcf86f5f75f22bb205196bd73f0dfde64fca3c75d70fa8ebe75b631b5a1f6d7ae73f0ecbda10000 (by decide +kernel),
   replayCase 8 1002 0x11e68f622f100128208a825846a096ebccf7b61f1e035bf61f61ed0c417978e07d07107b1345d37c5f4ddf6a7185c86a898f720360d701019c58f34008ed6eea976c2cbcf04daa07033e117cdbeeb7dd1647deb8ba3a2fd6d71b3451d3c5a1ce2ebdd57fd8a08c4c5eb61b9a30d1aa2fcc79a4c4c154e79a3cd0033b3b80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v105 : Both (75,105) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v107 : Both (75,107) :=
  ⟨replayCase 8 1826 0xb38b01afe6236cfc7931677daf007d915dd7b89452a841e39505cbfd84b4d41026bae1044aa5218c1da124f04b60070a5d99e577d6574e989ab2cf089be37c3da5653d82342e33079a9f26a6000620ee185617b9ee33e3008869e25ec4e6a513e9d9a97d855f04c97a89da60ed055d89a6a955c5ec9aa20085ae0c5265258e890a89a17c96a4976f009f2b44857b2202b5f7b376b6db4aea2da19e08b6e85f25b68495de91f7691673f04e28dcf64d8a22b6de628592624201f54b89ea79320c872b4c53561b5195e2f3bb2a1a577cb96e6fa05c859e2d1016d8532ccc42bdd457bd6e7d0000 (by decide +kernel),
   replayCase 8 1469 0x55943655a51869d6bf99f70c12fe06db858941851dc7fdfa6b7244d460d4c73b044efed63530ef662a28ad44207dacd35f6b0a950b46d1ec716983e2aa4202d1b9f501422fd9a8eb6e1a525a45b7264ebbdf4de174c32b81d4bf381332624ea5b39cae0e5797e3c72b0b03a1a4067209a10a72209a160c58216b5fd100989da36542b214584eec60561407d728f76f3dc04356850133868c18c8a38d9a44e5fc42a4067a251c4dea50c0ac2e5a84dea0a9a56b014b4a3460000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v117 : Both (75,117) :=
  ⟨replayCase 9 4889 0xb2e667a66083ae5900dccf1354f12bd732be99e63e91e148833a6657dfefca301b360f48eff1b3ac8db299df653a6636c07813a470cf895c48dba7d234dd27c29add351a4691a2176665355810dbae0ed690a5ee0559cea6988dc41b281026ea169483c4187afa2bf97386646746e5f64cce5f667065d442b9e91ae66a6cdaecdf52d373c38a6eb933639e2c43633026d70e0293312ecae5f19a6db69ee0e20e91a4e21a4cd99ec97bbb8d87c1d647839c629d6ef0ce933377d1b65905f070df8f66aae657887739904419fdb772c0dfbf3e56d94f7d752ce2ccf0cb693865c726cf17436a4ccf9a62138b2cb7e698871078df0033d237bf60fb9ce0cdf10332fb3c1d28ce3c1d7d3f82441bd5cbe06b974dfb815eb500e714998b36cf7b66a05f0ae7552fa36cc59b714dd733c4f172e78c073c7057677d27e37d6e0df09a99eb4f1ef8f4b129aa206cf070ce21918414b187656338fff4d70777ddd70757267519303536086f499b397a4dd4433c1ce136773677ae7edf354ae0d5c876e12919c6dc72fc8c2a88dc28664cd8441dc19a9b0b73505985cc548b73b9f37b31b32db62ce52c37c2b3889b65bda6892fd32714db32f59d44049d42e24e36701b21126e6d2f4c9c6e3d46e8551006236f8ec887845c1a79d70d6964f2c6e7776fc7b5cb7c1cda4dc9180e6567e3934b1687390648109215d099625e1964d6dcf181363d6e2ae5e9938aa238a6ddba75d3b0b9e755225f5c363e9d3ee302d94af2beaa18d80ee58bacfa64e374e04e80988f00b3e193e5830ce3389c7074802ce4e19ff357580ce6c59106d9344b01ccbbfc6994d9c8414d9a9cd9bbf6d08ec8726cf25e990000 (by decide +kernel),
   replayCase 9 2694 0xc01960587a7748fc8472875ac2538f326b5edff67b4f6ddf074bbb27ab36737cf64ea5f0397a644b0adcdbdf2b59cf7b09c14f8af56764f4f6f1f6ebe4feeafa4f77b3d7dc45abceb7290a33ca43e5f0e451aee9d0f5aff98e98e2d7098e3de0ed72d2b347edbfec1e072adbfe7dcae52c71359cb33eb5fe7ebd25c1f3e0e5d28520f28f28eb5b8d6e91bf98ee45fa7177877796d6ef84eb734559c1e5ee473da770001f100dcd5fee071ee0b3ddaa71499e7f3aa33a63ab04329753dc5a71ca1e221f9cbf8b9d63941ae45f33897abcf57e0ffeb2b9e5ef33dfaa4e5e69670004a1bbf67a21648035ec9001e67a02f3e95e6559af1e8fcc9c1d26a5f0fd73700de9f87ba81693b243718826ff1eba859dde2b1e5118aa4d961488ed706e6490b81d53601f071e6817070d34f0d1c4ed34cf4883cce3941c1e5ef33b4b3b0ed735ffda30f31f5fdf90ba59ae4d9e307b80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v119 : Both (75,119) :=
  ⟨replayCase 9 4102 0xc83866551c8e3039846148e30ff04ff8d5be525bf82133c042a6a9b01ae423507fbf77fa4adabae571cb79e2656eea53732b67ddaa046bb7e5e6c232d2e915550b52152859ca354674146a8d6610a4411f6bad8495498cb5b568fb6504ae6fa88a4bfc212a34fdfd817830684d186327a08c64f9284b9d69e58f1f858c4a36163e4fae65bb8777b82c9dc962b996f27d7292d52f3b65af51856fb7f0c6efd733ca8513e37c71d4bda57c9aa5b6eea1c50b2498a2f2e4db76a654b1f2c3624fca2eed0aeed77389e6ddf04f69be94de9be7b21f4d0a61f307061104e444d6f015d2b189ef8213987e2ff17af7496f0137368e20818e611a4c60bcbe493705d437aeab40658141d8513823130cc221b077cd8e9abfb6ce225a17ff763b8762bc7feed4cf7486b1ee78a170b7cc8811fe77d53eb8f967722ef6b05a1edbbe317af58184c2be95c89fcea5de136175139626dff5d286f82a9f837f7e8f365f4f9ff985414b1753e7917c52f9357bc5338450b2e67ddf6f2209be19984aaf6cce252164803927d358658be4b2d3095422253617a6d34b8cf9363692a0ea7fcb41f22114c372b44129f656885e59e396793a44fd59cad0bf34f274564b884784f98fbf302932219db3b2fe604df3be2b4c24444312a6b960e86d059590b625ae7c397684b369a6559bfa517f64369b730a2b9c00967cf7f304937cc9d6b5cfce9657e9a0000 (by decide +kernel),
   replayCase 8 1291 0x20f065e2153f83d6e0ba997a4fd8b7eb1c155bb2a549ec47cbff06f33be2fdc1bf57eb3888d2d526531c9f195a096ad00f70821de918b13c2fb7fb5946f00116be04e8953c27a03173b17210bbe9dbfa36a0dd6d9f39caba5e679a1a3cbdf023e381b5251bce41325ca57415c37b8fe6752cf1838e28f1b42b6b7db4eb439b71710aafd7f52418a34d2c3c3287139ca431a6831074b985c3b0685c18d3690e5164b0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v123 : Both (75,123) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group6 : Group batch6 := by
  unfold batch6
  apply consGroup c75v87
  apply consGroup c75v91
  apply consGroup c75v95
  apply consGroup c75v99
  apply consGroup c75v101
  apply consGroup c75v105
  apply consGroup c75v107
  apply consGroup c75v117
  apply consGroup c75v119
  apply consGroup c75v123
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v129 : Both (75,129) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v133 : Both (75,133) :=
  ⟨replayCase 8 2284 0x43144989b386ae6b7896f4290bba938dc39297042c1448178904570ccb6295d4814955eaf6d3a95736b4917caf936da6ed93f456f4282e38cb5686b75ada681cba0b3a791b0cf1c744d7bec8dc8d8395fdd580d6890f40aeb9a8966655216cef442d96714e4d677a14ba9514ca7530112ea02b704a3ac184c10b92801a259e21caed831492b9929901620db25ba90bade17bd15cf87e51617342d933e290b312d832683f44caa327d41e55fa83a271def4197f2ac95686da1976657028cdb4d44a03f170ab6441e06dc8535129bd165ecb286b60c6ff31a658b61f6bb07230717268fddc639c59376237a32680f750ec6037c05b07c06ff787d8de85b01adbd180c4052177525bb8765db2f08e297c64006665332ccb0cbbd833dd4169b0000 (by decide +kernel),
   replayCase 8 4851 0x3b6901faa8bf4b167ee4d527e30ab753ca763d401ac79ac7f6b08458c02a0d286389965025d7dffdaac21bce2dde20175945ca2042d632801225d39515bdd845e4bb0b7d244bb52647eeb012ae9ccad1ffbffbb2eaf9b52ed14a794e7e9741c03c1f63da614698e01ee5df44ee8292c76fb59fbd2d60da52f4dede1f69307f8f838eb60b7ba3797717f6fad1b4c4bb6d2c7a622ac5edf15abc8ebb86498497901bdcd114fda5df142cbba0022057504c042456f1a200bb66e7c213f35afe4404f5baa534182e8b06db950baaca1e5c29e34a14e69983ba7e4f68e169f00d1cdd60f9ee7bf4d0148fcc58859441b7a2573e823312035afe651af73f5ec080c76abf8eb5d12d300c2c6102ec302e01368b29a98ef652fdec75dec57bb2a7f7b90e4ca89a0300a61a059775fb34d4c1c563ec781369855add51956b6fd6b926cdf4ced58950da747886056df5590d2822216bba8594122b7301a61a55c91642726172cecc0089eab22c7b4a18e8adc9c7469181b7e65efe31b356397564b83180e55f9df65e0d2939223decd6d9e026b9357400c0341b7d60466bdec032673ab8e2287a577bb016d51d0159a47e6d2eb39938a1563960ca84ee695459c83156d6758ad2e5a54e99dcbad6d3d2bada32de45041689be5e42a545926fe053b37024356904b350180c06e759c59a303ab14837708c401101adfea0968de23bb085c51a4f2c8307cb42372113ed8429d61b05d5fe20bb075106050106f8a1a0197c27dc246f400db7e63300c707471d5fc8375ae4754e1968d760e9ffc7ff256a089d9bfe4a6386430a3009ca0fe4a14cc0071d35afebc527eb1e6039039616014060000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v135 : Both (75,135) :=
  ⟨replayCase 11 3669 0x85a711c6b911290d8af7df3c4e418c99bc9ef663df2026721a5c9d7e25f72bb9388938e14bd8e89e21eb34bacc7937acc60ee20e5f63e0ae6d459273dc7881286744e594f59c1be1e60e9d880f964987bb84ea0efafb4375e75e395ed46aee28211225736a17eacb50e6c93ecc58092aff76a6ac05356c76efeb77793af2d42fababf71ec958e38c80527d53d47c2b84d85be1cb2c4ffa2c81e46c9bb2e01280eb30726b8d61b1ac75928c00993fe1c4c980592eb37d955662a0a9d8f7075657293ad3294412eb3d26903150063eb5f87fe55aeefa3eb3700d77d5dfcabacc8a3eb8e4eb24a3ef5983acf93bacdc75cfc3b26101b11d65abbd6b6c92a8469652eb5ee3c4359f9db9c75dd7b49c415cba6dc4af354435eeb97538e00d333c7cbfd72b6c24affda2f928df5671b0271c9b691c03882651f26f26f7f6c9494712943d51f5124b2cd8ebfeb57195dc26ec8ef5cc95fcfb5ff5ad14fbf3750fb0ba549a470ccf24d9773103c2c87d3272399f776235c51b6d912d83ed8adb69f417d3f9aec2db09f5f687a6a799c763fa972203b35efdd9a17144f3b753ea76a1b1e3eca5de1c8e7823edd9a2bd472c6ce37776049889e609f725f185b0b503f301323e47c28dc0a5f3ba816570000 (by decide +kernel),
   replayCase 10 2921 0x85c079a0778ceb0f03aca3ba0929bd6990eee0dd65f0fb1cb6cb9e68d07069307dbfa6bc39a0e7ec2d913ab1d9fb451ac709f4ef4ef579d64b65b38916ef22c7f9db42382538b1f7164f529c253875928840060f26112d961132c48901c17f3b022049358f82b9b51649cf71fa746d6fd91a201df4e92a31b506773175e75e395ed46ae92a3532fb4d5a85fab2d439b24d12a31f897f483bd9dd6eef275e5a85f5757ee3d92b1c03cd0b7be86ed6bb9b98320dc45322c5322c5268618b83d78b0e9f75f0ea8ef1acd54cedaa0b962fe524e0f036a92dd93fbdb19dfcf00d39914ed0efb5cbc8aef22ad6296f97cebaf37da47704c71a77539dcb132ad690e0a945105ce376711e51586d63205dda6a759d668eb5fce8eefe13c99f493a26cd473c34d26eff24ff66c718e1a73b2ea5fa8f0f20de771f16b8970f1a38d4dd96bb030d53ed0ef2b96a96931a80cb8d35b1f76a7eb3ceda9fa96a5a963ecd6494e029353f10034f610fb34d6df66c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v153 : Both (75,153) :=
  ⟨replayCase 10 6422 0x1c20ebc957af3f48c6d04189125892ba977c7242f5ac485692ea1c8d973f67fcd75aee7c94b99f7a97d8da63693ae7a97b92c900af9552ad6573752db29725c27e90ba86946ea60465564c4327aa16965b204d254b78e773ca7ecff7bec3d7fa0aeb5a26f73ec395627b19be1fb94832fa62d20c23e4d1e0220b40dde3d96b15163af28cb7690f77ad21dcace65bea5987e4cddaddbb69df19e714af12cfd5a9f27cc24e30ac88714f3db0c538e621106c00887101b850d9ff396dee4f31726e185f221b693ae70c819f631bddacf95620004c31036d275c859973769904b84f634419c33b48c98123c40d7780c8714debea80f97af5ca2c92b52619c324cfcab20ad7b9664cc6b4b8a481204d8a4d70faa3dda689372dee84f202b314c886eb95807f106dd7ceb853692586550015fa3dbff3d6e79303d8d30fbb411027d1f30e19dcf2916d606c5764009708d983fb32f7ee413aa3ee9f1cb65290e0de3882165c86960328d6bd69dd0b48fbc618eb58f1d4d434bdf97c0c0c9be55f7e0c27721e2a0e81c27d817a97f02f7f2dd882b9f390f269b1c98415c69681e3618ec518cbfc67a06bfc72722f3c84f7483125ce99cac98d7af1f073f48c46e61cffcedd7f8e65cc9fcec306dc6725a79b49adddc654930f2681f41b1cdb35b0f6ea7918f6eb894cccf2af5faa20f5a366380f309880ad76384159b64c7961b5c0aed275ce44887aa5c9ad2dd0efc644233911f590f95593122db49d732c6d275cb3309b8afe79f0e98c41862c40e7e0aac9ad2f6dd3cc58d4d350429155b4964ad22df39f719b0cd423513ad3eedeedf1b002b36b024a2f5facfbb28d8359e6ada4da402ad9a79f0136cb7d7ff39f71999e5367b8d389bc28c980db20071079377aef875401cb6ca626d9ef7eb77540193116db942fd73d50b2c32082139b535610c27207e4c58cfa019f6843d67fcd662c32fb6980fb977a24879a843e29d033504ccbeafb49d720ea8c72bed275cf545ebec96f5efdb36d2f8752b3faf76d80ac8c4e4eea864901dad65273725cb2fb734bd72b6d25b23cb930d8ac29dfd7db464da4ea857b99dc6071013e8f1c4d9ef7aab39f9a1cf5475404606c42d53ea858821764960000 (by decide +kernel),
   replayCase 9 2044 0x419c2a7c0e0d9a38c7080142e0f8a3015f93ce45ba092d8ce3d29ca75ad238c504cff63e39cff743ae7af1ced4a506ef4729d9038c9061da4da938f10030b389320d3239b49b35692c91010638cfced3238067ee143955ad4f10ff20016205dbe2c217689e7e9f6f29b7fe0c0764d2a468d01dad04cf2e3800610627839584240c614241a528e2e548ed18d251a47019c4425fed87ee054a73383582570d1774963e1ac665ef7f5cad03ec020cf4fc9926343db9ee6076b7e7357b8c6deb88781b88220671b7233683e287033b4771db33b5b6c7b90d4b97db2c5bd07763aa15b24aa611024373def0b84ec9db13ed22db724dfb388cd38ea826fd8c2edadfb0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v159 : Both (75,159) :=
  ⟨replayCase 9 886 0x18e7d5bb13d85b2ee7e73f92c3854e0e25d94642707df8e9f5f5491efb89b65911a35ee533e9db08d9d311bc6efa73c42ece3988695884cace04d32172710221d713cca0633ef5c71063934423cd7559cace7e54e7df6101477c338a5289046a3ef16a83f617582101c2a051211d080000 (by decide +kernel),
   replayCase 9 844 0x639f765dcfce7f2588d1a3294fa9d5e734684ecdf259fea0151a6527e50c23fd402a3635f1cb830bdca708ddb8534108ca39105db9f92da0eb3867e772e0774e9f88357e806978fcb7fd66fb4f1a65c9cfc9a13250676768e609e6f1b58e366ce6bf6b39439f9516e7d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v163 : Both (75,163) :=
  ⟨replayCase 8 1067 0x5b43214fa8220c76ceaede4d5c3b0b0fedf7d88214ae64a6e6a92a896301b7a9b5715b23287d614ba95cb193e4a7cae7741c4ca8d3d95e915198d6036108acd8b1072b2ccb0e24b63651f2d33e4d51051971fab88bd82467bd3cf6cf34948a449762ae6566fbeefaa4ab48c16b992999196f104e32573de03d4eb112573dee6ea2cf9fab5080000 (by decide +kernel),
   replayCase 8 697 0x16d101c0e57d1c41f25e2ad2e3ee073947339df0f33a4ea677654a3e68cc1211bb8fa6d6fa9a96ac02b0f6e5dfb218ca676ade8c6c0dd98a36a209ad06694ba23e5f74e03da22fe95f921497dda9747b664eee357456e7d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v165 : Both (75,165) :=
  ⟨replayCase 8 828 0xf9750fa7cfbb5f6854acd4cf17d33de040f72c6a7cb9f6fa9692c1e29f51dcb50f9adc6485b14f3ddc3b96b6c75cb25cbc53d12a5f166f6059c7f72d4ebedcd9abf667cb9a8ad0feccb439f33e7cd3e4075fe2efab3efcd1cf760fb23b99cf7f347cd3f346cd58e0000 (by decide +kernel),
   replayCase 9 778 0x3e5d43ef0b6e815572a3b0716fffc592736496707cf18af422c15b42793f85be2bc71ab47d5ae16e02f07f7e2fa29872ea6ffdd4f27f29f5813fb46f384f7b2f67cbed70b6cea8477ab6a783babef1933711551f7e12ec3e0ed5bba8d5397eefdbb0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v78 : Both (76,78) :=
  ⟨replayCase 10 6706 0xae4eb3fa700e500309f218c295a5dfc00c2fe9ec90018674445e984bd66007474018fe0d972e7c012cb699e009a4fefe0bbf9d4e03aec45fd5ac724b0c062ec45dfceba41814b0180585a3d8c583b0a09330e01a5071a36558e0296abbf85de8a21ab736fbda54ecf87bbc1d685bdc202688c584618998246344721f5603f9ffe34c69c8be88b27179982c3f81d124b4d73ef3013bf00b560de61823b027a21d6f313c0834ea83e2c5d9351b82c2348d2a8e1ee63d082cd043ea2cfd04184d0437248c2f3a640c8e0041f2293360d38f430f4b64089f50ec8484905972ca70f73d3bd43795d5ad4bb2befe6476b52a83d6bc924d1feb58facca7c8b4d3bdfcb3378b5cef2a5ad3e928f75d3f458747b244996528f82e75a66d87b94a8de701fb6fd7dd1d247b6f526256205d740628dea1dd71fa6fa847074a0fe9b774681ed1a93df919c8591d9a66cd0cccd20cb0c3330c12089c120559c09d47a0cf6ca4c274e925335e2303daa18f821edaa69078aa1fea227a82cd7ad6cd03d4009600c761c0804347bbae91a0464a051ec5af2fa6d33276659007a5dca5d4465f0143fc19631cbfa46fbda870a5b4b97e873121f1c78a355ad63fee8924863a5f9108173a283a952d9e95534ea4e94af03458537372494a30bc720ce517b4b17c28c60ed489ecca76f184b666d5bfa6e489a5851fdcdabce4eb2d316adcbfd21a53ab794390f942fc756e2ce504b940d0f0cf3c6d0f0c3cd9943ca09756ebf5bcc9a662259952e50324008360a24de14c801721f94d37fc2804db0ba8ef2068e7f38fd94b394109e60da4c88ff955290ba53619d2c85db8e565ed98fa7a09dee1b68753cc1e2f1f3684d0d8cc1d355e003a29d613d7366244ac87ae00d70878e4348336a5598d96c7000d795e57807600e13acc83047649e480d7fa25dbaecad651c53c95a587fb674527594c359c3d21facc3d2e165b199d9a046c18609994a00c8fd5a04934fef0bf14ecf293c4e1e9b2b336950fee8f97dfd0fff783f850d842fefec8dba35b3b91a00fe17f6792c237484059ba4158287fcfb5225ad00f48a5e9179236e27dcbe4723d02676fe6c4dfc75613e4878cfda4df7bae41d232069f7480cbfd4efe07616cf21b3624213b6ed365b76d8c2edfc0fe3f657b6d94f371c2309d014bdb6fe70000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v80 : Both (76,80) :=
  ⟨replayCase 9 1737 0x72bfbfc151ceab2898fcf7ed504c56654ab9373a5d3f45f2d52be88720b33d472b6a1b5a04c9d631ec123d95ba5343f2d47abe874f9c2667e95548b3bd0ea3f974d6a1803b729bf58c77057667e574d15c95382b94e0aecbe4928d67f4fd10075a581ace082cc04d08f1fa9dd0ec3c82d8cd0eaccdef8791651ca64dcb97fc83332be41d744df93f20b9ebbd0f6320beac25709a71591b2bbf020b4582260898ca895a568d9444826efe46be4334a0834ea0f9edddadbb4b163d76e8a598167f2948b71e74a3be3c2b94ca377e81e944ddea374ea60d4775530000 (by decide +kernel),
   replayCase 9 4746 0x161f9ed3034f1a039d2f6fb0f694729bf7a2daa57d10e404f56294183a8e56d4301f2e26d407b1532758b9ec5fc417dac78a71647a9efaf58d8c4d3ad292847aeb15d66c50bf16a8bd072b13d75d291c3b22f1eeba26bafa91df9ef993cf6af3826fda1fd22e53a55dbbf45a9ed59540a51804dfdfa260b0016069651aebac9768dae0372fde416a87f146f04fd08501c84e7c5143fab3d10e68f7f7e731c406a7bb80f4be9f82e61c380a9fefab8301600aeaeb9d5d72a7f15fe2aff426870760ab1c687a9e3851cf8a0dfa69e923824966842bdddefe6d4ed4aaa1bbbaa00915f9daa4a2fd74ad5b15ab48aab4ae557ef44397fcb30180bfd3bf7c3feba754b92684794a91ff4234c7a05e52ad35beb05f5611ffd10fe0ebb736a6399832a9a6089bfbf351cb9d0f16d43955f9aee073fbc532bf7d095c6b6bcd4047913f40bfe8eee04e16f8181dfe907637ed3864d3cab6695e427ed474eaa9d3b4a2700807e6b8e7e5155d6f9263ea3d35d483b55e8b1f519959a069e87904d387a31e1dde87d40a9bc50e555f4d27cef57ab13d9675f1a57ce6be4f9dfc34fd1ce9aeb17e5743aae74d3f758ea454ca03c34aa89f3aaba923825be4dc91a4f9d5fc92b2687eabf9d79eb9d64155cbb72ed0e793b885552ceefac6b1ca147e73d3fcc8e7d19d3fcc8ee352b687bb92b217d4105bb54940149c1cd84baaa3fa6e7c10ef992567e21a3d1a6e750e87b539a6a26b3094a5cd25e64b53dc0a8f991de27ee046b13b9195fdcd80fdd308a9d33bfbb1a63065553db65cb2050b6122ca1471ebbb7d1ed840529d47f15b0b518c6539e0275130000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v84 : Both (76,84) :=
  ⟨replayCase 7 747 0x3282b9210bdaedfced765c77ed028cb974c3cd26a5cc33251dbadb2330308c70d8ec7ecacf460073e8cd610755ed898838ef7f0ddd1f1c62228fd94e9d8dea26209bd94346a69387bd94e828cae81aeba83dd7748c296af6c88abd190250000 (by decide +kernel),
   replayCase 7 657 0xed2bda1355849c2c62a1af834a841632f6b9a44dc5953d3a18e6cd2b2d58c2d84186861bf7d0501c0e6f17b5230fa63efa8684a30ae3e9819ba6119b9a1f3baa182a3748c125ed42817218697ebeb2b0ddc70000 (by decide +kernel)⟩

theorem group7 : Group batch7 := by
  unfold batch7
  apply consGroup c75v129
  apply consGroup c75v133
  apply consGroup c75v135
  apply consGroup c75v153
  apply consGroup c75v159
  apply consGroup c75v163
  apply consGroup c75v165
  apply consGroup c76v78
  apply consGroup c76v80
  apply consGroup c76v84
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v86 : Both (76,86) :=
  ⟨replayCase 7 1618 0xdac35c3f66bff9d87a0bf9fb29ba82211402b2126ce6a1f06df34ee5722f06f45656e45a1e281250e9d699a8e73bfb0caf9720838f730706aedb699d725601e8a653464452b3ac325a195d0441eb31bfb238162596024a9f82735599e0d4e05d1411fa4a05667a1fd4086072ea5a07d76a7f3f6d91a4da678b9d0aa4c3276586dce2c6c6be82c064086583fa6eea681d61d520faefa399609164dff5cecca0b21268190e33a4ce6a4c94edf34ee5722f470d318f597d256646120f8349c8a3c13e69b949b282e093e6a0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v88 : Both (76,88) :=
  ⟨replayCase 8 1650 0x6ff4f6690b9efb06ebd62172b4aa4cb848fa98734ee2c79174dcdf858214dcfcf5a3937f4fd66ffc878b3ed27feadfd58ff4872ae41e8ebf0ffa7355dff4e05878a11453e7a593c60158f95928f9cff5198236e2a98350251b12975ef55dffb0ff8e56907fe3893ca272e1289a2547aba5fbaefc77b9398260fb2895925e3c385cf60e56cc0e7a2b1805cf663b30e7e7ac6074b5007bcbd1516b0b558d64f9bef562c5b182d617661cfcf4b0523cc1cc7d87d87dacdefc25bde99e909570efacd3a9650c609520ebfa8facce7dc10000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v90 : Both (76,90) :=
  ⟨replayCase 8 1158 0x10c99375cabd96caff996e0d08c0e8053536adf6e7b732359a4931c0b0f30e9da6c0226c49ce863539140676c779723706e018d87918e6e4c7f5a597f593909fdff957c8391b23646ccd4f240daea2f8b242c8dc19b0c3f123607f614ff42dd25f8958e4894d893987fc8d382efea71662c6320b0649fcd1b019e487f2c09b59b64effa42351a6f2332ff2e9b812a47f7f0000 (by decide +kernel),
   replayCase 9 1504 0x41eb7054e689d5a528f2369a77c9007f37f2b4bc1891ba514f4bc07920c95074dd5b569a877f53b2e32ad7681db9c03eba5255d21a80d2a9a36072b47ab3b2e7f77706ee8f486463e712e46c8d91a0b595800fc213cab6ce0051c61de1398d676003fa692e93fc4f921de46ea2bc0390ceb4606ff91b2351713ab52d1945ced4930061fcd53ec36daa9c8465fd2fc91869fd353d2fec76396f23554ffb8ea4b494b4febd5abf63bfdb62e7177023c6b9d723408e3a3338bb58f53e460000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v94 : Both (76,94) :=
  ⟨replayCase 7 92 0xe5ee3ce3c64cff1858e41ba0000 (by decide +kernel),
   replayCase 5 60 0x1f2f15ffc925e3c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v96 : Both (76,96) :=
  ⟨replayCase 8 1331 0x110c20b851cce272bfaa3c3c3a5ee48ea80644f98337614f2eb91f1ea2a8b13606272ef05a5a758b3e54020b4f7f976a5a7aa777c18582a18bdb0162cfa36494415ca7afaa8d51bc416b6fb3af6a6f105ad8aaa7fb61fca5828caff26be2352b98b8f51c490719eb1031f2f75b51ec3d7ac67c7f43fc5ee4db17fc4eec7c7afe7e3d2f1eb961e1dda677fef56b427851fd573a91cbfded0614546f11705ff87803467541dda670000 (by decide +kernel),
   replayCase 8 724 0x19554da4279549054ea743c7fb00ae537f8e00d309d17057fd9e254e8b47ff84e53034f186b04d06ff1c0350dedb6204d3d7d7fa560b240152b9e3d7f76fe755ca78af8b3991df1eb9eb64de23eaf420099f594be912a7ce1c7a70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v98 : Both (76,98) :=
  ⟨replayCase 8 1099 0x71f11b4190776c9553e6635d70bb436e4ace5c679cdcfda588beda515cced95b1b2ef608ee953bdbae5e5a7bf6d3952ad731773e878b9aa965657b8f921b2a4c98833ba38f954788824e553bb6d8215b1e65723d28e79572b36aabf6511b330c9d08c44ef95594a36ccc70e66b139982a9cd14ee3e221ba7b681db63c183cd6e4aca4ce727a56f113250000 (by decide +kernel),
   replayCase 7 198 0x1df1f2a83220a58fa0bc7ce4e4bb4526a0fb58612f1f050aba0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v100 : Both (76,100) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v102 : Both (76,102) :=
  ⟨replayCase 7 958 0x1062558b3929ceed92d21c3c3a35b6e8d975b232d948db69a4db2c2e666a0839aa21be66a5eb419933335a7cf29631355e47230c1c9ae19fa8d646bae333f9ead8ec2fa0ab4e7cd5968e41b0c2c49237f5fc996b2d1dd9d97f2a5e3c5b678a15922bdceb673371f8adfcadb7ebe6d7236cefebfb2c01b2390000 (by decide +kernel),
   replayCase 8 844 0x3ad7b51d8251876791f900c65095fc285f3d22aa7f5808986a77972519c5242c158290f38b130e31ef8a4978f318d689af015dd833d27c1b4924b8570671b914e5301f1e7380751a600e71f48bf9560979907ce03db3935202c8e94d9e580feec2b2c572823b297c6a10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v104 : Both (76,104) :=
  ⟨replayCase 7 1106 0xe508dd18c94616f650cc82bf85057f5927f2a4548b1df51fc4171f0202842f02162f96c11b2dfa7065bf0502d8164b5aa8f5994a0b31177f4bd021359df20983e81f20a41b13dfdb3e9777702c70309555bfbc151efcc0289b66daa0a12cc1ad130212094afe344da0acbb38aba9aa0e97bf3dfd30ab17eba5671c03e2bf7d7748c05660ac91dad986600000 (by decide +kernel),
   replayCase 5 218 0xa16a2cb8ea21aa65c79ba8b3052f40dac55cb954c154c33acfefe10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v106 : Both (76,106) :=
  ⟨replayCase 7 667 0x390938f3bbf7b4e71ba24622c75b95498756642911439fbb44cdc7486c9ca165d6126532ab46f442ea3291c7c58ca93bbf85549fc2ffc0811bb55d26db6ebb8e93a5176d93ae1c7ecab6646566941b69959a1190000 (by decide +kernel),
   replayCase 7 362 0xe35af074c28925425ed07d58b2f422a44894b8e8b4951d24fe5773428e4a125169397fa2c2fefeae1a7f56d4b90000 (by decide +kernel)⟩

theorem group8 : Group batch8 := by
  unfold batch8
  apply consGroup c76v86
  apply consGroup c76v88
  apply consGroup c76v90
  apply consGroup c76v94
  apply consGroup c76v96
  apply consGroup c76v98
  apply consGroup c76v100
  apply consGroup c76v102
  apply consGroup c76v104
  apply consGroup c76v106
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v108 : Both (76,108) :=
  ⟨replayCase 9 713 0x5e24e98f2e043617970269740ed37fa2c0c528ff4f05fe26ee604fb077608a0187517ce4a5638b31f99d019a403d3068391da7957e0ded50802ff059c01c76c2a9abfdfff10b6ccbfa61e1ee24f71d89e244f0a230a6cf227b0000 (by decide +kernel),
   replayCase 6 271 0x15ff34f124d19a69d77c48402f45c153330fefffdf330bfa6d62fe247f7684dffefa0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v112 : Both (76,112) :=
  ⟨replayCase 8 1864 0x9dfed7641a534b6abf30eda2d8896f4661d265a7f80fad0747dae982757fe8acab616e67acf2ad7d9a3261cfb0db98eebe3f2a9e42d46a5b87fcd5146312c856da398e072ac71c1237fdac76319e941dae3627f1c1a3be2abc0ec97b4e750d1dc770162a0db1cc06c4b9a4fc5595a853dedcd301e2ae2a3294ed997f8ecd96b113b367a5b3018764e908f7664995a4d1e56f3dc766cc13adae7635a9036417f8ecc4c4595bcf6edffd3eb3ff451d6ccd4ad3b4a1dfeff622b331dbbdfcefb996377dfc70b7df0b4766db2e0dcd5d15ee3c4b16067c2286cb6b777ecc5a9b5b7fae51dd9ed749aee3d0000 (by decide +kernel),
   replayCase 7 582 0x161862d4e422e561abe14e7b570fbba55fc2022956c074fe1fa81ac3f18b8210f2103d7400bb1e1fa52391cd03506777d62a6cf03efa8f641763e6425003cd3340f991fc14b85d9ea50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v114 : Both (76,114) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v120 : Both (76,120) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v122 : Both (76,122) :=
  ⟨replayCase 7 816 0x10c33b6d9ccdf471c8c6fb8c3303274d0915090587fcac349be553aea19fed5f79b835b7f64291994ea76d3e0c4b2b1d97f41981a50befb3336b292dc1236c2c8524cc6cd0ca614bfa17bded5aadb19d4ed9d4291cb6432849ecaff3018ecaae536dca6cb670000 (by decide +kernel),
   replayCase 7 348 0xbfa49dedbda02fb78ab249a7ef738ca0281fc06623031a49a72d4b58312ea32bb4817b7f2c8a0f2aa499d30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v126 : Both (76,126) :=
  ⟨replayCase 7 1371 0x20e4893b75dbe59fe5559e530163390de45d28bb156b011ae004778fecfe1db4b875fed705878b3b086601bccce93cece30d9c6558ab0cf9c8a57f9c62e4f0abfcd5e3524e3ce6374f0a33e013ac778c9e551dad9046915227267e983d3dc983c82b1c6d8d91e0122b968705597640bff556c8cb6cb6b3a6f6f1fc1f2d9c673bb4b930ea315530f02160eb31c99665ff2b6410ba586c785479064219d6756b5929c6904ee9b497e4bf7e65c0000 (by decide +kernel),
   replayCase 7 1020 0x1a2a62cdeb5aa5493b294f85fda2b41caa40e715947f5bdb2ecb727a6025e9f2e559a08d6552bbd0b343ac67a8162bb2bfaceddd474d3be06db5591a1292ffb8e646a923a4a92df54701b0a8253e8aa0bf8c5be5de73221e54c548b730ab5474d77896d41cc875a824a830f4a41579a1484066760386946b372c8ce254965120000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v128 : Both (76,128) :=
  ⟨replayCase 8 1304 0x3ba28d3197d949e5c420250bf86009aa9fc45ca76139a449617afba8fd9eebd7c9fc44d00cb6bf65b2acca580270036554c89a7f11ec1d74e94feee128470073f11922f17c47e6dd74fefba7fa39cdea7bd1d04997a3ba2b7047e411d23e3b74c6ba3a736dba2bc83f995d784b2b9b5d2db6daf450e4bf09706ff823706f04fe65994180b7bf7bec98cb02efeb655869fdb5bb0d803bde822ba91b4d121c03f9237e2b0000 (by decide +kernel),
   replayCase 8 333 0x32872af4a6ba3f9ca559c9ebe0caba0ad8bbc2465e76c27f852ad201a903661dccdbde40bbafa3d39560000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v132 : Both (76,132) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v134 : Both (76,134) :=
  ⟨replayCase 7 550 0x3781bb01fdd1cc131d8c0a865d50faae87fb56e53721e8ae45dd767a29967c24fecb25650daafeec61643e9b95592bf943d15a5b2b6ebb2afa6ecebfe140d84d85905ed6d90000 (by decide +kernel),
   replayCase 5 180 0x1bf94b60041bc067212bff55f5487aa5fcfcc9a5378160000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v136 : Both (76,136) :=
  ⟨replayCase 10 2085 0x37f5935375c9ecaf65254240b4a27ca8e684814017937d7c9fe7cc0a9c03e534a8d936050073b0c95e0b013bdd26d22826d3409080655bc1957beff29de0fa5bb309a57b9cadbaee7d3300f9b56f0827c0967ed67ebbfcb12c0bbb09371303fe0b9b2291772befe722f55e66da6d584bb56ffb3db20db96dfe39ccb13cab177f04bf2ab93f229312b17052cacdec813415eeebbf0dec5f026c81d3bccbb9737993cad782f71d2cd514f8ff75ef77c7f14b3b1473e92b6dd29b0df1fc85212fb4de92d4bd1dfa3375e91ef9bdfd4fdf3ee8b1f29ff537bfb07e3fd3f6dbc3735660a1fa2afa708b688a473852c2d9058fb0dce0e53b3f00e458a6664f7c2f71228dad3bdee0000 (by decide +kernel),
   replayCase 9 2132 0x8e5cacd7382f8271963296988179240d7905a6a8319cfdf3dc1592a71a8b7925268006975dfc0bde641ce98dfd2a0165917b934255328b23c28b20694aab016f48a6ff1c25e288e3561fc779af75ac1bfe27fa2925b062d08723bb1beb511012691aec0fa6626b627c4e83fd80b546b2f6a92fcb687dc7fcb28759abcd89ff802474ef30c6e65a80de61aca3fa4b6596aa3cb2b399f5f6a342845961a551a584c7799372feff165af37841cc07992f30dcb91f7cef3538a6dae09db5f043facffcc89d39be1611e1108e94c3daa483de01a277a9f9c08349fc692ce5febebdc32482e7529c63d293b627b59be166bc3789d65dcf7d1ca778164dfe027f9211001ae3faa131f54b9bcddf30000 (by decide +kernel)⟩

theorem group9 : Group batch9 := by
  unfold batch9
  apply consGroup c76v108
  apply consGroup c76v112
  apply consGroup c76v114
  apply consGroup c76v120
  apply consGroup c76v122
  apply consGroup c76v126
  apply consGroup c76v128
  apply consGroup c76v132
  apply consGroup c76v134
  apply consGroup c76v136
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v144 : Both (76,144) :=
  ⟨replayCase 7 1642 0xe358aef0a47649ec3174c8eec487705058eee9939155770209beb018f00c6dc1b1b3ba783f4a8c2abbe2a5557782f80c611800194e0f29b01bc1ed5031dd0d71779f98cfc984601c57c10ed5185df1506e9bb4c7d5698183286cf974cc64d4d29bdeef616eec087e1236b2b00bc35a7d76fe858a0637df79964d5a7ac4bb43681e1406fe94b74fff2ca89ddfee9b64bda40efeea1bda14dbba60ae13a793ba60a501ddf21bbbc4084bbd23ba6305981b1286f495b56d5dd3183df43328c473c551db6576d9a356b9bdccd03ea20000 (by decide +kernel),
   replayCase 7 570 0x150ef4db106963dd3efdfd151f340f0800e1420c4d56dc243f99838d3d1c17f34fd74de102694da418a0184a3ba5da921189b74a568f7f1027ae9dfeeb0684c0f81ceef4d3fd6a40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v152 : Both (76,152) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v158 : Both (76,158) :=
  ⟨replayCase 7 1099 0x1d46423e0d3303e55fd506199827451970a796f8339572b046e93858605d15acb164bbcdc1a66228cd8765d41df217fc8fd363b08736b3c54cbfa166425653dac4edb20a54f71d975e1272da89e9c49ffbcdaca9a56adfd4dfc8edfc3caa92844b8abba2a21b30cd96bbbf624c643631a06447be14d6d44524d6db8a451daba91b6eea85159a73dc5db0000 (by decide +kernel),
   replayCase 7 853 0x34d6bc0ec258f9fc334405cea17f7f2a8a24124e164d3fa29ffbcdaca9a475d4e0d3349a7e92e0d52be73fdea6dd05219a41729f7994defaf9650d7b17b6b245ec986daa4d7ea8382c250b1ef165849855d46582bb765b62ecee4378001bb3a8c3f0176a854a5542d2b050000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v162 : Both (76,162) :=
  ⟨replayCase 9 4014 0x1d1980910bbfa12abc88981903006caf4a4636c107478542abc41c3770885d1c00fbfc7cacaedaa108d34c77f4c455d9646e1e611c3d1c906394f60400e0ce4506940fa22f2a7044c3c18aff1f0a5003946303fad3ba6ff25ffe694aeceffcb4ecc85eb076c8eb0d7b9775d665dfef8c54390216db517dcf94c7b9e494d79765d5eb1dd797609acf3a8e666567f7fd2d25b68823e8d67886576775d9dd74ba3971cccaa3aa70770920aca10b935dfd0f47bd0412854b334cde9b4cefedc4eb8ae38b1ff8b2cfff9d25b9891d97fbca8e288d155efacc057f58e8cfb7e10564251af578c6838fd10c24489a45981328c6158f67d2eeeee62fdf5490de6a8f869d9a1fd33ce016707795a0904414b8c0b8398cabdf51b12aa1b49b6d8fea72ecbbbaec27f7b1594a56976f6cad1eec0f606a1b6cde1d4fb7cff8b1ff1fb72136864efecaccf164e0a32bb32b1595016d996fbcdde6332fe93fefbe601b05c084656b84a0d99ddfd6fd37cb4d9d21bfb1e15f1fb085b7dd8fe54da8861878fe7921958c991ffbea6df7638488051fd09b7baea148f19566632467f33ff2d182643fca6302d6b02639029dca8e4b8c0789dfe56542c1b26bfbfa3640bb6afe509f1512db299a8c619bc838ab605fcc3d56b9597564c8fefeda611a692e85506187a2950ffb4241f1b361d2c90e660988dc84dd62da130b650000 (by decide +kernel),
   replayCase 10 3059 0x561c7d2b4eda5d29d9ace204b52c131840136a3e28d09a6d700a7b3c51a63cb285b8f1a5c751a7ce11f3a05cf7f7497f9558c96bd2e96f02846936b5d3d589bab70a5c8244c0d44c18bc0049701ddf8c7717a7f663e10ffce0efde49f325f31eac3bc4e7e641bf81da69a9a94e77674ca8c4e5d429c7b89f71d5ce20075b2b79537feb62ef026b2a99554ca927ef205c9b18feff6027ff02ff6d955bde452c7b8776a3f1051e7ae91c9c8d03677886ce9561979d4ab69c4dfdfd05565654d57f60bbe7555d9e000769aaec0576ecfce051cad1cea0bc098e41271e0fb583cd2a9b6d578e52276f924985fc196dbf5aa5f3bd9af4ba75c027eba2bfd54036e3bab70453181800fd576b3c189abcef20d8a276b39dddd6b7f5fc695c9dc75555416d96db3bc11356c62c34a8b540afb57c55a39aeef028452568fb4ff8c491ee6eb94ba4aaa5b9431dc99056324469e7eb84ad62b26b0afe8ef4b9cbcea092da797448c7a1da325e87a2e8b6bbead5178be27e2a568fd58eee9bd2e8e42e3c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c76v164 : Both (76,164) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v79 : Both (77,79) :=
  ⟨replayCase 10 13896 0x5187b9a0c721aa8a6ccf863542f9979085cc87b9a21273fb7e1279cc94de683c1c94effbb2e9ee04e75d5918a5918b5375d2209179ece7894d83fe364ab97ab986398a287ab9e9f02906738f4f4527181234131e45cbd04e40fcc2c79172f6b26a2ffccb0d094682abbb6338f0afe821f8132b9d6e15f7ce3d9eaae40fc443d043b275df6c507aba87d66db4977e42f77f6651d843fcc373ec9932f19ed748c172cb15d22b4ced54922bcf128a188af312fedf7bba89c9d409f3b6051e66838d139fdd3b117190c574de103f396999f10eb9cd139c5eae451ee9080ef6424a644fbf4e862ac554bcf95eec7b1842adcd09e845dba3db8bb69396ecd2a45cc1748ad6123457fedf9cc2f67dfd8edebe4e33a7e85aba7383f313ac0bc07e09d88980d8c1159ceaf6a15ebae739cf085756c2bbeda6be6645ce35d8ae9884d5da1b3c51faf87d0d9faae3d8a62abd4caa6baaad8aa6ab30e2be57cd0c2fcb9993087a28e8acb93bd2b6bbcae75f989f119a3d2b5d4e915ca915ca965e7339f2a2f50afe57aab7db08367cd0c681cfd95393101ae3822aeaec342ffdd73142743731068584d975cd3a65aaa62a75aa963345433a1e9e1ea81c6f73b59a7bfd139b4753d9183d766341d90d54abda1b2f4e7143cf939be773be89e729f2738a7915baeba06ba163b9cff0e5c638ae9b8f3f1baecf5de5eb2243ae75ff0ee78aeabb6eaaa3d71cd87a8674dc0dc08a3e74e31099d0ed9f4c9f70ff0eb45f875031584be69938625a67caf993a727484a26a84b15c0bf383cfc372bce2f2ba8b42f8ede4c516f132e895eba9e8d0962736287e61d37978719aa49f24a17d5e7888aed5ae3f1a424f121d0fcc4eb2f31edf93a81a836b0fc06ab64fd7540aadd74f4d621e3d8ae5adafc0b8175e69b4a81ef82fe266237d647cb8ce0f09af51af3099cd884e7f55be5b3e52386d40fbfee552a304fcbd156f2d4f6bb0172a968fa243570e8f6f139c85cd3aa9cb828750b0e418a824a94d2f39b743cd4e32a53b4f53dcb995c7a2dc5778a702d3a68d46a858ad348a6b00977a663f7e8675dcc5514d26dab81bf898ee81a7d1cc13ae569d49ef98a222b3053d97bb48f6858abd9f7e38d17a2f4cbda1e37eb83bdf908faf2f2739d2bb84d7b43d76f473ac26128430b55d43f2cf95e54bfcc425c8fadecd234cbd0cfa6a6a39548f7df9949ba7915a3789baeb62f618d6cbcc413aa965e7ace3bde40931d8861c778fdb35fda74e54b7b7fe60af71d8862284a54c223963475454d2e1fa9b3614342bd8ad0d28d74cd374d1f45be4eb44af554c33a9e807cd130b24f4cbe177a4b04aca294ed3cc4267424fb97a8f9525184b309e9c9650ab8734f73951ec91d45229f8587c01fc1e13f85fe81577b2b1abab465943314be93117a569e36918abe5755ded11fa54ebf4abe42ebaa1e851986bd0c63a179d4ae87ff26887426aedae7c629bfb0df2135742589d374b7f48f49596bcce63ad212c0d73ccbf8186379e8ffa0f367d864d17438c59d9ee7698cf943f0319e132cc124eabab5eda68666bdaef4350fb29db4674312bd1a3e0f43fd87ec3d811d0a3971c65ed172cddee15da0cebb406e61a3c5fafbf94fd8743cf871e8667f5f6b34258bbda6cf436a6586d4c84927c634daf09fe7aeafbed77827dfaf57cd12754ee663abb683b6997b3b315d30f69e98cf3a9c8ab3f980bc110941db75f293a95d9476d28ffe0eb767c3e001b3d9ffb0fcaf576b8d3db8c63ab5d668aa5efebaf5eaff0aaaa2baf21732bd0350425895f93263fc2629a199fd075776d3c1b1a656ecf9f98b2f30f6869f35d7516683e5a24e7a2e7ce9cbe1b8cdbd798edebc3bd9ce597ae0c7142439e213399d8c527636f35eef8d14f6ae84f30ede4f5b73b8d099e90f6737939ce95d576284e16825708457b5dd5d273d9ea81f74e8b3ff4484b1b78c74e699965c57685b516a2ff2984d372cd88632f49cc7bab45bd3b145686dd4467f6034dcf8c1e877af7dd48799ad8ad60ecc9cc5539db4349dba4645547aa9ebd9f274aedc427b63ed2e9a8499ec258634c9fa7027de6d7093abbe61cbda8bcaec7e26f31dbceb8d37d7197b435c65dc45e2f8ef4355d56e788932b2d97ae31a37cbd2cd74c4f8c314068ba02e35f1a9343574c31f89b14563b633b1af8e863e91457f09795ac2452cfea6625916917ac65ce11f78b07d527ae2e23dfd40f67c70c4c7fdb979ce6a83d66f73b2f2bcc6f7458978904f52370795dec6f3ae3bfedd71bf13e40ed9ca72efeaeb8d1b998f856bad2fbf77c6ba5e6acec6be2f745e165e5795f54a9bec284b0c2ec4aec7e13ecd62ae3d14e0c3319871a44ddb462bbe78aba12f577baa4f17f856a96be5913575f89dcb34e7ba9e453d03db417b358f78b0e1e57ef3eeef22dde70cd71db1cfde45ababbdd40000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v81 : Both (77,81) :=
  ⟨replayCase 9 1141 0x83922ae8a22ad72dd63de5c2cc30c7658676d94f7cf8e42ea1d5d3a107753a36731746c5430e2c31d54348a84e5c2577ba93676da628745a1dbad635d4a9a77186930a424b05c9b0ea5e90d1bace3bb81f96d549d077303785d1336aa156b2984cea6c60f8ef9739acec3ba453dc1de9199831257c7af3073dcf3246847b0c257116e5caebb4d3658de5cd086b8260000 (by decide +kernel),
   replayCase 12 9074 0x106861e67263408898e23137a9a7b07d387cea25a6b9fc5567e0b3f43aac5161074ee7328b410716d24599c952d4594e7fab0994cfb57a0a82b06b6143887e9a7bb7fcd556657e5c7be961aaf31c2a51bac76f4f3f71d7603ad6d13cf2fbcc385ad46eeb4747baef61828757e28715eda77a23c9a5920e5392ee0825abe19ed7b1a1b4768f75ad1eeb59d26c4a7b12ea1dbad9472ae9375ca750590b3a986c6e55253b67444aff4ec3b19c393a82ee43ad9294ee8dcb3480eee2a10ba266d0d9cc477cace57e4ae06775cb994ce77594c7827727b4498772618e2b8c6e7dc9f62ff493e20f357b17b83dbb0e843d4c23956867841e43a18b4321d7b054e5d1ae2ffe371684c770c5ab8d09c85c850c778acf8dc837bd3bfeac7584edde53913ca67ae2e8e0fef92982e19b43516589cfc9f63797329f7cae8a70cc7182707e5310fcd0a681f29bb8615dcfc512d5af1d6e48ddd69efe750c391dc8cea9508f34dea4e9508dddeaa156e8b1baed8dfc71ce5f2be1a93b08bad6d0a5546f759ea826ce8b87698c3ab46168725b979f76949cb8e854d634bc8251d3ab382087ae2f248d0eb762d77bd427620e7de6b5a3020eb6e9375c3a14824dd9750ed8191bb6c92411ef4a4174e87ce58072fa89049e98f5fdd0edb7bbbdc1abd927dfc9a5637a3550f35eeb6ea2568ec842d44abfe6b939256cd4731ca6e30d57ffe595fc5662206774acc6b28d392765920c7d0ed6d086c84393d620dbb4ae759dbe09792e93ee18f2bf39503b1baf38026fdd3b6960cca4b38176a76d8394757b9cbb453a6eb6ad71a58dd5edd6dd4b817a6e056410e324833792b25719733f9f714d6567ae872a0c359657e4db07d9642792d2ca1d6e9f20de84d2874c29e01c024e8d0d9df4ea7d1b671c6c3eb1052cabaffadb67a9d8774af7a3df567bca2a6fd290ea5eee53a9dcebb7677ddc956505eb4fc7fc976d7195e9aff16c3ae05037a437a790a1d6795ac8930cc34290366b953d311c86fedfdf6b92fea98c163e7d4b3d67a0f64c35793c351c0899c03e900d1820fa74e3ac6b3989c29ef826d6678ac2ee77c43fd985773c96990558dceac6d914ba35227cbf0eca3f4e65116aac56cec385f2f8be9cf9bf6a2ce8be8b2094fa2dc13003afa2e2777084d89fa2c9d9b14389158759d4d4526214675893ef043b9b3e6b8ac393a5cd339f94a30c4e64631c3be523909fe3aa5ef526b390496b71e394dddf73b14392ab3c6777b769478b6780844a09410706ce4a4e543c536cf1a318e02799042ec069896589a0fa629cda521d811c33a63462673b431ad213551a9895dc7bf332df306f4d56d122d8ad81fe7461def4b1b83bd2e9859a7533ba76d34a52c723426b3d89269ea6d5bd9192bd4e39c9a69eb151b46e52c71ce87a90b0e8c507bff520a1c1fc123185458acbce9ab5ab33ec6f72f7ff079dc453adf07b549e387a7d5f19fa6b2b9dee0f713c174c4df8ecef5d51c58716199e315d58eb1c431a330c3533dfa7b0e7a6f7f1a836a7edffddaba24fbac50e51e8aa1f27f0e8a1ddd6d3cf3f4e88ddb4f8c586a7f99c5810867a4172fb533cf4f4d0e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v85 : Both (77,85) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v91 : Both (77,91) :=
  ⟨replayCase 8 302 0x1eb0f91530eba8746ec43bec1fcebffcce3fb09b7b17e03e76628ee298d515dd6fcea6e76e710000 (by decide +kernel),
   replayCase 8 1787 0x7d830e55dc74edcd9ac0a390906ad8f475075b8deccfcd95bf2b56543d6f51b039d86ee34777ff7a630ce8adcd4d97cc9dac8d3b9042828d54ae498ac05c18aa9428cff08adc702450285535501cb06873d408e70d08c74b4c53174b468ec680bff069fb80adfd7b1546b5b8e7b45ffd813a35ae87f659f95a8594edf1f7cb9dedfcc4e27daf6ffa0ddcdad673845e436585d538b80cd5052a6e5c0e54338706629c1bb75edf7751e984633dc3a85dccf3ef3ddb843d45b038ce8356af2cc8930a3280dcc70efb5857670c7054f0ec71dac4247aaa2bf24ae6a9ccc14ce8d1a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v93 : Both (77,93) :=
  ⟨replayCase 8 412 0xe5dc7ac5824e1cda0cfef48f6bdda0e1c4f98f87286aedea1d7c0bc859ed6463d93a9ae9a28b3f954529a83df2216bdc7ab9aaa0000 (by decide +kernel),
   replayCase 6 113 0x18f79751d2139d7aa67fd935dc19a0000 (by decide +kernel)⟩

theorem group10 : Group batch10 := by
  unfold batch10
  apply consGroup c76v144
  apply consGroup c76v152
  apply consGroup c76v158
  apply consGroup c76v162
  apply consGroup c76v164
  apply consGroup c77v79
  apply consGroup c77v81
  apply consGroup c77v85
  apply consGroup c77v91
  apply consGroup c77v93
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v95 : Both (77,95) :=
  ⟨replayCase 8 3515 0x1cc2adf6ae6d758a79b359a515a65cffebce95dab997a131e12e22936c631e7204c74d5404d53f5e42f1e704a8cd6e5172fd15e242b2510b888bebce09b704c876e314d57c44cd6d72e8fc5328d76a7948b049a7af8b2a677b96ca928e2930478587f471abbf694a9ed2befdb10ab3d3ad668755a336899465135574de7b74f3324f54df1dc6c9187c45489b0887900d64f1a85255b245a599ebd15acd3d731a829885acc68ac5aa29c2e460b505314c52464334b3385d69472a0a700f358529c2a7c7828ae6d96654509eb2923328b812251dc17762a787095e228af11747facb345346c8f9b7a3e2bce268b460463643aa321b65594a1659370fa5545b91a9d0819c0d373af23cddd0830bb53548d42ac1e2d0a86aeff07980d2c1bb7a61d4f36fe0f8b4795078c2ff42c6b71a77df8d3e82e8f31a6d0d2f36ad3004a92c68cc62bbda7c7918798f20618c98d181849371a29acd12156a5d125144a69da8c79f2aeb563c8745a6e2cf2617ce5348ab5f9cbdf518ffdac79348b670d54b7121f424b38b7f52f7c27a9ba2dcd98f216eb579d62de959b95c7dacd3d6b34f58a66e6f36b73cb755c546993369aa09ba6ecd78b5b18dbc7840000 (by decide +kernel),
   replayCase 9 8289 0xa19510ecf1288c78efb4794ae76618cc387cd764089e1cf659ed8bbd7ac782e54f066fc13e009d16429612748453945e4aa1f86bcfa24822a504a8565b868b338e91f12d343be85f12ff1b2f0d4caee29c350b4f0e6263f6e667844f47d4df45629efd1765482bc7b2bb2aade32398fa72cceaacad56e8452523cc10ec8f27777823e6c273511582072a6100ab95027a44fcd815793cd5a9272966591cd73a6ea56d3d75efd135b6959664ee8bcbd3a56e48a5f99c8fa2756ce313b27009c57c05274c3f9e31f6d008fe8a3cc9b7872d6eb4e55b56f08bb158c573ecc9395d8256f591f80a5c0a5949539d51abb343926b60ab391b9af64fc8928c39df35d278b770f56fb772ce3315cba46e87351291f3eac33d9a3cb3b272890fcd62e0625c8f3ed6a7cf732177521df0bed949af368fe17dd4e47ef460eb9728c5364c24113e5824b572f148768fe0e11737d9ecce9a52439922b3ceae6ac1a431a759a73abc4eb4cc3193c9c7ab5e1fffa8f5124b0eb7987a13e8ee8449d6b3e7fc5a9e629d7949d8873956e93b727925ce083d8f3c39df6ace3ca383ae50a09041f4241294762b9462d669728b919e744a74a21e6e549235871f56dd095b88b5b94cb59e2e613ac778959e9c9d62d1616196b7e8df9dacda651bb374219dbba3d637dd6b39e84b3cf358b9b07599c58f8d272d592d594b3440a48efcf07eb36ad1eb65ab44ef4087944e348ab19294b562ad876b9a57a0c7c399eaadfc127da83c8d3a4e7ca7d17b5c4a3ead93acf4b38f297ad67214228facab41e543f0d6d984b274576276567a8a5635956504253715a5f0d45a4ed9585cf5d1797a8edc39c8990f592fa6e9dc03883e1b0cb339cf44a146f3bf5381069541446e54cf2cc54a52c2333e6174f2d6b95a8f990586be9cbb78f3f770ba1063eedfe78cc53a8c74449fef91f9f6879b70d423bf42c783c6671742391de11cfae4e72ac5c5c2845d82719c25d601e33f8bf1e6e1f295e3d2bb87d095890b085830528d3579dd5213f775224ab71726381adb5f8c3eebadcf14a16284dafe5ff294505e942d9021d6249f7a3c5431968f9c2b6c39948c78473c63cb973d43b3de7bacd5acf3c61ebb3396b2f360a0be5284466ad156b08870d582bbca8aaaf1e45a7a8a49d4dc529b99654f5f8bb693d1e543d372a717e3d9667a9cfbaf391f08dd8df39bb5af1e76cabd1793fc9f7e73fc9fc0c293f982bdbf27fa57a0fa34736b9fab39826227d32458f5bcda758fcd649e39c7b779ffb64eaf8cc4eaf4f6ee7a14e9d083a234af46e0da8381bc9f28df2efd72b63dfa3714e89c533d5cb946519e9dd6bb465f294537cc6ac5308ca33d63c953174f4539797e10573dd4ed976ca10ade3c5d2a12f276cb3d939c7cef0e2c85013dca55e76ca2859cb8b7c27bfe50e78c5e1b885e06972910f425115ee1db9728ca3d990000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v99 : Both (77,99) :=
  ⟨replayCase 8 1064 0x418955337319a9f0cd75cdabd4e4b32462c7ba23d7a4a82629f5d6e5bad5361ef2ad743f5ea8f6f2b1cdb44d1d61b11fcb3b5672d40567987702da74e4a399495d285705705a836adb3919abf9305812baaeb5327a71c98c94a1aab5c7359ed0e72154aa55518f7e9b24574eea97b53b0c1c8f6a062a9935e948470f0ad908df7e7c48de9b0000 (by decide +kernel),
   replayCase 8 2379 0x190261d9ddc6706b0a60f7750de7415ef912db9307e37ddcc22339f139dee0fd83fa792fe2e7cf0e28ec1f8297ddc5c453a4e3228d6391149a9cd9e001f36637b41a984e01ec2b8131776f17e615317d2997a6ba0ed6b16d179afaf767e72dc07a85e933e68eedd42c5533fedc2f50f91307b17e58a4dc1d75eec5e7a4c67f85f07f8e51829647cfa853a55c218bf5abae49f3e9d0bcd0a38bc3502d14937103b4f3649e73b83f6fd420cee22878a0d65eccf7e914d23b6ea7d51ddbf696e9f70d7bc38957cb08bd88cd9b93b4275d672bcfe2cb0bdd88a49b8bfb87761139bd456a72c21c421e7af664a8717afdbf563f5f15fd1b5ac20a871963e39d723a2b155c6dca085bcabc21862ec67d9c97aa57ad6b0eedcd7394f55aa272584908f54c238c9c658c5f639040000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v103 : Both (77,103) :=
  ⟨replayCase 7 352 0x61ebdc5af91bf17eae7f7bc5b623dd3371b8bf8bdf107fc010f5eff863d8dd16c1f3b494d543cc48a2a6943d0000 (by decide +kernel),
   replayCase 8 1945 0x1c5fcc4f673afdf0ff1f5364da074f8746aab140d11443d61c46e8a04e442f443140ce7ab8c76f273fc03e2ffe9275ff009cded11b3684b4cbda2398ae8b182a86c15399dd511f1c2316d7ec5f63e71220e53105a67ae3c0f443df68fe0139d0382b5e787748ebdd7fed1ddfb22be6845026a2338bcf074de77a8e62fe5feb6d59d8723e3069cd89cdebe31d6ff2157fadffa958a21f3718e6275c3dc148460adc67a8ee6e2163b48f9443e75bbd47315d17ce32b68f3953b08540d0391e73a235ef601871d84863dd4f9b00c7616c03d9cdf38ca73b10c5b0431da4f68f0b6c0775f16d11622dd31443d9798a210c510f5f26e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v105 : Both (77,105) :=
  ⟨replayCase 8 984 0xa0f996a47b83b7e989ed77ce0fcf93dbd9ef791efd6cf96778794871d05b71973d79370968215183a0852f158ba3d8b70c747a8bfb2d7717e17554e1e8e17b71f5663d42d4be1d5adc09458bbe0b21d15432859ed89cd0751052b1c813da0c7408ae5613ae38618c9072c91e866374f16af6e2dc2de3b52a462480000 (by decide +kernel),
   replayCase 7 344 0xa0f08ed48b60adc15a5d884293488d6f90a8ff422aecc22ae896163bb3ae7cc39851325be63374708a81a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v117 : Both (77,117) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v119 : Both (77,119) :=
  ⟨replayCase 7 610 0x21d3765ca6d78b2f026e2b9af929ee57b996eb8d6919f62bc4548ebe5f43099ccfb40f76c1ef14e9d3fc84f714e1e49c4af8007731eb89b6dd18cf691cf0ef05be3d3d038f681a04f8f708da10000 (by decide +kernel),
   replayCase 8 1561 0x10e36459fc45e061cc9359f8d3f06c8f33bb3f944b9871c6075521608716ec56ef2dd30bab32f8d29b777c0230e57eed4865ca50255a38e91e63c0f3b1ceb9e4f1cced27824382704d5bc9f81c79415b4994b2b95528e7f0b968d8e27fc7027bee43f2e52788573e1ce3a38ae0e389ff92de047321eaf9fcfc69f85c5a677babfa7b8eb4cea64fe6a446a993c38b9a26f66f367a388c51657f4e6987cb40bc57b4f68f94d794f8074c4daf99e3f772f8bcfb2db2d8bfed07caf7eb2c713fe782bd9fe570000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v121 : Both (77,121) :=
  ⟨replayCase 8 1709 0xe987a837e1350ce8730d16c908a2a05077b8676517a28457b8479e371abb8f1f2f78883d136817b962a2aa931c529af86455df11189df6b8c8f024f336910642e2aa7f37ebaf81106397caec7b30881293b8882ca15510a714f21738f673b5f6bf3c08ac7d7d3621c9d1c2052b840a8a1c2e8a15752eb0621f44e6d9cc50baee749e66a20a0e2ca075882b5f9b68a9e6a40f78c44aecf36f81217bd90b14f24f13ce7ae33ec79436119f333ce7b41992f94dcf5c1b673683650c69e6e5ca73aaf3ce0b94ebbdae7b079cf33d742ae8469e7f45c1e530000 (by decide +kernel),
   replayCase 9 1688 0x2a623735281ca37b2ecb4d6470a4ac192d7d517df86bb8cd1aaddef5dcd59e4cdefa9f23ddb5fc536ec2a09ae1172d6d0ee5f191b56d5fe602921457ef5da8fd00622f9df172ea052630ea94d302684d62e514608f7174568663173df4e357b1451861aff2150c235b23b4e2058bb174a28a17f85ee0b58ba7551ec18448335a2644bb4ec7e46c0bb82d52781643935d93707028466e6ae6a4efb12d53b9d661ca1ba26f4e26643542a06a1c86d3c841bf85d1142c18cac85061608769fd287fbd5a420c358d5785658c8188225904085a5a440000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v127 : Both (77,127) :=
  ⟨replayCase 9 460 0xe62be4c49d34e99dbcd32cba70dcb27c7cea6ed33b7912524ef2f13ca244708570a63e9ba57b432763dbe58b6574740a0f971893aaa95d8624e0000 (by decide +kernel),
   replayCase 7 228 0xe62be4d38e8bd095e91c6de3c74a4c68be4d69998dd211da423aa22630000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v131 : Both (77,131) :=
  ⟨replayCase 9 1880 0xfa25edbaaead7e9821a7c85f084e6a78f949f38bcdab9bbf646dd77178bf5736c2bae22a7ad7e98b41b3fc44f3dadb05d1868aa91a74a717bcda4eed3cfba6868dcfb3e43717cf8a3ae8c594350dd2db39c202d64de2b7442f460cfba457a5bdef1dfaf4932d74f6e07e0c7e4b39087faa6651fe0cd9359ba33c81f54d03f2174b50ffdeee650c623db60f5ec6fa649434e76456d311b50dffe9a7bfa0ff939168debab811b92baddfff6f35ccd2bab84b226db0706b5fc5fc5ea5c027d52a46a8fb81702bff5edc06fcd5c5fe40e0f919b278feb8f9ca3721b59ae05d6e8cfc3948d717f9aac8d0d686370000 (by decide +kernel),
   replayCase 9 2587 0x7d12d194e8cf7af757e3cfc5bfb7d2d1aa3f2c671a594bd58bbe16a5ea89fe2ca3b50e2cb1c5fb90736543bdfb5391fc9fe7125a0e8c8f36af94ecbdafe47532c6ad5fffac8d4b6ef79c4ef7ce27704a70951eee908f0ee7e9e794b3d31f7978ca290ebd55229d2d7a96f8e2ff91e63e13c8d5196b6582ffcf4189d2d43eee88b0e69e79f8f525af3d9d2dfb250f95fd384c2dd197fcb3f0cf0639275504f1c27c2dc0514d304e8cf4e729ed87da9e53f6b7465ff6a354b29effafe75778b9d91e9ef7ff05b32b5fabded6f2ff41a58a4787ddefac887e96a1ce4794315dd186de5e8cfb76e61e968d51ff191ea3a5be16a62e525c971e44e62527e508651e9b33f9f9df70c74a7714c3797db744c779c64b38a1dedeff3f5efde5f38fdbae2cbf467a73f15ffebe47fb509316163167e830c8f1413825384a8c96f4f6fde3c2e163dbd0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v133 : Both (77,133) :=
  ⟨replayCase 9 5446 0x1e5f27c919989b30267bcf5dd759219b233bb7cc7236f148cca95de486f78acbc6ffe21b8da62bb51d623a97caf95157216f7f5d623a27f5f8f20e23bfde5e8c4a9275f772dfbe7ae8b18a1311b38ff5a364311eed7e12f955591b4123526cda22c4ece76d074dd27e3eb818f7556bfaeb1ece7e179cf4dbe3e68995ee3575e6ac22a21cf800610c3960c3b408f8e02ac3b8419f01b329cd33733c9d7c87840313e2af7cf262c1c24de10a3d2fd9d765987770b8211237c77574ddaaa8e8f9eedecdd3d55d88bf1874ebe5ebef574d3c5bea9aba69a7901c4495eaeced93a792b26e798740cf6e67b8d253acd2cca655b8567bf12512cf0aba876dc4f7f2f4f7c1eeb9661d6727b9f43677c4b64cab70addd0b37f82db39515f6916f2c8f7951238cb238e8f44dd1a9bb683967bffef91e54c45b5ceaaea7b1dda1f8e68fe380b9de6c4bf41d0b64c74f516e61ce79850b53d88bae87b5d8895e15a3eaeb4bc125e15bfcb257deff79938aac9d3d921d793bae87ef8c9290f283adb0ef27e6ffead897f6c4d33d5128e95e8fa255e4eca995037bf14b38eef95f2ddaca1d859424642d7bef7f30a16a27e77a27a3e4eaba4ede4cf96224eabac463ddc8ec2bdfb799f37233e6e42b75a6e60d34ce65a95d49cdcf7a554f7cbdbe1a54d2c541136db64a932f77115874386518f7929ae10fba4aae99aeb4cdf09b5eabefec24eadeb2aa9896d6f9399c036b61ccc8ef50cbe3955bdb85d12cfbd5b9ee59b60f9845f1ea3b855d2edcf6f99dacbb753be5759daba60d34ce7541566cacf274bba567b7b7c0dd2ccd491bbdc2399e1c5870d62c9f3ae59666d2f0fcdadbdb5be3ec025590f59be186d6d977b639f10f6a9cf354bd87575647b84ccf70eaa4cc1a699ce4e65d4c77642cc0a7bc7e85c6672b1997b2a7ba7deab187639572ba1c8ccb2c19eccbb2f6ba50c10000 (by decide +kernel),
   replayCase 9 3928 0x40ccb2fc2c55958ac9f342e59a0bc77fc6ccbf4b297ed4d05b55a0ac7752af496f9c85d06e765f40d38a645f00f23a9953a0e9ce6cc6f82acba963bf6dfd3aa157a0a9ca70d3b4224f9da11883091ba2f424c8be84304aeb1748ff253ac416756ca976578d662a5aecb9b3aefe4a76f16d0862c21ee5b349f153423a2f424172a2b27e83d52c0fcb341684831a10393f107c7788275c419526bd67d672acea64b330628d4e83bd9c9f02e83fa7a050b9f611ecb5a4f812d837d977a7cfab60dbd2b462d1c97d2b02a82ef6cd3b9f5cd7af7bc1ffa329cc9ecb98e054a0caa29c345e2f9eb0b29cd97436af967177f19765977159567bb025837c5bdbe91af242e06a557e7df691672dd97b3ade5bf8ac20b3d5e49d7f06e53f9de7d2aa38306cd0ddf2fc1a531a9d07c9fd0747d7aaf26e5451dca614b2a29d2aec21daf0ab953873ca777478bba0dcc26bdf4e42396675560d8ba7de9595f9b32a438306e6cfbd7b44ee3a9c1dc84d30381e58fe11fac8d4e9b31197342177b08cb0f67fa9988353ac5bd8305dd19465113fafb2f462a16a9233ddde89faff7cc23a8d861d9bcfc3bedd2a3ca8c7605463d9b7b35dbda486b632b42d46a8cb7d2c3b9f60c58d52d47e582d478b8650994a172c5a27b63bc88b2dc3f960da576fb339b2c53a58358e31876fb748de3235ff0000 (by decide +kernel)⟩

theorem group11 : Group batch11 := by
  unfold batch11
  apply consGroup c77v95
  apply consGroup c77v99
  apply consGroup c77v103
  apply consGroup c77v105
  apply consGroup c77v117
  apply consGroup c77v119
  apply consGroup c77v121
  apply consGroup c77v127
  apply consGroup c77v131
  apply consGroup c77v133
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v135 : Both (77,135) :=
  ⟨replayCase 9 1293 0xc4dc47a638b973e819cd99cf9cf14fd038eeb764c6c52ea7921decf340f2e1251f5e1b8466eb8c6dbc33af9eec898f32ddf1c9add92b8d72e7ab966cb823ba3ba395bc52a7803323a8f1ea16d05372de263a5bc21120dba91e1e3cb60670a28bfc66c92d399770e19fa148e0c770820cce5cddf95ee36b319715df30ed86192606c32bea25eeff2aaf288e0fcb8b90c3df7f124a223efefb92f7b87bc2590466dfd0000 (by decide +kernel),
   replayCase 8 3826 0xc7413df0c07360587658d6828d1441768ef4a77da735d1a08b06110ab16407615e4493039421c85a1c85cb1e07ff3d4c1f649729235c64154a361a9fa0d462ed316767ece14a6704da6a8c9332a319488a132934c520d131c0f056bfbddb742314fb9397f1c72f8efb127aecde62dc1b3839e8e269290164626135671ca0e4a9133c702da04d68e1a11c65a543b7d7f09d97ecbc53b4f1e765d78a11423b0856bb05dd9596982392e6c2c64814eec12ef06164a3081984bddb5d6822f68c2b2439764b9117a2974fc63761785c189ca89e010ca41a313a29ca766954e39b36e42912ec7feb51952c654ca5024b1992e7ca576e5d14c1fa202ec9c8530f678a1b38523ae6cda9d89b6f68c704872b219317c0a1d140ee0c7381780f6a2090b8e5d92ce2a49eb4ac0a0902b6e4456e796a353f725fd06f4ed6385973c53054dd161bd9cc7328b1c0e29148b770ddc58ed3aadf8cb8cb725870b2ec58e690f4ee4f869751a8d2ef6ec3de65821ff582ed62f4f6aa9762092e35c758efef19cf59b6fb74797375477f314b17d84c60aafcf045ddb1bda7ded83158a3104dbe2f65cbca477b4bb85213bc3de9833dda0ea5f41f52e29edd30d499c033f418923fec15daf152f4635f43af67387ef7c1288e1f29f6fae824b7fbc34d3d21e7edd50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v153 : Both (77,153) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 5873 0xaed69da42996176b1c496d3d52761e58cc22b73f5cb9fae50b8eed0b5f51e1b77e149693a4508ff5140ced2296cb1b3649da965c9769a68708bb13212eeb5535dd61a9ca2cbb1390a1085c7767427483b5a3438d70d2234426584d114f7ecc6d451a4222833a2b77bc9fca54935fd6ded2dfb1c8b92ed607c12d4d0d31026a676bc89339375176af1b435aed226793050644b434e4944ec842594bbd07812059496f11e7f9a1a20da5e4c2788f7a5cd4d324c8d2e2b9a3596460d47bff06bd52354eedf6fb087bd373a4b9da4b4259a31004e36303b53f3558928c62b3ac730c0451c5b94e1c825611c2cd232ba131b48b9c74d68e1158ad6316fa99158eac47501f0a2697d08993c28d7f5b80937b8986adec7558da3d5680ac9fcc0240a4b4fbe821216adc4ee3a351995133279522d73af4fc8b5c5a3fd63f30e545889c709890b5ceac7e8734ce6a992acbbe7af5950eb507c03a12106320f95e721a048ad070219ddc20c687474b43a4bd7d12948f6b21cb146f1772d4e5212579610c2445d3b19583992edb25fa3d34d2908240e73ac4ca5cf091a5d3272e0b6245338bdfe2c0f33a61246d4891a2607504f0d5c2741b46bb26db116d6b4f1ad599c906d083bb2ef42565f331075b609dad334ef6b4e444697148520a2df157be733de392d39314190789c93b4228c833543cfd34421a6989a210a5fb30e4cc4f3b5daa4a673518a358bf0d4986a9b30e54c34b936b451612716b1bb5be25dc6ef60a1dc837ab7676b5350d2c9a674d2da88726d121181d368508614f7f4b92728d5536c9abc6a35764425124d068f521c9f0ebb83d08395f972e5a5591ab4fd3b3b49320c933b2075b1ab73354e9103e33f0efcb06a7529da4f875d9edbef7243ff531a39711c9bc6720dceb7697211eb7456ab914ef06e94855b49851bce3b5c2d649fdccc62b799265d5e7ea8c97cda9f9a5d790b13864733539182f13505f560894d284836076a676944c56b08a6f9f92a3a73e4ab8e98a02a470b88e1ace420000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v157 : Both (77,157) :=
  ⟨replayCase 8 3674 0x143a271745e1123d9750e89df11679214a5f4f08a49c7063d604b1137526ba5617177537786b3cf47c09b6e2fdea236e9b9c510254eeaf2ca8c5e5fe60eae64a91349d5e5935d5dfe789b18934f175911583c971592c9aaaf585e2eba6827dc4dc4db44d50775e292c6cf3f8d32bb29a5e9e6d923d4335a327432c97d3d266274f822d8c561c463e8dd12da7dae2a6d95102d717bca3fc69823188f3b3e542f3a3d1637e55cde7abb35cdc8cdf28de5e8f56f2ed3b128dad5e6e633ce76b4131d531b4dce97d92e115eeffaf3d79454e3e33bbe294732455994d889a26e9b95cf2f9f52d52f2d6bc5de2ecfa790cb0742f9ed9cf754a224db19e66e7af928d7739d4307895775d7465863d7761abbd37d03e6aaef4c479b8139d86aee36aeb703a060eeb37ddce1161f28aae919fbcd5d027aeaba7c945d3dc467431b3f37308b43edadc86158a9d8cce99c8c3d6ceb5b4213f5e45d7da6dd8a296451e56d93bd3a4cdb24d967e72fdea583e1b599278aca2136b7bf16ca0dcc3d1fb1083b19af129189a4ec8a549a6d6da19a708f2fd0b61987b70198a9d39d62b1b37deabe1b4129e5c5507c4a4d44ddc0b80adc0ddaa17fd1195ac313d796866eb81aab61ae04dc4b2ec5770bf19e647c0000 (by decide +kernel),
   replayCase 7 2642 0x1a3962abca89d9952b744696a591462145cb155d4dfabcabec6fb6949727e95254c3825302aea28e16ffc7f4f538b5258ad05ade347fbd4ab12674c85c1ab1667593744c925216b14dd56f5a90a57b2e914acc8581dca5b15c1bbd32ec265dd93ac14993729452b3d67b9750f5efc1359b2f7cbbd7b33914fc3660e3adbe126f78eb312ae96b7aa6dfedfddabd58acb33bcf4f4cf5bc9b6e04e8455a8343d614a15e61be0124c44537ff17b1e44ff625e9aaa7c88a38ddcac7c88c6456310f91322eee3dc42f54b5f917b8ba654393d3c5f4f0a5df4f729edf2fe9c3c184258472404558ff981cabfa73ef5ac4e75a7e58902877a724b2c0922e589dbd38522fda211e78cb19632c6ef1217316583948758ae67ea5aa624ba22cbbc02f9bbd3c7fa7fb5b5c54f22775ac33d22288a31c4d144783be8deffeb8d108a5a9c713a510c2935a9e4470f7681070000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v161 : Both (77,161) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v163 : Both (77,163) :=
  ⟨replayCase 10 734 0x3b9cc7a62dd785edd7ce3a77e09a75f23775777789ee82b74f7a322b1e7ceb1e1d6f9cd6b75d7bf21bdf4c3dd31d6fa61eaf7c5e234c13f42f5ba0ce4e9d913d287f1c3cae305fa62373ba22144210758926e797be17fcfddfed717c0000 (by decide +kernel),
   replayCase 8 596 0xee7347ba2f9a63adff3f7f91698431d6ee96d6f4150244391b7f4b6b7b1ae3e98f00edfb11e3d7ba61837465d14136fe5d877a73569f3e71f7af29ec9dbf702bf7ab2f9f38be7a62dfdba0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v80 : Both (78,80) :=
  ⟨replayCase 10 6765 0x5727bf098899706b27248937ed92a80119a5344743e5fe59cb60cb60da8f780294d1008d51263528c1c4fda22307e187ed5180688d51d1196c596f4409f8e7e9b130be8f4dd8c7964707219de9a77a51f97a12a2c4d18c8034e2efc0a5ea0c4569b55f2ed4174bc676af447fa4dc2f7870cc6a7b19b2c8c0ed33dbcfccf88b1662c3e2c4d377f3cb8fe86ed64c58b3166abe22c587b5671b0f2c4e8f79e04729cad5e335e635a2e9d81bf65bbe69bb658ea066bcc0cc65175a3b2cf5033bb7021807a524290240b7c3d28ce8e659af3288cc487ae9ec83bd91806c8df3628aaa47f097bb1377fd9f68f5c28de92b1d68dea70283ba646c3f3b7665c7ecf326cec8afa36394d74e1fd429bbfbf985ddcb8c2e3ce953dcdf1dc7f99a945e8df407667c063b9a382656617ebc5d706b8db4da683a7b20cae6e9219987eef99b0326fcb8df9e31737c5aca66a37b40be51645a29fb51dc175f00d2df006305b06b01e2607ebaac3823c63dfee987e78e6dc924b3269f8a3ab6bcb72c769aeaa75c4b91d43ec7d715e394ebc8e81631372fcc0018381f9835468b8982f45bb1614030c71c1307108c5d5c82f1361cdc1927453c2492e7866a26f35e146014f714bd9eede08498ae6b69b6db6715dabd17cc79ff3a71a451c27001a17b7d3ef096945b5b493ebd9f788b37b84e26b26b27a72fc640ea74f41755e1447d5bc13f4d755df847d5a2454ebafb609ffb9ea9ef66db27fe9de807a47df28ca424721a6e1dd297e13ca1d4eed3590b81376e6fc3b80269f4f3234cced0fd632bc803f22bcf24ea4b8f9421e8af11db877a8c08268a7efb21f90f095910104e51ef7eb168a4e9d87e744c9f59ed3b8dc4320982eb5ac86f1e56b594f7c453dbce15191deccf60da59ed3a7bd80ed387d3d44f30e65a27eca03c1ecc838653fb95c6f8c3e1f7e0647baa5daa87ebf78ef54b54ba9bee5c37f59ed3f6238dc46d0b3c64520627e2d7e3c817cdb17fcebf2209d54d880813372a9431ccdf8a369c40e63e2d33841cc230bc508133729faf9dbbeaa3528665b33f0991e26cf0dbb6d1898e63b6e5c8c4800ceb26fd7bb62916f99925b6d0cc02493bf09da0c431be8d40d97e1b352226665da00db762593bb659f16a2eeb698c553b698d1bb0c89b3a19edc01df7f2defab7db6fd3ddbd13bf6db6fc70000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v84 : Both (78,84) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 681 0xb9461081e43423e5e1bbecb4fc3973ead86bcfe72f02321ddbc08de0d2af1dc7d6cc6eebcb0817209278c233ea5183f147894340e9dc00c2767707ce223bb2c3de39fcf50f78e420f46cfee7af1203ae9bae2cd6a00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v88 : Both (78,88) :=
  ⟨replayCase 8 1349 0x8722186e4a7d2e70e8ad1073a49d504606c66b83c5c29a5bf81087c9c976607aae209f90fa5d708a2e28bb2c7ad62c98d74d2f2726e5771f75f8f174ec2d90a02845fa847a81c8e61c7d075d348ac89b0b671e5c12ef02dfefc12eb0934832305b6ff7e33c196062c10b50fb8574d2750f13ad41851c3c159322eda622b69d2314b582d402e2826aa13503640b30f66ee333ef1432f074d0c992b93a796d9108e91195ae48c4218560000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v90 : Both (78,90) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v92 : Both (78,92) :=
  ⟨replayCase 9 226 0x3cf5c8626e90d2853d8480b93b71ff218a842a02dfe02d9bd00d9feb00000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group12 : Group batch12 := by
  unfold batch12
  apply consGroup c77v135
  apply consGroup c77v153
  apply consGroup c77v157
  apply consGroup c77v161
  apply consGroup c77v163
  apply consGroup c78v80
  apply consGroup c78v84
  apply consGroup c78v88
  apply consGroup c78v90
  apply consGroup c78v92
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v96 : Both (78,96) :=
  ⟨replayCase 9 2333 0x573c7b69064104e479fb44403d5ef02988f4c3a4e61d1152e01388e2fe0c74e988be0183bd371e9991a6e61f30e9479d24087b9668dc17d419c13c03a341e801813d1b8e472ab30fa293704f4026e0178746f654826c94849b839ee10bada3a90c9bca0e5b9ec26cbe170ce4d305b0867be504c2cea572f346e8a9222f7548e53d150f23c72e4498dbcb273a699ddff6cfd08df1e893c2927cc2dbef55b67f16fbd13bda74e1ef3ac9b08ef4449989f5976276e2d23638fa4f67288d31cf7ca1f64364086b30ca53ce900cc2e279b66ccf2f21246c6c85d0748756362c4fc7a131ce1721fa61934c3d6a1824a8f4c0f84080e4c71dca895ca156ce63f64428b8402e3d10bfd644c8e2e4060e6c95426dfa89b0b20fce6cda4e3d371eb6d84e98427a7930000 (by decide +kernel),
   replayCase 8 2099 0x161e1ce09d4598752ea4723d49d9618f52472e4699b452751009987a4c72949118ef2d1b82e5305dae7072116a57352bc921c272468a87f8863f8fe8b8ffb2d5101c8bada8b30a27f94d9020a3ff8b6c6e8d14d7a34c9b9cc31c18d290358855e74d8049d79e8de6af560b546bcaf0d1525e8cc3a3758846e933387271e5515ca8b5da77258277049f04b95325add56d483991d8a414e48e3d1d84215ca762b9403c7da93e35b37616a392ceee1ef3ac823b66371943acbb13b7169071f655af3db327fd9014c7a41394acd275e3c1863e0c9f5e1c22c4e17230f6fcd3271e6e17d5a6820b8f7d441720921df1ef1e99e4fef1e04e23fefffb54e99fd29c7a74f371889fa464d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v98 : Both (78,98) :=
  ⟨replayCase 8 1913 0x5d15c7c201e4916a0a61ce6bcb42d515b8facf889fd1f529d6c5892f3ddabfe874ab9d9902ce734e14cd36ec19ca9a627bcb5842518be5ac824608bc3e7b4b504f7094a1ee67bc29364575243dcdf8489dbe8bc562f8b2c2245ef145c5568b16641255a4d2d3de2c2640b162b0854f0b395411d93b07545e47f9c92264160926c5f3abd78f5d117e6d5ff6fd5ddf111248cf88244b438f51fd9cf1d3ceb21eabd6bac526d6a3ad6b2192cfe8ad47ebbff3887fe53f785d77513c83a2924bfbd482377f7868a4beca79aa30fd7e79f7283cd9a29c762707bc925287dc75a4915ca3f61b93c93ef0927de12aff2415b90000 (by decide +kernel),
   replayCase 10 545 0x5e3e1d209493a3734e8ad0a215c7225a438f9207f6c13524a4e2cd881b18d3a13cf46b9e3e79f0375f03d506bf50d2b4af1f6a5d0ba2870fe3e77a1742bcad104ff3e43a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v102 : Both (78,102) :=
  ⟨replayCase 9 614 0x21ee5879f992464ef03e060e44e58ccf86417825833c5c0308d277eb5498d1fac90708120aee590a435c6b852378b588385833c723d48baebb31cb9775e2614c2e521afa42c202e9cc3aa6c5c70000 (by decide +kernel),
   replayCase 6 222 0x21ee639a54614dca74afb6742b936696a9526698e47b236ccd2210610000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v104 : Both (78,104) :=
  ⟨replayCase 7 736 0x4362216902d4e74f5f8ccd58c987483cbd895e89de8d38c4c9336d14ccdacf281a6d65765882306003e9c824ca38c514c6d01996126ca718855248c1299e65f5cec9575ccc32649caf0fe44bd0db3c98020b2d709099324f1cd0867d0000 (by decide +kernel),
   replayCase 8 672 0x2b948c4a603cdf0f1ea3a7d824107cde90434a8ccb9094a8d6e5e42e85ce875d4e475047430a69d7814a0094ec8748a3435e19f74823713b102e3aa934e1e70ad1d0be2020a30d2c13d5e92620a2a4118f521c230000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v108 : Both (78,108) :=
  ⟨replayCase 10 2473 0x5e245ffa32e79edc5629e8aabf328d2f9f3e1fac572758be1f692d27ed17439eceec1e55fe4230714fe68b85fb47e1ee873d9ddc763c3692fa3fa77a8765e1e3a36a865980019df6659043c04666d8258e647004c248143fa87f2eebfebfebfa2b36db4c89e55e4aef40f8a87e55b1d46e39d67c89330fe536528141c630d618e5d0c7028ce6da519758a1db3fbb5980566ce020320640be8db4849eea06e9b6edaeb17f8064173495154410e4d64173495154410e4d87b200c7e0aa37b386482cb8e85badac50f2610b3a2cd80a76950dbc6c53da6df2664d0e9a878a8ec9b947890e3cca2ccb2ac5f641c44db5d21afd3ad9c64a345f892634c596484cde739c79bc596460e241a73dec978b5c0aa713b0db93e6f6dd85b3b67a9ec49d30887587d2fdf6383ed2f24b24137625bb007600993db90000 (by decide +kernel),
   replayCase 9 740 0x2aeed3a7c63a739bd24b45252405dc3d381276a809883d361af23f5d74c31f92cdd9e5f46ed409c1c62a8d74b893fa2f927892a31cedc4834eb1cdc010ac07699002a9d31004139f371c79f737276009c262ac456e449d6358f60c0920000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v112 : Both (78,112) :=
  ⟨replayCase 8 1572 0x43908b0f8827e6f1180c4ab2afb630f9c36147617613f37b0bbbd1587f6157ddbfbbc387cf514016b562100f968df778ce776b808666295298ccf22b8199e988f7c9cc01ee66a84752b9f1a85935426a02a1332c541c8a4cd8c60967914acae233db262955b5db039c3eb4f826f98c0dfca4167d5aec4c842ec2c81cb06604e3e3071e8c13066176c81f2b883850416c0d95b18b98e94a6b0a535ff174d100e3685b37ab72e8de8f2d61f7987f453865eac0f5681c98ee0e200dbcb4259c01d848779523d0000 (by decide +kernel),
   replayCase 9 884 0x2ae6cfb41c18d1818ed5312f99cd5f4dd40e29ca6b0fd19cdec304e93ce1d2ee4587c21038e800c700f86030faf420054eff50def02e2cc20af051d09c76dbdb1ae811003d2fd3787ecd59a5f42aec43fb9fde687dac16ac2c3723a106709ce23ac241ce2ab2308b7263c01187d010000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v114 : Both (78,114) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v120 : Both (78,120) :=
  ⟨replayCase 9 2033 0x572b063e388e2107444492a56954cf1f03f630ad99f71d3bbe7cea03db3896c549369165fdc2b80e9f0c9cd123acbae7cb80061584d93eb25bc86bb98798124320068d6529b746fa821f0f4c0c98104f5a82d9b26af0102be6e35f5f24a663dd7d67f5a32636757cf21840cb3d9583db367b13c86e99f5061534ae602ecdbc890930b949c84db5ddff4a2ac85c88526d2326ea65cef8c33662c891a24da692e2cb2e571379647967d5db74d9f9536e9bb88f4e75960b30403626dcac103312ef7327663f6db6d9f5688206475671b32248faa367db3372336764c21329589e2be354fd5a64e46033c6d9340cb6c9f6292b3e1664965b4ce09270306e3b270000 (by decide +kernel),
   replayCase 9 1396 0x280c687ae926bb86971e8d4b5cd733987b8a821e6e6f87c7b047cec4105ca75e4710ffef932026b925a99170275e5061732682e4d4a95789e5068ce4c09c974a8fb169e6772d5a403892ffd84156d171571e8d89c9a05c296cf2ee9cd09773f2db197a93cab726bc72b8f2ad082ca2f41241c075961060610c81203901d30e6e088c9c891c0e445930adf8a2c1d91abda4d21093ce0168663ee11c539056abd6ce073b413c812218f56ad9b9692560000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v126 : Both (78,126) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v128 : Both (78,128) :=
  ⟨replayCase 8 1157 0xd9d08207a5d7d0ac5db5ed3de0af2ad63b49d2727093c7c9dceaf252bb76b1cdb915ac624db37b10103cdd16042106e6e8a191176caca7a52e3f85919c8634d7cb89a06ca6872f22470398bb1bed9c981b0e735805c53969055c5c24110a0038b92909ed3a1659cde4635f85f69018213744e5df64ce590508ee59cb6ef4a0afc6655f84ae7721f85ae7665c58c7225ce0000 (by decide +kernel),
   replayCase 9 1249 0x3292a34232ad3a0fabd65d09c92144ecd1030fb3680ac2087372022d14bd21f4c276051f24c7e9c553925cd20ba78fab8926d3d7044ef4d5b35e3e9fda6132571f2482ebf651ca7c850f15cd736721f6b08d2fb94e76963f87d16e6e6fc449326ac02addcafca6e6eac03e229c922af252d8c71946cd9ca15f9bdc861f0fff19ab3a4e52d0ba2a5287d24529334ddb6aa24eed8649b676cd1f201c270000 (by decide +kernel)⟩

theorem group13 : Group batch13 := by
  unfold batch13
  apply consGroup c78v96
  apply consGroup c78v98
  apply consGroup c78v102
  apply consGroup c78v104
  apply consGroup c78v108
  apply consGroup c78v112
  apply consGroup c78v114
  apply consGroup c78v120
  apply consGroup c78v126
  apply consGroup c78v128
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v130 : Both (78,130) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v132 : Both (78,132) :=
  ⟨replayCase 8 320 0xf1695cc3fa842cb2edd1efc093c287e507629870a2c309d6fbea3b781756f59dfc4d277697763eca0000 (by decide +kernel),
   replayCase 6 174 0x1d97c5a1be6678709c41787f168cab0ac0d06b0bc5a10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v136 : Both (78,136) :=
  ⟨replayCase 9 1776 0x42614b5068aa132fdc206fbb91c7770b4080cc7d6197c7d9bc2cb5c23aec06082b84e45738f850530f21ac2ecc7219c41ccb00139b858d4268956f3ce5c308cdc5c85da6ba94a54b8de55132d8faa6773ad8068a73450b1340aea2ce44e009fca4e199986397441a81b6fd44d83b618ee46ba8cb652c104d84e3bd51402636456f6f52ec394c3074a4bdf592c304ea1d53bcc9eb6de64ebcf51250f4a058d4a06eea36cf7a536c4bae7126b6ebc4bb84158e3109998566c266d3640699a66a1c298987262018c459caf69331672ce54391784b9f56108d852b561fa1be970000 (by decide +kernel),
   replayCase 8 1167 0xcc440b377f85134806bfcc242acb4ee212dd525134c113034c102e6f20480035ef84d336da3440a68202f340849a163261bcc008a95d9ef5607f50d71cacc30977f3fe23f2db289a52919abaac3583a8b6bb9fad37def56c75f70ae122c9b94ce50a61b5415f45578e6f0150e6f31ade80a9a5f5992bcb6f3bc3c30fea2db48e43f72a0ddef0e52ec437319c21be66447e70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v144 : Both (78,144) :=
  ⟨replayCase 10 2201 0x559779ee19edc587dd17424c3f06ba7d79ee1742346faf271bc985da6f62918b794a8cd1a0bde0c78edb089e69c26a411a5c9719ba6f74a6bf64d09a284c8174ecfe2c143f1658bfa1afc3ca54548640a79d43fab3aead5af27ea5d4374d787a78530a5ab8788390390f0a520bdd315e5fa13e8411a1fd7974cd43cf6859743ceaeebf84bef1b6f1be8e1f097d1f67fdf1b5eebab1d07827ab1d75fc278423c84bd7b0930e123337f3c7e3f0ff9a1e3c87c1c3a7191a6dbc751bb8ed9c6e8583fc784713774c42646dcda7336eedc9de2db4e61c103140b611bb132d8d0b3c3920e4242567816e7765964ff4c36db6678f8684b77c1ddf0dbc668a6ccdbb66097978d82dc6d805e10db4eb1d330f413665bf2e0000 (by decide +kernel),
   replayCase 9 1676 0x2845a71e12fca7ffee9e204f520a7fe7c35c1697350e65e48c2d26c3e38d58ba7d6ddddb59aacbdd3d5811bd1b1c43ebcfffc89d49c69e6cf9f21fd6de8d4d3e9bca35e651af3a6de43faf21e99a5227e571cffba275e651af264793fd7869fcd392c81bbc35f896a05c774cd5e353b05a0b480a21ff8fa2680bc87bc87f7bfe1fd7f84c3c6994309f079832979b20885d6187d1a759e2c611e7fd62f46ddaeaaba67cbeeaca5dd3fa34c73bc5b69c2211e92b907353ef16420c73de96af3da7c667c5e21601a90c6112fd84e232df972c80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v152 : Both (78,152) :=
  ⟨replayCase 9 3793 0x57221842b0764822d149ec974b81363e414e984d2a563eecc7f824feda15dfb71738ec7f068bbd7be803ca1ac53cf566b13c8b8f443cf56afa3c2976f52180e6493eab1269be840f679d14fa3961218f7de2ff77cd389ab107fb21cf58fab45bed944f2806b14b2ccdc3cb36ac230cf2b040c45f90ed28b509f94134f7dd8624500f7de451a6791535cc9336d594d934daf7f90b3d42cddc9b528174f19cc3e6d1b33eb3229989960f788178994a1e172cb9499c32f19b89f9da1f713a85e999482ccda6666d643c55d93641d2e16032ac3dcdacb9a9ca421052d14295576187b2acaa410898b21fe0af055bca2fba71fa40b4a0742def75dd3d14b881841f584f0a3a62e23cfc645ca0947e174187876e03fe7e14ae76a8d8bb3e2e43024eafc313cfdded870a36740ab7960001a24b916501bea2e7cef6d64544da2cfefa284e7f12c9f4f3d7deb9be0f754e583a239915130c7285a45c4734cfb17c28f6697445a45fa13a9fbc6e7d5abccb3cbd4f0a44d0dbeca630c90679f02647dd3d622269d68e9e333c99b186f0c8b6cc3db89163e1913b770f87f6592986b2ef18590a70fbb922bddc4d084e9364cc825379d7861c6fd89f674e70f59b3dca81da549930851f09b642e448137ead08960a40432c90e86ce6004eb2680000 (by decide +kernel),
   replayCase 9 1933 0x55dce8a4e3a048b2943c6906641ff8318dac5d0f1b549538d5e2721ff06e4706b6a0af1a182d6089d9636515d3ff696030fe9b0bad7a0b4c6a1878980dcd4d3b8ee61ee5cc7f7363f5fdf6e758a38729d789b11fcfe9dcea2c497700220a4d2fe8d5cddc0b2945fa358dd6689bede8da3fd1a92415c33ffd31482fb12462fca7a9174e396239126b22f4d6f29d85a9352c8b1f5aa1ea418f040974ba78e0914e0fc70f5189034c03bf33440ec24a729cbe35bf3397ab86fa80c3c2d5b7fc4a3eaf0204e5faf245b66d3a08428b67296a5b5494a4191645802c2721089c9c27915608a383805229d309ec0cdc08300414c000000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v156 : Both (78,156) :=
  ⟨replayCase 9 474 0x105fd730f7190acb5c3b0c0d71965bc8559f2626936cc3d608924f5a3645c6c8b87c6e89fce77adf3b8cb3cf576d214beae78f90f5bad9e7ca9b4850000 (by decide +kernel),
   replayCase 10 570 0xb0feb6fe73690034dc38b4c4b39efdc84870f9fdf9081d799453af3db3a11dc03457eb97009672790969abc0586582269097a89e2238120ff4c23f9cbc7c77390361486f573c7c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v160 : Both (78,160) :=
  ⟨replayCase 7 127 0x5b9727132edb0b2587a5a434295c0d070000 (by decide +kernel),
   replayCase 6 186 0x2dc9470fea9775e063d5d2af2f6ace171886b07558e833c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c78v162 : Both (78,162) :=
  ⟨replayCase 10 2154 0x165ccce0e8fbde0179acaf3d6a0e9361e75758eeaeeae7837a0fd4f7b3fc4af0d1bae6d8820b03adb4e00382e3f082cef31e85bb2c841c3375de5f7632d0b077cd73cd3cc2feeeff25da8b3a2719074b45f6e38678578677c72d70630eaff0b3e32108bbe6c84607487893d049f1f0f4d0fba7d87dab8f7c21e318f6cff556ccee8f067f247713768ffffd62714f3eba421e6e2762387894f216c2f369d01bee93d3fc1d93204cc7a031ccdd6a81331ec7c6399b8f51b89d881138d5291c4170291f42c0d9108235e3b5fba7c329767ddb2bb23df6fbc32d37ead955db746cb9ce3a59b8f8e63bb5f5c3b96df841013d61c70efaa86e2ebefb32dcee0101965bf7c1c4db21646de961b2207e2420000 (by decide +kernel),
   replayCase 9 756 0x5bab970a43c2b396781daa7637696a3b556cc2c2e01b0baef02202ed5f9bf3c3e04be745fbe7cf9780cf1717572f322e708dd8928e9dd8fcffe2db1f63fc2020a41766f9b033f04eedd9c2737a01e3c3b41168540ddc823456300bc120db30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v83 : Both (79,83) :=
  ⟨replayCase 7 1281 0xf6e2eba9d7a963cdcdb0f474506bbac75141bee869f17523c8dc9cdbac1fd2ebbfe9601d6a88d616dbdd634566abb9577fa3c5ec11caaedd6022a255d3a7d60955f6e28213284b7a9d5dc956180eae617afabbb23a8bfaea09be88fb3ff9d0ebb52df7f5dd4efeafda6df4dcbe7bb277df1d30831a3c5ebb9765ba1573d1ec181c2e8aa0a420209c2efafa341071b7057498d71c500401e435eab43ed23730800000 (by decide +kernel),
   replayCase 10 7137 0xd3ee21e14fd5a5fbcea433dfc1f56ac11ffa6aeb3c7bd7dea1d83b07d9393b64f199bc6fcc0f7b08c07bec47bb9af9ab5a6efb798ec8f18705798fd09d99e16b23c2fcfd6441c15cfddc9d4e06aaf0be811caaf41ea17cb2355d7fdafd03eb6db7e14a0b6a9ef0a7017186a2eccbddaabec021ff03364e17a85d7a8423e4fe307af8e9d7adb8c3d6dee6f423aabbd09ab5a6fd93b06f48f9e63f2864eeccfa12aee0ae307af98287c28b9c988692b8abfa10e6a0be3ec420f42525b2659cb30f8071094192ba0de91537301d438341104055d0b56b40da6462160950f0b316e96caef9d99fcefc2d415babf69ad0820b040e7dc38475085864a0b9ff290eab96c0a4cff6dd5c47cfe2c78a6ee5bac15b27ad7e8efbcc1887f8b60953976dd6ee5b05c69d3b9b0114066cfc0fadf77325ffe1fa393d6bf4762179ff9228c7a86461ef9e043ea78cf18a90aa76ca287f9fbe7e1e215fe7ed7674785ffef14a12556c5bae7f5d4f9f853fb0c55d95ea903aa8629e636310f94364d8ee17b26ae8479c7056212671cae28d7943ce3e638f3f937a1084fbccc4e603d1cf63184e81a1c00cd9db284eb59f3e82839ffecf796d455b03ff840e460acab4e609d24a9d3975f459f6dafdfb053db5ed9176df6dfc438401f08e69e4fb87e7c012a8a3ba0df79a327c204a1ea1c75d06f674c303844e9cf637bc9f3a73b29ae793df5eedb7305560e17db64b9c798315f3042394e103ca035b9a7cf90884741d1fcf7ab5c9ef7fc5b977852abe538f00f5f7ca1ce3cede71e76e02e4f3c25ef0101ef694bfc609cd1cf743befb7fd51a9dd07f67cfbcf7cf7cc12879c784fe32df3f8930e73dead3ebd7da38f527adadd66dbf7476bdf98f9b7989f281f5b4bb5882a37db8bbb80a03d6daf7e7f412daf8be53a490c60a628161f7d6d1e3e79ff85f6035ef773cfeba3997cfdcd314393d0aa53961ae61463bd7b007d55bf6be95e165f406eed624d807ca84ebf649f7b93cda0f9ab858e4bee48a543cc1716dd748d15f83ea750fdd502ff3f3a5c6a453fe7f9a39fba0f9a7b93c01cd38eb9a3c02375b6da9c4e56daa8ddf17c9cbefa3e8253e83d757cac49e01073173f4e9ea8db6f8e39a6e1ce9b6dcd0fb3a1e740be780798183bd21b0b4fd1435b8279c4751962853120c67a845607cc292508846d0bd847942749cb407d993a3ed42f861d1ebafbb98430531887083dc8b4093084ff4760a3b188608f5035e3182a677430000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v91 : Both (79,91) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group14 : Group batch14 := by
  unfold batch14
  apply consGroup c78v130
  apply consGroup c78v132
  apply consGroup c78v136
  apply consGroup c78v144
  apply consGroup c78v152
  apply consGroup c78v156
  apply consGroup c78v160
  apply consGroup c78v162
  apply consGroup c79v83
  apply consGroup c79v91
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v97 : Both (79,97) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 2132 0x7b72fc1fdcadb6af673f6fd1c72ccf32510e0a3238180f35df5dd0d9d3bee17a3afae1cc5ca03148c8a3c7de009476768efbc4efb477c48fb47020d85f94eade53270340a750fbf7e004e68f7e90a2140a517ddbfe269f49b05c4b85ff15a3f79e7dd3d72f896b77442ff2b1dd9e7ff6fdf5d3dfd827d9f7cc25e868174373473ff3fbbf8efb2fb3a5d6671092cc9143c52b28173ffb7fc1fc9ee359b75353356fef1bbd77b81fef184ca32898e71dfc9b379cf9b771b78df76ff5d779df6c1c2efafbbcf6ea6c312f218072540a5cf7d258f266c946a1c5fc23ec82503a9df1e38a066301070bdc6e9551c8c97d6b7e4f945407b22a9a1b4c1321bc9cf7d08e1c0085dcbcf75a9e37e4f0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v101 : Both (79,101) :=
  ⟨replayCase 6 371 0x31e589f1b9e39ce78dc0cd1ebdb0d2550cfb929f7dd597b70ec365ef856447b163e5cf2c4fa6212867b61a87f2c3c0000 (by decide +kernel),
   replayCase 7 498 0x1eb1ecdc4022784f250c9433ee0a6301e9be57f3fca0829dc3839907c40399b051f2213250cf8be2c83e2fa0f226207dc1463e9b2710134de0a220e8ad6b50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v103 : Both (79,103) :=
  ⟨replayCase 8 2071 0x28c2e6a80ccbd7b50c25f576094364ae28bd63d7532fc1592819f3cb37d701ca9e6d7dd4ee15dd07b31e7ce009652b7cc39a517641fabf3501903eb045e3663222e37b0772cbd675919d9c646660d1bb035ea031814a5bea1f5d57040c26a3e5534508b864caa199b6b07d278dd77da1d9054095f7027ec3052290c0c13855781451d500f4943818cd5e6273b39cab43e6adcbcd599a28c66cf06c533e560cf6c5900685ecc7b0c1e1fbeefa0a443db1e40f2cb0fbc2fd8405e46f1b83433348eff626b0fd7d18cd11b38c89a18cbb20a8016b5efd8c951798b72ea08a69dc94bebd803e597dc89c2f573ef967cdbec38db01c9de59d4e0626fa0b136e867933d98e590000 (by decide +kernel),
   replayCase 7 1276 0x3065dee9821886ed4986f57345076fbcfd5879b67f372899a5fcbfe59c40f2fceff54d2e7103de2e23d558a333f52d533de65729e2e99264697cf351ced7db8b9eea27b532f501aafb5ac524c546bd392a4ed3b4c557e1efb3185e96631034a3d5f3f1b9bf170d55ea39db80b85b0b195f8fbc0ef76dd724db315fbcc514f57cfdc052a7f2652b0d80a3a9c5734cfdd0caaa498a7e0ab878cc7d9932510c3c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v119 : Both (79,119) :=
  ⟨replayCase 8 3021 0xd75b8bb9a8beba6d1c6d2fbdd0d61e78c94f93c2e8441e37b45b6dfd77b4b3c57e4d3761ec8fd856c141df5bebfdaed13df64d87b6081af6c21327368a1cb33410a31b94d4614cdea66f26da319dd34e66ff46f2bed027dd24ef5133b95665090efc2e818f1121892a51ee46b8a2aebeb577fa96b8b7c6d70d1f0a5e3c44bf2528579b63b4b257cdd55555b632fc5dbd571b69329dae8ecaca435d74938e734541508ee454fe1c7148de8bf092279c89949ed02c334524de6c63254d4db3977702a0a81ef0a30bcf943f0bf05d0d7d6adca4927973f9da65b8b40426ae9a99a2aabcbb194b2ecd5316bc9236442581b285f7d0b95d4cbe8d85e0be545efad23ae0f7e08559b6545d2724b5785bce44c20e5cccd997b97e72942c7f74b20d5ac64a65c59d97e91cbf7d72032b726c768cb5da659259b51b516d77ca4da8ddaefcffc16d95459c6abf8b2fc16d5a8ab3402bde5d53cd0f7efb61966e524f26de6193d46d0a6688cb7e386f945493db2a89ffae6f4c9e9d0172990000 (by decide +kernel),
   replayCase 8 2347 0x1047aafb9aa6be2f7c1f7daa97cb4c97b9aa679c174914a97942fad145a9c8a4b451cd982ee1cb3ba9f0a52e1f05c108d35f79b54b794368ebde68d93ee08def3f4a1cc1dbb2652bc4f7d88a6731a161a794e90a5b7cf64fd43ab5dc11c79ea11db0d37cfc45d62e672667c5f61caf733ad86288476f2662e2eca55ea2bd1ac5224accc58e6915956b297d434894b9e98a31a42b94a774c8d671c73c045507e03feebbeaaab3b54bf83aa3549eda9d86c5a28f33d725bc79da4daa7cdb779e85c888230961760a3fd574b225d2e212a4bd0578c9480e9222ed31fc5aa3cf59ec751d257f1ee7bdbe6af1a6f094955551b8aa98a033ab519a4186a925dea4f6821b53b556f7b7748c733ba1abc6b9292a8f1cafcfd55a89f00a33d23222e4a8d3a065a96d040000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v125 : Both (79,125) :=
  ⟨replayCase 8 218 0x32f6fa31c60f7253ecf1910de6065f5913c3137d18a0725787ef5bd0000 (by decide +kernel),
   replayCase 7 315 0x6fa65e7a074f8908f40f88b253592888465e03eb5c01a67d508c94d25883b76fbc01b79f69be6440000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v129 : Both (79,129) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 1685 0xfa8616004f495ad50ef3b4400783d4fffae11cc2c4c4bb009417bf7532ef3420ea6a4a92e131e9879416a778c1a434026711043b1e70dc8d08f2fad4dc27c26f3f97e4abf37b341eb07f6ad4e41017e6d6f64ae5e037c96f2551192b73404d7cd60b96c7f2f610462fac26c7a859ada2348d08b51d7e57c2f8e8f2db535cd6842e5af7c1f471e5bfc09a62830011b3bf40ee6fb7c7cb6f1723471204d07bdc7435b56744b585da1d717e49e58942fddfb4111cca85171858e215068697257115c26c1d46b6adabebba9f9aa6ba2357d1419170000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v131 : Both (79,131) :=
  ⟨replayCase 7 672 0x60e495e86bd7aeb61e5d6c7ba1a638a37afbc53180cbfbf04dc264a95f7d0d4357bbe88894957501a0b9cc917f18035bb7d1f4157606205f47937bc7e307d11dd3ea327bdbd60367c30df5ed42f4e098cc0ba1090000 (by decide +kernel),
   replayCase 8 1894 0x3c60d1f7d811fed43d27ae1e037dbdc45fbb5ebd19bcb150652fbb48aa0df6d98a2450c3e5f21d81796276fb11ec2445b82722e516c779f8094ec0dd9387753a1b766eab0f4ed1f083c2610314665bdc4f0a4ca5ec4543f769b296500683c2195f0bcecc76e4e502fbbdfd2e59dd9320c57481fc708638c9045f95333f6e47755e2d3b732dc1b82bf32f32eee139f81e7ee865b5a8b14dd9002e0eef1f7af73d87a741fa18543bde53fbb4c3297dc4f34176ffa19ef02cc8b0c86ca4699bcc794b291159d8875e6328d7cb1cbfb2a598bf52db0dd9baa2cdb0495263cdb7d4a9b0d18c20b53b35705a330662620000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v155 : Both (79,155) :=
  ⟨replayCase 8 2273 0xe985cd0939a7c3a8dbe825f7aa6e051cf48a6a6543b80faa28dbea10b98883aa73dc26c2aa1508d54fe8a2877c0675b704c0b45bd78ef7d98dbac7670dab3a086e4c30cface72d7f09b2c83bd61e478f8c59651f75ed7ee520cf876e8041ced997a1ee18ea9c9b6b78537facb36841e877adb6beff3edadfb08748dc36f738cddc33fdcc1fb997d3770ff13d7c1d5d70f0c5cbcf95776c08970956b9f147d84f664f2d91005f6f4909ef2b0462517cfb98771476b5f212da1f65bb99f6146f097c62c89cddeb62d6d8a180a6600730954d85f2b9e29c10c7d37f7337628729b7f8bf0430461b11d884bed7b2dee75cc228fb7175ed0662a141d0bbb7a54f93135ca5b9068d9e47491db3ae63be8de90e58a1d8fcd4ed841ccb99077c0000 (by decide +kernel),
   replayCase 8 3123 0x7f3b43d393ed822a32edfaab8f7a4720404c4933139c6ebaebed8acc69ba4a7655333a3f034b437ad0ca156d609a7a83a91d7e8fc10d097160868efa5cc2a62e356b89d8c8ad10dda99ac581e678eb563560889d8c742871ac8214bdc4205092a9ad02e052cec512d2d4edb13f466c49554cd2aaf7302a8c85552081af731b685aca4732412940d6d0f86926b6dbb5f31a1f76d97087293d74bcce8490b90e712ebb4d7a87cf9ea1b964c8a94d64195243a9b1822a22d1ce9ada1deeda111972805dc4fc0b78d898e13b6cfa50957577c370469a62c10b0936871c5ace414c31c287faf7560427608ea5569428fb520a8f15aef42a10ca70479288a1c91c0642510e9f7e14727649e83cffad7dd5f3fe0ae167d265254a989a339160768cd1d1949a7dca47f8db5123f3b7ee04217c3067d7db0fde230067da142e67a874bcce75d74f6b1d4cf1e7689a5c4c7a866c698db7e71ed93a39169af85b1709ca74d492d31ad71e5ec9cfbb8447e06c1b6ab1091c9e387a75fd5128f9f0a37bf4dbd7bd92ec935097d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v159 : Both (79,159) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 516 0xeeb347a98a075067ce3099d45dcd705a9b30ae0f8ca8c7455e679fbff48a25949f9342fb7c7063aecf298ebb3cfa573b1d98be75ba8439612c2f36210c21f5e3d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c79v161 : Both (79,161) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 566 0x3baed21f3ff514fd49f79fa6bb61f38f6c2e591852ea3eba5e3c7d23ef90b4c6dfb0f51519bbad9e9e306f4d61338f662e5bdbbda55ee9576f5f567d716598975ee57a208f177c0000 (by decide +kernel)⟩

theorem group15 : Group batch15 := by
  unfold batch15
  apply consGroup c79v97
  apply consGroup c79v101
  apply consGroup c79v103
  apply consGroup c79v119
  apply consGroup c79v125
  apply consGroup c79v129
  apply consGroup c79v131
  apply consGroup c79v155
  apply consGroup c79v159
  apply consGroup c79v161
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v82 : Both (80,82) :=
  ⟨replayCase 9 2872 0x4cee5937503b7efcce3cc11d7f5efd76c9b5dc7a3b1366003d76c2ebf847f205f80f4e474fcfc3d8b13f0b1da31d884e59eaaf380b1d81cfac6f13f6606ed5fa7db76b666cc0fdc94df2572558472ade70ec13541f9f2a0d196afce06a47b06d5c63ce1a82396592f671cb7a7fdf659c1cf472da23442de6b16609c1f8cf36aee0f2af2ab7aaf98157e7e906416fcd7eb4f89f99b467e6bc4ba7f26f336fbbf36dd8426494f0dd7a8c601956e1ee88fb79977427b1cc4932561e569315910dfa8e84193b570176e5c8f12bb57b56622adbb912f732df82fcf313b8236f86dcbf2afd13b30233f0882898b879f9cf3373374774419cf6bb4768e13f3b6df96f4f964c137dae3f0f2d01f55489012649e1be4a39df90d9ad333ed8196702ce12659a13f3bfeb059047382b209ff73bbb018cde0f1192011af4f8fa91f86ef363bf35f25659ea4f383f688f58e6623f0dd8ead1f3313de95f656d19937f73f330c7dea59b6fd63dd10000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v84 : Both (80,84) :=
  ⟨replayCase 9 2844 0x315c904a5dc1456601c935f4155e82788f21235fc93174141736761cc1660fc73d87220917778e4e88c8b6d47249d7a37478e9126f6da6820d525319c204e8a226fb395c8055fa7725ee725045a09cf4bc0958009c922d613922e07e1e74a460b25c02c2eae7e82e7476aea3560848b415d22988c9019d0a3b09e2aad9bb36ee0b2959b73294efff3343fb7b0ebb5e8db36394a1a086d493bcc51882554341e0a2999e106f1d2b038014b2209d91579be52c8e00c09e30e6b89d1738a06e6e74aae581f1ceb6c047295848b3700622966ff4d21dc0351c702739d00ed89887a3c185ac94b805474568f067418e472bb40f3a3bbb88523481d7d0b8581d40a0401edec2f0f5dc7794ac7b877047037e2aae5ce1e3bb29e3a2a80ca5e51031b6dda0727e75762e3972a3d62ce9203a5e44b7b58d0a4a15882406368dab18fe4ca16369334bfb7202581dbdfe13a1e36931582815afb545072c34e582c16cc61db7b6322650000 (by decide +kernel),
   replayCase 10 10631 0x20ebbc01a02fd7360dbf79b866ad738c06032267330091951e98069c95723e6ec61823044068b76678381e3099d513b7e37fda2abbf3c55d989651daaede393382aa576e5cd20524dee40e0cfcf0a3cd9168c3c555b086ee01a8c78c083000966b8e55fe3cbecc61d7808cd49558ea4b4c3b36ee1b66f5e8119a91c29530ea4b4d6521b94c6e551c36070381bc55ce08766c250376572bd1853524abf4c146475a071c8a1aef50163a2488ee1b2640dcbb81bf15771224740340ff8f4061b7a157e1d8437837e1d84377333c78ec8604c19facc1b4e0ecde3031c6e68be39b02119dc8aaae44089d16ad400c255b16728197b0ca3bb6abc79660e3012aa7505c86e79debe561b613f4174395d8a4c5551139b5c8a0a0d82898d582c12d557cfd9d349e9f03882e0082401dea35672293d56fd4d0b6304723f13f49bc3dc778382d9bb8f0505aa716c88ac00637e1bc29ee71d4970a401c8a0dcd451882ca4fc5d3ef0f1823acc207d2f6775cb739f9e4a5ddb2fcf602c88e8703109ce59a68009727213b86c74eddfe451d436b716f809ed4bf9a5c91cd4b834f0d3c0306e7f02946c52c7bb3e93d46eafc9cee5510ee0d85655dc361b0618247819ddd6ae628ee72831c477e00e055ace429279d443e7501f88cf3956e38367072eeb48a0cb7041986951160a700c735bb1d98ff3228330f11f925c5cf00ff0a705c21dc050a2e23adf4d7702cc1c02d34393313285823bb8fb7c29325214180ef159dcbb7ed38076510b093b2ffc040fb04f6437d4f5a8b8e6104077f211ef4809272ac2100ecdc1a070dbc85e089f4f0d869f0902260c39052b91b9d1e0b16d68ea5d481988f1769db9525c6a0cfd223b6a3f80b4c488e40ec906931acb7c7301f7a53ea354fb04912ebb5015f9bb39c97456e5c063f932a38fe3f695ce6c50b3948f9c1a911aa31cd2b662014ab0d2abee11a32d53f4c5454c41b0e60880c0499de3f6bb0d8bbad762aafd48796e98c119c2986232d46094b14e3cd30d7ea56300cd8eb47121b61675b09dc361a27e76efb804a621b4c0f360dd8c44052f5083ab874e3b7225c9557c0a2a0a89d68ed3f4ae9f5e2a4f0ed5579014813bf8be8f554146632a804fd612b734e35ebe10fde5d5f00df08e291ff249daf482d53bd46abf0e00edf86ee6fa7063803b82bba77e70fc28704898217c8546f0dd9c770bb4d6d6e759b23a1ca576c9ca8e864f043bea49de4977b9524d3ae553c16f42fcea294a9fb54bb0386bb7ea76ce3f09d8850d6943c50fb11f7681d1cc686bb767774ed2a63c6230220c74c0ddc36a377519a9d39ce4831004a3e1a2a89fb6d4cfcfd661dd84fc678d0f5091e0df8e2a88d51d46213b18c6ece438dfaa8e34a81d8f360ea32ae0a88d5519a722e21328b8fde5d69b831c01a51c28ef51c7079cbb15adc16ac0fcd2d2b610e778b0e777e7839dddf414eea40873b81401aedab0518f86e6251e0d5829b9960b3b5415058409bdd38544d3b53025e87e7ee7569479e6ff940cfce45876476945de39762034fc23e759dc781074067414346786e70364538ce6cdd0d07191dfb6131c7500e4803960d19144dafc65a013fcdda053aa4aa216b389a7b7935a413934bb4b9b0e2ac3c5df800a56525c4fd7e4c669e2ea352e68f24b82e11ed0004fdd526981a33f358488f04576f15706f28b83500aed2dfa8d009fe23b0991635661afaffc84fd02508333c7e790457092a333c69c3f40ac06891ad4afcae12a31c39b1dcfae44fc278a928c8d5546ce8ebb42269a970d0430b39ecac0ebe829e8c777f04ece281d0bc72033f0ad53b13f46bb14433468d198cbc8691ac96f067311f9a76ece68691e1cf0d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v88 : Both (80,88) :=
  ⟨replayCase 9 1309 0xc90a55b0a2a38ee9159636128ed3259ab564fd129e40cab6249bef137edabe12b571dcc0c2c65af52d6577dd6b85a8309c76b5c222d145aa82adecafea0b0d054157b25c6ce931f26ce2fc3f652948f20385e9ae2ba111c2543d22b5f8e43a467bcde9a6e735cf69b9dac5afc69cf89e2f3ac4d09e6f75c87da7e43d614dd6fe933292c3665b79607f0e4109afdfc39cc4fef874e5544f66b1253571ec04dcf84a392b90000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v90 : Both (80,90) :=
  ⟨replayCase 8 1535 0x219254a9c26dbbf6d8e8c912ff551c6b586a98d88f4098c792c7aa69c80ebf3826c4c5041f240ea2826d8a69f1591f87c3038f754c601df3c0ca715934d3182489831af2ae668227a8e04e81f72277a1fb477500c8718096ac954763d5a45b69d8a8354d851452a0d18fdb15b6373bfebd305519a5fbd80227116abd2ba309c57a304db25194631c4a912dbc64abdbc02e5b78db20268ee2b20b8ae2f6f049ebf3f32bb36f0a46c548b6a0074889b236cb3c60dce6db223b69907f46b30412c70000 (by decide +kernel),
   replayCase 8 1858 0x1328d0a5da76b5aab7689c80ef51fe09d4ee87346cb3f3bfd6c802341c4f5ce7642270828f04bb9a2d53b9c20b02ce88bb538616774128e84fcb210b1544014a478d3ec5d6f93f3a21f947e7e3e8c7e8088b6ecbe2e43b1acb3b948b6a8b204a56a792233051407d1627e031c3753d2225f30e529124c1bb7ee48b520b5305e1bad3921fbe407eb776a63d40c02a769dcc24c14289b0226005e9dc01a867f742e1bc922520ab4985819cab3b0683b52e9c6a3b54782e8743aca5c651ea0a359dc151eec807f67b9fe2ef9c2056edfbb0c7a7390ae3d6d051a204444aca5222120eed0bc14f05bd1050000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v96 : Both (80,96) :=
  ⟨replayCase 6 110 0xbc7ae5faddbf7b8e563210f137e0000 (by decide +kernel),
   replayCase 4 32 0x7e722e3d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v98 : Both (80,98) :=
  ⟨replayCase 9 1922 0x38f88ceb69eb5194705d49fd08f057e7259c45176f1acab314bb899f80eb54fb5c5e363b25cfd9f99ad403349d5914505f0515b56d5b662b75ad655a1cd5a14cce872d13bb0b6ec7d27a81cea5d414ae1364e5ade52a69c88d0533bc1d223f6871ca51d5d512828294cb4890518fe70310e7fe4e7a45d6a9b6abbf0ec076caf439d211fdb977a41dc5cb0bbf127fdc62a51d38c262da4c55d10dbb5bfdb66e6dbe88e366d52b6dd6846cdf380ff14e23828ca2f109b363965965cb8891cc766b57e72e0b44b9156adb652f11564d8f3fd6873323ac6368b95972e590672febecbd11630ddf86f20474253e83fa4f902590000 (by decide +kernel),
   replayCase 8 2123 0x71f167219a802188e8e3a55f8469134839d0f295d5c2724bf6137ed0f295d5daf94ad48a95a3f7e046b16205b98eb4852a37eac893abbd0e4ac9dba3bf68780adf8a2c258c32a82a76e44a42734eeb6896328a89cc07a88566a64fc6b03bf650dea7318b83aa17066b8a4168ff17fd5d1480ca51d39bd125d1f81debf40694c92e6f45e856d4ea016cc2cedc8adcedaa9705dce4fc0d20758ba1ec0d4a5ace6b7e776a4f053c8905954ee9d82955553d4afd6a7a88e37513ec57e809a90b8ff64cc93398048c58d59f96b9bd9371e0e2d81aa2fcb3b2b8990c451e90c2ca3387e6cf45d8cb16ab9927e0d48398ea0313c0f871480c92689c044b3871870705c4cee013058b806878f550000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v100 : Both (80,100) :=
  ⟨replayCase 7 273 0x21901907b5be7b79ebb223cf7607b413f2df82fb5bed0de9dcc4031858af5dc7be5a0000 (by decide +kernel),
   replayCase 5 70 0x3cb7e7b13b3c7a3eb10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v102 : Both (80,102) :=
  ⟨replayCase 7 692 0x4199aa86b8e3241913614e5b1b29dcd5d8a5e03012932d5ae3e6fcb8d91972db9727136c90f9bc6b11b51b398e4e611a8b66a2622d571264ac0f58324cb4e720c49b266b738b049b6572711c6a11b6fb93adc46f163670000 (by decide +kernel),
   replayCase 7 706 0xe57e467e221ddea467e59d9bf880d6cdc4510559c889599b043f09f8d9e0ab0859e0a558ca420838c421c3980b94ebe6315a6a7045cd50a258d915dace50b093440505930d330d672e5444cef5c7a0cd283c289c88c826080000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v104 : Both (80,104) :=
  ⟨replayCase 8 5069 0x4332af138f97b3066689c8e01db68ac983efb50e3f1de085d9ad1783d3dd531b605fb8f5864cf3779b97f06c899d1565fa91056ae479f7d0713fa575abe13b25fc6ab50413130f9b2b08aef30f34f2f5232679e6b1563654781b6c316d6a65f2b54514f3171a8edb63f89f13e3fc7ebe3fa2f3a63575da75e90659af990627cd9482ecd2726769a4c8d9e3e79ba3657df4eb7de0ecc99220d51e081eb639cb6fd4f0c1dfc7ec9381758463930d7fbcdc65cd4bd3d4f1a36726ac59d1cfc365fbb1dfa6ad5dd6a1d6865e47f67e60d1d24fc33473aec15cdc4758b2cd6acebbbf3f5a7d77e03ea075f9c06c41c7e6ecd4cd53c291e776775b4718cfcf6ecb3a3b63e5c1835c551830439f67e7c5eff5fe02f134fd63f853983d09cdd6dbc760ec55dee56cace53b596a1cd8a72c9a0958818ac62b2e306aab3a7aab3a7dc7bf7771362d1ddcb03e7faadfb030e038d7a60d8d6b192f89d9ec580d2101b6c67ef67bf2ee788dfab1ed3fb6f9b87c4fb50660cbb3054e17588f04413045639d3841966f465918204c013c0ccc990b63042f4f4119c6bd318d74d33d8b30394cd00afafebf0c0394a52ff7f1b3261a80a433e561cdd4272f7dfd9a680f37412915604c67cff796312d21ecfa2b12fc2f3a5017a369b12d09453143abcddf09c11e6e673d19fba63a61fa94b6dd30ac1e90e98bdd5474c27b4dbebf19e744ed3609813ddf507787eabed3fc21d7d576d9333f56158e49e9854d583f199caf81b75d9d1dfd79399bb4fe814f2ba795f24e55553c7fa399a179bb4bbaa539ba2b07cf7817587ba99d38572b67bdf5c0595bf74c55d5b6ccd23ab9b998a3314f45c5247f45c02289fd578d5534a4fd82389e8b02afc982ad910d58b2e990000 (by decide +kernel),
   replayCase 8 1955 0x11730e8bbb6e6afabccd53a66aaaa3e8b6a07486fc498a8e07c58d50b2639903e03a1e0103e2c3352639de07e833f68737609a0d011c1a0d0380987a3ac5d3e9d6306ac6edf58d5f57c6698a7e9fa630e561080474bc2f8ee9fa32d3798419ee0969bcc3f62e70a7e06fd0281df4a7dd711f505a6931a5e701d2119ec669c8e060cb3036b5a87a3b4bd3f58e974e4473223d4da833d837bd343afc84c27465683d8c32b62f471ba81a8366c81dad6154dcc520d4d7507f0d93d5ea0932808441a28ebec982a7347374889c07b1603ef46a97ba89b9a4a97729c8efd6a5fa7d837f020670ce09f372b73fc97c5927c0395e40cd3030000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v108 : Both (80,108) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group16 : Group batch16 := by
  unfold batch16
  apply consGroup c80v82
  apply consGroup c80v84
  apply consGroup c80v88
  apply consGroup c80v90
  apply consGroup c80v96
  apply consGroup c80v98
  apply consGroup c80v100
  apply consGroup c80v102
  apply consGroup c80v104
  apply consGroup c80v108
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v112 : Both (80,112) :=
  ⟨replayCase 7 185 0xfcaf8d882c3d2a880b74c32ccaac8b43ef961f76c14b010000 (by decide +kernel),
   replayCase 7 282 0x1f96c3e2d0e2c936029ae987dde879a1c6c3754d804705161f160df3e130faa25b618a20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v114 : Both (80,114) :=
  ⟨replayCase 8 1698 0x186cab4272d1aa033b65eb338f921976cb9350997456257a5c15432caf474e2559ead098b65a388e6119eed8f9227126d400a7cba039f711628a71538805a5a86e61736a785444e38cbb73de166a1467959f7c85f6e7db8c9480aab13f0fe5da613c7792d372c80be48fdec53f6362729ca45a563b2a5ef7d7e2ac79a8825872e13f7b36043913b4ffb11b3eb24379204658c77c3b266d09b9cbbb17d93388f9eb1fde2ab6e928fdb179e84fd8c2beab73b9d4f31792092b0f24b2e5f86cfa0d4b52e48fcb7d6632797bc5e98f2413cbc7f179e3b0000 (by decide +kernel),
   replayCase 8 926 0x3c90b12074e531c062a5d433002667a5c041c8f239dd9dc9dfbb0e3f8fc520220c577cdda9202a52c45e03483f10c9efc2e34c883b98e79b88751da7cdcedfbedc2b9c10ed83274ab9b8f1d3051314ba647a6c20a70d2ff197c80c29c369c17f38a6ee569334d627b9c742e77259013c102902400000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v118 : Both (80,118) :=
  ⟨replayCase 7 1443 0x11851ba7993e44a3b2277f9b150adbd0090c8f8b178d9dff2739c4c64cf2d3e7e8295ea05216cbbfebeeb2fce6ef97db4dd827b9eeeaf2aa7901004278199d6a3e701a6e7d6285187ec9713628931c4c41ccefd5542b3eaa65464c76e75e1e6e716d0264a512d7e131e4046fbe40a7b0178edb1cf6cb0ecd8199658cad4ebf32ccf7449d8cac3ffb26c518c922c93be1954cf70a78e0efd99a4ce1b1b25df70672d782cabdd16cef19e22c7e0b958ee52466566900000 (by decide +kernel),
   replayCase 6 414 0x1312cfd3ffdf19b9f905907df789dc81677cebf8e1451d5ee8e3cb91c0f476515a417e8f5f88876ecb290c7a70e5818a528296520000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v120 : Both (80,120) :=
  ⟨replayCase 9 873 0x3fbf90c9608ca7820acc92c972aaa86d9dd8720cdea9324b9dd8d57653d2d24e8efcaf24dc76caac00ab77f71fe3f633c678bd548e5cc8250222ef762db2d31054d345bdb7b738130493972986271618e63ee8a9816a5c764ffe8c7f977c879d14e54a250525292e02ceb382130000 (by decide +kernel),
   replayCase 7 473 0x5a60723c6151e9fb54d276a509eb62c045aa27973df76aa31f1094a49222ee910d54952d944466494e40b55cc13bd5e84e3a1fb6ec206c5280b8e00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v124 : Both (80,124) :=
  ⟨replayCase 3 35 0x6fc1fcf670000 (by decide +kernel),
   replayCase 2 11 0x1d30000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v126 : Both (80,126) :=
  ⟨replayCase 8 2120 0x419893c6b45b1fe4025feb1478581720a2cb1e49b4b1c105b320cef875860421f020f1611806623c76fd0b064fb85862aa7ddfb39fc2bbb0b5a5179bce2580b42f0c6281f13ac09dde618e217d5cf8506d9d62efc98c5194a6208cb0cd0b8018866459d2a8254184ef5f85595992099970878f477aaf51c4f4e721966ce582bf3b5b505bb13f0cb05041070bb0898c0a458e705ea391691b87ad295959d017b4609ded2deb6483bd58e5dbf3b930fc4f704fe04981c613d889d078a0c7193097dd8a6b0cc04e5578403023ad209c871928715514010770727bdc8148dc17a722cc11e640c256358d6df1d91c3242ac75bde97a84f5e800554e528bc16b36530e1651360c29e02242db0000 (by decide +kernel),
   replayCase 8 1835 0x2d031b59c66723f762ccf01231464077e6cd0f42e693422421efcfc0f7e63f9046b937e64c1f62eb649996e3f9307ad839587341919b205c84fcef17a342e9cedf12c86fce969da0ba14dbe500f1a9b75742aaf380fc92e10641afc9950231968546bd63023c82915560a8d09c26428e685306e69932103c108df95e4cdf93b4693268ca60517e5785af3401065e68c1b342365a68c41b0b265ce28812b6323bf685fe84fc0360c389fb7e6a653ec5c34d54889dfd228208689c8ad69641cf83af4bf4c883c00ea14481d2036b7e6726b7e465760f48a85b373414a329e68df93e0d905fa380000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v128 : Both (80,128) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v130 : Both (80,130) :=
  ⟨replayCase 7 450 0x1b41551d8f75e5b82dd54c6fc33ba899cefc5108a42160a74fa1fd62097c57b9ccf6f012ae65190f7bbc17b167cc082b22645f5eb22445e710000 (by decide +kernel),
   replayCase 8 913 0x340932acb08bb2252a6e74b69abdc5289e3f204fc55bdf65cc22291e00919290f01787785b6b2aaa8a9959c1f95ee03c45f9bdd1ed8cc268b52047f2cfb17623feb11f10b53f10478875d1545b5785250923dee7e4d3f2dddb51ad8578aa7c37e5b7ee1bf2da1e3c3c19fae91df8f7b80f130000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v136 : Both (80,136) :=
  ⟨replayCase 10 2969 0xb323bd572a3fc1166a5690b43b9bcd79a3fbe6672fdd0ea1b821f4db51d0fd3f6fb1f9b3a0c7926f34ac68da421f500e0661dfe1cad2b1aaa89de6f80b9f808ef37b8fdc6e7a8242be6fd211a551de6ea4bdcde12551befd83d57627096406ef3482fc87e47631abeda8afad74ab6ba0afd66dfbb19bc61625bb09bc25ebb463078a3f7631a4107ffb6873386e0adc7adb6690b4fa1cfb7a04e73a21c6265111ae4e5387fc43e8394241d0ee269c4ccdab3397e738ffa1e897e61e1ba1fc59d3fd0f8fccbd37aaebf091b20cab21743e5d6c6573a1e4cb94e6d58cae476bbc146c906bfbe238eecd28c777d4c1990312e22e233407a1e568ffa1cafcc630a27c37195384e8ec7ec78532649ea6220674794a78b3b1ba1ff2c954c0dccd7837c1f184ef7f58b4dcf46f1629c27a04d85ba7f18743f439b857cee695bb0f2eb16c7a7f5e0145c55fb13484fd97656b31ddf7eec6999e31d0fde189b14bb1e0ac191b3703f514ad2b2388ee90ef369a2deee9f2b90000 (by decide +kernel),
   replayCase 9 1783 0xcab40faec14eb4b39bccb69a5ba91672572b2d2b47f669c96569da76c9723caca39955aafb523f2201d8d898d05bcc8802ad7a0fca3375146a591d3f78a0b9cef338f01e1232fedea8e41d34673d3e6e54b3aa83b1600a990d39e9f7ebcdbed2b46a0afdedeb34e7522241bcda0656eb1b4df2574fde201ac27ec193b7a0cd0595abee9fb3b83277bd4fdd63d3fd3f769a999aaf9a9d9cde6d426eb1ce6e3d0655b524ccb69f465082584fd89a4159cde6bcc581d9b346343c0666d0eaf63626323423c7105fff3e9fc13d8d20c83ea295a3f45b9d0f0181c7e67e6a0867e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v144 : Both (80,144) :=
  ⟨replayCase 8 169 0xfcabb5849fbca3bff45eaed2c2feb0b3723ad23e350000 (by decide +kernel),
   replayCase 4 78 0x1676fd03911f957e4e470000 (by decide +kernel)⟩

theorem group17 : Group batch17 := by
  unfold batch17
  apply consGroup c80v112
  apply consGroup c80v114
  apply consGroup c80v118
  apply consGroup c80v120
  apply consGroup c80v124
  apply consGroup c80v126
  apply consGroup c80v128
  apply consGroup c80v130
  apply consGroup c80v136
  apply consGroup c80v144
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v152 : Both (80,152) :=
  ⟨replayCase 8 3573 0xd8d5021f812fc013914d22c151db74d30416c233c942e0f0dd8b7e57424a40954c434aba1ed4ca576c88b9cfdaf51eec66e15840943523f47b20bf5ce8f5fb3fdc1b17a7e0b9feeaa2c78351c153b538424b7e42b22a245563dd51de9efa6bd49e830241b9cf1341b6320b76ff0a46c626caa4efec8b6f2de220a4192b2b563250f90188a19f87637cbbac3902c69b090f2948a89c4c34f4bd817e11942279cb50eb0c8b73800b9c9fb0072183bd5b169da5ef50245bf0fdd57d86c7525c7b8522d6d38b0a4a5e28bf09e97d43ac3b179830a7f2df02f672d2e14fe5bd0ff9d245a7acc4c00d5d983cf35b30f0d8ea436332bccba0252fd0fdea61f9fb2b1114f30f5eb0c0d5c80c771f5dd545bb9055efa0c1d4922a1e29d828d77f5dd3d75ee15cebb71ea1e77600adbcbb75a0d13dd6a3e4e1baccbc123b6e3743d2eaf15a7c36f37c76e6e0cc080229dc908555e2b66fc48ba735875dfb7b13069c1e604ff5dd3de5bf2ebf48bd49b32ebc2bd0feb4c0a9fccd7f9e640623d7b84b587bf74f135c009f853d69902c6bd513ec562c692692656eb1eabcc1c3122f43e6ae18c0afd841fb135abebbcbbdbdd99b3798260df60605b83e5dccda8e45914c40000 (by decide +kernel),
   replayCase 10 4986 0x37e917aeffcc668f9b138293f4b6a8fe8eedb9a0a9abd576059bb3773a45d388553981fb86e394d5b35b0cf328aa9f8454eec2665765bccd3e4ab6135e5ba03cd8492f28e4bf36522653fd0f28c5a5568d9476309b2af2b87925f0daa9ec626d3c8d28fcfd22c6aeddaad3576da82ee160c54cfc632b38568fdc6973ac251e7846c84d0fcd78d7c3b5b7d0e8751edd2957c6b20dc178893ccadaabb7af5fa3b69ed4a0db4e6d8ab3775d37eec68f6c5ced42b48d8c789a1fb65b69ed564b47c9248f75b1382d9bd5180416e74e06fc293b54f0681e9fb0adae0d631f5cedc118dfad567fb54adc11aa31c8a643c4df951a2271cec3473b0df1aaba7245ec67e5668698524f36f97c6d5b6f94a4c4a5053791dac2763f4fdc7954d31628954d3863ab37302b707c6bf1434f1456e0fd07f3b8e5fa1605927e50c26c4c0491626d5a7f2dab925fac089b162ecdb1947f0482fd7aacecd7766276a9178b5b3e4097d51f58ceda6aedd9a1b53b2962f629e35b18f0700d3576f63270bc5de5915e34c534625d289d3beff370dff83ee5d7144777895035705ad09505cf3314bf0dd8b6b06b5705f8da0de47b59e2574f0d73fe36dd53652dd57980a558a7775eed64ecc6f920ceb62137eec6906c5da96bcb6f1a6bbb2a0d33721266b17ff6776dd3df8a0834cc99bac4722ab739ab549bf76313f58a7057e802725920ba8fc8e84dfb4b6499c1391558069a534d3cb54fca350536e5791ee7584a4ecfda8f709fbe028ce95048aeae7d29a129d55a7dd4773f143d6b3fbf50a64d09b573ee7dd5b4f636d07c8ad1b25a6fcada9956d54155f45ea37573ffc36ea91fad52af116a916a4c9ef56b623f3c5aa4e0bf1ad980000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v154 : Both (80,154) :=
  ⟨replayCase 8 1379 0x369b97eb523db41bb7e1de87ed1c22ea4e82f919c741414d68d5d486d8a5452b6fc406cdbbd0fa5f138dc280828313284509263f1f43dc7b94510ac03bb57fb3c7eed51ee13251bf263dd877850947eec13888c82f82d362716193674931f9777eaace9eaab94ed4b6d95bd03caba3bcc5e79cadeb1ef08e023d67d2cbbb50cfce55eba4fbcaeae3a720635f015e8bc461aabd62a562c88b00dd812c276e535937edcc2bf15643b12c233cdd70000 (by decide +kernel),
   replayCase 11 1710 0x13727d2cee6813f0dfb6d076a46edfbe6df2e5803681a58194f138942a20afc544916990abd43f5a3f7d60c44d6fdefb2ec41bdf6c1a0befb2e9fb54ade842ffe12427ed49b848534fab6a9c6c56c45c7c2189bb97d0589c4aeda968b72217e8ff9b08a6daf86a3aa3ed97b1d4d0e0910eec5e1ad0eb7b1fc50a1da41ceb0d471a3a6b73a1dce30c9305bd3a3a85bf8d687d1cd01a70282804282e4982acee4c9316d0f263b16ecfb1d6469ab03521cb260ccfc514985bd17a2071326e2a0eaff84d8482d8bb8efc3d8654726155d403fffe18e42e750000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v158 : Both (80,158) :=
  ⟨replayCase 7 432 0x90db738531858918fc5e63e6e6754df9d39bd58d4ecafc477a8c3570f5ea57023f1449d89158965f9b77f71834083d54fc37ee87b4a30000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v160 : Both (80,160) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v85 : Both (81,85) :=
  ⟨replayCase 8 1114 0x1003929b2cc240925b2d7f93e5f7de6be9ceedc9cfa53929d10a184096f81eb23d372f873acca72dcb5b9ae5f2cef285f0940a73735b0c126c3900c6cd45188a18b314eef3a10730d1b0cb4c0bab92f0e81c38a3413158a1fd8c358019dca33df438050c389e4c4500c45c3d2a8a623dd42d413130620a184ae0408602b83458de8c243015c1a507d78e66c0000 (by decide +kernel),
   replayCase 10 8748 0x443006508fb51126fa48d9d482f52103555836496a0858d0e6cd99d4957a8a09e131c3be467740d24f1e60cb638c9e11e6f560ff84ef57c1e927837951e34798d14a731a0cd75d47d05f4ceda7b87389542103d94ba5a9e12100121acf19397a5a4fb286f269b2893f9c60ff416e84bdba06e1dd89caa99285bae4eca4cc1ae1e684f8113c7c9e09851301602d3b504bc6ee5bcd055b4288ecdf02dd9f7fedf2716b6321988a85590f09a9148fbe1184d2798269c90d257419b16ccc0eb570f309f68de6814a433684d0550487e358f41dda0428de82c5a180557fad1d8741ff3831307937433611521b3b7b5fe112d077ab0dc2b86b53f11a92d2c207e0a9eae87e6d4c24f9b3f05ff910013fa4ce20922694649e560623a93f234f72b8737a93dea8c12c97c1f16f5c7ccaf3e138024011c5324042f2143ce647044a43791903c9354a9c19d7fa6486f2320156ffcd0819363a524dbd35fc9a0390d538c8f1d92e0a6a88b26554e26ff74d8209c005f838740c846294024e5eca794cc6aab29f0e114eca0b9e6e8e09342096354225cf2a089a76b8a3fc7c99a3355382613252aa5707040f3993ae2aa26ca9368e9fce7fb72dffc03655dd55f00f6b7d696a006bce07dd3c039297294b0c1c87218d290e4320eaf4fb43d96e84e315b982a6a3441253567bcadee0edb65127c609c32181984721aa49878c4789149870b907002430237611d6567121a9a9f7a7f588fccdd69a76ebd9cdea3aced60adee6f364325baff5f15b29e98b23bd567a512ccd58d4ddcaef5f134c7e98ff7ad3a7d8e95427abd5987001ea648a5254674b3e8b279e182b6244bb724a4122273638252b0c21cb30da7a36fa8c3594725b48aad65041cf45e843a434f12052b28aee2a567aca49565164cf652ca7934e2e6b864bf3b88ea698cf78cb38ab85df799fdea1bd3cce2943f8445afabed04af6f1868f0897a6f79e67ccea678533acbdc4d92acb452768b473b0d3b18e232d507328fb87c0cf35b4d99ce23d058c9a8434a2c4134439c53628d1361da6b91a78e6bbfe4219a1b4d7f236841399a39c071073e88210083164b61806bcff62287f5c3b8a3b0a81694688d34a1ef391d89f48f29c3bb6b1a66da848a3ed519b682de70505be5aaaecd8cb7aaa11d4079379948010147da8f9c9a8629d1b61f5da13d1b77813ba72d4276376355fa93f9bebb6f1eb37c9ef2133bff371cc569c1d94d8903bfdc13bda70c27548f9eac9d94073e0307adb3108a373ae0f1c6704832580519b260fb2c000ea9265859f04c0c4a2870f039e8d282a54f46f99f9f3ea44f6253b21083154b96357a6afd7d4972f5fe57b437535ff53e15f5260f3e273e6e2c304139a8e8642a61f411cfcca6b4dcca69d8f92f994e6a90e61fcca7997d04b67003cbaa601f3c675a166211707f99c52bcb73c74d310c69f49748446812d929d9280d284f09f99df53264714309b14d4c57a430ce7c8fe18d746bc03ed56fb09358d009a4d30a93f35324cc9882d3c0f88da25947820000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v89 : Both (81,89) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v91 : Both (81,91) :=
  ⟨replayCase 8 1808 0x44318d023ad78562936e4d1cee19b7408eb6e15890e2d90091295fd2134e7f893cdbaaad6891d862a41c48ec31ddbcc443862d506f25220aa443f06cd372fadceb06287cf071ba3dcbaa3339e2952d378a4716fc7983c503e26e221e479e379019a8e27873bc5b693dc9f2f75ee76e719a6ab6269b2de33d9c8deab3b0b647ed3d9efeab743b1f4c841e0579fa9b15686cefd7d9db9c71b812e27c6ec55316f37d0e2627ce7100560e76f06e60c0bc4f1d8260c7ccc4a9b19d51cf34714a26f900219e4a36e19355fe6f32fc66d8cab42e9b6225d2ccb208911e360867959b04d3120000 (by decide +kernel),
   replayCase 9 3343 0x20a078b264cebdf23f781e1c58ae7c99c64d27e784c9f60ee704519004594f29d349c3092f7d892f653126497bec497b46a62f360761450c744f6b7d498730e6b93c27128a9ddb1a3f68a190c5a673d6e71dd703a9bf1be372041c04e829e830e7eba4f15fb771baa907cf00a71d008a909a4c809780a92abda2c6169f25bc58271ad19dc2ffc811ed388eb1d658ff635f9f3a466a4c129464413a4370019f15d43e13060f634ed0fa774f1228c2d4059e0e4bcae30a4399fcd04edccc9e68f3a129611c2c109ca471ad8adde0d8e7611863948e98f88e7e1b1abec675bf5b0841bca7cfb63c347a7f7c98c1f3e5370926f1bcc66715f0990f7eacb12fcd534e0efcbc763c1f51d41092424a04ea584f9cbecb92b01e03d75f60ee373a75f0dd7a4268f4801d4ef79d5d26ab8f83c5bfaa83b12c175ff6bfcde9dc970c5841cf4079873b13b139d0f8cb01dcbc1f32082b04552de379e74a93ce992c4903bdb1ffca098ea4d9899f07835b83b0804c228631e6886304979824bd0ce8d275c620c1a1624a6090c48581c4192618117c75b8d55e9ed87b7ec43024d5eda9863a4f6d130000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v95 : Both (81,95) :=
  ⟨replayCase 6 224 0x60d36231e4b2b4d88c508c799210ee6298918a2d09d0631cf0c418e00000 (by decide +kernel),
   replayCase 8 1968 0x20e2539b541cdae4d8f2a811b179b1788753169f2c6373fdaf0cfe6873fde49984c07716dd2967458f184d8613dd4ddafbc918f14c39fec6b17919579db4c74653f317afe37964f3b0473446a92a1e68317291783c3495a235ff3e912d0e7ec241eab75ac7a2758f58d4e5c2ad9b6f5d4479d82967662688d52c629b194dff5798f313ac983f003cc086c647294f4fa4c63c78c3c1c84c63c5026c271ecd01602e58c7933e0461e29b7c2c5f8f14c5e66280dae8cb9629da005555e46357af21bc72c6af4a4a6df20f5b8c6b63cf6b43165074b53a9ca57931e468fc02b3a3c690179bab790c31a88c2b4b1a3d3edcfcde17674cf1a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v99 : Both (81,99) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v101 : Both (81,101) :=
  ⟨replayCase 8 1576 0x630881ebdd3da276e7449dd3813aa4ed03c965eefd4e7b917c6b5d33bb5a26f94b3c219307b60405a09ced0c9d847af54aee2fbf5596a2fde9672b2c9e47965c1932cb941d2c01a8f30272cfdeca7dedb2fe5ee2b7b13e61dc8fdc37dce2e96a1b25ed0bdc2368bc7fdc2b425165df2fa87050d906a507cd7976fb8de9708bc57ec6500927b90f5038656b0c509d915a7109d43c767ff899e073e814423cbe7be5f8f7ce48f85a2199dad145c5354b3be550431d797d28be76b6e8966d04d517942eb3cdc80000 (by decide +kernel),
   replayCase 7 1159 0x1d40163dafdefa09efa0905902188580d20442b487b5fb48ac8be61d7fb3969d6ba89bc9e0a9a161140497ea4d4f693e1f608c11616e9236d3c44d2005a22190caa908e2145548281ac39fc2a62f2fb105b4e9ba792fe3af30fbfe62131871a63293cdffbf37e761dd58d1274812bf86727f9e188ca01872b5156b871a2830789dbe8da43a4351346da35e7889f27a5e0c0000 (by decide +kernel)⟩

theorem group18 : Group batch18 := by
  unfold batch18
  apply consGroup c80v152
  apply consGroup c80v154
  apply consGroup c80v158
  apply consGroup c80v160
  apply consGroup c81v85
  apply consGroup c81v89
  apply consGroup c81v91
  apply consGroup c81v95
  apply consGroup c81v99
  apply consGroup c81v101
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v105 : Both (81,105) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v117 : Both (81,117) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v119 : Both (81,119) :=
  ⟨replayCase 7 482 0x18a6e818964cf9bb58f2607de23860c81c76d9fd3a71629165c9e503866edc33d2069f0688642c77786621f88b26d1e723dc983e0be36929b7a095e7b0000 (by decide +kernel),
   replayCase 9 1592 0x443267398de727a409d637d97670077a0bf5c17ea1da37a2d727af40f4f8e16b24f4dec50044054a6df3aaad4558479d95059e29402ab37d8d33da87a0aa8dc17c16eef19de9ce0340d834cf339ef88b159a671a7e4681ad87074d71a4cf33986399c06ff727b8acc31bb33df179801aa8fe67e741f9b049f3a5825fec370fe15bbd9e27d8617b2983c3abe02fa5bd045e4411f3c67599becb2c316c0fe6cb83707610581f61041fcda1b49e96efc970e0bcd9ada0ebd058333b10c01a4a34cf8708f723bd50200000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v123 : Both (81,123) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v127 : Both (81,127) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 638 0x1e818e46dfffb5357d0a4ce5dd22d48fa386171a29bffb5cf0ab208715f941104c69c8c752dfd1d7fc14708879c9a61a7d2f93fcd08023ea49a0faffba0d290c30cc5c3933c30843ef9ffd221260de220000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v129 : Both (81,129) :=
  ⟨replayCase 9 3303 0x7d1006cd75b4c7b92b8f7206b8863c613f25f0c19e43281e12633bf2b5bccafda69eea9ed3797d22286a1b8cd894679e9acf317793108c4733164c6d8e467d9cf4c6d2b743503d2cf28665e50fbfaf1c88cc87cbec4e6dd91dfdf9af8a5475acd5444a81b406c5bc537be86eea1948adefd9f8bc5760a18d9ad044b6094d82d82f616796e186aa7c67c451236cfdef6eb826cfb9125c52f589cd97943779fb85647bfdec6ed44e7bc4fba628667e3de1cb40fb0ca06e0360942b860143e48b42c4321989812864c143301b2cc5ff4119ba1f266a730fb75b26021950b139e897af41d68ada478ae8975ce79b79cdf5efc6339e4cde2db09b2d1503683a59ebc52737bb3f65de4309931ef46a95c395618a1899d7bf9c6c67b4382d233624c9b9790c508f71bda17a4b44f6a16ea1d4ec9008945c4a1aa163bcef7f317c9df274e6f6a930257e73c6fa61ebdd3139f79f4c6c6cf32bbeec6fe97867bbbe56d5e332df2b4b609e5e3d6e73f55ce6cd35eab364ce967accbe6527353ba8f5ef79ea9ef3f6f3bcf930c0b2e086542f14e8dffd3865a1f8b3bcfa8b6f5ebebd0000 (by decide +kernel),
   replayCase 8 2536 0x262692a83a35d7946c5ddb68cd30e76d8d0c5422e8d759394860b7aadf3026aa4698d9f30be8853b46c6a86a81b24b1eb753794c172d4b5d74c44fa377be27e4ce67e5460cd6a8042d5dc72d44f5425a6218ae53862ad30f13c070c0e1cd5f8607cf1688ce43d3a1e9dd1bb2ce8987391ba75370986c6f10edc4303793275b2dea5429d066698c070c75fdc2a2d8d867a59e26415877def5ff0a4de7ee3ff8779e7878ebf35603e214dd0b6dc4fb8eaac13ee6d945f7e88c078ebe4fb11939f7bfcfb9b76d9f45c01d35d8593399fc430c636a3e887b8e89af82f01bdd314bbda07e88b1ae85cc66daf72251f497076af0b9232991d6c4fe334812ee294adb2259d8605c13e05fe0099329a98bafe9ac5f567c09a4dd3c2244794d70f929a73da1fe1ff443a969ed342dbd78f0d137b553c72d4e50c0ea86a83d866180000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v133 : Both (81,133) :=
  ⟨replayCase 8 1031 0x218862c49aa469dc9351e469aa1869df76f76cf3b9b412c00932675308e18610ea84a356626db3b72a96190c7678609b59b06fb0a6ccda7beade4fc06ef789d0f7e8e237efa6006cebbec4e4660c608aff30eb94498944697f1aba9298c80f71f370c75e903166a3155df1ba81546b182f42e85e902eedef887888aafa41538ca10000 (by decide +kernel),
   replayCase 9 1116 0x861c466831fb4431363a6f76063c95be049289230f537c95f280161bac08c0c0113a6b751848d8ac236bf197ac34c342362b36f9b58ac699a76087e66df074ed5302f26fb59c43a4010f1edc1955d60268dba6e98d5e0193df6fabc68686ecd3413ccd34211ca89b4860a8362b10500281ac384d1a2604f7039ad4a6427ec9db161368c95216a5077b3b6820000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v135 : Both (81,135) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v153 : Both (81,153) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v157 : Both (81,157) :=
  ⟨replayCase 9 1462 0x2dd00c5b8076ca7414c329d84d8d3175ad157f9334c2cdb9515d53999e6c0a67adfe488a50f0ca054c99367b90a39990178c60335a250fa63931b4f1bb0411e87157e263263cbe4c698509933fd29e698866791b14d8ea97dbdea431e1f54d87db8154965f04330c5c031deed030f74c3eefe9bf6d641d3cf58f4ec331d9b78b738e3d31b1cfa7525f0431d131d89b97d3be59305b34f7d3a897de81d39b8bbc50c97e180955e3942007413d3a6d32a8a18daa043d43640000 (by decide +kernel),
   replayCase 8 794 0x2dd3a0352d955410a5693d1a296f0183148acce570433cf00cc403d668082b36ab302ad188518bca376d599885099a93b44edcb452114a067621c8e90033d6bd0453876e63d5848d840471e9d28e3491ab759159a71c01077dac95940ed184b14299e3d0000 (by decide +kernel)⟩

theorem group19 : Group batch19 := by
  unfold batch19
  apply consGroup c81v105
  apply consGroup c81v117
  apply consGroup c81v119
  apply consGroup c81v123
  apply consGroup c81v127
  apply consGroup c81v129
  apply consGroup c81v133
  apply consGroup c81v135
  apply consGroup c81v153
  apply consGroup c81v157
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v159 : Both (81,159) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 421 0x1fe7287ab3c392ea34f0e4c40416f70356ccf5223d091a863c035dfcefe242139ee1b4f791b01100569af8c07ff36fbf8f69e7af160000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v88 : Both (82,88) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v94 : Both (82,94) :=
  ⟨replayCase 8 362 0x3a21cf474013e8ee66729ecce5972ef40e88d1098eb5769eabfa7d31e69f866883993fc8352ff4337658f5ada40000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v98 : Both (82,98) :=
  ⟨replayCase 7 488 0x67ceda32f9f4f65551860c1af9453cec959be9e139e9ed4136e515a94589c9bd1130df3e9eb026159271feefebe8ea75af949b412e74439b66959b73000000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v100 : Both (82,100) :=
  ⟨replayCase 9 644 0x6c29747688d42ed3d3966c7cabc3c7e9bc9a37234dd98ac9445be6e6471a4af9ac2e362f4d70f1aa20a967fcbb994d947b6beb2fe054ed0999675169aa402e0a7ce46f35a87325982a0aa9234265550630000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v116 : Both (82,116) :=
  ⟨replayCase 9 1846 0xc10cb32633b669133237b964cd91b1bd42f68bf9f32840c2619c65f320b3c198707679548cf0cf2221f7144b8ca39910716c4a4ba0c8b0c6d6726b3af61d04fa72c9b94bc9c39726ae88b26ca964c78255dfbe44577ed3f7629e64cd3c89be27ab4e76d30b3fb9c2227668666d962a14d272c33c8a56524cecee92473563b326b2613ecca472a613facce164cc38fe7d27267b26118cd9218503ff389fa7c26395893b59deb0c6f8e60187eb038ee50bcc9a31db68f05f2293f10bd466f62db1852117c9cc8799a03966842e5bca28582cfa7db6c6e4c64f447260d3577f195b665b73dd1eaa0000 (by decide +kernel),
   replayCase 5 233 0x32a6e7b6a216874560b053493a412482aeda8553c04bbf0974a6693e700000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v122 : Both (82,122) :=
  ⟨replayCase 3 44 0xf1c33d11e760000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v126 : Both (82,126) :=
  ⟨replayCase 7 622 0x2ae9016fe37004581bf842dca9858508decf3646caaf550ee4a9d543eaacb5dcfbb5729062eb3995ffa5dfc17eedd5731961c4cb6cee4b7bf997e716c85563e6c4358b0033b337d5338d2f38b640000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v128 : Both (82,128) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v152 : Both (82,152) :=
  ⟨replayCase 7 1298 0x1b9140a277484bd8a1279b3d0316149b7b456614404e79065047f022d6659846012c850fd2966d0a4d4ca4a67265d65cf98739000c4f6a4f75c321e734b12f7df99b378f6787c19e6bf59a6738ba6ef689ca69885a212e9b79e9fcde71f067336a0e6673c95309c79bfd673dd21126332a0be5a8b7f50c0322f3096cc0625968be3f48fe7a41cb9c9247cd89773d9148bf3c053916db706093cb3c1850dc906c594410000 (by decide +kernel),
   replayCase 9 1065 0x122853febdb3de81722cb2e767a70b3497ffcb54d7c02f4da39c15fdf51cfffeb1effc3ca2695e30026769d607ef3080e7fa76cf242481e6469363d036c400c0005398ff332708532ace126d21e81a400c027028563ac14bef8907a52434960a471073729ddaf639c6b0ac0ee7a7b2c1161cf63f73cb1d013d9e3abcebfd38e7b931cf4a59b0000 (by decide +kernel)⟩

theorem group20 : Group batch20 := by
  unfold batch20
  apply consGroup c81v159
  apply consGroup c82v88
  apply consGroup c82v94
  apply consGroup c82v98
  apply consGroup c82v100
  apply consGroup c82v116
  apply consGroup c82v122
  apply consGroup c82v126
  apply consGroup c82v128
  apply consGroup c82v152
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v156 : Both (82,156) :=
  ⟨replayCase 6 139 0x6ccb6c94a10b9281c844d8592a6548a92e10000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c82v158 : Both (82,158) :=
  ⟨replayCase 8 285 0x1fa8c2dabf727470c8ba6529bae81826425312a9ed895535134f9289f4b3a749b6dfac9b0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v87 : Both (83,87) :=
  ⟨replayCase 8 432 0xf36cf483fda2f6a226b06cf94c49ba538f28633eba393a54803881e035cd299985e7a7d04f065fa4dd01089e18b0408b06e31d8222ae0000 (by decide +kernel),
   replayCase 9 804 0xf36cf4d3ef75ea2c84e8bad63af78c145abdfc09ed023a23a438c2bd261c257bae58291e7e3216f2250cf9bbd8e88c6213027a69f678e52b0403dcf03c00c18e6abe8bdb6e52c72f7a2464d37873a0c1d20faf722b1915160a177df29cf1c8ddbce8962780000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v93 : Both (83,93) :=
  ⟨replayCase 7 588 0x63cdb7bdf01523e5efa0748c78f909b06a484be5efefc9db07b06f79018e6e369179ee791af79cbb91c61f83c78faf84c857be6e84dbadda401e3a3e6c3bebc145d3fd86072c91922610000 (by decide +kernel),
   replayCase 9 854 0x18c43d357bfe31f60ffe2596c09811c48dec1aa2dd2fb26f9c5bdbbee175ef6a6dd2f1e4dd376ed6033d54f9db204b77bf80804bff3094e1bffc0ca4189bcb8fa81bfe33ee516fe6f2f753722945117448e89ec87c89be06ffa2e89016501b67b27bb57753012a1e7f5ea10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v97 : Both (83,97) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1621 0x1f5979d58dcfb072c5fbdb6bf7963e3cd3bb6dceddafed7ce8863802c1cb1e01e28f666acd1d96113a23800c7e28b07a2678d803e32629c34e9b007320f862b6e28c312f9f260f0c6399e3582f5c4cebf6743e217a81d459b6ce9d6a0a7462271a9c9d4f1cfee90a6188d3d44e6c7ba6a4f3ace743fc573a4e79632c69b3ae75fd7fdbc43085f80107d637bebfd557bae4f7590d47ba9d2f515e7afdee7f9e3d7e6f5fd6f862059fcd479a65cfe7cb12fcf1bba79a189d1e98d37e18cb06aa7b3a68d469eeee9efddfbe1d0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v99 : Both (83,99) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v115 : Both (83,115) :=
  ⟨replayCase 8 2163 0x11ed1d90b7364a029ca8f9e6d02fdc55335fd9f4ecf33cdc5b8bf67c79474fb3ec57d6b4f64296f736bb530202fb9679157fb61f67d760f6d5f7b8b5eda134f33cd0cf869c64aee5199401f108e30c84f8c51d909f7db4146c2a340218d85cd05cd18e7216fb280bc4860b128bdeb67027683ec274e199cef5f056865cbcc4e9c6e1debede7316b8d7f7163ccb9dc59cf21032e29e3aa6bf435c5bd7b1cf961b1cc49eb15757757596455de6dfd33de4d64895c5445d8351359171d3155d77f613a8f2bb06c703ff6deb1b9a0f6d55d9b78539b73470a764456e2d77717406f5a3406a2b42a64dac70def66c7804b03b022f58e80abbb0b432947a9a03515a1dcdd0cc66dcfb8e91c28c70a7186860000 (by decide +kernel),
   replayCase 7 1366 0xc041723e474c4c49779d04c364ba365ecbf0112dbf5bbc7c9bbf8c31cff25f712d3ed53abaf2d945569088bcf6c3c032f4bcf9ad741b155d42168822d902b958a42b142de72122a0ed2e332cf1bff99dd0a9d4c3cd15271d72bcdfe4fdc3ba374650df42e67bae1ed0a8be7dde5e3adffd6f4fb739a3275654d345409cb0a3b2e421226768ac130dac27480117d0085ed091ea185dc6fdb5bcafae881d5a2adcd1684084e101e1df285b40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v121 : Both (83,121) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 579 0x79d7809eb1c29ef5f07dfac157e8db1e812181923188504617d6be5d9e0fc0473308192268611fd35f37f89c5bc6052716998344d80e210f25e4c9218aab011bf683e8d4464c76e560000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v125 : Both (83,125) :=
  ⟨replayCase 8 2890 0x1f1ec27f8eb7c29bfdc29752f7a9750d32cb140dafdfe52cb79ab2f3dc951e36a4f2c81435efb41d7b148f2d05ef8f38832f19bff7dbdf09d33d23aeabe4a7a5d94078e8fb38bf48d156de3c316c1e91dfe79ec18f225de36f573583c6f60ae596f7f9b5fcdaf6a8f60df0e5f1b7409c028f236cc5d22a1b8df211e89e377b70fd6bd231b748f1bdc3d5ce37d5ce91a24d70e5d1e5d34e307a7a93d8e8d8db7a684c791e7e306da2a4def9ab8df2150d09b874edc66e71c76cd49f359a1265e5ba4def48bdb066eb07a46bfb87f407f796e08604b6332b0bba938a866549c5991946c67da96e61fd9fad3b8d2eb236cd70e6e34ddad23aedb84c78a710ed777f0dab8d887df1a3ef8accbd2c786c4dfc740a28f20e6e14a7689d81b74c9a4684d966ccace0cf48f9b57ef81a2462d3b3ccf3c28f6f7d13b1dc987746d32f579bbbe0df87dd787e5bfe506dc6dc69ba5bf3579a9eff287b6bf8bf4cd83fe040a1b7adef17834c9a6ed5c0000 (by decide +kernel),
   replayCase 9 1184 0x68027cd9379ab4bc10304c8b91e09c0272cddb26a3cdc5796e9478a6ef2c39757f03a9b8bfacf71756aca0f6ba4b5265c07ec1ddeef83e4bd90b566aae2d75c1fad6f38c8b98b882c96ad3cc8be97301e6fc0ec8297c791eac7aa55ee86a035d7ea8e3ae47fd67cc1c6ff753de7ff66fdd5c29bbc331ca3b298e3050371b23e991e4ec852edbac9d6817c8f938abee32fc8eb9d40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v127 : Both (83,127) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1466 0x1050cb594cc999430933651aacd529f39fefa5c96a9627418d6ce78e04be38ca77e866d3bbdca4861fb424308520fe1bb66acb57f5336e39b091f39ecb13c6b03968de7c0a4e16d9b5864118f2e38398499cc61745903c01f40becddf68f45e03e93e8b3fdd52d247ab54a6ac85579a1cd373e0d2733bb83893e421c125a830fc7450be93eea71d0793b7e1c267f1d1dac71c8cf9fb57573f6ae3831972b01f7f34ab49b9729b4469ac8f138326d35c0d55a6d35b58d5f60000 (by decide +kernel)⟩

theorem group21 : Group batch21 := by
  unfold batch21
  apply consGroup c82v156
  apply consGroup c82v158
  apply consGroup c83v87
  apply consGroup c83v93
  apply consGroup c83v97
  apply consGroup c83v99
  apply consGroup c83v115
  apply consGroup c83v121
  apply consGroup c83v125
  apply consGroup c83v127
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v151 : Both (83,151) :=
  ⟨replayCase 8 2152 0x7a7511b38fafbd9fb14124dcf8c7f28526e61f2057aaf5103eb51b1db1aadf3b24ba882a3d1cd95443862c530dd13371d19bd4dc0d63badbfd7aecb0146171a9efd0e50d63c73646e1f7e76db5c4bb0ab4f6a6b8dd250b9c9b46fb5ef62f931cbb5fe39ee52fa054ee53eecfd7a4d633e802731236b8addb4aefbf35da696a711f7adebb255dcba8a3d0da07a06f95b49bb58f0855ddf9b2632ffb61538abb5f1d79b5b31f1ca94f70a1b58d831f6c524d26c6814f64325176eeba483b1b6df3f7ea9fff2c74dc56e318ac41d237fd06b1cdd7bd7d36f9cba62f75ae1cdddcabe2c680b22c31ce3ced9379dac8a9fd3ccd93be288da6edc06382a6e9f3f56b11bf70b0c69bbe2f9549bb94c6180000 (by decide +kernel),
   replayCase 9 2335 0x19441f07eff2a72940822a03f9981ec94031097ca1fcf36cf56ab4bce43f0eead6c9cbd8864b1cbdb432f7942f380aab9681bd2d0125ef1fe63b6a04ae2318409f7cdfd05b17bf086880c9c3c9ca56d6dc1d0637de6819da45b173b992077d3e92381a6ab528c1066937b703fb36d991a62f85c45643b1f064b19f220d455ef765ef0fbe7709a7aab40221ef9f288493e608fb629ab888cbed249816fa514b2aeee92dd9ad7d04ab6d763c769b27297493c963201ef68d007b7c90a00ad206eda2df161a49aef8858832c7cfd06182b5c1ed1ed514e0e935d56ab55f5c586ab5bce51340bc7cec96dbf38e4efa1d4e08b2d6d4ef493f5f24315a218ad113f6072653391a1fad9f707cfdf7c93ef9fbe7a0f6ddf5040ab7631c5c52228cca72827f66228c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v155 : Both (83,155) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 1360 0xd9d6820ef93ecf83ab88f2ae9b9f77274226e8c4063833a4002349d55d3731344dc0741202ae74eba0cd7130c01f797469f2104208119e8464e42fdafd2763d579fb5cdd2702c352980d5590d3a806e8263788b9fccafee136573633479b26fd59319d73fb4ea6ee7f43eedea9a9dab2c343768515d075b57f37353310d89821191d343e7fa726f60836824603db7a777c898e1d57066088698356daa0f5c191cffaa03e0374f5c3a1bd0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c83v157 : Both (83,157) :=
  ⟨replayCase 8 855 0x7cd4c78debbb8af7adc0f4190bd53dcaee53ee80b05ebe3dd01375ba7af7b940f78e99d60ee43ef48da07dd01a64049c34068083eb07cb3843405a083aec4ddd7ba018d0054748b13753af0ddc835bad60f66ae645b127b218be5f5d32a59cf643e7cab713e59c77f2cb260000 (by decide +kernel),
   replayCase 8 913 0x1f3534c01e234030f7777b33b3ac3dff67b81701e990ed0bf65d1f0be8bd017fdf6ffaf58e8097f45fbfed95ff202ffdff7c610b9375b4034e1efc57fbb0f1e5ffa5800180de4b7a8bfef01f15be98f2fcbc643a5c8b707a162196e8bbfe0e0f7c5f217c7c0bacf80bfe4ed3b1b3afa85be2b0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v86 : Both (84,86) :=
  ⟨replayCase 8 385 0x1fc03cdc32c7db8485d0caedf9b9930dd65ba2c7180bae12c929029a22ad8aa2442d71972d9bc5266d76dcb852be057c30000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v88 : Both (84,88) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v90 : Both (84,90) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 3671 0x1571c1a3a4a9f04067ec8da94127bb940d91815666e05599c3922c924a46472258e4a0d391948cc88348d0697207d8b2659ac8c3b243b0a07dcb82a918c8d963cee44aacc8d06be89519e8f49d0292fa47b9af9639f2c710c965fa98d8cd2a0ac73e7247621800a4ac97241bd1f21a551c0c06346292a330b1b2324711a32ef783466dad20086db1a8a9881f370e1b4fd243a7f30de434645e2e3474ef4e1b463bca794ea2e5e26388a68ce48c8c97c0ff20b6c909c76d45a114f17deddb5152ab90d87a7eae2b8c7003466ace08100178ed9005a8d2ca66c3d1d2594cca2f1d779a1029720a49fad8a5d945d2d4b78d75d4310508cb3d5e4152f918da3ecc75124baf0df792e7057d9cf03bb7781c5f0e5ec93a2504ecf41585532f6494e5ec7003a5e8f7639ac0b9283b0352af359e431a4391059187d45eecea2f7625aa3661290d277fe2b2aff768a0d2ec3b376cf920690cdeece4848921f4174ba5a106448841c0075a251690e4d751638207264e12940f411945dc6fdde45d4c73acf3ef768dd2eef51af7f017920b9181033518efbda276682af2e180ef234149519c501869a3e845484f9075f723595db3f26c3403b2a3ce694919cf92ee74361a393e43147522646766b6fec70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v92 : Both (84,92) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v96 : Both (84,96) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v98 : Both (84,98) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v102 : Both (84,102) :=
  ⟨replayCase 9 3426 0xa664732eb84dbc460b025d1c107243c06b76310b3c5590c70b526102807764991b9b65c961ca1d64a567355eb0a9d09fed5b1d8c721b24aae9791e0355d6bb1d9f6b1cfd9ee8acfa940fc714dc6dde99f7fd7d4f14bd040e07e38ead2697fbb390640cfd90f18cda4a2aca90092530460296fe04d52a800f108721fadcd90f21dde86bcfa8fea379d4c621c47ea6310e23e43f6e3cfa8ce6364aa6cd8761bb73fc24803c7590de1c795498c5e39f5b927b8c461b0b72432e7d56d981126424e36a740d99cfaac5c6cd982c92c791b06e18b8d9be8d0e50ead201b8e80db3c439ae51db1aabf6cf886742133af10b6d914312aa6651aaa809edc7f52922597b683358ac7c90e5cbc30db6549542dbb3b621039f5b304e17861f2f32de5f6e770b606ddb6d9cc2080d2a9b979db26d571f2f065539ab7679d591044ccc0cd69c6dc12c91b784266fa1db960c6530ef10e013554f6aa980dc6c1236633b78f44a7d6bffdcd9acaf42bc79fbcd47a3c027ed7fd7fd0af147a3bd6d8b1bfdb20310e2679359b93baaf0403a84fa8c063b66c817af20330d7803335b1f3eb6764cdfc39e00c76cf9d76a75bbed9da90000 (by decide +kernel),
   replayCase 9 2523 0x1c38c4a0a8b628d782e7534a6d8f3ad686ed0b9e772c725e77cfdeec3008e48a15e436959cb314e5783dc6ef9d5cd670d012a2946f1d44e2722794486b1e6e75e23ade46c57b35c47654aec6511a47c1179393ab6726e7530ab325624936b410548691e1a103a8b21e31d0b985e4ce938a0c0a068d8448e00e43c878c54be9d1b2ee3153904308846f713606c091fe658356a4b030f139071880296435121043510a3a8c52a09fe7fef02496cb0806225eab24cf56738c214db1bc50651c2581e67378a49561a1094cf295fc26ac7c81159c0d636c5d160489637fa97ff07cc7382928e59be9713219270725c11a43907428c211b91c21e83bdd3ace4ecdf0cbda6328ef657483cf41bbbf905a876561354f38f6faf1f656f24ea530a1ae45f914fef7b2f63f00bb77f0c840baaa7f307908d5b4ffcbc6ad84625950000 (by decide +kernel)⟩

theorem group22 : Group batch22 := by
  unfold batch22
  apply consGroup c83v151
  apply consGroup c83v155
  apply consGroup c83v157
  apply consGroup c84v86
  apply consGroup c84v88
  apply consGroup c84v90
  apply consGroup c84v92
  apply consGroup c84v96
  apply consGroup c84v98
  apply consGroup c84v102
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v104 : Both (84,104) :=
  ⟨replayCase 9 2874 0x107cd65ccb57d084aab206759809dfd563bb13707206c44c105de4784172f5fefaaf6c79f5e96de83c73d87822cfb9ecfc74282881a83e7f8ed51bc1cf64cca3af875f7415695a4f7996b625fd4b0297a0899063bf5d9c7c6bb22976190649ec555675557db5db5b30bc14153b9169ce12926db2a31912afae38f32f417410e0aeabe1ba82ffec395fbc90df9521be8f5c87a7bd1e2564939183e670641c8397724d0f9681c711d9c188ad7242c458172093208aff0843c9e479655cdae24d94d300f7a598a2c42a5f5b3f26d51149353f04b00a2e3bece24c0096ba8b4ac5cc0202aaae2de08ea49d4af3782cc7ee971c2ac135f85543c130f17fc91728de1154bfbc59db3be3b89ceb4f77f49beef1520302e22983a092b8fd864a77c84f29d4aeeb93dbdb6c2927b0f2ff949d7fc90f97a3b7bcfb1dc7724fe450dc11a73b045b6a401fe913ddd57798f057a782ebf415ebcfa8f6685ad1a9bad02869353410d25bda91e80e30000 (by decide +kernel),
   replayCase 9 1587 0x15255779515503a8b9076d46f08373199ca33425190678bb1fd8b2dd216da8c81ab6103d1e3e5e07220c04b01e009b1908ce152c983a7e7ed2ed311d59b722ca719b304aaa0b76f86e908cdce54025c513a423378ecc2e2a8a5c5d7c4145dce12fbc048368f00da42bc83d059575fde50089451405a7e82574d70dd81056ac5a5c374ec170921e7f624493d04ab47439a7c4e78e47c58e7979c8bb0f9790bc23b04ed2b2611702008aabeaf457d0516083a21bb222135ede868a3286b6d6a4847c3238d0e34920000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v108 : Both (84,108) :=
  ⟨replayCase 9 957 0xb9991abb0c3f6de430b2a81e0c0cd16caa008d9caac9154994b4d32357043bb34300ecd5b13008365de59e27607d421ebffefcec2ef24ee628e92f1c6f848f59a41a29ed4f77ff24a35576eecc81991f89d9a299f1c0d9a2b05ab639e2a1640c9b9c550b2065936bfeb72411b355bc652341023d483ac550000 (by decide +kernel),
   replayCase 7 321 0xb8524baad51987040a43492d343770390ecd53e90589c9abf316eca69a8199daa1825514e673ab150000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v112 : Both (84,112) :=
  ⟨replayCase 5 93 0x38684b6cc3a5ce52f20a27b0000 (by decide +kernel),
   replayCase 2 10 0xa70000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v114 : Both (84,114) :=
  ⟨replayCase 9 2966 0x3c9074ae155913c80120ee102fecc03741cf44b7608cdc2058570b3ea44e381615dfd74108bc2a4751650020ba8b66a20bfb9d3c225162a772d53de03f71863acb542477d5deee17368441d4be62f01ca562459692bfdbefc71cb30d81803d8db23bc8ea1a3040e97cba37448b736880186894c9848b72f6b4f53a584b2b4c17049a4f7d47c4e3730df9f7ac97fca975c6ebef7fbdd409fef76c2d9c0daed9c4a32204c42015f17dc3ec4673dd6040c09475aa3c4ebba0fe6152eeb2c908933d87042103d8655dcd8e6474a8464ea072c846300c641a412ae06e7bcd79b5bd82aa99aa9b8281b6784aaa232db24d82136ca8db36777dbd6e06d996f2e456848933f97eaf6af037b1bc279add364a2e240e10e10d82032db6ce22b82dc864def1a40da81e1eef7339948913c560aca71a5e7dccb5f66df5bf8107051a43271acc2a6f3600e5bffbebe16f20126f69abe9ed99c7946e49c0c92aa75556225c8cc57e916c0daf80700c6c4170c36d89cae5fc30a50000 (by decide +kernel),
   replayCase 9 1697 0x1e48004e33bb4897de6fcd21cf617691e32376953b95c4ea97bc9c1119a2e49730d384025ce01066f5ce1051b1d15f174ad8d604dc30f62c649d86ba56c424a594b721ec5a43b0edd9571d30e4795600474904202805a3a95fca798c96628b836ec8a4b12492f51097bee2d1e25eaac8629194f5bdfc91b21889158a92464bb8844941c00942c172ad1b3b53a481409d4de0a3496eeb2260181128f7546c4eb37649be098074d5d0ca562e618982f692dfee1fadc897cb16aaf429cae94c5daac51367adce0e75bd12372f0a042040dcae5fc30a50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v120 : Both (84,120) :=
  ⟨replayCase 10 3738 0x183985cbc91207264982cfbedcebb2085d8264a4cb63c83a5f0467ddc7db2b9bedcdb2dc702842643f55fe55fff7e43302a8512f2193155452c982903d6f5462a741ef08e078492c118221b65426b2b032489031080f45657ab88116220fb8d24ae1072d6e088e3ea7ea6ebcc163bb8e92759b46449d243a4d2ca57052f9f5f06e8f0d1c887868e44759e0fa8ceea3b1c0f0910e95ab81870907338881ea71f0cfd7c43ee6560775654d90fc86f9d4dd4dd89d4db8364a9b07712fb83c13234b7b456c73adb1d9e1c0c19dc01f8a40940f6cb71f733db9d3bd4e71d082a8a1a684a9288f33641025889207d7dd4fd4cf9654c4ac034882c2ea6c51c50f4804a4cb63f5afff6608cfbe1b01b11246f31078492310daa1aa7c24226cf1a3b4ac486c49d200058e894a753a4ebc364fee7b09d783063e1c34e91800362249211c7888003082948f1c8c4121d2b5611092913047ca66c822093a9c61d3840e9ce19910e7b13656c712b03618356091ab0040c1b0c940fe7deae21b730491a950838677045e4348443542230aa81083e627cf8b3e2c4844300d62c022076bac7434e130a1be4333ec26123cb49112024f9f167c59b7007b68a4db883024748ceb5fc02df2ea7fcbec73e10e60d99fdb36388774908e60000 (by decide +kernel),
   replayCase 9 2601 0x33135d958a13a9f3e93694e11c987d9811f3c08f1d5447ea66264488c0c434b51ded3b0314ce10a4319e721a51d420f7354fb014c407483a8051f89870a461453348b749a36e9531770596ecab55165381b54131654e1818ce384061ac35d4e34ba74e31e0d38e072e4e47a0a6ff1cdf43ea01282eaec25e8f124d5bd1c0e5c8e8e961a35f0b2a7b2b0dd4667467494747b2b0860f9d7ba0321c6ea9a9bfbdbc5cc0e8b9c921c20c7b2b6552e01a0c522474d307b17657a85afcbac910d98a4709a72b24c50437b53539e4363a9b21b1d4d3211e9a1bd4e3492d39a8c8719fa74e31d19324b874a720c34337b1e433678bae2362b10607b996607221f348d81918dae754d4deeb158e72240fc867483420aa049d6672519ca9f5fbd26679909ca993c9d4dfe6932437a9febe0a47169c99067f9049be5f979067686a3d509411da1bd52460000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v124 : Both (84,124) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v126 : Both (84,126) :=
  ⟨replayCase 8 467 0x2abda438aa2b64e9d42dd766a2549cdd97c428689b9b7a77a74abae52bcd842e8f5fa99778bb26018690c0f1739aee33e206cc66c1d64bb66b6470000 (by decide +kernel),
   replayCase 8 297 0xaae38c544a4da97d542c570386c37a74e55d7295e592d8428c30378b98e0b20a7592e638540000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v128 : Both (84,128) :=
  ⟨replayCase 8 745 0x3320a113908a1a286d081b0a1a55f50a03b1571c5c83a6a405e8da35cc00288241cae4b46fb8f644e12973ab10dc450d9b0ac3ae7d72129f02da5a5d1f94a0e56099d798633d9546b4c10d1d6f7963a34028d91cf45c03b1ae3de0ffa70000 (by decide +kernel),
   replayCase 7 384 0x285732a473562bbb3a83e216eef05e472e6ddb0d5db545c83964700b590da10900b082390c7f387636c55db09c7780620000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v136 : Both (84,136) :=
  ⟨replayCase 10 2532 0x3a0694342bea1a773616de16713243483c83798c62942e4d0d090a25cc9529d4218382a0a112379728d609aa61ddb09a1669498839a172422165faf61b072cba80f20a5c8367f001838183a860982cc0df1c0c601b00c103e1a7802a57042193578100c5320348989ddf8b241838767866839178130b8684df6cb6aff735ed8ccb96ecf2417332e1e5d799bff558fc66c2eae738d7d2415d5921ed4332abaadf26d84f347ff7fd3f32b1241985e336c6093282e2774c26e188fd59268bf7bfa23efb6374fdefdd3bb696bed16959f15e62ecf2e5f046c5ea34720f0f20a62b65441208f1502f02afaac1de6d7eb788b011d63f93581b3c56c77bb67b7bc330852091176fb9fff468ccbdcf1abe0ce7323dcdead13e0c4af30fb5caef88ec0783ef513095ee1e9c1dfd0ea10f0c71a8c77f77dfc35be260a4f18ea7e180000 (by decide +kernel),
   replayCase 9 1049 0x538af3047d570d86dbd86ebe80239ca72081cea4d42ad9849709832491ce4e268fb30272b904d394a9012410e8e482a855842ee367b558296fc2f555e8ab1294af23954287866b0f19a25ee32063d9e1d7d330c95f6571a5afa94a5798c3e4199837f7090c0708c22bdcbdee841af71d714df005ebe05ee90d590c0bee91afeab848280000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v144 : Both (84,144) :=
  ⟨replayCase 10 2311 0x20e2a375c2f14cb74e61ea4986e9c368d90240987e61ecda932e08b9d5bcabe2fc9f4d63ae36996a8f95a63a4e9aba7295a405d020a65940912713cccb30ccbc9dc6c471bb1bb130c5e658bcc3f5dec843702bd712c11ba36fc36393febbbd1e3c9849a4ddd6fe52898efc31d5cbfd23d7839960f29c0f0151530dcf7bff14bfc16651fc9b92e16e87925c7d77f5de02a5261b9ef640b1d0718f5c1d514bf537c15f3a849360f316c74d9aed6cbb5568bb33daa5faf3e0bd4346a974d4bbe31a932c1ee0fe7c63a9ce3e127a2f7f753dd3ea7ea67c5ed2757fbcb5bb49ba9ab006296e4898ae9c6ee2d95d3d27abdd4f0deb47ceb6eb63bbb02c48a3a7be3c6c62ba767fdb783ae9a9929c5f810202ee4b39c62a478aee9828d5300b8ef6fb6ce00000 (by decide +kernel),
   replayCase 9 2282 0x10b9ddc34784c7082435dcfd063807a9470d189dc890dd4bd837a23f3d472ad7d613d013136137d23da49ee7399c7a073982d9662a7e8324fd9fec6e7fd4794f41de7d463ba6286c0f3fc7425058ba91a9082985f65796dc02a8aa05ce22f1e434548ca82bc941c0ddc3752fcc1600bf22adc90d778cdee370794c906c1b2d1e10793f3fdf9ba7f5c4c3d4ce1d9dd5edd47837a9a6486d50786f53dedbd3de0d67bd37c3a98e7c2cc7572e3d354ff56e5969dbba0b39dd36a3e5c7d574fe1cdb1a4a9fa4a675fa9be0af9d42d1063b0a1005faf3e0bd42384357e5dd058af39a974d8ea7ea68680e3249c49670b1e6769f3a9c6475083f0d2f693abfde5adda4da18e76e6575a4f57ba9cf81da911a15d386b530e2f00a44d4bd837a23f0000 (by decide +kernel)⟩

theorem group23 : Group batch23 := by
  unfold batch23
  apply consGroup c84v104
  apply consGroup c84v108
  apply consGroup c84v112
  apply consGroup c84v114
  apply consGroup c84v120
  apply consGroup c84v124
  apply consGroup c84v126
  apply consGroup c84v128
  apply consGroup c84v136
  apply consGroup c84v144
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v150 : Both (84,150) :=
  ⟨replayCase 10 1210 0xbd6ddcce857c84be28af824cdf87d5f03199f04b2abe2a66fbf1673c0d689d370736f5b6aa3a146c99db6936f8e9b1906a36932924c8c66646f5bc26db384e6e55e4350d884ca98059ef70cf805b37b6dd984cda5c0381acf98ea5e54742c354311b1bd36ea435eca86c6e333e1bc7d523dd53f8e6cb58751b1383b62b2d61deb7fecaa199e85218f2368486a83eef3d1d14db2d985e3b0000 (by decide +kernel),
   replayCase 10 787 0x17adbb99d0af8d4252f2b41742ab6ef68f8d1e9b99551b4a792528069aa351379a6f225a6bb6f21f20bbf905444089c833b99255e4344effa8a1a1cc2f63a3d699c11d0b0d31d41434c750420b578df1abe148bd0f42fe5c40844d0a1a276a5f00de50000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v152 : Both (84,152) :=
  ⟨replayCase 8 1699 0x1c68298818699502b3da155fe66fe5a40ab22ded57f4097cbb0d621be3b0826d9dd0c4ab029b6c7cee81255baf30b9a29210a6da2b5b23e2c0ab48009290c3a976caf6c8a18148b202aadb3917e851aa15d81efe015fd096a4da3dc855b191d6d939ed5fb726ddfca287206b647d631563953ab74bf152b200540b16ce056a589018535b1b2a073bf80ea456d481cdbd280bbb17e1b54166acc251d0a3a158bbdaae8f1012b084f76c6c21782fbd429ec0c030a105dfd49820836ad2db232443529b646db228d235296a62666226d9b7a77a556db0000 (by decide +kernel),
   replayCase 8 995 0x2a1b09cef4ebd005605988e8ee4296e13d86bc03546a060d8ab662024d256041b679061c8a8b7bd96ee7c8b7812dd238b545286a5dcf6003ecb224db351cb92a56620d1d356aa50916cc475c83061e01830f995eb0049a8e8d7b6c66f7ed4f20d1f90ed50f4d243afb7bf7e1a492300696c54c23e4439b0aa2b710a450000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v154 : Both (84,154) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v156 : Both (84,156) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v91 : Both (85,91) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 8332 0x1a5e856ee3e42b3f1e6bddcf116b92ee25eeeaeb5e213e583df6978f83c6bd677da5e7cda3dafc43bb98cb73b195837d2fd5658cad0cbd83ec31ca3f2613c62bb9a9aa4b9f21db31aaabc5606bc7d67b13c01e4b569ad36d9e24832c3593850d64ea4979620826a76cf7cca9d352d53b2d27944d726c8651bda6c1f4de4797a0c15ea54efe3c5e0dff2b3ed3506c966fdef7920c29116317705dac55cc4354c14c9531423defdeebd8958bef34013bb7c666486477da3eb7fd6a6dee4ed9d9e1f198f953b43c676cd7798cb7978748689a64e533709f25d69bc713f73e1bc130aad391090aa447ffd3e35edce845784d58563732be3421b80f61f567ceb0aa0b79787683c64b0b25d0b7b16c193e935bcf9c5e6711e7fa996855d9c6fd7d8defffba4d826a4e6ae6829b94f95895154d2d1282a30e68444e82a98dca7412b2654d05b4d4141b98340e21de75f1a7b5a92ac25f5fb097bf9c3bed69431a4de65cdd347e9ac896ff77379fa6b40d2508db03586b106dbb7ce9aad85c0f4158615ecae3e08f97d6f61af67646e1cfb7db273e69e364eb0cbd6b8d39abf27f3af6464b35f55ee91579fb1a1b9a8eb95cdcfa8c6bdd1207190ff1dfeb9ad495b977f92fe47f92ae1acfff283242fc0a9bcfc76e7bc4971d46bf4359a7679bc9fd7054fd24b47a2b637043744f504de327e4a7aa0e2aa8e2aa9e2eb8934b87615f60e84c27c4a4c6e44f04c28947f77afd5cf345be8435075c429c857fc757774fd3e7a71e68324bc3956fb632aba143eeceecc9eefe28b916a741e8420fdfeef048f425672f0eb334dcb9ddd3f4f9a9ffb04f4e621d0583340af2f10f7ff1a1f196328463421b81f07f714deafecf1afb42bb3d82a1440f3463389e8bb2fa2f81bfe43b22dbf31634e06f3a6df93195ecc6ead71dcd93fe90c418cf42684acff21bcf828716ace5ee073634e071c1897d8f069fb05703cbd684878307b1ef38eaf8566efc08d8243d8f26cfdfc485b421d1649785fb425e9fb1bed1e83bcf7dafd160c6c1aaf63c666bcf3883196a95266c3c7c402316143a9a7ef68e24c6989345d4b0649322b9c3e12ac1abf9f338f962d0d865f4f5faeb7bedbcf8cb73be5cdcebebf2e679be26aaf57ea4fc63f02cebae749cfcbcfd5360f2634c49519f195b4c693e1b1a1378f126ee504b8e9fc1e7a7381f07dfadc53d4c33709d373e543c0d88301062b8d312634c698931a42b4ee44f17ab89340e9ebb21bb389345e0fbb3a0eebe0fa7742712f757eb5d5fc6fb777db127e42ed5940971154f74f8192fd6e471643663e11e4dc69e4d4cf8902bbc1423e10f04273b7741dd7c686baeb7e3b0683782710423105d7fc85683084be0ddc55c50638afafe0b58ace36ce27e7480856db35bf1d59e5f5fc8757ed33cb20b2d7d3c9a3bb37277260cf3895290ea6a91e4286f06e16156f060adb69a0f71560000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v95 : Both (85,95) :=
  ⟨replayCase 9 850 0x186f01bc3d0372e79cef353217839d690c25351f2e4b6796c7c8de66783e40264421ed6e442535bc9b1eaef26c7935703c8168b5da12fb61ce8c9b659e64bf9a3bdef84c8fc7fe6c7dad7f7a5a2f64ff6bb2c47cb22f02ce67f0229623902a0f717b265b7d795adc305d40000 (by decide +kernel),
   replayCase 9 2861 0xf0eb8a3a4ea7050e9a91c73cce49a94d661050685e35470d485af42c1296e32a723482507cf248b53f6f9ddf98d024f25ad020914e8441071a8b0dd8e343820dca69768670aaf25fee45493483b29fc071f6d2929d982264d98629d25fda6b2baa45e9a5d25e7f5fd4cbcb842227641610c612980ebaae6357eedf44ce5c65e524794b18249794a07b83cf8aa9df4c368c376793ed5a12bfb5a6120a002c36aaf7d9702a7c9622aea5f6a040ab9109463efc840104fe99b677feaae1628d64d0ac26705d7a450b0ff80a6712aa279258f8dbb46a59cfe700026a2ff75d8ba2e522ce08820e8ca3f192e8d0285f0ea825918586a01842685501fbf00844dcbe329f7a00592e82411439e9da3d7a3e33539dc8a3afc8cbf91944700a80252b7da835ca3bda59d888a740a28344de71028084f9b3a3497e574e91fbaeaa030b82f452202f42026e446a8c85e675d1a0545ddd0b42fb984559db90008852353b4f9098d742122c40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v97 : Both (85,97) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v99 : Both (85,99) :=
  ⟨replayCase 9 4853 0x860c7799123783e67594342a637977f79a78c9ebe8098cf075d40ac33ef65627c6dfd9067dfd3a5bd83ac7f375dfc6cb67aeb2f0aefe9f1b385ade7d2de54d45d702fa5878db5ab12f2d636efb6fee36c33c522f0a8b1b1eb1ded1e811cc1aab8b7abe62eb9c91d69b5f301f8962a25bba17f7fd6f6bfbed3e8d6f15df53add69d123ceee4fa079339ef2d0b6ec50ac98f33fa8be36fc3de67f79c9354e4c31d778785e4fcff8daa1cffd0275038db3b541896b63735fc87ffe06d010a341f40199a2aa01ca6bd29f5131cad7979271b2fff623976919987cb579617a027de7b517a02df6c95dfa1e0fbafa03a058d4580ad6f24e2dcd9d13867d9995ae2479cf70abbf9ab1aeebd01b25e87be399a279b2e7c4eeaeaa2f755e67e519539268ae491f40cbabeaa71fece4babaac41eeffb319b8dcf70abcb2ef78d95f0773933a8a14cf8130ca95a323f04e7aeb5b27e20b32c8d5a44764eb0b0734ed90590b219f76ed9eafbefb5c3dbdad19a4591ab5adf1daec4758724d93dcba02fb9ccc62ddcea6b927114fb43b1aa90a9f75527dbbf9d856fb926a95bc38b535e60631b5402cf785a151b51e9c6ec42ae651f47a97c058973b309c2a8f516cf59e93cd214eb05ab060cb5daf32ff0cc6ea0f2842b556facf1eef1cc6b6251e48cb4e241dbdbb41703c5b8954c450a53c4865b12c298c5b88ec3293ef8efc7feccf77eddee70f16f7dbafb73b92bddf7d77547bd89b8fed4397d4639af7998e6be78fedac735b164986316b1319aa036482b702b5a7a1a8ae499f6e640a0fcc70acc504b5a681378d8ef23781371a3d1f8da36dcbd231afb1db34bbc92b3c3c1f7c9b0000 (by decide +kernel),
   replayCase 10 2691 0x20e61adcf902aa168529502d9b28a812812de2dd92c0a5d5bb7376949f615cf8a5e4316155b73e56f418b1b4b555c1ab7810f02f19e36def82efc567dc4f96b314e978a153ae6daca157886a9bdae7ce65c6d02ba12e9548fb85aeef80604216f6d65d7d8db85bb22fac0b85b11c797d73dc0a5dde7c65532c50a45a2bed3a6fcc74de6277410f3da7cafed18125b67cf17d7f1181799a04be7b2e73abe8d1c0ab24ddd37e4d9d39455c6de72e33c97ce58da7553f49e5096ab256700ce9775c2b5073c40b287f74817b9b1b633c6c14e0b8dad3ab02e6d4fd19596bfbb90f1b6da2775eb24b9adc7652d3ebfd90bc51bcc7f69e329b0f4e4ecb0ef163679dd71d04b3cdb91f98d84fc1393e92606eddcec1373e05608ea3777f063761a725a779da143794e798cb9ce151e5b0cb0ee3c9f8d473c399e1b389c57de058da5cce302ce6f20d2e8b1b0e7e3ef6ce7913e640000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v105 : Both (85,105) :=
  ⟨replayCase 9 4257 0x550f8b279e138b8b3e83c7ee56bb20b15c53b4374863cab74b926b620b244f2b30e62f96a24c6f655de54cb4ed3629ba53da9cb5ed498f84dc58a4bca9c254583f6d0b924f4c4545520f363898d7df11d89d6863da899ff376bf887f51724d8a1e51b12c615ba49eb41ddec2c5d8244b9cb8462f173ad6c39cb4ddc5b458640f986575b6c003855287e134ce4d66e1126c78e151e2fe22fc449366a79d7e785804fd80bd6a47369300735d6b9bdf3e01af84cec75a14c122e2a761498afc13763fb2d898553a420dc58a70e2cf90098a8bdd11e30a681b4bb9cbebc30e289a7b8572d2ff2b51f4be05629be15ffe214c58576a404cb64391c42a9d4a94709805aff69e95c542587e656256ced0a71e1c61f3f8fb1e87612cbfdda52a07131e4fb612a250acabc700633b7d4796a14320b7498ced4dcf954b8262a8930a77424a066773f3142b0a5a7a922f524555c0557319d62bc4b7e3745c8814bd16c4fb0a062a25bcbf169e1547d454ae43102a2df5fa8775b89414baf97c13ed2ec6ec66d20a155200805f3ad48aa6aec7c7eadd9bfcc2804a7b6017fa84aba8b262a5c1c575477f781320d00983eafbf0a712a57b53fadade02e45c804488c7d6dda0fad98555408e421d5bbb0a2799404c2a2dd241e2e3e213936b14e6da9efa8aebed666bdd4a92fa8ff08d6870ef157e11524abee2f6a7eefc47a668edce851eff1c1e871dddf2a0d61dc825fe5ac50e553816fb54800000 (by decide +kernel),
   replayCase 9 4608 0x281a5e82a0b53d7257fcacaa4f94b65fa086aa5e46b9b58ddd4bfad5673247f01abc84b9f584e4934bd6353560bfd4d3f0d3b904a8a92cf6d133d524d3558d8b2359d633f2dd05735acfb80e969b2dd67d5eafb9158aeaf9287cf9d9bfad73ea6483471c979c13b914934a0ffb4ed431bf7fb9bcef9c17d73a56418caf0aa9f076d7dc8bf2e66422fb5973e41855634948320af51cec37356c8359d3956ff65fad12cf4bfc8ae132466af906159c57a048be70a72d1d06c538d30bb5e77c1a3b30d4e8d7a5bd5141f09d66c5198b9462836bd2dcf23a0eb127abe83262ea0c9f1311a9e07542f51d38c2ef8ad60bfff2399133eaa385670ac6fbdd6273929f840c8bdc4f6a50445f39f397ef7dd66b0bf3c4d7ad7fbbf27b049faa69f18c9f31e4f609287669aaced86e8740f190fda2be0e8354cc506c2f41b541135773c54dc7f41cfd58506300ba01c26aded9fdac131e11370e7d4c48534bb96978aee7299614e07bebaf3c264e218ad5a24849710e4f15dd4fa02e4093f5330ba98244bc289b5f19536b2a7a9e3341cb6e2e5b8e21a0da8542bd2d3fb1abe25e6b22ee5749770ab0bfec48c34d7a5a83b97ea86310b53fd1156d1188781ce872b7b504e5259189e9f1acb2503a150273bdab2ff3e2ced79f80b0a3a854ff839a9fb0be17b900c42250e2526f690a4df782b0221a5c04ab24c42ffefd1c55e804de4fa6ef17288913f61522018850758e2253e23e6e4fda84b8c2769a5baca08e28e2386847cea0c43b922cdd0ae323e6e978f9b8436a33825a8c90eb3499d63bb22d9c560000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v113 : Both (85,113) :=
  ⟨replayCase 8 2459 0x1ca2e366006a694018384cd99c4a1b1f1b3f4a6bf1b1b8d940a23e9636811e32422a4e404056378cc79358aa65b7c9b24ecb45429cb77c2612bc42dfcdbbdb449572d133bed002259ae61451295cec9b16c6ea3e49d27024e7da685270016600c6c1183c4ae03f8d7f36c6e2ed3769bcc06939893a6ca6f8fe14c6487dd5c9b030993aff30e2570ef2641cb8c202304b17c061c9b365f2be5a18612df0a6a3118a69c0c17c069535fa2f6d037857bc2e1d87bb43d681de11bb960d3631fbe726816c3b936ff203b517c04fb65f266f33e78ca4af193e64cbe012f2ddb5c9e5a5d43096e410c584ec730a2894039066ac9b3ee760779fbfc85326e6baed12d995c16a56530d64fbe4d93813eb8d9abc343e0b7982c3700c8366b503c5669ab23fe73bd9309a899878ac0fbb40abe9a6ad84896000000 (by decide +kernel),
   replayCase 8 1375 0x18072cc2b854fdb9ca92d292d3ef691f795fcf921ffad7fd4dc0e4f3cf078c4b23d595cf539cb55245cea768b29940c70982816145368693135441cf56ae83b42c67444b34196366981dce3d5aa05e080b95daf635a189a8a4bac4ba13af14a562d957bdc26af66e39ca0a55ae86d13fc657de5c1470144269f0025da4b9e54698281a6a0c5128d730743713624e262ca6d490d0bc758f90111c1dff59a94c22ff6b10b277436f7f1373060f0000 (by decide +kernel)⟩

theorem group24 : Group batch24 := by
  unfold batch24
  apply consGroup c84v150
  apply consGroup c84v152
  apply consGroup c84v154
  apply consGroup c84v156
  apply consGroup c85v91
  apply consGroup c85v95
  apply consGroup c85v97
  apply consGroup c85v99
  apply consGroup c85v105
  apply consGroup c85v113
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v117 : Both (85,117) :=
  ⟨replayCase 8 4764 0x2cd408599878132758dbcecd99c07ba4b3bbf0c42e15d9bac7fc4fcb464c46ebef2b0834842841ac684c926f337073c58ce09365d960c185c2b3bfb53437b522f56b1d85eef0c96f3d14683d63364bec316224e59e42f33ad7c13637522419600479f5c053be16e890a9e432c2e2e490933d27283268592332ed2950af0b24d4be094d7b75352b2ec1edd629e819a8cc312aca60c0415602197d883b8ef5c9605655e49f451a5323c5fce52acab85796bccabf084be65c9f5c662f137a1f93728cd51bf07701b8c5335497b6bb6a094df6c1fae2e7d099f3e04e2c9609769b86253cd147e768dea8f807b92eec2bb22e37ec8954204cd32c96af28ca69fedfc13452fcc6b80264d7789afbeec30496e5f3556bd4214de3ce0e92f83a4bd6ae490a7e02df5c6faa86c477dc3bae6a4f11b248aca00b396725000a5304a1cb4b81e7ec8e7837a2be4f93b517a2aaed4517027afcbfe6ecb22d8985128e79e87a5dc5173dfd27f4b817feb4f179ec4e3fdc138bb80eec455e104aa66780ee8613c549b9b79af5e8716bf1022fa5fca98abfe131527afc223c04aab9882a5cc45c4e33291005c9c92b824becdcca4472de47dd845f8a3679714523157c2f001383904989089d564c112f43c0809a1048bb8a9c088ba2a5e49708271fcb79367b9ee659ee94cd04d33125f432cb82ecf2d9304b2685922b315b744090f2787815513cdf09e70f4f31bac8102249c488164498420f32a7e360f8d90c980694038de5f21a320f1f3264119b461771917d3e28de6cdce8be7785326333801117112b14d9b473dede4aa41025564c09ef0ae37005d985e540000 (by decide +kernel),
   replayCase 11 4070 0x2569706f54fe9d582c1308ab2ac5ff7946690111647e92b475872d3558ac8ac53226d233aa089833d7c98b470b7e10822d5270735e8abda25976be4c26aeb5156b3cb5fb233c97ea125952933ecdfc0d86a6fe0670d4df9ef0934e138291cae9920a459ae0eddd22f1522fc1c58faec7077077e7decbeab1281ee1b5633e4cf8970d14c8deec120d4f79c1c9bc816f73c4f8cf12c01df19b4b08c0463233cb2988604b804b233094cd421a842e89fda690b5b9f8df9f1129c9708020d397d8e62acb9233441485766cfbc028718ceeebb5a9877b3087102216ade86581521a6ef93172456d3e1e92e3e76062fa6da223e12cf15c6567353cd40bb315c95dd4fee2cd8f2db922be3d714dcea9f2d528ae6ce5ab2064f24a773dc193ffb63590d7fb4fff604fdaee49739dc97ee6e0e5b96a3ff91bfc68d58a652ce4ba66baee72581cdb9a173c2c5222b1812d1f97c2848e0a8841537145ac82bb5aa46896708658852fd26512c6072d72d53045ad8e1afd50b12a25cdfbca320684604a64f03eda319913dee618e0e278f719f198098cda6809905954c982acda2ab040ab0141b049a5a3236d2b2203224bd13f325c94c09cf9a9fc0d8272afc4b02c53f4812dbd2f86b983c7b99d3b6f13c358cf80600824e1bad15c340690b1848b391996112e890e10476416e38896541afe04dddceb2a60013b192d38c7c6962af0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v119 : Both (85,119) :=
  ⟨replayCase 1 9 0x10a0000 (by decide +kernel),
   replayCase 8 3168 0x39114f9682a2382ea8f57f0842b8fc482dad95544162d6b4a1473a82ee9aade758b20d58cbf93f25c5a154dd3f2ff0390d18cdc6a8d7a4a5f63dacc6251d0751f997f865dafb1f12af1b42988d98a4aa3a239e4764e1030703fa9bce3065f3dddd3429762153fd255367dca132563cb41a0210bd623a30d822a6cfb3fe15cef0a9feb15d83542697d807b597e79558a0e555eff8691a4ad6c2b30af7754615a45c705af43c22b14b9686697e7e8455f2e5306a58c8cc39e17ac2113aaf7fd827806ff944825dd22f73f82c56e5759c89645cf97d09f05f0b201c16547804852314fcbf49429149a0190981a182a2d8b151950bd24bacaca481952a6090a5f9b659f86d433f4d33f83259a2d8b94c862500a25d8f0a11988b4aabc58373c32fdff8306dc9a2c6633473ccab3f9b6245f69f3e083cf32fc23174eb3fe2e4cc68422922d063062e0031942a889a781f9e60d7747082cc9390366065e791aca1aa8a94da761392bd7b90a6e845cc5aa31ac6855436b4d3b042b7ede630dac68554c3a8cbc35b597f20751828eda10000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v123 : Both (85,123) :=
  ⟨replayCase 7 441 0xc668a3b8fe24bc9588db5d419796992a88cca3249bc6cb790b26f0a9dda27bccb3d9057133bd1ea3e494fa8b98fa81ca2fb329b227c2970000 (by decide +kernel),
   replayCase 9 1332 0x51841e10bf3cf3c80a6dbde7ce7930ae1f3e74073cae6ba9750f75088853e81f5dbef109bb2efa0e7c37f33418cbdd5777537251b92c5d47d6293ee2d26bd06239e62e67c70260582fd9d82ea2ee2a1728e8339f92f1c1d6b28309df6146c142dce30124c562c763ec5ce50aececa27cdcf0b0a9cf814f35cae0d6ba0ce2c2c7e4b92ceb0209c976d4e11e169445ad5259cbae6b50656214bec72f9617367862834eda83175c80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v125 : Both (85,125) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1407 0x3402aff533e8d21cb4f323af2e7d21533caaf12116c2eb795a5aff97ffa8e47589181c2be90b4db7ffdd3af74ebef3450ff487abdf7dd365f39e24f969f38fe14bbba0bfae4df553c96870a9a7f498cbe072c2ba72a6a097e3fe9ca3bec6b2ff075522ee9964f5af3e17be5649f693e471d92f54723edfa08f00c453c0eb5383bf916a7de5fcf03e9be07d372b838980861039550bd2c462877dc3c0965862829669f249d2a200c2eeea7617bbd77a3c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v133 : Both (85,133) :=
  ⟨replayCase 9 5021 0x6c93df24bccb5bad4364acb99c954d3c839699265298b354517cd5c30c2f18a8149ef873b22c1b43e5a364d6493daa62104bd93b0dafc60f261229c924e38e4cc902f08f6442a3c6de39517fcf6b844f055071fbe5a2a3fdd29b7aec465f37a27c965b5f8736f15fa65516a25385726f10876d3c232a49a127f704fb1fe994c21f08ede6f47e9ef1a09bbfd8a83775b9502db626c98085bd1c38df12f0e77bd46f7a1bde88489b1478f155ff3daef86dbdf8f4ca4d8baaf9f324d9f1edba8f3bd6c9999f26c51f301769637ed2eb07f87ebb5bab60c9892cd0f362f8de6c0abee68fedcbc93587c5de644faa2c35866215753bf980e14c7b8bb4d0a85318de7bc9b9366c9eeff5de36134b8afc993db1c83f3fa44e4a09bf7cf988dee2dbc967dc499bba4c31753bc3fe77c13c94dae9b17758aa58e7394736f8be5b24af941995ea9dc6de86e3caa4d2c9321f39cb665fd0ebe7cda0dbb2583ae127583f326f41251c05fa7b7a3e6493aa9b8db8d2de0297e6a5e6a9abc4bce728fc7a48531c39c214045539f796a626fc69e29538732399878c4e029ef23fb998d880f01c4b7c67bab7f78af16636bcd50714c9b3db13dae26662c173527f4af6699c8fb5fba33ce48e095e4889369cc528f85f5c5be734dbe5bf12abb1f99e14f9544d943aef90593b6825993b872adc6ec4d8c67c947b219e7393b5e4cbcd90acebc56c5532a319aed0ca95755dc2adb9d5716144fe7a4c5c436245aae2cb21ca5aafd93578849bd1c711dbc15fedd015fec5596b15672722c52c5d7de8983157ef713cfd85bfbfe478aa84653a13302fe340e2a6309c2b8e19c289e3e0ab6271531fb0a9e548aa8126fafb892df5b5dc5595b09e6a12640000 (by decide +kernel),
   replayCase 9 6301 0x26970266bb3f41bcf1a7cf90aded05ff993011a157eee241b3b98908342bfb4f29f40700f3e18c4a8aa59fc8bc1bf795bf620cbdd134bebfd33744048a4961050af39695211afc6ad3dd193d3b38951f62c9b5ec64478d712c2ad3ed7b4f08d5f6e476a8f4a74dd1b4f3a729be7b536bdafa7d531189f2bf4fb3509694c1ac51d34be35747eb4ef79b6fac834c1361f7298d892727fc6f93cc04ef06f7a7bb3640805319f3477d691b484bb3cc0f380c19432fdc44f96fe29dd1a3b28731815a05f1ac16adc1b88a91555aa82ca5d1035291bbb3cb46ae0d29ee2d41ae7c0765009e51defb926377649947cf9945ae3294d335d94be8ee5ab91cb4d5c4698d084c8942e02329960c693e536886c6644f5413f14d8f53296e5122b314d95c31df5bb2d6d7ed7d23cd1df5a46d2352986dca6bc96d35dc48fdcab1faf6d978326d313fc7e9e00241945cce558ff21ab1ff10ea86249fde5dd5526a0dea669e398fdaf537ec5fd8bba7a6dab726992eeae9b935ddc3a69b255330f1a841aeea616819e7172ed01707d4d6e5a02e947556197e6832eaaaf1872bc665c078a66b20321b535ab35cb9ff06d2e4041a27e759cbff7672ff36e7c049726860df2d03f5903f3b42a12448206a7fedb0404d870c97088ffbb24ae24b27db10a05c848cd7407cdec6f681734b818ccbc169aa9ffb279188f026dc7ef635150cfeaae4936eec2a64e808fccbcc8e65423c5e4d5fbd9726f4fd3f395ed854e4be5057c524e3b9357c3dcf8d74035eafc5dcf9b94e406aaaedfcaf2d55b064ef06f7a9de0fde3e1c4c8d31bf09d5b06f53188a2e468956a4ba7382918229ea650cd3445ef05e48cdb1f53344c7c45e6b9527fae25c5e104bef0aa6b8c9551a8b2fb7df41f8ab9f136361f6d57509f08ec7276dd76bf62273911263eb49d6cdce4d4b9396e3fa9810652dcf7c17aabc949ef7c660d6b0976f18284034c4657c2777574c9527406fa937a3d3185e4f4aeeb0492cc4f43a6bf7b26cfa7e1496334d24e90f0e930aa5cc76da72698854e516c7db54bb1166185e4eee253749fd8fdc4d87b7f7dda62e8cd6bc9d2a358bb294e5cf348fabd89b1a344da0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v135 : Both (85,135) :=
  ⟨replayCase 8 2312 0x2312ca0e516fbb12a53b27204a5df5f551183bba509094793778589ab64301e4d5d89518a1a7b6251c9abca2c50c1197bb567d180636b718496ef1fc4a818d89f50c4a88b70c0f1ba25444d8242e12f96960b7354b61d32b83358ecc9d3675503bc201285df4296125531480a22eaa15995d9c00ccab9ac07c53a67af780f7871bcafbc2c637c5b39fe3731ca3361659e5a7d93bb229ec9171716f8c370e73e3fd7cb8b2cb3a882fa898ef674e7395a29b3599b2cd87fcd12685796651c6ff4985f6501570e11baa1de1b6709de19b37851282259626639792577dc6e2ce56b845386d74d808da6c6354dc62aed4426599b26cf06cb6c49c7feeb716546f785459cebc9d07089170d1a88eb1fbd6744a80fe83f2bc9ddebcea7d7647917c7e0de10000 (by decide +kernel),
   replayCase 9 4659 0x18ed46f0c2272cea308730c647b72354319f001ee40ea0f0017669dc620bae25de1a3bc0032abbc390a86f22a17bb0198bfe52c34e51b091534b51f53e51848d4b5c26489f20c01afd1012cb8a5e95fc0053bb2a986a5a973c552e78a9ab7f34df2e1d470ecd74b0c274c33ff0ee4ac41c3b2cf0ed7ffaab5bd496779518c82fbc7f8c89271f2f9f9bd608e592f18cb3c636ff5bd67d7d0a0f9847374226e1ef0af736a6f98955c87548a7faf7d2852708ee990a5ec7dac1e12549256f0956629642353da26f0a63b6272b49230b4fdf84de51bbd7721f68a0db448f93fa718508c41869f650f1f8daa21cb0777a0da41d1f2bb137423b45f2bb4d3072af3f41b967688b1b6613a5da29ca6e3952a9aa65d6989257e9545b34a0cb93bf5e1c60e52f7b8bbc21e6f5c9494ec36a10d054498a718de139c779583d2b6c6d8de5385876ec4d1319ec7858f2cb1445416e319fec925356e295691a0e6f24dfe5942378468f00fcc5364abb583bda3d9a6b8bad04d735d86d80d5f9a75e6d7ec06af92dfcd36bd89ac35354cc79657d87c5b947e3cec839cf53643a22749ce4e3cc4a72d4c768283186745a10798e6cc413a3819e6c9918a9a8ece22cdcbab7309b0e1fe7a1f0eebcebe4d814bf585a45e316fe4eb7e43ad532c559f5a46ddd39255278de6ca3bbacc6dd939af2ff39624c48c2f418cfa9c5b91bf788e13b765246ca58ab90753f1da73712e4348626b6a7e61a410b61b1269e9af127e1faaac717319897e2e698691c5d61badc9e0098f6f47ac1cd78cac36f0b9f844808edb083491d712df07dc40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v149 : Both (85,149) :=
  ⟨replayCase 9 2357 0x451833c3368431c219318657415f18064cf9d58e1061f19301b2eddd6b865c779e14867f7caa03097331b5e80cd4b0816be5ba19712817dc47c53bc5ed4c82a04a22866ca94ba6f5f391b68b78df2597ddd030a14b728acc79c9e025b536954a1c17f98947571733154c2af95dec88fb2768653ca988e58d12fbaab6c391b26699d3371778ee2a012cc25944a3a6ecb5ec659d377d7c7d88f4ec2743427ddff8ddde332b699d376bde68696ee2f8cb267234a2043395df37d3bac8b2c865744b77fb8e391a51657c88dbe01b120b0504e019c145826280a62ac6165273e5afd71fcaad7e23ddbddb0cf21f32af09d0d2dcb735281142a12845c2708c83b5d65c0a1615b4a541624534d950ed2fd196b9f74354bf404c7796c9fd6bcf028575c4d916b261e187d0000 (by decide +kernel),
   replayCase 7 2031 0x3429734f3ed865c86083f95709929202fd0dc4c5c48b525c105f104fe520099c7a180451cc2a472826fdfb015c62f5e5ca90aa7177431b1260f85020c242bbe024221534cb518442b9e73896870a9c3b2e4fdb7f9ffe76477ad106418c50b9502b051d008527e372da395e7ede5eee5bf013b505785e635838bc41d6bb81c7fb965c66524b58905063703795a9a1723cff65b8ffbb9d7bd9d854d3d0d89344eaffcc44c7d3756b0631393b966144e47f32f4313120b275c32d37d0dd0c6a0cc4adee62b93a372154bb1cb788672372b3e72bdc042c891fb5143f6a3773227e9fb81eb8f99048b5ab5d8616631229bb985b8cb4ee24d5f53126afae8856240000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v153 : Both (85,153) :=
  ⟨replayCase 7 233 0x10a5ce450dca86320c2928863494d80e792e89069bfb1cc594d885d03070000 (by decide +kernel),
   replayCase 9 2699 0x105242b8ca147c35c9c728cd9f83334016ad430ad3a1388e2398ca8f7a5dc28e9b83f935ddfd3e384dd9d50a1e768c90a4fbe90a228d20475932b9fa4afe89718437f4c46b910e2208c850e41e1a26a70cc424f9763e6f390dbbb0a1f889e2a5ddd857fd35d1356c216491cb3446e71c4abc1d6d33102a9e00d10c3fae4315564b6a6eeee1f0d7714e3c35f5cb4155030bb58272aaf02ee660ec30da76d34ede42ab835f6e808528938fd890ae328558f3781d531bf301d752b536832f82046d0870f047042b2d0a5cd090a793a92fb1b3f190741a48614618f9de485fa0248da351839afda33f124843b42fc6440c906618e32331cce83a214a1efb683bd99fb4efe1c72642767c1243e84be44c48fa79f9719763cd0a395619dc14851c909b976af6da6c55e2a7797c2f651411429578598700ee234c2fccb244ca69fa1415ee2102ed835c46b726fbca67ed197994e60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v155 : Both (85,155) :=
  ⟨replayCase 7 916 0xfd548929f1406b0740bc7cd0cf237e8192b4df8cad8686ef3f8c9e2fa7af8834f2bdd6f8682f8b1d02f1c28c2335a16cd6e4f29affb1d8ebecd7a117445f63faf71560b5f80d46eb895726dd4535736c33f6a2db0ebe71acc853f46a335c948b6165a4a95ff46f8cacb30f8c59352ea6486140000 (by decide +kernel),
   replayCase 8 1184 0xfd548d6fbf7df2d4eb61ea8f6671ff8cba0791e4df663c941a6305d8f777c6d8294b30f8c740aec28ec4f276a72dfc78d2df2d4eca3b43c528a525d50406ae1bc61c3164f6bde26c6daecab164dc49bda8daf684f2f10b5f1e6b9ca6f3e248f3a1b5d5e7707af9a6384ec171f123c50ec504811da6b6b0ed38c5c841ff99a8a76a25d8130d58fa994be4d3ca71669a11f0634f140000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v90 : Both (86,90) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group25 : Group batch25 := by
  unfold batch25
  apply consGroup c85v117
  apply consGroup c85v119
  apply consGroup c85v123
  apply consGroup c85v125
  apply consGroup c85v133
  apply consGroup c85v135
  apply consGroup c85v149
  apply consGroup c85v153
  apply consGroup c85v155
  apply consGroup c86v90
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v94 : Both (86,94) :=
  ⟨replayCase 8 450 0x3ce0ce8c4feb70a5fba13d41f5be49afbeb7674612bea44614ae1048373f86ad4d59fa517630a7ef8bf0bfdeeedc3be4d474f33a819fbb2390000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v96 : Both (86,96) :=
  ⟨replayCase 7 544 0x6d94146a155420232a0a45ca4a155414a82b978c29a2876130327d7aa6a325682e9be973bce3d3a682b2a119d40243917de1fef9a28175d88baac0bf258b81e14653a0410000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v112 : Both (86,112) :=
  ⟨replayCase 8 902 0x2673552061c127df3cd15ea00ef7b6cc56ff36cf15e6a30db408d2eb8649801970db3f514904a108db2e99ac18f1a919192fa0f0767a6479e8745307cac32660cc071b3c4fac21cc070b7ed8a402673d48dfd9bfbb472109b0944c184abd3c9b26bd9a482309d08d50c6e49f50f596d90000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v118 : Both (86,118) :=
  ⟨replayCase 1 13 0x1e700000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v122 : Both (86,122) :=
  ⟨replayCase 7 985 0x1cd43513759254b9c0764afbe78edef9d93e3c52befadcfd3de76f028adce8c4bcc8753de1a953492e874d4a3f6eb937c1a924771c124224a68c1ed39ac998cc406dcf81523dc73f25558c259a49f3f839577df8f32b0fff1804d18b5c21e061bbd19ef0b85734df1151c71e71e0cd70816678d3b7bef0b859aa980000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v124 : Both (86,124) :=
  ⟨replayCase 6 472 0x6c68332662274f325439507f8974dcda308047e1eef0de8e9ff762df5ba73d9d66429a454f34fbb1248ab1c62353a7763cadd0e40938f02660feaa0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v148 : Both (86,148) :=
  ⟨replayCase 8 1032 0x6c67b6614dca7f66bbfa9fecd0a7ebb32cef81334f9d8e10f0c2820fef84f36244d5429592924f087f74257282c804bfd1d2927a904bf8fa53fa3b003aa9eccdca2849cc7b74205b8194e91d07adbd2aca84b7c11dca31864e1832e19893f7bb1831725caf0166098adf02dc0ec2b7c07dfd8d70c000a7c8b72863b7c75026cd430000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v152 : Both (86,152) :=
  ⟨replayCase 9 970 0x2e12c2643aee680b90d08959b482da7983b41e7955e0728cf7c08e8ca6400f02046c9bea767b39983ea74fb5dec06c88a790914ae9431f500dc9734a8b394881ec5168cfa1826162667e869efb159d47d833b8d2f5a48b4f0d34fb0645917543b41268d20ec6b69a522f670a7fdc49f4dba539c35e8783350390000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c86v154 : Both (86,154) :=
  ⟨replayCase 8 277 0x1fe78e4a13fa80ad801947de0ef28fac43ea059bf81ab627761ef74102f819533aeedb0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v89 : Both (87,89) :=
  ⟨replayCase 10 4879 0x30a10fcb76829bc7ae4ee9b5b6d1b3e91b81683089c79a0b680efba2df17a6ed1691d235547800395b021fff405930a00fdcf7dd92639d3acf3d73d6395cb6a2737dbee52ce626e9b2d373dafd2adafa2f9e9bce47754dd54526d7b92e397c9e17c98b63abef70308d0cdc57259c9921f6fbe111126d6f25e6539ca05b34141a2cb2c9f243e83ff7345d77ef5ac0e5739301bbfda4cd7b6193345fb5c13680c72af3c4e2dd4adeed4daeb6ea9b7abf3d37765f2da4e75fd0d34d885f98478003b75b74e1d7b93987ebceea7f6dffe7c85920bc8d6826e7b39d7ebb8b11f73afaa1cb2e8b38bd33c38cd550d79b995fbeda98735bd5db5cab392b95dc9998ca628c26f39ce93a47bec712eda73cbd2af7d2fa7de9ff9c3b30e19a4dcfde8cd881a8f8f9800af17c01374e75fe91d92de6fa959f577b0d9c012bcaecd26dbe3d94673e15a18d39ea63ddc8d3bcc384251e9a9766efc63ebad4c79bb4b9bdc977b77f720dc8cfa031c7f6416333cab815d5a0c23f8c778b77fdcb7cac3e917bf52e91aeed798e5de6b3a31c4ca23f7d9ec8ccb7043b98d6a6bdb43ee535887b8e767fbf26ddf75683721ece76809a986a19464d47ea603dad7cb08d0c3ddac22f6d7bec25edf25db519b1c631af95f2b10743c1bc7485f0c3e7e23623d93b29623f11356be2065459d07c313e9c4f7723c66dbc59027591e292cba78852c477e6d7eaaeb1dd6b11f743c7b39daf221725d5ae2699a7ba8f49a7513c6ed4f134f25a33fecca08bf3d4f1faf2e24f18a0c47cbe534be6ed61143ecf52bdc65e5702ef35f1f6e310154ddec73b3f8e77217c72f3dc954ecfd7154ebe6e4570a5deb616828f0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group26 : Group batch26 := by
  unfold batch26
  apply consGroup c86v94
  apply consGroup c86v96
  apply consGroup c86v112
  apply consGroup c86v118
  apply consGroup c86v122
  apply consGroup c86v124
  apply consGroup c86v148
  apply consGroup c86v152
  apply consGroup c86v154
  apply consGroup c87v89
  intro z hz; simp at hz

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v93 : Both (87,93) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v95 : Both (87,95) :=
  ⟨replayCase 8 1182 0x10a1786499a079ea7818178b9571ace65c1e472e5de409d478a27465720461ec7726627aa95695df6861d0f40def5b2be930e1b8ee8fc36fbdf91a543d093ab143aec9b214e25d2338ca2f92bcae62971e3343d4f47b114502e974de02a9503fd3185376ab8ae2e05af311723245cd7dc862031e5ef7df82591e0a79436f5941525ef36e21065785f9799d2361e7933c649435f20000 (by decide +kernel),
   replayCase 8 1669 0x64038756084610b1829895df5462aff5744c84fb57052e595c0e9f37ff1eb1bff436cdef2e0abecf27d0aae5751c8179af795f1753057186ef50dc05bcb52037fd42cf17ffeaee1dd71a06e885c81d917bf837450658c341f29f29957c7a30ac38ae1a4f48e8b5efe2f9e938a97fd202b17ca6d011192a13470ee3c608440e278f31981a2396b7ce884027f597adf1e794e6459a42e04348adc160832b9580e47b1a0e4b9ae7fdf42fdaa11d6eefd298f46a582860783176003a510c3c61150340951e4a9a7a512e3cf8117b1d68acb880000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v111 : Both (87,111) :=
  ⟨replayCase 9 925 0x1ee5eb0eb4e92004935411d566eb0f5f7da80808cf2b5dedda647b78426ed32372aa742009ba83abb3038c3c0e5bb88e95e9207563a1cd314dae4c63f91b3df563a06d711925f7069d7d213ab3ae5555454840a8aa69f7d9378c71df49019331f5d11963f7f01966ef316a18f3b99c99906670b90000 (by decide +kernel),
   replayCase 9 1043 0x7b97ac3a488d52aa82ad7d94e489881d6941d938475a2ae4951d06d58f98a64192c9f37826b035fa466bacc1d68af5cffa5f5639eac0289a84c5cd507d58e7ab1405044c5c0e1fc39f0d2026be54046d359140b4351a0390616039eac78c71df49340627e608c7efe0249fe9bfad187177bb22d431e77e3be92720c1a6a0cc9455d390000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v117 : Both (87,117) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v121 : Both (87,121) :=
  ⟨replayCase 8 1092 0x61ed26f934d7f68bdc137667d22f3fb93cfee561ef79ac39bf1ea4ed13e6ff58834e75ffe23bd6f302014fc5999a9f66a228a5f77db0f623bd761fb24f4955383a761cc55865201bf22dbd172b3dd6405bd7db0fb816237ac00dd4f18764588feeb2a4d33485bcb2fbfdbd69aa5cf32396d1352df8beddfbbef7ffdffbbfddff8bcd3f8b5efb0cfa80000 (by decide +kernel),
   replayCase 8 1130 0x1439414830f748cc46e0f0a302191fb0b7fc48360d098a04106b3eb0f4a235f9245a620df941afdd1c59d9702cc7db8660c7ba28d22f118b8ac1aaa2cc57bd820080cd02de5462ea9b6e250db826dc30b951bca2062ea8f2917747d8b9ee9660642957970c07df6bb0fac1880f62d06b829a2069aef4013dc5fc92dfcb9f30a1772908285b7b56105e0820420e20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v123 : Both (87,123) :=
  ⟨replayCase 8 2265 0x1fb75eb1af63ff7bef1cf540d917dde61ff817873f7e6bfee76ed55679d278fac6bfb0d90b143064ac37e2b8e8c4e894b622867d03161ccf98ea78030f7736749d3219bbf06dcdc7b49bee3a9a7737736749cec36db4f549d919ce73ebd793719e6d83da1a937bc60f3593ece79a47f65f788da45eee6be99e2d8ea787c36e6b0b1b8ef8a3b253a3d33e503de2e28aff6c16b1cf7735f1f16a840f7363df52bd3beacf0ddf863f65d26f3b02697dfd33daf7da8678c7be376251ef1f78b341e33ee5f7292739b336b0713ea555ba84fab92b40e349a5d22f8f5f33e3d2543fa65ed573d764587e91e92c74fbd90727cb20b41689875feabfde5f646fc9ff2778c527706dbcf59f18e00ee45f2c16f968286ee4fcabfc4d67ccf9dc80000 (by decide +kernel),
   replayCase 8 4428 0xfdbaa31c5d99c7b11f58e45e3fc8af569a16a08e20db99bc2b0fec06a5569f6106249deee7ce532196334c1391cd9148d3430a4c4fcea96970deae7dafcc719b34106f9414c6eae24b8e93ff500e7748234bfd31668614d64e8c0e203ad5ff44bd03ea4b0cefbf5abeb0f5e7b04daa4d1deb4c57f60bcc8a3e017d13a4c0f5f5e9bb32ebe29743614a6b94ebf1056ff75742088cd629d729bd6a5dabed7eccd5fbc64b4bed284de57dde5e01cd86103f0c35fbbf7744c251e3a0b492745f1da4411bdcbea97c134a34e00b130b306f52a8d4fcd3a76d4d7858c66a6bfbc492234f4e46a06d7ccbf6053ed3ca09afab986bedbfb8bfe3312df64d46bbb8d1e9c51a3cab7f2aba70d429cd90cfb7aa3a59f3a48ca61649f78eec703498584aa24f8ef8efddcd5f66a7ef471b8efddcd29bf6c34e187c7c63d4beb0ec73b466187c1bbfb01d1ec734fa7b047e2970674fad63da04770466198cc7b07a25a21bf6a744b47cdad3871bbb7c7d35490df35bd87d4b45dbfdaa6bc0f447a6b5be4edceb7ed71fb07c8649938fedff1f92636a6f9db5ae825941a692625ae0be05230140a9eb00a9f33d384e08a544325c1dcb6a9591f043582061480f062f582d96724846fa308007edcb1a78e1b293453e77a06afb4a3d24b0da4f804d447abbd60113ce3bd26a6f5eacb533e2b95ec16b5102bffc55a6356fb5f68bbf1c017024ef976c1fd9bdafee4f985f3a27d82c7c376fdafda8f58d6470476f3d4bc76f5a52fb34369a7aa0f62367cc40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v147 : Both (87,147) :=
  ⟨replayCase 9 1705 0xc7b3bab3ac0ea4dab0aa8973047a95ee72aa2639d052ff057144aadc5decdbce2da89a5d7f3dc614f0cfa94e4951459c9c8a5dc509127b543694da0989d6406c0eaa021f49f8666dd5eda9b07b25c14e5638a6d14d2d9d47da83b91373df0c37abdb52873dd8eac8b80e24ad0a83160cb0d9ad216725bab1c9358feb1f0ffcabd25897086c43ea55774974924fbb0b376267500ccdbed99a4274fb1f0eae5bd4bd784b06481a969a4d8a4dd897d4a7f1d91312961babfbb1f97f5e360dd18ba99004007763f2f6c1121789404ce4d8224e811226720000 (by decide +kernel),
   replayCase 8 1126 0x18f677567587a97afd44e3a05f950e3972112e4c874b0d67fdcb1cb83991438de82eabd971613dcb27f0cfa94041a892ce5403dbd20f0c9c635a07d3b41914e0151cac7c575b8c4a2980144fd4b7a664162e26af39475639e92225320e7e4a2d32749749112990694216f528e6853c8d3b3a68114f52a879108025382eafeec7e5fd7941a89b4053bb005135120000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v151 : Both (87,151) :=
  ⟨replayCase 9 1253 0x1719eb109c95c40f98f67a5099281fbff41089a7b635f25c7c4fb3eb6939ba6eed3bc7db05f6ab51d3a5e599b05268348904b2e265c3e6911691666c7cb23b78e80bb1e3a618e209e5c0b7694a1f2469e70f8a3c5fb3fd6ae35f0cc126c456bb1b8e995d0c311243c5f84dd30e9047c126f6c8baaff5f3eb1b0dbc6f8fa4fd5cbba5f45ba63d9d90b5f358f216f5a8eb21591c84661f1961723a6177440000 (by decide +kernel),
   replayCase 8 1362 0x2e330f791e83e2004b9faa75ca36f78dcbe52db798ee5bedef98cd39ec46f77dc5891f5ac7b82977a05efb50cd60a03edf611a5cb065c2cb9c5d7d9d20d2e7cceb3e2eb35f3389a4c28680a2f3f227e9f90a30037dce9f9337b567af1d616c2d881d3a315e56eeba76e6a9ece0bce52aaeb79a791f599eb898eb77bdba98fe3df4d35884052600be8d79f8dbdb8867e9fbee76bec832cd1bd3585be6442e474beeeb48f4d2ff3e6006a7e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c87v153 : Both (87,153) :=
  ⟨replayCase 9 626 0x3e6e7dfba115ff64ac3ee6bdee77cd3d92b11f93ea2ff0eb10f56da743d3ed6dd6fae8cf669b11dc8b113c1073c628f9a7ee822e1fac59c9445bee8fac778fee8f9a4cbc6df747eaf8f3f57eb058e0000 (by decide +kernel),
   replayCase 9 2127 0x7cdc8b51b369a8f6c8709f2999423d21b5656b2bd882d854bb1085b1cb90d881ef2b5a85ff1f1b53b192253ea52d5304c4ffc1253f5358efc30996efe87101b66f95a46597535bf66f66f93cf53624ec416d692c7389db0bd3e4da07ddadebed9bd176be59d17adf2cbeac6cafb3641ecdd8e4fecc6b61da34cfb3a69af191fb6c87dd3bd7abb85ef1a8f7afb4eeadbde317ad2e4be3413edf1a0bc1c4d9bf04ee52feebb509114dadba2fb87394bdd7ab6bf8397dadc39dbbf072cbfbafb985ee67bafdd6bcb3c3afbee7dad5149cdf5679d59d60d70ebcd9b1e32c37f26b83d3fdc6bc6650d487719f5ad9bdad79db6b1cf30e093dadebf69cfe48ae0753ac09cb3d61f92758344dad0000 (by decide +kernel)⟩

theorem group27 : Group batch27 := by
  unfold batch27
  apply consGroup c87v93
  apply consGroup c87v95
  apply consGroup c87v111
  apply consGroup c87v117
  apply consGroup c87v121
  apply consGroup c87v123
  apply consGroup c87v147
  apply consGroup c87v151
  apply consGroup c87v153
  intro z hz; simp at hz

theorem allPairs : Group pairList := by
  unfold pairList
  exact joinGroup group0 (joinGroup group1 (joinGroup group2 (joinGroup group3 (joinGroup group4 (joinGroup group5 (joinGroup group6 (joinGroup group7 (joinGroup group8 (joinGroup group9 (joinGroup group10 (joinGroup group11 (joinGroup group12 (joinGroup group13 (joinGroup group14 (joinGroup group15 (joinGroup group16 (joinGroup group17 (joinGroup group18 (joinGroup group19 (joinGroup group20 (joinGroup group21 (joinGroup group22 (joinGroup group23 (joinGroup group24 (joinGroup group25 (joinGroup group26 (group27)))))))))))))))))))))))))))

end Green19MiddleUpper

namespace Green19Outer

theorem middle_upper_impossible {R : Nat → Prop} {j u v : Nat} (hj : 1≤j ∧ j≤2)
    (zone : 71<u ∧ u≤87 ∧ u+v≤240) (uv : u<v) (bv : v<174) (sides : LeftDefects R u v)
    (zero : R 0) (last : R 348) (aj : R (174-j)) (bj : R (174+j))
    (gap : ∀ x, 174-j<x → x<174+j → ¬ R x) (free : Free R) (hit : Hits R) (mixed : Mixed R)
    (pu : Private R (174-u)) (pv : Private R (174-v)) : False := by
  have hu : 58<u := by omega
  have m := outer_midpoints hu uv bv sides (gap 174 (by omega) (by omega)) mixed
  have member := Green19MiddleUpper.onList zone uv bv m.1 (private_shapes hu uv bv sides hit pu pv m)
  have cases := Green19MiddleUpper.allPairs (u,v) member
  apply close_private_board hj hu uv bv sides zero last aj bj gap free hit m.2 pu pv
  rcases (show j=1 ∨ j=2 from by omega) with e | e
  · subst j; exact cases.1
  · subst j; exact cases.2

end Green19Outer


theorem OMA.solution : OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro R j u v hj hu uv bv sides z e aj bj gap free hit mixed _privateRow pu pv
  exact Green19Outer.middle_upper_impossible hj hu uv bv ⟨sides.1,sides.2.1,sides.2.2.1,sides.2.2.2.1,sides.2.2.2.2⟩ z e aj bj gap free hit mixed pu pv
