import OMAReductions.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1

/-!
# Bounds on the two same-side mirror defects of the red endpoint board

At every mirror distance visited by a private row, at least one site is blue. The certificates bound the nearer distance by 87 and the sum by 240 for both near-center anchors.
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

namespace Green19Private

open Green19Outer

def batch0 : List (Nat × Nat) := [(75, 171), (77, 171), (80, 162), (81, 171), (84, 162), (85, 171), (88, 90), (88, 92), (88, 94), (88, 96)]
def batch1 : List (Nat × Nat) := [(88, 98), (88, 102), (88, 104), (88, 108), (88, 110), (88, 112), (88, 114), (88, 116), (88, 120), (88, 122)]
def batch2 : List (Nat × Nat) := [(88, 126), (88, 128), (88, 136), (88, 144), (88, 146), (88, 150), (88, 152), (88, 162), (89, 91), (89, 93)]
def batch3 : List (Nat × Nat) := [(89, 109), (89, 115), (89, 119), (89, 121), (89, 145), (89, 149), (89, 151), (90, 92), (90, 96), (90, 98)]
def batch4 : List (Nat × Nat) := [(90, 102), (90, 104), (90, 108), (90, 112), (90, 114), (90, 118), (90, 120), (90, 126), (90, 128), (90, 136)]
def batch5 : List (Nat × Nat) := [(90, 144), (90, 148), (90, 150), (90, 152), (90, 162), (91, 95), (91, 99), (91, 105), (91, 107), (91, 113)]
def batch6 : List (Nat × Nat) := [(91, 117), (91, 119), (91, 133), (91, 135), (91, 143), (91, 147), (91, 149), (91, 153), (91, 171), (92, 106)]
def batch7 : List (Nat × Nat) := [(92, 112), (92, 116), (92, 118), (92, 142), (92, 146), (92, 148), (93, 105), (93, 111), (93, 115), (93, 117)]
def batch8 : List (Nat × Nat) := [(93, 141), (93, 145), (93, 147), (94, 104), (94, 110), (94, 114), (94, 116), (94, 140), (94, 144), (94, 146)]
def batch9 : List (Nat × Nat) := [(95, 99), (95, 103), (95, 105), (95, 109), (95, 113), (95, 115), (95, 117), (95, 119), (95, 133), (95, 135)]
def batch10 : List (Nat × Nat) := [(95, 139), (95, 143), (95, 145), (95, 153), (95, 171), (96, 98), (96, 102), (96, 104), (96, 108), (96, 112)]
def batch11 : List (Nat × Nat) := [(96, 114), (96, 120), (96, 126), (96, 128), (96, 136), (96, 138), (96, 142), (96, 144), (96, 152), (96, 162)]
def batch12 : List (Nat × Nat) := [(97, 101), (97, 107), (97, 111), (97, 113), (97, 137), (97, 141), (97, 143), (97, 173), (98, 100), (98, 102)]
def batch13 : List (Nat × Nat) := [(98, 104), (98, 106), (98, 108), (98, 110), (98, 112), (98, 114), (98, 120), (98, 126), (98, 128), (98, 136)]
def batch14 : List (Nat × Nat) := [(98, 140), (98, 142), (98, 144), (98, 152), (98, 162), (98, 172), (99, 105), (99, 109), (99, 111), (99, 117)]
def batch15 : List (Nat × Nat) := [(99, 119), (99, 133), (99, 135), (99, 139), (99, 141), (99, 153), (99, 171), (99, 173), (100, 104), (100, 108)]
def batch16 : List (Nat × Nat) := [(100, 110), (100, 134), (100, 138), (100, 140), (100, 170), (100, 172), (101, 103), (101, 107), (101, 109), (101, 133)]
def batch17 : List (Nat × Nat) := [(101, 137), (101, 139), (101, 169), (101, 171), (102, 104), (102, 106), (102, 108), (102, 112), (102, 114), (102, 120)]
def batch18 : List (Nat × Nat) := [(102, 126), (102, 128), (102, 132), (102, 136), (102, 138), (102, 144), (102, 152), (102, 162), (102, 168), (102, 170)]
def batch19 : List (Nat × Nat) := [(103, 105), (103, 107), (103, 131), (103, 135), (103, 137), (103, 167), (103, 169), (104, 106), (104, 108), (104, 112)]
def batch20 : List (Nat × Nat) := [(104, 114), (104, 120), (104, 126), (104, 128), (104, 130), (104, 134), (104, 136), (104, 144), (104, 152), (104, 162)]
def batch21 : List (Nat × Nat) := [(104, 166), (104, 168), (105, 117), (105, 119), (105, 129), (105, 133), (105, 135), (105, 153), (105, 165), (105, 167)]
def batch22 : List (Nat × Nat) := [(105, 171), (106, 128), (106, 132), (106, 134), (106, 164), (106, 166), (107, 127), (107, 131), (107, 133), (107, 163)]
def batch23 : List (Nat × Nat) := [(107, 165), (108, 112), (108, 114), (108, 120), (108, 126), (108, 128), (108, 130), (108, 132), (108, 136), (108, 144)]
def batch24 : List (Nat × Nat) := [(108, 152), (108, 162), (108, 164), (109, 125), (109, 129), (109, 131), (109, 161), (109, 163), (110, 124), (110, 128)]
def batch25 : List (Nat × Nat) := [(110, 130), (110, 160), (110, 162), (111, 123), (111, 127), (111, 129), (111, 159), (111, 161), (112, 114), (112, 120)]
def batch26 : List (Nat × Nat) := [(112, 122), (112, 126), (112, 128), (112, 136), (112, 144), (112, 152), (112, 158), (112, 160), (112, 162), (113, 121)]
def batch27 : List (Nat × Nat) := [(113, 125), (113, 127), (113, 157), (113, 159), (114, 120), (114, 124), (114, 126), (114, 128), (114, 136), (114, 144)]
def batch28 : List (Nat × Nat) := [(114, 152), (114, 156), (114, 158), (114, 162), (115, 119), (115, 123), (115, 125), (115, 155), (115, 157), (116, 118)]
def batch29 : List (Nat × Nat) := [(116, 122), (116, 124), (116, 154), (116, 156), (117, 119), (117, 121), (117, 123), (117, 133), (117, 135), (117, 153)]
def batch30 : List (Nat × Nat) := [(117, 155), (117, 171), (118, 120), (118, 122), (118, 152), (118, 154), (119, 121), (119, 133), (119, 135), (119, 151)]
def batch31 : List (Nat × Nat) := [(119, 153), (119, 171), (120, 126), (120, 128), (120, 136), (120, 144), (120, 150), (120, 152), (120, 162), (121, 149)]
def batch32 : List (Nat × Nat) := [(121, 151), (122, 148), (122, 150), (123, 147), (123, 149), (124, 146), (124, 148), (125, 145), (125, 147), (126, 128)]
def batch33 : List (Nat × Nat) := [(126, 136), (126, 144), (126, 146), (126, 152), (126, 162), (127, 143), (127, 145), (128, 136), (128, 142), (128, 144)]
def batch34 : List (Nat × Nat) := [(128, 152), (128, 162), (129, 141), (129, 143), (130, 140), (130, 142), (131, 139), (131, 141), (132, 138), (132, 140)]
def batch35 : List (Nat × Nat) := [(133, 135), (133, 137), (133, 139), (133, 153), (133, 171), (133, 173), (134, 136), (134, 138), (134, 172), (135, 137)]
def batch36 : List (Nat × Nat) := [(135, 153), (135, 171), (136, 144), (136, 152), (136, 162), (136, 170), (137, 169), (138, 168), (139, 167), (140, 166)]
def batch37 : List (Nat × Nat) := [(141, 165), (142, 164), (143, 163), (144, 152), (144, 162), (145, 161), (146, 160), (147, 159), (148, 158), (149, 157)]
def batch38 : List (Nat × Nat) := [(150, 156), (151, 155), (152, 154), (152, 162), (153, 171)]

def pairList : List (Nat × Nat) := (batch0 ++ (batch1 ++ (batch2 ++ (batch3 ++ (batch4 ++ (batch5 ++ (batch6 ++ (batch7 ++ (batch8 ++ (batch9 ++ (batch10 ++ (batch11 ++ (batch12 ++ (batch13 ++ (batch14 ++ (batch15 ++ (batch16 ++ (batch17 ++ (batch18 ++ (batch19 ++ (batch20 ++ (batch21 ++ (batch22 ++ (batch23 ++ (batch24 ++ (batch25 ++ (batch26 ++ (batch27 ++ (batch28 ++ (batch29 ++ (batch30 ++ (batch31 ++ (batch32 ++ (batch33 ++ (batch34 ++ (batch35 ++ (batch36 ++ (batch37 ++ batch38))))))))))))))))))))))))))))))))))))))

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
theorem onList {u v : Nat} (zone : 87<u ∨ 240<u+v) (uv : u<v) (bv : v<174)
    (even : v=u+2*((v-u)/2)) (shape : OddFits (u+v) ∨ Fits (2*u) ∧ Fits (2*v)) : (u,v)∈pairList := by
  have valid : oddSteps.testBit (u+v)=true ∨ ordinary.testBit (2*u)=true ∧ ordinary.testBit (2*v)=true :=
    shape.elim (fun h => Or.inl (inOdd h)) (fun h => Or.inr ⟨inOrdinary h.1,inOrdinary h.2⟩)
  have table : (List.range 174).all (fun x => (List.range 174).all (fun y =>
      decide (((87<x ∨ 240<x+y) ∧ x<y ∧ (y-x)%2=0 ∧
        (oddSteps.testBit (x+y)=true ∨ ordinary.testBit (2*x)=true ∧ ordinary.testBit (2*y)=true)) →
        (x,y)∈pairList)))=true := by decide +kernel
  have row := List.all_eq_true.mp table u (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp row v (List.mem_range.mpr bv)) ⟨zone,uv,by omega,valid⟩

private def rowBlock : Nat → Nat
  | 0 => 0x27a490723348c91f1852e01c938213bc2d00ac419201cd362498d1043c18ea62ea49ea213078c1cb460e0f411444094de73320c482a2896b
  | 1 => 0x24006e013804d012918145851413a14e83398ce233794dc3359cd633508cc5329cc643094c072f28bc72e9cb052c10ae72b2cac72894a07
  | 2 => 0x1ca07061bb86cf199c646182c60a17405ab161852d14a84d00f383ca0d3830e0bb01ce064418f063816e05b014e04b8110043810a032c0c9
  | 3 => 0x259c9652498925241490423a88e722b88ab2228887221086b21a88682194847209c7ce1ea47a61e2c76c1dac7681d9c74b1d287471d1872a
  | 4 => 0x2e90ba22e14b682d9cb652d90b622d14b2a2c9cb242c24ac62b08aa22a1ca65291ca282814a04279c9ca271c9c526a898e26249852610968
  | 5 => 0x3608d653588d45350cd273494d223484d03339cce5338cce13308ca5328cca2321cc85320cc62311cc45310cc243014c042f94be42f8cbe2
  | 6 => 0x43850c1420506241050013f14fc13e84f653d08f213c04ee13b14ea53a04e653984e423904e253884e05380ce023804dc53708da3361cd85
  | 7 => 0x52812d044810d04200f203c00ea033c0b0024808e023408b022007001bc052014404c00c803000b802c4a0524148051e147051a14485101
  | 8 => 0xe3838d0db436a0d2c3460cb832d0cb03100c3430b0c202ee0b382cd0ac82b00ab428a0a2024e092823008b820e07bc1ee064018d05c016d
  | 9 => 0x16b85a7161c56915a0566153854d14a050e14284ee13ac4e713444cb13284c612b84ad12b04ab12a848e122c46c113444b10183ee0fa83cb
  | 10 => 0x1c2c70a1c106ec1ba86e61b406cd1b1c6ac1aa46a61a286891a1c68619b466a19a064d192c64a18b062b18a060d17b45ec17ac5ea17985c6
  | 11 => 0x23288c723188c5229088b2218864211484320a0824202480720188041fac7ea1f947ca1f247c51eb07ab1ea87a81e9c78a1e107831d9874c
  | 12 => 0x2818a0227989e427889cc27089a8269c9a626949a4268898625a8949251894224a4928249c924243090b242890324088e923988e523908cb
  | 13 => 0x2c8cb222c1cb022b94ae42b8cae22b0caa92a98aa52a90a8c2a10a8229b8a6929a0a64298ca622924a462914a4228a8a272890a222828a09
  | 14 => 0x3208c8131a0c673184c423104c28308cc223030c023004be72f98be12f18bc22ea0b892e1cb862e10b832e08b662d30b432d08b292ca0b26
  | 15 => 0x3e04f623d84f453d04f223c14f023b88ec33a08e623888de23784dc73718dc13698da23684d813584d473504d023404ce63388cc73290ca1
  | 16 => 0x11803100b402b00a9fa27d09e0375116c65a9968859993014b852c14a8526148850e242890a1418502140150023f94fe23f84fa53e88f82
  | 17 => 0x62c17105a8152054414d053014b04c813104c0129044410c042c0f103b80ec03a00d203340b202c40aa02a008601c406b01a004f012c048
  | 18 => 0xbac2ea0ba02ca0b182aa0aa028d0a1827009b0268094424f092c24608a820c082c20807c41f007a81e907341cb07181b106c01af06b41ac
  | 19 => 0x112444610bc42d10a842910a040e103440c102c40a101c3cd0f1c3ae0eb438c0e2c38a0e203860dc036b0da03660d3432b0ca83280c242ed
  | 20 => 0x161056e15b056b152854914ac526149050d143050b142050714184ed13a04e613384cd13304a6123448a122048711b446b11a84681198464
  | 21 => 0x1b906ce1b2c6c31ab46aa1aa06a71a9068c1a2c6881a1466519906631930626189060317305cb171c5aa16a05a6168c58e163058b1624588
  | 22 => 0x219884b212884220b082a20a482620948021fa07e71f907cc1f2c7a51e907871d9074e1d247451cac7271c947241c1c7051bac6e91ba06e5
  | 23 => 0x278c9c326a49a3268498a2608964258c962252c947251092c24ac92a248c92224388eb23a08e323888c423088a8228c88922148832208869
  | 24 => 0x30acc263084c0d2fa0bc32f04ba32e84b812da4b632d38b412c18b032c04ae82b24ac52aa0aa72a8ca8329b4a6a2998a44290ca23280c9e8
  | 25 => 0x55a54e852214284fa53684c212ca4b1d26848a110741290224028ec13a24e863998e263890e063690d663528d243418ce43304ca63218c46
  | 26 => 0x7f09f827d11f027b09e637909e227711d827411d02738dc26708dbc66a91a646919a0467999c466118c662117c65e997065ba16a85a15646
  | 27 => 0x7301ab06a81a8062017205a014f0520128049810f03b40d103280c602bc0ae02b00ab029808701b406a014c02f00a2163818a0428009fe2
  | 28 => 0xb302cb0b1c2af0aac2a60a3c28c09b826d09ac2660948249091c23108bc22c08ac2280848211084020d082820908181ed07ac1e807981d1
  | 29 => 0x11b8469119c42e109c42610203ec0fa03e70f983cf0ec03ac0eac3a60e3c36f0da434c0d283300ca43270c983070c183040bc82f00b9c2e6
  | 30 => 0x179c5ce17345ca17245c516b45a916945a415b456a159c564151c545151054314c052c14a450914144e4131c4a8129c4a4124048f1224486
  | 31 => 0x1cb87231c4070e1c3470c1c247081c086c91b106ae1a9468e1a1067019ac6691998649191c645191063018b4629189c60f182060518105e8
  | 32 => 0x258494324248ec230c8af22a48a2223886e219c863218884e2110823208880c1fbc7e31f887c41f0c7c21e8c7891e207851e0876e1db4769
  | 33 => 0x2fb0beb2f38bcc2eb8bab2e28b6c2d84b212bb8ae12b38ac42b04aac2a84a8e2a04a4e2928a4128b8a2128389ee272c9c427049ac260c981
  | 34 => 0x4325082413104240a0fea3ca8f283b98eca3a88e8a39ace2a3830e0a3824dea3790dca36b0da9369cd6a3590d46348cd0b33a4ccb3328c03
  | 35 => 0x5b9d669599d62958195e65795568559d54654a5528549950951a140a50193aa4ea538a4d193284c852e849a922a48211ea46291684529128
  | 36 => 0x6e91b866e11b446c99b246c19b046b91ac46a99a846999a446891a066619944649990664118e663918c46199826602180660117295c99708
  | 37 => 0x7b89ec47a89e847a09e627891de27709da37689d867589d467499d067391ce27311cc27291c867211c837191c447091c046f91bc46f0dba6
  | 38 => 0x110033009a4028e8e3428b8e283898a202878a1c2868a162850a0e2828e0a2820a044810e0047f91fe37f11fa47e11f817d89f227c85f04
  | 39 => 0x99c248089820f081c1cf07241c7069818505bc16b059c1660518127042410704180ef03ac0e90398093023c08c022406c019c0660190047
  | 40 => 0x1090423102440510104020fbc3e90f943e40f143c30f083a80e9c3a40e403870e083630d243470d1432f0c903030ba42c90ab82a40a44284
  | 41 => 0x1a3468219b864e18085ee17a45e517905c2164057015945621494510141050213c04e3133c4c913144b012a4485120c47011bc44c10c042b
  | 42 => 0x28309ec27849c926b496e253894d253092e243490123b888d20ac80e200c7ae1eb47a21e3c78d1dc07631d887441d087221bc06ed1b886b0
  | 43 => 0x35b0d4d352cd2a3428cea3330cc332b0ca83230c8931a8c633128c2c2fb8bea2e30b6b2d2cb492cb4b2b2c38b0c2c2ca6c2984a4c292ca29
  | 44 => 0x4e9d3664ca52ea4aa128a489d1e847291aa44a90ea42a106c41a8fe83e24f6a3d28f2c3c28ecc3aa8e8c39a8e64392cdeb3730dcb36a8d83
  | 45 => 0x5fa17e65f217a85e217865da17665d956e65aa564758a160856a55a6561958553a94e653294c6529d4875219466512542950213e84f9d3ca
  | 46 => 0x7299ca27209c467109c066f99b646d19ae6698da2667199a6669198565999656591946649190863218a86299888621986861918486119824
  | 47 => 0x8c8a3028b8a2a28a0a242888e2228712184860a103840a0c4818604180920227f85fc17e0df417c91f237b91ea47991e447809da47591d22
  | 48 => 0x90823208a4227089422408101f2079c1e407481c206c81870610183052414703900c302a40a70290084012402700926c2930a4a2920a382
  | 49 => 0x1210465113c4451110442104040f0f183af0ea43a30e243710d9434f0d082ef0b902d20b442cf0b142a70a8c2920a4028209c82690990244
  | 50 => 0x20347ee1fa478e1d947431cc07261c0c6ef1b8c6c21a886901a0c66f190c64218b8625188c62217bc5c416bc54f151850f13104c212bc4a5
  | 51 => 0x2ba4acc2ab8aad29aca2d28aca0d282ca0127389cd26ac98d263098b25bc96d250492d248490f23848ce23308c1223088121b084f20b8821
  | 52 => 0x3a90e6c39a4e2c3834e0b3724dab3628d4c3430cec33accaa32a4c8b31acc4d3124c2d30a8bcb2eb4baa2e34b8b2db8b6d2d28b2e2cb0b0a
  | 53 => 0x4aa5288499d24b492920b47a51e746a51a84625169451d10a43ad0e943a10ab42a90a9422906941a10494024fec3fa4f4b3caceec3ba4ec9
  | 54 => 0x639d8e56295844609d8055f917645d217475ca17275b956c75a2566856a158854214e9531d4a850a94264ea13a64e2136a4da532a4c1d2c9
  | 55 => 0x7c05ee17b0dec17811de67791da67599d437495d24740dce67319c667189c436f89bc56d99b656d8db236c0dac66b0daa56a8d9e464a18e8
  | 56 => 0x990a602968a542940a4e2918e442908a3e28e8a3438b0a28189121e4870e1c18512141848a12184120e4830a0c1829208482060648005f64
  | 57 => 0x9942630988245081420308081e307141c406941a4061818205901450508123041410404080e703940c503100850208063011404200a4025
  | 58 => 0x17c05e3170c5b016085631508523140c4e5128c48211c4462100c3f10f8c3d10e143840d903440c943230c443050c082c40b082a50a24285
  | 59 => 0x3130b4d2d10b0d2bb4acd2b28aab2aa89eb23bc8ed228486f21b4861213484120b48011fb47e11f047af1e8476f1d0472f1b046af1988601
  | 60 => 0x4c2928b481d18b452d12b442d08b41ad00b401cfab3e30f8b3dacf4c3ca4f0b3ba0eab3a2ce6838acdcd362cd2b34a4ced32acc8d3228c6d
  | 61 => 0x621586761158285f957c55e9d7a55e1d7855d197455c957095b916c95b15687591562558255a7561d547549d46a519d44a509d3674d25347
  | 62 => 0x7e85f617b15ea17985e417885de17515d05730dca3718dc227015ba36e15b836d15b426c15ae56b15a86699da4568159e765a192764158a7
  | 63 => 0x38c0a50288083019404301068a19b8a6a2988a5e2970a582958a481918a421900e3e18f0a3628d863418906224888620487861a48586063
  | 64 => 0x118c4250fc03e20f103c10ec43a50e883830d883510d0c3310b942e20a1c28309bc243090422308041e507881a70594144050c1250490103
  | 65 => 0x2e38aeb2a34a4d27b49ae263c8cf22b48a520147cf1f347611d347211b846c51a8c6a11a0462f18405a2160c581150452213044a21284491
  | 66 => 0x4f253c64ba52e74a9d28949ad22b48a5209472d16b4425089411d02c40acfcb3f24fc23eb0faa3b2ce2d37b4d6935a0d0d312cc0b2fb4bcd
  | 67 => 0x7195c036f95be36e95b826d89b276c95ae36995a47688da03671d96765218c763158a4621d865611d8075f1d6a5592562758915e9541d469
  | 68 => 0x26e19b06682948a4a191063c18e063038b8626488061a1860612484060a18085f057b8de857805dc17505cc57295c85
  | _ => 0

private def wordAt (idx : Nat) : Nat := (rowBlock (idx/32) >>> (14*(idx%32)))%16384

private def readCode (data pos : Nat) : Nat × Nat :=
  let w := (data >>> pos)%131072
  if w < 90752 then
    if w < 59392 then
      if w < 28672 then
        (wordAt (0 + ((w >>> 12) - 0)),pos-5)
      else
        if w < 53248 then
          (wordAt (7 + ((w >>> 11) - 14)),pos-6)
        else
          (wordAt (19 + ((w >>> 10) - 52)),pos-7)
    else
      if w < 60416 then
        (wordAt (25 + ((w >>> 9) - 116)),pos-8)
      else
        if w < 68608 then
          (wordAt (27 + ((w >>> 8) - 236)),pos-9)
        else
          (wordAt (59 + ((w >>> 7) - 536)),pos-10)
  else
    if w < 126976 then
      if w < 110400 then
        (wordAt (232 + ((w >>> 6) - 1418)),pos-11)
      else
        if w < 120960 then
          (wordAt (539 + ((w >>> 5) - 3450)),pos-12)
        else
          (wordAt (869 + ((w >>> 4) - 7560)),pos-13)
    else
      if w < 130476 then
        if w < 129344 then
          (wordAt (1245 + ((w >>> 3) - 15872)),pos-14)
        else
          (wordAt (1541 + ((w >>> 2) - 32336)),pos-15)
      else
        if w < 130910 then
          (wordAt (1824 + ((w >>> 1) - 65238)),pos-16)
        else
          (wordAt (2041 + ((w >>> 0) - 130910)),pos-17)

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

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c75v171 : Both (75,171) :=
  ⟨replayCase 9 2368 0xc2a6fa908ed25dfab6ba204aed7af73329969b6df0c84426d615cb51a9ad88716e46f726b02b56ddf3ef988278546a898b6ebea4dd9bddffc8275217ea4fa93a921d25a47573f5216bc55122e55cb19840bae1bb3eb8fce569ed381d71b15b2fffe841ba96c55b4fbf3d73f14f557c53dd7f6cf555b12c7a0e91beda8fff6c6a0e83e9131351a1f9ca83fa9202eb954a430b5746c42e2cbc2436bd989fad0578671d5a4fa91d6717f5b43001fce3b5eba138db42010e25e25a2d05dc99743fe4396ffe42d21ee6c4caba13dbae5be8adf9df9eee3947421b0f83d1862a2eafefa81d4aef372db9b13fe3cc5b13667456c0e8adb02afb32e75ede042b932e4339e5073767ea045a932af64eecb5265572503fb5890ae69f07ff7a9fef897e37b4e0bb289ad25f1d620000 (by decide +kernel),
   replayCase 10 2249 0x1852d8f555a7eeb98f8b7ae62df6c9891682bcfe75ff233a165c9c848b5f6c9b4d938d38d2a7437b8bdd7eaa87665e3431a63152d69f8d00f77bba92d8da7461d47ed9b4e2a590fa909ac7bb34b2256f189a570183ba3bb3f98f764060ee89af671a8ac2eb2fe9055592151408f7e077ba96c55b4fbf3d73f14f557c53dd7f6cf55038d3b717c78fed899bdc26ec9198c5bb3dbeb63a98bfa7d947baff27f64f294464b85d933c4dcd744cd5af7c445b10c5b4e22df9b1100742df923df7e7e296f64d9df9f8a4a4317640f3ee152c83253f4ddc2f08919b1106f53848dd96e5237df9f5c5a7db17bcc7b2137456cd2ccf75fe2f6405c544281901e5fff513ea4243df9c8f6e84d68202291f335989d544c678466be346f6dc40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c77v171 : Both (77,171) :=
  ⟨replayCase 9 2480 0x9aa87caff6e1af091c46220a49589fe7b69cc17101ff675db41d73a0ee471887fd9e4b5db246f9dd1f7219cd89ee45fb24e5759761c19aa89052b04560db1fb717b5233c9fce17514f99ed8fdb86fe9368cc649b050df72748ff3ac06a6bd5985153215b67f4bb56d9c423f8241082d9614203dabfcd3dd3ec711cfde01148c272b2c251b183f3656e25e44f6b7c2ee7da213413e6ced32eb083045c265a081e171386b775ab95d1e22f42b126b06e176caf4ade67cc09b2d02813e5bf8fd8e95b63f941457d59b29fe80e2222c9b117cc9d9c2ff2337f23fe465b63eac7a9d117caff2bb6bbb6c7d59fcb6eeee415563a448a8ef2abfe7a6b45dc135a26c2814fdc6104eb79f9b7cae3739098512e996a455c366116164588657706df789373acf4efdab73dfb4652f022edb8f55bc08b6df796dcae0000 (by decide +kernel),
   replayCase 8 5336 0xc94cfb5278e2a0a90796663a4a785ac4c732c8c36260f98f6c45cb4971fd83fece6c3988131e88b02a1ae7564f07580a5eaff8fcc9ff1d77ecae20bbf87278ba5ff1c35bf6c620592fdb12358531ac92c446364e841da1b03f6c5858811486a60f51f7b63c55291aa180d42a0e631d8901e331ed8c8cde59184dfb60dc9edc583f8a707e7b9b9ba93c18434b07ac1e3fe421a39ec6dc88711c145319390a02337476b1d69c51031c0f5a51297475726ace59d684166a87790b285739ce07230f4161098ee6573748c9747104c2a415e1a877ee59fe8f059660a60cf1c733c71f88d70f491abdfd0f5ceab318f9712224ac1659dfb411f2335f97390bbbd73e0fe099b0880b49284e3fa1048bdeb9d57ee4c098411f970f9e34907fa390885886ed388cb125961393757a1f9a43d9d342b96bdcdfe80d8d0ad5e62ffea96fd685f411559a93ff91308c1ace4d3c35c5fd54aa7024b32cff38db5bdf2cdfdbdf26ffba59e6d355825f210568197b75fe8064f8938aa63e2af97065e03f0f0eefa298437ab8924ad249c45898b5c1ab8ae0e93679a4a4632466b7a85432655a316a582cd5890b8e5bda20a12305609e622c9189354806410c4d6b782727a77bf01e03cc52e6af9b31ceaf5b7df01ebd52573d134d833cec49df4d8ed5f25529a1f57deaefa4b82e249aaf648dc4833834362619f4324230b86c723278e78df31189864bc48b4d56b93a183237122da68e92bfe256a18e6328176c54dc85741de086535310284fe71fce0af256e41481e2ab6c54f917f6c191809bfe47018916e709e5427fd8f2c722f783c82610e0b79d118bf9c75bf783f5b7b196790524f914970126ba0f917b8642ec42d940bc1e41a482d7cf81bb31a0cca9791781ffe2376bfe21bbd781c86db196776935b16958a5a4652f38ad8b0351b0bc5a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c80v162 : Both (80,162) :=
  ⟨replayCase 8 1371 0x72b23a7953d4819fe4eeffaec134f6fd72e24427c1cb9185ca2b0c52924908ab209117c96aa94f2bf4f5267fd3d81a52ff8243ad52759280d0051024a59a1ed8082e232c44448c22f446e44985844637e56d9b5d429e9a03aa63547e9ea78bf4f7fa59512a3f4f0ffe0953d41d8f19ea6d7e18e8dff82d7ffc1860c83e1adaf529e183e61ff4be84ffeff402042fd3ca2256d63fffd2888fc1cc1ec3bd71242fa79b7d3c2614fa79859722c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c81v171 : Both (81,171) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c84v162 : Both (84,162) :=
  ⟨replayCase 9 1439 0x5942c791ec611e87f9a2e8ff3239c7f322ae1bd4b817284e08e940a9d72e11724d20eb5413dc8bf5cfbacecbbdf6e27720f47e462c7d3e2e0ab4a8b8088eeb83b2e96a2960abd5a8fb37bcbeee4515c41175d39cda160d61804f1cc7936d58aa5adaa526f429f4e59961c14469a5795bf9a7d382299b396df4e08af033672d94fa73e9cf8dfd9ae018d8ae4bac57dab30facc6e45a286dcc273e3872e428a8c385005eb53188672c14c2239000ce418d8a65dcae0000 (by decide +kernel),
   replayCase 9 1294 0x2ca1d4327880a02e820c6b6a2862bdc74348ce192ff327b8d1283e0d53ae5c22110a29eb9f75966c3a88bd47334333bf672343329891f66f797ddc8a2203c9c17718e0940c2861e20c7228d7e9cfa73efe99411a8e98dfb3a86995bfd382ebeb0f1029f4e599fa71870a7c6fecd7062d882b12512b222b0364e3ad45d1b51ca90f99151870a14cdcd5ef0a75ab022c57bf653141d0a42fe0df7f4c7b993296c4088c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c85v171 : Both (85,171) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 7194 0x30ebcd56c3ee6e07e4fde213871538381f93f819bdb142ddff24e4f2e56d8de65d87cada0f43656b77c3312ead96f1fe3307d2db1b35fd2d77eff7d2d3472f91448dc71bc5c33de9c21cca4fa5b81541294b44bddb27c9e5507e03e07c660da9c756ef1d4d62509ab71d6f16d4914e5fe6ae1f1e56caca72fc8e8101c9fcca4b63dd6da2b63b9fd9ffa5901138fff01e05d5b3e608a7f99768b56656e063b04702e08e6ada9b6362d4cac5b0406450bb0630051c13e963c9364ebf4b13e9675fa59c7a141611d6113e96f42f1f3b50bfc6b5fee0bc2783f91c8e6584d7285fe59fc61bbe59b0d0220fe41fd32c0b482535fa1482b824cb046a81e2ef8cd879248a7e65dc3dd6efa1370f57f7f3196d29904a35d8f49c02bf4bff0eb5e744774a660ac0deb124092903bb1a35ac13a1600ec502eff637a545e37923a56c17bdf47f19649a8ac3257e86438fbf45650e2a707f157f9e4cdc7f8c3f91f3ac9590f8fef61dc6a75e2257f5e009940024263c65525df5b0f02e03aa1f4b5ba99790900232ce50426744160f7e1d6c27810d6bcdc6b1b63205742104725574620d6406b61e409749617c9fb26198c11b06c203bd64093588cebba32f3a89eecab6ef8cc6ebb7112f3d284cac5af10fd54ad3bbc595a4a0fd2d79d4d8706a4cac30285fa580a12e274cfeaa1cd64af01e858e3d0ba93be885f1acc3e85fdd1f3f543c7dd1544fa148801192ab3a26f3aaf7e07f42cd73628eb59f03cd607bc5a401ab3f42a0a4d7c0fe85dc2b636a6d8dfced023bf83855755dfb76efa0b1ca1eb7f9e2cb29521bf632195848e507f4287483bf41a82ed042b64ce8dcf3ae66beac210381fd0b0675e19494c502e04be3810613a0ddb5f973f55194348429294d0d23f4cdd6fef31ff39b528c7f6c6ea76cf2c51f750f39de291c0efa7ebcb2a9772eea5b15a385a04291ff0a43a2a89cadbf9332ca184b073ddf19ed677cebe859d67c77870f7eaaa04c922777b5f344fdcc1cb027aadee4cb17802648ee615364ad25139583c7d1ff1f2c89bf747eae18fe031a3c7ccaa435b1cad8eb7bb68a9655218498eb6a71d656a5844cac602b4b0826542a8c7fe3e71816bccc94535c7192238578100ae50f7070cca6af03a9527b638fb11650ca1c0f8cf93d0071f2a5bac243bd18cd4e077571d2b8e4a2eda108008191d2d701beb25bef0311df44e1042c47793199666071c1ac4de291f78b1988506c75dfb06e1776dd5675de2a9d6fa5a96354e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v90 : Both (88,90) :=
  ⟨replayCase 10 11464 0xb2e74a4fae1ddcbba3a23a9867f479f9d9f5d58a9f9787d67aee68575df5a9fd4e53faa070f0cf3f48975cf5d7a3be512d9fecabebaa3615f5763823a9bf94579d67bb7ec1ed5f536c2950b710f46a37d634b570f947d6c51fd8c5a78b295d7aa5f4551f0ac029e3e653a234390bd4ff631cf96db978d321e432ea5c68f88a097c49f633ea653eac387d264ceeace1f6d3eb3baaace14f1f00ae4afafefd256e57c12b580459d26fa3fe147f3b7fe53aa39fab0273f4ef790fae677ae5a677d5df65febe7d6772a87bc5fdf0112d0f6afadb9f9b75b3f7f2d155dd2e229fd5f475ed29fed9e9327a3b9fbac3d1cd0992df2a9cdb217a3a70f8067087a779dfa4e1ef8f7acf5cce10f1d67deaaff257aecd3e958b1f0fae1dec1f0370017f98137c4e3db7541fb0a7a8380405b1df6974c79828efe4f3f70ec4c7606f27fb04f6dd2c87c05f6892f17da248b4f9a2233b3636f18e916dd099b3a607d3197b2f21d679ef3b676cbd870fd21a42007e9140ef626baeac2749cd1d67d273be72e5e8b20dec1d77642689062ceb3fbfec85c93ce87fffc331a076913b89bd24dbd89df3d73986c8f93f364593becca1e4f91ba4d53a9eac3ab0fb4c3f368e367a8cf1a0f8789dbe3be326bfbcdaf5f27dea3dea77561c74006feeac7d64a38ff0dfe01ec1f60ec2c4776ad5f5b21607b154b579df694f3ad5a9b4bed0b2160786ce1ab76b730f42ed580ac3c5c9592903caaa1cfde1b54bd76a9e3cef1f7adfc3667d0ce8061524010d02913ae956d97b2f2b853bae7fb37700f3926d2ad18775acc8a9dd465afba8ed612331f3f4c9f447d2e556b51e2ef36568773f1fc0259ea64fa2102abd75728686971d611f47c443a9ae525001c012a8cef597aee201a44aa448155990879c91d6cd22db381a557beb24e63887c78fa883361c2173f08e87e20b676b0feee1218168138fcbd84e20cd87d390c539eb23af63eba9a207d173f75375b2b91a1eea6f77e5f7d61ff77c4165bf37db34863ea67d4cbb978d12aa372f250d2eb5f27fabafd4309441d4dd4c227531725f537d2e966cf36ee5db3c96fa29206472b9f52fac709fb34908dbb7d4419dc84ea9ab7d11100b50d1dd535367ccbdedaf67e7ce4ebe5e4ef270bd9fbd6d3aa6f9431b89be0aaa7e13bc44c539dcfab2cb2aa6c9e846ceb4760eeee55027b0bd6249eb14fd60767c7b6f8754cf4ff2793897c957fd278bdf4591bc9da73e4c4da34a960f0c1d103fe0ea569692a5f36d4ba43c9d72714efd17116ab83bf2031e6296dea62ef0c054cf5dd29e4a59e73b8b3865e75c92ff757e6fd44227fe4686618dfae697e571e44e7ecfd10fe537d68417ac5f4ff5c47eddeddbeb3bfc28fa9e85d527b96353a44e3dc523fa5d4f6a9f3d0fcda7936814a64e81a491cd90ed30f34e0ee98cd2953279d20efd64bd439249ac714d4834db25eab6c9febeb49011ee4b097983702463b3e442709ebe60f301dd57109d158a2b3faacff5da90517498a46d9cfd87d57d2cdb75653f1adaef306d6a12274c749892b93344b16db46a5924fcf976bcc02a4c5b9624b40f8d4fe93389eab82a5dab240d2e9881bf8d10f993077d9ac78d478a4e788f070b74d4f55937352a392dbbfb1a183faadcae462a5618a97ce746fab981b0c1efa8fbd5cbb041fa9bd5dd4b46ea77b5844a6c7eaef57602f53219e9d66975cbfa707387f70f725d6907b47cc0dff5b42f4f3ebd5d233c4e78f29beb4655efa81e5fbcbe35c5383a16da417d3fc6fa7f8fc6afae8fd089e70f5cd05ca6539f5e731bebba43c8cdb414fe661f4452f175dfa997d3ca117211cbebd9fea6d04c7b3f7c04c397b392397247b30e5ca0e5ca4228d87d30bafd683624f7d2ec1b8777b0bf9e90b64c7d2ff2c99f4e7c9ce4afa37939f5e60311f437d78557f6788faf85b742c527be9f47c307bb67a33935e2863f8c1981aeff170efb3c423cc72fe4ead7909c8df425fb587affaf977d2e23ccbe9e72be9ea08c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v92 : Both (88,92) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v94 : Both (88,94) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v96 : Both (88,96) :=
  ⟨replayCase 8 977 0x165fd627d33e6408512907fe6682879f002356dc26830a1299ccea56d52d338a54a6489b6a67cc91322bdf5bea363d7384f79827b10aa1079f23ecf8c56cbaf4daebca13bee98f7e983fcc8c4a03e6e63ce7280427f5b301ccf596eef5df5e1075f0d7a6f7c17ac87eb5c27d74418733afbbab94bd7599dc799020000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group0 : Group batch0 := by
  unfold batch0
  apply consGroup c75v171
  apply consGroup c77v171
  apply consGroup c80v162
  apply consGroup c81v171
  apply consGroup c84v162
  apply consGroup c85v171
  apply consGroup c88v90
  apply consGroup c88v92
  apply consGroup c88v94
  apply consGroup c88v96
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v98 : Both (88,98) :=
  ⟨replayCase 9 2845 0x39c88bd8820fd2f9edc0f362b9b1130acb0bdb5b81ea863a61ab9c96ff7303603eda5176bcfe3b00c1fdd7fac15f490551f49a9237eeb0c6680fb18d98fa5f9f980d808ae6e931c08ef62a508cd9f58653f399aa35bf7b09632211992d2e8414751b1d30d46d1ceddfba29f1c0da847d09e6d36f91928822119b8c063684df35486e2657cd3a0490737707dbe4fa40ce57eb53ba8f298fd25f481cbb0bd181f58b9f36df510974a23c96ba5e8e5fb26baee4272f94da19699faf7e8273f4bcd0b184bf5439491eabc96baabb0be4b5c68f5474c4423b3ebdf56829fa2922416a73545ac1dcc1608bc11768bbf1fb2b440fd73480c2d607c02e5072617c6cb186a06b55dce9e58c2eea34a9586ba7ac31f25b432a63ad91bce7a78c935382ab43ab95c3e6dfbf901ffcb73fa5f7f66cea3eea1b88a671bf0e5eb8f323568699d64b29fd2093970f9f39f44e4be89c97e99c977a07d09e6d5eb01fd61d09d31e6432ce7d240000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v102 : Both (88,102) :=
  ⟨replayCase 8 1992 0x560c23daf93ac9b549aaaed99075608c92b5475daec570735b58e5676acc689598fe06acbae5841cb02bbac25ec4ca88393684130260dec4f36242ca62c7c94c7a25ce545d4fe0613e07cd223cc1a2f0f067cb10ce1da2fb464ff1bc9fcfd2785a84ca88cad3c26bca63305c1a420b91aba4027ac272159859876b0a05daae54554ca9247ef90b8732430b3998dc997b04f78be267e3dd3127a8af0bab87eed9eacbd2138687621ca87ac7a4d5aeeef5aa42979ca57b25e8a561588e4226a6f2e7433531f279ab8de86a6dded61323b446b11db107da2630a6459249ab0c2e1632a097632a491fb6d8490835701b8daafd97b2bec49574204c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v104 : Both (88,104) :=
  ⟨replayCase 8 892 0x1cfdccc946ab9c71e1c5f6b2353ed64a1f76082946ab9c7ae55d7eb5fb4ba8f4091f31ae9794082802abd1c5f1afec2e6648e901739775cea463382fbf3101c77dd9bb2c1e4fdc42274b247480b868cdd9ec6682f5cf10b19b57288ac2e7400e801490158e295b0ad9c07d562b5a25c20000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v108 : Both (88,108) :=
  ⟨replayCase 7 910 0x196231a7986078f2be12d8f16803ffd9fab957fe138631e7b3ef131e4e5a298f963c700c1c7a3e0145c42211f58780670596c782395ad39a5a77faf173f4f4e3bfd78bd9eaf29c033e754f80517108fac084c27e4e5b1e0ce883af9fe70f1e0f1e0ef131bfdbfd0c0c44616616c2592d6c540000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v110 : Both (88,110) :=
  ⟨replayCase 7 827 0x72b9c463e8a85ac3dbb63d3d085960fa783d6846206ff1bfcac307e216105c477cf933ad87d67ffc043638c25ec3fa230fe1fca678e5086329fcf9d4a7ccfd4bf8e9e7684319afcf835fa13252ebca1d9e2857c3eb94e5c81860cd4cb56c8c3053ba10d281ba10c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v112 : Both (88,112) :=
  ⟨replayCase 9 5933 0x17185aff27fbb03e8ee93523393277c94485e13415af3acfacf09b68f9e3cf8d7ad955267af1af97c218585484c2f48d3cf09dd553a4e1e0c46d7d0019c3f780423a8201aefb5ddaed4c836084baec9e8e0c818d2ede05ef1c59aeed5f59d7bd71aefc01affd67e31e08e7e6df445faed5f59f00f6afacf807ad7ad7e09b21d755cf6af6dec87047d112dc9926369a7f3ac4c9fc0daefacf4c530d897eb85ebcf5ff6d3cdbebfbd9cffe8e0fb783d668577e80d225fab7d1c15661d2e380073496522e6ae08f36861d80072f26d71a4c3d9346fd237451ec9935df60dd1bd9bcd8d021be4188c74e23e60cd236d97b5cc0f142bd27feead661569cfebdae5f1001f49c0f3b7ef0802b4f35802aa7347851ab5fe4ff76447e14899afa387502911a3f8d238a8b11c4d11f85b733ea5a8098791e0868583c9e52dc69df82084c3c522911c3c3a83a4cbe1627d4bcfd49fa3941c0e00d93e7ec46fefb69e39dbf7821cfc4f876aacc283d5ad1ddd27a93a3c8d33e65efb45b4c7929fd6eae03c49444591376afe16bb5f44759c52dbacf84f257c1b81748d27d2775fed1e93b839b37ff367a03f446e57fee22d6d779aa03fb4a016862d91bcd34747dc15166428a47d27e80f88a19e13dff9c3d6377ab920fecba439428e800f90b84e70e79fefde7eae7f783b6e0fdb4398e53bf5ae62388effebbed740223dcabfe44263fa95a12532521d67b6f3b590feb849dff92f427a4b736c86e57a0348fe34398e41bf5ae623bffaefb5de69c31474c7cd1aee23eb3f7cc4d30d4930d90f88fd839c325f59e91d7349ef8a1feeb75fb4d77a4cf406d7db8e4280447f11c0371e61fa23e23d03d6716ee3e76eb3ee46181aaf89c205a9b90b4ed21d1e83f957aea1bbcd605007aa7a8f6bdad1d008135a43e88a79af7d1af5b6f5a1c51d1f30c039a38a3603cd3472b1b211b7ac709bc6fd499484e3a6555653b8172204d6f15c0fde1d0114f9b62ce8481f8c623f495d755eb4f46caee57a00392bc370251f28ebb53fb6116bce178860000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v114 : Both (88,114) :=
  ⟨replayCase 9 1196 0x18aca62691f471d188ba26a315b33ba35590a7a19febf8812544232a23849259b4e20aa814f520192f5e75acaff61f0975d463cfd924f3f5da5ec1486487a7acbf3fdb319e3a907926bb96cc6ff2772bd3d1ab561375fe942e7eaedaa815fd243f47146bee243cb2e1f47453f0a7da5580585f0e367eaf9f97cfcc19cb9d08b2e784256a72e139872b2855eb05ce55723572c104c0440000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v116 : Both (88,116) :=
  ⟨replayCase 8 134 0x7f9afeb21fd9a2a942c1aa56d4cd379e840000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v120 : Both (88,120) :=
  ⟨replayCase 9 923 0xf1ef3f0829356a460ab9560896aa556ac26821e2af1f7f355d26ab30a75eae249711eb24d45cfc26174942bb42b25f5d35aa585d45befe5e00b948c79717285160f59a8985a9950347355d508565506cedbbca28ba7bbd9558502abab099555d75925feb0230b30b20b30d8ac35284a16384dda0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v122 : Both (88,122) :=
  ⟨replayCase 8 428 0x15fd2497dd14e60df0efd05e9261478690781be82ce07c4dd319b334f8d526146a45042bfe23dc8fecd6079a5760c8f8d5cac899cb00000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group1 : Group batch1 := by
  unfold batch1
  apply consGroup c88v98
  apply consGroup c88v102
  apply consGroup c88v104
  apply consGroup c88v108
  apply consGroup c88v110
  apply consGroup c88v112
  apply consGroup c88v114
  apply consGroup c88v116
  apply consGroup c88v120
  apply consGroup c88v122
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v126 : Both (88,126) :=
  ⟨replayCase 9 3137 0x157215875142064a21638e22e82eb6ab424922fbfe8ad416abc8aa1a9e0e980d07e78353de78c4de788405f1bd01e7ed9931df4d9b49e941a4bd3c3a89f1023917c287281aa161fb78c3385c7b954e9d79d0cb2d512508eda134c0d23823363430f099bcf138b9e9337f032a03831837e8ddcb8353ee1d682e8de7e298359698a7e9fedde9841608575935ca228565925c68148752887a18a3fb45f1f68bd5b7c1cfe6c9d2b7679fbb2d45e6c9c5678cef487da2b9523165e1a04297cdac3fcafef53a886987033078b4b4f8c31015232461b85c83cec77c3fe8638754e981ef8ca6453d83bffd2790b6dd45383db74987a4d1464448a4ceb43f3a740301487d2676b9aa77a21039e8661749d5b5e0899c0511e91d23548c554e0c3493d8165bd1d753cda93fd23440b8f4b92653a633b4c4a6edb6cf0bc839dc831ef88c28908761f410ff7ce7049f860a0624c6ea818c47e0cdd6bc8524e976122a8f87c0dfc59dcc52aea4f9c60a10e1f18462429ba02494e57e802cbc99cfc29b2a8ca7698f3699336d6cf9cfc0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v128 : Both (88,128) :=
  ⟨replayCase 10 1006 0x351e0e72e3d72edf1ab9fb3589c1c752d4a856d94e70730841542704163eadadbd2590baee11d27eafd5904faeb5fd06d08f4955311f49c23c6bd79ffc5aa5773685dac6acd18e1061b31ddc76e425c7fb02fad9f592b3ee561a5119fd667f59c47e921fe2a8e4feb348711ed6e5ef4945b1b39fbf9c8fed288ff606f3280000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v136 : Both (88,136) :=
  ⟨replayCase 8 1036 0x1cfcd4e26340fb245f42e5ea93cbe743187dcfb3dcc9b9f1cb9b590c684ffebe5f11ebc3070b381ebfe007e9d727b5b6620f97ce45c4c9f1bcc8e5c60e752b988028e4611ebf679cf277d750c1ee48b88fb676ccf3c50044a2e705e3e53482f97beba52d67b42cb5ac3e205d111d1f5b588317135711c9f8d0ea904e60bb3220fdfe0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v144 : Both (88,144) :=
  ⟨replayCase 10 6104 0xe170cc880e98487008629bd0edb0fce0973f4c933f87508d259993682cb0dffac21e8d3ad667eb68d37561eb2d92a67c9565afd0da589805076d88ff9912e704901d96ca7eb3e29ae7f98eb099ecb250c24825f91d892f4f4931d67728700438b521fdfd6b11804f5f7f2387f2f7f47c5e86378d220ea958775c2b53697b272f2cff43ff78318634fbfb9c31a251a4d096f9a5d6a97097dfe95fa4a1e97b7fb4c7eebd31a63856f65fa8636079c021b67a1267b3fa634573f596cbb2aeebc6972a67b3f0f2572ae507dbc97a112f70851879ca2b24e56721d661ea949c85cb1f7f73f7dfcc2232ab5abf14e289c15921f886b052707ce4a56e51729d93b2c51dca57bb8ad352eea59774c20db1a469d757ebad619eb88d366fdbd14aee567255ad6157606b62f61cb15a0587f0567e396121a39db7fa3462346185a2962acf9ff6e985975970b1f4bac3ed6b9616ea9c3f9d82c3972b2efc558bc54da51a676eb3d7378bb073b6ff469d710c6b9bd9706f139c688c68895756567f34d80ac67c86e8769711291ab10d0f23203ab3685fc9344a34e42a41f93e4adac29f69b0093669d52d16c3fbe0b311330e42161f2b24172c26ac8722a1c84973f6499c2ac9e95e7ee22ffc577ee181acc73f24dbaa65586234ea988234d05484f7d52c2b9e3f98468db00a1de4a9ad1aa35b068d859242ac88e5edcd1c31b0b11d9649cae15e3486528d1ca2bf16aa9698cbe9299b555acb2ec2d0ca50cdfa87124dca3c6011f54a33d5ac6158d2ac87eacc3eae0d1ccb1a468348a35c7d52e46a2b0c17728bd75b750c3054876b1cc30e560a4afe01103c11807ae72323de3ab31bdacac79d7d9fd53eda691a6a1c9387f248d1cedbfd1a313d3656ac590efdf3131384bc9a0b24ae53d273275dc69b571a7f03bd165974d76127fb4f67bfd0d13c452f4338615f97b857e5ee2d57acda6f9f185c6fdd7fbadca3b97ec92aec24d12639f9786634b66e512e0d62e56426d0cb91bff00c33ac21956cb6424965d71ae51ac939b2ca3fd749cfbbf75d273f4bdff68359ca16595fbe17b58939720000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v146 : Both (88,146) :=
  ⟨replayCase 7 862 0x3960e204281571b53c22166c3f7d10cd813cf31bed5dddf256fa74007d1cd7c3b94c2aa06e7f2b0c138f5778b0b1c117da4c3038804811541a9c8649faeb75cef8677fbe36fae85ecf4456d7eb0510699b571e6c2e34095ea12fa3864f4718a5184e40aed2e6109501939f8c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v150 : Both (88,150) :=
  ⟨replayCase 6 152 0x1bd8b3548de4e49caee5ab9fae8787fed25ce720000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v152 : Both (88,152) :=
  ⟨replayCase 8 1038 0x4446164bc03b5e4626743ed1611b098a358455a351ebbb94c4ee838b0534277f78407aeb34e84a37427cbd01ea544845d6444b9f60a1f4be80ba8a7d2f9db7d09e31bd971bcdbddee7e7092d76ee32ce5212e92d80585a82cbe7a4c504be6c3ec49df0adcaf9796f472e246e57cbdd74c7cbc88ae56ff89ca4e6827290bd1ce52720000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c88v162 : Both (88,162) :=
  ⟨replayCase 9 2106 0x395888a8b87cc8704f606951d08494e3d520c94ee912c49dcee015c8c71e902c26ba414925a121fe0655df2241b365cf553b567749ab34644542704f0c01e2740298997c6bf697f31e30d0214963f89fe434f66a357f4cab9565961596b5987faa4e69475ac45a596b591f366833192311812e7c6a8a6308fcc0354b3b9e5e30e01daf9df7a0f3f8c0ef4007d1c5f97bad43d26a1d5210fa62a41dfa9a077cf022074cbd67b5e79df0bc0074ffda246cebdc87aaa727bd7a472f797f255bd7c5cf5531f400e9fddee80436c027e1f597f320847a21ec00edd0444d99498c534fc58a3f90beafe4da0afaddefbb39e1a447fdf3e60629f8a52f3006f6fda2bf8d7efef8f829b1cfc0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v91 : Both (89,91) :=
  ⟨replayCase 10 8710 0x798be932196ab344f1e28f81b101d160d1a0567b4e757e558a3f1d23d9ed3cf4da7b0cd2d98a2e718f7daded6e0578cd33480afc2a639ecb3da6e5b535825e1825cfb6146271600e3dacaa946dc3dc563c98a27a16696d993ef4cb8d9534e259a68b62694fef4833106fbd3d7a9ba7e064b9934998f6c0185a9974cb4e89aae8c47aa963d4d5e942d2a44e9ad6f672aa80c0949ef4cab3fabf7a702df0b4654d3cf5f81ee2cf7a67d91a1742fde938c09d35bd1b7338154079214568bfc0e71eaee0561f0b820eefcf54a80945828cfbb89f82b0660be7b70a97d90c5def082b630aa13b5b332a6e942280e9423471f49a73ccfb3e58d9f683567d9fe9be227304563c23a4eb4fec4ab0dd3f3e445e7b9f189f27986ed1c4ae55eade5c8f3cf78baac627d82daa56aa2f9ef1798aa82c63a4fb45b05959d21b86dd3bbbe7bf24485ebd2e5cb556a989f67d4dcd549d8c56aa26ec27f785a3dd8b555627e122cf6e9a16e24f8527af6aae5ca0fcf6e89daabd345fb955cb56327bfbc209d92722567190bf92517adfd58ab9e9b57b317593cf5a1671a2e8ca7cdce668f28fa2f6327cb5338d9a8f38c2e631da5568ab7dfed97129b9c75bd194d83175cbb52e6046c5f38d8d811af667a889d3624a4601d22af71418bf625c3a58c79c3606863f8c1c80f72d38c1d1cb45717685d2d96a05b82e695a30dd28c6c4b0afd269b49ef3d75692719e72d534e94ad9ac5d66a7b82d34acff3dde472659404eaace2c5e4532eb42b0a0b0aaae9636f274a53ee9481185f65b5a97cf65575aea59e75aeb55498bd473d29c0ba172d521e102b852b4065c394b757c74c2ee0e5cbbdb973ab69b54de97cb54dba2ae3175074adbe16e2dd68c2ce59ba2f5ac0891e507d5d72dd086d95547a35f82e0b607410f67230d6b3a99ca79714a0e7d9c58b7ca26aedcb138eb572c67a2a79eacdd173e135ad07ad55aa89b00ad9b02bdfed46acff1e1899736e588f36bbbe16fa3cb7caaea6bd12f23a748b9517f46316f8b41e7adb9d6ac583186b59f27ca6d8b9ed154f2d2b96a8357b489f02fe0b6f95d6fe10d460f3c015f67289e17e055628555d0bd98576535bd16c6968c31726c6d7696c5d45d0745e5c558e94dae614574b7775cf9ed5352bd5b4ada94dd159c67cfa4dc67a9f2958f67da567ccb57654ded627d1f56aa482a738b67f02aac5d3fa99e94e9127489b3d2b3fcf73da6e4d0de85729b49f15f5d5213eba52a5a40a5c5b3e5e986d3a6085f09521bb09dd974c5c5bd3e7b85af1ecc49a77a6ce5d6c5dfceb5aee2ab3ffde04fbc1b3a47b3fde9628d6304c7aaeb524f905bd338e09c133e4ebda5badb8a468a784b412a577832e51a5608a8c809d55e5047971704f8c1b177f3abd39706e8e9eba57cf77c2f4b042d9b2a85d4b992025dff5d42c7b3e7bc683fc445a667cd6ee08d159fd34e7f4f42eb59fdd3b11ed6d6b68e7f4d822bb8aaab631455374f3dc85ebd2b8d6ac2b7c1471b9ca853edee7a9f20c48f413e2b3aaa0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v93 : Both (89,93) :=
  ⟨replayCase 7 763 0x4ccb11406425106c2069c220f5cf6085367f35a7a0702520de65cff6909066da3b4e128cd3940f9041a70141bac0db0dfd98ffdf48f1cfa304bb47c94e9fec673c621784e3ed1042de2aaaa40c029144b000e2073ecfcc6e1895cc6462f24ba0000 (by decide +kernel),
   replayCase 10 7298 0x2665ab3533eb66d9368ac70d9ea4cc72683eac75b4077b47ec1f42e8e0822b0732b5153a979d40a0897c4826c459402dfaed0e77ad4285b28cd642b0e7750412353d612cb1ed44d444e82d0f47dbf0acb355ad252b125e62742ec124b1101136ab1920b12aa473d93155edfdd8216fe22d439effddae71f77fa096268dd1da4f46d42a24eaf56b55bad5ffc907400f75942200a5695a02028bab5007a20871c2fe69a3a33382075d07c9ff4ef42f9d4e6c7f8b2d21e76f5dbf21341f9d7cebfe31b55bdf6804a120d19e86ad63338f056a7a844007200534709d7fd94f53891d439002729b7fc9fd9d191e28d3c185f416876da1f7fb6aa9fb458fb34686b45d05b3540742d2a16d4067b3a58a01a605391a0280cf6dad2685857e033da18fbec1c9f937f01fe5df47cb0d0e88e2e6c18576c51cb44d2769223479040eb93da00fd0e7e8f684d0f26d4d98d0d0ffb928ffb07f6e2a812b3355fe756d68866c47cafe75c6f86bd0eb2d585358e41a3b4955e4de351b555c4d42d0fc64394fe9d4a9ae576ca727ba1ad229f6ce1ae57de374c47ee5a5795fe9df68ebc9f71bfebbde458cb61caad20803fd316e57d65ea0fb054f507db24007689d795db6b3e32fa74773b03ce96d47f60fd8223f5983867639c6bce19c47b1ccf32d3e2ec576fbed37106d1c8181e75a9ece3807b90087d254d10c249b3b6e7381ac2a9a45c4c810d5a99b7b44122c54e2450381d4fcca805d7723bc26a9eab42b5cb4e10cb4b254d314b32c85e039feab571c7d67f6cf1072f9b88217f59c49eacfa1f26b6cdfc952cfe073c7b5b107d0ff4efd25419d673b9941fd25b29cf4cfd24cad9bc149de3480616fbe6f6399509d04966f6360fe9dc4023858e002a17fd8949219619e65c4c90e434bdcf55fd673a7edc75e5f68f09d097d39eb9ea744a74c7003119e6de6dee2e5ae1eb36cada929dff3bef7808612c2facdd793f1c0192f1d6a0facc7f81a9418f86b868692d50b83b343aa9a72a1e3a224a0ffa64e9a0f580d433634b9a810cd1bf8459c35338cd1c74d96be2b5006d41a3dc249198e8554c5cfe51c9492d4fa48732ad4eb0afd66427d67b91f59fd25380beb3facd060aa90a6a9c4b7ff61eb214444bd4cb0ac1a9a2c9a593546c09ad5e1caab96e4f129065ac4a9e8cab3ca8f3181e73595c001a74ac2a5a6a9ae7ac9ca625217fd0e87ac7ee62818d4ab298dcca8352a9635820337a8966f3366245965e7b7aa9a91a9f93c9c6e516bd90b488c09035efea963d0ac4d60000 (by decide +kernel)⟩

theorem group2 : Group batch2 := by
  unfold batch2
  apply consGroup c88v126
  apply consGroup c88v128
  apply consGroup c88v136
  apply consGroup c88v144
  apply consGroup c88v146
  apply consGroup c88v150
  apply consGroup c88v152
  apply consGroup c88v162
  apply consGroup c89v91
  apply consGroup c89v93
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v109 : Both (89,109) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2109 0xc27799e0eba8de1894daf3e995af425818d896f378fe25ff43fa1c84f1f990649014d3f524d864d3f5276460d3b29608b26da3e79d9a5a5c223496079a6c0fd5d26dddd784b0a432686cb43e64e8b3686fb07b399a16654af08da8969b7fa8a97ae083a254534d7da95a93669971a9b10668645a85c5b5b442666c64f1b771f1e269b7be8d867df26089b0c42894ff41985196ee910df13d94fd17a994d79125fed79e391e1ad79126bc1f8e60dc97fbe94c9bd232cb065352cb9f5dab497d769ebc378e77196aab69984f4318926e3893712dfeeefaa6d1d59d6b9be8b5337a7da0d0ca5b2a4466e42aab90beb1aac66336f438b2744aa258e1e5d3bdb233c896c890a192e7220000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v115 : Both (89,115) :=
  ⟨replayCase 7 144 0x1e3f4d59f493ab05328b65dd1bf49b983408c0000 (by decide +kernel),
   replayCase 8 637 0x3c7ff49a649f6906d9694d8ce32d8c0732d3f0a78ab96a7dda99f5ead9d40db2d63efa4db6ed52bdbd75638cb2730460b3f702edeb0a102b31a3466d979fbe6602755555f67f02f9d776b8176f58fe400000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v119 : Both (89,119) :=
  ⟨replayCase 9 1953 0x1021b45d4d4dffa15dfcf54de96cf0e91ee78f1fd1741ba78fe4f92e77c48f8586d68a1771ffd8c2e4d8c46d25d7c094d6ae70d1ef8f30de1be988e83976e7e95896a27c4492a696b97868178c188e621782a9b98b11829bd2c7187244ba61e9692371af0c918faee829b2025dd2c0d2cfc747a89d16a7c7a2c6943d0de4ea0e249529b1ac09c6fb8f421313130aff00c47bc9e6c3e3ea1f8b0f58c02294399a98f8339683509e3f3f448573d71b5ce2b3fcc368b9f5454d7a27e5ffd8c9d4512a8be26a102ffe32c9d66a625c325c84b39a342e5652943f44b9e7c49c8840184ff1f8701351c95241f4785cc8ae566ed46bc0a040000 (by decide +kernel),
   replayCase 9 3127 0x184192aa6a3daadf3a2cb2d964647ada819d2a13746b3acf285cc26e8d1598b2d7c07c838b5443434d6109d80a88221cb07dc5e0ecf980857c428a2d7e296a18b8fa00688de23c25d03780ea24685a8b51fb7064a2ff69e5a35c4bcda1b2d3fb2d7ed3bf186bb0be15cc52a4d32ef164d2e998a549170d7164f24ee66867f48b4d63ecf06d59aac830982ed1a17df4b517d8ba6a7022198901db4fe75b4c390b276ce46101bee3a16fbf4449084e134c8be62c9f0748e241e14d726a096ac42fc5cce81e9d7ace1d02841fbc0b64db44b28720341e53d9855556ba1bf6e551545423a81a88ffdb8a56a421c81d68822ad4fa854119426861132ca93f2950e86a6a25c9df75f683c2fa5a22e19a6b4b53598af8186a3dcfcdd6ca8f79b7a1e8cbf1d024b29ecee9d855a443f5df4ebd680c34269988945e96d2945ff24cb4f1c7c6897c2ff734fa811676b5bef45e68bf1f80f933fec5fb3283bc2ed90909d0cf17f5f099b2d4b2f1af9fd786beb7efeff92ad7c67787345bf8961475f09a7344b19a242e9db900000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v121 : Both (89,121) :=
  ⟨replayCase 9 1632 0xab613bd4cb61a39bbe34ad4538a4d7412cffa66ada2b3ee8ef1ccea4c7da5727fbc624404f8256a4a89daa0bffb6de836ab894a7aa25ab4ad70b8a30cb4d5a5ef9a56057da704a5f0c4c2eea28bbe1477bbeb1ad545c95ae95d39e399a5a68ead5d79f34aae47c664a88138ada3747529532e4a9accd455341a0dc44fe4e4e5e9a9ee9a9f63d5a3de1074b39b9de39a6b67275d9c744fc720e3214cd06250f3e4542923c729ba0987e30e3c5abb0e05e2db7d72dc30c72edbe758f18c9f34baebd47b7927175b7d7904ebb380000 (by decide +kernel),
   replayCase 8 1381 0x1b26c010c7d972c952f96be9d02b3de5afbed055e4f002cc52eea265258aa842b12be59ab558f6ad504166b2fb564bfb4d05bda249ab78f792785bec1fb3fec1227a3d69d2b9d414c244702e87d25464915cc909f7ee8761dac555e1962d92be19efdf864be19548b78e7c72af2faa459513255b9b929bb47fea809f8349a37a089a3485ce0cbab25a03c720a3f7f15d0f40856267b49059a9122a4b325228b307a497ea8898f0a4b329cf0c2c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v145 : Both (89,145) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 2707 0x6409ee0f80fb2257871bcd539213c780d61866adcb0a1ffe3d6434bb5bac8735a56cbf872d44ce45bfc927ee71eb42eb10b743ec1be9ac8a80d6a910e60be89355944120a072574b5a512df590535b594d7c59c75c65dcdaae259daabe81e64bfdc6f64b37d43351545a65d07bc1d23bc168869bac493a7d83e03ae7992a1efc668ef7ee0ee09792f1c97a2f92b8ebf96f1bf8cdb2c95dfe34b49f9d36d1800d07f71baca4ed3b5f041d326bcf8cbb4393b8eb59727acb727f0cd880e4fe607f309bc0ba67b2234b4deea50d83535674a24b7a76795fb4ea74f8eaabaacbfbb6f4e7807737e87db56df70a71ff6877010bd3c6f9a28bf5671d5f0f56217a4097088c0daafe1bbd3d9105e4f3d7322c8725f9eba06e1b08155d26d5519c34d59d15d06aa732a88a871476b90d47c0116a1244e8824acac84adc6e9ba66f4fc7fc6e5f1fba209d4c14b8729a6d9838dfa23ff460000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v149 : Both (89,149) :=
  ⟨replayCase 9 1137 0x2eb2b91e95889ded27c6d939d10c5a082d5b93da1b4e563f787c8fbb193dd29aa29075fa1e7b4dd29ac8ea3643f01dedf56294aee2c7ba392514355e993e87043763782fe414d8fddadbda8a78854a95c8a4d935572d8e77a94f8d407fbe8cda562413cd49c54d0e74e03ce57b8e355aa3bf4281a69c1c98efb8ed2c6defbdfbee69a6712013d0adacda9f80ec4a60000 (by decide +kernel),
   replayCase 9 2445 0x2eb3602a9e8b30e9d3c57bd8994693084b92e25393265274227dd5e124a351ca33a31fb8ff7213f792bcf53a30766275c8fd114f833732653d1759fab1d13acdd683d6568bd5989f290d4579e9a0fdce9d209de4b5ed09eaca614cc0e8ad313c8bd5991cffda6d10e6406476cad6699b2cf084f2435674a406fa27a2f2d12b304b9a9196844d275a86b34dd7d17a6c0ae50a00757b455380ede13ef075fdb877445434ff441146bfefa33695fdc8d3418bfa3fab0cc5674392f7b3ff25f59b0ad29d9cbdf7be9da6337b34078fc1dfcf45f27b359a79bdd4ca269e0c754f8cbb7d8336a7baca8ba172d0e4c4fdc9cca78866398dfea9cc973e7b91ad9333bf127fc34997be833353bc29833c28cd669e6f4f39640f45aaa7ebbce5f8a7ab05ee4c909e6f48998230d0da0a85a51ebd0a0b3c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c89v151 : Both (89,151) :=
  ⟨replayCase 7 210 0x7ca0adf0a1d35cbad7fc04d48273eba6ce26e834f5aa6eb1838680000 (by decide +kernel),
   replayCase 9 1348 0x1f283aa79a27dfb3e25678432d44bc649b00edd66812aaefe2bea4d8265961557652ff30cabb2caa72e159096ea2a9946eaca60fb3d34f2d7a2d3a1f7153b769a67e68bf00fc0704a79693553f5221de2cb5dafcd19a30bb0ccb8c89c494aefe277e37f2fc5fedae61970d18565c4d9973d16a94c23bafe30f45b34a32a61a5292b98aa7d912678e9d21c097669bf145fe0334d94ed95f8e9df96b7b7a77f01cd17e3879c58ca2fbc40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v92 : Both (90,92) :=
  ⟨replayCase 9 2801 0x161c0177d61cf63ff27a9155577cfd4bc07d67fb69df9dd5539ffa63cd3d67a47dd1fd3c0bfb55540b3195f586df472e52e66b1cb966302990485c551afa2320a96092c198cf8d61f7d759a8f177bbe193b18f4c2e7677b1de88522bd7276777c97b2d1fbbe1eddb8fee3e41ea690172fa238c7f64986fa3bd624a38f7d6977d0a9c3bd64703d65ce0fa7d1d2cfe01eb23a9c48ec85d4d0ca1247537383eb5c0c5d4cfa26c8c3e4ba247d7531235baa7a1bca8097e593f3bbeacb3eae5397d3fd5433b827a7fa072efa3dcc43d5876775cf39edee173409dbca76b4cef9dd0725215caaffde3c00ab4a4e93530d91a15541c9cecff2f3a8123942c779dd052de6bf3e9c9e746f0ff9de213fcef409c7fc059dfe023f3b9fe77ac73a410f3ab08239379dc74ca5d31d56a53fbe9cb27f2cec8a4879dcf846d93bd2885ba4d2a44acf821168a4a028924c0923c4908cdf9b107345b92be86bf2c8c4bbe8dcb20000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v96 : Both (90,96) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 2355 0x5941e437d6777bbdc94b4e990db52d7b286d35fbfa68a5a747dfa9c955d4955b701f9dc6faac01837d271b3dc14e1f4e5447e7cf5ae9a7d556fa6de4486865a89ee852d35ce9aee4c7bd2d90d0a5b4d3ea96eb37d1e28db3bfb78157d639dedaa9585444bf24eb817a4d4150a00089bd02bf27a196f5a5f9d682537c44a137a002228a562f7b6d3588b58a84d667884ec2dbcb1d99ccdc0dd4a181b1155f5c0f617d46a080dc8a3b30351c3e92c87e6fd48a1aab34a206d9088a1873a3ea23887d4d301098c8ff94fe537b3eb3be427617b06742d1340dbdb3b67cb43ce8fa2747bdbaa1b37e5f8f9ed1713017a9ba337ab7abb6ce8504e8f6b2b565319ddedd51d8340e6711e01fb8c067d01bb733e8f2180033e8dd25d250d7f4f1c5c61749085d7c611fd240000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v98 : Both (90,98) :=
  ⟨replayCase 7 1200 0x1ce4db74cafa608ddf5d6a32f29b0df3bae461622492d1baf9dd8dd7eee0e6edd32788d0480ab0c1c96d1abca556afe1d861bbea2122510ef95d07d441d31bf4c6fd2474b676fd46f0c11861359befd7adc892f56bff072e0f6d365967d5d088572e14a0962adba6c2f0ad31a612387be5c8690fdb4db5def97e0174065f94da2c92496fd2beb23bddab7ca639ebaf7d6eb3eae82cc2e0000 (by decide +kernel),
   replayCase 9 1909 0x39c9b0c05947e53deb2339406c24b563a5df5039441471d1b9c4da52d47b4a5d715194e6127d2c9315db762156915032901beb88846de2665f4c44c9025165f5e3a650fe8ea93dd1394c7ee89450f1675a25ecff57c4c46194bd9ecf90226899bfabc1d80db4be77a8e37f1d0d67d24725eb75903b5c44ca9d289dae2fc8e26635c366e70db2d518c676970123b2d3e768189bad74ebebd9fea3673bab3cef46f434834a2569f29d6b2891f5ae1a21afe72ba7746933bf564f1aefaadf5fdc328d085fee17917c411d9deb77d0d24a26ced7630f0df4ddecc4b0cb006e730f64bbc8dda75a7a8ff543768c00058dc00000 (by decide +kernel)⟩

theorem group3 : Group batch3 := by
  unfold batch3
  apply consGroup c89v109
  apply consGroup c89v115
  apply consGroup c89v119
  apply consGroup c89v121
  apply consGroup c89v145
  apply consGroup c89v149
  apply consGroup c89v151
  apply consGroup c90v92
  apply consGroup c90v96
  apply consGroup c90v98
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v102 : Both (90,102) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v104 : Both (90,104) :=
  ⟨replayCase 7 1455 0x60ab8f3e51d4203d119055cee03c11adfa1fd294c54576a52f238348c1b877e9479ebb3e5f39e39c64be8d9be6f79eeaf44f47e343d7ea7e1dfa50edf2af0efa51492bd4e7c96f15c67fe1fd75d4f0f79a772ec13ddf76332c0e70e7f30a52b716af4bfd29e79e263ad7d79ccc776ae522ab9f84d3f0f81cc9e3a991f4970e8389b72cbf29f8e8e1955720e31f9e951677834c706c4c7895288099412c09759c98549bcc5e478edc99df31cc69147a87b547aee5cc620000 (by decide +kernel),
   replayCase 9 2128 0xc1ac32d1c71ed00529527d1ed040f1d08ad00f61141a95a1e2cf834a6548efeb8fa5a2302d4c27d1c2d5f7466528faa0f7d7aedf47be9e676afeb86cfaceefa851aae59f50aab298e85ff607d5300c86b1e3f57d5d577482c74647a59baa7cc744bfa63d2dcf34eac3bbf85df33a45d4f55073e84a0007a94e4c1b202dd43f3e67c1558fa7b75446f0a3e98cf67eb86df89da018de6092b3dc6f93cefc1a423e581c6e7f54366d639e66a9c6aea53cf948ed103c5c74c0aa5e7913ebc9e90e524a0003c4fa13e9f423e3b8ecff27f5c5b8f9ebe5354b01834c74915f5f14ce535c1bc38d3137de2d284fbc602b53b62247a427bbc698354e335885c54f680bdde67bcde731d3a27b95e60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v108 : Both (90,108) :=
  ⟨replayCase 6 180 0x18f1629886fe643dc01be8023d75c40c538a440727be8c0000 (by decide +kernel),
   replayCase 7 138 0x63c5865145a62f8a4de1e300f318d5901f40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v112 : Both (90,112) :=
  ⟨replayCase 9 3088 0xc2add45f475fa5e9069a73f6d2ea4f8bcc2eabc16b08b3f5f7a21f5167ee15c9f6311f5f63574f2e421e9f5f1a160edd75f3236bf49aed874711b929021074821d5990a8ceacd7f4ed22e85d12687fa968824357e8882f3843cdb1f64742bc244a48f48f087af843b2fc98d39cfe72e0daf10787c032672b92fb12bc5f3bf53c4d13664d750eef044bea77d1105ebb5e5fc49c90bc9db79caebffc0deb98b323c9d7771d7bd8a174c8e70d40b9661c685adc69a7a67b5f673e005e90d33b8ebdba4390b3b957985cafa2abee695b4f536b51bcd24ab7a187cd2b68a36e5e6dd3e45389c9a29a7f52757fe8ae6b85428cdd21282d3be8fbf46958758b733fccb1a195ab0a6699151abafd0cb7431b4268a7d204cbe5d146dcb318427d25bcae57ab48ffe69e867d684fe0d9d299d3f9dd5be999aa2e27697c554e11556f88959915d4bcd229f39a49528ae3b4567e57482b2fe77d92ae2e395fe2cfc55545c5d0cb11c984e4496e02687238a8873b62472572e6f720db96cc6cc8e44dd221977d3c040000 (by decide +kernel),
   replayCase 8 1959 0x32c349ba44609cd4ddf5d465cb2f6f77b103faf206c16611be9f4c57e4bf4b3e98a4eacea562bf8196d0c342d50c5ae1155a5ee3dfaaa9e4dff7f5c76971c7746a2259e90321bee4056975546f747212aa92e8e32a190c0d32c804cdf5d4260f3c36e6daeb213eb37b6ceffbf96124df4bb0523090961c5a549b8f498fd93175b78b5b8ea86349a97e982b0f6ea81b6b6cc31f5e3036e37d372b0a5f34343a17bb91507d27d797bb6e905a3514c2249bb056feb72558f6da6afc9f5e5590a98475fbe8790a179be16edbca4854e838bbebc7d48cf282b77d120bf5e45dd5113ec195e5563c3ebcfaf0720c17ebc828c71b3cb9b5e00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v114 : Both (90,114) :=
  ⟨replayCase 8 1657 0x33b95f471f1375303876313f18c1c17186056dc1e763156dfb7ec66e62a711038fc43137537c05747d5d886dafc05747109fd4fd6b7001d4eda31ea719e76972710c4d7561e3f4bb7df519e7133b615c0285d1879f44c555193a2578d4aa2920f8821ac43e68c55884f3df4086a1a8855517902dc7880645604dc988710bd8e3bb50a15dedf10969ea795f1812efa10d1710be9de767620e1a8ace9b9bded293c9e770046e3fb0f82aed3b3b84ef20c64ea86f37b7f27f86df50d1cdddf1f5b8869be1f43153777be88864a57d6fbe00000 (by decide +kernel),
   replayCase 7 496 0x19de35ea63ce04a47fc2132e97a70a3f1000f394a72867d3ebc411ad536a1551bbdcb90fc41716cb8dbe1cf535b8f10480cc4db483a776935dca5173dfcd00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v118 : Both (90,118) :=
  ⟨replayCase 8 835 0x5ba98deb737adf3bfb337245b37d8363bfa7ecdf21ef5efd09d98a7aaf74c1ea339f54e7a8ffa79dd822537270dff18f535d80431b7efafba5f872a71aa563d998a780f7c22bc37cf83f531de738af3bc56c54ac3e9878bebee97ce8cec1f7cf9cfce677adcd9ddf40000 (by decide +kernel),
   replayCase 8 167 0xceefad0378874e701faddf40d03a318422bf667dd20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v120 : Both (90,120) :=
  ⟨replayCase 10 5687 0x59441e637d42e6338eb93be8f3b23eeb1bbeb56d689e33cbe80757cf539a1ed0f03e87ca573d78149bdd71f91d703e973e04fa04097ad322d91fccc079ccd8b8e77af5a01b2f0d2fd1b09cef6457aec807d1ebe065ed5bcdf5da8f9b76ead3af40bcc1e3a3a9efb1a337d3cf15494f3f44101543cde6bb677fb1d7f442febb056a73e88bfa200f38cde6bbcf7be4a5d7aede70fbe890d7d8cf323cddf8abd107be92ccdfcc812ae7eb704759349581da7ff3f69db44fa43c1da7df972633d1db16638ed19fe9d32f53551fe9c230c078f3b4ddd4c75b320b3bf5644ea3940f9748ff17e38e4168b7eb000b2dd9951c837e9ff0412805c4e484ac1f425ea82397d1d6b209726af3bd2a0cfcfc72bf665d404ac0ed28b88e7d36dbfe32f1a614a3945c40b444ab34fe747d02af7fd320cbee4e244f99bfb27a57d2a0797e955ea841cc824ad1cd60bbfc94e505ea65e9c5ed239353c33df30578c564eab1f55bfaf28e11bf5be8a69e3ef8c228a8ad43081a65f94154b9de271aefe239a0a3678bfdc9ee68288db024cbd1dffeb47313ff2ef4aba7a54f3b25f541ce7fb1bd88bc2b358c8ba082efc72f139cae71ebb97b42b62c873ebd8ee47a017a097fb18e5df4e571aee6a5ddd6cb9cd9cbe8ed16745676e4be9cbd9739c9cbfbbede7d8d4a39b1dbf547bdbf9903ddfeae7d12a878fab9cf7fcee6c72ed72fa89e6941d5cc79af686d739ef9b9181a49d6de82fee6ab5d73183ddf2fe6578f72682ab5d669b880f77afeaeccb11909cd7dff5e821bf9d46be769b89f6376aae512cb1ce48bfd8dbce4a95cdb578c34fa264220ed2456faeffda57d2e45c7ea627540c74df6b33b5c53e2b7d68bf16b6a53725e3bf4bd05a4dc99f35e28fa849ebe9e5df5ea65cc212925e2ddebf9b5f50d3e9437c07d6991bad121bfcfa784fa0422bb5e8aab57ad4dbf515b9af0f35646bc468ac625cf01ebafecf069e727f363e85fc63dfe6e5972001a160000 (by decide +kernel),
   replayCase 9 4774 0x4b1f9dfd5c33cf1ef85a8586959019fecf52d46707d1febbcee6512d8b31e49947403dbd767502feceffcbb3bed5ce96ba2b7d4e97cf62ceee17546f5435e955b3bda790205a429eb51173e8e78cca753bbd50d3b33bda738f592d8b80731df212d9dc8fa8b9f50610a3fc846d5109514a9097b543c5d4d1469dad637a05e59a33bd1563a74cefebbb5ceced1186f61d02677ea2219f59dd47d0d414016ceea69db98253d2a6cef1398ca3ea2b26bb86847be94258e8ff3bc7e3dea31cb56b00e2aafabbe2a85ea85203aa2067a97c0fda5bcb7bab51be8f81f59c6d0350ea76a2e29a874d632f5dc81203bce86b510b3b9efab8afa27f2e8fdf59bb3b6c5e90592d20a2447d29cefd5996e43433efb2f7a33bd4dbdfea6cef9dfd979dda53873617de74e3e89ea890f3f8b60c47e66fe65ecbde87d132c6f7fa9b3b8cea2760ff8b7aee37c1b89b6233bbea277d485ea6242b35687a02a6a1289a3f357713a04eb7f0ad0f6fd430cf592221093ba9b3bac93d871720d360e27ceedbaaff9742c8efea84b62edad53519e323bddf6fdde745dfc5a4896248931a4e9fc5bf18b1d40d13fc5b3ad08ed424cceb0bceefa89facdf5eb769dc93e817d3c6d4755c42fa7b45d899edf01c2ea4be8477bbe717d75447d1747dfd1bfc4f69a27421676d59f44933bf053e9edbd56a1237fca7cda7c149359fff9c8a3dab4ed79744de9520eccbac2f22c3da174fc507ff4af7260cf4a904fa1fa548d1de4aec8477ac7677f7df5654772479de9dceef6a59b4974b2477becc35b3bdb5b3b4046afaf5dc3f549235b511ababe70c9deb736a8af4f3e81d760000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v126 : Both (90,126) :=
  ⟨replayCase 7 135 0x4a4928e6f7d4814e488ecea7924867d4800000 (by decide +kernel),
   replayCase 7 116 0x124a52019befcc43d4d20119be6dc40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v128 : Both (90,128) :=
  ⟨replayCase 7 1083 0x1acfa5c9c4c79ebc567948ad4024986122bc5c8952622e00215557bc3fb24f7d6777d3fd5254805415c2aa01f4b90a05f4c219de3640f5f110b32f8eb2543137cdf0f9e6629b5cfccbe4f812a7e718b75cc347e063cf8ad8734db959286226e1d623f4988fd67d45af68afa1148d9d916d8e5fd10e58c1cb3eaa9f441e63f4bbea3b61f4f5825360000 (by decide +kernel),
   replayCase 8 843 0x1ac2ac8f1677075f3ea51e1dd25232b74b3bf65c08458faebe7d2113607d25bd5c3befda1a5c801494e6922140a969fdf5a7caad0c8210fd97e00102a0cee2f5bbeae2c6fc3a2cf9ecf32d5930a3eab27dfa9a2d574969af532a5f5dad16b0924b52fbd4b6973ede5520000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v136 : Both (90,136) :=
  ⟨replayCase 8 2397 0x18014c4e5c7261c084611139e711a1b876e1083d9a58bdb32957fe5db124315734bab55e429495018e72918fde7385eef4844588649c9ee5732d4f2ef95de2e49a57415189c6ddfd69db03a534e4d87b5572e483a5748721ca7cb8f972e46b3973c869391c1df3bceb18a2208854a9e8f244c58e5cbbdcbbcbd50bcf4fa1be770d39c4cb966613923992dc916310198c8fab949008ff3b17ca7dee3a2c5fbe44228e5438f5d7ddd72fad024ab17a99c9a04a3c47451a9e78ae478d18ef7b3e9e303de71d158bde3d75aedcb9310dc86611007a40726281522a4878998c03547032888248e540a9e4f5911354598cb0f40c0a90f5dcdce727955a304b94e12a7aea6a1510d68bae4d68bf21944a0bd9f9dd672020b50b922e981723e9de6902ef9f7b5c9e518d74a3311eb9440000 (by decide +kernel),
   replayCase 10 2811 0x58e994f3fa49effbf8fcef1a8152a85ad0b59e9a7d7a9eafcefcefa8a668b9f59dd58b948d6ab99943c67beb0364319efaa725256fcdf94f67b03795b931506752606e4cf403ebd99d7a5528965566b3a254a26b2067755f51933d57ea779e77b6b294010d98e4cd10c94da5df43640715f490aec54165cf7d5b58d52183447530c94b4a4780e0247d978d44faf661efa01d9dfe59cfb9de7267d4d5068129ca32fb2000fa8fb3ba807d83d6e0a49427c74d3fb3e7d9e7bfafad02a17b50ceb47d5b8f94f40b25519981238707631967c86bacf35038ab8acc33a403ad40c790c5eb32311f18d6a3aacf62fda955fbb4ed423500201b35184fa3860cb2eb077b75a6593ed40ce7b1e460af6f5bb20635a3d8a33dd8c3d9a325b7ad3ad01cc1cc144fd796f6842307dae3bd5debb29e5f6ff2611dfc56cb03eb36071f7add233e8e65815fb7d30c8de2301983c4fa21f7ecf7d0040f51cc06ad4c21fa8cd7ecc0000 (by decide +kernel)⟩

theorem group4 : Group batch4 := by
  unfold batch4
  apply consGroup c90v102
  apply consGroup c90v104
  apply consGroup c90v108
  apply consGroup c90v112
  apply consGroup c90v114
  apply consGroup c90v118
  apply consGroup c90v120
  apply consGroup c90v126
  apply consGroup c90v128
  apply consGroup c90v136
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v144 : Both (90,144) :=
  ⟨replayCase 9 812 0x11a2c3cefed55c85020b930334b57337041f9a7b19b03d66077d1f15ca5e0f6dc10bee5ae7bccbf61beba1177d02266d0f2fb00fab5686cc6773f036d5f81ad5a5eb2277cbacdf422ea130e18883d09c3a62be9c8b664803fd10facee016a1b2c792cb1869240000 (by decide +kernel),
   replayCase 7 300 0x11a0c47e77f6a9200cbde01b304d67289f50196489819979bdd994a2641e2b24b5abcef00b3a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v148 : Both (90,148) :=
  ⟨replayCase 8 1352 0x17606261f51fab997ea507a21ed0c2ec25f805b83f6cbf6d4307969cf8c099dc12c482fa722c1857d51c0fc03d9ebc0052c7ff66707d7293e9cbeb63da3e9cfe8b330bc6a7f4c7dcaac0ac863458c93ea187d4def33bacd55923be3d39f466372cd6e36b44c0c972809440b9f8a5f4faeb3baeabbe2da0579021f1fa23441b6ed658f72fa32df80345f5f52e9863acdf5658920ef8759dca3dc9db92a6d939cee65cf2bebdabb76e5d80000 (by decide +kernel),
   replayCase 9 786 0x5d81896802c97b3df47b2c1ed12634fbeb7d4fceff1b00e8de3b21fe52b32c963715c5b6b6e09191928d4f5a016accb18625a00faf5df5430cbe98df56487be99df01339dd568ec3bd9ea34641e547d080017f22df027f0c31fb74b7f22903f0034800000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v150 : Both (90,150) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v152 : Both (90,152) :=
  ⟨replayCase 9 3311 0x2309aa531846a0d5731e014ceea299dd34c05115c89ce4560cb0aed14476778d9ff52ec19c32f118f071b4b8ce7d25322a2bb45485e4f12d9df7e8e97fefd9bb1154a7646a71ff12a8ff3b74c407d41078381528df529e19c00760091b3f7abbd99e2710209855f4648de3a573bbf0b9b5403f279bdf12baa00fd12848f0403fd4cef20e22da15970265bd4994192c67dda50003170a6473879a527d08fe022e7e48a2e1549c96a40211f80112d3fe0d40f8255ae4d871df1de2200c670f34f4c2520e15161c77a874a7769738af6cee57b1ee70a1723734ae9146049c9eab99110f11ae82f29d8469c4db8104054a607412f17f5aae39be7b5d79bd8051f87365225ecb495649df79f65359f0bb0e6ad6154fd6ed8f779fb000c825002d102d1d9b04df76a3fa9360b673973c9f379dd666d15061aafaf1495228b422ce75880de6c4d78bdc81c8967d2a72eef87a4475064d39d55b5fd67afdb6d872d761cfd1dc3a0f62464b9c22a4fa7530845993ad7983874d964b688db48fab1cfa7223b5a02e95bd5f3be7711dbf57498d5f3499c9ce5ce24869d58b08ae4efd500000 (by decide +kernel),
   replayCase 9 3175 0x1efa606b5a85bd4623994b21a4b2c3592230236f80f21acfa59f5eae1b0428d3ca0652c27d759cc0b27c71644d709319b08d2c258e49238dabd2584fa8fcb20ac3b08e7d48dd4dd67818e7d6773a2b9bbf00c87292870ba98f4bb35007d1ef69bb375942457179c713b15f899c78d221864ac96b4ff149886d51709229f54dab132b0d42e6e2e6e11196163ae824c332d77be5f3b4fe77510506adc28cb27ac770ee7739ed161cfa38f6586094fbe8f7d456cb032be86c9e4422b3c6464a67d19f66c4467928fa32cfa7d9cc25d4c6588c90bc313e296d94d693e5d25157dec1a177dd6b04236c2d9e94392608c32238a4630cc50c91f5611163458fa319660e3cfd838b0fd25163eaac4d848f387302c33c4849cb553cc6b08897412df801ca18891fc3b8192245f9df6433929a1dedb2140bbee14f2724b1b50d64651f515996373bfc9a6512396c0cb3e8fde4ee79f1959d8c9960d47d25139d34990230ae7a652248cf621c78d24897448367862652cc035260895294ca5194853609d5fa68d90d6ceef6395d432d30c2a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c90v162 : Both (90,162) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v95 : Both (91,95) :=
  ⟨replayCase 8 3363 0x315482bfba81e631c080f37981fcf374200102521978a939ab56568af5041483f3f290dce734c99447504630dc073d293fa9028f54b972b1149ce05aba369cfdb9e25524e8c28bea004155b05e4de73b05d2c0d815491b2a481115047bd4048c41ad6f993f99fe558669027e5596e2d56d27e1a0f3f463e53a4360631d4caab51433eb48c55a1d61cb0082cd34f1ec31453fa250508e1d3f2b558e1e60606f3ac673703200a496290e62d6939cf339e7af3f5302476bf5a73da88a2a149030c0f477fcb67a9c3d7c457cf7272970fa3ae0c8ca1cac53070ab70d593ab1bc98b2e1954ac6f279ec4ad5e527475545238d66a6b4b64a931341d4aa884e7b50ba395241b473c95a1e7ed7a0e9374edfc4a5d9cb32e82d1d3988ac2d525543fc41502c1fe08b2d32a575cab0986002608b300608c02c158939835a884360be53e2eb860cf0fd9a679cf540e177140f84357bc617e820062ecf6f39a77d831b4e1f71fc928bfb025ce96f5f428aa596025d5c06152c148ddb446c373e2e0c3847f5a46e8b60b04fb8c87c15e6f2c30c148c30e273bd59a982508f1f9c2ac81a3f38027e7f304700000 (by decide +kernel),
   replayCase 10 24161 0xccb0018606181cb9033f038c2154236f6d49545b5579a073c414f0f11cf095533c2a35110e043db559c23de53eb139e4171034a5c81ce5cc5c7e783400166ca54c10658591a91e52e787a935967b5f279565b10b4c14c708e5950955548e2a6aabdc1522ae1d2a4ab31ca349e39202ac38010800ab89ca6c9c80ad5f494f0b0ec426330b8d64e3d3841cc0c586081f9ca589ca73efc4e7a816194055869176fc14c53003c2dae4d585ceca40fce539fb8bcfd702aaf4e4d88861b2d3139aa1f2869d56fed88b15b7a7019643fbccb5903d38b0cff08fa720c01b7280ab0e6c2460f21cd960e09c1659ca6ca907abec560b9cbda3bf760f82a72f41f9e824d1e34ac3a496087d0215925835eac7609f3f149c75fe25a83dbb225c39e0ea8c770d2e7bfe2339f346fd9230b87880b726308c0ba75828d4e44cb27b5e3fdae6fc55827544167eb87d912ac323826831e0827de966f1d303dd4509c38dfdbab55e1b93c727792388dec13be1f96015784354b758fe5406935aa645beea126038034a5b294f548dab8225e292aa52ad4c7a716f4e7b9c1f678684f68d20058f0b5c48a5555372a047066f53418634a6009d58f445c7b3c7b721c381f9989f869308fe28a6116ff5be8fd9fc2d7af434d24a4f08f43e58d9f187d03e810ac7ac92c4aed680ac34ada9cdd2b6a109ca56a4d9a95883f3fe1182a9846078260ab2905837a73cccda8847c14df6737eecdba6dcf02a9847a520c4f22c2b8ffccd1814806181ce7e295770372381d5fb25882aa3f73abe9c554fb240a9eaac470f2e1c9ccf56519cd8f4e7b9c8c0f5ef19fd541607ee7fb2770990154c11cdbcda4cb18eb1d369814fa7c99631435e7dfafa96d3652298cfc055fd3ee3db78ccb8ccb50911f34134d76c8950a9a6f568da861cc40dc9b0910fdaedad8512e2b4c585ad3f0dfc364c9cf81cbee4f7229c74f7d5af7241f7ac32270307f10f3346d595ee2169afe235797cd1a6805a1ab171e680c24817dbed1a49c160f434ff4341e70f411670af5f79eb554e1e7bd55f4205c647afff823ec9dbc7b5e47bfc5af73e5c9c25c8c03b45495501fb2c8daa3d842d4718389cca40d0d3850c556b420e9054705a894c519e30c3cb9b5e5073df6dc9cf79c26cb60d890982f36f3687da21ac832e63a82c27f77cb9fb6c2da709951c4e78cfacd4a279b673aa673d0ba163304e7876aa56055a50951fa69efcd4dc0a3cd49cc91b512a23b08146c0555b28356d41e079cc0abddbe9bbf2881b52c14541855ec7c5baa46185bcf9a9bb551eedc08ce003864912bb8a6135905bc2fb69a8823aae139cc0f3aeb54b7b6ad5e68ce0754471cf7022e9a17815b6a2acde542567a16699a48407ddda7f3fdcc3ce74f93fa20e3ba580f3d10f7f336a2a6a422658ef0aaf7a9caa3ddf753bddee4d841c42dc0c12b31f36adf8a0e7edd2fc4cea86605aa1acd2a86601d0b4ed5cb234f2c352a1741f4474b4f9d10a67a93b3d3a3237bbcdeec1273cb0b38e8bf6ed2d59c1e4c9fbccdb5139e8fcb1c73c0e381a8fea01fda6de7b1585ef5fd6f95fdacb2893f9e2fe588f3b2a73ceb1dc5f331121b353f998f9d2a7ddc65679b8cb139f9c19798d6a006931ba2f17f515d2c8cf8b1dfdbbf2cd74d96499df96d05f412bd1c7b73d878a4dd88b8f45622a723bf27b1451163e1cbaf51b871ca9398dc4e7bf690dbdb518ea1f397f4c885d944ec08dab159a4dd26a33dd8c40ed0b8637e58231fe0d2c556d9c37df9399ab18d1b19383e1c3ed735619ff11fe08d99fe677171bb0c28c5434b506c52716bb2b86fbe2dd8c6edd8663227e1f70a215186596192284765f910408e047079301712558ce79931c1ecda0a7cfb41231f23115fa675f59d1acab2638649de2c116ca88e81461c3d5e05b85afa7d104ab3e7bc7279d71632e0e66cf963b3ac75b22ba02ca83c1bf17dc289f59f3df2a7797211eceb3718101c0c88293055e570046af44f57ec2fb0b0c4155572d033e4e1d1c7f477d85ff6f2ce3e82cec4ab3ec2b840c311b6ce609b87fcc3e31d17967397cf7a3dd279b86f2a9b7a3c1506fb0807e7c3acb93011660a636125f67faaec844f2f9c7f07177a95d664e4583d5f2717a3b08b253b88d92e08d9a659b41b076cbfe2b3e1e5fe6018a4fe7b66fff3efeff6a8d0d03d8fe1cdb2519677459f8a68521d6b543cba19971a4b65ce81e8e2cb0e0aa68cd973b62afbe8bdd445c3564ff33fe737da27fd859eee833cf8c9eabddf7036557db28b388140076bc3a4b03bdeb56407bdfea9eda5bbf419fad23667207e8a2c3ea85c3823c80704381d9050aaf64fb27903fba1f7db586e1fc0f642fcef800f2e9f7ba342bdf03b339357dd0cfb668556850da0a199b6402155a15921759d0aaabb32caa4577bfd05313395daf3d9e02e0238e05c53aceedb36ee8814a7d92f3cb362dee4033cc506016e11d2e01ef70b8c7a0752df9e313c0a6db14f3e1f973529085ae14023c3649cd93953999ce73ff779cc8cd614356b56602519aa8985aaaa4f9ecafb52b051538f5273808147ba8cf1200fb5bdf32b27cbd6b775085e1c52b0537149b82023df29f3ddc6e7b526c53183dc059c89f557a255ac54ac559719a9198dab1ad5c6b3c2f584f2cab5856acd627bed53f5a23ba5b33ad279de83ea02a870660a494d435ad0da519bb3a96a03aa06b13459fdd9289cd549cf4954ddd5f8b4e3f0c1da3c8cf224059a9bb63f65ef4324e8ba499d1ccb38246c0296f22f6c7b9b50adab5b637ff84a9e95def4aa759f6049f6fb070e000f7b5d394e5b33b7f2f5a1a42a15599d194ad0ea904e6733aa5ad4256b686d737b5ccf46637c11db1e7dc6ff4ffd3f8df47bce5e0bde6e6f6851442ceccb153b7e8ed84a93ec9cc5d1cc869064171d8a871330b54259703a4aabac2725258d6455b4925233cf8934ef1274768fd84a19fd57ce6f32f9001e11e969c19565ba8556e10558c4e6c6c238630431ee7c66b300edf3dd603052b0d9aa2db0c3313e93658033138273b64b2d3631b09c48f7a8b59549a4e706749cb0c28a2800b54944a9d58ba515cacace08b36ca46700eda86980daeb5cc5a163c80f3fd3e74e8e2893b2131317d090d0197b30cde86321eb20d440a26350fd093295f7d1de7bdd60fca9af76d597f643bfe1dd1fbe38ba9d13758b0762d5b2c3ed6241d2643365b261259f7c48ca5362a941f9b569019a1a86b56cdd16e4fc51405f94b9018603b1761ff6db1393095abba2b4cb2bb344bee7466409b296cdc0efc3209cbeb694a40995824d92946ac16326b6ad194ac1b066594a32b436080ac3157f6456902f9a91b6059b25260b42dccfc5303562b799b34657290acd58a32dffddd2ef530b28c7999267ccc3442af0d90107648deda94fb936841cdac029ec08cb794f82cffcc92868be18e1bcdfdf16407b788d8e966ccda409f89c8cffc29f15b6f89cac91c3762d730d8f9cd8cb3f0437b02d0b1f1792896d2c7e6525847877002c122e9bbe62f874b70a0fa3ecbd090bb02c06f409689283faa82bf293a58bbb2479cdd604d2dec0e8e2dcc2377f12c32747617df92bf89d84078c1b751e734d1fe9a2686ffd7fd6efe78d1f443f82c4e1c07c47d8dd5fd29276eccd3a83ce40e33d5e779761c045da3fbe90e4847485e1ec09b33b7f2168e0416ffe3b6583a2bb6b0e300c105cac5b29606562eb2a26e4f89f81ededeecf7ab788fb13a0fa3aca5028d9df08ce31b74b3cf8be4ea7aab05c9d9347f3ec396f51eeee8e9e5d3a5918d8144f8455aac0745cc6b2de8dd990987903c80c6f63b21715c2e2e62892f99f5940f764af3dec90bf798215ac9862f0370db56007e39440cb6ff026016c804b40461b363ed96188f590a3e210238625f00313b20e043de75242816cad9416d9429ecc6c2069847be24044e40079e776713b3f899557139901de7e1b87313dce565f2d1003c35147d2fa3882a2cf3c8dc46c69389fcce19423eecda21578d77e18c310d3f910e18d83e24c09e703f669b3c9966d242f0244e8b2c5480fe940fbe0149e33a4f5938b0b745e4081f73ec3287751c3000918d7dc05b1fc15bd549b2cf45ce6c382ee01f6748579b27fc6ef2d1b44f845e7809939e6f239b773d9ab183f8c58bd156305c856230c00e23cc2c100462690617e0ec05072b1541c57b5f2b21808ee2579e58a932103e70b2b5533d1ce80b51655e6f3e2e79fce0c9ef201e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v99 : Both (91,99) :=
  ⟨replayCase 8 2934 0x3045b1754da5f4fd5ed9469797110f88a17a9e9b86f8594c4416f4d87e520f00e619929be21d4a7250c564ffd4379c7b9230af06d198577cd6c2ad1b7c894a8e08a1ff0bf592eb6f5e60cc343eb7eea659d1c91da343854690d659b846b6a75a8dc5fc5d41ac1e01dc3fc3bde5780e99128834557b321c940d2e155ef0061035b83717555c42b7b6d75c651a41567ed467659ebffa9d5e7bef252719f3dd5f79e4f57dc5bab3b46768b6764f207b56f482e9d49e9522b729282dda0ab2790fab30aefa2a17ec89bb7769c69d6d5bcc9324ab633b5f62fcfd2207cfdf8193837e00226ae22bb5ab86f41abab93836edecab41ae9ea75160addad826ca9690533ae22d4e5e73ad8b88aed56cb4ef138d60b55a77297e342e15286771970aa6a170ab41a6a298bea4b883822952f1840d62a9a9e3393c8b2e70f4860148a538abb81a758ec99526b27bd364de81a4e4f93c237a49f919c0f456b77a61dbf8e07f8a4aaf4bf835c6f449a8daa56240daac0000 (by decide +kernel),
   replayCase 9 4238 0x3032a4b369e16d0294d8f4c40dcf59a48292679129aae24d8e2c37a4d5c3891490b85581356e1bd3dcf73db3d2e1517d5cb24139e96142de957e36f336592e39b28f246e5fb77fc8eafe2af3dbd2f2842b24f4a8e6c48f5926ef43d67b2c9148b6196edb7bc24296ba852c71566cb10727d1919a4f4e517a4661ab3d38393e4f09d98eba6de9c0e8f93cedd6f396cd6630ff1efe3c94cfd1703d1dc5e32344b9ecf2548f4e85684514f89da0d13c31d9308f15686c22f68842734bcbd2949e3fa4fe31e2a932153cfe8f68d9e90a0c18f6d0a3895604f0b47a060c169068540e15bad1f40c8d0fe3fc7f27367b46fe7f8285485a8d9be63f4e3d38ab8aba31424171fa95df1f3d33ad95523348e0d635e849137451f88ab2e8aee5fa06b185da4e8a23d2fd0e16d1e8325481a9212f485d643d2eca5a4ae36920cd8187084566cfe3cf46e12cd4ca59619ad66c9e1927d32ad18f457ffa4525c6fe92d2ea15bbd20b80552a6d1e85257456e7ca1c69ba3bacda0cdd265e98ee930cf0ccd8e1e93c24d9e8f42efc95955e8daa36f5e9edfb361a8c85ad207ab192b33c2a5f4e3855993ca9b2b0d47a4066a1bd1b340ee07153daacbe5ba01e4ae454a974827563278de817a571360cf2b451380e0bf4b5b02b79ca905141cd4f41acf4ae915aba587623352588d489f81cf6a5d64167dc8d7dc8733c7ed2e33d1e95233ee74d9293d39f45ea5e1469b20cfa70832bd1c1c5680000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v105 : Both (91,105) :=
  ⟨replayCase 9 861 0x159f0b3d9aa286d3e7b9285678c7de9d177593eccd689f76178960562f42a3536644cba4ca9b0693d84ba5269f3dba67ab017e3cb02ecf72a059ebcf6c28ba6a5075fda910a3ced2d07cd3da5d465a0dd1c95862c174a0d7de9295d0a9dd6d32f862707c67a4ef4fd17f0d280000 (by decide +kernel),
   replayCase 8 1135 0xe7b3040059ae8759802c528161eea30ed62898fc75a003543574cdd4bc0ca154a768e7dac5f9fd36316acc0aec19358f0046c3158aa0f4e2c062b458f0b0563f657d17bd2b31bf6a8ea7d48b36fd954ed3a33dd0a22d34a8014ba748ba2a5be94ac05f6208341289e8755458a3578718aad858ac1b75151d4e0a5f1404a3578711554500d516f4ead8b69d593b500000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v107 : Both (91,107) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v113 : Both (91,113) :=
  ⟨replayCase 7 116 0x1e62e51e51567ca567c68d08ed9f080000 (by decide +kernel),
   replayCase 7 426 0x798b945a1110fd8be96a2f880bb08e20edfec5d962f6909e96a2f883945a3099bc20e91ec7bcbff5dba62ca57a170b6ec1693e45c740000 (by decide +kernel)⟩

theorem group5 : Group batch5 := by
  unfold batch5
  apply consGroup c90v144
  apply consGroup c90v148
  apply consGroup c90v150
  apply consGroup c90v152
  apply consGroup c90v162
  apply consGroup c91v95
  apply consGroup c91v99
  apply consGroup c91v105
  apply consGroup c91v107
  apply consGroup c91v113
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v117 : Both (91,117) :=
  ⟨replayCase 9 2139 0x5485adebad57029e93d38768dd0fe97d38f94f161b49a72669cf068cae575e8be51d405b7ad4cd8427f2ee5fa9c08c56c9b9736f4abbe17af16118a562045243751121baa38da98c3dbb89f2b4febb5a8890d9edab0a4090dd6151117ea05174ca486fed6324e2a2154446ce3c71884c272a2e44d7bd659fd4e5e8d94a1e7a53da2a292531020270d946e29f4ef72775f9c2d114859a17532281aa7edb835dcc5e502e5779244298a02f44dcea4fbf5806552a403a680485a4668b75d1a41a6e1cae50140a62f2091c5e2b7a98ae75bd6a5e51da14f6f1715db689948c6a04d7c5a0c5b6d1786e1b216bc2e2d4e42b28f87eea086c06e804fb6e99442bc022964236a07ea6ba8a26be2fcb80000 (by decide +kernel),
   replayCase 9 3693 0x1836a9a848101c48d934c8a66f910204f4aa3a6d3af2fcee5b820616a3711786a98b7e4cb8934582b4e9e72017370525b06255983ccd50dd6b36423dc1f7c03ccc9a7a5560696592ac6ab96af5fc563dfb4ef5a7db83a58d1c08b87176f62645abc48091e22ad59d6245820a856905be9bc4520e22094715c563ee78f7ecb44834712a285fdc757d5757e56abf7132e757799ec0cdf9be7ee5f2ef61d40cc1175ee98080a0472c0f82a4cc0544914aae44cdf9bfe91fa7ebf55ea085b856ded67ab36e138da4a711b3dfb649bd755a95e53aafcc45f68fd6f5e3ddb5bdaaf522b5084018d937ac08a73bd54d5a74689cef1ea4a8534761cb21234b55755b4a587aaf55f712ba1c989a7cf29d6859993968f07f96980b71b25e72271cd9569a1f66afe93e2b982fef1767bd784b2b40a8d3c90724127a047fccc9dcb22c10c2946d5a55fc22485d0ff71b6a3e8faf216b6a8a785510095e12afd0bf718160d3440242596081fcfea5bccc4589654873fadfc6dfbfcf1ac753ab3faa6263691c9b4d4f0e896cdb42fdc6ef1d3e0246d657bf84a7c747b718554873a61e9d2964c4548955e6ffa7c13a180548f126970c556e1c61111895596e4e9b2b635e87ef1c99b08b79fc52035cf2e994c18cc00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v119 : Both (91,119) :=
  ⟨replayCase 8 4832 0xe86ad93abc13fcfab3e56a3a0efc8f06b7258d65b4fa73fac3c5b5d69e1e9e4f4a4fba5051e4fee23c7ef9faf2bf33c05f3442494dc9497e196e3d1325963c856a6c8f9fd392c6756dde86925c79b8e9be23cd4e8b44fc00ff3a7f85478ad1af2c5bd293e9b9445018f23cabeb59e6af810ced2147615ad3a527d3b41713c793cada37a502b40b67fee38f299117685602dcc4d6991ecac8e9ced4685828e0462a51e79eef5e47a6cb3cdebd326bd33cfdc3b3e9a7973cdda64ca30ac8525ed0e69e5e5957c4950cde4a64e0ab9828ba1cac7f30d21700747e8d573004497ce5d92bcaa2dcf6561583ca77a67760bcb94c898e23fe61e61d1ab711e1994d592ea690b6864ad2c16857cb44e76ede3057e0dc160ec42ce9093d5db80a155c13d9f7efe026d04fdc121373b5193cd5f5ad4d3caa3369434aaa8cc9ab72463b93aba53d5de7e57e7806099a6949e7576a0cb8c3e55f6886ccc4ea84ecffed1d296fb3c59a9ec19e3a5287889fa9fb46df1d56e782ee3ed77b46df767eb6d6e569a0ab656879e622e94cf69c07e49918b46bf4a981e5e383314d9d481d01a6d3e4355fa217e74cfb9fc49f0dde707576ce301c5bf57e82f0974a7bcc49301622759f0aece0821e7b54df1a002285d10f8164bd9ca6ff9cc50a1403f9e3a08cfc0aa25669a9b454f357ab2b3f3304d2aa63ed18d21f9f9854af9185f92367fedee780682b47a52033dd0fed1edef4a4d251c1c2f2703d209a3ced9c353e7de3d55c6184fda28b8280cc451cf670e9be5c18e282abdbdf4bef6f504f2e02c74a6f7f6f6cc0c6dc7d40c08ae1bb0b3e1c71b2aa8021c0a1142fea063ea030800000 (by decide +kernel),
   replayCase 9 4413 0x2b2954b2cbcb2c9ccbbdd88d528f3d8ce78b0c514c5a83ae2bb1e27446b09aca2aa9c38cfe7c440733e45b939b93322d3fbe9efc39dead1ffdf53701966b967870d1324cd9edc9384963b498afb4109263be98ed8c488ac353919ab753ce4ef77b25ef470e0e1436ffe37d17de8df9b7e3623b6f1098cde076786b31b8f7a2dfc473742a2b6e5ba05b3b70bce4dfb45846e8318b8e329e728aee82b6916e7be2ab48c48c7773e60b79638a698161b750a5478d7016dd73df1af057e1eca3a5cbc13364425af5928290aaa60f22c04e80ce5567146f5166038e6b3066efdff9b8efdfe07bc1e603bc565aaa72ad6e165880d54729bd40983318cbc50c6cd696619aaa14ce8f4588874797bd5677011d566db141f0831c6910e02e35b790e4ce646e830a6e4b05f39018aeebd6f84bc57c80d78d44c56404617015065f3956473257bdcca194f16c57a680d65f52b29c9997c689cc4a364fb505b5ad4e314cd4ccd2471be5e6a671b2eb19865905255780ee8f60ab45c3ee27276e86e031b8fb3b9f2152503bb231ef6310a16e3ef81843b851dd97a4e379e614b4bfc55e72b79c7f5929a0a04a295d9d0b8aed44dd6a3b7bbdb214dcef1c84efab3486f67f30e94055f49e81ee7d40635a412d5933490e8e9e1654d4961cac581300519a1244661722323658819cccfd9f37a26e6199328e01b7acd500986569e290cb39666eac9df6f6b9ae19d1f423dfa06786fd18f7666e599b7b0ad1fcf7da1854b1cbd2c71b745f1ffef3b7a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v133 : Both (91,133) :=
  ⟨replayCase 10 3946 0x73db75139dbda33d170b1f79256792e8b8826fae784d7a13be653ef23a16474ef2646e9b748226fed128e96c5982edf397064d799a4fa7de5e37f87f42f7cd7816c0af3b685bcf7af4b65cf68de44e090dd3fdf372fec170dae5a29105149fea5700a2933fd149bcbc24176d2bf5c27790208eca62b8d2c5d17566e7696992e3b9f24685c5b413f8be53b46a450f2c596720a3b389aea56eb39581a2f247939cf7cef273c29f06806b87dc88e375c3045f6554107383f171d0464d47e1a0ae89d8c9117cc197262ff79e25bc985a77dc8912f095ce93a2f0b6b780cac99705bca77e519d93d6ef295a77c17d37a2e9a91d3c176ed253977b19a2e3dbc38b0bde8fea6673a2fdf43d6f986023c1655275bbf79ffa9b891ef3afc225a6b45c11c534e89d2b874dd8c338a7cc0ac733551e53d0bec8b55ddd90af5ceb82cbca2f29de477288d276d63b4205b6541923232d4ced0c8fa4d7e519dd171a2fa6f05c7af2e514f05cef8b13c5af583a6a7e023da7e51454827d705fae369d771212e37ea7ed6b4db4ee139d944df8a61d59150b3ff696df38ec652a31c1f4b65ca53b4b4aa5a2c6df05a7a2f68d1f10bfab61fc90b947c17e2189f7b77b723c4f0ef7977b5c25f1ba7973a6ec63fa471a71ea791f1b3d7722e5b9d6fb4fda54f1b17da313b87f52ab411311838b40f80a20000 (by decide +kernel),
   replayCase 8 3818 0x73db704b9e21473afe5564accb96838984a4c4a608e45e7dc6e5b7b2e6fac1a625146449c0d6f331674831e8951deab6a5970dd8f03f61b80fdf1f7c799b917bb3210b4753da33b731c02909a93dd62e0b44e107c7dfd3a0c6b5758ecf679341a94a24f59de364bbac565316754f62a5c1222cac26b1682ba31e7e228b4066532e3a91f8ea481efea3b9fc75de1dfd505c75b45e96fe2345973416e6029fc1b77875c53fde0d80be9227198fb7f11662cb56d3f45ff11b1598b68b8f9e52d7e1b9cee6d2051f2ff18b8fc4d35bb7e61a82f2871a267e3a82e93e26c162ef08e5ca431d5cd7405d61ad4036fed7e7d8f7bc323dbef957e555b75876807ba1730d96a0d226681da0818c4de419b5de09d64afbbbbd3ed152dfcf668b594dd21d5bbf82fe943c6fb45ed6cb949cfc0efcdeada9dc55945112e3f6fc75c75de1d1fcfb62f1fff495045e5f1e8582ce8b71a0d2cd021a8e83591ef8b83b97e3d1ed4fa77fa52d5a0a063a99b886a43bde81ee00874f1aca832e7b461bf6b5273f608be1b45556d18f6a5c67217102db5d9736b814ae8ee34ded5865199b99e435042e444cfc6d8ea0b82f8831d0e5c46e68cf6e0df5512d8a02dbad061693a29145406e8e40a8ed005150f50f37f4a529e02c6524882d14b1c7e87a60f31dbac0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v135 : Both (91,135) :=
  ⟨replayCase 9 4822 0x196284fe7bad3a806973dfeef5521c33a7c634b4feab579cf8867920d299079f92546c51bed1a4073b94bbca5e73dce478868d2521ce7bb7dd00b5e7b3ade1582b54984983b9d03854a3606c73a14b02d4b5a0df09a8451a794d44f0371aa9521e77501f0caa44fc00452d13cd46bdee54fa91a5a756dca6a473f9f64fdcefa9edbd55d41b9d3be367c35b4ef8dce79f94c7d41d8c6cde053dab3bc73fed3c10f18e5f0d83fed2ac7bd41e48d8fecadc3989f07ee87fed74c3c55c131ca647f7c94afbcfe1a7f450acd318e5ce94867a83973532ba98f79eedc08e8c7e18bf84fcf7e533b0ae213ee8dc73e193fc470caaa7ef9dae8e6df6a051b1239131411427c57c07469688a35e24d2725d045a503469f0d24b2c7ee565297925a662c73c5e58e58d6e109ffcd7bd0ef5967256167f1551a411e610a582dfcfe0bfa795921e65ce9886b4d475acc874a589f3a0d8a426444eccac15f2f9d4b43f36258b4a9618cfdfee15ae3008d296f86d5f1c788f572768710df368e4ab304618104b696ed04f6f6b1a94faa9551a28c13ca69fddcfdd4d737cf6246d9caf85279cf44e01249f2baa9f9ed517230845a0b80780584825f90d80f653b28b04a22729912fa9cf54fc2423dc8caef633de04e030dff0dbd0c7ec362495825e24205bfa30af1a08aabe481c68f9214f542f9f001db9441b18491f11ea6f86301747d0547f9118a34fa08787ff36b7943534f2c0d1d09a639628dd30c5a5ef730dbbdda2a5ff001df0c30578bc4a39fe823a7faaa7744817e9f481d1ce980ab7687a615fb8e907ea7bb7e7e297536a6f005c9574567fb92538bbb7a8fbcefd2cfe0000 (by decide +kernel),
   replayCase 10 3674 0x2c788a1cf81d9a399ab3b1580b3e1db9216a8fe6450b5ad54f767753750ba8ef4b544223bff7eaf1332a355399f918a2e7bac54bceac7e8b58e76944129dcf6a6a154eefb7c63fbff726aa6aaa2a7b61ab2f76447547f28cbfcf7ca8a7eb9cd3566fd954d42ab222f3dd59564fd8eb3854d9f20dba84e7b655f4e2aa32c90bcf73006500e089f83c5f5347d8099579db7519cc5ba980ae166267d45847ce57c8b521540ff86f9ca317bcc1a0bfe2b9e74aabfd3285fb242a32a32ca742d0a4539ed97beea13b529f9f99a17f79bdeac2925f94285dd4db2ab192b061f2c13e68baed6b34f7585746f6372278e9a6a4487817b7d89cec3128379979ec9de0337309bc3f9bb8ccc3e7bffe8c7fa7f8cc479871753d173c494c2636768bce031b2f7332f74dfc937c4e18b8e1b11c8d18ac65448c5557cb015124d38362d41f3715de58353da3f9f78a9dec5a86cdfb37fa3ffaaf6449e52b505fd1e4a90bdeddd03a6096e60b51063ea6be469958a7bccd50a29ee8b12f2359ea59008561fc560c750a9a51cf106a048ff946efd624d808a2b1fe237ae394ecaddc4871cd6bf1f776db3dc742c3a3ba03fbe34e8827f1225744baa42648252148dca138c9246779ff28e17f333bc6648a130c60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v143 : Both (91,143) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 3145 0x16308a94dc906e093d20c97d200e36483578c8cb2affc5329efc838d084b927f47819552004a264220c1df67321f486a52959e3ea2767d576f1f5eb678eb56ea6e140b35ca5684418dcb4be12666895fd20cf81268f48046796892943f0cbb689e5f64f0b3fe04504a253d16542a2d4b2e40d15206a2b883e7452e132796b7add49e09a983e90b822f486d589a89c16b53d46a117b9e51e1b664a665c2d0c2d4d0124051651945421c265468d44509e5665744e03c3c063458638686c6b4e51d9d635a6ced9a63593c19d63d031f8fc08c414250b8f485b5642d0e0b0d3838ac141ad36775a4d14497c528eced5ef0a1112b23606c3792a4ae318e24abe91f962ef487479c02e1238698eefb29f1b4d0c2744d1fff9d26f7bb3b44dcb1f923f448c38db2f84d82c65c1df9f5820085c252511a999d652dce5e8df4830707d20c4d01f15cd074d5bd91c3461da263d209182c96d114c161e5340c3258528acd1199879251582d437e3a00cca32f178b08e40673aa6cb0c6b12f40ccc1f1597533251158c61e7a60056020000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v147 : Both (91,147) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v149 : Both (91,149) :=
  ⟨replayCase 7 825 0x3be09fa35570c3fd59b63d57dbbee5ed25b4e16566da1f8978163d56da2b66a7f73f19fa36df61622b1ecf654fbcf66be33d6fc4a9edcfa35c1188f48e1c3705e46ac014617a66ad8f63d2f6f5d2cd49e9c7b369389547e13e8c2f136b72b827d19cd3adfd53cd20000 (by decide +kernel),
   replayCase 8 1233 0x3be09dc4eeaf5bba0019e0d4aba18985b859bab438181f9039ed5629de44660aaabaf00c0d80fb97b31eddbfde6a659b979899e20667fcc5c94e2b5eea97fd1566fc68a7e5e1aa9fd92e84b89713f647f0ff46b6db9db9b68e843ae4b692eff5b4f46f641a7643fa6f755bb3da4f6c7b963d57ec9b31e1063312b6d1963bb60f4e407ec9fb2589b49f41b761b362528c2b117a37f34b2c33f64aa0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v153 : Both (91,153) :=
  ⟨replayCase 9 4524 0x55498b2d1b8d89f48f5101c39dce349e6c5f915606e72ebae07346a92b62f63393182482fcb585723b1c4bf6b411424f835ccc314158460b0a90dbf5580f74e5314ee6309c5cc302a58d854109a26b016d086ee85486368a2734ee9e8ac8d74c6e08c646b0879d32302644ccd2df79fbbed1e6e7c78c646dd89a6c2a64522684cf51b41150394e8da36778f780944ae1fa2bd153ec617596dfa1c131122b0de5cf68adda91aeb68a525b3a6753d15e8aa3545d7e69467795d3d04e56bf972ee1ef4ef262cbf9f066f2231438b37773e6652f391cb991ab1481cd20bb3dab736a9ce8a99dcd0554b95c08e2cf242ec38a373d46044ed3284700f832d1aeefdce764a791a5fe6972256699e7d1849efd18c0788dc198205835c5395614302b15253594cfc09a6d52f9f98b866505412be3850f05b350955504af8e0d04544b0b110641367e20019195b976ab3f2b1e4124495ac6d17f81fadb300d46277b09782506c5e59dc71e478c098a0dcd321b09cdc3a0fe0c7009dec25d8602a51ac3c9877af732f3fc0e08c00c05445453446e1e7edcf158df245d907c55b12032cbc30b9376d4698bc9769472fc226e5cc30e5273fad5661a128d12cc2b0472b2f0ce4555caae0e70711c897b80a9b0f31b5d3e6f4a6b98872e2d304c2a452c2ba7621ae9a74ae465b44b147996c8c693a8256699dc4c73c9a57c3fbb671c7613fcf92bf86458b939b7235a2c8ce5649125ab4f3d62cde9f8fda7e7c8261df833b5f7f15bf868c2fe2a49f158c5a5c3ea25119e49f066c4c7a0000 (by decide +kernel),
   replayCase 9 7832 0x5616970223cfe1291b49130ea80d9d1f0d0063ba64cad77e712107c9640ce84e129a8c3b7e6a5f0e8367482fe736541a48da4b4efdf0771d7ef304d538d24787f6a2b5823df33dc023f543df3b3ed3febb9ef629139570a77f2b11296334928d004d877959555538ca52441a71b46cd00d344e894e308d86e28994c974d964672374edea2019c71ece0c21ff308d5ba76fd3a2463b751b1dc7d2e0d965924196512580d38930630fb5161b00222b2cc2750931128c833cacc2623e36b7e08d9c109b4b431e712363e41529221d29ca774e36ba60904692c24985aca46cc26b10134c6cc6be2c3b0b3c9e4f17de5ce52c5956689719ed194cf381c1dd1e20e7ad21bd4efc5db51bd38bb34706e7acd0a0f1f877501c7cb282ef280734d5eb4f8049de1184e6f1b0543054899dea6eb046f2bd092977fb673e595307fc3ff42dd0b7b34994b40a46d3a5aa8c2cab4105e51c5d33925bb479e83962295bce41abc58de280ddf05a43280cd18bacaffed23b5342ce2a451da350029c6ca802d001d9d69e66b7a6ba6b03d03c0b34cb18fc1df44b6281f2cfc1b692e9e2ecf4d2deecec71f162385c2b5126bcf449b0ba8a0a36a0637dec8dda69ab98b288fedb7b192076c80a46c4303f7fd9558ea0c0a59544e830f347998de48586a5643591804f8700872c008f170e0c0831c677f99961dc283041185418b8e8a0706ba60da631d74ee9cd2b1c4366e1a938efa83170414c5480f33223982caac77077923c5e3fc403fd381b16ef00f344b42cdd520aef8334617a7f176e2b4cf4652e1617cd00079caa4f330018b9a2dcf633a9f31d4b5df653a8497e367484c7f6fdc2c77b46e6542b607a851e3ac5969b7f31b58bb16aa6c78a4e231a311f3301856a14e894d8577a7ccc9ab7a77f58577f269600ef4f03ab7e558f59540a069233ef0b90d490c7e09a4841972538d9c0c3730d4304e68f23ab138e44e17ca2b3ef2c1a790c6f9ebb11792ee015b77b9f6a98f5a12ddb048daa10aaa80d44ab9ff7f5366a1496d6264bf3e3ec86b29e66f93c0447063cbbd04b7bf1f818709135a196a85653584f269456473fb2e195a6c8f25c0332e32730cac6fedffccc8b069a818ff22b4c7f8fe8bbfcad16ab2035c0714b7c76b658b80e1f7f998920beea112ac19555862440b13a5d33128964c967de23f73d13c7f74c66a51902d25528cce92e1afc44b44acfb04944f17f4a525656e64b98dc69595bf12e689f3fcb8c12e65ccd359b914a925b1f825c233522c2e44041aa4a196ba6cf1432b6b09291d6173199d186689b98b3344891b0a8165a919e4bcb1c14c688d34c03482da68f664100a8e585c55493340cb744d85ed1a24eb989326f06b20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c91v171 : Both (91,171) :=
  ⟨replayCase 9 10204 0x9b8556517db75dcaf76975a3132ee57b62bb6b31771caf60280c8abc217625672bacb1ebdc79db88955219563893fc0d70183b6855628d5d85a5f48c021c4b8eafe033b2ba581a1695cb8a4626100064bd6918d886dc8c8bb90284462a748e2c330002808c49e239b5b582da769b5724eddca5a1185717d336d145d75ea8544a2b4cb0b6bc846455945b8bc4bb0b2c92b18d515446318b9f8a1859421a994ba829be225967c00e6d7adde2e5cea07fe70a0b0c1ca750485d418bbc25703a804b70be4646696dced810ec09cb925eb792fb24f17fdb1e6c73045d74a827c71829043292bd35af6ba302e9b51f0a2941532e575dfc9750618e1795db71de463b854eea0e51d6f187577bcf7635e58bef87b96c5fb5bbe0a4cde068ce3c51717b5975d6f376b7c13f45a912b9d79ef3dfdc1373f5bffdb5473e0d726736614175744bb7265f9420d92df08b5517f73c0945e0ca4d2b4f3ee78c2987c3f9e4bbc4407c409472a393b85e793ccbc0977c2ed565282c5908dfd9a2102c0a94b6e567c09cf0aa5919b3953fe11aa98d9cb99a7e373b8128734237617dcfc8bf86e2c0409f08aff86579dc1b7cf1dcf7f5ebbb8b3bd78140aaa72b3e1ccd2055c56d7b8d9fcdf80fb6f2e39aa8cb4335b1f701759b1ad7cfe2ab68d9ee879efdb13fea771eb4fc05c38b6382f945433870b6fea934f06312b38563cb53df09ddcde1b0567cf732ecee72fdab02febd5dcd55d6ef272b994ffc86e730bfe9c61595b0b6e0de18f322f28e1db53adfb5efebc33beb7b53ee6b639176e4ca3146e45615dcfe518c6d2097d66bbfd77fa8e5732c0d7973fd9d46aaa5cff6c2bed6523c9efbe1f2060bc3a26caaa2617d66ae09b06055458318a9fe328d5b3bf865556e7d1aaed0ac8ab439b05fb63edb56e7a90b56a8567b8f78b955187e7fb4ed0ab85dc9b4c2ebbfa9fd4ebddec58f825e4e25240b531a30af35377c2d8c117b89779c9ae229c5ddece9be2570a70dbe053be2d8248f8b6096c589a787ed4b6fea1671ccd2e269c2f67269e16dc470a520bb04b62c4d36ee79bc9b9fc4b9154ea0b63767167fdf3682116a58c2e4f68edceae608a9893b41abc832f5e7d178263cab608407b9167c39039448246e039d4ef8bb2e41abed881ccb786525fbe2e20ce6aa36df2f2dc1b5ef68d7da11550e57c68b9b941c19c994732bcff3baea3ff4b7c67ebe9ffa6f7234b29ddd24197998cbace40e6e33e1c18cf1f097ba5f0b0ae32371a5ba917d7b7caeb7e21f7a03dc06b75dd4f617697b496276f6e75a3dbcd7a88a7735d97f7116df38bb26ea0e307c7284eff076ec58c6d633e17dd896d2f0019cccc632cbbe0eb6f0cdb7fe676e9cd04b025e339b63ab5836ad7fb04228ff8f1523632d916fe1bea3496eecaff86b6492877765699647daddcdc8b85f535bebc360f507b9b57c8ed8ce722ac6c8b975cae2af45f51ceed75efc550cad6d35bec36a0f89705e458119f9bedadf5bd8dffb65cb2645358c96f821791ed4b9b129aea002f7f011158894cb069981dea3a67833fb22b9e2d5b237e1bf20c8fbd3766d1f6bfe2ac5bca26597e17c8b786db9cbda35ee2432bf6cc093bd6c8b4d39e2d72f8c8ad96b52e56dc4ed7ddcb180a996ed7b0a716db1c0b0ce2e8f2c676cf85d1f736d72849a576b7cef9c8f6d54b63632f04d3fc1669276225296ed8fc5f1477d0d349be41db1348f1e6bec50977cf8b746cd2725b5db5d11517f885fcf735176c585182366186cfcc02a7b9afe01707f8cd7f916da31ab89ab58b620000 (by decide +kernel),
   replayCase 10 7883 0x222d52cd5de263eae6bc8d295422238fe73e72658c4ec5669188e15a178d13b62c9e97ca4b72a1e267e3fdd43643b5ccdab331abf1cdf99c925bf77a4b355a26f391ca13b9729a2ccd97e5971365f9b83522dffcf5be8b654a5aae24814ed2ceffe0af1fe7ddb2d52a53b4b2369ea7267a3a9d2513f8863952897ba9f27a98e67415db5924524969d363ef97f0546296ab25fc16ae62962134dc629129dfa9e4c7793200aeda2cbed1e0b6b14b1aa7bb7a3fb634b52d39520926f7b81b2efbf41d134333a6dc52cc8a4049f71aca4648f7933e7e65c23e837046ae3e8b598d5f623561661b418e2304598b0ec461c35a918c45f53acca959d3a7b827f96d2c7d2dedca76967bc2ebdc61bbce2ef1e72b59bc4ffd074eea43d4a84e7bf44129d3a5f50ee7b25b155eea1313bdf77a68273a89a912a908af76ef22c7a8cef8f2a35dd4b3a8fc5b7f59211aac4b414fb3683db8b3150b86acfc26470c3226a470a9ccb8395210f51eeca3be271377b9e5ee7224f8ff77bf9f32f2b3a79cf7211439c6b4de87db857ca4b25625aea9e9ff96deec7cb70e4cb8c3e59b120cf763f41eb0cd1b2ef746c4b5cc09290285a592599d52a719c5adbf0ff065df6a452a17d92d7453b43e66e338b4ee2aaf22c5354ccd02a24e6bcf709279cb3d2ba6c9ff086133a4ada939ee26dd4a9280f045b5b52cab6d74decbf8a6a7ee39e95a1d2557453575c656dab553952aae7bf8ac90ceb314a3d5d847b7d432a9eea7c7e7a7288b77b9522c3c5cf7760f109b73da8e2ccab830fb3a2da6159d3a2c176a251bf3da83247c43b0be72d24c9f76354f3da5364526b84c63726dd1384bc227eea38677e74d9ec6f7eb1d53bbdaa5ab2c69232b9be9fdfc13c95508d651c30a722abe9d36b15a9d34d8f2edf620c12974a7b9fabbd38b3edefdd2ec6c1a162222fbed6bece45af02bf4f23ed6d97a19c3f5f6925dbe4765df69088255fdb9ea7f39a2f7529a35346ff4526e7f2566f5046e54b65ba9e14b8c6312c87441f861fd06edf10596cf479ecfd1e679799b54dcf7792173344c979c8cb7fa293ce4656b37ba64c1944d124ec99c9fe1fa6edd91394d17dff499b1ab87bbee138e5370fb7bd829a7b5fee4fc3dc3dcfff105096a644999e3266a494e967ba34ec0b54ff397891177b8466c232cd3ba91eec92deb24b284f2a35e35653714b57f222c2549f86e92f2a4af2bc52cd73e7255c24489926ac24c44cb2b5754350c81a1c934ec5f11e93d173492ae4d94c955cdcc114fe0aa62d7891c62dacfb5a91dd9b63ce4c1c76374b1da4c76fad0e925b9518d68b1cd56d25ca91afcb37b3f4e55c25a40c0b61f19eb48999c48ae9b7bdec7dacf761825db5a2c4be3d4fb1a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c92v106 : Both (92,106) :=
  ⟨replayCase 8 925 0xaac868079cdc4ce8200630d1853b1b213c6e000e074c0bed2a4d841a7420fa03a0049d1083910ce600e5ce766eb86c4035b0f35b9602061cdc072648f61ccaeb1988558760f35a06b8091de407273890dce8bf06ffb0a7deb5ffd842b89838623ba24fe15cd68700a0e73a217d1799fa03215300000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group6 : Group batch6 := by
  unfold batch6
  apply consGroup c91v117
  apply consGroup c91v119
  apply consGroup c91v133
  apply consGroup c91v135
  apply consGroup c91v143
  apply consGroup c91v147
  apply consGroup c91v149
  apply consGroup c91v153
  apply consGroup c91v171
  apply consGroup c92v106
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c92v112 : Both (92,112) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c92v116 : Both (92,116) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c92v118 : Both (92,118) :=
  ⟨replayCase 8 540 0x1facd744a709f31709808427033608232c01544ab396e7631ce2d3eca6a619775ca326971061f11099042e58b26d0d6d86bb0559ca22800f29530372d1cca0e4235c3d460000 (by decide +kernel),
   replayCase 6 229 0xc93429cb401c564b0e0070d1e8f2b5290359565000bb1610960ad202c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c92v142 : Both (92,142) :=
  ⟨replayCase 8 861 0x2619c7e52612b92c247e9ef4f79074f642604d61963c83fe5e2c0ae641e70e847271ce7028e1972b98081f25b071ebb9e705d7ffe1b95d6388ec727aa82ae1731e6b94272b3961872b9b4baf081ae72ec1caa1a5d65d7763572d1cb93a5ec82d1cb9b4a372e565d85e8212e0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c92v146 : Both (92,146) :=
  ⟨replayCase 8 343 0xbb6bb5314623922cae898620ac1188240ff003a8e12081926a10a5dc8447dac6ae700394b007720677bfc40000 (by decide +kernel),
   replayCase 10 338 0x5db446209e96760d3f6d481cd33289bcae6486d4c7992d70d44148c1b3bb5e2300bb20d0d8a012bac1ca60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c92v148 : Both (92,148) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c93v105 : Both (93,105) :=
  ⟨replayCase 9 1173 0x3aabac50840cc918c960e01d4dd7097ff992a6daff6d6f1a06eb04b58c1044827b963337197694df1024d7dd6037139b4d181624662821ad30a9926caf8df8a43d600319ab430dfb9e7e56208cfda6c0624cf33a061be1256109d45f0daa9d555a421fde78016193266a9af5273e714f5225ccfe9f93df15418562202e329988d3f0b0e0a0470d0a81022049e0317e34ca7cce0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c93v111 : Both (93,111) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c93v115 : Both (93,115) :=
  ⟨replayCase 6 400 0xaa1a729a24e267244b2ecc4b1167e55ab506a2fe6c6ad43a128dab53a68995572cf8325593e534c1664254c472fc6a5e476a0000 (by decide +kernel),
   replayCase 7 822 0x15822a613069884b20b7762dc8da49c6588e2a65a48406e30430b133c79f47b644e3345c3831161216987f7877687f7825e0a0a53ab44898eb8cf4a719f368d0f04309682615d00df871be939c18c746e45616afdd6901244e29416ff626a4fb9b8d929f345d160000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c93v117 : Both (93,117) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group7 : Group batch7 := by
  unfold batch7
  apply consGroup c92v112
  apply consGroup c92v116
  apply consGroup c92v118
  apply consGroup c92v142
  apply consGroup c92v146
  apply consGroup c92v148
  apply consGroup c93v105
  apply consGroup c93v111
  apply consGroup c93v115
  apply consGroup c93v117
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c93v141 : Both (93,141) :=
  ⟨replayCase 9 1387 0x57a91af4d7f6498d02fd1e5f3289c16e48855a0a5d413f9574aa7713502005e58b88bbda633f4fc2307a71127ae917281e7d45925ffb542e9a413201d48e4ae653079af52d5a424ba9c4e438a5d192988ae10281d40b97f9403f9455e275417005a3f25d5c89e23203fc68b298884cfbf563908241102c7ca7725fe575160a5faa9c74d20bcf8e53a9bae7ae5073c4f1126eab832d94996c4eab932db5e67402783794f73dcee67209c97482eea0000 (by decide +kernel),
   replayCase 9 1232 0xaf52350065c2bee72a5cb7bfa6b5d00ff3288f428cef443e7da2a5e0a5a5d0975f75bcbb39217250889c00a8560fb2fb4a589465ce5b4272d74880479fbad2e5a2b6efb971342720165d6d6dda87a68a1b8b727a6a513f465245c6fd2a12ec19fd2b2e17ccaea5937eac971d731b8e9aeaa110a814acefdfc70ca0517555c23f7c095021e526533cef9899f7e54796fae5af33f339e1a819244c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c93v145 : Both (93,145) :=
  ⟨replayCase 8 1119 0xfa4b7f589dd350cd74f73b061036b03338f3ef0813bea4fc0fd54a7de061711103feb056d030a4795a0c89f8f1d556ce43337d58b7f25fb43f6b7fac294a7d59bfaeb311695c466c997dbfb0db0b91f5659bb617dbcd6c283d6296a7d62d61095063f6b74adf65a82fc0e45a1fdbb6613729fa15863cfa9cbb88e459893f63663cc6c42207d449b1ac7a8a020000 (by decide +kernel),
   replayCase 9 1265 0x3e92dfd5952ba7aab70b9153d2bdb8f42e86f6892eef3163a93d92b893e4d6437759e7acad9c92dee50f643acf41934195965ad0795c1df461d319a289798b419080e4575a307eaa614e3336332b4c406d9051a979b78814679e98644c32c7106feb255bf6f88151264de4b40ea103aec812ce68ec4a90b88180abcf5cf4628b12a997312dc2218195e62fdad89408916e8596a2a2773012d2a9eed67f60a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c93v147 : Both (93,147) :=
  ⟨replayCase 8 1576 0x1f2ba7113ad1786be15ecfe55b60e33c0d2b52612dd333e5cf86d09d6e7900e497d9f0033a9bd23d32e30d24b5b0f8e7dd37d80f871d605314588e5b6c4ee9e2303afba7d196c1c74cfdcd4d397548649f301a4d622ff08fb43dd3f0d7c19da55ae25dcb73ee99f2713770fe20fc4b8d8b78fe15a33d2377311c364716992b733e7e25fb2af5c8e9e23b88eb69a8b88a7ca2fee6e99d8c058dfc2ba650eef603ffc4f70e9a75de9b69bd366ec6d8d488b674d3f3bd6988edcfc733e70d3425a6b4d73e45b880000 (by decide +kernel),
   replayCase 9 1772 0x1f2ba4e11eb0fe69fcb80409fd60366d30298eb26cdc0423355a08005f099a4a2f1b1992b3cdbdf7a9ec4e99e8a05497f4ccdfd2b4e992f6df5233538bf1026fdcb3bf3dbe71d61957a14135fc27a6dc7c3c65bf81386931b3b50d19701ff6210190e8971fe76e1c7cfed483a7420338ff3b70b0ea164db20b3369bdc5d8b027c3dc73bf7befd8bf9dafeefee1ae3e2164533af22ec43c31d534343a3fa3d668938fb9bf104f915a5a6fb99006fdf1c93b7c60c444b6905e399d4874b5c7202ac90d2e39c35dbe1eecad847c225217b1443fb1350efdb8a9cb5b9b767c220000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c94v104 : Both (94,104) :=
  ⟨replayCase 7 1230 0x2e04834209a9fd1b7d6fa8c2431a027d404f4975288294003f449db61a743ec7f4cd89e0154663c7f2c1e21430609dec04bdae96b04a180e9a0d89d566c69faf0de9960c2cec3ea6863a9bd33107e5387c96b097d51ee7986b02a42509e6930e6f0f534de79fa44ce45ca5f692c13a1a1ebfc35f8cebf8d807d13cff441e779d2988b04e6827227316397305200e59cb9586ab9e52730945c8840000 (by decide +kernel),
   replayCase 7 656 0x31018494c38783355bfcd5b4c79e1108e1773ff3d7bbda88e6a658ef2b2de4f0f01ac1600603014bfbe52a75efba8b1e0602f358f340113bd67eefe9f0db6084febbe9ffaf4fb121f622cfd97eb3994eb10c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c94v110 : Both (94,110) :=
  ⟨replayCase 7 182 0x7ebcfa4173ca13baafeddd2ff487d21d56d5210b407da40000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c94v114 : Both (94,114) :=
  ⟨replayCase 9 552 0x18acf6a3fc595c2a87aa3446cde885729d5fdfdfc5b299da041dee6de0f6c9fe0d6cfd77ba6d4d380b324c8d6fad47b92f658c7c3ffc6774d63118608288166ac46a792d5a80000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c94v116 : Both (94,116) :=
  ⟨replayCase 7 432 0x1e603920b55eb75c27aee5cb0c0d72a816f9a8fce055cbe9287921e7c0b96ee4cb39337cd47aec0f5b3772117262c3e52737d5ca4b0420000 (by decide +kernel),
   replayCase 7 231 0xb71f980c3f30246ed718dc98b74fa5ef01a3adb930cb08ad582e925860000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c94v140 : Both (94,140) :=
  ⟨replayCase 7 1089 0xe4182896e3d597622c2804ba54524b017602b15a90ad5b2ec2c47f08b167938594cbf2c2da851462655c81b1764cf70160c2095de57cbbefac405c27f44abe69fa26b55d6131bcc27adf5b5984d861632e56a563a7c59b26f4042ea61b960b94d0d9bf63ace4ffe8c8966f1b91c302b5867cc31f7d1900ae522627cadb5a1b58b2c621e0300613cc0000 (by decide +kernel),
   replayCase 8 887 0x38415989d1aeb63d00862c6166a931131ff74697434bc58259ab1d5695a8e4c4407b70ad0d241f6bb7f781edd90380766d169d8000ef818dd7063ff658fd66694ba7c6d5010ba7f8e468513f5ea22e9f174f886b6f80bd810e7f316bfb2ed40782ba7fa7c260adf7d74ffaccdfb2cc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c94v144 : Both (94,144) :=
  ⟨replayCase 6 105 0x3cc1c06b85848c90f2407dbc2720000 (by decide +kernel),
   replayCase 9 276 0x1c07e60331bba8c427df2eab0acb74876ba1c6fd57d57ee3f30051d6c35b2446a899ee0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c94v146 : Both (94,146) :=
  ⟨replayCase 8 579 0xf963ad123da84c16045130d52fb484e5845cad803f887b8e1832423d6e5947f8cb04598fb0d6c01fc658275a75a7dd1ed3799ff927d87e5679b589893784f0c4c30ac42892f1495f00000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group8 : Group batch8 := by
  unfold batch8
  apply consGroup c93v141
  apply consGroup c93v145
  apply consGroup c93v147
  apply consGroup c94v104
  apply consGroup c94v110
  apply consGroup c94v114
  apply consGroup c94v116
  apply consGroup c94v140
  apply consGroup c94v144
  apply consGroup c94v146
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v99 : Both (95,99) :=
  ⟨replayCase 8 2685 0xcc14561f17bce449cc88133d20b0967a4fc9287e937a4fc595a30e960f17c614f8429156496085640af3a608f52555f7a20b516b10642ce7746358c495472dab0279efbdbbb0084c19e8375a9327b6e948d8f46a8c0c838c8689d292857984b227e2926560ec9061e87a4493270ec2b6120bd6738146217a64fa0421d3a5aede971e350dd18f900daf54b5614a479874fd91aed1c1f589fa7561bd33531053a071b53cc3d0fe8e61fc37af470fa5aaf82bd349e907a12b16ec0c8b24399caadb508ef9215248118e012955758f3cfcaa13420730591907985e852a10628e466102d4c52d3ef4284b32888c2c49048c1562c6b1ac64b25746ca1580b1719218644c9ac3cf0660d8daaf906442bdaca4e0c20c15e98bba39d5e72174b142c3adcc3decd89e7e7a118a22a462533ff14cfef46088ca7d64c3685948f479b76f79582baa2175241e4b46f422f3e1144f38a0000 (by decide +kernel),
   replayCase 10 18870 0x1982fa050cc64b8437a12170a755a861d2582d68f101d0da4a864ae5d0cb7b946f49aa86a192b0e6a9ca73271be394907a0c7350d689d6b002b4e561bd2737170921a1ba8a1387308b7fc3e0213d13d4d90943067e29ded271ff0e577b35ba9c38a37242ba04f5024d908cf8709c7672540ff1ef043d293cf7d5daf215f1ac6f833bc110ff6eff1ef40a0b5c5fcfe1acbc1082d82acbf7aaded6415968b3bb378319250cbd2ce8565ade6cf2097c9ab6cbb748f8305e87ac1442f45aceb6ecdacf409eb1027f1ff2a3647f51121c44ee3f2526f4f0e47b561c40e9d0b232548e1e8838c2327ecbbd3f13f167e2727866a550490d2474d41aa5ba4e3f8aaba4ea956a0a9093911c139147f4c95598c6156732b7c2331a1e83fa74652135ef128c2c85682b87a7e28f471c70a53f038769818e6a41c2df5b2127ac92c82c92cdd13d6c194ff24a8b2de2c1a4e281586871c1dfc7ff8fc6ef64a4f2e501b5439163d9178de3d5ac4c748112caaf41ce7358d27a724bd1998e4fdbe49c6c80425b130511e84c144b8cde7364935d6256663610b08b6188b61c0e535bbc1abc99e88b3d26b290a724b096111679a4ec125d2de2dbaf61d8739dade96964b07b84b23708590fa5bbf94c560f4b0fa5b3d4e6f4d5eb4d7bf0b0b54a94f41debe7e7ccb093d0eefa66923d680f0467c78d6683c5243e1b4427e48b2720e266dbd989a0647a435211f20da4bd075007fcd647a3d280268cbc17820ef625004d19a0eafc9fe33e41bef0d70021dea53546a913cc5ba4f440496e5dab2104221e7904f47a09f21ac850d1da8900b25ae05cda84ac85f6fadb91439bf12f36f0c09651e87d01398522acb3d22d2d4e25992acf3a759d52cc8acbad66de599adbf210e6be45e4feb7c4b358f687e0843d0f5596bb0b61947e87f6d8712dbbf43fecff43dd447eb1d0c84555ca966feee9e0907285c37fb643c225af6b23bef3f8ebef347846c8d91fe104aa21fe11b22e3cd057a3ee17230edad7bab1d7cfc8639d355bb8aee73abeb48d51949175f3f44979a8643adfde2e2e5e7aa190e42f04de4436531c90e6a74e13c79dbb1083cc339a17cfaddc75bd79ceb691f24815838e71cf825f7e097a2283edd71820e152ce7a3b5e9d4a4b05d71c8488d7a475c4a80f28575e549e337cadd6e816138ca8653bc1e092ce6e1b93db8a28a51248d6b86f55d2d54966b7a6a5a1f52b71b7273a9e1e40e75d37406ed23a6e891a2f4b00360132c3d2c0e451d5ceb570d5a5af5d5dcebaa55b01e2f14754ab8ea2ab2931f7a5eaafb7153ffbbb51762c85ad2ac3f053cf514c139f9c1c693526b1a2dc883d06742fb92ea10c4c4ac82ddfd09c1fa8823aade874164242170778d5709a8de75142ea76ef3ce6f379d7689c8201daab2331d9142008a01aeadad77ff74d34712dad9d887ecb3abbaa427909329f71fb4ef4a2427576f42553a8b4d59ddabd4567632f0e4c6acd735d4e3f4d110c4cf460742a53055d4ed6759bad43a74eba48ff5175fea3fd47e9d5a2e20e2ec86853bf086c545116d6719bae57c2eeb4ea1bac756692df18214f2589d6d8a5a2e3c99e66b6469566ebe3383bafd3ab2484e774964492338612193483fa607049ac694cac52d403f9fc4f3830b0dfd4b41f47c1dfcb4510722dd02feca14ece0349883b8471dbaa2eb453fa587ace1383d4e59d7e30f80aba596488cc1d06caecd37224c3c48ddbb08bc51589d1d0e33399c8b07918f161163edc5d771518ea39ceae9cd56521b7b6b75c710e321bb1bb8a2476b9d836acb0c5eaa586c1c349bb1448ceba44aafb36cd1544e90e5bf38363e2dd52830831b10c28cb0ce63b6aca916fa69c70e45ac3344b0cb0e189cd694a6e1b23e82d9a56e16e9734772f34c383e581f2c0dabe6e8d3ceaa28955689e3db61b78ae2e1c64a231746a8ce6e19d8360682d353ab2aecf32fbedc462cf6e2686bf2ca4c76e34db0b3aa2c764196125b13eea4cb32b5df86387341b56128d56a8754b3c6bfdd3aa5aa05602ce26edc637edc7a082cf9c3a39960353ea5d371eab896f730cd43a27d05d898b74db3c30d754ac9334496af9d31cc60fb0cd45e0040e614d69ac27375aad0e96be7d2d39bce465246658d6459f0b4095075e12be687093cd9a28adc2f462709cefb45555a2c639598468666fb30e0a59c1696568b8ac366ac3d270c9c8d56575ab25879c9cc959c12b2d8818426b4359558866f6749cb0f4d64f5d68c28950c1d376d6dae2043e7bb64b142fbd3b32b3a2156112bda467b555ac8aeacd15e9af0f6252fca8c6b2a7721d5d4ef2a0665c87958afb4327b2e3b73a41fd937e54a744b148ae39c40c91067909242aeb1356b787d82a4d48dca55a402b2fb87d9e29211461852e9075a25135906762cf4a1f608d6a187d65a6a24e48632d5fe1c2d838c08cd2ccce532949622c545ab34b3d1998f00bd3282c8c80b07284c0832c158592f939bf81594125ad03759244931cc6c650a87b2eb68b678628bee2eb1b10b016561b08966e7a1f1937961e94f11e3ba883cde81943acb961e24a7dd69edaafd028b7a7a0e785e7d644a61e7655be02250107a79023dacdbc5185531c83c1cde14fea1361a89465078bc62e71d9357ac3ac21d7a7f013feb6dc0fc5cfa242aa3d64cbce539fa739cfce07ce9b15b150d4e81eb26cdd03f701c33cf54c775a7340add979cb1ee229f6bba5beb60a0cc82f3766e3baf463105829ceb453ceabb28d99ffbc557897a5a749c3fba18a2b57f01bb0e6d89de7a5713cc18ef134b1c718e5d9c71d2dc718ed95727ecd6d53af7a7c10f5f3f1c53a2b61d76510d1ce1942c0658b6b3a205e8edab46899d358c6f0b75d846d93ac2efa46d383abd1c5aefcd783615652c0b0ba39e8ebc47ac99295879fca9d1757ef079fb864e8b9b17b36c4e3bd8ec4306d8e7cdf7b2f1721c47f167f40fd44f48bad0c28bacb31e26b5dbd98650853d1e8c5e079b70a2e197a7fb736e8e6583de879312c5c57b5e8230d9b13d896931cf9e910b864b0a45e7690f857d621a2190c29e9f5b696a2313fe9a9cfed779ca6ad490ad1cf42e8ea20bf6bc5c5248258522d89d9b82f2e86d20487fc9d6a18a92f93087236cd483d8f7a31f276190b37b9b766e17d9bec83d30c9e7c464aae2e67e4e61170c158a298668add12b8dc060ac514c33e9a8c8af22b0cb6a2902bc8a7861c63a1d8e0ee963980e0d09c43ae6118aa3c39443d0f7a42af43d3c396a2bf2ea02f07179e66038a7fa6aa4dea7b6027b7daf7cb133d273795953fa3b4874b4c1680ffef7b2a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v103 : Both (95,103) :=
  ⟨replayCase 7 1278 0x316e683a570ed17c5d6634aeb5c3bed8068a755ed1c9ad8112dcbd14848732782a43d14eabb6df689419d3cfb7aeddeb574d150deb575f5f1558f662b55277ff07170c94c7b9a029010a61f9a1024ae74570b4b680dd7cfa8573975d6f5f793b616e579cf4a16825a73c8c098ac559ab1b1ef9324e93bcfbc2d39c175ace7acead9cd75673c8cfc20342017c5339e0b897dcdad5723aae582935ae0b2030ec360000 (by decide +kernel),
   replayCase 10 2080 0x623d409c2972d6f6e64758739237e6f5fa5a3de18c756e4bd91b73cdb05c9bc7e5215682ac34902ce76e7d2cb1e1ecbb28352b547d435504a4aaa90437533b2b5507d4234464ecda1b844a6069575a77d42c3010d75c49ea163fe58f6ec148c4d74c3339c9bd90e62fb6f7098cc7b845ec85f8fd99d1939ff1328e437540939ff3e2f40baf7de8bcc7cfba3d81d1d98c85d038ce732b0c0d4a4272fe2636580ac795bac158f58ac9dea12332715b3aff3e751d95d1e34ac34308bae11ecb8f23f3ede1b76aaac49db7172d664baaab4ae90adc84af7ea9277deb8292bafe2739914ecbd48cd51d972d2fd971b53ea4e3f2b04a61985746324e81af54ed3918f50b0847a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v105 : Both (95,105) :=
  ⟨replayCase 9 3015 0x55cac9601d0b57c7bf645da1d477697529f18ee32e95c65347073058d42051e8c3718d048f6afd1bb734d64eabea8821b01e03524fee0ba551018c5005b783f10f286e71f71b76e335f47636abe33d2d04d29273f6a8308d8064fff8634e3a161bde0f520eafeadac48bf903c46f932cbbe233f11c9f530db5c65c749e9a93f05535f337ad3e04ca3c93eb4a37a890ea2e12b37eb4f12ef07ca0db9d330be347685d96b1b637abac6a149ecb13affdd9ec293f01d2b624669720bd488466837f9fd0a1f6590a62c4f943f0cb1b4ab0935506f87ac0941be1aa0a6ba537c4667c409fae90daf019fa5b7f2ef8bd041ffecd486f783e665fe6618fdb7bef781eb45e03747f3a4366a7e937e6857e20fc9fa7e104fa4cf4a6f23f7bdda15caf4fa82f5d5e83d113614ac45189c4c0ecb020efc9c778271f6b62cc59632df014f6c49ea1af230a112c13045095e6a31d780f282f389035fafa8f167ccdf337b735188dfcb486c6fa87019a33fe5bfcb67131a3384298b3781c82080000 (by decide +kernel),
   replayCase 9 3021 0xcc006181cb9033f038c2156baa8d56f80dbf77febb555fb2272c07432bba939415baa1828067ba47a8559564c48562b64dae96f0e4c0b4e54328dd097303a41fe52dfbd4b0d4b3cdebb520b8eb8e2e278955a9a077b6a4aaa869af8e65c02954114edd29a4a72df80026bc217f759588b6b103045aa15a6b616d36840d2a9fc39c719d54596414bf2fd9ae02b244ae96d55f5b12e1611255dfcd5d12af185102527c387a15dff011062954f8c8e6b491d6f148193477fe5b7e20f492a44323e4e3daf302aa68c6aaa9c488ffd791a4a58d1a03d4d3f2fc3ea2342de2d3eda86c0e13d4528622b9e15d24785b295561025c2d90a4aaa944075540e4902043d50692548a1f3954d4afcad0180d4cae92d25b2e72da6d8529f1b5518d643a769dd64c5452db0a689d64303155b0097272b6ea37b9db09ac54d4a1454971045f2056786272610c40dc5394e4c52dc9f84393e865a859b098831030427278a86230e9bc0dd8aae72a1296594e605097128780f27f87184ba0fbd4c2c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v109 : Both (95,109) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 785 0x3c8be5be19fb6f1717da5eddd2856d527e699cfda4afde9b0caff0d01ce9f6dce6e9f1ae60eb7f81673f8d55c88dbcb739d17a0e69bdf9805b8b87741e33bdf06f6efda70a639b8191326e103521c9ec2b77559a6f7ba31a0fb745cc745e332818d4a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v113 : Both (95,113) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2027 0x400b15f62abfa38b460c3fc116f9386d926dc3e6ecd977b78db47ce3a71c3ade4cc6b1921e730e8d1c16af112ac26a32637187a3b135585213a38fe8e0e4d6c098b2ade431263bf179262b96eb78fbdf9cef23af1d655c89defbc862586772deafe33e3f24e7de502c521c449bd69b103e8fd263f3c14836e4098f4844fb083c064fb0bec2b5a53127fac38cca958761f9e076199e6dccf308dc46cb1aca6e1ad609eb58338241190e8eec3d56b127049e7c52b2470ea0ad392fcbb1b4c457571315c995a9fe362f7ee4d9c7bf670dd65808dc096084bd1c18d8749d699378cc757a5f56745bcf31a44e8b6e6fd1703ad094ac430571aa966e36adf399e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v115 : Both (95,115) :=
  ⟨replayCase 9 2405 0x1c79786e84c6f43ee0fcf2a67fa0bb0a879e54a68648cdd32d710e5aeff7cf3b71ee0fbcae19b9a6143bad877bf3663e256c8767dd3cb5f3c93cdd3cc22cdd0ff77413bbb43e4e00cef84b98a1039e473c8e798553e3a1e33367fe251cf24a08c2a1f5b8f7935e693fcd13ceb7759cd51e37313885d3bf3e5ee167526aede435f518c8ae377474455330a31ab987e9153696f2f797be70d6aa9ca13ff5a31d0eb0f2e6a6cb866a47fa3f3cfe6ed86e4b5675595e2120e735671a7f97397211a8653c3a8518a838854ef2ef5ab8de53743fe8f9cfc7943f903c79e4061522c6f205f0c6ec1a735959ce7b8f472c7d1e85eb22d2c0dfa600f5a9a4cbd7e5e74b18fda1c939ce6e839ce79f9e7f94ce739e15330374627384208dc9de4b7c3608600d4d7a388c7884de21a366dd6e0000 (by decide +kernel),
   replayCase 8 1849 0x1c0321732116aab4368f19d0ae642429640d5f125d50d8df52ea1a7f510aba2299ffe79d2d4ad343d88d0d4f99aa96c8666d9ffb9aa686fbd3d9da3e9fc9ddcd84e385b4ff9bbe79a7f61996161e7a97419e812ead5811684d775fe37970839c078dd59cd4ee2e94a54dca339fd9fd7f53f352c39c14fe27f5f4e7f02abe5e035c86c4e6c006fd199b1ba3cda855e6a27c4d9bf915633d8ccb00e496e3f3283924d8ddb6ecac3a458dda57ff56c0d960d98c78def5135355cb56e6f2f2d595647a04576100cb0fdc0425329cd72e302d0e2d0e69c1814e636189ce70ae99545fedcc4b8c2b39d2a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v117 : Both (95,117) :=
  ⟨replayCase 8 2063 0x5683a6a9b5fcd9898eab73a0f30f9b0791975fcc66dc80920957996f554eee64efb8755bb965d75b4ae95d1ce687723f36646f362fa44835c9af6e6739f2878935ea25c6ceb4d7c2a3fb869a9de95268e75a5624a55898abd28d4457c50a626cb270e7e9334836fe4cb948bbac9d2b16641cb06e2e4839b33a4c8739ab664841185c90f777b353afbc6f2bafbcfcf9dd3ecffb183cfeeb9ef6e073457737cde39108db8bdd66224c591327758baedcdf69fa7eeb18c119c1dd3bdf6c9daf1e4ebcfedacdbae6cc9a778c6c84d038da44f2ee6c4833211dd5c729e6c7708991b68cec28283b984422095c4fc2ce9701ffa8f04ce31531086182a9b7341ce6ebf5cce60000 (by decide +kernel),
   replayCase 8 2497 0xac2a69c88330926e120c79bccc0be70cdef64704ff9c5599aab85868b1908646fa1d8c8539b15672df47125f24bec3aad276785a6cd825ad1e4e5b3c678eefaaea3c1f363ade751f75a7302943448358844883ca02494124d4de5df0a6275230e2ad29ded1a4aa98a2fcddb6b287811ab59cdbaafbc0fb14ee776bef99ddd3a19f6ec5153a0ff15bb21c13ef02a57e58f2ece67683c76ec5581fa8189d386312bbbbbddde4a73d47bc0c73570c2983e7c774f8b2cfb14e46e8e85bca4ee7c710b770ebf9c91c8584723d8226eeef412be829b95cdfc31a0c217091b37f0c70c2ceef08996bf2ae50a894211b13c584baead833e4b760e3277239414af2d112c1fa6df64ccce1dd94153304af5dc8b0a368b66e60c4583072426138e864447473b9d84e31e42c0f5d246130209896098461a41602c06b811e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v119 : Both (95,119) :=
  ⟨replayCase 9 8262 0xd72a19db8f71ddc5f4100939d2726e89f5eba13c257dab991240948ea41086690713421dcb42633e19903cc3c2447014015ed71374894fd8be17f124d14f15550b39d4d549663701a71579cacae09e96083971157e785559cf4fc1c2195b9d2243b113c554552bd7575d4b7c107657b2af8e17d5d9db3df50d27c1f5ca8fe9ce4689663cc3e5d43412129dd6cd5ad64698e4dcd570e53a4f487703a5a68c495cc4aabe2056020024a93b2ba81f003959342ba0a131446c4e42feadf65a9062161f832a12c6c45748101934aa46c5228ac01ad3f383b030750926e6a4386dae188db8110ae4fe0b05cb8868e429042909cf9ffcd3c097c4ee04be3fd595835ef43f09b25a45057e79936cc011533faaa28443e165427d50a2aa70bc1ae32015c809cd004b2a58303ba31a95498d54140d838569a3e59415c8281e52033641f0aa0a5519b08583870a94b19930afc3eaffc59e4900257119c1ea883cde896e31f135c6e7489b4041d55c11edcbb8770219d4d5e4e77c50ec482767139b88154c4273a92bfaff502ef8a98f50f5309c631efa934b4afa438c0e9da75e26527b7c7cf0f352e34e6bbe0943a12a5353e20be82f127cf1a03b1b757e16d05a0b02f6ee40ba94d43745c48fe5f1b037040f8dc1d89be32cbf979c5fd43d0f4d3e113a05ea4cf5266e1f77b172163e769cdc592b4f0cf211e83a68586f1779864da4219f3093f63fc112da113453605eb5f90505d7ba8d65398f6de4c98f82f82ec05d042907c29abb2752106832fa35796ebc9325b42c84a93441a7fbac4d20b83a5abfbad14c3c4d7b9df2f49f34108bc635e6ae5271262ce5071095d49dcea42a49ced1432a4e6728b84a83cc00094a05df21f85a73c63160730f72ef766c91a1ed5d2a4b7134531bf876c08595f0baa1a79181ce739af5ad260ddc8797063b9be06a2080270ae549cd58f236f873e405348bc6dd1748dd55d45d481c0d7d345a10bbe58c6e256b0f3cedec66a840bf0bfc3939fc38f379c648631b28bbcdae4d86ae62903c77fd76c7e9fb1fbe7f0ecdf39e6ce8e951d14cd5386645304f3e7893214de829f0e2e85ed79c650bf8a108b4b8c57762175f18c5b75ededa19bf00dbd2961951e2a6ee2b0f3a484e1774f527f833cc2ec473644d285ad557abffaeba7c5b2a7ec7c630ca805219ee5c32a2f733b1bc4d49eb5879578e2dd2375ec73b2c7717e429cfdce090fd05c61c25135d7942fb81f0e175030cc321f9ae1e0d53d2cadc6c9a079c0c8be4129c81ef3c82e36c80f3bad0be5cb03cbb039bf511502a11495e75421b64afef5cd4e233fdeb2cda65d0aa0b9acbb64abc9e6f3fb2c803b255b52955fceba52337993e7ba3de7791e7793e7b27d96487de771f9ff38e065cbc63379f67ff95539d2d5116193fc3abfd96a829fd204f1674b2eae06949596fa5a19c62bf004320000 (by decide +kernel),
   replayCase 8 2761 0x1952b3c1195b1d6104376b93e8920c1358307fde6e02de1795e72ace6c7079707e0fc1f29878fcf2f91507dd6584071b610c205fa10b6ca5c0cd67d44500328011c8a09ce96f6de50f823fdec1a6a96a5a130b2cb28da702242c041c22596756a12069aa84bc8539ca84a5890f80b3c61d9ee5c84e50450af485858df7430c23b98342721865c193a1e922a03a8a4e245b513cd0918e859d39e589ccb5e741b8ae221a4e2d1ef5cd95e1f229501fe62c64457460c999aa2408fbe2a50649cd5c743c87c85959f6a9341ccb4863ad0685833a4e64406fb0d7b5d79067446e5cb80527490034b6bfe88a5a6be191d2c8fd634b4378cfeb1de19ce96a58a8c09fc41ab2cd5c14616a227d5cacd74b2b59cd706e3f9ad49ac109b817067e1c2dfd59427078eb21d4203b4d71fbd6121cd489c806933a63aa5039143d35b54710157be4150d767553a6acec6e4b79da7e3f4159aea72a935ce535d4e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v133 : Both (95,133) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v135 : Both (95,135) :=
  ⟨replayCase 9 3602 0x15a0f6bae68e9b75ce9e789cf1b2ee6778e69a4947c2f31ce6bc72f8f92f176c4d9af92e439c2393ad7be1d6738e57508bcf6e5f9c5a7558452532562a3f1f967a3972d6849c2844546aa3038e78b5fd3b799dfb39b979bac073c3abf1cd1539e789cdcb979c72c3e1759d67372bb95d65a395979cd272d4fc1d1cce70c2bd058df071ce58a289383cc839dd5c52c0d883ce635670734560d59cc734ac7b39ccf4daef858f9cd7d278d968e6b652df41e9bde59dc75ae9fad6733ab44a9922a72ebd40ba95a2b65156a78d5d46a473542b4cbad5f39d5b106846b412f9b54b90bd691c9c3d43a8eb4ad92c1c3ef931975c8fc8e3d43851c8d8a2b88eac87181db362ac607a8282d14b8d552cb3552393a779ce0493e0e495520efc7cbe55512276595d3af9ab34547319ce67472ace74cce6ad339b519cf215aeb7b322d83953a39455ad284ad9450672cacf4e561a2f87c0ce72352737cce6eac614d42a2549f700e5673e5db60f51d947555e78b17734cad4d533a4d481693a6b50e90e115e56d26f3d4292e3e2fc548add2d4a694563cb91992b65adf55ae70edb9b24c28c4e6ac7ae561ae322b6f878b750e2d7ace785b96e9ae1679a5dbf6224ab565872ac840000 (by decide +kernel),
   replayCase 9 3058 0x18256692d22ad22f3c48bcb6ebbc5c7339adc73f2e55d4e8e85587174ca855d8ca288b5442b3f936d5d67f26f4b54286503925be30429e97d2c4eb434b45c43acf4c638ba2e499d3645274a9f2b4e8479a931a07552eaf37ad4e3459623983e04757f327bcdb514c118b2b3a31f424e1e67c9b40e6a7f41dfd457d084a128ad214240e393aacfedfc64a54f409308cfd8a996239acd03fd710383dc7d36481ff4c902cace9144e684e8c9f6f11624096e7dbed57231cce6cbf64f6ab1ff54fe8996e523aa0b564c644a80e9cf283ace18e306c731cb3f79b2d99ca090d8460f1ce3bfbcdd639961d5fcfece5454e13837223d1c4559d9a61e2458e3db6ab24cea90e756495d116394a8da9ecb5ade216b1b54038b54ade32a82323edc5d7a8e39aba433871cab39efda436f6d6a0aec63c64ad4e8442ec8e49e279cdab2c0c739b0a2070f54a4cb105a2a9325004637ef7687e1162736de6a7668e522db855b9faa503ef6919d4aec66952720b15d93d611945b39a1038e6396ac472c4e60000 (by decide +kernel)⟩

theorem group9 : Group batch9 := by
  unfold batch9
  apply consGroup c95v99
  apply consGroup c95v103
  apply consGroup c95v105
  apply consGroup c95v109
  apply consGroup c95v113
  apply consGroup c95v115
  apply consGroup c95v117
  apply consGroup c95v119
  apply consGroup c95v133
  apply consGroup c95v135
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v139 : Both (95,139) :=
  ⟨replayCase 8 2502 0x1569cd025b9d0a337c6934a0ae99bd2626a062692134e5aa75cf17dac5f24ce7bfb6aadcf6bd08f50b173f1e638e726b28b68a3601ed7d171e994d0bf950d7b6308f73c2166b81742ee7c7b6aa8ba368b3312aad41044c2d88a3d616ba8fd504c3960810b129bf589a704855e1673cea3575a9a734157cdcebed73982126342636d63efb3e478194c0bc6ba83971521e4a91551552a454f6d6f673546f9c6d34915d40e46f96fd9675568bd33a837f554185677e2f70ada9fe07416240b9615713baae9b3f7dbda8e98d95c3bb0d66f17ec4bd5891505559f7e938f76277dfab907ada653f03b873eecfde6ea1bcd39ba6b557b10feec44d3d99e0cf9e7165e057cb134dbbe164157cab7a490621afb31a82fb1905962297d8f7cc19e3ad619d2d7988f3c43a81526a04b820ebe6ab941cbc58a08ee0843b2c0000 (by decide +kernel),
   replayCase 8 1237 0x1024c6c9701718cb262e8fe87309d2c6196297a1cf582c9790b6f60cb4b383e7331a5962733c2c2db16b6ad64ac0ca687d92a54299560542f43bad73bef5cff5108cbc6c42f051b90b569161155bfa785998fec7bbb7f59666b3c2b45633b8399efb73ce02dea30f8c445d1223701fa844c0528d92b5b1b3e56aeb31fc56cde9b5b1b36f0d2d64fec79cd2c0c230d22d93359308f906d69ca7302c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v143 : Both (95,143) :=
  ⟨replayCase 9 1375 0xf2f5e12fc4bdc3e2e747166ecdefb7617c6743e44d79f75a8e50ee1aea67f9cc0e179c202a399ddc8279cb922932e3ca7751472eb859c060b6e7e2555082edc4f88b85093fc9c073dee5ef0ce605daf7c54c5ee0fabf48d3fd01532ed5580ea1f672b5577b94b8ce17b1bedcecc20aff60527bb91b5d4d4f39180d90c3aeb01cc2bf3493225114a2fc09e2feee82cce1d57db6aa13bedc2bbc3ecef4881b568ebeceea1036715a1356a8438a0000 (by decide +kernel),
   replayCase 9 1269 0x3cbd7859554073af3abc9b362608dc271cd5b85e02e6aa1a4e028a765f530362778b53610dc2d78e9bc53102249cca09c304c49cc9ed8270e686501913d8456df5b2aa5e165b60a4337ec7068c43f0ce06d4da8f71a7256305543f22554e39ab051ea43c01179d90cf572339b87598847560d503d1cc68f02143fa5339d45791c3aa8768be88b2b4a049e91796e2b5cfba1ef6d1191343644c31dd1cfa0d0c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v145 : Both (95,145) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2037 0x3fc49d55da812c007b899dc2e4b312252556e8aec3b06fbf15dc2d9456f5b33dc4aaab9836a1057cd52eb3f9a7b23723eee40ccfb61d32bf7e72bc4a497763877c29af89be2643e83230d5826446d99b847332bb0f1291675655895556f5d34c85d19de11ff3f703519f35212699d59aaeb351857fc19557f2f44959de6939865d191b1fc4d2f6c6c45a263d7df217b0f04b0ca163385b04a1b0995dc2893548ccdb9fe24d65dba4ced7a835190aa0307499d3daacf683f2f2bb84eacedec49ad0c2c20c2bff81577095567fb72a7e07ebdb97125353ddb951966df5b9fc0d9f6c25c0bc5cae37d697399f90b78189390b7d8df8159f61ba3a7e191249cc280000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v153 : Both (95,153) :=
  ⟨replayCase 8 2753 0x157593a3d9c10fea70104c579262c84839df671d42b810efd49d1ede49cf7830ed5e672b94b57d69399a0bde0f6a21c4d49dcb9cf832b47262f0670649d939cde1bc357ce71edcbd0ae4ae6738f670ef3fc6793a629cdcee7cff186f682d36e7f9b10b99a7c45ac4085a63fcd939b9eeeb989773f8b8bf0201ebc5cfe5d48f7272e05380306da670e50f919440b2747b39d92f6c644cb5912c5dbbbdf64ac95925369e739cf73dd54bad6f9461703f1835cb75f5ee7414e73f4e7791d4161b081b125d6411618d602ee049e1cd993b0caef24346f9b17dcc96511b1938d61cada2ba3a30ea1b4ddc5b4d69bef9eb1ea193bdc5d6ff865c3dcfb25ee97ec9d3f923d75624eb89827db7d44a7b6e11382fde19cca6ad2d07b747e251b9d7d9bffeb9cde13707c16b4ff31b36c1ab45de7fef1a84b66cb0e770273510231784d19de16126a524991ee16f882e27c2bc19399273b8970f0b288200000 (by decide +kernel),
   replayCase 9 5533 0x554cc09ed6563762a259ed90969888f2e6d606e273221e0919bf80c1f9a959cee5b0af36f0c1b9179b49e09598b48c2b39a3262aace7e0960830a1cdbcda13f28736f0c19e4c1041d8b31660a74f2d0a2fb2d6095058ab76c49790a6e2a67f809943d4e6d566b667398cf14d641ac16ac15262735b465d35a8f5b43aa837bcac6ca2a36a17030b29069d9c186e3e8e559ba6dec3a79a982348bac52482ce27659b0ca3654c3139f0374162865065d7e1940e64b039cf72ffc3d21bcc36c98bd0cb0849eaab88273d94f12f7346f53be190a1b3466afed9a9cd99cf8de582d8707839a701ab0259679a56515de1f6df1bff2a9c129307e9abbbbfb3832e15c11a7ccf3b40b47a6b74157045a043fead840770ac3d941d88f540ae1d64e98b23de4ef0945792e5de4bde3b44b5d52906455855d66bbaaaebdaae08c70e4b17bc6b0c32c4e65f052a1e1c9cec40ac335d519ee37e56085666a3194cdd479e256ecfdaeeab4b0ea37995463610cc4ff51a8dd982aab21bb3b086671bb3b40dd6fc41af24fcc5ac58def631bb012c52a8d875d62d7276376bf89cff898b6e19e4158b881b89470cb2ae93d26af4732a2a68119c32aa9278e4f60bbd139b76b0242a036cd08751b5d9a9cc6aed39769d97189750ce655add2c35bade73ad12aa389a0b792b4571d4c0aac72bff2ba895c235a2507c4b74e7e83a5076e871b9c6ffc5acc9a6b44648d673c70a3719673d62a2d35a9c75c318231d7643bdf96052ce4e2945cd44cb139979b512de5ff314770cb7971c1ac455082b761886d8fad98a2f69d0b56c50eafa458b129d2c841314aa8de78466b86ee9c37bc3544d79437867371f1acd7e25e6d86e0a4d277575f456907b09545b230cddd9bde3911e66a766bb7460b7ca0fe1e114ae9d4669087a89648279b7fa1e4b516e1d1fa89e7894c483c61b21545a2f04dd3f380bf66382cd6ab135a00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c95v171 : Both (95,171) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v98 : Both (96,98) :=
  ⟨replayCase 11 7902 0x7391186bf586bb8dd5098a232a5a10de73ccfeccfb55bcceaafd303b8bfd53388c28b52e2df037ac47ef479d8e7220c7788adaed2014d710e60e6bb76baeb667364310f3e19b0dc2205d7289cce0f3f39aeb4770e602f6d43910b787241a391d662400f210a3b1b6eb56068bd9ed07a05b0db85118bf06fc18daeccdfd5f99dafd614136573569e70271a78c170e24270378bfd56eb38822108102a6b8b4179cc7baaf9bd9e1d6bd57eccf66496dfeca8edaca6e58844a7ffb27c235fb56fa2ee90fad82300d16bba6b2cd7ce65541413e4daec46ad4b717aedc3e642a0adfa020dc5ccfea755c730be1bbfd78dede781916f10c388b5195e30f371b603962ad1b9e436a2ccf81baae4b5fce74139617ccf4f3016175ede430b35fac333be0554d6e656b6a6eb692dc578f9cceabe1c3e3d4edd0bee65d1b7032c6e3f498ea2b78df38225f62aae00d7d6232a16f3c0ce75a0679c4483828a0d3ce59f9fae2d394f86372d47ba6d76d97445a85a8bd63ba7b4887e7e701beabb5dd34585c2f11b470bc3819c3eb01ccfd6b33dc561c6671dc9edab0d18b8ab9bdb4608d841768e62e61717aadcfb6bdd1d2f6f35f82bf5a5f5b78bac88c92991add8b71703d62f6f49cdc38ef21e22f5fc836e05704340c5940b5bb1e93c1a8aaa75005a7a4eb8c1b75114653b4d7495d70e1d84ae37a3d2637675c0a216b67ccf6447d6add80b1d81118f06b7e9260bd2fede20bf06e9761a19e66608413cc6469d25eaf6ae157fcce492d526e395001021ab4bede960c1ae9a495bd9f5875f66778c35afe470209a231043b602aa64bad68a71453878b6aa49aae77adabcdc77c5048447455bc251b4545d71c8f2106ceb6d9bfdabfac3fdfbfbf088667f53aaa7dabfb80d0c37fb29bf5ef6350eb82ac3d02a05123746cfe4045b8626bea25390d878e8188daf6b54e8f72d5bb98efe8d18580bc457d5ae0ef55b02f5f8afa8e2673eb189864738394e436f046f4cecdf876e2c6fbab108c80e80e80e98beb4737b78de26c1b83b33e06d9b422768dbb5aa6af78d55fdb3df36d55569f0cbb366c5ebf8130d9020fa01bfd05d31d5767e7757d88a8efa8dbd9f139d9b5a216ef3f55fd94007f7cfc0511f4ba21beae5cb50b945872839b3e286b33c46d107125116cced4cd1afa67077991aa8403433456ad7f2a2aa75ff5f8567c554fc6002c23aec4e2ba78d795b7d6154d0444282256daad088e9eba14cd409fe1fe73f39a6413622a5ff55fdc0838fe6ee3fd4489a1feabdbc6a368236f6355e1c0e81a82376e88f98f33b568619bae06eca6357c33d71d6cc44ce64b51a8d8a79a667209761e6c2ed3c32bb76821b9d7e72fffa35868c2e0d7e61c98a45d068e46d3a497680000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v102 : Both (96,102) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 543 0x5b2a3570a1e508613091d44a35ca8a3808bd260128a357060efa890fe8261143d801174966753e6e70a18236e2f6028609e470e060010601fad7dbc780442e6771d75d800000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v104 : Both (96,104) :=
  ⟨replayCase 8 1017 0x165f4f11afac7c021b2dfa9c3e3a0840a1359b87e287f2cb6bf44809333fc5bdab25324ddb9401ac491bd1d688999f6dfc1fbff99d8806766db9403ea46186a3230b9f0aa2211a621552c22500e00a6c39ee379f82795709f742823c3e005f3f71e2f9957ca47af2fae89eb842e186b99c2bf8e83d755f2ea2e16a16cd41cd60000 (by decide +kernel),
   replayCase 8 846 0x2cd6a0f589e1b2feb10220ebdf620f33b5d3ed68e887b013f5ab1761ac4cd733f0a44cda26cb0da2626760c6e3ebc3d81b32f97f540cfabca3d72f68dd8b2051b1db62350f5e793db158626c9a98c721c81edadb6cce11b0a548c6190958aeffdb35631ed06320303d760000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v108 : Both (96,108) :=
  ⟨replayCase 9 1269 0x333b853d4ea01fc7fa9cf1e2d0e2dd35540fbe7b9caa9cc2786eaa70f5fa866a887aea6db96a4f5396fd1e03df0323c487b63f1a2ae1453faffaca0850043999c200f59568785b000e3d6403c281f4755863f14b78fb02f993ae105477fe7af00fe2c57e29e0489ed2c30df7c3f53da51f6b3c085c5adaff80f43c08afe918dfc02860543827e09ff6b31e2cf9170dc2bfe342a086804a30d04798aaff8d2a0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v112 : Both (96,112) :=
  ⟨replayCase 7 305 0x333b560885c9104aba0b2cd45bd8bb1eab5fa4a230b1be01dddfc585da86398d82482b66579ac0000 (by decide +kernel),
   replayCase 7 206 0x4c2d733858c450d435be01274bde2596f5fe67ddd59b0410d5700000 (by decide +kernel)⟩

theorem group10 : Group batch10 := by
  unfold batch10
  apply consGroup c95v139
  apply consGroup c95v143
  apply consGroup c95v145
  apply consGroup c95v153
  apply consGroup c95v171
  apply consGroup c96v98
  apply consGroup c96v102
  apply consGroup c96v104
  apply consGroup c96v108
  apply consGroup c96v112
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v114 : Both (96,114) :=
  ⟨replayCase 9 1931 0xc56d5c7308c9411e503623619103dde52808ff707865786b4469e366b6c8043a20c2f3414f156842701201308f6ae3bf7db502f7bec17287e2ce733b8f65fb2dc9455f8822c80e04b8dc822331903446e47aef10c8265ca87ad501fb1c4632e21421b7b32e2b55963d71b7ea91f951722f0959c9e0800af14827e00dfa8d9fe5c018028e3d79e97723a061aef21e49b9bc7d0bb0decf93d73e6e18e164f64c2e6e7e8f53721e002bc47ec985bc66ef64ee9ae7f6d8c82f5d13f71575d40bbbe1a72492dcf50023efa2a6e72e6f711cd822722e43ff5f72f66ab2ce0abc2d001eb90c029ee5cb8732f5f2faba5e3dcfee2720000 (by decide +kernel),
   replayCase 8 729 0x166b8adb9f7048187315e2b70418cfc4376f158807d39eb194f2d94803ee4d394e1e440a7b5c563a0497166efb80f6e7979788f689e41fcf399dc77efb6a66c1008335d0c16c2e976ae062162040260351f4bfece17ad5036bbb0c20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v120 : Both (96,120) :=
  ⟨replayCase 9 1209 0x14457d727bd8678ef16cc0e2ef379491594a3c323798cfafde7999f2f3f6280f6d1fc2fd630b1f31fdc08ae3f7a1feb1f70a0442ea9f17643dccf37c57343c34d6b93e01158fd5681fb996012c000f439fdab1d81cc7eb106b9e7fd98b5d09d80e71e9e879aae321f0f1e8b554f85e4356d3f619f25d8055cbba478e2b2d80bfff54f859798e1781a00d4f187adac72f0b97820af06bd6a0000 (by decide +kernel),
   replayCase 7 760 0xa223d727d8e2901e933ea2f7a7bf7d62f6687eb9bd848148320e438afcdf15e9af70a2ceb9bd93a0df67d2d48907ed0d98a39ee3ba880ddaf7905f639046445aaa3668956a164b57eb91d614eb3021d7f171ecce8cee3d2c33f20543603ec20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v126 : Both (96,126) :=
  ⟨replayCase 10 5440 0xb667f5384c2ecf5a5db0dbaebbda114af24c471751545547be108118d4ca1a7852499f2630a4904ae21ef388324881daa0a82fa6c5e011492215c53640f0084267cbf249ff6be67fe826a7a4910de2a1a082925b0df2a6c9ff411e1eeca0bc62637f34fe69b26396c22f1898c0788a77a0f8b7f6a904135a508df3259b4f084fe353c8a9cc3dd753337beffafa03e635e057924a5d7848ddfa7f70da42579f2d7af0d7cdca65b22e31aebf3aa9faeb33730ae404357bb2f106efccdcc2b91e6418d7201fcd883778c4452b6c3ca667e59925f24d1724e676c452dbb43294ce9ee5c33933e7a3d49400da7747abff0e6ce46e83f6cba7b646b81c81ca0d9c8c6e7ae97de80ffe61de31c8387ff067230e3488dcfe1ce8b82db8d0b6ee5cb673ae97d8173fcd07db45db20e70f06f9c89db6d93723ab21a9257dd39247a066e92d7926cc8c9eb9d02bb9de7b92bf794606f24afe65d73cec0ad97ef2ef6ba44ee832558bb9907416494178adcc931f36723408876d108add37b41eef97de392e82ebc72f673e275db39eee8107324c45bda4ce0e46ba0d97a05d083effb95c0e5b502e6579261c1ef55c58724978924b5f79e4926f3c93280c94151f56492deacdb0f80b4c6e9ef3f6d650854504a96e2c9230f3b56cf17c4834def385f00942505c399d435b742bb021cd082edfbae06ff01775f09b91d066425f5d703ab6d2984dc8c18b9ce2aeff0c0b8b0f0822c3cb89f22739d145d40894307201bbaeb803e3e0d7dc5be44eda8c4bf5d040be1e6d135b75dcda51183900d69d45cc0d1401a01bc026db32e7cf01028d82603934b6302e31043695cfd5dd64e46416260d3e17c9a66ff3231105c7593789b79c34cc9211dd4de69243d9efc1bb9cdfb6a30f16ae3ea0ee75a510fc2570628e92693d569135d826abb441308c37cae2f55e9ea28308bea1107c500000 (by decide +kernel),
   replayCase 9 1915 0x594192a89251451eeba2377d2d02a58c3270a0a8e7cc089572034479202f3d753a3cf2037d753a37d6dd801a27d9744fb2fddfdb61bcf5b492f69d24986b64f7b470d6b68ac8efa0623a27de9159249fba75b7dd36a0724d130e612ebbce124ccf2bc39db52061cebb9275b439d77da8a26e2e53d7e249200eb6e000d59d168493ada1cebbed449744c39f0875df73cc1bb1d6a80d404240f21f318ef90a899d296f37c0b33ce8dd4eebf5adbc5002503194279822303a29d652509b9864bb16de1313640211a7a050f934240844f9f55d776a0524e67206c9ea1100124b4785c510f2011a667ccf70249cce4f435760000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v128 : Both (96,128) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v136 : Both (96,136) :=
  ⟨replayCase 8 3127 0x1aec2d473b1e67ad005b2f538ae70cbd1fb0c4cc7d3d99d8a794528ef55faaf33b04632101f2811c207a9e1bce0bf73aa92667811e0bf678333b83eb5d587ab08aa5ac02b576d1442021133100e106208b10199f9656bebdcef55b5b3ec1f083d663caf7eefacefe443e8ea6609dcef55faad6eca715f71cff55b0e5725327b5a6546b8a510352350690fa2a820039afd6a0f9f007aee17514457e3c067e6aa2eb64302844d8cceb316bb2f5fbbf68b8c42c62aec05bd73b748e5e62d667059c45cd7b9c7bcc92f9ed5e64a670cae4ddd3ecb9ef342bc86513d4719c21ade7e3c730d45cc39727e675d704cd7e96ccf51f95bcad5baa7b8ad611564bd51cbdbf4a49751be7b9d2f715d6f51d474f773bfdadabe497eea342cb21172e0e2b47a5efdb96bd2599d8c53725aa999d7601174ccc10199fb9ce5cace0fd11fea7a7ff16adc1bc954e6b3f7d15ad77550560686acaea82f34504422bab5057ba5dada2bbfb4134e693eb7fe427cbd083e42611b427c3503a97b6ce4f461a3d872e3155d7bd58b9cae7b00000 (by decide +kernel),
   replayCase 8 660 0xb0ff67328e70ce1448289201c3cf0647e7a3c0646b171f7eefddfba8e1accec0daf493552fdf54e48051c3a4c0341a9fa906c30a0cf869871db6cce4f43307b0e09a8463622e3f7258edb1e3f5aea4a7752300000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v138 : Both (96,138) :=
  ⟨replayCase 8 495 0x4565e2ba078bc63efebd87dcf42de7c045b8a7d023b3a3ff5aa087a321af62e82f5ce00effc57f8f77fe6ef7ee8c73410f3a8d0a0b8262ba0a53db62b9720000 (by decide +kernel),
   replayCase 11 1126 0x22b3a7e91fb2068670430cc5720940089c6540adca089fb0d907c3db11864fcb80fb2190722e47e6d3da66f3e460761c4ff647e91fb21a1f449e843483d9ed731dfb31ddb8e0fb3bc1cf17b5b5f8ba276413a789f385a81bbf9da7f428197cffb23e06fb20bd1f565ae9c2cafe91a262ece13a53c5fd22340fce0ef3fa2e5b4274dedec3020d3431e834e49d0c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v142 : Both (96,142) :=
  ⟨replayCase 7 144 0x1ffa4f00b559bb07b961172ddc85161847c020000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v144 : Both (96,144) :=
  ⟨replayCase 9 1242 0x38eacf62757a87e0ed1bdff72273ec456ccf33fb114f65ff485627e6745c8458341fd336600010bdceb8611fea6200027eb98003dc3ba623e8ef62ffa988f730cb9139727884120b7241b30b84f1665c814e6cdcbc21665dd7ca5d52aa240733dac139296c729eb2725ac3fafe8ca945cce8a1141f53545eb2e2d0facb25fac9122e820b81c86c722a20fc6deb2f59538111e7a88a855c95a6225c00000 (by decide +kernel),
   replayCase 9 853 0x22448e0ff49fb781da2f70c4c7d9371d59ec4eaf3c5131258d1b8314d20a483ec456ccf33a9ccfec4f65c4febf71eea44f27fff4f641d7b488004bc48835a2a7edd76f09bba88b204a2e0f13844b4e29a869c06e977b626d19ee189912768a0088197165d997ecba24b260000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v152 : Both (96,152) :=
  ⟨replayCase 9 2056 0xbac3710f1420442c6db31bfcc38c86c667cce1602088fcde16a37c8552b8f0094387dc6b08bffac6d9496a840e03560c311e67576c0384c0af64b5faef843f1b077755ede07e360fc8777c3dfe0abdd4f8c3b3d57d59fa140e25eb4a838bfee3e06f8db7d2ac869b76793d80e09f1beeefc6da234438b6dc0402ecdd88ad89b23c2a859f7057199c3178541cbd714317d583cce155418f6915ebaec18bd66bd5314c8c0d3174813d7b5518061cf8c3b3c04720698554e53ea9b8a3634c45fb61fd618db0d31686aa45c3035333b5ccec7753b3df0f73ce15bbfbe1fe8317b1be635828eff38b8194baa42344311e671fe5c406e42d46c7ad62f5962b125c9655060000 (by decide +kernel),
   replayCase 8 1024 0xb45f508518859aac7f5715a8da87eae47e511f54b175f338246419f37a1d6da6e01d03fb381fb3b33d13135bc8723f021ac989aa968a5aa96e399dfd9d77798a86ebb6ebaaadac5e8b01c817ffad59603558c03db6703fd9ccb21ccec4e999c14305ac5e1fabb1cc341c876d588a7cdfacb7f818e58705c73fb3bd0d433c3cde0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c96v162 : Both (96,162) :=
  ⟨replayCase 9 1906 0x2c8a9d727af18c3de275c2849560c5bc7b681a0c98c5e6834b00f5f0e057b0238bbdb8df1c06c079afffef70bc63752667c14f2f5c59d2863f3dc2845dfcb8c6b85052d39571d5fb58bdfa29ebd80f15ec0e61414811570af1b5a78114f3d7517215f012f8a3d88a7660f5c6bb651c3845c2847e061972e427b9a804572784222af2646c1dd33c50c954ee8391057093d50d1fa2ea00fbafa81cfa4c2e444bbb4fe5d6ce457dc2272e3ba020d45517503472e6a20b9c1ce4f402bf3b2ee57724979471cc2e09cc2e43cc2e4248daf7fb9dfe4a51feff16757fa8e14239d0e561c88790cc13365ca8087fe6e8194700000 (by decide +kernel),
   replayCase 8 759 0x5911b80b249708cd4240a83233007059ae6bd3ba6f4d8e4bf28b350d421f620d4abb4da8e1c044e11a4a924488a2e0588097048fb23ed9cff7e4535b8b5a2d9912300b20c8854908500dc9ef6ca2452d6b0a667b4e60d842c8637db81094700000 (by decide +kernel)⟩

theorem group11 : Group batch11 := by
  unfold batch11
  apply consGroup c96v114
  apply consGroup c96v120
  apply consGroup c96v126
  apply consGroup c96v128
  apply consGroup c96v136
  apply consGroup c96v138
  apply consGroup c96v142
  apply consGroup c96v144
  apply consGroup c96v152
  apply consGroup c96v162
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c97v101 : Both (97,101) :=
  ⟨replayCase 7 1621 0x1d4058319e3150c55555eb61912667850f86a246d156de490b1465a1cd4fe09436f3de3c2188c0c5171555518454aeb757a5759b1c012b20ad9b55a2bc20f2564474575bab43ab891037dc4daeb59b0c9426c23f40ad9ee2a4d59a6da486aef0a768eb9f813fa1751487b05b2cc1dbbf62d590f4e798ba653fd5843344eaadc340b567c8d05436e5877b10ad39464a69d0fa720d835d22a429f098426daf20d8668c5534387b11c86c2ad159758327e62795a3b46a74ccdb34e859b559e7ebf792991669d6a404075afdd40000 (by decide +kernel),
   replayCase 10 7687 0x750179b7275cee20e2ac49c419be95f38e683408744554b187d3b9ce87520c26747e5019e6f52a9a3d97f68fcde66737c55cf4d3fc87c07cf4e067b2297c279b2e686e6d1571e5b3d9c3462a71264ea4a7538ba17273a1a88d0da1795f990a28328394562a95af9aab5535515bcf0d9b0d9e6de6d6cd69fe5f3323a4ccf2faf1b1463659a33a0e2a65c6c3bca4af354946f52ea80dc0fb604d8b714f6ad4bf5dd2b4bf087a7687891a2998a90ce7cc9d3b4d3a797994dd0df5e27f38b4db4a553a1e87f45a7cd43791be71679a99dbc893de3ff7540d4fcf14bdfe6787a0dbc269e00c0833f213f78b7419fe9d98fe91e2fa142b215569b53a142f118fa09b8f3de4719ad1246e8858cb5553f195e7a3d965943d3b7f7e91683478be5c92154180c42c78783b1e170c5fd3f315177f6f35fd7488a305587bcd90598df6af3d2a80beaaf716ef4e30ba02feb22bfaf2ecd8fe74edc9fb0fb0f1130170af357d9315633c6683a673a5db99bb6d242ff27b692220fb91224e64161185e4285dce147f826da7bb357c15e560d94c6715598334b24e9e5eb30e948d9866feb14bc63cd4cb2ae4e6308fff27227672cc6c131f38ea66278b4666308c8791f529933364eda00b333d6129d7b0a4ec14e69bcd79a69016794e0c9f98a2ab314fe5acb5d9cfb3ecddb0bccc28c29f43c55a1a69749e65d53340304e5774f31455663632f31679056b69930198a9d51cf257080049a6e991dd1b1a98606e9365b0415b36af07b3b69f67a7b0e5d2bb67f4883990dbc5ea4faefd493e673d874d3db3dfcdfcd0db50c7a276cefef96f08fa915f527d55b670143f748aaa43d3be5bfaabd13f557de5bf80f44abb85b6968bdb7f3ef96db2b0557cbc2fe67e89faabd13934d9ab7f0d46668cf56d3991302c5de14fa1cb127eac975a6afce7b68d3e71fb3efe8154c18cf555575c6f0c54ac55bc59a34ae7ace6301a5dc670abfb2efd238ce2ad3842996af9f6b7d778ce8bce7a196526369a082a6738aacc683432c33960c29e59e073219603a18c6130664bc3df5da105f7898d45e836a648dad12a44df59ab4bb0ad25497d546faede5e9de104e8785673d5ff4098dab395cc5a5e972e83a2f39b4e64366268e9ff00a611facfd16c2b7315b36c1457fab1973878de09facd03782787b636fe85a16b18fcd5c6c6fd033ce1abfc9e732e8667ebb6905a5fa0e7856876862f03c1502a81660aa32cf082b01a4b95fec4f2df837882b8b98ca252efe71017122a42fef4a2e71c7ec82726734745b1bddc41f3eb20cc464f344d3fbd388157903e7d2a69b3f40e68dee06fe7107cfaf2128c95971fbd37f18bfc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c97v107 : Both (97,107) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 951 0xfd99f40918e3458d5f7a778d3d7b96bd7bc69484fa0ff156346eb1a5800a226a1d0b53d88b5119e2716823577c69c69da4d638f77175e40f8e5c65980f1a4dac64d56d4cfa36a2f4efd02d98dee74b61bdddbadeecb40edd028bdeecb54665acb3b53bdcaba2a4b600567d638be847413a3a30ebbf04700000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c97v111 : Both (97,111) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 951 0x613058663645795e142a6abf22f7f0a61b830ec3b0cd6196ee685e0d5a7691cb3ae969d64730028155d26210ea14ecf4e891550d563aaf695479462540ae0ba37475c42b6aaa9554a079041fc315b5e1069292041faaa91b8ef75ba1695b1352555581a95ff95a5521ebc3cb6252a51f211a98702fa0c20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c97v113 : Both (97,113) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1252 0xc20993a2ff570b26fed02f43d83abcada3cd979645612df3eeafb060ab037f045d791e4add0fb6850732585d0fb69fbc7f68777795e0ab0bcf1608357fe109a5abe151fdb6168c5bbf50591a36f9f4b1fc824e1ff9f53d9d273268deedbafe21cae4d17ec620b302cd09abd68f2c6a64d16b1ed44d253b54568cfcfbfb41d1459b79add2d87ab323a6b7d77f51405682975617ebb009629670bfc5d580000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c97v137 : Both (97,137) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c97v141 : Both (97,141) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 671 0xfda1f2eb69ad84d8efbb09a2165897ca784cb1503d9fb11428d21ac5fb12b56144cbda54cccb3f6215169d22b5af505f62353154289897e5ff975859432890924ecf26429ab1513a2d9c7acaca5c73dd6cf2bd140000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c97v143 : Both (97,143) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 2001 0x3fc5409aae8ae607555a28ae3d57ec52a9dfab905a558e192272cedebdddfcc827795367865d1d7dba73a2aeaaeed32a4e96fcb88cba6e7858ffe18d1d31ef191cdba3f46e6a60872c309d9b983bebc14cc72c9e23c7a627b59648bf17b3ddfe4b294df62e5674612ddfed22aa95a32a34a00c50992104df629502db92bae10704e4b2f1606e47ecdf4ee108a8854cc275e64b1b681c7b0dd75a1671bd5c7065b4dbaf9a0a1fe666117bfad183dd38b1d7867edbddf058d630829fd384c500c500055d377fefc56f0f3babf2e2bf7e21ffcb9d58e19541f5e2cdd46ff4011811181314b01428134d55559d69562abae942aa05493319608e744c00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c97v173 : Both (97,173) :=
  ⟨replayCase 8 1167 0xfcdcea05948ab2d5c361affb27b954c8b3f7c0f1e312b2aa7c09b18e9ed6cb5debd6fdebe1074d9695bdacac61debf81edca936a7bd2063dbbedbf637b6d5fafd5f6dd9bc8bee08ab4ace23d320ddfae7fe57cf9ca1ee0de1f3e573bd3edbd824d59b49a3b8372e297f3e6cfe8b970ae9bd385ff345fcde9fcc3bbe9e3dd1d7bf1e9be39430512dcf9c49b782ae78a7175060000 (by decide +kernel),
   replayCase 1 15 0xfcdc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v100 : Both (98,100) :=
  ⟨replayCase 9 4904 0xb81badae0976042627060cc0710c805291030f014589d26f68a4ed71a5d883b69c07909e620c427797cad8e69f72212c73974f9cd8349d40db9cbaf4675a13b5c196d71ec1e728023ae0288981a5bbced38e2a0ac8282a241d51b4cd2def97f9c8441083d3e4dc4a73aaff18fd55ae3607de9ec058add24a636dd3e248671c705a8e7034826ebbb80d86d3ee481e021b4ab0780a48906a0904d6875c186490616363cbf70043188320db53540d886ae39c947b2a309952cc726a01cfe387ced706bf5ae3cbedced181e72a929ca88a8ad202d6badab7a3b35681fb92e0347b3439569fefd03d3a72cf61ad9a96267c201279a8d6a07fa95175e8fcb871a8a30a9b8079cf077396c8a5e5cdab56110d4121126edfc91245373d409feab5c8dc4fb4191b4885a860960cce936289b8b8c329b59bfce7d0861e4a79b53a99a96b5421152b5f2e0748fd9a3d4352d3dce533f970e863d6ff96b743f1a799a67f0eb5ebef0ef0fbce67fa09bb6c826f2fcc8679d15907ecdf76c579487ce43386d74bb5f2e742348079732518783961f9728efb36a0d3b97b072df669cff68a72df2dbffcb97d740e29f2e539d57fc614ab2062087aaceac441592fb356fb3566e707403fd885ccf33fd9a31df5d223080e8809325487459be41ebadb7024d8b3225e19f0e9d109d1317e90b679b0b0725d1c55be416d3788b37b624de8783885c021b420485f4804d10ef96f97449dbe46723c1cdf14fac7a8db7d74754a38037f23c34dfa61bfd95a4732b5f2e374a2cc91d31b769378074c371254760e737d566a8fabd1044216b9c7d623f5ffd94de2bf7a786fc3670725786e215b148b9c9fe2e72f2382100000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v102 : Both (98,102) :=
  ⟨replayCase 8 1208 0xb7393b07377b6bdb5d717b2d5f5dc53136761b5ca876543bbcdd6856f952d581e540f929bbb10b0226ca8588fad0aac46ae22561c081c4631375d9cd2e8e542a03ebd104d4e681300214b2a1c2765d0ba080b6c85e0ca835b085ae021870807643f31ed0d46f6147622f9204728079035a7395c5e72d02d52604701db6af9cae35ab109e6260670f9ca373ae327b3c135c58eede003b480000 (by decide +kernel),
   replayCase 10 3030 0x7392c3ca97608735cccd72a3b1ecd6673b54c395435bb64ef375dda185eb826979aad5d39a20211d0a349a9d4e4a3ad9ecec760aa0ee7ef546f47723e54ca873852ccdd0107d4691187b88e1e40fe8c105d8111a64037ba226358870d8144ccf5a0ac20adde6ba367e236ef26e43aec6a9dc4763daa304473744711c471de6601d950ea8d01a928eb81b3de6d6c11547338f2a54626b131d28c7623ae2ca37e787e377b476466b506be1d28d38d522314eec5875fdd9d8213baee2366d5b3d83d802635d8bb0457d04f7180411640105b91a0a2626bfb8fefc70d0cc6b8b3ccb80802c0dfc74763645f833085c040559563430d9ac85595bc5a1c99f2a547350c2068e3ad2236928fb6b525d16b338da14e4d2a7041206a30d47428843110a129740d461ca8d4475d0db642b7d6d504a35020470d5c2a170294404243ed2727b6b6690fa872799816429c07e85a38806a905a12b561d8c30f7032cb8030410823064007d1ad04369afe2eb4b8bede2341c76460e1b2746e131586e0000 (by decide +kernel)⟩

theorem group12 : Group batch12 := by
  unfold batch12
  apply consGroup c97v101
  apply consGroup c97v107
  apply consGroup c97v111
  apply consGroup c97v113
  apply consGroup c97v137
  apply consGroup c97v141
  apply consGroup c97v143
  apply consGroup c97v173
  apply consGroup c98v100
  apply consGroup c98v102
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v104 : Both (98,104) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1497 0x39c9b135f07c29482468501a146887e4cc1eb24b7fbd9d90cbff06d056834fccef6aab190ea40cce1460f387fe221c0cce2f57a44d768d48510be4c7026a54ccf699ce4d20dd016b8f5c9d1bac75028fbe6512a676d35a40fabea81d0238ded2502612401c50459299ca371b568c77b567154195ecf66cf65a8150e53fd94b571c14bae26a31b99b196d5d0289451da806aec39af9e446cb073d86571b57b5630acb6432a3bf163918851197fcd169d35138ea8b3e8ebb4527b7e0e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v106 : Both (98,106) :=
  ⟨replayCase 6 290 0x7d12bf55eebf5e84eebddd70fd05d56df2963bc76dfcb9e9ec1cbf5587d81d47d30d52d120000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v108 : Both (98,108) :=
  ⟨replayCase 8 1930 0x7391176f71725f362ae04c00cc6a7700da4602efb78abcf1e7819c8db5c5b8a730079a8172b714abac460e4384b9d4eb9b536e59ca3d585f1e3ce10ff054c65bbfc2a7325d3eb3cc6d981b6e4172dba617c78dcee4326ea920e38baa5073604ca8758c10066c65483df20f364cfc60136f95b86ffb8151dab35743571e7563bc8e02c76037728911d00e56723ba1a04e622123405698f1f9a86100e848400e6ea137c988680c3f023f324f44c78a0418560f07f53b85e08b41006b3c36825e82721b2cd1632dcbaae3c1801c87095dbb1ac585ebadcb10d8517c78379b7f53ab53422718419646b839505f5a7f25ac379b00000 (by decide +kernel),
   replayCase 8 752 0xb63c08ba3f50829cd04737b6a3579c87a5eda8c58ec611e522181ce41b8370685b821a1a8ca1281220888e7b06a3105146b83b2cca21443a48224117bd2e1e724478f1bdd1ec08a41d802c78c382041eb51ebf5bc10d8aea86ec015d1b780000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v110 : Both (98,110) :=
  ⟨replayCase 8 876 0xd6fa8f64775e1899dfffa9f5dd9f99fe821fa65bfea739569f6f0fb77d13339de5c1e91fa086ec78f5a18864bad3eab325d01f650ab8dd3c63f414ce6fb795430f20136314bf487d05d510ce9a524ffb5541d3de5c069d51471924332539f558619a8e670d47a7a1836e9f604300000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v112 : Both (98,112) :=
  ⟨replayCase 7 470 0x7390cb4f30bb0c2b2ef9558ccb44356ad565dcb50c3e897cbe5cb2f69044287f5c09af382ed738e7115ca6a6b017c94b19784e70726285160394ca0000 (by decide +kernel),
   replayCase 8 553 0x39c86905143eddd03d3ed109bbeb2582d435a8ab80b4d71b64db6621c441f26821c07d6520e32143e1680f915a21fe5cd055ab4143f9994add66a1d98fa15a22660c6d98d700000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v114 : Both (98,114) :=
  ⟨replayCase 7 362 0x2eb5d03b1595ec5392d2fc037445c03470a64e01b6615940d38a903560940bbe7c77b0c434b05df8addec43fce40000 (by decide +kernel),
   replayCase 6 191 0x58e7b62bb508079c89ce574315cdd8ae3b0c478aede17c5a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v120 : Both (98,120) :=
  ⟨replayCase 7 1094 0x73930bdd1b8b0e5b81966fd10551e44885ac38e57d3d52d32712da934514c337449050fe6c2614b65e69236861ce9ef2730bdb8ba28fbf49efdb56518e6fced3ba310b5eac72be9eab6993109e69cba329863990365a410930a5b2339d3cb884c3519496d70096dac3fefd2ae8a88934f1b3f65d5a14a56d9f872a8ce5cb9d0c3367422568470c41420000 (by decide +kernel),
   replayCase 8 1510 0x739116b8b6e07b496d422cec3131e0d621611a30b357ec57e5602adb5583eb7885860cb63b99c5fbcb7ae12139b31435d16b472c88bdf2d8eb8a387221ba2c342e3aa1adeed597b045746e8a3b563a3adc0fad7dfa3ea8b8367f445ab1892b82d62dba3903aad82d7f386b8206bf4b5c185a887a89d862f66caf23056ba2f6da688c85d211196e60fd6f9022188580a433452b75afeaa209128ca91a2e6a4297ab26c4521b4f203699faa0cd2da94654637594299ed9096a0627c1a66c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v126 : Both (98,126) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v128 : Both (98,128) :=
  ⟨replayCase 7 861 0x64517dead550372e5d8a085532370059981ce5a794a98cbf4c25f8c13f582eefeb85216499d47c64be728681e056b9c5f1819f0e567cccd5b3932fce5e73244d743ba95dcc8f85c9d090726a2aa575f5136aedb70056ebeab5abad3cf9783978b90bd888b6ffccbb3ce7ce40000 (by decide +kernel),
   replayCase 8 1582 0x7390d2fb82377b6f6681b50b07db5e475b1dfec9d7046dfb93ae05ae0370637dea32594b1df5a75c7abed5eb8fe8cb3b23736a25baec2b45a8a9cde3a8267b70353949188f1d89430ae099699ef6e3b4baef62d669feca8a9d7711f5da911909bbdbd6246296a3476aecfdc5346e8d5d33e42dea14463b3e46820996369b6a3eab1c38b0c28acb6421024bfb83af35fbf64d8eb3f63bfdb4de1c318406b67c6145659ec93ce8aacb3e22d7b9f4707b9e8addcf0f73d6446b34b650e0a676ad23718db773fb9e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v136 : Both (98,136) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group13 : Group batch13 := by
  unfold batch13
  apply consGroup c98v104
  apply consGroup c98v106
  apply consGroup c98v108
  apply consGroup c98v110
  apply consGroup c98v112
  apply consGroup c98v114
  apply consGroup c98v120
  apply consGroup c98v126
  apply consGroup c98v128
  apply consGroup c98v136
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v140 : Both (98,140) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v142 : Both (98,142) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v144 : Both (98,144) :=
  ⟨replayCase 9 2284 0x1ce442993610024c6cdb95dcf3f98de695dcacb002e57728b96253c9783945c4d9d8b0806c96212d1a38f5419646ebacff5c0ba6ab06ae80134c6c2a6c6e58dcbe0755f006ce526c914c06ec01778b0259cac5e6c5d80469e5c73cff92db79feb41996d7cd7edd34efac688fade7a4f9d1c8e345d64634f4f46855d822af57aa7aadc9151c76939c54b311a139fcce58c08fe3364d503041b9143f7d626c1d03490f075f549c8b0773f8d71231a704ace5812ce42c2a05be4c5afaae259150d1a31eef476ad2f6f7b861887dc90a655851851561cb0b99c8a1fe7f1b9cd8bc68c0b5f96737d5a2ac1bad1312d33dbf72f6098cab1c12c2aa0a3468ab0aa62705e6c82aa6621805f5d6888a9c60ce7cb83e4330a18443659b3943beda05ec0000 (by decide +kernel),
   replayCase 9 1948 0x1ce4c910308b2c2558cd418d12022358c96b4d48f7a27522c0475a166a9aa81d997dcd48b14b0b3dc691a4d802a059f03430110782a344a6c0861fba3356d586b21004b0df78e6ac25d244c3c8011fcd3ca492cfbf0c243d2f0fd4056093c0e26163b6098e55631c918e38fd353a318818c873a0223446a4e94496740248a466cabec8614e4c272e3ec4460cd161f78e67d115023506be86a346345889028e0d1c15b66163546b1068954a38d2e325adc8c52da4159725966b1aa83de948c140059b0d3617fcd0ab0dba9b08b300d844a5d5b9912655a9a346441c40b69760a4124c6755b7b0061e88da4b1c289b7a050e6d21860000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v152 : Both (98,152) :=
  ⟨replayCase 9 3704 0x1ce402160d4fb9a7d61a2bf75ed5987a60e474c2fe64322d7baeb9d9e5647f7b79ccb2526b2266cb2e4d3099c23b5db9da4727718bb04e7aedc90edf96ce7e1873b4842a75219b7216985ddebd48bae244efcb53323b0317c5f078bf90db39c1ce47b02ef8bdcc7ee62f812317a7a60cd9758effdcc5f7162f5f4c700acbfe8440e5f909ced22eb23d30e53db04ba6076acda61b1372ce5ea4d2eb763debc12bac46d17856fd265e005a1f4e2fcab179749aeb7e9af51b9dc472bacb94ae528145f33780367125aaa7b3635ab5a665a0eedbb2e5b392020c5726299aa0613572d85a60a62a02d0481462e56199e46d30b8d6109cb9e892ccce574fc82bc184b419702420ebf99aac232f1786a4b3d4136e984528bf3322896a8b3d4c897584e5c8f4bd3293b682a643c176933624bad4c9c6a72828bdaa4e56cccbb8aa26848b58d6e9afa4eb74d32bd8b9c808a4d794cc3d2ffa222f5bc14739b116eeb996185ab58bdaae9e0445b71939596de8b8cbac939c1c8a682eb2cbac56a66ce5b36c4630ae6d2e8f21b6c46b9966a309b2f1b4b8dcf55ae592ced2ebee3ae92ce7070174d26a8544e1158472ce5359158425ce49012ef159e2e7b04c3482d7eb0a397e89d2e72fe0a4eac5911e0e6a97d940000 (by decide +kernel),
   replayCase 9 1658 0x73945eb1c2ba0146e85a839da26417d0131fb7a26a9050fbb2a0b1c1ee7a2963bf6f240b56b36448f7098e36db008118960a59f0291a2f585901d9d70763ba263b88436e0511b33596de23473801054c0882012c710282150063b8b05c2485c28ec0f77b72a56b7d0446c45bdb5571d1308c92226c4403fdda4921d8b074bd9f1ac9052fc1aa90c5e8d1d4e01c207762b82f0788a2659ec560821103bc144a92e835ec536144c11080465efb27fa14072dd6a755c96bb491253bea3d7e399038da439658e76b3f9202c45862482148c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v162 : Both (98,162) :=
  ⟨replayCase 7 330 0x2cbf3943910a310e312754151e726e145447c0dce5d50e51e720fa8c88f5c39e72448bcce2ba3ce5d6a0000 (by decide +kernel),
   replayCase 7 298 0x7392d0e442146e0f5add06c8dc5ebe4ae85d1eab475dad10fba1259bcc7fbc91dcbf28a3d6a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c98v172 : Both (98,172) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 1 15 0xfce20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v105 : Both (99,105) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 3512 0xb288fb13fa1b5b23ae874b4d84faa09f405df6c4207fe36e97fc3c8db3b574266c6fa8bc61fc73ac74dbdf4d7f08ed0ce841bdec1aba12f4f9437de74af9f7488e967dbde40f038def81b384e87606d374ee0c9a894b48d351d44fb13fa18c84a591db1d74d4716d2c9d455127d733a5ee84e95383fefffdf555ee385e01d341ff7f6e7c243a88f2c24b55fbaf6b03b59437f7df81c616daaa740b686bc61fc70657bbdd3a5937a6d8bd13a58afb196967bdd74d0f039d329707bdef60de9203d37bec8a29e9b21771e9d7a17c0a42f7f5e90fa657a3d11f346d89035bf08de8fb64c29d0a90500dc1093aaac8ce93621433eff2d976c5e85ff56af0baaab8a008568149e896e590f3a50392a587b2a3ab8e4abc6f5c48031d1344ce94ba4140b4484442d2342964087c90e4804215ef1ad23c68f4296afaad2236d29587e8afc52b049419126a94b2f43557c689b6e20edf18d621ab34de090d31a54b1c37a0f5852e9e5c4ea1a49e14d4e84a153a505fb1297aad26a62f25a0f49d103a9d29696d2b3a52d0f98452e93a18357643a775a545536b4e29a8787050f982253e62514a4737b7295330674df5ba5099d26cb4026a3bd41d600000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v109 : Both (99,109) :=
  ⟨replayCase 9 1380 0xabf69540d8bc6a55815376eacead1c147ed250c838a55e95352bab219b974d6de7b4a8b406eb5539a98d461ae31b835cd5e6bc2b7309b16706d2badeafbc3ec286db462386695eadd0bee5eaa6147efdf641a0e28b427ea98cf51bf92f6d8cd607783edc71c1a6d6f3eeb77ef56bac66a117c5e45eac7abf88819c7569a7e34ec64a8c14fa855fb786abe7ec58eb72d88cdc09e91991e8fc33d202c1987a30ebadfade7dd6f186b7f8327cbb80000 (by decide +kernel),
   replayCase 8 1496 0xc2a81b403d352883cd54abf6023c7bd5b826ee7e98c7b58717f35766eba801b031895399e9a1fceae39a9f690cfa17447d3a8741f3b51844a78f8b0953e0aff590e36fa04ce1e9059e1d50582f430fbb6609b3abe54d4a270a52a61b651e95d0f562c90e30a572e776de97f96b89cd4f47a415677ef21be5433f9c0d2d0aef82acefe0df8d7d34fd3b8c7dcbe9d1a5357facefafdacf4db4db445e83107fc43c12b3af9d6ff645f5efd037729a377df42d2ab6a4353a6279d722ac0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v111 : Both (99,111) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v117 : Both (99,117) :=
  ⟨replayCase 8 388 0xee7a3890b99cc1355b4f3d6706c27ccb1fede6a9a58682f8b0493415d273f95ae9278d532d1738956a797f3899393bbf60000 (by decide +kernel),
   replayCase 8 181 0x1dcf47089c7358b738087470f467845b94a8f68c6fb3260000 (by decide +kernel)⟩

theorem group14 : Group batch14 := by
  unfold batch14
  apply consGroup c98v140
  apply consGroup c98v142
  apply consGroup c98v144
  apply consGroup c98v152
  apply consGroup c98v162
  apply consGroup c98v172
  apply consGroup c99v105
  apply consGroup c99v109
  apply consGroup c99v111
  apply consGroup c99v117
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v119 : Both (99,119) :=
  ⟨replayCase 8 3797 0xcc1214ff19cb7f405b97330520b1dcb7e1218d6852c87348c8b2571b00e151c9f97c7c86f44fc66e2f5a5a2cee5b59622a93d1a21e2af418928f13b68e3ded5b38bc346e9ec4c2c4d46c25c21e7e164f4bd0708c9e991862d26a1f0ca4c5a4ab7cfcc0c8edab5daf0695d66454ed596b12d5908567022ba25e973dc55b991e8aa1cbc82a7d5282c4a974f69e713b5cc4fcfcd50b433b3d2ca11daf6d4af447bc2b2175d3bc39d2fb4678593c8571a3878130511e938381a4b2bb60f4aa268d1dc96f4c2bcb747ee5e15db09795d3ac68cb6cb3d329ef2ab57e81d80ce98eda5d87a680cdb855849c4d1c24add85b0aac9775157a2133b57a5965557a1cf4abecfbd0ecdba292495781da41599326b13254caaddbc7a77529ceea551dd4fe81717942a89190c2ae18595cf5ca143d8fc2b32d4d9877e70aa3a41e947b1c4ec7284e12ce15a2f3d56341e6171bf2c2b5460156708358fcf4f05a65bff6948c2594d03ffacd8597d5544aaaf4f1c5839d16630ac48c084831617ff13faba7fef6abd2c2413d18838f8c527a6f7a6d70aaa9dd2f98987a0961b07d81286a79fc90b9edc1e4cc64625571246fcc2f0923c87a7b90d180f9879bf4f51977b53eef30ac2e168128dd170ae8fdefd3ce092a62faa32762fd170aeece2fd380000 (by decide +kernel),
   replayCase 9 3772 0xb0dc6a49d1e89d671c335e33a92be88a3865e8f49499d36485a87335e4d89c24e4d9afa6a551573eaa4513a765252169bd3600f43f10901e89e7fab99cde4665266d213526a466bec4d097a335bbd1e88e3b7a7c4675a1aedad0d67547a5dbaf612fbf94ab2bbf5f3ef8d686d347295c3b6b785d0ca20a50cd6ba3ac71c832a1da6b6b34d4d8d6baa855ba4e2ba3abd7869a7a48ca42e8656e93d2373d9a7635ab9ee9bdc88d69a7652710ea2e3fbbb4ec3ee34bc3f5d2343574ae6aa81ed6774b8d962152c6f07a1d0a3f45e4d639ea9323c1e9e7a3de90a450f43c70ed44f663ee31623e658c4e4b2ac4e9b00cbd89a1efa470cd271c4dddcf8f8fb5c4c1bc1cc5811be12c810adddee7b73dbb1bc84f52656e7ada6e87fe41de24de88bd1344ee0a45c38dd9fc39c4289848e95f758fcfe79e8e02e0ae317b548edb6bb316c9ecf48e1e10ae0a68d0e46ace0e67792387a527c1473377d9e0e3302c869256b84d4e4b218ceb3b7fd81d3a349ac3e27a669109f69594a4450fa4dd26127dd9d8d528b0c2510d535730c2886a4cde44244dd262f9208b2c3d18c86c66a63fd663824d4c3d1862c11630653130619cf4be891f429c91844ab8479bd0e2b26437a1ec99e7eff0a12cbd04908d8dde86ac88265e824997ba40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v133 : Both (99,133) :=
  ⟨replayCase 9 1665 0x154dfbdf9a56f1de3b543d17f6b68b51cafab27f896eae0a48d97dca1d37d36f4d174d7c893afad345f4db8e9bb55a2fd91f2274dbf532475f223d161b89d7c336a97f8310e7143d909d8bcc0c189983d07e8db1712fc8fe836225bc73eb05e1729368717967963d0799038fbdb01c4d3fc4be139fef1d7162e259fc8bbc1e920475c531d672ddcb24142c8b70dc6dd0f710fdb7edb0b5ef0475f007cadf6b359dbd1b346918e20fcebe134785b210de934642f0922f09fad7af3ffa0cd91b73e3a144a41c758d63a36accbe4ddc4bd060000 (by decide +kernel),
   replayCase 8 3416 0x6616b8d27914d51590d28f89131f73bfcc0891fe81d441553292e34d5a20a5f1849e325c6edce254924c85ff56f02de95b054c6b5668092baf93c8f4ce49b049ad8408c57ac7af6a708911058a7435e9184abd62ba4eb3acb013dc6a624ad2b41874f928038714a81246ef4228f78e0670c71f2b59bb4f1c8d8914c40f7a6a7927b12ab919e559b751ef4eaadef53d29dacd1af7d8909a1beb17a7f08f1855df54d2d647e80b25e50191bd4fba1e5042a7a9d5accaf72d793cc75db28e23afe119e9eef02a93411ecaa857a16b72c74f498cb5ef5267a8e33f8ee8bef219099a721d7b3c77f5efa389fe13e16a84be7eeed95f6f42efe97d1ae2bd9b085516604f0cad354d4592126e935295e0d50ed0ce97dc410b76a57688ac57a4608b12ae4c77d1556a19b8716aa98eae5534b9b8755a49ab5e1de43f222bc298d6a12303c223486c738a8c12ab531b5568bb14254f16d5689fbf37b58acd6a1b468d6a74b50ffab2cf41946fb4129b1f7b14b3eef670a2496df70e388e36fb87151e9b4f8526ebd91f4f144e9bcadb7db7d1d6de44b71a9d587c393a738c53b09e506be07e297b8cad52d377e91bda0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v135 : Both (99,135) :=
  ⟨replayCase 7 99 0x8e5e81486d0cab4b805486d0c0000 (by decide +kernel),
   replayCase 8 108 0x11cbd02960634d878cb3f202218a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v139 : Both (99,139) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 846 0x7ecdfd30ca68779fe2aef3d9ccf1c19db7ee667842d530f463c16add99f58ee63ab1dcc614eb788badfb99fa6196ddda4e6d4355ac821edd7559c34f8fffde2b3cb359b4add269d888d98e8356942110fc4b7e20aa766d87a405db59bdc7969c78f331b12d3641e8d9e80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v141 : Both (99,141) :=
  ⟨replayCase 10 4288 0x1e0bd0b3b4ea9deb2b48c4c5a11c968f914b6d02a278d5270e176b212f919cac916e2367a17b92a62cc2d8b2e1a77da41bbf77ff62a791adca78d71afe814f1ae2c5134d25dc7649cc90bdb95cf4f0b62c4d07a75ff717e156ddc3c6b0cb4d9dee4e35ee2b4512ee1dcb7a7696452cc56363dff79c586bd6e3c2c558a1a69fae3d608a8a730ac94c57110ebfd3aa25f8722b29d3785bba7253c8fc2ca25d65667976ccff486aa35e616bcc296166972f01fe4087f1ec07712e21ab773aaf01a8fd5b3c15e918cd0d13ec9161b4924e62c6bee0c2d698bd37332ea26b1bb578352e9b5cdc5cf23e56e9bee57f5399a562f74cbfe1172fde65cfca74d95fa9ddc4f0b3fae1cad22e167097dadef2fb2256eb094ecdc99d606fc5edf09b7e2f2998d1b4c545d9b49a245f74b44adf16764b2dfec53b604ef5c559df9ed2c3371ffdbcd651b7fdad294d2cb69f24f4db4d0bf7a1675b30bb87916f9d9beb7fc15a7bd5e49c369fe1057c436d3ed62ae87f840735616ee9b47c5c8a6d7e2294f8bda616d29115bfd95bcb45d17a52cdc4545fba73c15f0e1a717436f87ee4ec6bd6f7133c6756cd34a2729ceb981394f1af5bb4b892b67d931f0d2ee7dad1e94262fc8d1389a05a516f4e15c329517a512b7d66ef827971f0d205f0d1bd6118f729fa998c965a4e4269217dac179d36b88a8788d6998ba76f3c14af368b3c82b868bd29115bf42f53e1c4ead2ee384edfa7a4e667185b67ef53f4a0000 (by decide +kernel),
   replayCase 9 1844 0xcf82eda741f1d722b8f89af838e2ee2ee45c2da52fc445c413aa55aef1fdad711a636b69114adddbc6aa609120343863bab2b63abc76d0ae066d34f4453d55aab977c16f4e9bf7aa7d0fe0b4da3d1e9d0f7c38cef3730a4d4c37a494f9e82daca4d395a4a1a6d0b79bc174aec41ae6f0c71027e0b4da2913990507e096905511eb292bc163f793494db50113f593d061f05fac3c1744f70fa07fd72421b4fd0125690b89d9bf5834a024ada67a21c3544c7f208e4a7b494f4e617a07ac0f7a18e4823f05a5eb0fc39646bbae8325076a9092908e235b575bf82de554b43b74238391aec468a0c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v153 : Both (99,153) :=
  ⟨replayCase 8 398 0x3d2e9ae789242b230dc3521961ddfbbe375ba3dc4d7bc5442e71a61c0cb0128cd80510dfa2263eff9f745a90616eb393fc500000 (by decide +kernel),
   replayCase 1 11 0xba60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v171 : Both (99,171) :=
  ⟨replayCase 9 7242 0x30ab8256c3abc6f4a0afa50557a75b3ad0437e3685a73f92aab3313d9929216f5ca71e12ad6c41976bbb11f997f287b2fa90394e4b4329d043255a42bd5de4e6170eb45c785438b646c2c1c5c41f622cd6b092dfc5271ea75407b82592c65cb8fe2a7973db3aeaccc4ed8f2972337dcd092c3d601fff811b97e167113fb6627fc3bf2bb7e0975d09afb313d1d507848fbdef41ccf7ff7bc75b6b1ae496daf25994083a09b7b9bdcdd8fcba4ab7858234208ebe0e1f3b0481826b07a0e67e5bff091badffc7d5cc31afa7d9970e1fcf8195ebcd652053eca15defe2268b91bbd3b0c9c12d9df9ffbedafa85944d0d5e846cd9f29a0ebc4aeb023e06ead89038d9d6b61de51ce237a55b6f89414ff46dde70e1b148372372bb6b68b96df117295cb8758f30efba5b6165ca5215790977a59a45d5b55f554844fbb90e5dd79cbb3ce2ec2eed7a110f3f646f6c13e2a3a3c1e803bffba3eb2d7529a0fea8b3b5c4cff150e4473795077e7f1c8837c600be2fedef89e278da53942e24a6e7de4d9c8ce1c89a423f94fd54322f452ee4fe2d5f8b64bb32ff7325a125b9e5c73eb8ec36fd64eb85892592f8de0e22ee4b982b9bc1eb0eb2408494c9e412396cf45dcef5f16b983c967d04bb9249703a064b77e266f560dbbd3403bf38502b9215cb90bc01cb9781d6a8a0a53d147baf1136fd7fdc1c5dc44492e07cb8ea343e42df65e8292d5710ea6fd7eeed9df95f8bb4a4a7d6129bf537ecb0de36c3bec4eb0eb97e871aefb36df66c5abc2fde2ee3d08ff139fdb3ae7f9db653d968795ed070b48f23f0b384f31b64efb6ca273fcec9970b4fcfd2107c5a3407750249a024fcebafa17e11c0dc3ae460f5807ac256eb0ee19481e3d7e272a907cbb739d50a43266609066708f2171372db63f30cab06cbe3957feedb4be57ae5b4edeb4b3766230b77ecb9886f4e1724d1d6ff8ba1986681877db2643bee6b96f4ce55cced2b7b2dc7723b27eee4dd683f77384dd7265a9759049a8c8e3ac9b505666279ef7dbe33a9bae70cca63e3c94fb5b13fe2f29efb398dbf3fe75bff1b39c3b413c9b6fb3f8729e94c4cf8a1e1d7eca69dcc93b2d71727f22277138ba4ee2e4db279e1fce53e167239ef7da53ee1ca79e30ce82f86f8ba94eb089fae5b395d70fe26e664f90bf10eb7b3313d99875b379fd75e684dfb56ff55e2ee16f9097a09cb9d04e69b989e1c45865cf17aeefbd43feab5b0c676e7504e7301d866822f171605412313f5943b665b173c395c20000 (by decide +kernel),
   replayCase 11 7997 0x18190b0ac33c95cec1e68da10f347255a00cb1237143ae686f94036e0ae22edd0431f367b1eddbef66eb3d027ce81e28b7ee1d5b3aee3dbf45c386e1708c516a37b1e974a46a250d9791917a45d8ef5a22f441c3d31038d6140d57a1b47238fde9c49c497bae4d13343b4b05be9449d17175a6e3ff57756d175130a2c2f7b1e9303745e85b7f11962ee81b411714813de8e09f1205b5bf705dc73d3d26f447d88d9e858fb71ef290f09f867ac9e8792ab76da04496a0b5fea0de3dea3af443bb17449f47ed66d5c8c7f6196d05a891934ea44fd6057b7353d2f53d0e3b83b88137b550538b409fb4c5b7f6ff84511bbd0b0e1c221a72dc3677e39c0b89f8260b579cdae7704a1abf57ff91d3c8366f25693ab1b4a086afe33e246ce1c0d029df1714b616ecb70bbf765c16c21bd216dd118490e5b899f7473b1e4dab0bd0ee35c767557c4674cfcbbfb4db139742ded012a6eb21bbe8039df44e0542ab3eefc9513d99f7911dfdbeaaf7ee4afc5304b6f0236a2650f023677ed2a0f183f637f148b9b447139cded40f34e696c3187245933f7d4f90490a6dcc1bd91dbc49b25d87f163bde87de0ddd86891c11df13bbde5eb8ec3fe6dd647c2b643cfd6923b7a3c615175a83c31dbc61729c2e06f18a27c8a1df7dddf7c89e43def0c57eb0eb23c2ef402df2004e7a4b0ef76bc69e77f126c53d390637a4dd73aa19edb3d2f2a14af821e9ba57de3682d1473d3bcbbd91bc0dd9dea7a76d34a7c59213d0f8ba16da0c1eb223bc8d88f69826939df89b9507a1f950fcffd043a3ddedfe2ba7f2c0de87717bfaaf7a1dc35a0d0e2fe85a0217bd91747670fe276f65eced9de3f8a38ffe279b9e31d8ce3acec563dd48a2f41c3f8407afd67476437b1dfdf6e238dc740bd9def1dec77d02fe39e8f26dc015641cf3aac7b47de1c77bd9d8f6b79c1d4f3d9dfb31674e3a387b55178343bbeac8fad021652aca4e38ab1bbbe89a07bd5d04f677e70d0ef678d494fcb4df7bdde39b8f8ca4b1da88f8f3dfcf17f3d3b0de5b57656a43b8bc7ba940d02f140e7a68ec9efe8ace185bce90e77e199d19f918adf7d5c3ab6ede3d0f54ae3b27ecb55e9c69c6928324ec9ee01ec86890ee0758125767746680e3bc4ef4dc35702ce90e1d449c72144b2cc77ded8ef1cd12ca133bd19dc36e1c0b4c2ad9e9b57b86d9e9d9b2415957977975970341e92547fbac847f255d2eb089ff100f353f50a7eccc4fc692c3f7bb03928e7a3d2f0367a37bbef4a05b9d1c5f2f0e46e7ddf92b838fb3a88e8a89dc0fac93420b29eff268416f2ec548dcddc6713d59d73d611384ff23791acc9f865bbd8e2d58f27b7251fd9bef0a63a4d189c3bad7abce1a3749b69fbab9de9cff96bcd4e1e89e94eb09d3ae77b8f708c4e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c99v173 : Both (99,173) :=
  ⟨replayCase 7 411 0xb54ebc4b0dabd285d8968a97bc0d13b9ac7c55d29fdd5d29ef5579408d27d690db01e22c806f11de1514f85fa518561b57224360000 (by decide +kernel),
   replayCase 8 745 0x2d52a9cb4ea678724f7e644bcdfb4357931f92f36112525d2857568eb723de7b3fb44ebf4eb4588f452e6f4a7da0684fd6bb463a9066d9086fa533cb4f3af4a436c95c36f7336fcd0daa7b113e06619fda09f4a7e986942964f499238680000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c100v104 : Both (100,104) :=
  ⟨replayCase 7 199 0xfd9277d0bd3e57cf5d1be851eb88b0a43e0f0ffd0bd7468b880000 (by decide +kernel),
   replayCase 8 405 0x3f64fd0a638f140c471fd7103d1fd764fa14c2279cb5c07ae26e675c63b7b035c41c94c022c243e46ad61f88461eb824a1ae080000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c100v108 : Both (100,108) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group15 : Group batch15 := by
  unfold batch15
  apply consGroup c99v119
  apply consGroup c99v133
  apply consGroup c99v135
  apply consGroup c99v139
  apply consGroup c99v141
  apply consGroup c99v153
  apply consGroup c99v171
  apply consGroup c99v173
  apply consGroup c100v104
  apply consGroup c100v108
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c100v110 : Both (100,110) :=
  ⟨replayCase 7 1095 0xfd80d4ef5b8867afdff09d87fd3c70dcfa7be8a37d14b996ba3f457b8cf5dafa782e04170b884c7bc1ab7f4f0d71fa787d53d70be1fc04c3845749bf4e351fae7963aeba941d4a97b015f60186bafeb9f4f60e4baa7ddbf8b396a3b4a97ff50cb892303e85161f60fd226c68637401df4509ca87fd568b7c3e974276abe8a7261a4badf457d57e5f720000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c100v134 : Both (100,134) :=
  ⟨replayCase 8 2244 0x5574b4fe82e78a1ebaae44672b85cb4d58041cf86cd68f7fbc28a397eaff1944e312ee75623ab1773fed0fdbece8a05ceac057901263ece3754681ff5eeff0a63f0dd7d757a73c09e1420d80cecc21cb6dffda18458d335f5c6bdb5f0e630c7cebf03e99165eb6e302061395d7130119f99406d0878cd97c594b3667f95dc89505f241556a2c68b88c3cf8def940348832f093cf983b1481c89cb9fd3a3409cb7281d033d414a1286fd1cc431dff95d631977227272e617481d2baf1f2fd398d2ffe65322b98d9c498857e58cd79956738871a39e5873c8600dd641d583d8afb73f051ec66bdd09ba0687386261dd587970e41c83febba472fe6cb778997cd997cfd98d22644f0fe9d5b3a3b5b907cb75f0d00b741822e7ac0000 (by decide +kernel),
   replayCase 8 732 0x63982ac4f0fac8a816a8e120a0b40e5e407fc8af911af51816e5848378983c8380029d7baa8797e941bdef917cbf1f0ef64e08714ad0013d90fba401b277cb5b2288827a1f8c89af97cf7b770bb848cbde5f87ce4036b50805e20200000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c100v138 : Both (100,138) :=
  ⟨replayCase 8 274 0x7d15f2fb9446ff2f2ca0d5ff7fde7084bf06b4a649759cfcbed4e88c394d759217cbe0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c100v140 : Both (100,140) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c100v170 : Both (100,170) :=
  ⟨replayCase 1 15 0xfcee0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c100v172 : Both (100,172) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c101v103 : Both (101,103) :=
  ⟨replayCase 8 1879 0xfa1fca6eb7767ba327bc89f31fde146c7bd5d4ce8d9fd3d17f7836f5ea7caa06ddddeaec8e1f817bbbd5d9110601ee5cc1cab982aaf2f73b2a82bfb5a7ba33bc9caaf1bdeab08369fd362c95efeee9345faf486a3099128c26f0abd986d7595ae77853553f93f30644f2f40722d73e537475f715e4eaeb35b8bd2b66af227dbd3274fc29d6759f006fa485f49127e064c1c06949f39ce020baa3610365d83e5d9336bbe4824c40c99d98738f723d72eb93a0f2c4feebb2c496093aa74d59adc5a568bb24c2b977262a9fae9d7dcd6d10618f733057206cafa29d5362df27dbdfae290c9dd9862da64e2c9a0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c101v107 : Both (101,107) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 2135 0x21712c17a2f1962537d22a60874eed625fa470463ee34ae6b9321f4fe25caba93862e71a481a1b1ce924567d5c86b340063010f5a52c9c9131a0846d55dbdaf78ccb59b5de448412cffcb4eaeb5ca9acd3a5ef895380a7f4fcc759eaf1556ea9a00d4349d7d7312aefaff81ab95af541dc51802f40ff1b06f075f94dc75ebd4fbdff2e96f52687d3f7e3e9f4f8ce78401d7ff2e7d3e1c9b3a72d9a782954d681a26489fb7814d67e544e45fe37c7588fa1c0b77574a623b9894f0592301f43a7bc722a788fa1d37440c9eb482f19c909a778db491074f9f565131e25d2b1202b4d2b05855b242b2ad2dea00b2864786a03f4fe25f22d7382312f408ca55818ca96eef81c7f1bd2bfb9fbf80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c101v109 : Both (101,109) :=
  ⟨replayCase 8 1503 0x4d0586c5443614639b1e592f9b1575e1e71ddd614a55670babe495875154c11b85dc1e936b37d7eb365d8582c29531cb1fdf11b45d845d69a82aac417ab73cf963717cb16c3cc5b9fc5991a2a90dd287f7674cde5b3166e77f6dee7ebcf7afaeb5e2f43cdbecaecc58be32dfdf61c23e57d6b3cd0fa975adb09b7b496637f66de05e32badee09e687d29ad54a1ecdcdbdbdbacac8a0c6d3df4ab0c6b3d78af927cb1b384e99b61dbde99f2c30500e8c742e36074cf927cb145eb5bcc0000 (by decide +kernel),
   replayCase 8 6481 0x3cb1e4967b09d7ab7f74ab8db863b75dc5f6521f812baf3d5a997d298253072bfaf90f055b061356d83a29eca895b7df3fbd319a6af0c6c730465d3f7c608b60c6bcfc0a244d3b2a9835e625d13af3dd89c4962ecc31822d87d62e962e79fdf11236a1ffcb954f7bb92bdd8cb1b453fa84d63eba4e16b21894b8968b8918eb7d78b42fdb7fbe1353f2f20df1c7466385bf7a362b1825943b3ffb7fb3fd85ee66cc7ae809f77edf74ac55eba8a98fdf03b31eba4f31298fd605982b1eba571b7e08c7ef4b60a33d85ea4ecf8fcc5e496781bf6ffd54afb800af80d385f1921897c7f8941e3fd9626d4d86c58b2510a4253fdbf62e9f5143f4358b2b0db1fabc0c9fdf7d8483a6bc63047663b0be47c65369db20d14d908aad25f1f70625743a25dc5e3ff43dbb54164bf04ecba8cf4ab2ab2c7df6c2c585c2d384a1af373fdc18694d0df67a09ac16ccba26cb161a78e1375eede62c7ec270bfb6d02bae625bdeb8ff043a33e034c7ee0f4eb256368a7eebff43c2f1c686a425f790f08adea9f5f784e8bcc58e18f24b3eec56cc7a77f08fc2bdcd897dd9c0bf979a27fd13d29f7cb1f1aee2fb2ad327943f0a6db1b98ac95d4d9ca23636d17b9befbb3198bd86ab0457aff6d7ed3f56e96413f09fb2bdb7ec3e95f61e33cc5661b717da3dfda2ecc686b87486bc69b1a9fee9e18faab46d35ee22f4cd897fb28305ec275fb9c85ec2228ca8ca97fbdd8c587e94a4898977e0ad99ebf6c4d629a6c013ec8dba0ac46998b19f66364279b7db38cf612b3f20a8ff6ffe08c7a5215ccbd6ff5ab004ec14f9f7c93fd113f733a59bfc2b317e15ee0b34ce259a9056cc63f75f7633663b49da48c184d3b31186dac61b6b98b61870b4b8159d86fbeecc6d778ff1cb2e312e3f650f736dad9867b0bab58e18fb7145585541a1f6df0c7d3ff557a5184d405fe51563d5a5fb6d3f91fadf6271c461f23e95d8ee81970886bcb0d663b8bdc5cc56623dc7ff7bc2be47ec24382d3554d8e63f084f31798b1fc60af65d9fa89953dd9f9033da4b31da4f43f5fba76f55b31b6a9fe41efa55d18fc813d8663edb4ff20dc5cc4ab4f91f7153cc5d7ff23fdf7d85b0dfb7fab79f7e35553b35b20aba15d3f04f4a75ffd020000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c101v133 : Both (101,133) :=
  ⟨replayCase 8 2713 0x2582d4b535a3bed21c4b332b7a94a9b6c9d3fa5aa831cd6554389d35773e8d4fff81865c680a227c8896482876b0fdca3e5edca3d22ed907825de92ca9560ac1a7f8249b9e7edfd45bcd1f9ef95a10592105622cd4f83c35b5de5c87a9f06e0d29f1905dabc2a7e7ab0fe22eed62135e44487fc5a5bbe599975679f4a4120906b4721c45edb88b31cc5068247bb8b62d7524395b576ae4387f8d935576210c44943ba444e904dcfa1f42c86e94cba532ba143c45b79116de7ab55d33a98988f73fde33c898f4a4110842d12c116914979935ed305aee7552f0f314eea95e1c456822a78054f3c16f528f5b549a1fc5e00145a9eb55283c2fbcfd08eda217dde1512779b76db25a571320ed4124985d359ac7c7ff173fe3fdd36a8d558a63ecc09b0a3b6aafe2f8a73caed9ab584247ae19f97a7c2bd44c53e1d164402441670922d9659c2eb24d915b14b548ada76a3114a100000 (by decide +kernel),
   replayCase 9 3401 0x192a11d6da4f11d76976894cf35cd700d8d5042a309ea5db4b40e0f24e9b1418eabebc6b4d0406fe3b6d05002b2bb842dfc84856492a037f1db0ab9c7844b5011d21f1fb5229b6a8267b549c1fb3244dc6687dc751d0138eb9156dc28aaff63fdcfdc261015015e5618e67816acae120d318e63af52a55c136cc35c85c0163c41f2220efe209d678a43c89b1a852111207acf20c4f4c6cd358f76cf6d3dcab36ef44eb6323da5297a55695a6241c1ee00aa1b848724f7e3268a3a0a0256388013602d0231c213c6ab7149350aa45408a8853ea360b622a2f19b5144c06d2e78210f0435f212d40245d3ba7485a8c4454223c4dc5338922aa521445a01b7d9f441e49f4340842dd86d9ca24e28e452a4113626a199a12404eb6918830b3448b89622cb51144596ba15074fade3a8890e85e85d2b8df19f42d00477dcee85cc4a21847decb703f42c7aa5cb53996ce7b954e95bcd9ea62bbb114757e312ce99cf27efe475f48e25b31b0f0ad0dde988a24524f84c45ccbbc5122c49e68c550a80a254fc66800f707d92dc23ca50163a7054d8ac58ede30e0a4608c156a831c939e95794f0b5151d63fc7e0000 (by decide +kernel)⟩

theorem group16 : Group batch16 := by
  unfold batch16
  apply consGroup c100v110
  apply consGroup c100v134
  apply consGroup c100v138
  apply consGroup c100v140
  apply consGroup c100v170
  apply consGroup c100v172
  apply consGroup c101v103
  apply consGroup c101v107
  apply consGroup c101v109
  apply consGroup c101v133
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c101v137 : Both (101,137) :=
  ⟨replayCase 8 555 0xf2c7cc09ee31377d5ddf7541d15d4d3c93141b95b2de1adc6f91dd1a6f092952e99210a0f981375d8c555b3766d59e72d65aa1e0c4a54a657e41cf4ade4b4fe85252ad15d2a0000 (by decide +kernel),
   replayCase 8 1307 0xf2c7cc0cabe03a1f1ac9dcabfef3c313df2ffd3fc8bf4ffd6f48f329f278ab530d036d380a1707031cb838b1b0bc20988418dbfcfc4995f622a4aa57f73900d557d2343fefcf01f80f915375c220c71774f119a658b180e881686dfb9237ef2158c6c9aa0293e60655f018e944a8ba2c9cbfc8a97d224f01baf80feb7e5f2e11373b98c31e8940d654dc709f22e114d59d708ff0fe5ac6b8e33165a326af229397cbc8a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c101v139 : Both (101,139) :=
  ⟨replayCase 8 920 0xaa1e1374f4a702c7b1ec606f4a36b96475d0aebef353add7f147611256b977c03049c49fcb27b6c3e82539f3d29cf93e80f7ccf6be4d5d061423e37a2872a8b9287cc1ec6629ff09b0e48c386ca618cb454fc26e1d54273c3ad9a0b158aec198be0c55b0440892186a0d980cebe13e2c230c200000 (by decide +kernel),
   replayCase 8 1311 0x70d904e86e3af9c4e19f4bfce2aa7c677e3f66f4547ac284e3a27cbaa7222a424b8f2911bd29dfc525c3fbd082b318a6b22b4b987cbea1a97a5f954cab1433a990b9974afd2bf9f10b38c7fa871d63f418262642e6313c1b9b7e7d797cbbe13438b109731ff77dd7e71c11c30c4b9983227ce2555d482a5d601ab2408c28c56ac3aa7ddf515aa6fd2a9ab4b816d26b203031581aa90784e8661822ad8193109ca8743c260000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c101v169 : Both (101,169) :=
  ⟨replayCase 9 2568 0x1dc633032e46f99487f29a454353cee5fc44ab26b0d3c07af0af2533daa99225b773cdbdf312644f5e2c9f4ca0c58f0ba76303fa6b9055205de2bed80f87a24b35c20eb12315fbacc6ef7508160adf9adde03d65a4a16a654f1156bac23da9e100f022aa53e0f6dbaa9e626a0394c55ee62e0d1b40d9f0ff0a0b444638643929c1c8d59ee2b1e045529489e050e130b51e13932e1e36f633426449b40894777a4e6e76f51caa38335744a3577c773b22002550eaa9dbd8c084e1bb46f1c1b3b83db7de1a99427f0af281de1bfeaf34e36feaa578a9e57affcc5b79ee602787e9ffe1403828804b345b74c29411575209856b14e994e22710860508433ca682db921a7d2840514a107b0e40b314cac7dd2580956d041d6ce5ae050bfc4e04e302ff0a3e1197e457543db6ea7ff0adf7462a554d799181919a17232b919d4bbc05d300000 (by decide +kernel),
   replayCase 1 13 0x3b8c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c101v171 : Both (101,171) :=
  ⟨replayCase 8 741 0x36d6d8f08603044946cadd2b1559c8ab1eb8e117936be17da240603a35862ce4915686c16cede2c913b1f8f576dc59d7fa9dccad46ab75ba550e95e9589248550e95b96a63de95e95bc9d6ff963a57a578b3a562ae957115455d6f77800000 (by decide +kernel),
   replayCase 9 1652 0x1b6a83763527d22f532d6518bc6aea452f1de39118d48262ca0120ff51331721fcad2d5599b5e533168863518601725b280322c9b04005437e791337dbb2f897bd26638cd9e9550c0519fff75e363a5585289bbc26b28f18a8da441f12719b20601a0f815901ec62563a57a5712da4c4aab27b3b01903a559637095dc2fa855dfd6596016ebb98c837898e10615eb755871bc50570e2aa6cd9c6f5ea4618ac99c4b43d8b8a9476d5f15286cde0d8e80e786357e8da4c603d5e3355552afb7ad87016c198cd689406256150300555700000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v104 : Both (102,104) :=
  ⟨replayCase 11 7804 0xb35098fd112f540097b29f67b6c0185344105a2366cecd64ba4ec3c1088641e1d979d87bb2c8590db67600c5575589d86cd62328139f14f10b928aa9c1aee136bc5d0c7d1de4a3c3ede2155287b3c00b8aa2a87e7fb538c5a70c900e86f30729590eddb8092007f43348805003fa114e67b943e02f47f928aff68ff99c3d9edd5ed66e56e54cf9281bae5e02b581b95197678407644045775735dca22ba045d9e487549400371e1826b6ca14b56384bd4ea8ca1d72a3828e660f30bcc24a73dbdee83c5eb2b1c2f47937285b4d6b0fe84304f28061be655ce279220b1a8725c1431a81a746eab69e233fa70367ed59157ef923e75ddc8b2be681d23f3aaaaf48560713c91f3aaaa28ae541f31aa4ca8f17c6545213091d7c454f3955155d419266ca9e3584d7909798d423e54addf24f1a8c35accc45147c28327111c1e7f3c75f61b9be123e8e8a3a38672f747d6b1aab31a94f2ebd6eaaf950f20e9c5ee8e547c8e236a079e54182e92e71f605d1532a1f1612e8c59afeae3055ac26c0ca95eca5167486bf77f5a78b3a40fd7709898f23c553c8aeb97ca8f13ba7263bf5d21f3af53f88f99a2c873a9ebd8677cf88a5ee3df07f487e327ca5760feba306a38024448172895c5da216a42a44a8c76b232880754c407c77a20bd1e9754f874bef438719783ce883808eba1e9e208a74809630492094eb945090394baa4518970088aa8a005d3b00e8017400b381deb20754860197b0a754db3b58187f3ddbcc95d5291655df5cfff4a2b9b4eba3f4a688bf41dcbd197cced03296c584b97cbb3630db3280757ff4eabca3e9c00f8095104f489920b854896e5cde5274e1e970a8620ba31004842a5f04a4964bd03951ab902a2c32116b3dd298c20d08a8bd33100bd33102e209170f7994167e17ad4e52a5a654c01f3d358caa5e31b5845e1c168c554b416400afde21529ca704a28e4415d712eff52ac6bd52b9051dfcf5f3d5391d8a9c2440a5d0a714cca0d43e0eea9e715336d39c87a87aa6a8de803ff36d4aa54a51094694e54a5569c8edc904d5aa42318235c2c144bc240c3f83dce72660c0f4d7a67c1e93012bc5cdac60655c390c41ca46330a2e12c40e5899aba76654a7bde1fb0bb054e906b0ffb57a429e6949fb7a0604d8209c918d9bb0bb3dd750fb9091863e11949c81ca4c3911cec5ca52f219847ec5f3339919c79357ef72f4c2f589ce57d9b290e762e1306e8b025ceac474f39e2d07648ab94cb85732e503cc95890548148e62b2f939c8cf13e572be42c2ef35c9026047d6a05c0560462397302e793446c56bef972e572b022b1b16c729307f9dc75a7a658f4cfa3c07d933087cd9e8f32e2f270b948fb3e0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v106 : Both (102,106) :=
  ⟨replayCase 6 557 0x2b653501a2e8197aedacb1eb1b2a1fe156b886f9787dabcd65bb03dbfd7ab0caa4bc5a05050fbe47a9b0bea3628132065b541f51ad94e5e37d5c44963e655b2a2c56a2f7cb00000 (by decide +kernel),
   replayCase 9 1240 0xb065e51919ece80a8cffabb2a1ed65ec43adb2a7b1e2d97aeddf2bb63ca6d5ba879f32dc1ca7f571f32b76bad86de5ef63985bebe1f48e0d478877270302b84263234b820153e698d0f0f5c7154751d384d1024b29072a1f7c9ab56b950fbe47a965e6c6a78b2a74f9ff108ba8c41f63d02d65e3d4978d095216c4bc06acb86ac45baa2f635a07cfe7c2ef179fe2d3c540e54c43ac18acd0a07d8e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v108 : Both (102,108) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1326 0x2d950fac8a1ebd016139b8a13ab208f549dc7fd76e0e875c28704f3cf875453f0e537721d017379a7230445aceb5a2754b7adcc5363c98038f04338c19782119e38b4481b2a3850164e1cd67ff347f60280128796ac15380315409482b0b2a37110c5c0c64240f5b9a2d6fae7d92e14bf2d0f6fac2de6b10c5a6532a591ca961933728211d8f0fc78802b507f77fe6f066e1cbfaa7cb58c0c1c79cc18f0c1098f286e807980c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v112 : Both (102,112) :=
  ⟨replayCase 9 3149 0x186a679866156460e13a78330cdfcd81a715d0f4dcbcad732368d4233fa955d1b79cca006f36f02e5d71cbaa8e992440ad32f856b57c532ae66d1972ae50e5e6e318439f07eb30914b0c94c892199c3c4c688dba5ea708e9e6ee1e21e61b58410494cfb4cc3e866e3d9bca81bf53faa872e2b31f113857e75f7ed11be3fd641135dbaf7e75ba3d1adfa266f1da0267683faef0d8e6feff74e5d7bb5d95f15746df3ff9bce3b97faca6fb64aebedb2575f5a8d70f8cc2ad8034177cc46a1170b87c8deb5fab82551ab7517af975c2dea0c36a073884786d4bf445d7eebce2bbcf16c8cf31f1082af26d641f012abbcf71fb2b602ef3574b3d55efeaaafef9ce36061cfd640b656001fa4b41b9de2a4158767f310354dca4a5e4a614231feb3dee4b7d3098c6921188362d00efa2b967f3d86f00d2b955e8709e15984440db315dad04149b8416b165c2e40d5272b84ce44132e90b91c3568b71f2e2e403f72a28ffcc3cb95665452990654d4e2dd751c9000ca817352b902cd46b88490ed6390b9a79722f072206c2bb3c0000 (by decide +kernel),
   replayCase 11 1025 0x161250022bc29a4ba8c8875dabc2913559a48230d5156252049e4040e35903380faa23509831628481d55527154a22d1a283e54c0528c1ea60032a52501a4897f5a0a51051c20b5544d4c209920b0c181e15d52d1c3590358de26a829ec90fe965365eab04e8a5ab0042682a1901452baa792108742eee982dfde066e1330c4460000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v114 : Both (102,114) :=
  ⟨replayCase 8 744 0xd55fa8eb6a6c3f89fe6bd11c961fcd62a35c2708a8a105705208da829b09854dfe6b3113a66a8a08c7874474b7c0533e6d42c49984804c6080a299c2099bf1dd91e96a80e41f1f8e9854dc2039aeb6d155cd3708d61b607029b0a19f840000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v120 : Both (102,120) :=
  ⟨replayCase 10 3542 0x2c935fa8eb6a6c3a22460e88c039ac904251a66bf51988fca8c651972a3502ef5cccf543336665df13bc39586546b99ba5a9e6929b4815ee5d08d9a560bdf4043ad4f5ce8f00bcef55079c17afd03ff884ee7dc50e1f5ce3e357892f157b0987f5debfdf340f872bd3b10d21d3976d30666fd8b7cc1df4e9cc618862dc03bd77cf10fcd27810210f87c19c72a3e49998c5c422c6071e2c2b5ea58f92ccdccfe3df4a948ea8569caffd93841097522efcbf73e873dfcda9a72f0710dc1f9fe5e2d5fe3dd3bb165dd91f2ef98fc7a229123f2a35f1ef4d0173ac9e8c0b9da0ef30a08d1c844e73e7843a6bc7bd34e42017b14992608ffc93c52bf8b482c6e0081c944e43e10e9a682039b2763c422637b1ee7ec202fec5736b00bd5a23f60e813bde8272e760dc89a1f57ed674d50372779ee4b56a90d709505e10203b4c918a05f7e616feb0d7e96afec285af951716e02f61d7f8fa6616541026626545ec2d515db92653c900c81a7acb39f25218b418b710a19522d7b45a846a54c325d36f8e75f1ee37ca98c21cf5bdad8af43b922022945d744948519248081dce735b99730470812e60997c8011b900f62cc02ae15cfbb78ed7f4789c8dc8c40000 (by decide +kernel),
   replayCase 9 2875 0xca85d8bf4ae66007fb27acb33243355210d0d435606d3a952e708fac2e498751ca31f21356fca520a07666b4438da86007ca596e1d106413fde884dd7cc76877e52146b5ec7c757b5ee7b0741c81c289253966333548d0b8d84148de8148f0407b04f3c1be091e906c9f154828424413c2907b0104845408fd3d66be3de9a11f435932593a5c1e10e9a080b20fd85b062b27d802240c078a37ecd2c58d4fa3aa3bd8485d1d40c8d20d447d394f666438bfec2bd871ff3492f65ab9ba13c530fc3ef611c0b93fed47d61a86513e7206664094e1c7c6de0dd83d24995a1c00403495c940fa0641803ef667774d61d82f69a8bb80f6f7a5ec178d681a222b7b7bd2d70a406ab15efada1c2779a35275d8be21bc5eb72df38d61f58b1a8c647dbd6bfe5df24023526303891f1a1cd51be1a24f87cf0f934f88c3eb7413be47c6ab1bbcdebbf3fee8ee0049197b1e2dec1d502b0c2284ea817544381c601a0640f5b885d825b0882145a0000 (by decide +kernel)⟩

theorem group17 : Group batch17 := by
  unfold batch17
  apply consGroup c101v137
  apply consGroup c101v139
  apply consGroup c101v169
  apply consGroup c101v171
  apply consGroup c102v104
  apply consGroup c102v106
  apply consGroup c102v108
  apply consGroup c102v112
  apply consGroup c102v114
  apply consGroup c102v120
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v126 : Both (102,126) :=
  ⟨replayCase 9 4919 0xca8a730b84061f53c08098f5d20308caf82b7f538c14e05f0f1284b25c5680c21046632bc5e256f9995f53a030be1c3e061406827ae950539d50f82968b42494f17be0b92fbfd24b49265e09d3b974b685f838b439c10cce5272eb8ea78f50f0905083a1a774fe6674700c6cafe927019090e56f9bb958e681af60ffa0e0b5bba87ea7898233abc901bf75eba82f53aa4e2f9f1098f8be5eeef03411d2f7e83eda57a48cf88dc1d7b0ebb576ceb4375c9249dd39d2f1374e57b99ba7249fd26a7b54ab8f24380db7b6ee152ae308ebe71f873a7597b57daae0ab8400078d1c2bfa486b94a84a455cabc247d818757798f9047332ee266812e32815244dee8b27be1d25d25249dd25d2511c4c498ceeb2f6aaa456fd375666215528e9e0da5278d6d28c3856f52b825c7497855fd2fe1fb441c5aaf216d3abb541c363546a8c7763f189bf0dc925570481556932be0659248f808266798e233b2574be71f787854077d97bd5bd5e28b4ab8e2d812b095213e785229502716a050a11c583a8157c3e0a18ddf0a86a03940ff09525fce32fc090d31b9302f820716c58edc363bd8119c15142aefe380f35e9ebd95fa03c84069f1c7d36d26fe0a68de49afc7028103fdc7828185af70ce8b40ed00e2dcccbd8285f30408e257ef95e52387d2f201c3fee519c37f16aaa78b5a7d5cdecf4927372f7ca49ccbfa386f32bcc7d2cf92d55023a5fd30042d7b799b0e1c3aaa401d5052d9e5501ccd0bafa661ccd025eb503cfdf733157799cf542c039e634103977f580840a05b5c82f217044cca94e06965d704cc72f565390e810a7ab079d17bdae9335de5cece255c8f324cc47ed80499a81a05e6bae0000 (by decide +kernel),
   replayCase 9 2281 0x65ca9204a5d68f7f71fe43d24f751998ea2fc64815734e889003aedbabef79aa46e928a72a332981a49329335837901994b2a6bbeb4925ef1348195197dcd5d4e8666d37573edf7aa555318580f7ebd902400329aa9d2302eb4ebd67a5d4f66c4d48ea988f19632be511f4975eabd65249dbd1a90e52268b22684a8ce20b83f045a1d77149ca493fee2f6c8f0985c81d2f2021b492074babd9aace12a7d3683ee49bd924a0f9b02b3562367683c2b20294b4a5b48a654f66f591612485bfa2d057fed557ac952069d0f5a37b2724902dd5b2724872a1d1183dfecea101cec8722b52afe41767856b22c4c745655296a06f9d2da6b2a16c9bdc0749240d401f7fff4f29139b0baae6c0974bc812940223f0ae97d11c1358770bcd0afcdc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v128 : Both (102,128) :=
  ⟨replayCase 8 1081 0x165d42dbdb8033caf6ca9e3555e6555d90e14f0f6eebc57de98c718aa33e5eccbae66ed736f5590ad0c6dcad7e8f184b8c06a9474f285abdf0329e5c62d065cd24246d95223c9479fe0c7c2aafcea62a41c280253852cf409e8ba2d5d414e65e163148ae5720542e69f3b8156b951a90b50654e869ea360571d34d584926047ae6105c9ff703b0c0000 (by decide +kernel),
   replayCase 7 453 0xcb069ca722604b71ba557a4554757a4d461612242c930096091858f507aeede85d9ae718597d761ca810c383aa6b12a6156aeac9694921cdc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v132 : Both (102,132) :=
  ⟨replayCase 7 274 0x2c9186707328c3728241112403e77e4772430d7ece2edcc23a666e4dca11c11843c8e0000 (by decide +kernel),
   replayCase 6 145 0x1648c30d51d5046e119c91c141bc4c82023200000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v136 : Both (102,136) :=
  ⟨replayCase 7 800 0xc18a05544e0ae1556e3892a8f382450c90504252cd75180febc54ea8c7cb32f68450b728292022dc70955534b2e05c0b8f2a2a35544f44c1749aa9d02be935c981a3eb8d2fabd2f9c72a1eb3549c8573d7f7caf41082613933f449b941649a946bb9208a0000 (by decide +kernel),
   replayCase 9 1238 0x2d951a8e26f2b07a4837ee52cd2119f5906b23baf4957749426631d643a45522b57565e150d64338f3ef679a2ae21e55142d46f62dfb9c3c94f7e97d2e7400ff2feb6f5b9cd7776aeebbddd873bcc76531b53052ddd089261211826602c5fb60c0a774dd2cf0aae74f0ad3aa0635310a18488bf53c91f65e21f3571b02e3ec279a82a1b540b546a533091f788f38a42082931489e1ffa93844a18a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v138 : Both (102,138) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v144 : Both (102,144) :=
  ⟨replayCase 9 4877 0x12ca8e3d4e780bfb6d040b71b678bd7725f30f579e5db0fdb65cd616911e01f02fc7bb49afff8587aee4b533314ffb0e0fb3486e6c69d39b352f20ec0c1fb571a8e521e3197b9b21f8d25ec3f5ae4a06aad2c1dce04c50ee47f839c4681b8b07c943dcbf065fa048576ba710c892747d2f753a11eb870e91a38978fc617cfb4ce0ffa9dc433a5b6065eb57d01d4ea7b3542e6602efd0666043abe667c95779e967ac69584cda58081fdab40fbd51a47b9afc91d2da4cf8d25287407ec7d1ef3433c5f0ded745f9557a3fb579514825041d1932066410821992b6e2782153d1d4a866408059793ad9c8aca0700ae1101c39107c9104a8c42e7c02e15c4a392d4ba4cb3faee4b7c347559000df00393fbcb4ae8776af042d60815782399fe0886efc9f04db90b97626829de60654ca9ef003b7115d7026f19079057309ccbc27285ac40c57266ebc41f674bc2b597d25e72814086845834cd049eabad407b8e69ca7f0db470e01453b6f4260cda7ee503d76e28fdca71320015b41335837d5e74ccfe690a0927df330a086e093653f77d37e12e15b8be1d31634e9c3ec874e5900d900cc932144576cbc871105fb81bc3a22f4e6e5ecd872585cbb01450175c0b9bba941218567f72e44282721e155ca65cc258c5dd7b8c3e9c8804516696e1c37d38dcbbae26f0cf1697cee30391e755eb15c6bda57216edccb95ced23932e5b32e165c060c6ce46e7e8b1002b280438b6772cbf3baee42b286a09e27d329d6e06f5b9747798ffaf98fb1fd0c159c1bc91040d1a199282a667f0fdbda104182792299081053336d3ec59467c100b8cd593a3829e6ad5c82995d08239139e575c5690c0000 (by decide +kernel),
   replayCase 9 2624 0xb172a29ecdaa7333239499ca0a54795235cdca20ed71548598db2a2463c28059ef3481d51d80ca144a75d21e848d42808335145a238aaa3805466aa66a1372cd5580ea3169d165409fc3e1cf60e7c531bd6019473b0272ca80f66b252fbad4fe820a70b653c907dad09636a72512a11a1f8072a29fd059067d8d3dddecd70c825194420805970c6878108014b1a51dbcafb2a097b354702085031423100c230f2a18f0b78eca1fc543d808099d8ac0f8b40e019ba4b2e2d71b4e111e7b33a4382f3f84c23d940fec031e8090521d377984c80280599fc02ef3481aeecf850705ef51bf2eb79ffbb5d5181f1b99a1bec33209f6d19c45206d0c3a1d12cf2c6bbea811852f20827f4cebfe3064a6978a20b31a2401a571923dbca282453c7590362e341eeefba3de0e1a247dd14a3449c20cc3a79fee8c3866e5c65bea91522c3a18eedfa466f3004c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v152 : Both (102,152) :=
  ⟨replayCase 8 2215 0x59256ad0882a67427169ab6e286a36a2a8f299dfe019fab656b8542aa1a3726d36137d4661c5ed6a9d7f11a2f3eaca8c43adab8ad958bc7728d048bf5f95208372867f4e1fafd728edf0490b95b2294c87cc879dafd562482b4d3f7333a733d29d61ec455c06f679673df62635cdae34467fcf1f3f865e0edb0f212b728c71eec3d4ca8273700f9223172e495854ae77adc8aa57e9e71ddf2d950d60e40bd5b583aae2aa2a5ca8072bb9b5a4bbc13891b7299d00135db612e82e075c62272ff544b9177377a0807304ca8d5aa4c0988bd2622f30d71789ccc39311da435361c60a082ff721731785cae272b8bff4abe5472839ca917aec2517984210210e46bc5e2497e47185c99ce225c4132517dd0722484e4e720000 (by decide +kernel),
   replayCase 10 2029 0x16ca818d59d37353248d74dd46ed6ae001eb4eb4e24c3807bc4ce14e58f7432f750036492991c565a91954feb470cf8d5924a643ef144c784716062fd37de60b5a8deec9fc54a8e6e3ed59dc12f68cae3d57a5c400a4eb28b2ea724eaeaad5e4e60800faa01aa6a3d114ec012085daed08819510cd37cb3b119ac1d72a6c19ccd615c32735649d9740328eb643e2d6b6783950f3ce522cca9ef0b5ad692b3f4933f1eb53f2a3b0fa1692ca9de6add064fddd9e3e22e1c5087d9e64f421cb5a73502076e4fe327f0721f117c240a82517565470eb5bd8ea80fd2477e71cb3acda89252ae61830b5230c244b3ec0078fe9d39dae19a7528bd809b52564c0000000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v162 : Both (102,162) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v168 : Both (102,168) :=
  ⟨replayCase 10 555 0x59271dd729e818e31bb18769d34ffc86e9647f8598b3f94423ff85bf4a6098a5106ac2d9174298f9367f310c9a4c383cc5e43089772b85cb93050217f859c63fbfabf5db8700000 (by decide +kernel),
   replayCase 8 336 0xb24e05584a544dab66c8966c97452f16fcbf601fc2d26041399bf2738204dc522ebbfe1642e1040a211e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c102v170 : Both (102,170) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group18 : Group batch18 := by
  unfold batch18
  apply consGroup c102v126
  apply consGroup c102v128
  apply consGroup c102v132
  apply consGroup c102v136
  apply consGroup c102v138
  apply consGroup c102v144
  apply consGroup c102v152
  apply consGroup c102v162
  apply consGroup c102v168
  apply consGroup c102v170
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c103v105 : Both (103,105) :=
  ⟨replayCase 11 13976 0xaa061be27777cccf87c11de1e517ad1426cb5633b88127506eda89cad335157874b49d9471f1a0968e05ec2c7cb19b5a3c5ced32dff7ab9d672e729a5a3314c9275a9fbaf4a7a2b4a5c46ad1eb4d9e79a9b0f8dfb83247828dfbdc4925fbddbf31bd4ea23bb23eec9a88737cd67ac269fa8b211df0304e77d6b5af1106a35c2d219fd40a2cf55ea65a1bbad8b31702f5fae9602ca3d48bdd686da0eeb5bbc581f7ddeb697d14089a6ccd1a07fd4a27fa4a50702bf9eba824fba3b474166d9efab6798c6057f3d7568e1265a7df455f15bbfc9293efa2adddd6af27968b82add2a0bad6a7f099f20fdb737e25632ee728b9ca38b09a5bcddaf3a8addfb0adde51c59f5c506b83a8804c8dd45944ddcaab7167b0b28fb22c639f568225f56c4ae74addca0c12779adcf8e29aa6e1bbd7278ff7475150fca38b01a5b28e4e060a539dc60c9d78543646d16965ba1d793eeaf577515c4eec62cfbad0d29e17aa8d8285d5df844fb3fbfa7da33167c354662cfef39fd39fd350d4141425c5f8bfeda06374afe2cb0d38289fcf312c02ff2893afe7b18455165000528c28f698a57a8202f89edeb19ee71716174a50f45b90515413f7239ad1fe23eb6dce2f9afd6dade4e88810503f81790b712d1de1b89d6ff845e18f4bf578b055705d6ed0d1eba15a7e10516df69403f96bad45c9e6ab3cd6a00da3a9a4e4fa343ca22350f18f28f9bb1f1b73818b53a36db0deaa34fe5a68f52c8ff47029bf6334a6f6079a4cdf422857aae07aaf8b6873a7f9ecb565c65e1aab0a5bcf344f78b40e943bfe7fb64bc120927dbb2c6cbcfee700a628007f4e637a35751ea98dce8e734395705154d99a2e7af3ac333fb9c5a2482bc3c207181b55812f02a545a79731697a78c218d382cbf3f7f9cb42de7f1bc6268c5cadd5b1ede44eacc59b5da3a3da1dfb91fcd6bdbbb14b40e07d457f2b8fea1d44b7d589fb20d6e6e7ff9cdc7fe5779fc557afcb5dcccb7f0d1adca92134cb705e9e7ec9d913d689fd59ebad1de8afea1db7fab1023d7e7fc033bac16ae60fca3804dce93e7d2461f35a7ff72d9a0b52eb1b1f3b95da9df313948d7f137ad0fc6dffe4f56f9bb28bd705d8f016f9cd169ef04be19bf88a877acef783681e49d5fdeac8bdeaef5167bb1e9fe555857cdca53878e1658c57abd4a3cbc57ab6d6363dc88a9a4659ea3112a9fcdadccdb4558f035a36c7fe6dfaca9c25b6316b125885a22e30f607e1f79d88132527d1a1df4d802be2c47a9172b6ad2b43c05a1cea986bcd19148b953bb4bae43aaf6a5211a4f8f549ce2dfa39ea0a2f6c5249afbacc9f51496977913c15fd6ac88971f6582b8ff2c988bf9007dfeef22582930a46698b3bf7e404bc81fdb5fdc93e62c05684a2e1b9ecd36c053b6945f56dfc9b6424ef0dfcd9f69c1b3b800bdcf05e05f605325e18317fcb1307515fca69cf85efe62da6a1bd1d7713d003a2e7716845bab96eaec59f84a69f28e51ea1ca24a2d3251644dcebc4d75873b8e0d7c5ca5bd33be93fa388dbb2d91728d8ae214c854fd2204ff095c49c66be46b77d437868bcf127e2da6ba8899e13d964d7cf00b72c214535311bbfd086d3b69db7b9bdd8bc2550921713294a4db7139368bedb96024e1a1f0ba8a628c5d464df9ff9467f80f00eb7bd70ded7756ba160a9f0d756f6cfd958baf0cfee966bd705ff998f0b1e479c4ce9971386e7fc89eadf86b937d5b777db8bcfea6442e0c9ec99eae2726a7945242a2c93533f0a2c510dee37b73d5b711fb4a72b20629619318b05e0d7e0f6b9d3ab6d39825b225262f297215d84d0b230cdd87feb3241a03700ada9029096be6d729a7bd30d91ab96c739120c18719dd627b761e0cdf56c9f75a824ab9c9deb4bc9eb69d6f240471ff117187d659467fea1bab3fc3c19bc1e6beae93b1adbbbadf565e4d6f6eec6c0f6fbcdc3223ce98a2c7e0bc7c8f88f941dbeddd7c0c530f13a8b970c965df35d73e6b84b06d59277e0b71b054ffd439458af88663ca50993bd6db29f8dfad17db55c076b0e1fca39448bb65fd69198a19c8ec42fcd6db35eb39383c503d60061fb9461245feafea162102c035c53763f6024a1b66dac395f602eb55a1319a821156dd46cb85a9dcd9acf23d7383fab8f7e39c44735d192c857e6c5ce7229643b32bb4c5edaf7b9d08fcd66dbc6fee0154a1fd38bfb83abb6242c6cb6bcb77773cdd21fadb22772bdbb3af50c9e483e4724676efacba87d5beb6c7d6ec99e67f5f0579ac3776befa3bababe0d112212ddf9aeea9371ab9c9c1bf944489ead20675e51dc6f25c3c0c8ff5604101c3d03ca3034ab9bb9af3d69edc90f95f5e36a205eb4f6e529d60006f0f0ff0bfefbbb98f8108ab6ea75722db59cb2b93abb239f901f8fdab5a93467d1dacd7d796ef62643eae47cd6e633e4d4798be8ef6ec2323751432be1cb77dcbbbc0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c103v107 : Both (103,107) :=
  ⟨replayCase 9 5045 0x3f6479300c2705dd81728a622ad25b0479b060847bb2f26b241e8c04ad89acd682b860d0add857d07e83120c2ad989d839f5060ce9b82aa6ab0ebe8368819b36ee68a5fd6e47568270dbd2287fcc2a12ba209aaa3a88a14c5bb1bb0daf5a6988a0380a0e7982ba9df36da36caf6648e1d5857be0533cd64d5ea1dc5573eeec2b635d40290bcfadb27366df6d7c15e83553d6fe6e015c5317655005b07bbbf6d384feb2f262a07f3a9a22e4d2fdf30278717726a86cfa3d1af31a9a3449eb792287b9f4d13ed027df9ade1b86ca0618b7a9c0b5ab10bc85acd5dc1b469fdb68757372907f7a7db70dee0da3d5c0cff733b5ec286600243d408644296879668c82ffc4c140c4cc4393518a4ecf8fd40c51403bd40d439663c12a457fce67983090ef029ef5550b9830484560b2870dca01f506c79cc018048442973f94856335510463c98a83f6ecf785f5aa743c915cebc379bbee1d793fb06bd7663a875baa0c8f3add9d6a9fb97edf6dc2c84dbda475d6bf6f82c6309f0b6b5d6a9fa0d8f419b7d90c175cd8dd86022a83f6ecf6eaa1b7631bba90062cccb78fbd7a5a7f61901ac26f334f7d4343a7f7a6b7c549ba77c3bcfade75dd89e40c26ebdf0b9bf7aec3728a1e71f35fa0fd06dbf11f2638d9f9e675d6bc5c0fbaeb9d78c19630be8e379f45fbdfd073ff2beb7b1566203c6c5209861504095504054b0206d2a9f03a790bd520330c726db0754ca692d8598098661c0d540ae16315835d92fa0fd06830dcdea2340ccb16d82bb2daceb9c9d661d01b2de7c4c8ebf8dacc484531765b22eca3b4baf1835a0f41a1bc7b82af066cfabb831e518b0c7ea08f155546206a2ae1c2101e3663fcb07ea2de317a80bb2d6c15efd2bb420000 (by decide +kernel),
   replayCase 11 14151 0xfd91e4c67f114dd3be1dcdb72821737f8aa69a60cac5e87f4b5fd751767542a85c89c4bb505dc575a0fa1f70584d0fadbb4905781bb23cf5d9dc109f9acbd98703336f281fcf4f222c22814dc527b09d53e76618707a550baaaa1588317dc1f02cb5b2cc09396b936e6adee2579eb19bae5704fb628086ec58dcaf2e83c8ab7915aeec2b8771c2736e36c664cfb48f91589e534d9dc1e25ecc8134c0e0c475e3969af1374c21e96e33fe2be96d06e371584f7710eeeaaf0c10afa58da0da37eee8d6f4b3aa7e9603ab4596e4d59461c318598d8774131e9706e0e2e9ed0fde534e16436509b8aeae92d4d38da7b510edc638b15cfb95d4ec42b8cf1c113e3ac709e7f2b0830c7887cd4826053224fa4c6595e9543f905a47549a1aba33acbe80a5acaf57a95d9c2d2e614bbdf05ad16386d8da5dafb626c6e57c5c875758a5aeccbaaf1cba01d25acc0eacb81f12fdc37ae9a659688722aaa32c73d7f01f084dae15e6ac11d9df5eb3fee4cb3e96e7aae5a743b4659f4b3a6082f12ba6f6bae4edc12b1913717d2d01829bf76638408ea5f262a04cd7c4dd5d3ef62e5abe21168609fbb49d0e9ee11af29378b63b6f76e0b6629236044f6a378bbbffc480ebb466c6c2ca173b9f6cc567b8426d95f227b83b4159cbbe4575f7044559e3f9a622e2e33ab3c0dcabedd4f9eb42d98647df701b68b70b19e1dec5a7b84565d58d59e9707a358d44cbafb942ccb20c70c332c9bf6afec65409e83e05e06e05f4b6de932b98bb829edef6676f7707df0ebb7bdf975e05ef4947c0b8e36f741bef6a13c709f02a7f5b036f4e753ff795a3fcf3b83f15ee0a1f7cfda62759a4e851de45d8721a15c1934a86b46eb51d4f3de45acd61ac72d599c4a59acd2eab3434bab6c79c167a1719a74a75708034fd2dcd5a0cb908cea8762c1b0eeb4a73d7683708901ec46ed63824073f958e04d07689367173209687fa933ff62d3eaedbd4c0a4f7fbb086487ec28a0483ad5eeb578dfc65abb38cdf3d29b334f8760dab5f502150044d4f53b7c3a9cca2bbb40f7adfda68d68c748b393566726d34c81054dbed82f1b722b2ab1f1aaa73016155bbae6602cb22fe02ac90ad98a520ac941ef1d0def3003d7a657a15eeeb3dff01548531949e73f940c7be3227d58b7a58c4330c91962ba634331bb46619d89cf348d26ab32efd52c7fb933cd430107e4c55305b03ae74fbb46e2b3e39fe24019fc73d5c075acf8e781beb6f97705ff15371770c3a97d53db105b03ae74fbdd5f295ceb9db47d10b18c4da3753b47c450af22edc6363b17744323da2cc148f6c7f7476431c3865a31c0cc6d119574e0ce1807b893da205cdd8643debdf9f4b209fbd71c5b04fbaaebf88baa1ee24f937de3734ff716dc20a7bc49b52dfd7b4d7b880e93a92eca195feb9d1ff5c8a853127d9745da475834b52d6c4f917b3ee9c18b7da6dbd45a7eb4f51744284c70d68341d5aa0d63c6dc387a847497599d504d30633703f72fbd53da25922f8f33008bb45c0ce093adfde5571c9bfc5409831c26c6c37dc2cf917d06c4bb7f58d8e43ee16719b3f2eba01a5a2195c6d1728ac265ef3dcd73ada3bfb3dd353db819ccd23c1705e6ae3967b20832cf1cda32f7df61bb40ca7a0f19dcdda2e4575fbd768bd2de7cf8999d8eef833c2c86ad96f8e5868ca0cb2f257be1ef8d79bec06d34e9a43f9362ef504f2c7645505d9fc7ed1a13efedd150a69f6e74b1f5cfe37ea0983f1ba8d05b665501762695edeedc27fa8dd50f5ebafea3327fa8f769d76e14dedaeff51a1b129f67539736e29a9e69aa55b5662ede81d7f6ea73cb368d9975963c98e01f25dce3beeb9f4582cceb3cfdd6b73ebaade0a9a74ccf22e07cc51177bf9f6158ffbdfc318cf63ace30caa04cc598067893160b75e6d6781932bcbe35f382c0c1602adb44c93e072808c32a81334fa5a6939d9a34e5b75d8764bf5b34e5f07c6bf03b2062bf2cbbc72c99d416e561db9b73ef396b62783107475f799400b73e96a5530527a1bb22800cd1897d555c3463bceb4be785540bd0ad1855c3030bdfd06639570571f6d26830aabfca3b20b34369b294c840cb8b83b7ec265610f41f641830fb49af1b769164ed80dc3a9bdea435640338ad04c736b0f308d87150baaae8a4198852d49b81efc38ad0be6a5295013e4bcaf6363c1e579e5d5a6c4bacb53cf7bdd30b5d9ce6b4142d499abb36d367f47a8b4b5635570e23c7005949eee77d69b7bb82807e0dc5cebfbca5d74dc5219d7745a1b177dd79cf717f767e376a0c331c6c8a41e47ef7cd334c2bb33a956502dc5ff79135a3035f40d098260c5ca283aee7bc67cd4831e7cda92315f7ee8ef4fe36cfda7f6ddfd640c34ae18658419e39ec8953619e85eeefe36cb2c2ba0fb22d192b09801f5b7be19d44026c3b2b100203130333db29a0eac546b2a096ab126875409993bfb7f5d7b9a50953c5c503a33f03819fe2a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c103v131 : Both (103,131) :=
  ⟨replayCase 7 2085 0x10331412c989875295260ac73650725e63db5c620e30e76184afc4e5fc169e2ee16bd73dc7993f05dd9031f49c7982e470726fed6f263193e3cc9e57e2c6823ad1eea9e9e0c32d45010bf00fcd570caa9c9bcc13d49475eb2c0610c30649850ea88cc3be9bcc6f969550fb32750798f27b462b1cf01082049de13984ef2b09a4eb6e53c166031bec9ba5fcdf66137452fe30c31a73bdc05730279723c74a5534e7de5c02b4d272162ee5c623c63859375c174d9a4bd6f6329ab140b55fdd5f7a9d08df6fbd6f5f6bf45ba032664cecfffd3fb8247f7018ef711ac53a66332afded5e4f63b2cb64f6c26daa96516e76755547ecbaabf55036e6f5a9b75aa86930ea6b52ac780000 (by decide +kernel),
   replayCase 8 2545 0x1601468568d15f7aab58d650941b21072c9685d9bfd58486e9767b4f26c86c8ea964748662432d68fc0ec851848f100ce47a222b9c9ee32c264b52bf9719f2a573e54d1ecc2612554e97eb8f4c7a602a32856fe98406a442384d703ae99008bd033f073e7e800cfdcbecb3d0216ad78293d83937f3e1619c056b51394c609b28555f2e69280b2f79303016a54749769e02e0b07ade8491d4d43da769b40829a499aa90a819a5d56748518182dbaa8c6c979f78dab92851ef542af9c97bd9f9da1ac231dc50cf4673e85d7a31fb7f980c28e2e5901c00c8598d03ba1e4da4cb25853c5df0ef46337f76a24d75399d1fa3d033212f1fb1cf570940820309ed3863bc23b477be192e3f2a0ca9d18f792d1da3ae59ed96684f47bdef9f465f8419e7965ee660091dda70e0fed3c26b26435904bcf2314242c30584b2c205e7d6e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c103v135 : Both (103,135) :=
  ⟨replayCase 10 1931 0xfd91e17680b7cb305759f7e4be769fefa30043edaf90a7bf7abab655b57282b457bd7debafa05974184dd58f78aff667bcfde7dbcf7aa5531eb205fdefef5d8ffed959aab5310526fe74934094727e7cdaa99a4b754f63caba1d923dfec2cb2b56c955cc86aec7a9fae4224becc429a4d014cc097db4feafdeaa83dc1ee575ae55f0bb4518c39c9b873fddb30813d0b6c34cabee00f729607c1f1c8056c13b9f3cf732e258a813163705bac86d939e687d5dbea94202b249560a50e9df14daa628e4f57aba5ba1f0e96949edd52e44c3ced62eeaab09256b4d399867f75f35ab4d6d9d34f8f35e3dd79af2b888a225604ea0000 (by decide +kernel),
   replayCase 9 571 0xf0bfec86761ca9f2d5dc081a29af2bb101322bdbe59b2d9ed849606d47b80ad9b6c3818c7a5030012db5449f9b51eb6863d6aa763db67fd87f35e866d5e6c381527ea05a7663b940000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c103v137 : Both (103,137) :=
  ⟨replayCase 9 1171 0xf98d59fe75eeea74a3a4fb3aba3ab81813cf2f04c0b3824eb3af777f95c4aeb6ec1f82fe0bf02f5bfc0a0fec16ef832f7b17720b3ffc0a8038580ae5c9d5a4eee1cb832fc19b133eba5aa4fd68e8e1a184a293bb92aea34796edf38fb21a7633adda7b74bd6f75aee6fb7c0bbedc19b13055d3e7368bbaa650518e06d37db0e92757590fdbbb2dfd83626eb7f2b62ee6b7b760000 (by decide +kernel),
   replayCase 8 1622 0x7cc6eaa8259f4ece188021cf00c7155fa5856737ee8b5412cf76d50147e9d574b6c6e95f56a1b8402fab55de2a2c1bf9a5363679d8d69d90dfce837506e2ab45ab9e187be33406c30dd170ad17a6d6516acd470aba17adfb229e5cbfa0eeac9ac2a507d53b697bff8ae33069470e842ab8cd6742d29e78ec8a662b870d1d40aa069233c2af7bfac1e82be9d626b792ae07dc668ae4469c0ea81eea342dfdeeaf17388c7f95a1dd0ec5ab5a26c2aa96974fbb7f54a6afe11c5dddf234dfc567f74cb9f84349ed521675fcac0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c103v167 : Both (103,167) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c103v169 : Both (103,169) :=
  ⟨replayCase 9 1368 0x16c1b2745ba93f4ba084ff66b83ec6bf5a11447832cd3acdb9e26dc9d3695060d7f14a29868f8511210d668d628a3833fecd1bf7b9988358d7ecfeeb3dfab72772891837c853fcfe6b1b0df17268717306cc2ebdd8b898be8ca2f30d18d56594b1b462f18e01a1e1bcb8bd9ae2e757ec36977635bfb21449d67b6f8f67b9b4c9616e1741d7e422f728ab24f8496fccb672cd34e16b185c2f85a1b86e1b1f11462929217c67735d7d5b0dcfe0000 (by decide +kernel),
   replayCase 9 1351 0xb60d992d176171c37d8e227eb43203453c0fc7d962d00f63986831ff4ecf16ff19924a6378828bcf2bbac87ddbb35ec22a2b2cd5367d6906de2ca14b17d91da0fabc9c7ea10bc7d4b154abb2750e4a5b28727bf7ebe63bb1ddbff5ceceef17b09d7d6911740d9abf86f616c69378b2bed9bab2652c8a6b6c72cd1a2ca2ca4e45caf81f7896ca144aca249a893a89d5a3195b8daa92f68778a1b289449d746a426ed2312a7d8b6307a60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v106 : Both (104,106) :=
  ⟨replayCase 11 5474 0x793fca2d4c33c31014e0c3de9e29c157aafc6279df76fa4fa0052bf8c6e56415c415d64447e65eb6b3fd57affc25c37d572feb880640c683721c80688d65cf124b86d66e68d82875c84e8ad72a8ef0aee015e006d7a617f6bae7f91d60f4f98c7e404b6bce27a65ab9fe3bed049c04c723dd044db7689861cede310b4eab3b366cd9dd20774fd9f2c0f1504589c52bf8c7a40590523b1dc4725e5ee90a22cfe70720f6860ecece7070a00c7a786e426f8c8ec81fe902a7c5e99e034bef6597383ed75ecf9eb2f2b9fe5139aafe991098f5ac479a64b22332875f1cfd28b2210d827b672d461164037997a94436a2ccae6c71ba416f5998291c8b52386a8dac5b6af66ceeb46dd68c1cb187ea813639a8fde1d3ff44e40e03e52f746919bfdd1f4c0d5c910d7296483a46d23e6ff741d641273920ce7202fb570d2276d5db85fdae8b6451189b0564975fce872cbb60fb02c751de82c9110d9d0a2469c179a54a609a27b1f67b1dd30f3f37e6cc63c03faf3ce818851b3f118780c3a455fa114f3b7d13e6f6cf2f3a1dfee19c7e9832fed371237449c7b8b596402e48d8c8f0de9d21555b6ae6f279bccb228b86be51eee74fdb5324718e274079d3d8ff4c25ccd0c2b0c175fc2e3c401b3fe741443fe6f6d775f18ed58fb919b3cdebfa67ca270faec62597098eebb5dce43445dce4bd3dbf5800edaf88e23c69923b9111f5d77c74eaaf25386c752442e76bcda7786d711c5fd8211243130528565c87143e51098e598109aad328879a52fbdb949a9d0d1cb4df32ae8cde5235319a9a183cbd46bac889ab51430d44bb1faf0f2f2c7883e9863e780b53f32fd13e201f18e3be9f88cb001f55e312c4711d9f3828f55d9f5d46b8d3257292cd5cb945c98cd7a9657c8333ad6ccce050c2c149ae656ad5a86219bedc2e10c47ca537eb95d15fdc6e5aa4b1547f94cc2eb427d500000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v108 : Both (104,108) :=
  ⟨replayCase 8 1648 0x6584c51c73ce37f3cca590c07e3ce4c63cf3f6e9e53b1e30c586c1f8f0e292520122e2c6bd7a43e810c08ff32b6fc1c16d61a08cfe31fa9bcf3c99d20a4d109213a40371637e4c5213012ed215ec88d50549d7bc990eaa0e4421e5af7930b093f5c9f1bc6fd52acb7d216f3692db2c27b14940d387ed208f2e3c8996387e84614cc6a031e30efae9d8ef4ee0227bbc803c9bd04a0478f0ff5aebf5932018af0042aad0f69c8450e8c09759bb0f760854e0bea6e8f7614e38816d7423b106a49e6de0d63b1e74804b96d658a28dc40000 (by decide +kernel),
   replayCase 11 5820 0xb1c7968ea3bd6b7468eca418ec3a8aab66a88d69d65444ff7c9e7fbe7a3ed44420d8479db6feb96a3f2fa9d1e9da8ebe52b4ad3df2a293655dae2d41f5bf5d46a552ba3e213fdae797ae2cea3595535bffaf45d1affaf795a124b5b4edb2015edb97ccd23547a88648005444013f4fb29ee3f9e7a41152865599d199d084454a1a74b8bef90c27a403f9a94574d17df25b51ef9e905237b6b7154665b7b0cfa73d8a5cb00f62b259c820d0310c6fd21ae4febdafb8fe138c36db5cf5ea3c070eb8075d2b297264e8ce30461d55404e45074858ed356f2db3da3266320e9ae9030ea38010aa90e3d98291557529491d93ae2a908a00ce3c2e5b2e3c9026e3ecf9fe84f57f60327bb0feb83c670e40104e0b34290e3863f4207ae992845205ab24391b90b8f3375590e16afa4e9301e2084e1325107c750ff0e22d3d8bf3dca2a6c55ad87ce87caec3eec1e5818a9cd162a7054e548a551004660a90bdeda932d90aa11481b252f7b7e7450906b5b0653ea608a3251f7da2a7148c8e0a2c905716a2bb147443f8ef8eae85382ba4c894b8a57bc774e63c1f9e407dbc9ae848dedb00ffdc5d818c99e6631dc3a4c640eb6cb070a8ea1ae8befbf90e7e2b42d1d74890e0296872921c005ef0ab8d1bd01c563231575154ed4f003c564e8911f0031985286a1a7d9638afe240787a759180a64064d6a0152556f5e8f63613bc3ef9b6dccd0e593b6d544d95202db0fd6b8ecf87c5fc88f633d88e31a74f424e9e3aabfaf54e90331d7d437b5f3ec3957da450c6f3fa9aed18dc058edb17d9253fd5ea329b606c830c82815385186198efb018275c1e18de3b071a1025981151160117480c630c86c451e1e90091ad953dd9ae7d9367d4885a7f83fabfae3ae2a7511c867e52ebaca4464f619c80c331db2c307eeb6c53b0933577c68cfec266bb45c1f8c3f5365290051b9b1e14e38478abc8dcac63c116cb91871096df3830d18b48c4700163c38831d79eaf3ddee0f38f031badafd64c41ba20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v112 : Both (104,112) :=
  ⟨replayCase 9 3399 0x6175b45511a62644ae535242664a214e43534c752cc29072f7e701d6d33a2e9d47bcf52a81ea35a2cb9435b4554da23c47500c9996649922c0a418834577712ea3b9589d299db249060b92f7d03eb38983e9ee6ce666c40acd56589440f0ad49c86349ffe9ed3d851402447fa99854050906ea3935624c8d52b957608a142327413f1f930ab4a4418147d6dd47be533aadb75c6400d271ab12d77d8234b999b57127aa9007001c419d8930fe824bddfd4730934f9390fd3dbe565a61df2cfc457447cfe4a22907e81b7330e6408f3b2449fbde100a3bc0185556d89c8da88be3a26614edd4067a4820245842402cb441324dc11c4172a20990931e840cc21cfdccc3882e50e64f77ae5496503aee9351feb0565ad2dda28d64b3b4c3d4635282bb4db38141ce650a949a49533852ed69ef00508fdbb542258134f2fa79fed68e2526ff6b4761406b394c1016a46a1006c86b350bfdf1810132596d67ca4b0d2a139cf90d2489c44d6c4a431b27916c4a4c8005ba22e8806d39cf4c7a7b9b071034f847d3c12852b94d3c83130db358b1b530d3afa6307eb85daa5620ee51488b45f75d7dd75fa97c020000 (by decide +kernel),
   replayCase 9 2541 0x2901851ecca340fc4ec109373da81d13eafe14d13c9231b5cb1a066c0658c4f524c139253067ca4926bc55d6d9632c714b3304d4a9375b5df0a2c9351f51d97063245ab581cbd4bcc33000b65e219875c17cffaecaa70a10bccd30313511aada5cba495e1daeebbebbebcea3d71d79c3bae1b75197a8c0b25166b8fbf7192cb25d796191af9fd82ac897c878056eba58bf13f0a2596f1962ac55002aab6324b192cccd4b11b71c7824aae0a4a6acc6916c46df7b7c4ec0d8f8efc12c17cfe3cf9560206d41f77febfa81c16612aa42679a3964bdded8ac224fc76d200940cc3f8eb6611873defe29ed1ad30e882fdd1f10d53477518e604ba8fa8fb35bf3ef4b3bae2a9983a8f3e149eb9f7a55930fdec32751c2a607b3130751deeea39848f62b62b1ae3f077b5313032c135c551e1cd51d46a01b59d63ee49bbb35d460000 (by decide +kernel)⟩

theorem group19 : Group batch19 := by
  unfold batch19
  apply consGroup c103v105
  apply consGroup c103v107
  apply consGroup c103v131
  apply consGroup c103v135
  apply consGroup c103v137
  apply consGroup c103v167
  apply consGroup c103v169
  apply consGroup c104v106
  apply consGroup c104v108
  apply consGroup c104v112
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v114 : Both (104,114) :=
  ⟨replayCase 8 2013 0x315b570ebac29b6dac29b1be42454e75db0c5e322b1c0f9d5522bc501310e8e038aab96d3f9a13ac4e0fcbf717faa7cbe2db650c60a8ebb5a1b67f04e123c6656b4c1d1faaff0fdab9261011d8870898aa0b7b640f004ce18de37b65d79b641c824ef774874813bddfe1c64a0a49ff9e4333e978820b0c5c625ee8292b8ddb8a355cffe30090f0fe0fd83d013d738b8c25eefc25afa33c42a9b3b4412813b6d3d67631836f3e2819f280ea448fb8ba23d3c23ee2e6c19eacffd22bfa118a912f64a51635604161ca4e580b50a872ec11670b0c2c30a3959609140b56de575975ceea96a4c1cc1cbba91c2cbc6f0c02aa260e61cbf5faf95e8261c9040000 (by decide +kernel),
   replayCase 8 1900 0xb2423aa6006943e670d5810d0b338e211faf0f0c3861e927dab4b4e84a1289a7749402daaa20984610023a98071826901ae2b3ee85b2cf8457c380da6aa814241cf55ec026b8b20452b504e528801af8055403ece1561dd5dfb11d4355107aa878ac243dc47f3a1ee23f88dd5c36962580ef673c7e0ef69d2c813da1374d18acf087aeede58e2310a9bb4e018062bdd06c16d0a3fc8177db5560b48ebae188b9ecc62b7b5c5bbff727cf44edb62bdd0f8789717c81de46ac1b593dc3bc6f7d64198cd3299236bb62c450c3607344346603676cea93643c4c5663faefd08c1858acc7f607a11416a89a8ca0986000000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v120 : Both (104,120) :=
  ⟨replayCase 8 536 0x1e3d60aba7ccdc86b0b16844795212b9b4ab2e72cbacbe3ebcfccc9a276c5a255ff6544e52b072eb3072292ec7d1f0e2c1584b6c5a6d915ffe7796cef2a5be551f2d4340000 (by decide +kernel),
   replayCase 6 110 0x305124973378f532a4c9e26746320000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v126 : Both (104,126) :=
  ⟨replayCase 8 3374 0x30522e3e71758baf6d7db91b98be0f51a0eba5cead2b4e90b21d1d3e1d5a4157b6ebf8a079a6be5f0da2357e58391389eff38e1e41c0b2323907cf2ec56403a5219330e42521a52dbaa9ca111e61925e100a3b6c3a422c5253e1dfa525f3bb3dbffd1a7447c3b01e90ebdfc63deeec80d8e8b3c75382be65e903949bec85ffb26774241649ff462744ae445538e56bd84bcb99bf695d4fa531a6273bae88bd7d756700d8214571bc8309c541b07c8eb8ebe0c937561ee42c541e638964ebac34798e1eb066f87b55a2bc6f9ae5f787486ab6c3927cabe79af9c9cb6eac012f0ea58508a56f1b871dc410af362cf626461a4be76e02356ab4f4b0ced15fb487e99cf233a9bd8b1ecde8ae6ba6ea519079b56369f0986a18c2099232e2e6b8ad294302db7a6459a9ff4442384f4569c3414dfb48671b029b029b0284c41ccf9b0a3cda6cbcd0d281d33db319a503ade746e41b26759f31249f34992aee49de54b0a3b2eb6f2fe62ee011cae558af059128dc618f0c94690d7c80e5228d3d086298e83ace52f8761ae665dc95c99cbc1ca738af460f4fd19152e35cbb47b3e3890ce5c73361dc060000 (by decide +kernel),
   replayCase 11 2807 0x2b090e8c09156d8edd8a9b8d04fb313b8060aa2f7844267100330b531a41ed47e42fb74590c4909660692dad96475f8724fcf5743ebddb625592830c42a14c6b6607430a2459b3ee6c32c704e462ba18357c397ce2ef08c3515b6a1b1c9b9516549a307510ea2902fd555584e8fbff250a247911f6750c3a8b458514bbecb13852658c78e0c6e14e661a5204cb24c1e52fdc4463e11b6d587e62efc59513135560c559a73d9864b8aa2c7d92f9fee2903af799b8a95512903af75c7c4fb2aeb41f33793dd7c9fcf1c2893ed5535df481ce8aa87627cd5073a939058c77cbb3a18d235616e1432c970a1d1330b24c098849c45612aa9094721ab15ce848b2c8551e4feb845f7b89d211329ccdba5cccb25132c91dc3bccdfc10cb243d581f27c931dadab129018849035c12c11872404709af6979a9f75950c17b79e51c916e24983d971a4416acd58b24224cab6f29232236972db78eb0cf256c55d0585b140000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v128 : Both (104,128) :=
  ⟨replayCase 8 1780 0x7ae17b6b98d7d7eefeb619470f05a8fe94dd5e02dd5e02ba2a665cbc3f23aeec0e6c794ded4390a8cfd84a6aee846dbfcec5f5cc5dc04f3b211675b70aeb9e1deb8f07f83fae380bc1fdbb6bfd63a43adad6f4807c7583775775626e846b81607dc8abf02c350d2fbfe885ac0fa42fd037fd40e6ca4e706b2866ce1d8b17feb116359bd1f7bc34bbce6f02eafbde1e79cdef3b71be805c6ec0961a5ff15fb817763b02ecfc557457e84b8b743ea6ba0b8dd84eb62d404869a8dabcdd96cbe28e6679b520cbc8458ef80ba107a068c1cdf50729434318e1a79f2966cce3b220000 (by decide +kernel),
   replayCase 9 1352 0x30f688f654f6f72929ca51b9f4e6b9f756b8f3cfba89286b86bd7b4c5a8daf23575d36fbf80e23b3aa06469b34d639ba4ecf6bdeab2fae4b092c26b22d5f193d9d9d20c9713e30a86077fcbd9a2e3bcd53c6b9ac91a25edd7b09cad44a21af6b30d2da68344f484e8fbba48b54438edad2d1b863789a3745d95d56759b2d9b73375e33efdaee1afecd2346f15d741ca7bd5503b265648784ad8b5d178bc3576532a21b2e1f3c87aec80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v130 : Both (104,130) :=
  ⟨replayCase 7 1417 0xac2e773810e530573a2aec3c6f3f0ac6faff1646fd1b4862f52ed1de555690c942e80e80880c672201c4ae173c866355a20c24401e888077807d32c68a44e9f809cf4e7c2a7bb06ec5cef57b1e4a4d772b2d284023f5cf7278a353bfd2467393351bb3ee8fbd84ac0b8f1cbb06ec39cff9a9b257098f028a50f2aca0e7ee8e59f3a79a5f22a39caec12c087867c18679807845ffce10c76b32f7401c431fd01d00e5d825bcaa3babce84878f8ddcac26000000 (by decide +kernel),
   replayCase 7 845 0xcb3b0e3eb13e89e60694752cf944af19d2890f854ff0abdb218a1f76310f968509ec1f900e48a21f48575c62790190f21d647071d9d339d0f88f0ef61e79de1500375963a35f57f85601003bef6fc6b096121bb0633fc2aec0d8ee0ef0abb027f73d8c641e31a043d1e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v134 : Both (104,134) :=
  ⟨replayCase 8 422 0x70ef945130c81eba6dcb10fe69c83f2036204583b349c3f4f605c0b0d7b5f32e3bfc99cca01e90481b5f9036644baca424245d65020000 (by decide +kernel),
   replayCase 7 303 0xe1df28a32804c216b84a019a6d45ad184d900c9092b503d71e516a709b760987596ff09b3bcc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v136 : Both (104,136) :=
  ⟨replayCase 9 1966 0x964b077a7b3851c785708398cf6b0984a8a2853f3e66586aec731975c8721402778ff9bfd04552b5c55506d7d411675d1fca4efcc390959dd5ad14869ae0dd8151d4fce00f287e31525b6523d229526347c04ff5aeb984a9ae64a267c02ba70f025c798a7c62bd1cbc098fc696961e0c5a5e595afa9e7f2965eb6df767292ebae55980058c4cb4001ed07b7f5c022d15feafd52b84f628a834be52bd98fb748797da0c1e787b9c1c684eca76501fe198d087968d3d8c019f3de1523ff8f20590b8f378f385159f0952511d94ca5195b6c0a7ac1c4dcd6d306a7cd69709ef3533835220570d970aff05056c1bcd7d94db2e13ca494a00000 (by decide +kernel),
   replayCase 9 916 0x2483f77ac0cd3432d54a41e2b7b17d72b3195b2032d7d6613f2b31523bddec958a2a8a628af20d9f2c5442d15eb985747f346f2690758b98625f3feddf7a4656d627a073817b79f6ecc0c96a4d71e339ba602e7c980aa9f3b3165583e60da62b2a9e14964881b2ea6b8b641bdc5a199496b260000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v144 : Both (104,144) :=
  ⟨replayCase 9 4187 0x2308c683b8a3f23e1bdcba3b0deffd905f208c0e554da388d1372f306891acb257163479af7d468e0ecbd65a019770729eb5a67005411a67cc1d00a3a1802b8396c1cc2c924c3e70dc8cb5c5ebbfea4c5755a2ab568b5c5ebb71fd49c3b1caca228c68349d8f1d77ede96258c38345d88bb1b3b3ae9fd9e51f5781378a237f25dbc49d8bedd9fb76d3074b1cf3bca90f07255a6053f4f51d83a99eac040e999a14bdb5b251a59081f8512ebe04041bab71607d1d7b4f8d329f876a076469b571a4b749fba800a09680288c68b9fca4925472f86f5522a2ef98d16c1c91ed218492687aeb8161a51a3e6349c234ca7280159f2e2ae3056ac5631a470c231a46f470f56f80141eb9f002a002e3e62c82ba8078c68a0f1543c35407fc64045e638e0f73dad5e3279ac3dbbe62688af192ef35b7a232de8d14b34683e733dcb94963d6cbce584634a13a43dd4f65234f70f47590d7f5a34e8ec36e29e7cd7549e1b4a9e07473ce70c5296eaebf82e283320307664dd5f756bfbe52ca6925d94eca3ce504bcc1f61b1b76b574f0456611e908d223f30527286f8e0c530dc69642c85271a4691a61b5d4043cf95de63617cba8f91fab2405f0daf008d39996066479e0e6174814e2c7a4ba47b93efa9f0c4030751d6b28e00314a27dc95611f47e148d11c83d59477292f69407afa05759e28f20b1cf383b82267865c4f4924e5658fa826781f6efc0aec04a08c680000 (by decide +kernel),
   replayCase 9 2290 0xd6628e499961949e69133e468c3296e5b0f38dd2640061f3eaf4a65668e04655751c453d931ba3b484fc6b18307b32c9ec2d9b9ec47ba8cc69ec9469197a234bd09377b241a263405284a9f34b1c55e7997888b24f6f66e032e1849c737b470cb863d0889e0707fb79c3b11f64eb9048120220ee391c23ded20012c6cc9f202942027f449b15baca75d22ca28bd89898047bfa10f97896f0f9bb1859feb83ecfc80ec01f67fc3ccea5a5acfa2ce6e65d925835fc164e4bc640cdcc9ee23244f79bdc8e1ee0e29e6879b31478448c9f1a24a48cca2f6e900543d208e6ef302c92c8fba8194d2651764e90e31f5efb85b6d603196db3158bb3de17a968066e7bc691bc684dcba80f3dd8ecd11b571a6e59187bc6967cf3ec9d9f62c9c69b6c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v152 : Both (104,152) :=
  ⟨replayCase 8 1007 0xe663ce122050bd9255d9c1dc1df7ef1e08220225cf65dd347e52e71d809742ac862d9b39705d80221a73d1e9e28ceb807b791305cf67b9c0217397c0209dec9c9b444c89af5ce4109c2254a74aae5a809bf4e51ecf6fd6e99dc62bc64222b49904bd26e42735b1d52bb05cf0bafb000722385ca417fcb1f1751d5066bb1c0000 (by decide +kernel),
   replayCase 8 725 0x3998f29dc1ca5c275ed1550c84e465da80271c009d1635a16cfb5a1440253f7091d9a44e8b1afe8098ff4044c741bb44d4e276078781807df27029fa72b00c64714584752f68857b7d727476758e6ad7fea19b1d63a8e109a8bb9e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v162 : Both (104,162) :=
  ⟨replayCase 9 1660 0xc392984d8e00888ac74096710577c7a1084d1f957a385975b2eb942f33bc0c795d56dffcba5055aba5bcd25a88e18daf6cd22177bcda6523fbc2ebb5ef31f7227f1c6070416c97184f5f805726e943c45e817e84e5cfc31e051aa9c08e5e8e7af111cb9ff0f744aed293ba253977ad1c75df06d7f3fe261d1ca3909eb0d1a4e0b938d8116041568060a5d2c0813cae57596728a20732a9df47e4956024cbae72e91c9d975c80e08036cb75d45532345ecb132e9444b40473acd73ea027828a45c5accb030b63fd50d04a64768e4f5440000 (by decide +kernel),
   replayCase 9 1482 0x24a14e23dcf449745ef5147e10127f20c3f3d0729627ee42679e47bb8a741c7174713f93c32805b1e4253a1ca74e8f2466ae3803dc600b61b28bdd9daf3d5180a5a8b5c163539c227dd1bb05d7003ea20dee1c7f333cf511e71e5d7652f9946c9ee001c9013bde1b5e5d188fc6c111cce042091a7096b45c550065453008482fe18662c3b8570a3beba0c6f708a88635ca4a4567b08b812c3a3847099ac200c4c1bad3028630ca238bccd0f9563144010d80db2000be6a0bbc00000 (by decide +kernel)⟩

theorem group20 : Group batch20 := by
  unfold batch20
  apply consGroup c104v114
  apply consGroup c104v120
  apply consGroup c104v126
  apply consGroup c104v128
  apply consGroup c104v130
  apply consGroup c104v134
  apply consGroup c104v136
  apply consGroup c104v144
  apply consGroup c104v152
  apply consGroup c104v162
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v166 : Both (104,166) :=
  ⟨replayCase 8 1846 0x10aac78e585983d53dcb189cd2808cd0719391c65b36e5d81591b783582648d4479e5e5c5eb146a08433c2d77eb4f18a12d481c83c0479ebbb0abe6d5cb9b7c0025dd81c80b94ec82b9838d03280d65c20297887885a698a915728b9c8c9e14d20aa3c2f8639c172b90c0165fa411ebae1d38333952f1d142e42be4a7ff7ba1a483f7ed89dbb6b0c301e0263809199d8397763b1de53c1baabf46af33aeba801bb3c00a0115c7a470298bc8620d11e99eb8871cf21ac7ae6dd33c1a632318e8c83e065fa35706eadc75e2351aa9bffa47a437fca1b81c3b196ea82fd232839636ed80398ef80820000 (by decide +kernel),
   replayCase 9 1244 0x35b3e1f4705960919082b2c922b173b1f9db8e0b8c980fdd87a44fc75eca7e3ab116898f11dc63ec52c0112909caca6c5358eec71d257997ccaa90413e3b8c9133533d828fb5c363b8c6c718a6b09c1bb4440d30ec396e90b788a94369ad34d7c74c64050dbd9493d8344ac64924ba435c974d225a274d6270f5f2c62ac74ca5222538d3298a7958459d68da887b221ee7db86cc19d96ac9ed3fcf40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c104v168 : Both (104,168) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v117 : Both (105,117) :=
  ⟨replayCase 10 10129 0x1a988100e17c6057754858495b3b9dc7f6783ce1696d28e77cd97183fd043b3c1a11f1d2b38bba3fafe7793a3e9bf2087367592bda9938390720bcde537c9407f14b06f3e164395a4e9de568a3fae86bd7abf834f1461af082c1d8a7003ba0820e1948104840827fc98ac2355bd7fdcf4f6177e2734a63d3cf3a65e645716bf3f33b6d3cee57c7207f5aa6ead369015bcf79c8dd5a7b8b6fa9d90632569e269e06418cc1ab41ff372136ff972532ee08ec9e13c4d84db02d2f24f8155c2eae51f555bfe70b4b8d070c5a51f1858820982702a33ddc03de75d490ee86b3580f04cc7be0971be6b77466ee9a325e2d775795fbcf09abeb07c4eef86ddc127849e67f14bb0149b6c320efd015aecbc3e7d77c6c5a7b20c266faa5fd891577690a88508aa7323fa9c7ad52a9eee2fd4619dae3069bff8daa43ffebf33fe6a064d0bbbea3081dc17749f5a13ecceca7751b01f2afd474f4101a30104ff5f3a993be01d1b4f3b8f7600e3c17d255cdb04ae2a3787faa6938cdfba31ebe5db7f57ded3f46433b940dcaab6f7e7e04b385228c2908ea2c29852fe1306c21dde04dbad3c4a7a694ef7f0827ef1a7939fedfddcd7a6d7036e7f399fb94ec06dcfc0e484575084ea90ab5172868cf90ddd285c4c2e0eea0012f1dfd6655c07e6c965dcdb26d37ac15d1b57e6ba6f46e6b03657460827bbad2bba08ad867caf8b758849b3cabb9b532abb88db121548251a5cfe62f98f64cf30e9e2f98ca4f31840eeabfe01387b9aff3b785faf52f98c6db24ec8c9de23864d56881af664c007f0cc18829ec5062628bb452d8861953254de76775afa9b3353d27d515462d29a1bf0bb611c79e78c706ccc33f73733533b9af8b8c5d27a27453690f1464e0bffecc771e06e6afdfff6602ad372d6e9dd695835cdd63fe40bbbf1cef7f9f2dd8b36499db7edbc61c43e39c281b0470c88dd6118c8667f85dcd3b9467779f225ab643d1b9faa0e6893ebe0790b23784e4f3c3fea90f424727ff21c2919bfcf16cf533083cc4fcba2c5119e09ca23790c2ee879dc405ef26e765119f093e778ce709deadc28fc1b7a346427e5dc2994633a53de7da593bdbafc09a1346f082b4f369e611aacd513fea20007814c17a9a1664ea3f3b507e7c2e297e3c6ad0265ce8fcfb7020cbbe761941ac358001512be6333f883a7814190c6b8d418bce22a0f843cc7049d821d19049daa60d1a00e939d8c2a0e568cc60d61f2568a282f1d5b4190a4080a0268ac8c929cc207f645e993834776d3400f3b666f65ecb6bad7416c3f872a3baddb0f90e123012f7c3d5e076d6c1af2331868e87a4f8067677103f21c2735d9e6cee9383947b2dbb7e7187bce35dd3ca8c2f50eba50d27792f1f4515cdd6eb00bbb0608361614b0cca91fcfe4e4c9e5fc023bb77ddcabf8aee0e6b105dc418aa94de2fe4e1007f421577261f33c84533c6772995d93319dd15d45f967f33fe5984002a799f49a4a730fe90a78a56d34432da773f336bafd2030835606c18783ddea927684fe90d96f09e3ef9436324f93a9e2aa30bd6c0ef1ebaf77599fd5aad4b41d06fc0115155a7e5e055b66545608fd084208442211852117762511eff95774c42a97ceca72b3baad00480d1952dac54b04202095292c7bfc156a9ecb82466eed0820def03fed65990532a85dc55676770b2f1ed03ae80d94cff9fea651dca28ab6c294c85dc1e8415963eb808cf567703c4b54885780cf8a64c586150734b731f0878ec09acb05dc557748d51ee9ee9c460000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v119 : Both (105,119) :=
  ⟨replayCase 7 379 0x744f2aa1bef7570515c8165d0ad04b528e51865512793eeb279d23cb24e44c2a12c796eca54d84188f3b9b5e5f684aa0000 (by decide +kernel),
   replayCase 8 1006 0x30b1a721f0e14b495cc8c6489c807dccb08d4916c31969230e96e1c3e2dca53462afdf7a6d5d409ce4110045a504518f4de9b54344e9b5559af44d4d4882ea83b4fdf74401784a2e9430543e722ce5492c5b107a247840362091a750efbd9e14d65c1a59642f34e94d4b4ec856252239af4ed3bf79861ae429ae84f204440000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v129 : Both (105,129) :=
  ⟨replayCase 9 2465 0x15ea4eb12af4f0ec78de726763d0dc7403510fa782bfbefdfc7c94bfbed743e608167fe9eaf0ec69687ae605d87d720f3474f72e953c59b5cf58d83a2fa79708c902287dfcd5742ef949022f58f4f203a7829cf80dc8b4c101cf81a3aebb0c055cf5cf9bce4172f8c11d75b63ae86f8a7902a102cb7d3c8de727e7c41eb6bd1bce48112057cd122682e987413f889a0d82bb6a1cb58f4f0dfc83fbdf681268aa8fa57e432c1f28df14e957f7befb6e9ece6ec6854483e11bce4cd83ef99da47a7900e8b77cd0ef3c2765bf187586ee78c2c8a01d0e005507841d63d3c80e1e0c0ebc1f848369af242619f94320c0c085d65ed32f83f55a27a331a3ca48f8c10bac06dec61dd687af264b06ae5f07da684de4b23d728a049d579a2eb68dca33a92f25e49d5fa4b4d93aeb5e75e7f6c743d66abbbce0000 (by decide +kernel),
   replayCase 10 3008 0x1d62af4f23ae80794afb4d0ec30178cd0bbf3975cfbac0129e750c9d4c702db97f979f2e6d03ed343b0dafbf35d002d070b694ba1ae80168fb1c2da064bd7485abbdd5f97079638a5e970fcc0fb92fc8d6db710afba9809a128ccdb820a5ce8d43f2cfbedb3dfe03dd0b6ff098ff6257ef7dd0f7f175103b1f2e83721e61a883efb09da88e2d47d728a053eb2a5fe60ba21c60d5ac4db4964d12810e9e64a04005fdd52cf8c11d75b63ae990db768519e3ac8a3074f22c82919650a5f1123e301b46707ce8cd794b78c1ef5c6a26cd2c8f5ca2af4f3542d5ee097f6257efe7da73abddeff3016c1e11dd8195f6fbec95793aded93edb34daf2a7436278e2f52013ae8e82421ff927e49b6c5b510ff9a07a6a4a09d0b2ea2a5f7432db5f7f20d3e131f7809a40777f8cc3cbacb4246298f2de852522f74e912daf43124d743a0492e42ca29e0f677ba56afab8b7d750953a03254f892a77877a291ed99291a050c4c4db9e34d8ed8e9d767092d52fd4996fc61d61bb9e30b220000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v133 : Both (105,133) :=
  ⟨replayCase 10 3053 0xcc42331e4fa6ee6ddcb37eba0e175b01dcd592582b0d29eb30d37fee75964b529b82d768d3659578895c6a0bd6aced97c73d2701be31ba53d57b1e85004123d2e370ac045d2f82c8ac0a6f954ab3a2756a9050fd70b090064fe26ec604bf9d5844221044c6492a456384b24f7fa1792f25858c975925592d4dc0935610f9e796ed5f3e4e4e66a2803a715a36ad1be1b79391046d889f9c78d744fe6a806755387fb299fb9f387d0d85ca209eb8f2944408b0f17cd5ea09f800942d554c14e297f01798aa49d9302d958222fcbe09bf1f995717bf110aa1822b92d47e272501ae6d43072bc3f3d4cefc6a81d7eb83a3c41493547e20556b0ae15958aa8413d7ed19eb7bf28df56b3d29517edefcfcfc4f681f97d718972f837a2b8da1ae209b4216161d37dd9bd3fee7d9eda161690b3d453705292e7c4bfcda45cc17e95b83ab65ee2202c31b1925f2360bce3ab8ab536b16798f2fd62d6161d509312102b1ce93c944c16ed259a512a414fbfd412c159bb13ea9b41cd8c631639b345a40000 (by decide +kernel),
   replayCase 9 2555 0x582ca9548ea919c33b68ea90687a7a4aca3a76b7abd18846a42e12759d6bc6367774065f849bd70dda8daf2035016e3ab5a417301543abbe0e9bb80d91c5c3654fdf48f61a05ae39a992d73645f6895ee5ac940294f56ecd2571d59b01077dd0c84d55c4d5dfaac805528ede8de8d10ccdddd76e5016e3b2f72ed0168ed841b7b500b8f80b8c60eca855197c95f2a6dfb2ad3c20a31094e39b5ad2b349350718a09dfae1264eae3f29ecc60240a732ac64cf0e3328ef8954947ff74540aac436b4ed85e58b5b65ed6a97065e2a95a8420a80e8dfe6208190571730ccb00e49295463c9ac071d315c308305e0785d761414036f82b740205331a9424bac20a27a3f1be372e8f6d14280f15370f8f821c6e8be6f3f03882ccc1f64018f3830c18d59251302fd42fa16fd42422ac99085229b8e1bdc16e6094464920d93e6335640000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v135 : Both (105,135) :=
  ⟨replayCase 10 7584 0xa3630b2f63bd307133683bb9c6039c0744728418954257bc4283dcb8f683a1e5b410de1f3c65b839846108c911f958213edbecb7cef0cc62869cefae8530f8b7e43b944e2de2d30478baf7a56b2554ac8824d060ad3968087064d93c891d992a669807304f799a4d48997d2feb51e8a33e4826513694d93b2369fb0ec898799abe1e51c59e59cec76cf46226ab236442b91723e1a7bec8bc32f5a3e1bf7dda779ece2f47a118b45f32755204793bc8bb6f8e9f13baeb8500b9347045d7d30222d69f2d91e40ceb542e0a566f240971e7d5c63792f279d9f48bcb33ac330cc0ba0b3eb4cc8bc6319932dae272bc33543972be1413936e84ab69d7d4a222369f9776c799e04db7290c8a0723c51d60b6667268e1721a68e5d7268e1726f9a3ccfae965b977ac1f0d9722f0ce66eb0726dd05c9be6972eda7eaa22e18c60439c0e69f1fc3373fdf594687bdb64571d4611b4204369faa9144902c4dd0430c9ef29dd70a38a1b0820a538be4fe32e56205ce9341caebf8a166c61046701cae6488b86197cda40ef9840ddfd3be61417fbad704e138bd509e7554603699e79232d49a37c2e0b4509af0f81790907c426197268c6051c5aba6d724448117f98a2824da85c325e65e0a4bc514117aecd1c20fc0ef9e4a118414397388bbd4dcc72eb9e81fda6a6c34d8aad8cc9b38d8817345515b94705b651d93dc1967e0e6ce7bb2d3ab44e46ff11212b88828442707784bf77b65f246293d788a1108bde2a0976e4ce8e5c86e01a11a79c9d56b7737382ff36d81a7ab80ff35c0219759241f1eeb815be7c05dfb266e277c3be10819f1c4f9f9b19dff8ba067c713f8881c4fc4e67c62912037c4086ff40270364ed3a102b7cf8af97fe91efe77f2821333e20211b5f7584ec44bc087bfab8e05bfb916df363a1273545aed7b6b9fa57db87def7c60d78b6b9ebe95f6e427799a761f8a170761fbf9b4940ec34067aeb9dd8691a10db798547791cf39c8e1092c12775349e519a4545207bb00f88648d9a46681a174553246cd367b678ed546e00a2b9b328fc9570f28a126a1944da58d9474b3e2e1c63d44b866f3e31236d1aef020138fd9a0a07e879c36e7324677be31d334d5ef86570924dcc84c324c499c4276df04cb93806b7a4f0a71136c281b4e10d37c02e638730cbe02f87241084d56ca2073183c85583ca5693d0ab17ab1fe47225f89d7ac2ac5df8e44bf17feb9067ee2f5d24b28a34cd6020cacfce3272176e09ab306e097f8a555d73a33f3c3672baee5cc67a5388db690693e8b8bf8bed07bbb4e6178f56b32d9c8879a5cf3c363391070a017a50c0000 (by decide +kernel),
   replayCase 10 7640 0xa012b4ffd6ac88523ceaebf9498663c67540d8414926c2c15c3fa75a69dd3b98c954ef2552626aabc91e657af4e6df1a24dabbec3111a21dc4962bd49b8523aa3abaa7ee00f4eeea0da55c44393c4ddb60f1747a41698a10e8a6c2a98c1106b46921e7f3579bc495916ab12a9ed3f188619bb2feaba0c80716dabee25912769c26036371f9822f3fcc1a96382004b0ed3f69e94e2acdd99a4ad4ad875188169e96aa3b4f55e87814946a05e7540100096ad66632cb5a7b4f5abde3830ab7d4b1149519f1fea535e9d4ab5a74799cedb1a75b6f5a19988dc4603611fbf61c24204671c7ea0dd4bbe602c8f33eba596e5deb0d3612612bbf32a0df337581bcfe12635a764a88aefecba5cbb69c76a3aa914401b401256a712a847147bc8e0e87006f680026d7b795835ad220d1623800d9758c0184227c8743a40184e84f1addbb8e4849d117149c13f523cf079070bac9a426efa1ddbd524ac9f371ebbac831c20419dd0a4d48812b7ade7c25650b8c83a92ef9d0b7cd64757663e3b05eeaec3aa2bb8a3e61b26df54477140455d9e13de70943115274e9e126a883c513321c5559901eb8d48da9ed8dbf983015718eaee26086e3c4db27e81ac9b11021f6ada07759b6c58b62c02d931064aad7fca89834eaec15e495a76bab8fb27141362f4fec9ffe8ab1a28066f79e124060b3c611f23ee81db171c07ef3fef2f80c3da3f231ed2dbea286a1a00bf3ca0d041c9189027df2a7b521e2d8bb82dc248e31de58071c44dc700fd3403a289286b5a76a73cdbd5755a0392874b23fae503b55e56f7e1d67ab479d46100217188c0dcf1eab3906f55d69e500c2ce6bf85fbf9b557098fcfb3c1d447d4771ebb3de757451140e1733409ad6619743506aba1116bb5e736bbef5ec301d0b6d77ceaac2780eec3f7f24619edb8520595b549c92c75764203d600dd0b524aa7515dfabaaebc32502ae0d668b6901b5758ab4413559321224e38afb43d3bc5f2fd4f59e9a981eff26ed0c81a6aacc0577cf69da7006a992815dffcbf17d77da746b34280bda85421aee797669aafb154468935556a86abe2f4383a1ab3f1bd9d42a74674fdf37b343faa89e2b091197e29873d704692fd4ff098bcff5d87facd09f1c52785f28c0fb7c891b1fba9f53937509c288ddf42b7bced1d88343e40a062e7602bcc43b2f32c5cd5600aa66d311fcb679c23b65e01fd40876fe1c48076fc5bd642694a80f8f370aa3b6e7c4f1e6fd90ede21109518924820112f4de917cd1b5feeeee41c006cbf720e00365c023ecc9db2f1e0365cebdc736384d84db6296b32605666189ea03a1aa74cf51425e466c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v153 : Both (105,153) :=
  ⟨replayCase 10 11338 0x1caf08549a2f73daaaa90bc4d792ad9eb7af42154ea2c1253d59eb422799b3321541104e2a695a6364d0160d95a11fb46daedf5f7ab7e22d08a6f5ef5c61a95556e1aea2ad7fa44e338954d1c456ea4e1826a5d46aaa9eab470a674b8029e8a8067a0e84a644ae145e10a882d76ed154fefd6ddf00359e912e84a0d0d39deba9859b3d9681fd6216becbee83f0a2cf45abce1208201268b2649e56722bf412dd85cf7e60c4cfc924c2baf6d3acbca023c823da69825d3cba269fb1045fd88984414fd968ebad74e70bdd3929f911437c1b992e9f469f993e044ef7c457bf2eed54c7512734b915c73df88649daa6963b9590c88e7749c85cdc1244cfc234efd72d637e1fbded27551c8b1b909927dd68e5d7e1da377139591408b94499742ae8fbadc8a70a517ba82a3b1becc8b9f33e067f0ec9def9ffbd7911f81dbeba7b24e6f7cff913bd774fbf4e5fb199d19a1911cee9390def9ff2209f8e7c97fdcefd72226f03f11daf39a2624f361f51394e03b47008a6704f3844423f18ed2665e75c93ae9c88ea88f384d219f8e0e93133da7241f9a97730caf511619289373d8f930b0173ba67b4c62b95a65d867dd7b26754457227e349332e97e044ff3477404bc981dae889a3473974e2b9092edbb63792148da299c3061f1bb5455ea4515b779e89ec6967559d03d94bb6aa042c62abc9e5a30b70367d5fa87c6f219d187c631efd43f06976fbb53f18df0291da83b1aa256a7f13e0edd3e27c2ba24277c130c5a526fd7583c367a99ab5468457249f46c761ab50e56c50a55ad3c84169fac67cef9d5b03f777bbbbcbba612e8c241108207f44e8cd199443de389fd97de589d0dd3ef1a8ba8d55cd98324ab3fdf2cd9b5e759fe7f3ae0a30faafc2eabbd49deaf705dcc8952860f873c478730a9728c13439724d278bf0abf27fb811e967f45f89c9b07a64bc4379114346412f57b82b909cfc765d3820728c3273b255b812b62f955090ecee319150e78685dfa478ef24e15fd3f706a5b82fcefff861f9855f90cae785da52a956c65569c4e7f76861f087364df0fe37ef19f0fbb10e56089743e222870514eab48a62c50f9ddad32d4956d5b828b8a6ad539a4812163b50f290248ecbb33ab94cfc18ecaa2e7d615c1484ac23093af492f81671bbc42355f0cee907713d97382f63955cfec9f37170de1b55aa3fd237bf51fc116361b5f6bf7be71f81bdcaed42c6fc0d38f95edbfb967c2fae8b23e1b55cd7108a9750d714cb9724428d92299c2988888d1b85263ae7c14e50437a7dcbef6ca30853052923a083529232a96e56fd3db79620b9563cf93764ea5550c8b5839724510c332b1d3d41364e9f5d0257186723793a56a350ec38253ee55475d7522163fa91153de504a7d4ae1453dd68eba53dd7d995ee9efe954ba6fc26aeef677b1cc3d8294841f5c5615c10bf547ede836a141f8710ba12ea97b6812570fcdccae100903bdfb7fdd2ae208787a8ba883fde527751051dbfb3853f74ee61fa86a5b44e55a7f50f597ed1a96715611b5de0a72bdb76aa09cf77aafa6755397e15a5b45ca85deea4ef2e51255efdf7e2099724949c20fc23412fbe3659cc239a55dfa5cb700ae683545187a29cd33e3472bed07794445da2a25e310d4453c21b8053f90713423f6254c755f46bf0a9fbadcb4ea450594575ce734c867aef00972eb33ecb397e3f145135c53e5c7424c9f033d09792a192c338b3574e225c2438b2a9200834e12ed6f8dea38413db356cf52a8510eb30c67c261268cd679fb84d751aaa7ea1fef2d43da9d75b5e76918d8ff2bf7002e699268c81ab56d963d58451d9e53a674254b472ba3146a1cdbb7c7738174c65f5d5d30d3b5bcdd74b51b4c15c009ed0c30a96b4725725721863c038d028ae1c19f0a067a861a05cb95dc867ae785c2e7801cb5724551dbbaa975575ef91f52d70ae61e12fdbc1e8dbeffb479fe0ee57290308cd8e750d473d2e0000 (by decide +kernel),
   replayCase 11 12732 0x3c4139af869167079c551947ea1d5aab5e31ae142cc0f7ba75521e7867ba5fe95c1cf767e0bed7b28573714226b903ea14351b2a730f6665f3b919a899ba7ff33fe1574152fd50a8ae829aaf5eee3d9317d42cfe8550a4cf57902d659eaa0f79516a5add567b10297d9cd35ad0acf2fb3cbe26aa2a56764edbe59dfbad6f496a6bb21443c481bf44e29a1542fed1e20679b4bc417882ad0bc76c842cf6f2852b31ff6d4acd494295efcd1306ba64bcbe872fb55364ffad7f64419232d7d97dd0095f62c7374f95bac42220be3da3a6cb82211e5a4a97ba735e402b3394d61a199096312d2e81e752f235e72ca2123de1b3cfba679d7e497ea8825bd834e41ba728ce5aeae01fd647fc47833b5f85fe3ddddb2f64fe3dbf5bba8fb2df728fed466a4e2a8f222e5694452f13f6a49efb670823ecb7d9d361c1132a4b9367ceea1c43a2c7dcd91671509408a9253e776790a9750bdd02b223a002e560889c5270a5111cce0dff527db384146651a443a4085946512ec905a9fa490d24ce9c27eea6686b82a730c5281f7a5997323a8fbc5081efb7d9cfb4193cf66598a49c8ca5d3f0d7b2d4f6ca8d5157a914554f7597fcf9923469c4843cf291a2bb4db24d084414bb7efcdd48dda97495dbf947f29ddb57facaaca3a3152f9aa6ca4bea1d24a15921d14dc1a1ad2453fdb1c2881d0ff3bdc14364d15651bd167fba17e763f147bb9497292bd12e59f66ca1292ef9aa564b4934b26a96592d25832512b24d922bece229c773670a45367f75944775912a3b5ff1b7e6466e9d25f1b77ccacca25a16942213b2259b375b62bc18a3469b08cc0ffd488d33359fffb2ec57c17167f8a6b3fd828173345367dae92648c9e7fd428e923d966ef9281a49eeca854723aa79ed4e13240910b40cd1ccb224305204672da0114a2fb54f1170c94b315d3da0ac4bb0969041ef2da48e0ec0e77d50c94fac7ac9e410fd50c9291c1ffba943bf5a9f5c560527e39b2678a9cae107dd71500b1bf3bdf96974b47d70526df5715846574e372ef8890b3afb3d0a729ca729c9450944fe1fae364ee9d615c6c9b247de0d14b92d212c57100ba92c155971955f77e597ddf928892e60d3c9a74ebe0420b64ff1c144fa77110add2174cf6672df141556f27e23df5971942720b37e65ca465cae3dd64253928d943fe5e57146cb3eeca4a2a3ed923227d919a4795b0cf0cc4c7ef42328e662dc61239a3c0b7e25195857e495c1c24555192aa4fef653bc281fb84cda02295006ddb3db1ef615f6cd23fbebf7d33288447d717320c4ac20cca9732b845a5bd459535a67fe399373d9ea60c3e9144a2b2fb312e334e6c2539cc314ec5336f7a3097c6b05057c2e9c6c78435c074efac08fb4636be17dc2467598ae9ded6706849fe7d7e4413c5dec65a20ca16e9946e9b553bcbf8e1e85475be922d415b8ab5b495bffa79c41090b3b71497eb7eed23ee1bffdf0ae9fbf107d8885ef6d5f1b7bf3a90fd25d49b2083ec9501f5bffa7e172547a4ff5ad2ecdbf2eb3ba65aa15b6e75d3feb423efc9ccb3c0f6df086e12aa88f3af712e99e5a80ef843fb9b7bec711025468491bdfdd1f7e090e5b3c974ea027d5080add1328d407c796e8951db7ef28885960a53cf0931062256ecd418822c3ae9a9f79d6b6395ea4663615d33aaff848fb3bdf4146cd26cba67d2ea938ccebf42c457ea97945f74345914cbf7cbfbfedbabd48a34a5c85cde22a61565150ad54e6a8db0496fc863614d7e052ca242ab0daa5c0fa4ae9d705e1e40f09dd14ca8a76c134f03aa769253fbbdf740a9cc37e54451c0ea65bb28cbd830f3efc3939338414c70f6b7539703854a476a2aaa5e31c0e4d437339de72e8a52e7f1c35ac7019c194427d45f9654a5f2d932dd7106213befd90642d6956b8a19a5e4fbabd8defba3db1ef132aea1d46aa7302a16acd2ecc94ca9df7c21ad31c4b9f5df0397386d44d6a5505d3e5d4aac184aa8a71c41bf6a6d46d42a7a82437873fd4c40c1f41c145d3b84159ada889c853921693c3974c3690b3c6660f2104871d536fa87c567d38a5244d43bde22d397e739dd3aaa7880b2fb94759df9a70fa06923ee85a2b48a0686254642ea129e496438a8599995337a7843084b8fb413bdc85df3edb5a9544af6c75e692e57409cb588e03fcf77df97f37b5ae76a2fb6a3d4b9bd59c95533322d66b2a1f2e6e14d67ec9cd7c714ff1c176a14ccd8a1aa20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v165 : Both (105,165) :=
  ⟨replayCase 10 2153 0x15ea449ca1fcb5a5e4bd37be03977ae7b4c2d74d29f320feb0f5d4c6f5843f8d0243c1de0ea784f53fe1642103847744c4424d409974752a69a10433476e22b0e051b1a4ca2b89b270a79cb9b8d7bf5eb6713ca366526a91852111b3478a479a9e2393774486ff4a32193cc27ad3c63730990213b9a47f41314fbfbec011e331b5789a68e37d81f60730b5484f1d18632427ad3c63351107a71a3b7ec037d806235336bde2fb03ec0b32974f6baf75fbec9555483b1e392db364ef055f235eeb1fc22d6d3fbfbdf76449a420549d0e9be270a1fdd78a35d35b4ff96fb27d65d93eaadb1d7569c9553531906946b535f16d57b64dfdb6267f7140df09f2e9348397261f140b71db7df7a15cb4b4e0000 (by decide +kernel),
   replayCase 9 1872 0xafd81d49d7281f0fc420c0fa5402e26928f8d90a5eef80029621fe29def40027df6fc09de94104f8925c68d5230f203d727e5116516e39b3870691ac39ab1c8ac392df7747a90684b3abf70727dec6fc49353ee6a8f109cbba23012ed9a6540d75cf25e919e98d027745ee47d93b4a6d5e4c73351864b0c5cc323558d6a80617c1969088730b791b893870634c69bfb62b629b26decf369392b3261d2e46bd4881edcc06c6337abc18a058a0e6c6d5fb2e78b6c7ac92fb0121925965ba69b352790e9db5fc40cd5dd93fcb6d4757324965b35966ae35889e9b4f9746cd5957400f6edccd38835d5a7c500000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v167 : Both (105,167) :=
  ⟨replayCase 9 1190 0x771554e4ee32e10e48a37922eb706f1970f170d5a3e326d68db3474897f3c34f968b79f60787bd616ef1b6440365c52af2477ceeae4bca2d90e69001b03e5bd969b6f4da34f923fe63aa880f882d516d51777db6efdbae612148bdaabd36ab67328b4f7ad0faf089a6da56bad947225fcf635dce32ec76f0857c51cd33add6bf9ec6b8741a93e5fc744ff3c278b32897b1d18344ca0000 (by decide +kernel),
   replayCase 9 1011 0xee2a6c2ca365292e1e3651034fee7fcf1493425e73e5604e4a651e3e9581c64cf1f7247676ee76758bce9776d8e48929f78699eedb61e79caec5c3ecec4acc6391256ecee57896d332c4eac253adc3bf85504aabd9067b3bd9d1b634b971d955567b088ab3c7c5e3e658699632c205f45aae84f45e512a8c9186140645c120000 (by decide +kernel)⟩

theorem group21 : Group batch21 := by
  unfold batch21
  apply consGroup c104v166
  apply consGroup c104v168
  apply consGroup c105v117
  apply consGroup c105v119
  apply consGroup c105v129
  apply consGroup c105v133
  apply consGroup c105v135
  apply consGroup c105v153
  apply consGroup c105v165
  apply consGroup c105v167
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c105v171 : Both (105,171) :=
  ⟨replayCase 11 11053 0x1b209c08c49d89b293fced947bd70260a6aa2da14a661de785deef478c4f1c9fe060ace563350b91438ff60cf877a817363d82246726ac5ff6243363d34ed8d17d5b215a9ac7ab7b1157a8c4ecfdeadb53da5ed7c0ac65dcc5c6c2e962e7c2985fab6fe7bd63c28cb772fbb0efbf89bf728f2419eaa6e33bf28b9e1e90dfb7beeab0b25799fb9470bf56f762c55ddb896c58fe7a8a5ecbee8228a0bc6c472ff4d0bb9d5bdd3eada7f7a6a0bb951c0528c581b16a60b51dd9f7aedafdf76a7d74c24c356184d80e4b4bb2a3a710fbce8a1d4637790c7d2681be405ddf92c9cfebf46af3f4fdcb937d8fe8d4a6309e636010da77eafb5cba31c1ee6935926ad7b2ae43dcb449d623dd241ca895a772b8c34fd3e91901af02e17b63db5d8b49caff0bf592f34cc7113973eb88f2699a5088a3c5977792d3a28b95ecedb1ee0b1268d47f852219acd2e64d2626b1f26bf6f358cb47c916c7afed8def0a2e4e73b7ee6dc39dbf5263bdf3fef0dd5c153193c1abe51e55edbd8de55ef5ae34508e24f4bdb3b624f6cc8bd85c2ec5e6b144ebfd95b34e57f7b4175f11f8a096fd0324498f2ecf4e7925fb757055c8b3966b28fb1a4dc15c1b3b3f6c7db1b9ff8d92b1ec418d767ab46fc2562f99a7ba075a7e7fde8e2873de87acd25ee830a6175d6518506c28a25946d39cc764cce57224621669614f5c378ffab48baca628889b8facac7a111444c357a9527c1542aef87cbfa6925a7fc38734eee17177bb92b62b147ef25f85d04d798c5bb97504c3fb9ffcd33ff2aedaeca445b67b2931db1f657246f0db139e2bcc7d5bb676d0ac0ad8d173f48f2cb54dfa4bc3de4f793030bf64d6127ec9bb29de4cc7d876c44c49a9acb2cb3f4e7e08e39fe9289993bed438aafdc6bc3d8eb62fddc82685e30e3da52030180cfb217165e0e30b624c358f4620e3be55ee9af43fae2f7ee0cd326bf64deb2eb1e32ee9a5e2c5c9a0964572471b296c6695edf9d1c4d3b3ab409e2a444c3d62248b025d13a69903904e81772fba8b917d0ec1731db2617909aa9d8d92a00c30b26c3523f5277f78d03c32bd4c643ca033d777f2e35dcdddce1e7af082f49f751752fe6857ee0addb31e713734c2a2f051881224fda6f805caf8bdfa7b9dcd5f17ac16a2f968905d62a2569fb0c8bac97949aa497bcb2d7242e888ff5d73a537054b4c2e4eff247252539339f5c5b15917aaf2511df69cdfd5c8ef45893451e281dbfbdf2692c7b9934c249db85dfbebabcd6ff96c4e5cb551cdef25c0e60bcfbc24bde2b816bf6fdcdef9fefe58dc15ed9ef26c9da73e1977f58adb6223d2450e228e18bcc2408b236e7dedf9635f0f436ff6fda9056fd193f28fbad1fd63cb7264b22e217ee0ab15722e4706e0a9367611585d61a8fc60e6bfff33f9a18e435d43b7490216d8fb2bdcbfd5aec95f1828945304ceb7670ba126114929ca8e58ceab30521b249ae221be50e5b131d1e154b62d75a291e1586a91a50b6332a1daff803dddaf69187b7cb514ba4c2e8db1f775a77abe36c7de5ef24b43de02693bc282329188c2cd5debe63c0a8a8929bb9eb84f2e15028c9d0192ff0e4269eb9eb94f86b17dfcb4f8a096a776d02e51bc2587a42d7bef52180f146519a6f0f622d490a8f30b57c466540b9457db3917afdfbb284c510f2fee5813d504e4d7c2734ae8c9585d3928a4bbef822247a9586a66f1f903dea129eb89a7889752f3617e48bded482fc2dba0823eb847de5d64a27c3c867542ce5cc51145aa7c20b6ee7ae0a11185eeeec3f7708e2ebd99863b6bb17f8585792ae2393105f0bff3543ab7de45cb8bc95c21776e27ae1851372ddfb1b78dff111371563457aebe175bde49ac459322c9e855f28b0333e0b45289d15d9ef821f0a6496ea2857c3553d7041c33bb04e48ebf586818feda99bb9b89de459324da0000 (by decide +kernel),
   replayCase 11 6233 0x1951647db35986efe6aa24810e9b7be9adb1804999cfb424a048d76c4c29d3f2bd2d362430becc64854b55de279711962d3ed8eb08a10e1946efb7d601de8b4fac7e3af1519eeb2369fd71b636c76c485a5ab3a0696b63b63eb846d38b65d32d2d947871aac6accff13b7b85ac1beb0eeceb0f1517e2cdd4150a92c6a5a8559648d4b50ac3ee74e394882aa84954153d4e7e07e3981f21116b622f9743d65ed950416c150d395f94119478ebbc5390b03f1071c359f9aa4fdef1658d8af01f80f9787494f178022c721ab0f964f6dc66d607524b94922a5e19b027a318bdf03a9cf91c61c6b493dd1cd4829c9e67ad2c39ac6360dabea4aab1026b0564858e66bc0f0647ae5af5cac59947c3fc38975ceaf9665c1196529d483f799a5dcebdef3082fba2461127882fec0f28660a92a4bfa59b2fec0c272213ce4708703dafaabfbdefedfda766b340d21362c984a1b381e8eba0e39c3814e0ef7c0e4cfe4b9e7359b09eeb47ae5af5cac37dbdcc846a59b25d6baeb5d1357f8223c9e562cd92e9a358a44535ab9b0c81af99ac24101779031c4b2f797286b5732e906c63047432c2d5f6146a2c72f7d0460d857e56b0b512c2c862586c52d40233047f021dc46ca26fee38b8e3d2f57db12060c9d3b25408757049539754a42d51409ff30b6f5c06809694f8b23f7cc50b5a7ec3eda88e0db1090e22ca1835992febfa45305489846f40ad188a9628cf4b8e4694e82d2fb1f7ce7448c7aca0a4bca091b8c85402725e6e6a592f3725c121125dbc5aae2d49eeb2d01ed9308a4f2950068cc45a90830a895a7ec345aa497bc88dcc11fe5740d25259a3d70b0c887212d4e8c882d6c7b6bb16924209d251da74e92bac847863bf98754567141231f5c251e208471e7aee693a2f3fc859eb8fb6a3f0b8f1043866d48bfe6fa06f7e8f43a07d716c56b4e8d532556171ee21cecd45782813894ea248cacee17a5ad3889b3b85f65d1e39cf52eed4617634d88a312818e0f3b3aa88f246c3adae92d36430aecbdd81d1d18f2db02e298e064a9f0ba89628626b63763084d7dca62d8daf24b3b7ac59c8f2ece5a3727e6036603300000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c106v128 : Both (106,128) :=
  ⟨replayCase 6 944 0x7a06099bb0c56edd81facd82abe6c13785d06b20c2855f098dcaedca36fa11755c8fcc7885550aa8dc8d708b240a6f5f32dee405088fb422e672dccd3e3261cda15dbe6dc538a76acdb56dca12a239bfa01be139bdc8b38fd3116adf4c613ce2632c8e135d7296b5222e7dbec346837259bcdede9bcc0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c106v132 : Both (106,132) :=
  ⟨replayCase 7 180 0x1e4ff0ff87da87bb8951deb3198eeee11760ce44c19cac0000 (by decide +kernel),
   replayCase 7 288 0x1e4ff0fb5f639bc412ba23f105ec336c76f753c3e66c13bd0ca7f9bac29a3cdfd76c73aac0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c106v134 : Both (106,134) :=
  ⟨replayCase 9 327 0xf1023d57ba621e31cbcb0441fba6576a195ce62148e296bd57edf3241c01642578ad6fed41bc46fec60000 (by decide +kernel),
   replayCase 1 13 0x3c400000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c106v164 : Both (106,164) :=
  ⟨replayCase 7 1308 0xb8da87a13aacf11fd0897fa4d86495caa9106bd83b7413f441fd83eb3378c5e27f40055c28768ac83f44b1baff5718e3a5e1d8e6a71314eeb9d78842882f154651aa4a8b36e490363546a990e573783b3b0d0ff461985d0178901e5f225378f40547f768320e492129c72c7d8c10b0b4bc52bc5520de3885e2a91cb08bbd876ac7869c9bd872f5b0ec3a4c4874c4dea20efe80f18f4074c397affaba8e759b5962f14b00000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c106v166 : Both (106,166) :=
  ⟨replayCase 9 529 0x2dc1fd57eccbae774ff07da1e9f88dcb5f8245d31b0ad5216bfb551af4c35eab1a44d856e9590729356ae5e311f4c755ec28eeb8d219a656fb0b75dca9f04c46e7b5c0000 (by decide +kernel),
   replayCase 9 1011 0xb71d57ecc8ad2996eb83a7c634062e9f40dc48d5b9fb0b75d01417c3e63e8648f159019e81af97944481b614c36a81f948c0d020ddda1b7adbb736b4ed47f89eeedf43be19869bd0d4356633ce0435f4236965369a0530087a0524907f542a1b1cd0c648164123df67a4253bdac34136f890fd3696a91a944b1ef98a4fd360000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c107v127 : Both (107,127) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 3621 0xc26625e8e34bd7d9fb15ef8755ba3d6430c8f13237aaf57350fba3c689f1beaceeca62ac869d62226263324eeafa913e20e8b364de7da596a190e4b9ac7c3560f3ef8cd4d7c1acc3f78df8ebf6364def14b9495492e64d98c531d2441d49525f862c2972879c0763086168cbd52e92c50c5fc5326e571f459ad1d8a74749746c21ab25958e4b90215df639695f0cc049a31059623761052599666aa52c241f66bd55dcd8fb392596312be44ea12be5b29a0c3045989aeae4584368588521df6f0cb6dcf648e16586b56fb4077a890414ae8c9ed66adb1634ffff47b16118d9fcd5e90d5be9a790f983f5a0abbdacd3499ba0792d6aec944f737515464bbe3a0055d9352aca6a2ee256b5d3c9426cd1331e5750c4404cf0c76c53aff8d14d4c9a96554c75fa60dda1ed8e3a638dcdc6f492aaa8c58593f68b3ff4612924e9219f7c38eac2f081b8eb39a7d02ae3aa1d465d53e20b31bedc41c3485eadaad9f1efb7beb73cd2d31c40b7ec6e20fa6984ef4df8fd99614d37a6fb635226818d7ab27d837c38e9d6c2157b3c6aa4f27e4f1c44625eb1a9c41b3ffc4956396b880da9752eca77c25a629127f3bb875be03c9966386af4fbea5a321aa79c6152c549d99c078b060000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c107v131 : Both (107,131) :=
  ⟨replayCase 9 890 0x7933c44a26a971e97c160c6bde7c8905de09d5d53754d5dd8f7c437e2241550b82c122a6a27184da8f02000eb911d705d8c0b54f6c55f1dbc9a777ab9ee6c605cc8be26afa1607570a6ec26d8ad932a96a9574b54e24a82bca66eccdaab5505515dc7dd87550ae0a76ec573e7c4fdc00000 (by decide +kernel),
   replayCase 8 817 0x3c45e4c65052e6a7df0c10e89c05306f76f763ab72ebdf02d825b458b1d3276d129fee45b5eab425af27769380a7050b63d4553cc1488eab4e9d703fe4c8ceb822b3570eaa9aa98149ae0a80ceafb763cf8a62eaaed1635c59e7cf22fd732b108a4eaad229cf20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c107v133 : Both (107,133) :=
  ⟨replayCase 10 1429 0x3f52474a64c075731f02f5ff0603d87d7fb2caa8c26e8aba4449e9c553fc23e07b9ff0294847ebf77155f815d1fb78d88ebdf5e974eda7f4470fd2c360c7ae06fe575ab6a5317e35513deb8ea38911b6b58e1fbdf90238d7afe44917f04f4beb5ebfb9200abe97742e998e93f7c0fafca61f7e558eaf0e9cf4bb8b69e974f4e276d2e6e23f1dde3076611c4778fd2f22a7c2d1d6b54d3e164e7f917260185e369163ae160118ae31bd8bbc2a475956f1e55b680000 (by decide +kernel),
   replayCase 9 3514 0x7ea4609651bd9450baa9f35201d2b3561b4f07ba6a456b3fd014b29580755ba1a6626abd1d53c703cf14afdcf1d6f6fad09d7fc0f93bb3aa5131d623f7175f9ab39996daad384aacc070aaa9258438d0be70b291d25653ce0557920b8df08152a24ac278432290c0cc13a449da0f1dcb573a5acab3b50fdf7e05c2112610c75b5057422b59a9fb18958e78c8aa7ec6a92917aea9916fcca7e9788a45e60ac32272475752dd5da925ae6a037d530bb28351ae10279c308130ef0298238ea3acf194319645f4bec392ca7c9a6ff3c96bd2fb7bf69dbaf1dc49b3ee91165af4bf02d4f2d3fbf0996a38caaa5a9b7512148ad57fb8dbd94f4bef12a9610703a1eab371010d4b2a9081933882abc7522cb544b09cb58f72d60bc8ba3a3afcdd96b76b1f50fe03c17e03b913fef72a46f65266d56a4952553adfd2faae3afc2476a63892bd2f4b2922d2c4de22d603d492d7355cf4c15fc094c204e05c7a352d4c75110f26f8ef0efda7b0f1d7e440f4bf02d0140645041b4ffe6ecb5f739266856a5f4bac0f4bac2af94f716d56e2acfe178efed35355dcfd873475916d4e9cd2b4ae168ebd2eab81c7497742b04afce1048097da7c689e350240000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c107v163 : Both (107,163) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 3261 0x190146b2d6c9d5b6264e6a507350f7ee6cfa67e5dcafdb2cae80d2ec91ddfdec4ec3fda962bd69c6db03c6de0a583c283386399c7356b2caf7ab594d43964614bf8715bec46adcac3c4cdeabd69a9b8d1a372ad55ed06c0f7d07448cbb10b38ad72b725866850a128df6183548dea1c4edeb91b7ed9298726b535a5b21b7d63c6fd902a9c6e30ff0e5b0e6569e2b94b92cb3b1569e13d32b4b0a6b4a5e89a8692526a96be0aaaeb9bccebea4c39ddafe7779b92ea296aaefbcb68b0860858b2cd5d3c1665d297a3620b5572596aa2eb2fb502c71bf41ac3eed0d618fbf1db9da29fe7b9ff8eb086b2596e377abe78d311e3ae1960b85fc1157d589a1f69df89ad679ad394e03f9d2654f0bab575f76e376e56187e1d566aefbe83bf1b11562cb0ef4f0c972bdebc597aef483f6ef7c2e4257a87e7a4fbec0efc37f8907e7aad2f502f50d31dc81ed0e996b95d04c198f4ceec0f2ba680eebbce580514dff6edc74c7b457c3b62dba079f7992665af5f41ba9585b130edf8d3efc0d6c4cadeb1b660e873f8727fc398e409b313f90edd50d836dbe93bddcd40000 (by decide +kernel)⟩

theorem group22 : Group batch22 := by
  unfold batch22
  apply consGroup c105v171
  apply consGroup c106v128
  apply consGroup c106v132
  apply consGroup c106v134
  apply consGroup c106v164
  apply consGroup c106v166
  apply consGroup c107v127
  apply consGroup c107v131
  apply consGroup c107v133
  apply consGroup c107v163
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c107v165 : Both (107,165) :=
  ⟨replayCase 7 417 0x3b9aaff14fcca9ff5bf46e23feb69a1af36f3ce287a3537572c6bc68c6bcb30ebe228c1a75fb4f114604feb7939834aa9344d4b9e0000 (by decide +kernel),
   replayCase 8 675 0xee6a64e371fedd51bc91056e0b75ba0da0a80e94b69dd5e3769e8d1f1ba006e26712b2c2ad3861d5841b34034659c4bd8b67b21c6fd7fb0c42b2a77bd9f81d5640dc5057580f9a9980ba15067c45877b165c4a82a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v112 : Both (108,112) :=
  ⟨replayCase 9 1723 0x32d8f18a7a9ea79815ec0898b0d1d505b5c29858621a6022c79d8020571460419aae586b2182fd068eb98f22c01543137305505dac2de750b7c117943c16f475d1e9f6f7462cf5fdd7c0d81ae8dd7c816b7ae8914e768b42092236563f9fe07d3ea2aa21e14b5b0d57d0b84e9a281bdd108372e67ec0985613d9404c202aa224258898201e3c61a2d49a6c4ccb22ed7cb0c640629e92040228a97ffe530c83890320c83068fc3e33a20b1f3d81dc27b29a054c0b6b435c5bd576b0650b082162316237bc57caa4c4c8348d7eb2ec10de75962845707a7c40000 (by decide +kernel),
   replayCase 11 6909 0x161814d2587320059ccd48d5852676d034bbdc3b30ce92f5a97da130ab9624164bfafff186756cd88055fd9e1daca4bf7573532dc3472aa3343138926c538ce8efb9408cc28dd19862d051c00d1d206217dd1d9022d8fa4cb8314a916135ce2189b4da336621f5fdd1ced9da26acf0302666428fbdf5cfbd34d45914eb9d340d73d7d1b5aed340bae0b2fc5686b9e9fc61b0aed511475dd2ea55707e75acbdc2af5d7e5f2cc08d66850ca795ab207a031974fe1c6e8daba8d598772fb5d88947f620d456a020029b9730cc340987a5c376e011f07a8c9d470e11bf0a07438108fa61eb60f0a63caa458f039c030e216e34bb7b82accf7cacbe3c206cbfcf6d3190640ced6877774383d92dc78f28e04ae0c0c85b5104178b9de86fc633701ef9effce0afb1c5a1b4214041902e8a0404ca014c39f3dee1aa0b2ff0a281b8d4751dc8fc8ff77b25573b51d30c3f7882cd0b42a856425543c810fc7d642c87bd37c15a1428f628a5e54140251c64ccd64511ce128cc39da6147d828e32bf571aec47c1ea3c641a92610f5187a8c21987a291d248e9ffd7e8ee392dafb41ecfb511455c817e5f64674922f75292535a4d65e38bf2c954dac64baccb88bb854705f7eeadc70bef375adc64ca3b58a6b3ae371f1e18687c7710b41b7bd914886dc19c28ea786c00d5743561a14520c1ba7dbe209058c440c406620f00bc5a6fde0a53cdc1470c86bc4633737be7b5cc72533e54dfe1c0057b054f2142d28c63ba7a91103548a85f5aa60f5ac8188241631174fc526d538ef616eba9d7b03319b841a1e8145a751cc330ee4a1e7f635412c42937275400ac589e7ff70f5b077c3a8f547f22609620754751b3e44bc48e30d51ee1fe448883d7448b6d0c5bee18b49b56c54faa212463850330d42f6d4ac66f5192689a4d0ed429aa2d7236baf16a8dddb5c08bb7c28ab5cc29173bc8f7d8aabb2053d34b34f64051be37d8ae9f6fc572bcafb74146f937675db72ed5b36237b12f96212a0c5fa2b0a018400f78c586f16cdd686c4be40dabdbac42c6b13301163c400d3b0055c5085263c0cc364f91e9e056480ba1c4cf52cb188ba7ebb64250d64cf5f08914858ebac798ee138f02c4c35f4c2df1e4d81adfe7b89b1e0eae6003e2bfeb8f3ab8730dd10319b98b6d747d6bfc95efeb5e9f075f482872c66ac498ed8dc7da5f94a9e08a92ec015abba20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v114 : Both (108,114) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 561 0x16c563508dcf0c42a37c798848600026c783a171589438b366cb94f7042de83cf50183c14e1f943280807a983f0800f2a8a149872a26e6b2e0c5612439b566884fd620b220c420000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v120 : Both (108,120) :=
  ⟨replayCase 9 2328 0x18f14f53e2800f00b497c248f61eba875d4683036b8c309d60a03cec109d198c760867720de04df387b4d0da51c31b4191b29eb20c101d9ead854c92fa56d049341f8f09a105036843e64dca134dcab2c81ffbdad6410172b65aadbbbaf618250413a276c85ef012648206b805d6d82f00a1c89eb2555080bb004dcae278605e3d57df8601353bf23f5735e64266be2be2bab753dde86375c3b950c7b54b72a18b4bac335f852e2cf42084de4e02883489d46cf26c8108a81468ae9a5546978a1e84df2e15515d2fb56a11fe810030295621a75a7017805b29cb0ae6bb2794f1876b142f5b6b089cefea533dacb95dac066b96227b4a099d489ed61e4532fd83c6160e3e560986f6ac0da080036e432d860f00a1b9b61a986d5d09db469f04a85ed5d860000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v126 : Both (108,126) :=
  ⟨replayCase 6 77 0x31e492705cac2308dd680000 (by decide +kernel),
   replayCase 8 139 0xc783089092649404b571248640f5aebb5840000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v128 : Both (108,128) :=
  ⟨replayCase 9 873 0x31e0b07723fcbf00066d7fabbd79990e00bdb00cdb90bd97c8f5cead99156daf68666415cdad3e5fb1c79feb2dfafc7aafd428efd1229847bc01cd87a00aa29c24646596b4bf2fe5f550ed672c0f50e59cdb0c4b6d39c55064257237864061acb1b42630dc0546f01dca1ab68460000 (by decide +kernel),
   replayCase 8 640 0x35b5130c630fe4bd7c23ec73da3789930280459531d90106ae286b1d99bdc3638199bdc26c767a36b94b6a447af4ff7551384a68591bb71be9aa27e108a5485dae53def6bb4d295d38666c53af94a58c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v130 : Both (108,130) :=
  ⟨replayCase 8 307 0xe2bf252fec1b6adc3e316e46edd03d6f253089f81572ec2f6b3617b598f07f0a7be5cb959631e0000 (by decide +kernel),
   replayCase 6 258 0x792b8ac7dae12c163774c8dd7c0bdae35646e2ba04e89b207b05147d8216e63c20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v132 : Both (108,132) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v136 : Both (108,136) :=
  ⟨replayCase 9 2051 0x30ce0f34c6ec4c8c2d8f18d3de645a99c78185b0c29cd3cd2a425885c76058b5f431b0bb74b63cc365d77101c75b30c2eb8d08803f31000a0182b026041e2bc78c42f25d64763cc783f3251c0cdb72b94b297e4d9f80a9dca4b2d8f31e2dfbd841cda0e43a391cdb72819b6cf43147614383903f1ef8536efcc9e648ef7ebd8a58b2d6876eee0fb1766f6ef617f3206fa8366d482483b37f56c58745277d5b7d766ced9b06cdcc7048df90e32fc7bead3a3b537eacbd39a436669c52d817467e5a51a7307e3da869c9076837243b75e6402870740f99036b4215965876cca35747308dadbf7aed4616c78a66d1056614e43c458f16e6cc78b1798209f77e5fc780000 (by decide +kernel),
   replayCase 8 1015 0x582ca83391884a39b0765f933cadb3077b17eadb2f43797fcad51b257b823bde8ce1436dd738fe4ecbdc41b836b4a7334360c8a4ef62a20a7192a9b410176597c6565c343036603475ad55464271afd9540de26028a3ee18c825bc4105fb466e635db18c021100ac66e363c2876e98ac835930c8838f31e5fbc781008ac46e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v144 : Both (108,144) :=
  ⟨replayCase 3 20 0x11a0cc0000 (by decide +kernel),
   replayCase 2 26 0xf1e4680000 (by decide +kernel)⟩

theorem group23 : Group batch23 := by
  unfold batch23
  apply consGroup c107v165
  apply consGroup c108v112
  apply consGroup c108v114
  apply consGroup c108v120
  apply consGroup c108v126
  apply consGroup c108v128
  apply consGroup c108v130
  apply consGroup c108v132
  apply consGroup c108v136
  apply consGroup c108v144
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v152 : Both (108,152) :=
  ⟨replayCase 9 1225 0xc35894e14392d8e2159858ff5af36156a0b2fac23f32e480aa1b427281e820ac15b932d6e3cbfe5608c22b2083d6eba0a14f3ce0ad743cac10a3b6c33e2f473b21d047e0678e05fb966ee40feaffa82f2e058fed5dd1dffe40fb94eec0bd992f3b5ade08f77d93c78b0878f032f648901cac572ab0a3f9c8709acf5431e56b8f0eb425ff5b1071e5d172559823015165ae85d00b188ab1904a0000 (by decide +kernel),
   replayCase 10 824 0xb1e20850c802f9373ab2cfe8817c9a2ba1aad1bbe8cbd64ce143e2c79291903ce143f743de09f35133c08f40c6326c302f1f72c513448fb02d6bbdde7a063ef614a860626f83117c81175ecc6051086cb18f06c6a41b0c1fd7c763c09a1f09e62b013ee83053ca0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v162 : Both (108,162) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c108v164 : Both (108,164) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c109v125 : Both (109,125) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1891 0x60b0a5a8a7a81af326c6de48163fce77110d0d7924d7989300a01268a0e7e3f83931ff40bfa0ba0bbb6b58529a593d2b0ac104e02caeb740c9b95fa06c20089caaa25caf8cf1ffd638cf1fd4e45125af7a9402cb35d36a104239092c248566ae8ad0c4bc171393ed90766be29d7cffb84dd9aa88f8d642d7c3c3a1bff5d47e7ca3d66a957bc8475f0534dd42b295ed779aab2c9fd15a1966b125fcc9fd33b6993f474d30aa0ef24378d4982727df07ade4b877f3a2b1ff452c43d67564a2c12860b07350a804cb404fcb0943e8952842d12e82a139abdf1d7fd077599fd5d35bc3867a6440ed0135217f7c4480000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c109v129 : Both (109,129) :=
  ⟨replayCase 10 1092 0x1e49f12a6d8cc29c50e9d226bb8401add09554743eefe7d74fc6e75f5c6efd9cfbf05773aa873da9cd2e15b25b8f7210696e9059857653d94d2e46c93112abbbfb04eb7949a8dd6c159c748b8b48a30891452fe30e05e25edbba26ea9aaeb62958a9c2d4ab5d6f8bacc7bb0c862f415e1e6df206b7b616e5d27ba2f6300375b61dc5bccacdb8753c3a0000 (by decide +kernel),
   replayCase 9 1543 0xf24f8940cef252898b8c4598b95e6d4d4233f62aae968d5e8c75c3a877309a3fb39ef6565addafdd2768f9e6c59ea1936dde017a6a8465c5742b6ae0ef4d7ffdd9f7b34a81afa69643de3ef5f01d9bfcc69c489dbab059a49967d5bb28c50d8699fb159b06244e7bb91b29f817e6363ee79b539b7ec5e20f12b2c3a0f9aa87302bed590ba4934ac1b14b0d1e9585d7fb06e3c5eda4802d5d0d4fd726ebff767bb35f47ab3562ac4dbdda5319e8da8b43686c4deecc20e8b4246935b60aa89a7c960000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c109v131 : Both (109,131) :=
  ⟨replayCase 8 1671 0xf9b1d53a0f4ce79f7aba2ae45f2d785db2ba67923fe718c4db06af06cf9ef89d6eb4eb3e50775bc2fa64bc1baf5f7e7e0aa7cb5f82baa693a2ce1872b7a6f5ba772d5b7dedcfc2bfa2eb7b7dade832fe3f739bdc8e0df6e6994fd3757e99e0ddb9d9cfe76e8622cc7d06574f1cba6bd51f4a115c89f8561dc6db70af85f4ccf8e987795dd5d2e5ff5374896cd4ebc1be9b9167c759d4a44f87bc729baece706c32bfc31e9bd6f4640484b9aeb12eb7d9f8913c6ca309edce99fc134c914f0bf8e75070f15d0bc589e464f2e29a83d37c080000 (by decide +kernel),
   replayCase 9 2284 0x1f363aa6e912e4e8c24ec8edb2736634e5638e531b7571ce9c38ac3c1bba4eade7c558706d884b49fe8b4b3c12e936c9c5ce44325bf29ffe9ca25553150165a4c753106ea5b9ae270ef4ce09ba45490cd679ae44c4b317df6e3d37a81356f325a73128d2b9caa6ac28a5c4a5f4de25fc7f12956c8487a6fd36dbafd3af7d36c2138e252aae8c38d9c783a1069a7c1b01f4db461555c6c46ecf220fda491326910b905cf193ad7ebd266c11eba74db961c186948979762124fefb75ba4426ecc558270ef644b29db91df018dd53d336bf9dd3c8ab5798f7bbaabae08b73895b16d1275a72f6ce15d5d1474eeb3aba4f16efc725f04fa6ebeb76ea5752aaeae9d91dd948c8186aba13911335cd759d485a53bba9d349e0832d3e0b673044ea0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c109v161 : Both (109,161) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 3802 0x16298810f36a45b40c7250eac7074e0c498c778982625e2f099f6e30415870570c913f4ecb669725c5b2b1961b19d497f8a6625ccc63611bbd553c0db8d95a479364d291d53c4b4015863dcd23acef33faf5b0358c52638bd7e7a09bd203329656f5da31dd458c22a44f4805bb2dd2e3bfcdf958aacd5390d9290b4484aa95c10f2863b154150145b35fae54653f481ed4ae02f2702297fc29c6d588f82d0cc11b6731b8d6437198fa04b2ff40de4e7decda7a98ac96892b26130a1021d62c05bc3cc90a653042c544653be542cafac4c5aab39d44787a3111caf84b2b196228a55566c542780945603f9767260448ce1b5b51b0e13312d4c9b826d4909824b354ae89304ace119b26ad0c5970ab22d312f3250d0dac62d54fe2a2679854c12a10416c79c2470c13654fb4034704da926126e78650ab03656d4f325955992167fd8ddbcdbca01d6eb2a629f5a98ed9a1df4cc662ce5354d45117e992113cac418bd21fa5bcb5db0fd2c8b0577b2d86c3c79a22477b198f1373ee2e3f9f4978331ecd3be6e8c982bae3565b5f42ee4f9ebb2fffd67575fb5d9ffc327f6bff996a6f4d559dfd3f951d4f2d95185df84933f093acaff6b9f5604bc224a3cae1f6c1b56b5d63823cf5821967bf834d4319df7784cf696eab25619f22320000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c109v163 : Both (109,163) :=
  ⟨replayCase 9 1328 0x1b909cf93adc4d6e4e749d7c4bc3c0ed2c37b02ebe58f86ba67879d4867c5eb46e4347575f2c36b3075c89b68bb89c3c0756ce7ec258462b92ad0c945a616e99fb43cb04b316c1b117efddc6e1e96eb4d3fc024270f5a95cabfe679dcb214f9d325b89f002eb7a45668d2ee5c475f803cb05e2f6df9b35f69ad86f86bcb1ee6917f3c1342debe1e8ab36d8ab14d2e41bed0de871c3c6f86af5f0f77ba7c83679b8962af5b9b900000 (by decide +kernel),
   replayCase 9 894 0x6e401eed865e4d58fed3b46797dd59e686ccb38cd9c669e33eedf9632d37a59b623e558aa6dcf38cf11b3c9fa159eedb6754f2d61ab31b1bc3ddf721719f4cb3823cebe75f3adcdb16eab1f51d6a2ff0b6b7e700b240b367308a7db79c708a1f6ded4a7b194d6fc27f00274abadb9c8a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c110v124 : Both (110,124) :=
  ⟨replayCase 8 1024 0x718aec76b149a0830bc0d73cf3d45fa27f5839e7f60f6ff5eb95ca7a4e10e73ebb40c84bc7a1627ee00b5e89618f27546e71a39dec33b173f3b2fa04f4a351aeec5cf8d5740ae4f176ee29587282451ee59e6767f3c61063f9e06faf863ee48eefa8e505c23c945768fcf259485e2d5c6136412b9764a5297eb033b171f3fcde0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c110v128 : Both (110,128) :=
  ⟨replayCase 1 15 0xfd800000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group24 : Group batch24 := by
  unfold batch24
  apply consGroup c108v152
  apply consGroup c108v162
  apply consGroup c108v164
  apply consGroup c109v125
  apply consGroup c109v129
  apply consGroup c109v131
  apply consGroup c109v161
  apply consGroup c109v163
  apply consGroup c110v124
  apply consGroup c110v128
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c110v130 : Both (110,130) :=
  ⟨replayCase 8 1067 0x97913d8eb4fbdbad1b88cb2cd4f59afaa3d81dae55039bfaefefdf600f2ffb00dbafebbeb46a61b7b83bae0febc61d96fe33f6f0ecb7e4887abfb9ddaa1c20073066ec1d87c7901b832fe0d6b658ce306a765b200ce62109bb5b7fbf9df450211bd029047684eb6dec08dc0c18d0860e707b152e9ede7f4f384fad3d83ea8381148fd3c8c300000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c110v160 : Both (110,160) :=
  ⟨replayCase 7 1216 0xe4e09188c8f6adf64573ffae2e7c644b8bbaabcc8b2ed986ab8d25f40861031c4d1bb559794165cfa0ae2acbbfc2c46e3c761309f8d436946ae88ecf6c8b83c7119e86e20c871e730b2e249830b32e0d704d0879e71cd6a36163a50f6035990788706b8191b6983ed2d4a88d8940de4e3b32cdd994546ada22e08fa10d8d0c47e0ce3af67e93083757b0421920788725259d66ebd8e0e3cc0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c110v162 : Both (110,162) :=
  ⟨replayCase 1 14 0x7c640000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c111v123 : Both (111,123) :=
  ⟨replayCase 9 1113 0x1c75572244e80c603c0416e9d28a988ffdef1a5d6280e10384838a01d73df93ebcaf3f28bfc3c61b706849fb7f7592efcbff6e0f3fd3e34098925f260ab4d88f0d532eb66e27044ed8c87d59ca6944a349082729c1394f23f2235f6c990270fc10880c1df9697581ed9eb96a36881f2f905a365b0dd69dd0d1a4490a66820192680b761058f49202bd48aa40000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c111v127 : Both (111,127) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 458 0x7fe7d8f9c5342c6ff1ad8dda2bbacfce2e89df063e716855b84566cebf3f7ce99a089356cebc23eb65bdb85de1c700e5567e716db73ead026e80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c111v129 : Both (111,129) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 3818 0x3848801693152fcc2f2c41245e5a5c5b8e2df17dc86d06ef779eddb0e2bd5f6b9bd30ef8fe23ab101e3b75c39b596a1f34f6e3bbfec43bec47577f2ee20920c369731a88f77a0d2e00a8e3ffd82e0347789bee3bbf1063977be46d7ec44d0337258633f70106dfec0d104ee01fcb5abf7785f6226d106f703067ea51c62dda5f43a1c8d9a56307b0cff829620403aff104f1596d2eab85cbf871ee069c0600bbe7f9d7a0f846211e20be8f792a4afe35702c179031037eaec40f200ee65713c3ac25f75e4995e769eba87b55bc3a690201f7d9797c8224fe4d1820fe634627eb1f1e2313f8a4c8135157e81125bcd042b78da1daf1a63985d774b971c8769ef2352c4256e40e9328c9a4dba3b5545bbee4e36ec8a5e2929a364b2d92532a058d90ac90a5d3848231190a428cff98312c3a811ef1c55e5ad238fa54b51ee650c7c940b291b3406d500e8d8aebba5fcbfa68a783f97d0db069e5b4c153030ee09fcc7724842ca7a37c1a5b325252e443a9333790227b3251b477e36c6dbb23859d7ab7a2e4dc96e458c81f5fcf081126bcad1395301236a57958298b96bf9f9c443958a0a5fe8329bf812c66c5a1ae0353275f88a45bf81183650a22d2fd49cba9341b6f351501f6b4292db4e998a687525b69e1d8da2a37e634b69ff812c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c111v159 : Both (111,159) :=
  ⟨replayCase 10 2625 0x15ea444952f95c4eb0479758817961ffd344c9d6648bdf0e9a71665c9c0d1952e937f91ffbded7a6accfbf17177b1a77eb26f0fb92f61817f7e39cb9e34aa3df9dfa71cc2d49c3effda1cb60aa00d13d40d00ea0d78be5b2e5c3f49c6cbe5ba1f8bb46dc3e616a4d265d191b69073d55d628f226187004da50e49d67bd0b96fa68855de57a885a55e5663ac7d3feee201a72bffd6207690a945b415b3cba6bacba697201e50f136b08005a07fcbf2fe90e575ffbfcef297c25938e9ff3a5f0169025c92682ae2fb7571208d6ccf4d5d591b1ef2bbac3d82ba69c9052fc1050c1113c5f1c7c70469008293a0a8ee9a4515c30f0aeac11d6d039081d5cf2212eeb4babd5c15f649a3af4d54bfec9fec9b66b833a48dc84ebbdf3bbc9b5eababfbf391227011a7967ca529f94b9a5075c88bcfe473cecd51409e573c0d3e3323980a20c7aba0e7cafc5a0000 (by decide +kernel),
   replayCase 10 2103 0x57a911eb16bc884fb131050d23618e446b4ba07fc2609ac1d620144e421d1b7f59ec3e9aae1d6e4bc9d5f713d2f7bdc59904a071e7620b2b14b5e9ab33efc29f505f9e2f111311fd86010bdf97c0e71cc2d4a410278795dedefe9a6973013c6c1344f6fc09ea6b91230b73013c46c49e679692755f9e38bc95002368c248e1f16f7ec1ef4599abe36b327df0d0596c99729f4c53c5993cee616b1b14a1c417253ef6755758a3861c0044ad592717b22666b2974593ac7a6bddc0940e3e5ca1407882cfd89c0c197f68df6465916f175948c27dc3d667a699a5d9e9a8d9947b0f0c01926e1b3655af2252e81ff09826b06186b8630c002fb132cca603fba2264847db28607971f60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c111v161 : Both (111,161) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1704 0x1dd6654aacda4b2b68d27cfd81799500e8d3108b6b29b5641bf32d92c6bf6cba712e33d1dc973fd2d55d4f8cea1a9ff892c4b6ce2aaaaf8a1b1b8a1c6b2d1cebc4ac11a68eb41da701d959d1c2a60aae1d55f25b6bce66d9c9a706bc9b114cc14aba8dd49f3ffc40de3155678556219ef203c291053123ea46dffb7c67239a4862ab780ae48c21921e4a4914b76f875082486187930ebfc495de95742d9a8c71cdc822c69b77d9659bab758866d87719f27da660c4faa989ff8bfce1ccb156d9f9c393c8c48ea92e06359b71fdf0be1fc4946f4bc8e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v114 : Both (112,114) :=
  ⟨replayCase 10 11511 0xc56d5c05099e61854c908cc9218e614282cd741422c34379c39d833094730fcbe1ca61a2951d365ab729843cf1dffcd7ea8570c6c9e7bb664e764227c301a3fe1177ec9e7b2168243d780086c4b12201b70cc25cec525159edb9749d141b0ca3fef10eb0305df1f3be6ff77c5084c220d5330abba14d8661403ea80869c4349ab8981fbbb097f9303fc1745f14caffbb819ae9bc25627bbf857d67c0426eef5233792808c6bcd351fe010840aea7a673251b568e3fae2617e5323e86f97fa1a48a29f8ef1e89fa6c63a3694a29bd5aef6e1a8861b663087461a61c52199f0904cdfcef33c35ec10cc216fea8314287ccaac37a8d57488220bc4802b5401c8e04a204aa86e90293d420828d220350ef8df2df457b6d30c40dc600a1323a6acaef4268448933f6db426846f3225b2686c9e7e0aa84c89440341bfaf108807cd020e76ccb20481aff4c2151b6a8cb4e04a8770502a592c0861248a1af6316d2ba0e09702316d3b3824ff8a08836c95dc97ef06d98e7fe8dbaa4e891e76ced0704afd4f30cc3746d5e702676244d76f962f6f53e65d7fea76d6ae61f03e28f6ceee72b5dbc25d4f166bbb57c815ec7b137f82f3bc6232676996eae0a87ba24976b7303be42ccbce1f398405d3b9c15d0840e6c70805d3a00b3386842e1871863b6a106529849cdf6cca4290694cb9d8a94cb702dc7fbaa00d31db6c4378aedef86f976da65b7167626421cf366faa18d15429c0cbc52869cc256d6f4621aa2d5de8ffdde21a3ed5e8899429048826fd6fec5b66df9e26f41d6d9b6aa2d9db329261cec426bec80de67e43d7642fc128441d2133dd5db2c82fde58b676cca46f9a44528bb6c16e30cae815d780642415e78426740b3d4f45f9cf48ccf2bf46b7f5e4cf84b66e61c2484c2da6795eac0cc21b6733f4078f36638d62199fa00b514c3b361c94d42c18d165f2ea5604663c0cbb9dd04942af8c623c51d5f8a170f90fc0c1f036283375d7df0107053972c4825607102fec008d84e2c5c79a7d80160d09c1435f32c46b8965dac5218faa0dab6ff0fc4def0ff0d27c743e9f0e1b0b76024a946e2c1d21c6a3b006bb973d945e16ef71e3ceb972441c8c236ee575c7d46e0301213f5ffefd5ec45eac3370b0bb01ed4427bb8422f30c1b452f789a844c2e172d77c3e1f61472d7777f61ac15011faef95dbee5af886c84c36ae1a517872f95f29872543f56355d76fb96d57987a7e0e456410362fdd11f74ff52f4367cdf527ae73e17e73ec106842aaffd85e86bc40e8672bae25699a944bdf25d5d21542ae5490555d52aea51abf435442040147e0ba19c86210b0e461cf90d42c2dc330fbb57984752b8d38e214de206f208ff19cf9ea8f76c5c10bf1720d79848de68fba0325b90922027ce6e70dafd7dd46f173d7cddcc350a986144bd132698857f54d9b86a1530f4339a21c86f44c30aa1264e79cdbf5efd0b30cc3b3730e02df098766d7bc5f8ef4fc39f42f5f4c3d7d0bfa21b3c6f92f0d7d7bc150d54b7830ab9a99c07c814a263881777aeb01c922014418a45802e4e29a94aaa8be2912fbe2557f7eaeae65a3aa22cdde8ffd8683ff9717a05eddc2fa17017ebfb32f2f5ce65254a4c01eb9f7ee295d4905ed139763dcc4ea153a4e93fd8703c528752b9438f314f3039a053ee1d54c0d78697a08ae5bcc28676fa37ebd8ba6e2370721bd9bc7cddcb9ee7397b3be61002e493c813d721b97b4dd0d496ef987a949fe3c403721003987ff52b921547f21e0085de0c2b37203cf649bbe85df5d1980af476b3b6ddb6e43a966192e6e1a18c5792c70d2fa4175f9e2e1d05de5be7b645a09cb75e20f5cb772bb96e5a06fa3732ef685b1d4b7cb90c80518ed47519182b17ca1a731711803dbf7eb9624b0714d8857b6e6435375c0622086bd92c28dd65da96e0dd16ea5db500523750a56edc3a234407ec6097b59c23556cd0623a71aa9f61aa5a71ab560c17140ccea1a235e6113926376f8ddcc6b8c1cb017208cd73637720000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v120 : Both (112,120) :=
  ⟨replayCase 10 1825 0x184423426995fe09d8f6c86746d65883b59a134c283f3ba5a7b646b6c443801200a3584802b35597e699e9408d0cecd904ef72aaa05d08ebfc2ec8aad865e0828f7cbfff1db4eff77fb4236c5404ab88810c553d0200862acba0ab102b6b2dbba5b5890cb51a5d46527bf4beb2fbffddfb23efd1fdfe9015cbf8ab42571994bbe44549322bf83cdda12e57e0fec9d8b2cc8a8f3297734930a2a6765c25db75023597c5341669dddea32e755d7eca68a5f7c362d65d70ae4d0300561004dad1cffd67acf4f69eccb00e860cf41443e01ed42330e5ef00a20f0fd96d66a7bc0bd3565a7ab580000 (by decide +kernel),
   replayCase 10 2826 0x185a921a7408c71f5821d2416a8cc28a832d2e16a3a056cf816ad661e3bc248a947337882395c234966146515929caa45181d24c2c8b5b016511c0f35b56065468145158b40ba0f4ba16556bb6a697ca7148e6cd2e8165c6b40b2c8cb2e2cd6812a34ba33624d6079d90473b0e81c3c545648b2e3037b1597b3f58b025c7b046b5db61aac975e2cb241ccd7b686c74867bc312e36695c67667f2950c395d999d9559ebca5385261bdbd83d6c198f4bcd8a86bd2ee65285ad7615566976b94d153ab14a073b2981cbfadd9a326c0d44d546521a94762062f00d46a32502cb0c4ce36257642c3238fbcfecb0c29aee81b0d451161640b432411cd49e224929ac740b440b13f66ca891ec589e810c7c14e6a6b883e86d4c52a3e7f411932bfd83df05921ccf338f4b9100c9e3488a6530c2c6a23aed057ce1cd442e8c669f4e860b29325486cb656ea4c7e115744059642b576a0d158740acf641fbcc1fdfc30a8b2c0000 (by decide +kernel)⟩

theorem group25 : Group batch25 := by
  unfold batch25
  apply consGroup c110v130
  apply consGroup c110v160
  apply consGroup c110v162
  apply consGroup c111v123
  apply consGroup c111v127
  apply consGroup c111v129
  apply consGroup c111v159
  apply consGroup c111v161
  apply consGroup c112v114
  apply consGroup c112v120
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v122 : Both (112,122) :=
  ⟨replayCase 7 1392 0xe46d7c0220dca0d96b2c209906ed5c1b9ff80b644c60dff305e71f4ce87bbd5680e50ebc0d9d99d0fdc2ae1e5c4878c55c37423e40a748c15f2c4fcc20805642ebac8306b9584c733f366131723a3fb86cb238efda669186b61519330e6a6ebd09cff070857fa0b02fdd18c7ee8e7f5f9fd791bf707d0419851047dfacbefa8fb2087efdf146131cc21c271f0798fda7f83ae82f1f7d04b898a09851ad54b313b858fe0c6173ff46dda0f0121cfe0000 (by decide +kernel),
   replayCase 10 1471 0x3044b3130a3c0733d9d1f14c6ab0d1e9f4ba7dbc6a3022930e3532cdc400cc333d493f1035674f9261d2402008122c34380d26ef66110f1a8dbcfe0c66c3718f826a2a04362311ad0230c7c8a0de3e8681d9362c36028d57acbfe77595576a028020ad01ce35cd56d1099e93e036e1d98a61861a6cc5b2869b3462618fa6746ce8369910d56f695d58f98c2418f80f69ffbd15fc7dc07f29b16a3f07d65d8da041c5166507461ed47ee8cc3d7809db0106d06cc5880a89e60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v126 : Both (112,126) :=
  ⟨replayCase 9 1414 0x30905e7ea76f697d9b6059052d2f607607cb130e1b6e609a61288a150232e93454020de5f6ddf9e0f6fa153aaaa4e61a930c20f3e1b7f55eda4babe616d29a1524c2df80653424af2abc20348489b6fd5e8746c89466e2371f09fa030c7563cd0eac6986784e1a4012fe44eebe19cc8abf901c067c785dfe912ccb206a6f1a61b1d82b87098423fab80d82a2f30bcd5817d10b8ef661bb07fdb6c15d7bd8b19272348ae4a05fbf7dfb442614326bc4e5de0000 (by decide +kernel),
   replayCase 8 630 0x2c90dbb1abc0fb6d48cb3b357b0d3972a4ca3a38547605e9f30cdc55c2863245b110618b106c58690a04930598ec4306816ec30802c4ea3f3fa2a4c28bcc41b854b30c28f36180b12f7b274ddf2bd80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v128 : Both (112,128) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v136 : Both (112,136) :=
  ⟨replayCase 9 12238 0x142a41d77991e6092972748f6c15546aa2ef7035d079bce8c5c68c5ba8de601839087b5ad791f13f296b99875cf72313bce06ef52f740de60bf6d798deb00ccaa470a3d5adfbce30382cdfd1b687e1f5718fa03a2738ed6e71b01777afb5bb9bd01b9bce0b8e9f5c70bd35b990979936b7a37d015f0ea083f266e668ddcc5384efd41c7071c2fcbff9de6f46c0c3730f602fef7b030dcaf816d2a3697736615c6bfa02619bb6ca1e1fffd3822d16e4e71e8d79cc2acc32fbd41c43c980e217c80930fc29facaf96021a97aaf70157ae13fdca01a16815b40aef22b3fded87ac0057d5f42eef8093f48ca117bf68e651c35bcc18fa2d9b80f31d448bfaaa82af89384e9eaa20f543f97bd36e57f9ca68ffcf2f3dc49334f779b3c3cc0fe5f4c230f215aaefef145ee82f20709af79fd01255e91ccda7f4fccd79e71b900471a4bd67b84e7cbd364510544811fd0703b40f5401faf779afd3fb5521cb0bd10b82a4aea28693378a309e95407091c2619b935f41666f146f3214c489a84737f468e93c695f2e185f97ef37367385e700f9bf114899c63ecc9348e161a817b92341e36877997b42fe85c7cbe1385e13ac07a729fd42ed82c2fe40a7970c2c0bd7d3e3cef3dc89c7325c8dcfbc97a41f590578fa2d77e13462d8b738a2d309cc2bae8bce1730e6b8b25279c5abea28fa2d9021ad2116bce6105a19c338bbefd13fb4c79c4b1681df2942efd40e170ba4c04e1347384e0bdfb9855dad5eb0cc88ae3c36aa305e40e46c63f9deb75f332e88f38737dea4d55d5e1379a39c08a4cabc1c79c266a07386f90d79295dcdce1c124dc441aaed17e91510c555cafb9b9c10b5a8572822ac9f5ccccba8bcccf02234991368ed83a7cd10f5e7539bd5ef1f37e2d79bcd5e5d1c1fcac3a72fde701bcc790bcad68600f31b4c639c3737385fafb82e38c72945a8ca5907f2183f4929e80ced75f91a52cf37fe26bff7ec931bf4730f8fbe0ae8d9c0800737d544a8b50a7f0f737809bcd44746f09c165f42dbf09fc3be80425ff407ebde131a09bce63cf9a4c83c97553fafdf008eaa98e063e2382e24bf7be914dff6bf83a194a9ea79e7cd9007af09f852267f55557ce17eb84f985ac3367b7989e806b7ede75cdd7f23ed6e70803b738e71bb1c2737eef7e47f972d08f98de716417a37ea527d4b14906ed8b018665fd73e80f40701c0c190384c0eb057597c60e89dad1bbc1a33cab31bce70e71e1bce331faffcbfc99d04f3ce1d1be80fc1e6ff21c07d017ef6bf93394b09e71cec3de6987b91861579e706b3cc7149feda6b30cdf7fefde13bf7df1b4f6dd3d47d88e91e131d11ce636bce14f6a31ed2f44a6376b5929fda8f6b79fddbd23d1b6be7e86de70ddee4f51b58750a2338274f709839a3a474c83f4b7f6d27de0d33d23646c7a71c6d9d91dfd42fdfec1f82384d392a0b68b4c82c54f33cfebdd320410f020111e1395e5f929479ab7c9e6ae1999be7270d1a62470e8e1d03f0c70462499b09bbed6ab6ba618b5a3ce668b6a8ed62aadd7995fd1ad551f6e568879cbd696eb8c354070ccc763f29f8a2707186f212e3c332fc2dfc8ed6aefe5d4b0550b8d459c7cb2abcd576e64e1357b250bb5d9f5e77e97cf9a06415fb78bc82bdfbb051c321df49bd1c49ba4b8e3e0c7c37af9a366b6682acd123738047ce03be57cb20ea21c0d50af006a1c277ed7f8057d9b5e7055479af5fbcf9c1785dfa79ab3ae2d9a175d5bd4bdf2b1f1f0571a2bd196befd23bbc855fb7d7d23d5e3e89a2de928b640e92b2713425ad81602a4a63f60bcd48ce5f2679c26d5f285a5e22c699dabdc2b5e5312dca52f78c626d9b987b07a022dce39c09f9eeebfdfe045525115221251298692fc95ca116c3575d479e7179d8011937d17dcddf46b755ecb92f947d0f740634e705e12d261c5540c7d30af0705afd59d25f5911a6e657a342123afaea82d75c725d51d4103b43ae6fddf4470cf15c009865fa8f11c3d60dd7ba8ed47f3bfe64dcc4403a8207604d0b917c3786769a6f27496fa1261d4530f4481784e539be937b1257470f2f6857b430f5819970dbcfbfd0377ae45c6873fdd5798f402f408de68670dccb8f9c3123bf786c5dc3d0f9c484df1ce3c851f47e09a3725e60000 (by decide +kernel),
   replayCase 8 5061 0x5a5c83473334411f2a653d3b4c76295531c847e56750e8d55168d519a26c1c1fafb21df2ab20a4c40a139b5af344ca8f494cb1345aaa8e212d61376235be48c1c84aeb100e61b042d43c5642061351c5aca959bdc3c061ed0c5c41969da049205011f0f348eb32cbc30ea92e3251420d19bb013da9d7b66e46298b1ed6a23ea2640c2594e3eacca30a336148d69d8f8832d3b3f0efdbdc38c2aea18a5c9114cbcd43d82d10ab9925db67100617c6bd4a8a907c84a71af9591426c0b566fdc35e566b36214eb58a424aeaaeabaef875129309212a425ac5309faa66ad373544cf3c02d6f95ae984709519abaa38b5951ef59d7548dfb98603a0ff2170f7f49d655f043c6a1257b5955d573deabd0307fd9f35d225c71fb3efdc7d14c7d2fe53bafc234bd0211cdd200e0e585cc39ce618fac198665afa13e6a4efde8794216abceb5d4a4ac6aed4a5cdfaab52a94efd5b1f5fb4f9a94a46ac82dfb7cd64f6254530ccd27c7cfea7494a6a9f2b06f90eabaa074ed3b25c7da8b3ff40874ff69e3e902897b53a55686bf6ad0ead2f48cc2aca34bc255654a75ef59567575fb8fab30d645ac8a1bf748da8aba6c9b2db6a40c2eaba7469deabd55fc7d2016131af4b951b51c6b14a3a6abea5caf74cbc508f2c3e468a75f96170b403333e6be994b0bb8c37bc2c31b7d2b51bbf21c2cb5f3546fdcaf2b87206732a1aa54a2737d581bdb1c16b59863e99a9122bcbb4eaa1e2b9843cede34187a5d5528978ea4fab4bd7d1f2847bc14780b663cbe382a03a8eaea77c89a92eaebd3fbeadfa163efab4733632d521f2b5c7be4ef1878d4930d573347c3cd2345dfaa5e2f1e970e02886b7b8f1f23d7da6a89a75ef590f80eb3a19184ab575c08f860000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v144 : Both (112,144) :=
  ⟨replayCase 9 874 0x4c292216edf32f56670eace63d77137f31084984fbc7a7c421378f96c0b81567ff9dd67fda2887cef08621eeca75ef7396e3c59c73391fe8169c2a76972f6291376fe77b20d3cee40a5e776edf734496dd37e63e52a39bb789b737ceedd2f3ba42f3badb9adfcefb9bb74b7232c0000 (by decide +kernel),
   replayCase 4 26 0x4c2b0820000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v152 : Both (112,152) :=
  ⟨replayCase 8 4470 0x1cb1474813774fd907ce4dd72a4cd171074226fe588b22b23ced7b6efccc36145d44975a2fcec45d15b292e3b94bbd927f35e3cb593d0df3e7788c8d62f92daa8f98bc63a8f775299b7c9e0baeb3e6237c8c88cf500f1a3b7eb260988a2f592b5c441ab14a6e7230dc5eb79dd25e6698d08d863be8ef43e1877a3be4b71e22a6757e4f59f3fbef3822930f81c8d42230180c968e754a2ecbdfbf468e291b98bc98c7a97294c331918ea560730f6b908bdb2cab984132eaef94b0e494f922d52dca1add0d2338ac64ac82baf8c6ad755b4e3e6b89672adc4487212c4a357a0b16af83e08be70c3777a9e9626151cd4aba8c42318f2357177ddbbde810647e23475f48fec80c8bb922f85084c45bdfd0d4f6ffb08b130b9a089a85aaf1b648f27238ed16176121a4c480bbe68e7c4017eddc0f0a60562e8c0168451af86b9798f7cad54ad08a35f0924e6827cfe87560ec23d0dd0de01b5917d3cc3f57cf0ba4bbbc92251d5cf213bddb747402eb3e57620b243c1762c8463ec946e04096867d932cad0d4cd334215869659ca5ebf8c5283d3cbc6d8c648b8f246fa65377b1214910872f9bc0e60b247432d7296ca76b16b9434b3e3e525fa7c8c2f77d1a4e07170d7488a2cc112456d00b3b5caaf55223624173dae7ccf6ae8ea2e2372462064c62ba551cb34f44711bb7ceee77756ee4c4ed61a7cb1158d2f5ce005a01c8fe47f23aeba5f45228adeb959cc5cc3b648a4f136eebb57e29df441abb556a4e406a4961dac48372b00a4b53d4f3961da0000 (by decide +kernel),
   replayCase 9 2310 0x128bb2045638b94a753800d9606359286994ae8a4951d202cb25376a46084f682517c5dd4b31b320330365124809a8c137594a5986354b578fb27a97777de8cc80c768dec9294b3350f018d24a2e8bd64a8e62e8fe2a95d165227b2754e3b9bb34c81ebfaf1c5d1b844c610d4af55ed5a32011e3576df4a0b2cc2daa52519acd1fd0fd3f74bf07aae2e62db5d26511a54774fc5ccb1e70ea5d12cb14f304e9fa759618f380d2661f87fce1174c2cf52aaca18abcd520a770b1368b669d529d66074f6264681b434edc9452a8d56dcbbfa9b7e29ea176b2488ba614abbb93dae496a8ed46d3446f688ea34a2e646c7b2476847ec98d68193e61537762e9862ed7f6114fb2730f9aa939849d3fbbb24752b5ea5a8c70d693f2256ee3520fb5b57300000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v158 : Both (112,158) :=
  ⟨replayCase 8 1505 0x1c80c37c9492ed263cd452191117ee8f7efe6a6334aca4c21109ecd74ff70bf15f69f708288d160a37cf2c051da660c32bbca3e03ddd8b8a422d20a320bbe41153d7816185112a5199a95e3d0c210a0130b7d35d0d65a9e261b1b5a78790126f4f593011b8c5659a86cb0fea5b27fbbacb4cfbfc3fc9caf17f7468f48f60196c27566297fcc3e8fb27d0c3011527cb1747efd6e96eea56b05856f14c384d6b2636ff1f2e20ac108316add0c56001f9600610620b5830e41e152e05c620000 (by decide +kernel),
   replayCase 9 1828 0x2b01362054cc2ca87104d88ea11f04d0c3602e0707f9144f6670f5e8cd418ba612a987b4bb56bc6d28f1b0d25296e031cc2d4d204c02a1b4d296ba0e18b82b6cc33fd9a611cc3b302cd421cd8d7107154d8b4810e0dbeaa872616afb9fb661ec84384d98870742145aa686a186259ecf6fba2619845f13ff662fbf7dfafbf7ec3ff8a8bfb374fcddbd8666b5374fd65885edb4c6900d5a8c41596d00187189d1ecf68b9a9565a805a6a5b7474bf0184d59f2c5b5374f98297e0e6a5ab2e035b776daa269869ddc9985b84adfb47ff5f984cb2d30eee9bb84b273522f62861c984a187dec0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v160 : Both (112,160) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c112v162 : Both (112,162) :=
  ⟨replayCase 10 1663 0x59c88049351aa9b75f29ff3c828a7c8aa555ace5d22b702216cad54af375e7549df652aa79235559eeda8116c1bce85bd0a2db9dd0efd2fa7adbe70b6f08c29851b22aeb3987f830394f59bf394ea50f16c62254131b8ada63e69511b588cc30851ff528b3e79068d073e22ffa97c1a0bdf7bc40ce8ab856a57ff7b03666cf2e2a9714f3ce130b061421b5de842864bcef510924b4619448c865d49472676b9617618722375299b622ed6184ed6ca0f4672765f720bfe3f8ca1a0b020998f1384185ccd91330a2e1089761cb0ed73b940000 (by decide +kernel),
   replayCase 8 1931 0x594d24104960e090b6a1a70a8e8671dc96c3032423767466520b70b379afd12e8fafea16e16c4a8c2da97d376f6b3ca78491187206bb669d9b274b98c8d90556aa14bb78b6721fc9aa866ce60a880cb23ebe92c08f2c0b7c03b93d6c1e58d855382a97672821c9ee3fe7aaac641172b13cb48797d10f5f4d8115d88a44d9e485f28b0510f51d97df0987a7f8aaec597f2fff7bfd0bb214ba979c526cf2f210510cc3d7c88b669414d891989c877e811a8eed8dbd90987a7e6042f6712087493157781109c8d9a6ae329a6cd4330c69b352fa6d23370c58daa4f7c8476a02fb105eedeae7d898d1813380306b98c1854b8000000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c113v121 : Both (113,121) :=
  ⟨replayCase 8 1597 0x1d6244d71c1677c0768cabc1619ad962f7d7bbb933ef52a9919095a82f11aea295215d35afc0a86b5bc8859ac2d56c1a3d74b4d1eba27468dd349fd71982cddda9daa6038833a16cdc8bef3a347537a45d37f71eef0dc84186154fee1b1912616b55f5159bb9180f5ab05b37f755aac2dc9cc1559f483f99759a7919f8aa64c8b66ed510054c8c3a4adef3d6b127aeb5ac49631095535656e912abb9cb9509f5b07da580df892032b1a00aa2972108cdb0d2f79b0b316aaf487569506c542555d56abcaa1c0695180000 (by decide +kernel),
   replayCase 8 3132 0xcb161e55026dac9028c2d3098e722ac348a859501eaee16e1550e2a8a30bb854c38dc2e554fbdb9e2c458b499425cb201f7b7c15c72b0cfb8cb0c306efb71c94851ce54852483ca0a39cb1fc160a359271c7c9150b2a0582d4b392dbac803315e99cb7e2245b7e0198a72cc54bf7e07f5acc43affb1098e53d583a5e86006860b6b07a1de494a77a6ca5789e3fe87e87b558fd8e4af1f960a59160b80d341d13f1fe4cdfdf1f931ee792f910a375c7e873248b1241ba330cf465aa431feace395868743e4fe8ae39e6522dd19424283d190142e157d0918684e8c42f4864f0021b04558fd09a56ac2b193e2ae8ac06f2c21a3e2a856c1101c6fd037a6130a5a93e8ce3fc7f96327ee17465e907465e9c7fb8580e24b55d15a3de5123086f2a70139c79438e7c780da819524f994947c9b98f56595280f2f47a3bf68150a07bf84251dbfaaa05934812bc93fa077096754f7f0bb9f36b001e979b28e2a4af7e0aa9559c906db1906215024ad8fa72c7e8171f979280db1f96929581b7eaa850ce58fe92549e0ac7e0000 (by decide +kernel)⟩

theorem group26 : Group batch26 := by
  unfold batch26
  apply consGroup c112v122
  apply consGroup c112v126
  apply consGroup c112v128
  apply consGroup c112v136
  apply consGroup c112v144
  apply consGroup c112v152
  apply consGroup c112v158
  apply consGroup c112v160
  apply consGroup c112v162
  apply consGroup c113v121
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c113v125 : Both (113,125) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c113v127 : Both (113,127) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 8 1873 0x1840a612c7c709d1fa34093b5da971d00c6b0f46b6bf01b04065a4a1e80100c358c6d24b25a240248b9a96928027bc941dd90d82b78f1c40561ddfb0d35b46d86117f04960d61b62a70680ac908250c0409e924a4a2ac3999aa425a1f2d1618558600a436ead76619c6abb7ee5bf26f89e5148d573ef4d84db56ed0ee05b84eae4bc85bc37d80209f5655810f6d5c155d245437594d269c953e21c28e27c4caaaaa04bf17a17e0501a7e91ae13d4607bad7e03330e7ca9f81f0b76f706c0b81f81fbabc75a92a7bf0b68daac762277e2a73ec4d261de84f7ecdec6de2ef6a775a7ca9eeff82a5b42fc5880000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c113v157 : Both (113,157) :=
  ⟨replayCase 8 2739 0x2ac430d21cca92473895cdf0c5543e586269262e4798269f11bababae90ef77a2a571a2e08c098318865a42cc3cddcdd7b9218f4108378385e7e90b2587972448a96ed33c6e45e3c7d9194de1b978b71f190b16e8872adbb74c49b0527735f00f2af35b4539dad1c453eda69587857232d72129672307406b595aaab9138a0ebcecea96f06b5fb1f30f3b5c89f50bc7b1912f98a259b7c6e3105a87ec735c843da9dd3b47f2beb5f95eaa56439175aef0e60264fde1522516efd28a18748504e67616ede60ce5931d1a672e01e5590f279086a99355a0c7067c0fa0af89858d8c8636550c6db199547de07c5a213f955146ae53cc6ad3f98ef8ce338de41d54aaa85c8a2deb2764cb37414c58db1ee55b17720de626149092703e2151c5a24d5d6b273a3a7d6ae998f3191c19823a2aa484ab861575bed2b484f9230d1691627b4566dd1d28bc58e97cd56c9230cab955a2aa3aab38b00000 (by decide +kernel),
   replayCase 8 2198 0x2c111edb20743ddffb1f96048a0ca645365fbe6cb5f509dc62836c2580b01215523f22f0717c35b2eca37159a14bcc886684503fd428d9e43d422b3c23fe7452a8f50cdd9f196df6390f6082538dc5a93527d33ded4db5e5d1e64c5df825f817781b4d3db94e4a1a589c6f9de3d88c457e3f5c6c771208720c5c419a4a33e62e653e4511e391459c997b937ef914d23369283170dc1c39047ea1e8cf91511b2c67ca03ec725a86d11b7b50c5a88331cd1ea13a74ee794c4bf1a9182268baa2f74cc4669d6c989ef9c916e86f031884c21b2c1586c969df50eab6021aebd435d3053c8c079e4ea40bf63a47b8e91618e75cc434bc58956fbd8462aeae9ee7243658255c7d675d21964c1498215b98812948cc880000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c113v159 : Both (113,159) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 799 0xffc1013615caaacf7faa5d10615e4874e37628b919554adbf361884bc6d982150321b849c7998cacdc474dc5ff017463709952746df62f0f303318e74c724e334e3cfd5398f305e66e87ea9f1ffe98292b44297675a6dea98e20ac7fae11b51622a6d1fc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v120 : Both (114,120) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 1792 0xb28d715e2beafc565a76d59e4a06354873a207cceda0a4282dc17097af0d3a4d8850c8697b8314cd437dc6a798479d6d6652d1344844d7159e5d020fc7adafcd3fe8fa0641e82011ed5300b7245489e0f70a80e82b92a1c0b6a02140a1c57deb3a92a2a494059738ffc7bfb6cea3b158e74d036a0b119007d57fe8f6d4b171096a3595b5faf4b3a5b53da9845cadab378d097d0cd514b6c4d95a2902074cb6afdfb355ab5121c356a0c64870d5a83194db16a2273cbdc20d618aee89b963faf630d624de534bd8af15ff1cec33101fb8a6e03dc4411f88710cbc50435ac76c400000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v124 : Both (114,124) :=
  ⟨replayCase 8 670 0x7cf8d7159c1d021bebf399ce715fce7b0a7b7b3feccf9cd86ff39b510eec78601527ddffd752f5e1f3380c1331ebc5dc8f15b99e977b1f7c97fc584c2cbae0588e563752b9c562fb5774cfca7ba61d61f6afb7c20000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v126 : Both (114,126) :=
  ⟨replayCase 10 3487 0xf6680524aaf3fb575fa57fb542699fd98704377e4932b09db08bb79d571cd876318b8d249c45638b07299c75df704842a2543044156c86ccebdaae02255c1249fb78db37a236c0c82b45129971a79e671abfc839ae6f7998cae0d14939042aebfb8fc745b6138090c848714c933398e842bf6f60d2493565c6e42ca72babb922926677071be0270a7bec724db6924cf1e6b0ec000bf47164b7c4923927825f0621adb142543b66f82496afbec666dac0cfc0d598bc73470490413189a78ca62838124c9209241b61e1641b367c666020108e49924e9dcee5d3820d3551873b51cdc3092425b8ebd927121249106fafdbdb221dd33811fdca548a3c3fdf0972871006e50fd507681f5de6bc25b6debbb95b6db221149333a184b25c105ac54b0c533a82cd7ea771fd0764ce4f0f4ffe0ecf741505bb6eb7d6c21ec99d3410810ba949610f0c10e96ec23839da49d3c83f5251409b155b377c924c906274049dd1b9b36464925839ad2f53e285541803c53bdf3bcb613b560613e2f54960e6b0cb2192439ae59d172ce916f2c85e1a4554091ec3d5cc3c0b8d2c8404e26e8dfb55c2868ffc9b1011f8efbaa1d60de58d082085bd860000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v128 : Both (114,128) :=
  ⟨replayCase 8 1118 0x30d4733c5d7d433399de7821656d0b0e4a307901e30b778e1608c8aa80030ae53e5eea7c43d6dd6d2bf5381c36b20143c0fcb5d4f64470f1e3c5630c7e353009847a1ebc54296272ab2e83c307d3e90e6843c33ceb4fcf9887a4375736ea18b154e18863b763dd58d412de342aa3c18aec1f38faf241df5725565d001ae0ec621c56d5aacb85dee42272b84c0000 (by decide +kernel),
   replayCase 7 689 0x1619e000a9cb1c18dee2cca6024631e002b8ac1c1c7a810dc56a5f0f1e550b8c81551e03c5f8c511e1c414e772a8ab560618df159f8acfdf5c571ba11bf0d70762b9b8767fb6c1c5719438ef1f900c162c3c64c0184840000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v136 : Both (114,136) :=
  ⟨replayCase 8 1804 0xc148b8715a8b9f8ac6be2b5d76bf61e2b55722e7af761724ca43b6b710c9d311d0f753c3d8adacee16b1312a05b421844d2c30cbc6f1f18c43133668a75f1869cad5f91eee0e94198e5f15b57fd4affa62a56aa5607b9089ce2b3f9a57c5679c3cda41c7d7ed7c567f35b5512de8bf6bb90ae21073a082b846939517262bebc859940c3451a676a399323e847531d806f8fff4cc638c7130a4c4957697af1243394c5f98aeaef29c3dc31e2b6aaaf92664e475f36d1d90882528ecdaa20a89ce747f89aad8ad3de8df5714794e723105338ed0f4c24538ce6fdb929afd908533c080000 (by decide +kernel),
   replayCase 9 1661 0xac18413c37ed23e2910d61b07bdbdbf4262b4f69af947dfb84f719bd3c57edf276a23e62bfc87ec033038a4cc19414658856245270f331c3bb637dc6ad793181b8262bc56170c1833524724977eee0f0e183644c1cd37ed6a073862b135d50215e258576da8d84be8d6afb16c508478838ada9af11ec218ac2c1961a429456162b6ac57e86f405632c76213f109f8649e79bb6d6e0e21484660cb62b20df616b1a9037ed2191db3a19f77ef794dba24c56119e33cfc573a3036077eda982c0921b1ab18bf78acdaa044634390c125740000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v144 : Both (114,144) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group27 : Group batch27 := by
  unfold batch27
  apply consGroup c113v125
  apply consGroup c113v127
  apply consGroup c113v157
  apply consGroup c113v159
  apply consGroup c114v120
  apply consGroup c114v124
  apply consGroup c114v126
  apply consGroup c114v128
  apply consGroup c114v136
  apply consGroup c114v144
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v152 : Both (114,152) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v156 : Both (114,156) :=
  ⟨replayCase 7 487 0x4b15b8f5e2e386807f3a9f343bcf7b1dd94e6c82379b8f73df23a82cca7504e4f58c3aa4b19944e0ecda2e583cff079479f7248b091fc2a52e81c15b7c0000 (by decide +kernel),
   replayCase 8 316 0x962b71ebc1e813fc5b374347379b9ec5ceccce9373bc0781ecc95bbda816eb0165823d026e4064c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v158 : Both (114,158) :=
  ⟨replayCase 3 39 0xfd098afd800000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c114v162 : Both (114,162) :=
  ⟨replayCase 8 1418 0x62b5c4a04367440c44a20edda6c856d54c5587edae5ecdaa1dbeb08c540de8f87104edaf9454b996d4e72a082b9ca901065140141581e47817f2722802815906a309232f5185404662e0ef4791c4410407bc2e313d50ff55c3fdfffda55ebe3f3e1d4e54b838e764f5fc60ef47a8173b767db80ae2e612a95410855329df2f5191450f20401093d51338a01f34cbcff54085d8ff04fd07763e4acc2e2a3a8c4ff99c40c44754b8014c32a8bf8c078f33a9c0000 (by decide +kernel),
   replayCase 10 1728 0x18ac01394b8514d9fd67e51504a06ce894f71d3ea7b37c5f8a03518b1cfaa0943320aa14f7efbb66c38fa7fddb7c80a1df9becffe4e5d85df5f7ed0acd0ddf3a18b0e6f81759cd9eee01feed2d6f0e14e26b33cbb26a9c4001b03fd455870ff76ffcd10beed07c5daccfa8ca2c41433342e203885963893758aa78309b35b14115477609ea88ca51e23dd18a69c008fbb7cacf77ba976ce3e5e51efc38250f97bd47ba857e950d8a410e5827056021597be54e730b2a28f739f7319759fa8e1fe1c409e0c66d06d3119d9a2290ffa8ecbf688a4a72ec768800000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c115v119 : Both (115,119) :=
  ⟨replayCase 8 4267 0x41500b98b9a1635cd2a7478a479f53230296581d10f335a71b1066247badc2d2a5a6b1569b6e093851e598a75a6a7d61436cf852a9846da62d14358d94837398a28032efcc70060c2330e0a2289804288f01f37b86961316091833c1314c59667e262e1eaf4892682902035a4b2498b6e3a6d896262152172e478c29f5872449ac31adf6e06b142c4c458c15ae7c6c1be29df4533ec82ac9a784e09c79c104a672c59012341884db956b960ab0582785af534615054c32ab4fe3713cca41b12a5c3d4d7379bc4f396625934529c0cb75420115662547ab8304863737ad7b4bcb5d9211f20dd0292b060ef80ee1bd4f711c26afd1e3c162c14df2ab0320f11301bd193796a62c9af0ae4422cf33cb88f4a218070192889c1a05022f0b48f23947b0ce9b3f23ebd17e4b61618d84ddfe8ca7d69953ec925687e3a9f66d8f230555563c29a5380e8b613b7f4f8c061fbd7831fd3cdce8334ff5b3273cf8f07736da598db9592626691fb7bf225b9f24c604289692c3a024b89e4b368b51619ce3463b0cb48f0231743cc454e62e9b89785b672cd0385b05c45b3e9ed0d1fb0c5587440f21ac92329343b460d8f95182805e41b402b4063bd4bf3bf20d1906e94c5d73add406987f04101de4b052f9dd5e94cf51e99de93be8ae94a29ed0ab9c3a7c0fe1679d9ad7a4d3c46ae4ff3774a67ac9febe834455142adcda2b158baa605d4ec9267fc9926ce16e6d079ba5d7857312f065cbb240000 (by decide +kernel),
   replayCase 10 18571 0x1b2817341331e8f253eb241b0307961fb048528405068f85250199b46ea6a29288ced0fafb897435eca8ba1d6e8b779c40f867a2de6f30a45edc625a296e9bd0c0f37741eaf976f56cfa4ef95169af94455e2dd16efd80d1b95e6b0e73224c728c452d6def9bbb400e7a15542a00bf5f4fdf5f273f6decd65ac6917f4ccb5008515d0fa3d412d8972b76e3a1c9a3da54f452c78b12854d432c1018408760dc4ba1adc9eb60b5b5e1256a3280c4b9e5fdbebc83c93b83fadb643f05ec5d15452d6fc49429258e9770871bc256a02150ad5740300efbe1022dc6eb0270e296259627060b83c9a88454b6b18631d0b3c8162e92572b071cf6e28004458ba220697b44841aaa2747932ce110b2afd7c0aaa22c3d552a84e44bd15ce86653659cd19b90af38fe98133c35a3d2e1822484a32d3ee6a64b49071c901c0b81c8a296fd3ef7e689ca54d3923fde5491e20aa198bb89cbfdb80e3902a4540a5b4264cedc4da12774413f5bfb49df6244e08f73e0b08b5be2d7ba2d080b44d7a20aa5600c2149204427210bfec1e45c71c9b895f6409f4e16da53eed52cd3c09497241580f0d71442b1cf0d0346f37f2734f87a4aee8e6ee37b34146dfa187b641a37cacdc8df2b121481f6fe8a6f19347b11bc51143bf87103dde4c3b56500ef242b9a39468ab7f304c0ef619a027de0965fccca90aef4ce85d255da8f54855cdbf49a844d6dca90952df86bba2926a2d1fa0c3d177a1aca2c5f467c7d2d3090b69afa241112c9898e5a2e9211697608cb76586254b9b23909259398c25afa13c6f9613e514f934a7c19804258b9d7aabeb6840c4ddc4e33dc18497497121102ca8a73b657394a81929d00c71b42ecb9ca5392c338e2e770c894f82f98b86603c32e8ce222e11a839e0e167b01ea173173c1c50e73e7ace4e262e7c4f30219c8aa0b9442cfc167b851d192c1a48f7c299f54c88a1d692e71e20b5fbcb2220080f12328b2cabbf02ce729b8bf3f059ea66ac85391cad23494faf764320cf0a81e57d1aaafb79607ef1015675f7e0b0b8ede6beab394827c830157352b564d60c66a33ad38e4fcb3d0b896c5a9b1e785c041ad3ebe80ceafb04e584540066d9fa3da33b71d1fb4bb4aa4066dc2de10675a32cd227eb3d6600b57daa75db2cb9496fc1cd5f6cd24f06ace3969f125a429692a442d3a52e4a128a05d9067c8a5e48df5cfbbea1780996994836819e3966d2059b4023ae73348a9014d42ce5c8b492a735e0be5b13415a269692e734169910796f1c2a9b43c05a4b62bb70a6ab43341769a5d835ce514e9442e7333971497623b7199999d9003b03707536578f3849ae682d4198f31fc17cde5655d4da98e4e764fe5d96145331d9a6bcdc59359970058376e05d05446276685df8defe4e51c5f26973b93b7bf63cb443465efb4c9a8ace5d289db4b68e9d9d835b451a708e7cb9cc97bdfde9fe1bde9e39db84fbdfc73b29b7123f1ce2243bdeaf1bf7a55d8ef5277dfed6ec5d45f4d74a52558a68265faa6729664d973988bc7d8e9f72605ae0fa480c50a248a1ae4ab66fcb4514829f1f965a2f19a02cf649819585c52a7d7dcf856278b9bcf942d28280d2560e629659fafb2d2129ccb49f1250accfbde2f384dbf5f7c9796a595b906fca2c52219ab1cd24543579544ca8583736922ace2c14e924120ce48a160a52cd82acb32ccb21f0c17c18ad0a1ae5966b9a4603da0e342ff56b0902cc19b8b60cd58418549494d59ce3026a6e839e676c46cfde5c689fbe93e7a7bfbe93cd19438d3df4f72096616e3ad0145aac171ceafe38d19f4d3ee795b27db4e514ec571f7de545a7ea9e345584d3f61f1a265553e4be8591e59a4b8d0cb53ece3941926fc3283094e588926bb218ebc8b8e3e86c2162510cf7408c20c02f89f146c8334821940e613490a7490691d3d944f6d55252d5fd78a920d5e12d5b3095278af8f7db3a927c9a1f7dc49e0932b2a573d0750c9a0c9f2cd3b489d8e3b24cc26bc52be9e3a0e78e3e999af2d33bc95e4d509afb4aa69d1109a426677d4245aa1626edf861efa992edc77b563d039f3960edf85b2c2d50ec820ef67527347c76831ef341906b14b8eff37ad3a4ecb68bfffb30fbdf8e83c25a992cb93a5434fce4fb5ba0f8d1867582696fc31ad1f750ac8188c166b60149ee1f28ab062ec8161408cf54510c2948824a2100aee7d774f900fea025aa02d3643d13ba34ed00061fc5568b63a0f43d3f858f270e53e4799ec712e7da7f9e82de3b9a18e360cc04950cc927eca59cb1bb1db8edc66224dc1ce6566742e73d0fe6a69ac596099cd978526ce8f9b992bbd90470077ec2499d160e6f37905c4c12a38f8dfc84d49627d352a7d34461c10a69494cd0c970b62c83324d1ecc4a42e68cae6e3ef9c9196892a119ed8e68ef79401ce7315319667e746996754662f8d78f94e0ca859a6180529e45f3517449512b3489708b2d1da062c0b2ac0293daea84d498293ce74999b9b08b52b26b4d4fa69c2ada6a68548fdb88363031a14033a1827bbcf69847e25214d2a66a8568fedc4cca07c873064e3d9340ca051945436c5294040e6036aa2a3a254e8b340e7e969e10331838c8ad69f8196523f642c9b5d0d1ac6b06a765a949936ea2a65212cf8cded6ac13773153d3707ed806f7c2a8885434b1c8697a74aaca452ccbaacba4b55d6553e38afa590602af89c15594c13c4b32ca1c50810a0ab3195767a74e95dba3ea9232ccbe4950a4e283eb0c1eefd3a9951260fd2e83494b07c013b6dc7175d947f8392db236db4bcb30029a7821f03d3b71d53815eeaca9cf81e9fcf3a5cc4aeebbaf4d3c919a8665d111ad69587089d5dd7733a67ca4ad775859d22b98e5d459a4f43a00610fafa8fa298c72e34614ac019638de75da2f80fe26719bf3506c4c72568cb0e25460f2f43d07db563e1bd0f2a6390f7ef612c55b4efb7793e11f3ab147e8f25a8658c23b5c5438a993ade457c1c043791066742d1f2d68cfe5f47f1bed1779f43d005d0fa32d4030ee16ab25a77c60ef43613e35b97ad1ecce8fb7ec6112ec84c15fed358440da82a1b212a79d78d589d2c4a20bcdf8e59f529fb4d4c4790ac252b83846988fa5f43b81e4baff817537843ceac77a78950b2a71fe2ca4f4e77ded3182cb05d952b128eb12f45958e2f2b128974631f2a20c06db33a3e9d9c274c7395d968138e206c998e0b200e5829d58f685c69dcdda75903b3826cf98ea61868750b2d5b666b5796f1d0a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c115v123 : Both (115,123) :=
  ⟨replayCase 9 864 0x1f3cfeac744ecdbaefb76bfe44cfae37071ed21c4ebdaad6f66ff77175997b33adece10abd9c57f1b5d6196cda69d9b635ba966c8ae94d6f8fb5bab6abd613fd9c4f7068bfd58a27c19663265d9e4db1743b63f9b2ea76df2fe7bfefe5c6c3a2a876dd8dc1b73edc4d5b60aa00000 (by decide +kernel),
   replayCase 9 1600 0x1f3cfeac67f1b607b7dbddf816f76fe7e05d912588e1d3fa18cbaf09ef50639f176cb611f5c7bd77e09db52e39efe72d2d0197125b5791a01684adcbbb205b2b619743b4b0f08a78455630b3a6fde86dfc6c3dfce64e38fc0acdf62d4fe84561b6f77b706d9d3f5632c283e37daeee8fc35ddad9055055c13bb4e10efc3851057f8feda5fdec22807e8a3adf6c834eed639227abc6ea158f41001db83b21618360f763ccbe52cfbc6e449c38f1e26c5b0edbdb9f6e27bb5b20e8d14582b3a0db66221c83a300eed300000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c115v125 : Both (115,125) :=
  ⟨replayCase 7 1024 0xe08a9a8b1d359732ea8374f9be76f6919851c805f27f05a4aaae88461ade30fc468bd6f7c3e6fb97ed2a6b894938fcc1f307cc0206dc53505ffc1d163d6ec6b752da3a917c14a10c1f905d06e9adef83a91818404605f3a9b0d9967909fb9e29b34f5964592d798bf11f7aba0323ba59aed23a7693da4c2eb827c9b6225ae7aa0000 (by decide +kernel),
   replayCase 8 1204 0xe00c1181512f33c43aac955b0965c7d914e04e196074299bddbe246ac0db494679b557593005781fa44dab150aae9b8040741f2ff1bba20b34bf1c0ff3011d77bb78b9e9d77f097f3edc05280604c3f561ac68c0def5171c2bc3823e6b58d6a1f2381312dcf07ca49196cb93f0c5015b8666b1f2f2c623657fff62af678a9ea322b51703ab8467861e4da4aa29d2847560c879048c4ea0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c115v155 : Both (115,155) :=
  ⟨replayCase 8 2867 0x6caced3aceb4ac4aa5afd0b9822575b7644ea643cd83b7646330626e0c6248c1fbd2ebb28ea85cd61e6aa6a7c673aba389b705a6b0c0455cb156ace55bd001b118b961872c515453c9351f9e0b7e2a9aba4dc2b736dcac39628a598a55840838465de3cfa4d15b14fc7ebb54a8c4f1acb0f2b5eb51835d6039e0d80e5d5d7a32b45e076bee6b1aac6e01736cc30e2767526f7b85d375574e4e282237cad560c8e11c16aac9411cac3847213e16495844797346d4e6aae959c6e6e95a56e5bab8ecad34c573df056e6e4eb96e9f49ceabedc4eb314fbc1b97367f2e59a9d77a6e6baf762da389d78c89e5eb9b9737a5d2d574a38e1fd8061062cd209ab3b2eadcd9f5cace1d705e448958de955c3a679fccb3ee95b9aebf19aa3260b55c532b533ce77d3472b3b7d1f89961d3243ce70e329aae3f28b970ea4548349ab0e5ba8e574e9b554e0c6151b14d297357a89655c38de974f05f12ba31c4b7369bdd8723569bb55973c700000 (by decide +kernel),
   replayCase 9 3162 0x181a532b7a14f271f50ba9092d2d6a092d0c8b40b173e7bb04caf302d6a0e8a08cbaa1cd135a72d116aa59ce115ff07659e626260ab206cd01bebd971cb5c70349c73438ef12ce3fb9b2e0fbdb2d60bc9d98ae68f2ce5877b0b0fbd9dec96d966fead878753ad42b0938e0750fdd181b13f31dec51842a7ac33cd43cd0ced42433a5b80e9d5b0b33c6ee0692c45926ff6c71ac179bb8d667a9d2661a6ed5bc34c308c96b1fb96ceab6369888e4ddd69f88e193d69d25e1a30f8d2391d3aacb4eaa93bdeabab661bacd69669dad68b5784a010a9c8945acf7b6e127559d5393ed869e2bfd06ce373ee132e2e3fdb0da1d616d4ac4c15c2bd1f9e6de5467a1316635abb7559019e9b823125acb56a93e792c692bb4cb578931b3cc2c97f2923197276d27d9062a68a083596aa6a6f61ad039f77a793adce25b9b051a99311e82424c76b78a20b54ea95bd876e563e28de9e4ef295b9c5955dc21efe71be95e851b2ade5568065db85b8de25555648b5d4b77bd3c7cc53af025cbe3edeede96675c48492d843f73abcf443dee0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c115v157 : Both (115,157) :=
  ⟨replayCase 8 1542 0x7c880c8f972754f123a58db3745f2e4eb913ca65e57c7a997c779ca75c47b8a54ae6a1970a3ed2dbed6edbf11e57bd7cafebdc7b8bf5bf26f2ba7e324f1197d7b91e8b9d71b65ce43527dc47b8b735e5b8a5bd72fae9efb65b82e2fc3505c5e57e5be86723da64f95da3a73a154e9bd0f6e539d6dcf2af2bfcde9e3de0c7471e53b393b660d9f4fa6fe2a6c58a1cba28e1c5b9794eed14e9be9bfe9a9d9cf8a8bd3772fa6dd3e25b38e9d379713b38e9ebdc13db7e9b74f894b0cba7c4bc4b628a0000 (by decide +kernel),
   replayCase 8 1014 0x7c88c83a0f7bb61f5eb7bb2272fba5b0deef0b6dcf47df8749e0c37ee3d746cb38ad1ab859c14061d755d366d18719953c8fb1dbdce86c32b1b3c99b2436a06d95c22d123c2dd02e98f546cb3250549d18e1b3c8dff7f6d2b37fc7caf0336584e9b08e1b3736de5cd6c34be086ed8195c3c9ae98f78965a7450cdd048772400000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c116v118 : Both (116,118) :=
  ⟨replayCase 10 5623 0x6e7e311042772c884a3fd009d6b702fdc87440b87296b8fda3524f217308bdd99732f29671165272113b3665edf7294ed6db328770236c621417568c0dac10a200f1e78068e0e1b9c3d27f531d9a505ff8485ac38e5c9df7d13c02445cb90e655fc038a54c0a4ccba078f17278d33e17c693d40e206be34e3c0809f4c671403e93079d26ec0ad738a04c80be98ce2d3c69f537df59f04baed57e3cfcbf3d6130fdf4bcf420fa4cc7f9cd2e3c4975b8f103b034bdfefc8d79ae1126055e5ec68f35c8bc4d8c2c0d31ee8f379fad9795e197ce43d70d2c15fb82bbe1f2ae6bc484548f101fdf390bce987e575ec1554f13dfa700f133e5781579ba5b02d93e1778ec0af02789cf8c687dc778d8c05c003e732d54469feccf1ed9e345e779097397eea38c689b668dbf332e7456450ff60c57fa762bfc8626f60f9d332ff5489b1a6343f13e657c6714963f0fb5c27c802dad3d6c0ab7b0702ac779cf149f8152e59f39b960f39e6b4bc2bf480896bba73de0bad75dd9ad8e0bb0285f4ef51508ac364d1763b0c50d93b5d6b82706c76f623bd8f50821c0f234570e18253082c582c58289ad98441f1325bae761bc366789acb4566582d4da46eb850b8f01afad9d265f18f4e06d0eeb8520c1f48879182e42b39bae1998281d607c648c254c36b057767abd6396d6cb6f61eecfa610003fb96d28302ac8b9fb2ee02df7d2cecfba0f44c038c83065ba12235dd9d0883b3c1c63f02e345f4c7e5ffbe90b436b57fbebf8481759c91ce1b58f4318975c3bfa5f4417ea6a3fee541799b38fdf4bbbeebef51aa0261320b35ae53d73dc8971a58d17084fc0ab96001165ef57d152821faf04b4032f2e13ed9876b560b9880cb93b81b6fc2784cfc0b84f2f304f34f9a46b84496483f02871a78c724731a403c2b7292241143dab1395c8a1572117949637519fe0e5ea468d620b26d2f738ec60766d7b1c1f71ec02215213d12ecc360000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group28 : Group batch28 := by
  unfold batch28
  apply consGroup c114v152
  apply consGroup c114v156
  apply consGroup c114v158
  apply consGroup c114v162
  apply consGroup c115v119
  apply consGroup c115v123
  apply consGroup c115v125
  apply consGroup c115v155
  apply consGroup c115v157
  apply consGroup c116v118
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c116v122 : Both (116,122) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 279 0xe4cf1aa43471380faba81082b247de078513096fc63ad0cd3c6a70527b35f94e37355c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c116v124 : Both (116,124) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c116v154 : Both (116,154) :=
  ⟨replayCase 8 3627 0x415629f815619a542f21a845ca4298b48395c8e4c18b1809f900f0ac3f0eb07ae1cc8ac8c3e0957561c78dbb76a35d8c807e0d04e21e70365234404555959dbe2ef99dcb61aec536acc54db1a629b56b8d3408ed8beec295e2e57819cd04a90d52e88a6d61065ea0d4ba904a1e82e17722a3dcb56b515b3cd8e69eaf175a83f3c007ce9fecc3aaa106addf2625542e70725e59b2da853a8974dcae522698cd74893e0137cf34136c4c36335979a1e357b1cf34472e721c626e226147b1b4c11360c04dc983b5e6e84d30a15cb95ca04f1653fa63160d1312373bcdf8d2d608821e801f09e65568ebfee4f160ddd53258d37feffb560c172c19ab95e3b5846c871195e12954ac53cc3919484c68e618c37ca5cdc758eb4a3d8004deb088ae8e7256e9cf973dc88da1dc8989113b5e98b9c0c5354ad83f7230b5378c478c4415838c7c6aad076c3b8adb4162d5ea218aa56d74b87ef80fc7db13c3f24664721739940ae0dcc9995873c639a478373888d37cde25ee85d709cf6dd50a8f9af37782e58e598df14b92996effb90b957940108814f9a5683e3076ff860e367fcf5243b7007778c18dc7995b70f867a3f32e81af309f7b3f68f0fb14d8cf7fcf9fecd4465ee5061f00000 (by decide +kernel),
   replayCase 8 806 0x373c39023715d08ec45cd2529221173c1ae84465f7a3c110f929658ec6167e4460415b4b96298ee52383be3b57a5ca406a5299c4d82b786dab8ecdaa056763b608670f70d65eaf1ac904b1de488ec4d73508fcd3efd7b9e62b52548c6e8ffe866a9ab541480000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c116v156 : Both (116,156) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c117v119 : Both (117,119) :=
  ⟨replayCase 11 57006 0x30e0d02251f22843a26330c1de121cccf585a971947882fbdc6b76ee76c2e678a12a2895d0b71841d9ed3c27ab590891c6e36f3ddd13f201b3cff999dcff3c04810d4c82780e01ff2c9f4dc65b8db947bd71f69e04e0ee90f560403507710ea6e79e50cf5b8d4dff0aa6f3ff9b0738694e3d7abfda8d4c5b929e0d5ff6969b6ba26648814a692cf53ce896a2091224d187b67834c914035b724c5a449aaaa72256c09db0a48756e18d75eeebbb087fe2656adbbbb8c7d6d667f56ab04a0f175ffbeea0e8291b3810194ab6555f09fe3e9ddd56ad7c588f8d5f802a454eada07781f3414849e047f03cbb4156c0f33c0e827f351a8403f399fcba9e7c54c6308fe526f471fe67cc9bab529ef5a780ad33081e1c19c3dcab218a4783b756b6080693bab669c806355b5cc67bc3f7ce1afec5f6fd4b56cb321eaeae5dba9ec14a3311abdae0c2258521b5ae6ea6aef360f972b948ea7c6935ad8c211d54e1ed1874b3a9ebc8ceeb466ed83bb9de3ae49219007c874664e786ac9de3f4b32536301d2366bd1565923b35a5871a7859dc3d7bd116bc7568eb903b60696ac771a086af095224010010490d2af05b88955b08af3249aad20ac1d9e044a6d9e3e18a94ec1d71a0263ea5d9e003f979ed785f679234b7cd63af45ffe207fc189276cc8ffae7912a568ffab755d70276f8cb7874899acb392b5837dadc190ce4aee5ff21777f21af617a6a773642d7bf3b35999fe630ebd76e6c8cf0abb9a834668cca6d66f257c7e8076e6cc18d336604c08edae6b9d57f3502eb57319bb76d66f8cc147e8deb195c177f847517fbd24299daeac13b7076c8d5bd09a07cd3326f0eb0e4bcd74dffc9ffafbb92181dd4dec36bd8f0e252cd360a9335829bba401bfe64e4b8ce641247b46ffc849a11248092a0a94832f015363f33f71b96886adaba48a2adc95b69f0885199886a0ab6adb4e95dd2774a88242ea325822ad20e75372774ad370406c91070219c90a82ad4ba35dc6a08242d89a3a7c86e0f46d1a57c4eef8dbfbc249dfced0da451ce32a5e3013f7a9026d61780ca13588064a08c6125e67278e09ac010b0e2dd9993b2fc12b6d630148037f4a9042c12094195fc3d60d54d6160ca81950062d7f5fa58028220d4d5a585c2cbab5fda9fa56bfd63aba14928ac665cd7b4c197b846e254c1db96aa59954055633fbc55821f2bab0428233be0eeb597286a901954a40d05924a57af3590b94ec2d18acec0b0830408152d82fd280af957588150be552d4a47c834605aaa60eb02882a80b339b4396c1089433b480950b9d439ac222682b08aadd4b465bee9ff3b68fedc6d60d13cda60ca9fcfca657ea30153b8c9bb83044eeed1e74ce0d957cef87c0db4d52e6dd217c2a54f5656d0431859ae8a2c6621fd47413554a655aa4a263d05a27c2f578233cf16d1519401e08fe909fbd722ca9f85aad469f77bfab15e29b5f0bc9518ebafeacac67774f0ffbd6dcc369f85e33e2c8c4b2a13a46da35554e6753eb92fbd9f8a12193f41161904ea19de33eb94e1957ae7bc7fc50a00d5b7771369e86534eb69555ef1f78ff9fc661fb30a2ec741fdf197371b3a70041cf1d0402bf934e544fc5e0d3c03f2e2ba0a822e81555082c4291fa79499ec01261e3de2af08d5b3fca8f9c1d417404fe4f1c101a7a67e707c60e26722d04fe02a00bfb58e645401c010d6142aad53f7b5dd95086fafeeee04cb8d4057e99334906f7b18a15633a64bb940fd8f5b5dd307e3aef0bc3f90ee367e083fbc6eec9db72611e1fb313de701e9e9e841e9d6c229356aaa666fad0a5bba64e7ba34746813ce9a34a12f84aaf1048577588a0c58a44137d7377429a60290d2e8ed1279ff4ccf2b3f767ee799c6e3184b4f3b3f21da3b9f23dddd33e13cffa65fb9ff3c10d2b184f52273172bb91c5d21482fdcfe9d0e991671c58e4bfc5254db5cf45308c5b9a9ac532491a8a7cb434a8898aee729d28699915ac15c9022d789e85248444d7915dabc0972c9173117818bcef9f4eb8214a428a469173e913d2c917f805cf73079ff2750fe13a1e7d277d13c993db892241092fa3fd3953458755e0cd0b3ec8ad132dbdf9dddcbbb4a6d5fa1c8965d4e9339dc7a43818c703c4cff79af0b1a2e024d3d60e9eec942ac11c2ce296f99abf76b97b3c117397888b97b39fe00b385c8ee85c3cef80df67906a009332108eec7b87a1787abe2ae49c5f15faf45c336d24efae6da4acb9132fb3bd850cddd288c47095dd12514dd83247c82e1a89cc0cf724d1ad04fc73e34212a02d4be4e736f6c9690a08556bf2ded33801fa5d3e498bce2d454cb97e144e4f697324881d6c7b9b0fae7f17279760785dfb9ffae75793486904f2ef5cfe2f209c78e46a35f152a679ab64cf311ab85cad090ba2fcbaefdc39c6c11d4a4a08b2a61df1248ae7bcbb8035e46a09c95c9ce70f6e0279ff95f6d760b0d6999e74ccff9fef7edacffb6ab76708e7f20ec2c3564ae61844f79df6d8927de320ae35e084fbc5a4b3f35237a9ddc6ddc65e9f1f67fb0976960eaf90f6265de572ea3bec4f67176d75ea79c470dd2b7c2e7b95d6296072ecac2140df3a0bb4ced771127cbe757d5e7769b57eafd19bfe9350ac9241167dd0eb2c4d4f5c1966b3d4bba9e7159c5162a368fb08cb1a99ed37698546e156be04fd2e370b084b96ec13486f95b83ae0869371ec81c883b867977cba0a2694024f12789023d033d774a0fa3167e3e527cd68b56cb2cf930b486901d6d20cf5e5d950cb689a3df2eef0b38909185eeda2259dc2822cf55d77af9765495160afcf893b82d608be8c0acbe875bc0891e6e777052d3527678e74484583a8520e33a93486ed9d0ced3e78fe7fea4d0ba5001bcfa5074a5735e521e613c38c70dab3b2a1db11d31e1d77578aed9fe176446480c63a24120481e14cbcd25677036460782538c4eb1f7d1dc7723488d3cab5cc0f573ba405744f850ebdd4aa721d3071e44e539e653771254ddb96efff906b9a9357549a1c934113b45a8f176ae4fdb899d8c606eeb709abe0f8daf8038d6c8691776ff40f693f2e58fb4310b4ed4e6abfeaa70efe1daf58a3026cea72a6e479413b6f8a271e5ac5d346dbe3bd2363ab9c09abaf827e46d430ca67113c4385756fc78ee3ea48c6907738f8636faf63ba40c3c0c2b0ca75e6657775ced8ed8f0bef92be71f30b8db1700df2876d17ec756edab7e8fbb7996fd3b9a037caede30e404c17eb6da2d06bfdb5df26848671a5792127ef2f8ebe3a90890cb8c190f768fbc7dc7541a27e06df33f96219579df6936dc997b749ddfa1861af9dd0180f86abe7812b8bce4bde4afb10bbb7d665aa5da7665ddb7734e113eb890c9856eae0a878855dea3d0f4a4328c3a3a5344e06a627cf0baebd209dc4773bd38c531c66bde771e4c06787f5d6cc19e0379aa82c95a2d7b894ac8eb967cd12ef7f0dfd4a7d405a503a01de5cf13e4f93e750b87ab8bcc092addb8bcd25387f0175f00820f542f546645d37f03a66c65b468b94ed99892d23e277d99dc8c46feb889aef5e6177bc202ee5de146034fce3af5c5d692f75a2a32d22e41cd0eeae7731dd756489fed7379a11879df2448d87392f7d64891072c801071c1c75cdef8d9e14846d19ee5c6ad646f234538721e785f0fbc70649579f55c83909dc74070e61cc09832f84d00ef401de752734590a4ee2bbcea4e36922481a3ae9dd76298ed85728a2ee0ee612f303ce3226d3db9b307843f00debf3e79c6459a075ccef757c0b1986b9904204475cb4ceb89256ae662db7e178cda573fd00123c7f31623e57d82695c8461ae6ea7d40d2438fde5b6fe24fba834e4c57d2568fda9de57fdebde0a72e1caf9dbfee70f4897d2e1cd170e68953fe0dae04876fa71ed7321b5386ef44f9a1a664d5c8bc028e1b6aee01ed3c47b1e7b4fedcd23e23a38f80679bb07ec8eead49231d5cf89093b690c851b001a46b919348499bfe0bb6d3f579073b9fa46c834b8a0f25cb7714e9beb9ee39d8325b90677ee3d303e5ac194c1c0884e19d32bba0179a40a4f7cfb2dc844bd8eef523bf76c9a1f3d830cbbef6347782b9ddb77627db7867c87b49e5d9a37ff5d4d0f0776edf7780d2539a09a40e771ddbb8a6a4cec43bb77bb6ee2687b93d96da33b36797776f48d93d75a470672d7976469a2197863ebeed1dd862c8ebad7578ec97b1b577b187abbf39c3bed2d5d64ab994f5779d86d1bbbbd8d299fbabb61fe85dc79306d2b9fedeba52ddf7f139f996b9bad29c995cc3bbb9ed200254f3b6ee024e1d29ec6953b8f647b8f10f637cba7e0c3f76e68e13d5d3402b9f12771f485e7c324c0d2fd931e65db79a253c8590870ef8931f3b883a525480f08d73abb1aeae1924cf266d7e18774c67e2ff2ef976007ee3eeaed61de769330e34de6d744d2038d9db87307ca9e24f07dd8c31dc80bbbb6175404f1213137892b9f2e80f92096061ab024446c0061cbaa78c960024a8dbc4808d87c14ee46c18cc9378415ccd1f40626e5790f13642cc95f6dad7c8e64f23909fea08e41c0274779040792b983bc3cbb60e2a9d9dbe76ae607464818aa0f2957c880e6fe5df2ed800479370f47187a16ac088bbb80bcacbfcc6f0bde03c10dbd4993d7af00eeba909775dd68f12cf8102f4613722be1dc370bc9c100d783ed3ae570980173dc5fa7c8c1cfee0a73bbcf87966f19751a6403fafd14f5c25cd45e7f4ca4cb85d329d7ee24ae912eae23d4aab5442b9cef69647df721591af91b22ee1e7639169908190a8ec76ee770d11bd6b4ad4f99b3e3777731bb9f0b9ddcbbe7b06eebe72134b9902c9eee813d57d38f00bc2051b5c497604896c02d92eef3499a4a0bb7720235e5d4fe3c999fc9deaa7f7be224d3b89d238b3d49fa33a5604bdc9c8b712e7ce3e7c5dea5d47a86e7ea3c59388f5762c1f91ae4fdf7689dbb41abac9489487176a386cba8ddc8bb8e4dc02bf44206b00cc9f0c2383ee602bc2d7fd23a65eb23a2b94ea82323eceeef2b6067faf0a1c36ac3b2507a3c2ef57481fe1bce2714919c62aaafd3b20da18c938772e05c2b0e9eb9436bb0307f29af5d9c5ba403a6f782be5d2dae5cb15a673bc9e240e71c0cb962b77ccbfb661b2aa076e8cba5a52522ab0eccda16df8233d28b90847eaeefaee9323bc9fe98ee9963398c8ef7a83a55deee25bff9c81a6654e57b884a3dddcfef0a3e1b4e1d557203e20d7c561d929dd0e9ceea04e874181a659295ddb9a15929706c7ae4c0d819df8193ce273bcabe8b206c7aa7f8a0fbcebd03e284c07ed3aee0f57e620ab4e380af29582b9c5b832bbbb299710cca7921f3cae3fe9038648e1c7aaa65e5c57d541a726f25df0c71e1b201c9962020c0bee1135bd013c17cdbdf3c85453bcfb7ef1235082137be79109211e2eda049e41210023ddd0219cf1594380f5b2907b39380097dedd065d9e4e52d241b0b904a2968948346573859fe0d078092f8e4ec9ca55e378bdb404a04d007c29df908e7b6e1bba8ab49692f74841f13ff8385e38ef8d6d25ce86af991e2f19c030a78cbb3cc2832505e7a706bac16aff225a0a112191dc929cd721b558203d25f42132de7efae6e7cbaa12030490d4cf19fb27486b9164819d16a3525b4158a2798560ad798892cbd6cb5374dadcd956926db6e91f1b24a1170074251973e0de385e6d5e0d7860d662ada4019e6a426f7ca94d92285ef7d3e480857809095dae8f88ebd260f8485dd4dd371dac13a790718255dd769684fa8128834269daf7cd894f2970168a3bc1ebd37dff0a214b4257cd78d9738fac96a6ddd78e9b77056edaf6b3bb28ac1dbabc1412d445e0583856f04c94442970ac7d395e9f4de005e9b3eb2dfe22cff067405ce06a590f3d53727696a1ddd6e41e61def10ef783b9271b64cc359ff96c0d6a6d3b69264a98eb9d57fc97cd39092d16b77640b65fc28b1da29258ea9a59fe15dd9d7da929b7b1ddb5dc6d29dacfc73d717bf5ef3d6bdcf3dd9f5571ed931e8405bfd2190816de5d38532033a68bcbe6319615b2d9e1f9861521d360a6f973cd97bea4992df996d08ee1412e64b007ff3b89632d7be8cd3c3c97a70cb014d32fc1a4f1bfef1824f6ff9774e674029800008fe430c101a794974521068fd12118478b740e82106f9c1ddde38f11cfb3f05dd49cfca6315a0f543c5f8390ea89097151ba41e321bc6f03ba25596a8b7f9278c342a2a99cc92ee9522d452d705aa4499a79eda444b2cff7f50e2c84a03ecca88108cc908135cd2b082ffe673c8d68a4b4e2448cf00d14ee12cf0cc6a72b8b3086dfa56fc109480eece416f09bbbe12091e12290e9f294be7662949a20de6c9532768aa2e79d28eebe79ee6408ff800d299294a91dda2f3c4bb438e420e8a1f29e8a1f010c0316910c1f3a618d0809e65d3839d2648ce0e108b67b3a08dcfe133f30c3b8ecd83d2233cc7614cbeee04c92a4bb578b488b20860e0abc507e3dbc107d9e3b48bba8bd23f50627cd861ee1df3290c1a3c4ad29e241631a3f440dc68255c5e130ee354967a33cf1f506be81bf410dc4ec608c0e15a92946fdea56f97e8e12ae0149c0fa02a4eee5b308d57ebf36cf6cd271b906afab9ae69419e27e3b8103a427a3a63567c3b9733c869f08b3b05dd9db2965233831c10bb8c4cdafde569d73dababb17813d09dc657519ce264c5473bb424679b554e554c0a8b0a7743422a0d080555976fbe84ef0dbdcda75ce5440138d8f77441a136cee4f3783e3e3dc5cc9eb0a4c9a060090d59db575cf56794c13227e6139302b9b41a3336d69a2b368c4402ae220d08fdc9044b571f92c9ddcce804f420cfc8c455c2a4d46055c113d47a11bbba5022afdc8f2a83cb4767e34eafc4a621cebf5024e0ee77f38a419887e719752cf74a50e94c6ee08a949567017089a79171edd6367e182a69e7c2e1b9c94874a67dc35320838f8c4913cc38ddfb85276f30bf7c2e0f14dce9102e244896eb03235ce90cc324aa940cfbdd856935601484ab5ccab035404d5cacc7e43c2b0657c00d3c0aa895959a5c94dddc4609f331ca92b4849e04db93a06992e4aa4ae607034a1c06a1277a951c839cb4a1d03b9320a7cba39eb1dcf91d9c9cbbe5a6806844f2ac83211dab64181e04cd83b9261385642bc0e0fca49579c2bfbd52af00734da5488d0f867c784948ee154ad9621c2aee3d277255e09dda2c00fbc7025497180e2943ae0b8c5fdc6d16e30c7401de1822b868eb83ce074827f4110983cf704a1c892b344eb92676a530c60cbe6e1c5eccbcaeae5668f0ee8dbb7a35311334e124d2f30a47c83c2b76e544bcc20f1e6ae4d270a9019541abadd021d56769eb304ed980fd0586357260cb9bf20483a11fb7767a771e76aedbe9560f80643d5d75440eef13c8da1264a909fe07009939c35f395e949db48defa9236077f700e84991db327400a0d91acb594e84835949909a07a10965a64202b887a363a7ae82058fd572c1d91a0ceee5bc121d151688d038dbf41dec771b2112bb171ecf58bebece84afaf668a77642b5d523b4d5cd7d461abdd15e61c5e7e8a774c797c95f12be1788fbdd9d2b990f45491344f5dee6fc05b81a1293267d2379bcffd0ab0147ef8bdfae447bf2eeda370e5fb0483f8fa0efc7e48afc822eede822c10b8124a6bfa6c4f2bbd7c20d7c2e9460e434754b04ab579eaa50e8c11dfa6f4741c4b97733684bcf818226b852fd5bd739e0123505a393c89759c8e443b40e90f124833bcfee6304f92644ef2e04ada36c339773c505cbb863bcaa7ead1c6d711e66da7cba613bab49ee083a7a07f2b3f7ce3039301041532650678b43a79327b7346b919e2e636b230b2ed1d4661ed83b3304f2e88d469943d3c6d9e1ce2cd890682737c41a33df1a2ef89bce3ec677348265decb4b1bff0ee14d8315bbba408254ba41c80679879740ee7a8eb6827297c80e5dcf5cfbfa285c8e08209728e81ce48c4273bb77a3be8f462181dcc708d143e11920345515de57941dfc1fd37411746232164b184b3fd153ff3a56cfd4caee0f2e04e4dfb042be6f9bbbcd8e6822d20308628a093a3f0cb92bf67073413997d22c66e25bd16bb9cc8e736efabb77d432ddc604e1ab1ab80ae37390a5b30dc046bffe165b5dcb9124e4558c675c3c40769db8c1ad8bdf47715c7fa61572ae11043bcc2088c134665d9edf51af8b4ba742715fb93a3b0c341701810445cbf7983b97464e122c36b940591c3d92a30ba51c945718a22bf67f2c11dcfd7261ae03fbdde718db55e15da709e516d3e2df02e2d049cf50c9cb836782006cf01bdc60881e52162d7299b4f59e72e45ad0aacecac0c11c6c190f9c2f9015717aaf7ef41fbc85560e12ab40c9003c3acd5be97be3692154caadefc84a228fc8c4c47725fb70efa7fcfab0383c0e298e2fa5f783eab83c0d1e4ee557840603cae8a27bb94921adc18ed19214835ef7b4c71b46c0046c706dd4ceac7c1b92e1106c7a69c6c7df7bdf7fc0ae6354879c7035a2b5cef7955a720c7854b7a5575a2a9ed05737313d927729731dd731c2ba389d1eee501068da5d54004d57eaa522a4e6854854cba3af7d11754975825d6605648bd57517255aa83cafd2b08c28ad44ab5554fc5da6a3fd5ea81feeeab6072eab03a9714903acc156abacc3accb8a7599e5885dd1b6740e0c4d10c42ee8d82127de27f8a00ee954e56ce2a89e71facea5882a5b3d975101793be8052c86b3292a57e684e692293d039a54267d3f5996cb38042353bf794e9fc6effbcb4fb544ed5d6f51e62df521353d73751dc282111d5dabbc88d059d51e79e69f2273cf0bea7e69e4dc2a45658c280e69f07eadc88729ab819b5355dba855d5ca2753548adce066da6459b73c596ee766d513002e72aa260776a18246eaa743f2a83f09d1d38d0f9e2e778e0921a79e1fb21d3f8305588255c18a4230b89aa75213790908db5b9ca769b161e764039ff7dc4ee2466ffb8db73f00911d420129a85aeaedb56b6dc5fdc42772288aca22ab506aed478be11e37deb4c50894fc08a033a2bbf5bd678156ba10405015a6a1572cf783686dfab73552771b4166dcdbf6668214efe5a95677cab1501e54a67d1269e6d4c09925490f3fcf73f89e17968846cb0255a0fcf908953ecc509f5cfd695b6f059944fff81d5d8077af7e94eb98461652c791dd2a8add4cf83ae760c6a0d5aa2804e55cb95b6f0298534269ebbd7315cff3ff29cc79139a32e86e4167ebd7219645776317eced7772ebfdf8a141cabc889cba59754e489760f042a2e1c46cff00724870e05a3bb0d8ab9154be5da96639e9dda7a76477e848d1b5c78b82ee688f2ac1c29bf20f0483e9ea94b2aa9cb5c918b211b42eebddab9ffaba45062c951fe00380674dbbdfa096b42dc00a7caa02ca854d3f1c69ec3797cbbcf93af3487f0aeab5c40bee492a107ab5254b4f80f3c41f33e01beb084edd3844aab50265eda1022c93bea5ae4fdf51036ec4add8215dafc76bb4556a4e09a087023f46f4cb9723941cbd67c4fa661bb471139815a373d33812e77a31c8ec47303c28f5068e9f27cb18428dcb4477e573e7c692a4f849f172ce2e6d195f1be6bd1be44d09ba7e26f22404ae7f295df397a37410f41127c723094b243bcf9411f8f837dc832e842a7e2fecb789172907a0b2ad040a347a13b8c7c55f9ee55775289d21e385d3bcce4404edcb46f77e3826557714b347c7562621315fc5215df4c35216c46a06e5c76d1a2796574e98b1174da58978534d70679bc220bd60655c90392a7c5ddeef9f112cf8e0f77bfa4a2e8b2967c9f0a46afe77980f04e1b8e27c234111aac51afa304208b4200c66e01ae36eed7232167ca32066109c7a325972670473021406047e8780d293e26f88940e7b1ae46e44e44b0df24a7d3219cafde423f8c98dcac98c8bbb89f41d0f632d112c658cb74b10da345ce698e7c4fa66e25b472d1f102cb46c282b9d738d63139c5c8aefda4be338b97739b9c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c117v121 : Both (117,121) :=
  ⟨replayCase 9 1917 0x3e76f1cabef18ab277ccd8375e9b444ebf7ac9d1577d7bea035b9c34ebaf543a7f337ccdaf49c9e621688c069fbce877934c35e7c176df5e98367f05cc6df8267fdb9b25ab45acdd7c72d954e6d36264ef7babc31a998b9aa6364dc3bd3baa47914a4a1fb60463163cfd520bcd067928a31386458c13b37ea91278f6959b41b782772bd8956362a6eb66d5ae5d559e62a4d8b36c30901361a59bc07c1ac5e675c5d4559b2a736e7fec263f04e991b856cdbba2aae6f7de6555c2f786b9af3c88eb7bc9f7e460a7aa9e69b1891571125ef20b6c5553d6193b0f7aa5dc9a78b2d4ede5e6b37123ae3eae7f048d98c07c1a0000 (by decide +kernel),
   replayCase 11 6384 0x1f3b78e59f7c6c3a7820112686061cdc24f6093fbd770be00fe360dc2d87d0c22f6de75f2de036c04f0477d6ee78265977455ff01a1b6d37f2c6f9dbbea6f44efe6836df047ff0b59ffc29584da374f3017041312e89e321a5a26946fa25b2ceb983d40007c780358d6167563eaa16e1000c05502cb3140058353ac79740c58a1501ecae29f50221608c6fdb1f88a4c2dfdfd7f558884b0584e2a604c500075f04bb9dd95fc6d91243cf492dd11d11e893b709d70d6dcf617deaeb1861ad876df3368fb1a768ff191395779222f1b686ec275e88fe1eeb21fa27437081d0586c3c83653a2fde3eaa17be33fe03efafdea2efac496362a6cafa27923f87f196e14f2400b70bf04f2dd91771cc78a58ddcdd9f1cb6544f77856736d8d0e26058dc3b4ee44f6977f16e48f652d63719f244b959d29958db13f354d6eb89727e2590e4327df97fb7b939b71af32b84b9a3a671b522e1a74cdfeedd5fe4eff7d53895e5b79fba719bad8dbfaeac53acdcc111c1744e83fdee44c8b3dc93d956bd4eed64d1363bb5cf5cf5b1ca7769d70ef75b9e93a5589db9e899106a23c52d1437f36f2df323ac602d0ca1ba6727e86bfccb410132b8b6ff95b4371497d178756db5a1f9b45913efcd654a7adb59ff78acd7fbe1231e99bb13db2b1bf2d592f942e6e3af96b1eede26af769863bb580f2e3101c48c25c649f7695bd78762a1d78c0135096bef363ddbc0657773baff64f8c3a6727f442915282777dea333ba30fc08559fa8bd458964d75512c8b8b993298eab369a0c9ed2718771afcd5fcd9d5aa28a7958ad11c21e6826247722e3de7eb6fe85ed2f45e35f25ba82fefa2f62b923f02fdd3fb7fb3a9dfe15b7250653f59b5443ea26b73b592c39c321fffb138ab2b1712879b80e0aa092754f391746ce03bfa3096c95cc0e1d2927bc669ede2ac6398aae6b4e6ae37e0de0d80b46a0a5bd449badafc7a44c998061e4ee7ca01d58c3b40500b109c64b03ffb4b2d4a2979afed92227b78c7f76d9252c930d14d8c71c1ac28c7a89d41d33912cdcf7e7c173e09d7a6630b259fc9c6fb6b111343576eb85e30eceff43d0deb0fde2eef55592db5809312cf78b363322f9f295c8a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c117v123 : Both (117,123) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 5035 0x51270d86108f975b0f0217ed9fe380a58cee237a5a2822744bbb9803b5716b7f0108c20b4206ae1bb8831b6e77f5500267738f7f18a99063a25bea6cb662cf033ddc32b62078ff8fc6eb7b8b93829a39401c5f3eb8067228ceb40790f8ddd4be670bafaabae51ec34cb07e8c851c175871a7cb81752fcb81190b3a61c296dfed50491f6263f69bfc84b9f09547aa8ff33ec1deb389a4360f88edbbafcc54497d541fe6c19b932687e1c217b0d1fe6c8b883ce3d189faaac0b2bac3534ec76b4ec4e56d9abdd40c50ee932fa34e032dcec9c1451701705fa3067bd9edff269fbe883b0a89f891b81dcdd3248d1476839b9d7efbfa325bec3191b8fcbadf60fed9defdc48a37139b8ffb5e2875e19e07deed480b9adf1c70cf7bfb163bf19bf27016176c628591c501a1b55fc5a46a90c210986925c3391356572b3bab89d064207124b95cd2c4ae0c477571dded62eeae72777a7d8c02644b77cb5e36c7b6e6b9e0df9be25ec2ee2cd4620bbef5cf06f6df8371ef273830d207371c08692df1e403eae20380c44d69745d49acbfc3920780bed99cbc043dbde19112854da347577562ea075775a2c18ee01e2298e308ad38e0bacbbbe048450d0b14071284e18ff2ef77cb5708c7ff933afcd7ddff150fb8e1ce47a5e021149d932ce4575f017bd8ddde483ace6c75fe403296dfe83f0b94941e83eefa743ced5ffd1859dbcecb0885f970a53910b56c0a14bb46d5a93664f24f0980854eb7e1f23b9d7f8dd465b6e883e8c6ad820224ee75aadac5a3c1941ecbb706b406b01a741d2c9b6d69aa454b7cc49b6d97f64556db95f9b4c922d9d6abc9c67752d7513af095bc986a2765e2829a40d53be20995b3da7dec501dc5da32f80840000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c117v133 : Both (117,133) :=
  ⟨replayCase 9 5214 0x30b880558aefb0c2f9d5e42bd4b0d2c9362d86b00a5596138047452d7e508a59908a214cc510095e73b9132889e3e7ac34f9d5fa4c59245924561c8427ee648e9e11d091057eed0a4b11dd612d222e56d216badc3f85ddddc127632ed628bbb5cc3b6a9593159889224754267606d6daa54e98b7cfa649832fd4818c388a6ed5d29101ab835ed52eeae244257b4e6c1dda3e682a84d277cfbfcf5c5ea62dc06199a595723e2d561d93b69f6b159391570cc34495b23ea37ca8f955c124a45492ad566a7ae2ff6536cbd62b2047f67fb53c45df47c2af8093238785c98be4cc13c4327726f2bd73e1653b18994957923fec64d1c5f1fc89d8c24ccaa8171633879f0f854212921d8754b55a4ddd3e74cc94f56cf54c9579089a6eec5f1d5eac1fb59771b475770922763c1f32d1d67f76e4407fd9c0edddb92a3a6d5ce2491341480da90db76ddb7ae5fcaa7602a44644774944f23c947a21bf408fc85a564a7aa21555bb45136cfc7123a991dd8538895cd208e9b0437e9b700e0d38fb5e26c480ff99c04e23ba847777055bb52b1dcedcbbc452e8242138564271c03827575780d5d1d7ee625119caee1f4ffc94eef92b0324eef92880e10b429684e2108b0d9f5eaca26f586f49de17a9cf978670e767abd7976f07795b4a7cba2c93cc7314832c508edb889a50ec16f0ae50be4bc4527678f1bf96b8b571012286fbe060a4e1dc512e95ddae2b12bc0b8b6b501e904b927bfc2c93c420c5bfe0653ffc405f3977f858b45784a2bd777717e37b88e1ea480a5a012d05b914a0924c9e3b4c1c27f329e73bf0a74ce1ed0049292c389682c09215e02ce30dbe169f04bbe525c4b62d2244eff2c4011625034997a0a9377eecfdb854afd16b129fcc11fa6b85f2f9bc6409204b9572c8ba15ea0000 (by decide +kernel),
   replayCase 9 2278 0x30b092c380f0c001ff451d73b3baf53bb3ad2990de00c80eebae0b0deb9c3ae7f17240f485ead5ef59765d247e4f157ea092bfc89dd6a0af5005170eea06d761c11520521245850b0a40aecb8721f05ccb05ab5112bd2d7a52d84577096028924f548edcb869e15a92bba7b201e7e963c01e1a94e154fa3dd9daa9ba148e4097496fe4b3a1acd3688f8ad17a824ba7898f89d0a09216ace0f2ea4f583a5097a9c14aae23684a4b0727f0d70d2d4e9e0396af560acd520c240a53c4af4fe883c309c5a924c945c35242729db9a4f562d424902584965658f12ca77a7168316e37ba35d63a0053c39a34b7964b4960159a9cab0829802ef079532d74ca7446a92ac2496ab9677f3e166659dfc9f7aadcd4eb126b269b4b91d27738dd4bd80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c117v135 : Both (117,135) :=
  ⟨replayCase 9 597 0x23977057813b4733934f26b65db7ab3902629fe875dfeb4ff83086aa1758543cf6f8bb58f56a670615b3958697381a7f17a817c32d56e67fef0b66d84f236249628a350e2f50097585860a0000 (by decide +kernel),
   replayCase 9 250 0x472ee0a478916a6b5c63d63d21597283f41165c44a06aded0ecb8045c5ab0ca0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c117v153 : Both (117,153) :=
  ⟨replayCase 9 1168 0xeeba670a52cd984b03052e350a44eff15c483e04750930966c54ad1c09f8d32aa79553a509c3e2f3887251825703e6c18884d232bf36621753724b8e6c253011e69dd734afc846d11108f03669cbcae6930b6b77c39b37379c1f9be86dd7ba9fe6651b8e47dddba9100cb7689d96699c0fbb5be0e3f4fd9d4892038750ff780a942bae1fce19a5c6f85c109b21189674bb3c0000 (by decide +kernel),
   replayCase 1 11 0xba60000 (by decide +kernel)⟩

theorem group29 : Group batch29 := by
  unfold batch29
  apply consGroup c116v122
  apply consGroup c116v124
  apply consGroup c116v154
  apply consGroup c116v156
  apply consGroup c117v119
  apply consGroup c117v121
  apply consGroup c117v123
  apply consGroup c117v133
  apply consGroup c117v135
  apply consGroup c117v153
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c117v155 : Both (117,155) :=
  ⟨replayCase 9 894 0x7c8eaff2c9f64eb39e7cb6996b77f95f1eff2c86ff96726a7dcafe58ee6d8f7f9664cddff3e64c05dcc9927272b6eff9f377fce367377e5675553568393bfa879f3626cc49de9486d5e0df3e7f2c63835b3b9b726b0936b379e524bfe71ddc44061355dd47b96d913e5a63ce29d07bc00000 (by decide +kernel),
   replayCase 8 1713 0x3e474fbc4e159f55e1057216cb5602c7d3ec8fb1cac8eab6038be92438bf3365f99727886f264f1c64c28a4d7dc5ec5f1a716778b2648f8f58f2587c97b1c57026c4f5c3141c8ff092b0db650871d0da8454a29e0c427080bbc5c58c00a0e8a50bd1527309bad0edba9368b95f2649cdb2aec750c0bf23cab2e525b1ddd5d8e13ab62bae96f4a6c72bd8b4fe264f1ef58fed075538b247f4a3ae5a272d0005d8ec89d8bc0f23e3afdd5b7323edca6d9b8034b8d5a5303941bf25a51597322682a489442920ce402292e462dbe2678726cb8ee28a5c2a60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c117v171 : Both (117,171) :=
  ⟨replayCase 9 1823 0x77264d1c0812f4cd32e0c393c0bc17971770eaeba36e37c943c9aefe5c150ebb8a4e0b95414f9976f622f4f0d6211204188601804e2e01395794d62795c96912b404f92806837268f4210832729f2168407298cd2cf30e04b4ee49a0a63eaa272a8a99724815c810624759140e46e1eae4703a0a04ddcdcea7860cab22deab153baf3b805bf3150970777a0401e665d68b79bbe8d5d69172abb6031577d6e7f0f2d80e945d7ed98aa8d92b9f627931db0793fe7281030a3a972ada9e99a6a9fa6a95040ad4f4cd8ce0d4b72017c6f57e6d28383485480b8345e8b28f6fb42248da749aae0000 (by decide +kernel),
   replayCase 8 1284 0xee6ecd3a103bc5db8583aa494ef2a40debe17da6153b4ea383f021cfea7ed2016965621c9260708a210dd83eec4bf680e71ccf94e6b15f492096811667cbfb811c0afe9049138e01c704bf381a6b66f355d89198132f198e63055c44928b4cb13e272650652ca030896232b419648f6708ed3092aa4b7e59ddd588b0126494a14f146bf341259d4879b64307a3e2624d650604f7945a8cdc1e460c7c7f2c71d9e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c118v120 : Both (118,120) :=
  ⟨replayCase 10 578 0x78ebf59b5483684e8d7ce9f349cdbdd0711515ac119b4403ea36d1a90854ff8e984260cc3632c8b0e44718e128db6eb8ecea7bbcc343fa97e9d12aa6ba0998f63c6c251b0f98d85c20000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c118v122 : Both (118,122) :=
  ⟨replayCase 9 1294 0x2229403c3a1f6fdc0a82671ca18171de6a38105fbb75b0cf087eed085a8f80f351e77316aff6fbb2077258ce0041a71581a4a1c577279bc0c1cc48cf3f9a3977dbfeedcd5e82d5fc07243d60720b7a91863279f1f7b32eb9cec31fea33c47fb338af38247b73cd63a2c3cc28d650e2bf769c23ce3a505b5b45a1761fed3b2e728170417ed5ee97749aeb42b8b927bb02ec3ff1eee9303f08d8656f169e6ae0c159d80000 (by decide +kernel),
   replayCase 10 2834 0x2333e76940581702e3bc3c77ddb814cdff24f63fb7c691e96b63ea0186cbc58108894c0ca16f53d01eaff7859f37dda16a3cf9287dbbc56f9638aee97c9c0421ae2b3a58399658ab39bff1dfb7757a1e0cf16d0077314a1177bc0fdd68f8fe2b3fff51db99818e2bf6ffbb5d9bb38141ef7b2fef701d4053d0d32860582c6c7373d80435c550d1ec71dc7dabdb47c7fb30c281f207bb6aba18ee40767a8db88e36053cc24bd9890a2c4a26ced1663bfc84627613875287f8ad9147df10b71ca07fa8ed74a4ec31bd4670b291e77723348d212dadbdbe33c2ec085ab577ea28b0977cf0d978b0f3fdfe7b50b83cace55233f8f160e18b1c76f219a8cf7615c083165fa52a2d6dad8877c7617630dff1e660adacffb7c79abf1e3d83ee4b8aadbb7ec1dd985ef2f65ca419e7948ef3dad77ad988b543062d09eb3b007fa8c50b04b0ab868eccaf5c8166b9a9afbe4007603a8d61751fbe6d22d0fe7c1b0dc1ea3b420680000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c118v152 : Both (118,152) :=
  ⟨replayCase 8 3059 0x54afd72b9eba8658d8296d28a6ac5039c743ec02fb6fa505e33c157d9cffb46961d3487c2cb0879840e969362403a09e1a4175dc9fef9ca6e5758f9c22f1e82d16be31a51c88fc0aa18060629cbc3c68f0923449b361b38ae6396deb9d852befd4579c744e2172b4d1fb563e59733c0213da8442d141727ff09921c88a45f453b414a394a02bb95cf18f40981b9a791378133539190cbad32d11885c86079b057597957b60e607a2a2f21e59544f0627933117b03c69c120c04a1c3baf8a0775e46c30eb89fe77c4e33661f2cb98b052ef230407303bad466e66c157ac66b62bd4bfd062f044ac307a019c3ce80cd814bce97bf560b4bc5e110f139b388e3e6bd9efbebe45020308487affb0794b13f906681c3d1fdd7bae07520f0de34dcc8be8e03b6880cd0320f7331a6e67f09dcc1e05ba55c6979a0df3e6d688013f3a4fe2e843c0e4f40321f16e1f12ee578f98284c01c8661e34018f02ed574c61c4e756f5a2149dae093a739be2f0f47f9d0ce1fa98f32e7171d087050081c35700000 (by decide +kernel),
   replayCase 8 1133 0xc15a004230724c2c94ddb9291e05b547b8f543100be564c6d601b92b2517ac8ee49f7c92d0233c200bed40201fbebe45dc92009b92a5238c3724e9b9c627521c3fb344296eb8510851ddefe6217b90a2206f96b63d8f7fb01024b079e61291ee03b921f7fc5e15a65d104a74633e8961da964376227865eeb400456b62676a16b44087f7255244fba81dc907d4c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c118v154 : Both (118,154) :=
  ⟨replayCase 8 384 0x1de699e5037b1fd8ff448f2f65ec7752681ffb4fb1fa7021b3fcb061431ec7fbb7eedb661cd8da0a54036af4bb6b57d000000 (by decide +kernel),
   replayCase 1 13 0x3bcc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c119v121 : Both (119,121) :=
  ⟨replayCase 10 17154 0x2a850779b01e94bbb125173ee03a2e699146f8584a4bb23ac67c1b11de19534a3a702ba7b0b7f5f06d1a3a8b46b924b79f68ae05a2b4a9bc4543de1d298f8d80e22e2cd29ec8d2970d4f615a90702c2b813b7ffad2034df02c27eebb5341de6c9d4d5ebc07a368b975435e6915d3c4523e0bf65437ec2b16a7195b4c35b3fbfa9695ea2b690dcbb6d1d2da7510d6e3d5148abc44e8f85e0556f986143bc2f35f9a46d6c92f1144543c36e8d222dfde05d2bd450dd0f154f945d0ebbce0da55f0bbce154441894a62679c9f114d11104c09556f076cf0cc4d9ecab23a99560c079d5ad64b1c45689cd114d516e9956da6d769580e0ba2287f88b8ca195ff2ad15855d24d837703e1fffa5f7664b34454d636c9db9f913a88726f1963ddcf915d230a6ad4fb23b48070613d79f1d14723e758d90e75f2d4aab289cf65876d34fe98cc79b4fe5c2d1f3eefee82c6bc92d3bca9f1917c4457233219a93c5a90533504e4e9ee7fc899110c9d3aa93dcff3d9509f6e5cfe54de1a252ef8a936a7a0b0b4ff36a686169d68b9d662bcd79978e31ee164de1462e55943cbf3916f0e16f18c32f0bcca3e1495b224ad1ea780e62a687ce8e780a19b96851f46680e43a6a30f697509f45d9c59c4ee14b4521d42d6680e9fd291e86464949a2220e9009d3efb23d6c1e099a27fd7a0a87540e1d1770e90cc33f3c28581ae5a9920cadc4d032a0371b806d4bbe254c34614da7c42d1a631465b81a7ca2170aa56667b5149b668a35cceb13b494dc985343496f354b6bd999ee680bc1a6ce16afd2019fcb964352a1a350d153f721b9f926a6a31e6172f0526868bb95e6812ed502b981854cfb47b989d1a3fa86625d24b7374847ae644be17a9cfb1ae1b8d5874d12f2d3f9d0cdbe5dce8930e072a9d46d5b06a36b6e3d4f70370353dba121a428cdeda31013911ea0aa573b43b81a034a644b45f2443bc16e32764c9d571251ee9072e5a6907380fa863dd288be17cbba525bdf497945f7cd68657ad979dc56fa22864eb7da08cb6e7cad478bc6db032f4db689cac8d5ab8c4ed140cbfbd5248c840e8cd01924c39550339594a31412cd5cb9d0580d3c89b39b39c4a9cff8fb5eb897da50ca0141340a1d9cd9cbc8de6291539f666fec4581a8a5cbf6958bb866e5bf19ed1ae7cd1cc3f3c24bb9e5c4d6d4ee79727f09726d5ae0abed3ac309e55dda5321c92b95ae310861d8f7a87d533fccd527e15337e141b6859fee2603784a61ea19ff01d9cb97ec64fda5d43d42d0b03e28f695c32e79cf25d9c4e9a8f6e5db4b9780fa88baf545cfb47e35c0610e168e326603ea1f6a38f5b5cbc06441cfa928bd15387b1bd952a4eabbbd670b2589a7091b3ae7818d748b381776564b44db691830c9df1a386ba26db2e52d1e5a21728f402eb9523bfdf3bf6e17c2bf397277248524971a758953a2e22ea2d7afba977c257a68ba2fa868bc3b4d4eb6e66d71c23e61d7aea2c2ddafcf1874bd98d129f7797b8dece95254ee838957227ad97919c0e88e73833879e0acfb9adc87ee1e2cc4762962f7020c5a98ab6152ad3e213ade69dd777b9d08b81270867d787c909d3484ef8db7f5c655a10142147014e6da1ca0a5133214409cd2947e55e259528bc6d45ca99544be89b8d426dbd45ce610a19e64679af8353734d6bdbd68bc3ae0c5cf25a34a635193bb8a6a8b80ae30712a66cf63cb2e4b9f6944f11fb2adcc8b23f50c8b22c8bce93bebd7b297cf331f349a4714aa291fd952ac8f893227986f0dd9d89f7b03dedb82b257a647914122f50db4f6525b8ae06bb958decaf657985f09d17957a89c67d953d9d933dd3c5980e19ea2e7c80ebd751712e55ec4de1ec2cfb2a5c45b4ffec75f4fb91716603953d9d80fd5b9860380f137966ce59cb3901d7a490e55ec4b95b11f13833eea8a2f1b4a8bb95b2ae55c07671f112534bc458da6db910db99510f30cf762a879501c4b6e7895c2c8f1e9de6128b7f687be2ba73e0eb1a33019f8d8b53679bcd013217ade6b4f923b88920cf0f9c0b0ddcd89288835c891e1bdfd7c150718db83f7f5f17396722410df1b91680a31bcd778bcd72c490172641758c830e1253be2d549528bb065b8f3b5f2a59acf4935e0f4d4e0b6aa77c73c3f539513952e23f7a87d95dc67eda922e1a527ef677aa48ba14a4fca603527bf6448efdcc9cabd43cab72290cc906eef7c83f06f7788d7e41ea1f653f6dcf8efa8645f1767ab696a64591e8b50a3f65296d2222a9252fe5acd5c1e37824e382f2221a093cf1669c4a9f247793813417aa50264ca52907ee4ccf345fc832a7a92542680e252e2ee2dda5cf05a3c3b64636bffe7513f4843f9cf31a62a3f3199c70591fafd73382e8a19110c7b913417c9ed51cf1c089c9ae4e39ad73315cbc35eadf99f92f8b38b3d5b80fd5bef6f17521ee9b9172ef861ac07c592a31222f47bbe9404954222c01fbeca44700f93ea4e2cf93e47f63788ba8b89f73f9a76cc16f6dcb4bd60bd4c7b1bd8dd45aadfbea9f527b38123fa901da6609f37e89ed3788b1f11763dd3aafe67ea1c07dc6620393a54d7ac07dc6f653069dd2d7a6092a21aafe6f9507ec6ea1418a33eea252926b1b6b93389f2631a9d00d71b411ed7810cb391060cd79f64696764611ab2f82eed1d790cca7c517907ab20cbca75e489edcea1438b36589a33c5fe11d048705f05eab20cd20eec9b8f43e3c737480ffe28ad90bc97c1a47ac6a7afeef68a8c3b521b0644be95fc6d7d39a65661da0ab5324a8c25c7bf88a4663d538581d22e1851c829013a748ca9ea9038628d51aa9d2268f5cf48f6175165505e1fc4701df0ea253cc3a8ed9dfa639adc898f30f517be254d5b2a5c4f54df0508474d7a21dece2b4625b7e6bd0bfb59c7e37eb6ed7fffd75e89b73b4258f356b1a8f0eba578091f3cb094aaa6ce76fdc1655d5bc1f7c351c7b85b56b88c4ee0b43b7facdc39d67725cb9239e6973acf51e16041a8253ba1dbf71ace11a8c1d440000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c119v133 : Both (119,133) :=
  ⟨replayCase 8 1419 0x744f2ad1f987325f65f96f26c1b7bc48531a1e6e18bbfa7a43a620ce744880e72ac3745c4545be0af8d016d129674168291e8f86e9a7697c5b23b126e64defe2cf99c000b710214076eb0199036f7824791f1f48f0691e0df23ae33f43d77484995270bd487e64a12847941b82f713125212fa526cc818302b8a43260c3a0b210c26af45318af668a720a403069d8529ffba4eda097567928b31b020834516c90f85cc13f85d3935c824d54a16077def4b00000 (by decide +kernel),
   replayCase 9 2815 0x6131741230a468f31faac271bfd11ae0ab3cdef2d027cb93621d8a3f5f4f921ee1904cb498822fe587abd19a806000f98077b290d5f304ec39731cf1d4b37e0b614b9364f385f2c6509725cb08b60b7a4c1f9e5bcd50dcd50df0e0807ad570e6e8b8679c91f5da33df2a9eb1cf03a8a1f0e55334cfb1c4d3238c2e96ca987ae7b3b2b3c68076f413a220a983fc35be87a02154c6113cf0e11c4e8c29ea7bb279a0308c5747d4da1e98305d163827a943a8a1aa1ab96414c67b1188ffd11afe7254d538f85041a9c61bf38e45724d4498a30cb87a6edc546983850299aae2e2ea865cc66a87370bca4827e548322581e60d1cf2cb503f1bcc7c63c2955794b2288b9678ff9baac835247cc0a2820d0f8cf1ccb859e007cfd564b92e4c0a4c106000f9826b9af8e5bd4e25829a0f1a610097bed622cef7be5a596a6106b6240e6b4f2c1f53cfde1159de779001cbcb182158a5bda659a8ec40bbdc169d08e63c540000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c119v135 : Both (119,135) :=
  ⟨replayCase 9 3665 0x182af02783e49c00ed7cf23910a28561be09a41db26cacfd220826f5bcd61920561eaf90ec3269404bb49cacf895a934169217d04bac1e8285f4166420925b16dc0af253396417864170175ac15ebc4c5202ca15357145a726a3b44844449765d80e0997694b5ed293866bc4e403a3102687e7b3e397f277abc8dcba080db478e87e04e1b03e177af6a6b776ae1999de9d2a9902bd5f462f115c454a48e6bf8e6485e04f92f48afda6d4da8157c4cc5df5b01a2e9c0a22d5c9c271323a8c05d41733322723a6ef4f532fa98a4afd5b86aaabbbeeb9eef3835066455799bff5882fe16be859755d0afdb97826e4e5acfc20a52ae64540acaad244f1112e4e7e54440252b2149a12b26aefec0655976560024227bb8e227a8d03ac79389ffd313420244b89ec7c04080a3926c1834b2a03c091d1ced970aeef723343ee4c73700e513f92d60e368aa0efe2ceb8db2d4492b51605ef56947e9572a1f8fdd242f2ca79c2e5e94d0af5a2df05b9292022d14f50d1851143a01208a270145a0b04ae158b99179d83aa0ad162a412ea887564a0444fb2df25d219132d6823e90273120ef815ce261580269d2bb71438ad84050a8b91cabc0a03070c088bdce5ca20ae825a2574dde52208cf9482e0000 (by decide +kernel),
   replayCase 9 2944 0xc2054c82bd52eef0c492a77db78564a1f02412e24216077a8418ad2b982d5f7cfa1cb3364f3abb4920bbe0e4dacdb388ce8688583848d727b5292ebe4fc9e915e6177c8ddf6de1593c9e020378494744e22d14239678595401332492d472cf07ca9c9c1242a58c9df82cba8ee8f42f1aef0e26079e9e14f9c0c7749c2b43df7cf72ee8f3d10237c3e7647794e78da8da586b3ebc5da0d83d0247a90f8ad1a289f3a435834e9a1e074d17cf7b3696938a8eab0949bce80bcb7cf353406c934be7d8a26d2ac956701a4549750a337950c91ccf0d1c9359c2b3392af484974e849396be030a4a3cd0a45e7b4a158364cf8c8f79ed2c3475bc5a05a914d36f3b84f1d515dc2e66ac92859ef166f8174729ab16296655a651352a00155944a659d0bf5f515e7049eb4014a73c68cd28199962c729e8950b592cb08e02ccd4208e13a9eaaa2354d10fe8aa912722d4f2ca68321282aad7d41f31522ccc7319501026510b54950811ed6392e9b2b21a01e6cd220000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c119v151 : Both (119,151) :=
  ⟨replayCase 8 3826 0x26c2eaa84d80ae782751e2c9c78278243f9ec35f2aa2bbfe056e24c57da9ac7d045945dd04baa0846d08b5f40d21023c07804452e7cf3316358f3174a98d50c7d6ef7de43df774c7d21c2bd7df90487ebe12d084945d2534e6d85beb7702b4c40c8b535333cecfd8af7d6aba6b67e47952d4db90544e9c9136a936e8205b974e4d9b7fb17df3723d8747a9713cddc9bbc0a495218b943ef9f896c564f91fba6270a3b72eee84227ee099158de37921a09e56e78310e0f8465db97f0b6ca5cb56dddb9e0cc6bc9b64a7582024a591b97c9b3ac7ab022551599ae5ab826e7dbefbe548f6e5e099f2e7cebdbfb973e02df2eef63f6cad1eab128515e00ba3876c7e885ea9028ba2ed5d8b9f7ce47bed6ef1f72de8dc9a4c99b29ec38941c592a6aec99c2c4e099500202fb3f5cc135648b5cdbb9536e654d9fb4dff55f951e104fca9e3bea1de3e4d82316db936dcf0d623b15316c347b6eed87164ea4d8026f1e61896b9b964b256ef652b9b24a9609025eb1a7e08a28a3ca999e49315071e31a8e77831751f7314b450628972b804f2b1363da2ba984063bff4cb4572e699bcce8f8d9fcb8f85d8fbc88e98fa9f436031f4bb88ee43e2e7aa934c7cefd5cd15605a6647d3325531f0b7cb67b85e7960573d6620cb09659a61af3748773fcdc0000 (by decide +kernel),
   replayCase 9 3649 0x162bec973f1a8abc90bf7c5196fc284e9db9d5811453285e889af12158656d2f4634b78edef4d000a338936439527996a80d90aaaaa830b642bb4be214a01b4c976e0998849747e76f3af43db23c5f1e659aa747d604a312a3ab06413a637bf22f0f727f1a7254d5393340668cdd3c4a92a662224ae999d247be7c7293381ef420ce8f6747e07d58fb95192bef92edfde8d9a3f9bf03a84b7e47dc8fe454d370fb3c41c07c8aa73b5027c957a00e33c9fc3928aa0509e3b9b73edcf96adf9e1cf79a813f227901d042cc57dfbde4edc81ac8e42a98cd09b7c6d494dbe2e8f0880b1de52f22ca92a165c7b6f25f9a494de45292f1b4b52a5256fcac5bfec84f982254c6bcbd2a4fb9e786b82433102cced349580e80ce56fc27d01c557ce8fa027e0498de8c897409f119e4a025a0bc281a00807942a42cb2ef962f442824bd0cb12550007b554fe665485727ce89352bed0f52eac8a59b400edcf43df41058bd1351648602507a954d01dea0b17a297b9ad5808b9504cde80b1b201c4029a1ae3962db4cccb02795bf62f9b109484162bd69a74bbc61d3f7608164afb6350eaa65817ea5c19ded9089cc612d7c22b1b21a85870c38a7f5085004258157c189b743c8f88212857026e0000 (by decide +kernel)⟩

theorem group30 : Group batch30 := by
  unfold batch30
  apply consGroup c117v155
  apply consGroup c117v171
  apply consGroup c118v120
  apply consGroup c118v122
  apply consGroup c118v152
  apply consGroup c118v154
  apply consGroup c119v121
  apply consGroup c119v133
  apply consGroup c119v135
  apply consGroup c119v151
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c119v153 : Both (119,153) :=
  ⟨replayCase 9 4509 0x150273fe8eea1f90a95efcefb9473fcfefd4efb64ca0bb8d4170644a51cf73f172658f2b98fd43b4494df31df6ec2f8aa8479779e8fa2ff95ec4f0b696da72eab5da3958387a0635e64a0970cce1126f02c0e82d2033b7f7b99b01a50fd80304f0a4a55163cb281432f2615d170b9a0eb550189ea847462e11690594116689790d2da2b0f66ce123f9fd3d2ce57416c14a2f3f8b71f4b616bedf31b9ee1efb3c3f959745763bfeb76269afb429a1b8fdea5cf29ca9dc6fbaa25058bf98f832c5f3a0c16ef3044b12fcc7f1558bf61edf4a9dc6f98fb5e0b19d88f7b5d9c6d4d68e06362605c6df687cdf670a0bedbec525ff26057061b919362746d3536d294797626c62798ccc125563264f7df9162635efcc84bdf64a54bbaf05c22896c5eca4f32a70b4791e15810cd32302a0949765d95184277dde16156fa2b566bdc86606e24ee2f194ee3f99fde7e24d7b43bc1f33fbcf96bf45af755769f94b73276996dde4390fde74a7c8521ae3d80bad64a76433a49e1e7493cc968af98f5f7eeadf6d8f07ffc7e15dd91f067c85bf3dc69fe4de55f9bf2244b64addc9b7dbac7ac694baac03b99b324636f9006464a64ce435e7f73c133b664fbc7e6fc89f156640240cc3f31eee7dd5dc69ffb0b326abfe9b2dc86f0f98f6fbfa6ff5b95132b0040d1e29d938f00c578878a6bcdfd7ec79fd0cd1295871b6661e6372c5e99c069834cef04d3b4ec6991efb6fea786bd846b3806331cba4281841c89c478c282027673391987ee35069979154c76c76584c158bfe0000 (by decide +kernel),
   replayCase 10 6593 0xcc116ac904be523be80fd71702e3bc860527e792d71d6b2a97a043901ae014b290da8f8500dd407a0679d8aae90d57c72b5ba496899638680d522011e1ea20659671995ba75bb804f15010e40b1e140438f4d2970801850aeb7e7b695c256460254080e39e7ccf8a8672c20d4314055b755835b48e0aa8700831d9c554b28e40e2479000adba2bc93b8c52d24aa95c525dfc0a202ab3f10ab1c5482978111c3c5df1f011700838524f4a88c670158058ecb83d822025a48c4c2921db692b3496584b56445aa1a9d341c61dbec9d4f932a7d4ab38a9d6414acc76e8a554a81134d5c9f4e9d356929e70c404bfa1a9120e74b8c994b3580bb24f7190159cb8f097018cde58e29d207602fa0da8e231a386090122b3186b329ddf49b26ca74e2d2251a05aceb2253a87e9793ee8ca8338018ae9d282636839b29d0d931ec28dc5a4acc6f0a80a14cb4406a154276560d6e555e09d2f59974bd4e757554d750fd4f54a6ad605acd52129da7513ad712b0390d3b4b566755244d576447a21d96d5ecad3a4b8d0f92e326b08889fc387f0e4b81cf61b2a5971553b6842e3b0da4b75493c02a90ae2dd4b84dc77901554b4410805485513f2220141c102405a44dab025129d32d4a93537c9a5952722a4d5e15eb56bb8f9084d72ce80108859b0a462be62be70c10ac24c0561e9b9b88a926955c275e02a74f9b8086fc92966ea9e4ed9aa99d586e5bb252dcbb78420daa9a03e37e58c4d0ed430ea4a30c542a31244e846014b642a86a1e41ed9e9ba501c294b30a72ab00997b66c1ec30f0ade80c0ea22ec5041971a91e4ed38f76a88522d5a9cd5c4a2816efa114a36b499994b8328951473338a44971a5c970e3da973dd0b9eed220d516b3628d51a15ab8a14994a862ce44b7536fc9c15142a813ce9cad15ba9c88a9c71291081ab55507bcb942814fcc4f75291bf4722a9140288aa9f0a6c95902abf22c3e8630002d2125cae1aa0aa8e1aaa143f43a019c89a3484b6fb247350d7014181a550ca93a03b12a02549d93a9d69969db754eadb9744ec0d4209ca742954281304eda496922a19ca862856285ef81f71defbd981e9d54732a153dec4a78c2344a5a6e74c03a6d22ec0a03d36b0edd542dc1488e652c3f5395be1e9d10d920229a00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c119v171 : Both (119,171) :=
  ⟨replayCase 10 5461 0xcc5052b269153482a508b4c56c6d8ad1117258d618c69265f225ee19f7b8851b7596279439a2cc00640f1e26b12f8adbb9956d21d9784abc14aa0ba20333011cbdafef803bd3e1be308076a51999f1337ed9fd8e5951f05b4f63e762277da56952df0693247aefe1725c3b164ae64dc13220513be78f9e3c69ab9180064459dec319a777923f44e5e63c5986e666020c4f9215ae55958f38f3d52df7c4ef00143fb640577d509ac90498c38c3f807d40794aa8377b4a14876482648dde611dde05f677b0526155520923b22d2500a1c2a41aa576ce37da3d951f0452a809020cc29a797a662bc017d140e882a32795425be25be8f5e127ceef00920fc10a704619014bfae24f2a25f0b166f83cfe896542bf7822df6802f6116660e3153cc24c2aecf30abcdc5564a0165454b1e386bff7145445f017ed27da9ba9ce9d960a8f8878eecadf783a6006604c0f89def5f8921e9521edde55eb37f852e0c7f8ee265780377b8c22977f00642e03be9c7bb6e74a0d6cfeef642ddee30f005277cde3814aa41de30f3e2fa43d0f1666fd8eada7d9ac63827c4fba4aaa0e088fc0addebe996a1e0cdf331552e24bc9332af2258f269f576e6ef91e1a528ff223ca3d2d4d332b1e0157ae4f77da7b7e27830f85987c2cf505057d58842445afbac460a915662995acfe406eb6523dcb1452cf099a8a026418c6f8ab64aab5251e046b1f90186d56a97738606084e75618584e66f0875f5fb9fca0448c37f088519bc3a016483073c8e58205c8567095db6ed5273f945ce8072d5ca4894aec58244b16ac172346572ee01587826dd8cfe0e0561de1be812bc3214b6177df4a2b2115deef783bf5f47c0708efff7382abbf58d0488fcc209e98a09fa9f8dfe0fc01c76c5379fe8f465038a55718ca60600ef78bbdfac3c682a3cb37aa760504edf3bcb75cf7bbea00f77077d0789820000 (by decide +kernel),
   replayCase 10 4665 0x1130922cdccf2506e0b7f0a3316327f2a2a42149b213a5f38a473724c800cb85484f1982809b89db8b42dc8a9f8de74e826e78343f3c5d4704d0eae871325e54cec78770f3b05f60548ca6c80f559ba8cd38787fc47fff34206c71c548611fe99c4e376f1aa544cd58c2589b9bb344812f136924f7e127eab807f51059ae689652106372cd98148946fe1495e932ab3a0e578edc05c06896a32bb30c02e15a0033e040bbc2c05de5f93d8314514bef3517481dac7e59d62f029adefcb3f2c882fbd2460d091bcd813a374a512a9e5000992e3b0c4c12cbfbf190a5c30459086c4e8662ca1822612efdfd00cca328a49789b2069228c077ce92f8be744981b039a069322f28618605a406b1fad0afb155ea3ee512b5a804fb64e39f6733b6d676ec6d5ff74089fdded435aed58aa02efc452c92acbe8e0b543f5c5c9dd052ec05f6cefadf99c86c332b1434495bb0c9592386fad31cd27e1109427512cb05a4c349d08706938c826b42ef16b16189d140f1dac0655939f64c1076e93ee30b74421c557ca442282b8443ce2cfdf0832cddf2c0593887975f6dad99ffa6edaeb4665c7db3a0d329c9da21b0077d587c564789cccfcecc1ac135882842d1243e93d0f879bff8c02933e6e77c6537672bbe7512c173ad14c31686afb50c512c1721773c998afb9fb74731a1f4381dfdcf23c5dec93589f654c223b18522e679d40c31ac589d18030b00b28dc250eccd76dae198b25164fc0f4e1056e844216515352ebea89dbaf016f5b327ce5acccc282532030c6376ae2d0b8601fcfc2c026ab84c6b16e26f1bb016e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c120v126 : Both (120,126) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 2850 0x23b17ccf0e987efe48c01d2e4124e9efeeeb98039d2f6246bb77cb5b0e89900c09279624097817b0b380240924776edc6b62d490e6978a7f23eb690249d6c695d250c90ce19d24e821749749453ee332433aa18686327252681c34adc7853490a402187207bdcb303dc275db8b7e68903abc38ec204aedeb6b8b7cbdfaa0ad450d364e83bd98c3c354eeb69975872106e097c289481c13ef740461066ab6e44908486234bad31b9d24fe469749243c812675a593f1ea43053a0e03927508c90ef8f7c7a3904576fa482975a5bf2ddb496eebc3aa0def7b3384cb237cd2a51d16d2d4e9c72071d16e9a918ef34290e91efa210053a852c71d0efcdca11ee3a38744ef7829142968b8e50116bab443863f2b52cf720e81b505cdd8737ac1b17119d4496d745db170e92d41d2302d7013da601649f7a1c496e2e96ccf62481c7007650340cdd788144dec100a47ba9f372c697a49ae31fc8083b354f5e5032f00340c801145a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c120v128 : Both (120,128) :=
  ⟨replayCase 8 1927 0x606b934c4c9a13c3e1e5205697bb965453ab2649e8f84254de005d75926dab2e8783a550e1eebcbdbf96526aa1eb074ba32841114827fb855e58f5943deb242b8c60ab6d724040e205405d325fd8172babc15c5f2f0f80ba6415c6749ff2ce141a197892995b2ad873243d5d84fc3ddc92e012d6e0887f24ebc3cb325d02fbab62faf0700004abad4ca9412792e9baca99c76925f72505a5921dbc2d36b0cf0a96f123ca31d04b7d0da4206db2f25864adae8043f94fef61ac5f03295b2129c6d4156d034b1de5dac79d2e66fd04692fa78f6bb23f34ebf6b384665561108f0729acefa87e5f3fe5f09fc8ffb01152646a0000 (by decide +kernel),
   replayCase 10 1436 0x33daf57f29200f6a875c802afbdd49b00c87dfbee1021eb2f7a6f2fbd35ce9264128b4ecb941f09e199459ba11bbdbb2fb7e0a73f214672f9d10ecba24554a1a077b53429ca1a9f43b2f4e173e239a5aa21a3894c21c8fafd9eff59a2442f6ded6a8b5b8ab2594889a4c28c7f0b6d709842bf49227eb3af4fc608593af564bb3410a41ebcacb1530b75e04f99cf2d0cad771bf668f45866de74180a7926799edab0d8ba499f7e876da51aefd021ac88c5f20d100000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c120v136 : Both (120,136) :=
  ⟨replayCase 8 672 0x1e3d0aec25c56c24c24888f397125c5626216c24b1cb1eb00ac2226ab95848f584c1574170a48a213b69515c5d9644471c988e58e50a8af2903abd448e2943b165bdca9e70848a896e03a24d1341389fc42d5709e0000 (by decide +kernel),
   replayCase 7 242 0x305444842c360d8624960b5b0c491cb20888a14ddb9f64c64e810049356420000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c120v144 : Both (120,144) :=
  ⟨replayCase 10 7986 0x22a7a9f147578c01c54da4306acd59520765bfafa13bc7b090843d5e30fdd817905b74487d9bb2c846640f1ed71df3ae02efd564f10a0477bb5de1f34cb24df3b1d810960e53f90c394ddfd96ecb6ed86fa57080de58061effa304ce4afaddee610792804c143276ae1e1e4a180792bfafc6937e53ca600e6b012c1bdfc7b8a815dc779ae6f95f844154e1800472bff1db06bcaf7ffca30e2f79a160e9a8cc75c0e330906f2be84df38787a6abd87abd1d7b8a096080000208468af8f63340b3466b2a1a4e3809e1d101cd77b700a6f29bd36cf2c541e35f7f949d4e7dedb6bb35070d9dc55effce21fee2b6bcd9f61db5cccfd1e2a933822b082ddab563062aad41aaf33628f1eba628c30e8102119e9ff18572305c657053f5586eed4df8076c55749bdb46833fec3f1841ebddcde8d8a76c6bcd918d3f24b21b6db6d1a40fe09fca7cbb1a6063fadbadaf15abbb5effaf7732e0dc18a49d4feffaf7dffd4feff932906d76a4007802bdce287ee6c0c7f2c5d7fc9fd09b23aff14ed2634ebcd7fcbd804187a5b9a374ba9ff735b7c61e51b8ca8e34257d81bcaa49977330543c4af7c61b99d136d796b1529d5ead3c9ce284687c6809be36e139bc1b953e531a8756d21ff7e88419da1ca3a7cc2dc2744521e121c683f23cf9ca03cbc79fc26af8c35d409018df15149af1812777fbd1b014f2738a1c263b5fc7a3c37e551e52fbb071a6a1e89e46b3ea7b34b1a7bfd71ed20c20ee63bd718fabd7b6bb8f2f8f6c61f08ee30c39486d9005ef9da70d9e42b918438a0160f81d704c618d0018d3c69640107dd20006bf91c38a171e285c6af81fc7befceaf1957432f157eaf5005f032e796365e368d973e3f2a16d63fee90e4b2bd5b4827bcc9c464438a79de622b65e814276834b3f36d830fbbf0cbd5a17fb5c8da1d5d37ec831c15ea5f7da683be4a75ccd999377a1a81d5798d0d4448775fffe861fb204905ed0f43db41b0085ec047fdfa77901e308746dbbf50e8f94a1ef1843bb630f43cf31c7f0f783f733c2d77e70078cdb4dd7a2c7b6180086e65800d17d040ddb257f0f2006cf0afb7821d9bf3801de4b076023477c69b98a95e68580f55dea8209f717f8ec097fdccbd8131a09f00af0e95705f341741e773363ebf88cabaaf9d2cf5efe91e68701c3aaebd800f3796db027f26cd7c650e934b43aeba59b66b03cd0269394a34f8c9b1f0eaabcd0862a6d343a6d900f568b5d5b9883cc0aed9207f7a3f44ddfb4b1e2fe1bded577b579022b8d380d5b6bc0715c68aa9bb9e3d4204bbd4be3df7e2e57abc4af80a1c26b9729c97afe5204a7d807a9e3d748757d9e6852ed907b2befc5cbaf65efe9001874a05c93b936c9798b032f5ea8bdaf1806592ca1f1b950859e3b3dc260000 (by decide +kernel),
   replayCase 10 4555 0x44ac9349c83518eeb92ebc6971d9f7a714cd1338f960351d946642cfe087696aaf3fce955873dd7189f97473281efcb159bdf5c810baf1a67b9b817cd9066643336e1c3b1b567548665263066ebc69d9ae35cf7ae70f4854b630e35bae497064a5abd9d28666bd80d74453abd566973c699f688f778f1d9efbf9b7295bc1fa1229f0d48147766b1dd2cacd4ab2f17dc694b6056634c9aa7b35eefb2f81234b8c184fc4f6096ca00a9c709c711b57943426da962b1c69e35eaf6436d635ef6cd1c403a4636aadef55e200873ef81def1b04008d011b469f908def4b3ed5eafddcf1ec6a9cc6190471a557e3df039403020f7f2152de07280008d37700598c2f77b8e35a859833dc350f57a120280cb0f75410ec6925e2d9834d66e03da34a8545289cddc0720d0332bd9ee52edd2af78d4f7b43f2015eccbde41f25546f77bd020648f7f1a9232bd5e4ad1041bddef1b3b5451edf9899aaddaed65f71f523b31007b021db06f2cb74b4a3d9aa5891fcd4cd22cc3b31b31c021d2d039f553ef2e082529c305d8884f8c2c1d35a6ac1f06b2a781e96c664db11d224f183df44d4528a78ff03b2a63387696972a12bdcb0b7dcd5a1aebfbd368623ede2b48964665f6fb7ba9a26f2e89655663f77e58a52607dd13d0771e1d1b30ea72357ef28e1991d5d16aab1a1637dc79959258258de40996c7766a1d2597ecd69af1ac465d35b56a78f77715ddcddc1c84cc8418d81783710a51b2587777014be83c3a385d2c5561df7e591b23ffc6659d803eb3944af78d2a3ca640d0218d480000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c120v150 : Both (120,150) :=
  ⟨replayCase 9 766 0x7b55131c74cfa76afc0d33ccf818347fee6d31e6c99c4798e0d93ed42125fa57bb2239cafe9573b3ddd9f9c80e57b5627345188112c619218af87a0235862b4c4e77ff4081f020e1815c15c8b9ff91e48c52e4ff9b76797104cbc21c9c685c300000 (by decide +kernel),
   replayCase 7 381 0x3daa898e8045223a9d3cc745223824b99a88471f6ad631f518c75ed4611046798709b82742f902135943e2c9078ae09c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c120v152 : Both (120,152) :=
  ⟨replayCase 8 2141 0x2582d69e50a7a2ac4754a9b4754951a08a188e23c68f1a0a1a92d8d8f61258ad5fcb77fcf6bf04e00522397cf5d15ddabae8898a65725327bc55be92843cd57a78347756355d1f23afd8f5cf5e8d2670c77ca4f162995d13c3b487ed2505cd6ac578a566ba6a8d5380516be1f5c4a07f1a3cfaa55ad8244f9ae276ba694a09b3612dc8fc8fe8f59af9384c2af22dc65116cb3f85cc6da10c219c2fad3caa976d4eaf57c8ef96c492f148976184bbfe86e9bf299beac20b28576a216ad6a36bd5f9d9debc34aa2f0deba8b4eae8c0a665c28af714fd10baaad50f05df2c6937cb0bd14c1175d65e235924a2b597c91e8f0c56b851c52812275e4b5425e6b7cb1a0a4b6cb35d3513ee9f3b300000 (by decide +kernel),
   replayCase 9 1168 0xb3612412f5e1fd04ca4148410861cb7176d0d2e7fbbfc3fb6c8697aab890f106bd06582ab00ffa1d8bd8bf31e20f31845a5c01eb667e340ddb0a564d2d8b8a42cce8f00c381bb685db434b9feef1051ce0507cd24f7fa16f007b5f6287d8a8d9f6baad16aa787e2e0a28b503026455d8baf0339316f1f7e1f4a1a483cc620242637599dd620849158dd60c9e461884ddbbc40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c120v162 : Both (120,162) :=
  ⟨replayCase 9 1610 0x288f57d99336ffa36dcd6e6b0febf0ec3bdd1a78c235cc13933cbc7a9027730973077c9ca4594d74323b6725905b7b35c95da15c425cb971b24590574241905c96415cab1577c4be303d5fde065d7c3f1b2f1eae65d0d512bbbe5840ae5c941329ee514b02390cbf0312e0d30b840630a6872373cd617207225970c6db4c23b7901048239005ccbd9010c4cb9818f9c897df05f54395cf58f3793753cafe4d96022871cdb872bea8995cae8ac05e991560b96090472b85ccbcf9da55d011676f1e94f72bb972b96e4ac0000 (by decide +kernel),
   replayCase 8 1533 0x1447abcc3c722805d1c4022fb34c3346bd9af6686f91be21d8a0df240d4f04c34862b5c6d58519f1ad9df914d1a816dd1305eab050f1eac13d0d5063ebaaeb091f2e6a8378be5c4426c420c09430edf9840198493305047e2a7df631621cacceac7d9a6c0acc8ab8a70f1322176a00cb2b482b33059469c8db541b7c3dc3a2d98d66a58d0e6a867ca1351e7d7544844ccaece12e5fe71c2423e65e18d17a2e6a442b00f16bfa18c0cb4bd9032945b196d2b38dd604005bac2bddaa2d6c6b352c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c121v149 : Both (121,149) :=
  ⟨replayCase 8 6275 0x6c9ab349b0bbaabb66056d199895524b56a9a79617c06c2d0892988e02b278b9d271b69735d3897895d01668d82d0bb946c835ca508be1b437f2f831a8d8d47a8f0bedcba7e78d47dd2d4f18177cf173a603d5ab19c3e06953708b809f47ef4a8091937c082a77e8220a89bc8220d71bcb888b57cd2088134b44d4da21c78db386897019a4a71749c14b050f1699f80505e0dcfca4ec9e0b9345a27058947e3f311747bf33f098527a431f417b3c142d506037c10977f40f24274184c17016104b7012305c0c593efe1bcb3ce783d240d5f45593ce10826ffbdece8b01ec11988464f95705d37a565de73a338cb05a0b06161852929ee54310b08f56dda954a9532904ab2c9ea7e790deead92105c1d59540c144b381483c068a4d78f3b24f943d3085335b02115bdc0ef42586daf73878a7d303a896c00a78b58ad9d7fce3b25147f98e005b3ac5d422cb02944e2040eda15bc70b7cd229e93c17e545790c1cd129a7c9c12ca7c5fcdf46a65d3dc9dc789c33a70b08fd5f70fc85dd24d4bce0cfdc78e130855ec969c534e7673bfbbcf5029a342b3147ad9971727cd89b138acb16a2d11a239e717b03e75a3d89624bcf1982714980f29d293ef34404b7c2822f8afc7113886e28de75cb508788238b92efb93c868700f83276846008698e7c94e0334e600c2f090580bbf015ee5614f89ef4a4d2580a0c14346b1cdf8b9885602c018038398c36262698ab4a59bfa8b1edcd9ee83cf1a16b4ab753e3de739f71abca8dc0741dcdfad622e798aac63adcd08d5f8d2e77c5fdab2fd452afc229152d4e170b63d5a535a374e7fe737915e5b9d01a0b6558929c537c508725fb52194fd30e131be2032ae935230ad969753c47bde9aca51a9421452cdd33c21c64a2d5b64657ea25134e4d7978ca4da351a1144f56a7f517d45bd37c31aa78bd57557302693af24aa9e359353b379171efe3ff324493dbac49115f06330708449f3b774b6cef859bcc087b1a76e55b3526ab7c2229a6cd95c56dab5d75030029960b083ab10b68c309f0827cf0c72e7d44aee7a1d9c553ff0cc629c32abf3ef975637383dc0f9da7feec269708182e03cec0000 (by decide +kernel),
   replayCase 9 3448 0xb059810f550d0a395a3ae9368fea947d30a21109c3650f4c288203d98bd51771401b5ea38080c655114382abfc10ce07e6ff15ef87627a33b42cdf02d6110f873a32db7145b6deac0e5ac9404cca564cc01c20a33dc03a2b1c1d97bab353a20cb301f04c159d80b7b05eeb72516b25003526e3b0156102538a1ee3d0558e884197b8c1822bf7929a4d9420acf825efb10dabaed0b2229da04206d8c81cc19f38391756778db21cf0871432882f567c470104e463264a7237e5aa3e1a2fea52b25ec9352f3cbcab8e2866aae23cc541e095331335821d8a04e49b367b56ec4215ca8870732cd9eae008c43c5167ab740aa56fcf2732cdade58f8eacf0106a7406db69d577a0a81ccba62ebd3518d92ead4258c7e1f4c22cb7e8c4588a31ffc1083a039bfbedbf6ef2cdcea84290e8c962f8305750d07bc774ba1669756d1474574380b45a10a639a18096939a6aa3b1fa05642d8184bea2e68ec4959d1e6658f2277b4ac070397baca743c16f5c2db7918349eaae87e8c631fa08309e62c125e6f2b6e7d4f6119cd00d1f4868ffa6442602873ca50bacab2ac99086b219591a5e3e3372a462b11305c33795932111b20000 (by decide +kernel)⟩

theorem group31 : Group batch31 := by
  unfold batch31
  apply consGroup c119v153
  apply consGroup c119v171
  apply consGroup c120v126
  apply consGroup c120v128
  apply consGroup c120v136
  apply consGroup c120v144
  apply consGroup c120v150
  apply consGroup c120v152
  apply consGroup c120v162
  apply consGroup c121v149
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c121v151 : Both (121,151) :=
  ⟨replayCase 9 1373 0x3e506d41e3e95bcdd1864cb53859d78cb275c8f19f88b0d7d5eea22461e6ee10ddfff5dff5df31d0ff3b34f8e630f19e4dd946962dd28742878c27c75c98eaa0ad4eacfabfcdce9a8788a30ec9461a605c930ab2580dd3b316a683f37460f1d9cf78a9a384baceaeba9777f4a7ced41e0ba1e0b93245c999e21bc9d933c6ceaebf4aeefda3f9dbc6df57baeeffd5fbbfa53eaff9db4ae7b7c3f97a1d7bc3c932cf24f16eefba0beebf3c7cb40000 (by decide +kernel),
   replayCase 10 5960 0x1f283aba038e3122cd9033c8cb25e22c98d169d5a2ca3669a3b7f5b71f71978bb673399c876f722b4c218f77f73c3647f5083951b4d636c6cb131f20f20bc4e386b45131adc64b25fa844007eb812931f20c2628063ff510d6025f1df6f71fdc6490594f925a9ba2b637eaffc4a89ecee73a0f81f4ad49cbdbbedbf478296c8b9e778af0fd5f772d4ec6f03e10f116ec74576f48d1d230c4ae8728442609af9a33c71fe444381e8bb1b43ee7e7807c91f8935ed95ba69a1beb7d88e10b53fc3d13d0e65cf720a1ccb8fbcf0ebd933c3f437c91ea28a39972be3d75d2da18813e410f8bc18f509ac5145f0ace6011a2827a8af86e2bc453013cff34f872b344f06e5ef6d2d2d0047a0b56eb370bc4881ab30dd5592592fe550731bf95417c45e322286a460fba18ffa75652b384c0ab5aebf609926f51a04e6251016f41ab34bcb1e7882fe2543def41a730dc3f74fd5fcadfd87986f8686d0d7c10ffa2f375a9f74d8ddfd341eb36eb2094182d2dd2c925d15fe17688ca425bd6bb475aadd3bc1b744d5d5b9e9d75b723584935481b8a279ec521691a8884e8ad88f3d10086c41f43d558909531905af29e94d7141f572064af2a157b4cf7d3b692b2efe2c864df19f06c5195e2841de0470f7328269cafa188034b595f955a686ddffbae5abe1d3ad0c87627607e64bd00bd3a5fc44b4514b1eb696d2c6830deb65482d58d05e7ad4948ac2f3c03c4556114e670657d05f326c56c43a990e545aca76c397b41ad35d2da0bd45db022c04084abba74c159e58cba7767edd2909a2768e96cb08720c9410ac4cb01e8bab0f4727595b288e86e653eaad0c40d931a41268cb2bd16ea0c210d496b0880430d5efe81c7fe1c1738a8d4956202fa1a4f241c5b11b342e41b74a65b0f33a2f2e8aee8d5fbda659202559f90c884c79426341e296d5258654d35a916343c6acd2aeb4b192e65365679f03dba75dd036cd2179bcdd95d2fedcd0db54b1aba0f45232dc18d943828958a1a5424f3d563a5b0811d78e3714d9426569c15b8b95bb840000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c122v148 : Both (122,148) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c122v150 : Both (122,150) :=
  ⟨replayCase 9 918 0x7ca6d667cbd948e398c09c375b303bfeb221fba51f6665299f09374437ff2f7d9d281a67c52d7d9a36bebc3252831ed73315b5ff3374befdc1cc251b3559adb33bb291004eb67743070ca16ab7a3c4d7b5b9f02d5ac40a3fee07b5e670ad6cf9679d43daafec7f727f638682b7f630816e716a0000 (by decide +kernel),
   replayCase 4 79 0xf94c2b61246676bf74a20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c123v147 : Both (123,147) :=
  ⟨replayCase 10 2985 0x1c2bcc3c89d54d6c89e04f73b16f09f8c48f1a22a4073e73e591e446bd3dd63d3dd723d34100364835e3cdb20f30fa364caec35fc4a068dfbc6d460ee5f3cdd4aff3b43cdabf8fc004505c0bcc67fbf80bd39ca5ca47c3fc3769ec88e16d80bd0285790f2ed80ba1d73d3dc898107e8db8c4790427927790da351e9afef5d920e8db0495e3cc90f05d57203023aeab077b00126ae20404c7aebdcb959d72278bf9117756f143519024fca5f00ed046f5c8f6483c89d7202738c7b939d507ee448f50277ea81995d57af0e1e42fa1b227c5591fe86d94dc38f5793fcaf5cc673113bf3b7dff77ae795d06ab9d0f74f354073b8723bac678a8960aeebb7e1a809c6d7909ce95ccc413cee9e02e45c882140aa505e9efcf52227af87bcaf38f527523c786fb0e815d5e77e9e7780a522f0be9eec3ea441700175e4a2940874f6c7f4f2f1b4a60afde7d3d96fb0c8b817f1a03f1cf7f7bf08b800b97aabf1cf7f5913cab8172e43a8c0efcb7f8e7bf8abb40017020f3b3c0000 (by decide +kernel),
   replayCase 9 1497 0x1c2bcc3c883b4ecf555229f2235e9eeb1e9e6781e5c97386c769deeda7466bc075cf4f328900734ae007000f620302065cf17f22106166a7bab55b76670e441900d488334bb5257f28b2820c800842fc85d3c4185942ab6ecf2d74f11067b0d9ae014bb20ae1f6af520c13914b3c26fb04b8af3bf4f75214807b4d702274f76183667a9272f1b15f69e7fe9e06ccce5e3bdbf7da7b7e3057d2e6ccedfc37a6a4291805ad3a79905225a4651291b0ec8da8b223cb6ca1f8e40805b5e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c123v149 : Both (123,149) :=
  ⟨replayCase 9 1456 0x1df04d857f9efc85b2ca78c9d6eb48fe59df7bab79e4cc6e4930979e7fc35dfaf96eeacfffd2c1c59fcf67655475867e5b37d1963d82105beff73ba19875fb9d5d0b3faae9b12d8aadcd4d857c6d22c8962eeb29e327c3add69fd8df6637da47bd7bc1c2f23dd6bad93247b7ffd89793fe15de09fc1fd2f3e91fbfd2f3ec48c72774148fe2ee8261fb69bbcf23b0eafdfa301f0ab04f8cc8ae94451c3df107c67becafdcedb42b962f5e99fb9dd7ee757783e15614c2c0000 (by decide +kernel),
   replayCase 8 1240 0x1df06ca3ab19c9d18e7cf198185bbb436adfc1935b0260406ff2726ebdf72aa0740306d48a3afb3b7ddd1d142b7931b924c6296aad85086eed2693a3ab155f27b162f8780a73bfefb4c4c26a73bda7552fd46d98029e02fd1236e13d5a478e29133ce441bae4eca08c6de9763f86b7538f9375f1b7e12a2c0c58dcd189925544a44cb665bf86b46bfc34b6bd8507e03f1b3a31fbec09610608e3d2e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c124v146 : Both (124,146) :=
  ⟨replayCase 8 1176 0xb8f36b8fd082e58c844e0a71c8e247f425f5ee771a91661c1886628c6293f0237eee2cdf09ecc1b09ac71b10e8ae3563451cebcb68e8a8b0ddce63d51e3a371afacfd0c51e410903a350482ddb9c6c855507c083e84310ff026c19b980c11e1bb6a74de3fce04fbb66f0db87213cf2b0d61a3f1a0cf19ed5172c10786c7fb839ff4f70ab9dbb8b3a018d3d0351bd26e487fc7c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c124v148 : Both (124,148) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c125v145 : Both (125,145) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 4109 0x19181c6e8a88b853f4f7bd89bdfaf98dd49e3b37fa26dd2d31a892890be2b2080670a001fded2cad3291c18c9994a26a1fb50ca6adeed9d5f03b93597da9130289d588d66b1daaf1fcbe90165bb412cd7ced4769a89e45f8aeacf20ec13aff62b7e470e2cdcd76ff914d66cd1bd9370c004b64eefe64e7078db36686f8bf8d38b04b7317478cdc0dc95cf4e004f20c70022b5acf1500116a212061b8a41623862c2077f32a9866c990ac8bcbd954134c79ddb342b8fb27eed663fc7f7156da890e63de1cd482d478369683c9e3d07b511c5e3dd03e15da29a0f03da14db791e1f9f688e4eca7ccbc9c7fc73554708cae093496173ede675b0466bcdcfb93fe87c172f931f89c6a21ddfaeebca8e2623cb3cf41dbea9353131fc9b5ae1c35df21b1b993783c9c57d5d5f7bf95ee4fbe15e57b610b3989624ad8fd071792a4d4cc0be24bcd47fd44e9b05b38e9befc0d2b3879218651b3770e84b878e4fe3731dab3803562d90d6e6a71cc1d10225083e4b2108b0c0c0c95d7648d572476ac57529a24f02ba722e4d71de9b3745f03901a1af366ac7f9a94156b5d20b79eb35449a1acde3fbcde7a00e6be39368330ef45e8854d66a7f41f0d686896fe6ed48f8fd4932d24995a896d577c243f9aafe686c7fa1ad82d5dea252bec9fc7dc33f853aa0ea0e88f96d6afb551ab376acb0bed4068676df7bccb56f713436ed64f76df7bcc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c125v147 : Both (125,147) :=
  ⟨replayCase 8 750 0x7caeaba4f8eb3e27d8eda3a6a7cd7acb5d8eec7276998747456569f2d34e3deb9f301f775d2cdda6ef5913a6bb8736e44ffa0d869f1d53a2fd3778fd37ce3969c4ea5ef5269e3648c9e2c9dcddc3c0796ae44ad69bfe83d37f1cda6b96e80000 (by decide +kernel),
   replayCase 8 1804 0x1f2b955757461870e89c4b9bc5b10b387563ef2c35c90d95c4cc21e40d8869d8ee48ec72ad9a31debed2b097eb649b3adf71e2630d0f012bb10ebb38dda742da67563bd6d904f0cb8c35c21ec355d1b30820459860db11ee969d8e4c4b21096ce8560cd85b102d86d8879636706d8870aec43c8ceae1b7ce3f41cf11512e02c65b621271dfbd88f7c1bda4d95edf3ecd8337ec66cedb11bf7b0d7ea4ee458f7eb99f2fb2be42cb49f36ece2a9f4477a7222bde9d8832c24a13fe4736621b05812d7e5a57c6793091be6bafc4b585cb5f41fe3eb30662bd682590def43df1228848240000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c126v128 : Both (126,128) :=
  ⟨replayCase 11 9081 0x6905786b2922aa9377bdf91b294c4a66977a2d9e70d65292724442f30493374939226e9014a3332f2c12ffc65686d0e7ae15e4692732deccd2a93143e000d0f7fe8ceac6dcbb24eb9eaf94d0fc5be1dd7fc3db5be47f16d270d6d6dffeac9a1e7c61c032275643599605e55eaf424978c92bfb4332a38861ac42b9649aed0a330f15e6bc930d435ef72fe3324fe60d7ecd258af34bcf48493998a8110540c2e5d010d3cec37cbe649c32522b2ebf7976a6977355e070aca7a0a9401340d19ebc9109923d7924f8af32ae5d03463ce0f864bcdfdab869b4a78130c489a07e75d054a3e1701732910cd3865724921a301fc402b4caf3584c2cc586b95f251160f29932496dc02f03e5528412684b21d52b0575845e528007962492c5b00927f23d02c435ca58ee5b410802901f072924a024232800af62192100648de61435d95dffd03b2324844c63b868cb56d83a99d63c1f64298492610844ee8e005d8f2cca1643f7b2ec254df2e2524aef6e46bd916c53adbadae3a3afdc8db2388657e15c3f87df1cdd2b6218b66779afe2652c0d735efceb7cd087bfac590d91eea44d762c82fc8dd6dafd2ba3c8db23c2bdbb86bbe7c2bd58baf15af7b22b46268721abdb607b5725601bd915a28d7e4ffcaf4bfb41727abf79b10f5674bfe2dd25b03f8f5f2da5f0def9a32013a5fa73a5f0f92f93bd7ce399790338e655928ba10f3843c9cc5cb4bdc8db23c2b16edb43095ecc4364d28612ccae58aa25bf09313d78330a83691192e4b43c2494932bfaf302c5d97b073e39c58adb2944f7962b47f7b45c8faf3697a47c57ed0e30da504f4e38c3c193cf8330056d3d735c5d801cc5db95e0cc3e0fd33d6d87dc7e2debce30ede3986ac0c1dce0c581839c1277fecee5c317d49f0e4a17d7c19684cb248165589a065992640e5f400ba5133014264d6410c348aaf5de6eac43f238b7def6b7fd22fa790d57aded5c1fcde488797bdaec88515f1ddc55ffb37fcd45c86b65ede45bd08863b8a6fa5c19c14d72a2b8a28ceaceacf9a3defeea86a6ff0a5c157ab26879e3b8a5b34eafc773445967fab2e0cdfbff6bec8786adc459685b765644c3963a2c8b6f0459e65f6643914c5bbe716eeac425e845d0a7abb521387a1e2f4263195ff882e845b755151787972cdebae85d55109297baa85ed434d2fa6a1e72b442924f502508921e4aa538653fc8f29a4b78aecfb0b24b4cf2bc5a86a1880b217866298b6edc31de4d91b821330b600924394e49a969381ad2496b6790575d70dbc0bc83cd8504928aa10aa813ffb954bcdc2f192abf0701e7ef7db6d7e929e7514a5c1d67ac092aac79bcf7a8be680bccb6004205de6bd41d090d15e7b999ad1b8b707f884561aa5d9203b177653cf9d57c8768650d7ef4378af10cbf196f54a10d7077073b1604938c61a84505b3324bb18704aa11869872dbd5ee79be2e73297f19b3f68766585649ad9c134f42a49e84065345c382c2e4973413885d052b90185f7b64995d18ac3c1d8c5e3801ca3c1d52c344fcc10ad81c01ce7e2be11c01e2bb1df981cdc52b983d592ffec50a34db9735b79b2aae28ab25fc2a0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group32 : Group batch32 := by
  unfold batch32
  apply consGroup c121v151
  apply consGroup c122v148
  apply consGroup c122v150
  apply consGroup c123v147
  apply consGroup c123v149
  apply consGroup c124v146
  apply consGroup c124v148
  apply consGroup c125v145
  apply consGroup c125v147
  apply consGroup c126v128
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c126v136 : Both (126,136) :=
  ⟨replayCase 10 5092 0xc1a4908d40be6c052c0502f9b02f6a1d1bb983e2b3b38f15bbc8a2841a84ccd99b401031778c4e0bbed29d37da5486e0e7f2b2baafe2299349107f94c9284148453d9afe908190412f1de565608a9db94e10e8fb2f2f134c8c0e39a0e880290d504bd87e5e1e2f1d1c343826d9facf82422d0249252b4bac4524ded14404486e0eb1250d22f9b115ca6b9c483e15bdb9b3157a1835cc93d1bce12487900124f4e627ff24dcd1f400f38fa1b9fc18a3bbdf37060f2bb4bdd5ced9c1c375c389fa9ec9e91878e46f6c92a91492766e4952f6bbd4010925f1dee73b24b77901fad3b2c4eff2b248dd9ed31ab1fa28fbde9c92601e55f2a8feff1f7cbe147c41f617f16e229a3948324c93c8db991358f53e67d85e3bef9789d487a1e9254926db5eee44bdd63f8bf72b80ce1e87bff1fdf075264725fc20f0f5720927258d0dadf43349a3405739b2eb9d286e501deabe068545e5a1bfbe1b9f384c7ecc7c707f48d8f0c923c90713a5ce39192649e979241c568c35605fb1c35ce124f4becc3bd4f140ec090148ca2909d16114c832480eccb24cdd602085d7555cb796ce8490c11a40567a924710a0a9347748f87471946524a43f66cafd3924ec88e5e9792b672486ed75b6ebf8ac229bed9db3b94457732f6e3115b3dd71b854e908e9d89c10471bf2e84b6f7bae506dbe919a3092b57df3543cff2b8031005caeb661f078776f8d867504905650704582846665a09cd93f843a9dfb92f30d04bac9080b38596d12a49c05d652c7a904cb82580baea39586448ecc2b9061c8a92f89e3e5c769725a1ac48b8483a7c2baef8d0b7b964bf72ad6dec7ffef514263584ef0a501412c8bb5a42084b042ef12c9186b2da4162004823879159ec225048c0460000 (by decide +kernel),
   replayCase 10 3528 0xc2c60cd9434e83926404b548249a26499244117a186e386c344986921ac84a4d5360efdbd808c921983c31cdd374ed9c22e45c58561612bf7adacbfbfdc5881fba4340a276b6464906023bcbef67b602be584b29c392b98594a6c1eb24a9d9a0e9aae084271804a0354a0e11925d944e32d374b6aa425b926fd80344d2c838a5afdcf94b06fdf205fb14937ed1b080a12c4924289a6ca192e923a600563943cac33a493b281c2482618529275b62a423b0fbfd00f6c0e4022bf6192421a1abc1c92948094932055c949316df3717ed0903ffcf2bc81ad95b43248a7408a74f432532c520f7fe6e150a39243e800caf8e693be619a02859f58694ca8492f383a480ddf91c207441c3cd1a62584433450281cf93a49c052ff478513bcbe73dbc29eb346d0bd90038f0a6d907725c5a146cbdf244c1d6d1902cb8e32c4e2ca430c5c0435b7ace40dd1414362792737983c25c926099c62d7e86fdf686fd077324cb8e014e9c6fcdbc688fb545b1589f5fe493492292649be77cd2304e8a66ce4a16c504c2924ee5819a601c929092dcc02d14924649258c76b2a90d24f958d623d91873e61c5b24d1324e2dc2171efd879010b8e85c7206490ca00000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c126v144 : Both (126,144) :=
  ⟨replayCase 7 111 0x8d24972e3d78682192ca63e9744c0000 (by decide +kernel),
   replayCase 1 10 0x4920000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c126v146 : Both (126,146) :=
  ⟨replayCase 9 896 0x1f2c7aa3ad12ed531e3a349324f5a76a9815a1b95295ca63a4bb5584ee559fb94c18d67d132c4608b188f65a82609996f349243493daaf71faa1835a1486a4b63ee72cf6fe32dd86220b5c060cdccb31f924926c44937259648c35b50a56587162d7fd833733738877490362ff3037c260000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c126v152 : Both (126,152) :=
  ⟨replayCase 9 3658 0x30e5758b974412bd5f2948cfd311605a14dd565ab712cf62ae3011fc73bd1ea7903a7240397064a5fbe5d2eb8f9701ce84461e204124d7e659f32369f1806f92baacb04a35c45a20a44caf9a9097d4952027f4f5069f9274ae0e3179d2d708b20aaa17a9e68c2a503e17457a983b1e05c088c92d9640389d5842876ca1e9249fe4bd13d2e4fd10377e697f4a731be1fd17fd5cef77fe922a8ba8fe5139b57e0fdc6eebaf60124a539202177aea10bb1e55ec0ba8bbb148122327364d19dbab240903a9e4126f8c3c400e46d0129cc7b58404a6498e63045fd13222e3900201870dc3c309001911785903fc40992c3b6c1057e4f172f24cdefd5c8bee943cbee95784a1244858d7ba8a10b9da502d749e2c835a25ceafc017c3e3cca8bf8776df11349363d7910230ae518cc54b4257672459a2424f86ef60790025d143900ebafc4da2b69152e5d385728a555590524957edc94f0d27a5ad10c6753e40ed915d025bc521618bb58746707cd2b28f91b6d21689c83c289cff7a9cd483c9229605a0a8472e6f2822f7a986545ca6f9d1d6db1b554bc8415ff7e660c6bcd3cddc3d222f25be5c882030172e5f722c8604e4946d0c93b01d246d501978b9757165d3044901e272f8ef1d84c0000 (by decide +kernel),
   replayCase 9 3800 0x58626184b54bd52a14dc0632b08a290a233b5205830649452a5878a0b2dce8952c38be591cc77aa9860c3145f42a860a4964010b142959bbec0a5be6e13147a418ad22045d2524ea48c9820762ca7082763270c0461586a4e8138e763051877122f2b60c5e2de22f9fc8b5674f4cb520cbd2e41c934b45cc72a1cf67b5023925814cb4f6a87b0b43bd9660520282c86fe1a418aed4566c2cf992563968bc317ac8b1d2f92125914babf2444c6582722a07566ac5910a2c18e562661d8c1985aa16090aa7ce49622aaa445b9a0ac42c2f75a894a493308c56576492c1ae11a4a4553a9fa90d5222b1a15538e3b884288a4932da908977a5810d570428fb4265a2126b6f7fb05197cfec122f5836f280a262d0d123509179c1d3473b2b52ab178968be2f28d5dd0606ec7563c38c45e361f35bea9a5895756edb54896a38e3a2b0acb6a80ea9588b494b0b4b862fbb73a44cac9317a39ba812f370a26cb024d898d8cdd3763b57ccb202b40480c4feb66ecdcb3824cbe704b9e337481d2e15b19481c68c16ea66e32cc6193a496354e6e549204a47128946bfc77e26ffb563be973b4dccae2bcc7672aa7491249b84b49292ce0cc45ef6f93633d9dd902630f9363b29721c5c4a1289231453f94e9261892762a49ed0c9332a2e1e20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c126v162 : Both (126,162) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c127v143 : Both (127,143) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 2400 0xc144f5a296086bbaf31c5782caf25024df04741d457aba053bddf4d6a6f044614841ef5470744fd07de0e83bd525740eafe3ec0dd06f9263f12c958561d82b062b2204e813f434e1251fd0220e4399ac20d8444321092104e58f7ad03e7a92c247b5a8b2bb5419a2d46d55021af44d5f27849f236a1c1a90821c607804d54509aa652122a3cc9bf6f6128416d56a4c9d93b434283335f1416d36a3d752514782cae80e62b65a0490a0db2ef573176f2d44828e0c6a20d7603c4f13c40d01cc5656f8250fad0022d4535cf84d376cb6aa1a013ca77428c6cc94546227f7f50709ebe44bcdbc69ef8d29ab270d58a570b6d3f1bf36cd19116828b2677893fa67267066f4cd1cf5d06a6cfe4c2ba510b36173d50162a2566a72ac9803cd1bf7955e79353e3a9153260823d41bb40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c127v145 : Both (127,145) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 5347 0xff123880116769d4360b8edad0c59d53cc188d3cb91ef41f12cf73afdc40ce760debfb8a4e7b8a0a936ba31b5f00fcbc5ef0c16d5cff4a482258002c9d93365abfdfb75b454810d5d0698b385178fa6696b011bfd28ae1e0f07537c8d112777909ee3d40b0a36fdf3e97399407e0c369a135dd06c68509e0f0357e68f4c7c7a6c72d82246d4009f06ecfda3cc1973e939e3ca718461c678e3c977392f227fe3cf3350b871ba0803ea859c184402c9a69260581cfbba0023c16b1465b7a0205ab812c7acb08006a66e3006efcbe2091ae60dac273bb52d611c2181c49e9270d45d8f21966cda866b5e204057fd8de33ed3d9c2385bb1f8e7b1bc67ff3e6f287d01c24885c6f64c00a04c1316ba47bf7bacb2c600ffb8ed23aac1f40b6586b052589fdc65756dfdc9fa89b2c34fee2ff9ffee3fcb7f35ff75f787b1e592248fe4dd8fbe1337bd4251fd73973f9365c759d7ee2681b393ae23af7b1e85f0e338f7e2ebbe27815d9cebe0c3ed207e31c70d71be392e3971f18ddfdeab48043b5290ed20d658714a1f18ff758c2f0e83e832179f514dd5c041247731b77ec54379aa4eb734adb993a6298b2d72bcb56e7e93785f01cfe6fe7f673784798096737847e4d2200a5d6bbd77a9709cdde58deef7f1a8f6ef360b81982e00b25fb79bac9386e09074986efc70170099801d26385fdc505b06418f6e24c5f0d77320b3ac166db150db86dc5d266e8f780501cc02b0ff54a3f545d5b98dd6dd002c10221baa1b043dcc4616021aba8f6dcc9cf2e2fb73673decd1d5a48fc9c4d98e4e0ece90cb53177c78496edbfea9b15bc364b9f71fff1a58811dde43b8977e58191e030d31a3c676ec976d24ed8db88ebef686dc0be066c82496c149cebc9b2773ebaecedc4edbbaecef7109e1170eba70ba3ef849c4f29e739ff42f94e3dd46ea0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c128v136 : Both (128,136) :=
  ⟨replayCase 10 1754 0x1eb04659407e2bd2eaa1d6c9160732477320f34c21ffc78363f7b310ba6f308e57e3c95d2a9582b1c875b526c1525c2008791d61846d70531d78068c601f9898a139afe3e4bf268b18c5544549a2aa46944509f3af3982d2ae31e651e691a4c42171f5b2bd7987bc625282e544dd791f17adbaf063fae964a57883dd452ef9d698b95427aef275b65f8ca26b2e52fddfc05d6dd79e31ebcf750621d8b078c4b5e942838ff040de00441be572ace9435bfce618c86c7dc14706a281ab10441cc1e315f6957fb81701620530a5cacf8b003be45ad15b2e4f18bdbff620000 (by decide +kernel),
   replayCase 8 886 0xcf0cbea0196ad64fae76bece832959da3b34bd8b7054a71648989fc28d49949ac9e931c2914b1dd7ebc61c6df2491f136c857965ef95edc02b25d791906f04641bc010d657b584963c3d79ca9a22b7b6a1d104c6410c6fd787f5e176c80f63cb1930cbd8bf77b01ebc8dda62a9b020000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c128v142 : Both (128,142) :=
  ⟨replayCase 8 1567 0x61a8e6ff97e8fd0169439af9ae67c1d8a72987b3dd01fa2bf21b4a1ca6a979ae642e53098691e6b4a631e63ff23b041c05741e71f2a2b137bf0a18f0b76e0b0780bdffd9e0df2f94841993808ae0678667f60f01589c5a1e025cfc945574497ee06edf38dec28ef614b1ad3c5e8079814e84c82611e10e810e81a33369554b0a64fe022fd3186f328a6e3f20e71c8234bf4fe27e02c953705b8467e270e48a23407f74d10af44b7a20ff70f1aff7487a3cb89c333b9c37e4e1395c47d3149bbd27989b240000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c128v144 : Both (128,144) :=
  ⟨replayCase 10 445 0x12fb8113f032eba3d58dbb2a1d72abcc157bcff24eafbae840da46dae7fac75629e07d738c1152c0fc9027dab99772d4cbd4f2c25d7f97c20000 (by decide +kernel),
   replayCase 4 27 0x496143e0000 (by decide +kernel)⟩

theorem group33 : Group batch33 := by
  unfold batch33
  apply consGroup c126v136
  apply consGroup c126v144
  apply consGroup c126v146
  apply consGroup c126v152
  apply consGroup c126v162
  apply consGroup c127v143
  apply consGroup c127v145
  apply consGroup c128v136
  apply consGroup c128v142
  apply consGroup c128v144
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c128v152 : Both (128,152) :=
  ⟨replayCase 8 2546 0xd72e4d3cf8ee8eb3f9865094372cf0a07f75db1fae4f0a94f7909408266abe66035819fe4b839e5b3c7b5d73687e5e542d4ff8735fb6930e2aef521a81dd2753f6bdb1e7f6570c7721e34f041371e7f91dde7d80d4fe475c2d54bb6a6183ee000055253e00243c783c5b37fc51cb988b18e3bd7eb1d6426f6a0ccaaa9c8ed4f084004738aaa04f5e29e58471ddecccba63034528c97a61752bf2109ceb604358ed4508a93256715548adaa35f92360b5763d9df6840f6999f30f2e05108ca66f872d75a1da45d4f979af306ff01b5a18872163bbb1987364df63948a61c0591eddbbe29b42a40fe1d9236bf66b60f85636eb69214de6be99b1f163acfcd10cae577a95bb885be61e8cb16c3c5c630f66c7635bb48c53bbdc05d6ddbb9bf4d577afe55c0f5878f0ca51daf5d4df54f18ef5434ec88ff3806f65c10da15e060000 (by decide +kernel),
   replayCase 8 1641 0x606546a16543df67bb0287c70a48d5bdd065ac64d6a06b504587fe4ca07f268b4f6b8ee23daff68022b47c4d377c21ffcc3e26fc93b8e0c777461757457131f14b5daf8a617e0c509e26f065ecc7678516bbfd67c15942eb86b63ab7b5d7b632f7ba1f0f7cd15de9a500d74d59f52bd91b4d3d946689a262d8b5d88be5ec8e53fce2a33cc14b6b9422c76580a15c22d6218b6131fa285e0a259b51c8d593b22db3fc1d54a3b6c7d9db3f6f2d445acc64786298c89aae324492fd5c10dc12d765ee785ef196978688ca3aa95d0a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c128v162 : Both (128,162) :=
  ⟨replayCase 9 889 0x6e4804547659f2aaa090ae3e124428955cf4a08390821921444567d7472328ba25762f8136bcfc624c31b5f7543cea8aa5d339b0f4ef8aaa1707799fced8c565ef62316c47eeab3a48b7dd5bbc79980e3156688ba48567fe04df6ed1e99513e842aaa2ebace5259c874260df989cae0000 (by decide +kernel),
   replayCase 10 1388 0x3496231583b6ac6375ab3444a61843b904f0f71df3c3cb75b9e36bff4f92863f838201652e46e58daf165200aec2970b6bd417c3cec3c5434521b3a7ef54527ef52815300cd87c0c8793e1b7b9f6b75f816dc1fb255ec5539ee109e2b5bd6c07bff5e3ed6daddeab2e4be8859ffebdbd51bc59760487f5ee11ed4f08c02e0d9f14a36dcbfcdd6bd9b5fc778ee2ddafc42499e9d32516f8121ce124925035ed0c1475663baebf268b5da6582b4420000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c129v141 : Both (129,141) :=
  ⟨replayCase 10 2081 0x1c2bcc3d629249707f30a5c1713f05c23c25d083693456ddbfe0badb3ed8647ef58fa7f83ff0b0a00410d57699b7e511a1345be6b9ac35fcd1c2fc030f59abcff85a497f64f75a433c30a7e6530bc210daad6c185d6c90c081f56f8e1b56deeb6a84207dc81c35ce3b2279c1c4c90d0055be384210725e9fb3284be1f8449cae76b03a271bc880796530c2e16d7d3f666cc82086ae2d862331903412d3075856c1b30193c40ed2cb7042536db602ad018c2c9c10130092b96bdbf89c234267221264137ceadcd6497c70b4881402348241cef5c93c25091a134204f4ff78c681e8139d720f112133b684f63e1e4a2749557c2091804deca96b7d4e8172994a22001e68b320000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c129v143 : Both (129,143) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 3304 0x1fe2ac01ee98a662eab31faae6658a649ef5ff19e875966b73f1ce5c5abf299e03fbde71f24a52138426b4f8ccde499efc92b587e089d562ff0e28a15778a9d9c9eec97737c926aaee165655b9fd99b85fc3be74495da5f0caaadc2d362f17aa1a18fcac3bce55708e7f4c234f6842d2abb47cdde21c083f17aad007bdc3da7bcead62afdbe1819553e6329557b9507dd0c5fc8ace76a6027c91a1cba338ceef2ad29350f28aaa4f08aa56d3595a77da8652b8a1845e331344cba97f0c4db20b6fe588e3f812c9359acc3fa379950d18dace44bf915bbeb1b13997957b9935dde0633fb7ff73d8887e19c937f78eafef557dee5f993b41def6003084f0bc36982dca1a9cc6a5b8eaece36aacc11dc035c04db69b553aacdbf1f10699aad59edbb45716556af63aab01ef70aad950850b262095e5a49e1700331d232471cd24f0920f5344d2303cb5f6f854ed3d585daa3d56882cf02964f6f82afa269dfee3af99319dfefdcfc7523a74d2d4af42e55b7753f06a7ccadbc8935d2adafef32cf6b5354ae11b778cf77e6bbfd69b8eba17e2471e49c6a9c6335d4ff107c400000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c130v140 : Both (130,140) :=
  ⟨replayCase 9 2399 0x7217084f56b0584e9bff87753613860d84cdb003267c71f448fc94f9f0aa07211b8e18578279e503431e04e7fed5351bf1b9af13fcf6e6e7ff7cd8e6ee358e2a1c260f0c7ff28d927ed58601e181f46e4a78f381a1871e7434766883360c5b01873ce868dc66b3a38a006d1ac1cbbb3ee576480bdeccf8bcdc7aff72c6e8c6fc2775edb704dec8079551baeecd010fc430f840ad7fed727e7e5ea2503f7fb85d7a79712d58881e1582dda42718288367565af6098c267723bd878574638e313c0dd8a35835ac60f32e3e803a37febd1b9f9b1d833863fbd8e1c4688ff4770553c319d6394878efd1ded71c4ca680f3a376ad702b5cd9e698b3367098f0ff31a81e7fc383e47764801918ee0adb7ffa1808e2c1f6b3daf6418a097484b387e0173c423cc2e8d0e6cc943e8d6e0000 (by decide +kernel),
   replayCase 7 741 0x1b89d8e3c5be2d3c3d68e20f881103b226714912067062c89a8538f8ecf7b1961446775e46ee01fcc42c208e20f96d870ec3a2388ed0984786db7811ec79f13383b72fd67b96b7accedf0c43f7b447b97eb37b1e74d16878c6373d8b420000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c130v142 : Both (130,142) :=
  ⟨replayCase 9 305 0x3ff1df6f5ff6a1ed719591a642c6e0be9100c2dfb5c3ed775a070988ff0ecbc26a1c363cec66a0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c131v139 : Both (131,139) :=
  ⟨replayCase 8 2026 0x31b3f4183162f4ae2c74b9f6d1025c35c0403a81d7b5f669d1d3fb2db4755e1b524788b163ad078b2fe44573d741d77decd7b52cd001b0d661043c557da9bbed6ab61bdf566d007f757c1e849ae9fd957058ae2e41a3491f05ba59a7574c8b73e835c059555cc04573004834dbf936b990751ea3413830da0e931a749810432fa505d0f5e852dc375ee091222409e895c3ad73f7bcfe02a9414fd82be40baa9adcb8a4fe7e9e3874cc433f6ed850ca655174b90e93a0a454d7a0ad816fb2766f73b6e2cdaf1e86c50104e10a2f2ae468455b97d79e954e7a4145c956ab91b232a9e0b05f60623d17798842bafdd40a7f6f97180195416e7b5f6e77dfb5e0000 (by decide +kernel),
   replayCase 9 4342 0x32c587914a0fd48802aa0f30140b72a0561a540a003d0bfa5e60e330d54ad50556aa55440bcc09e50a33fcaac458a0cb212d6411826bed8addd6e075afc14b48549ea0580b2051831fe3df1dd19e32c989badf0968a497504c850b5291c171ff8212204a1a18bcf8b04f0374ea2592d5f391320207d3e4050c9d81cd0e13b021640a002e8f9680158295b53807476824956198f4ec2cb49a16e5e4eaf27087a81a01b58050d810b020b24142b7069fe8f831e1011b766c81080271fd97200ad96203a1d6020c7250603302dddf2cc1b729de3fd9b3158a4d34161b89b6a6271a7357351102a4b6d16c211685d080e7de8106580f89c7376631f40e11da3500806198a2bdd1e858a4abd0d65594f3cc971fb470b056564ef3c2c1bed59740f1be0b82e0be7da7e5ab9fcfba3ef3033171bcb2b71ca9c339894a2f8bb3c4173177d3088fbe984469210b1d9b85efbf0c8347f0b3a73e847c2831fc9a9211e241ee88627e8aaeafc7642f1cbba3f9f7317cb97e355b4c9bf35cf32d2c8f89f31df8e19b15cfb78f68f9265dd1f12f1ced1a4dbf12bdf7e1d6c63afb516024859be14aeaa3c595a70e243b75c29b2013bd4230223e191da4b48019ec16a919088574aa5338d200d29348005c6279aaff3a8c8adc751c35797cd402def2df821535ae3633bf18cc1cd1e3e2f7bdd4ab3004a8e2aa11a452571cd5522a51de71fc57dda835f0216b4eed154e349a939e27ee2e1ad2d5f022b9f7c6c03ea4a8152cb80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c131v141 : Both (131,141) :=
  ⟨replayCase 7 393 0x3c17f363a43791722bacebf0ab47555523aea063e6c759da750726ba4dbbed3101d3b86a81d28ba6ac6ab3e3a645d32acbe0000 (by decide +kernel),
   replayCase 8 1028 0x1f36782db2bf82babafd34c01c3a65ce4d74e57bfa0fd99113733a1169d5410484702265c231b0ec09d3f663ae5a69969a3adf86096615cb9cd5bdca094fec4c7e0aab01615f05b0e00482cd8d8caf2aaafb1aa9366c41568e1455d1526786dcaaa9159b6fe8946ca3475bfb915c5fdc8bf4d70c5fdd87c7bd9deceee17a245b440000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c132v138 : Both (132,138) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 7 126 0x23ed5304f15d83c44309c348494278820000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c132v140 : Both (132,140) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group34 : Group batch34 := by
  unfold batch34
  apply consGroup c128v152
  apply consGroup c128v162
  apply consGroup c129v141
  apply consGroup c129v143
  apply consGroup c130v140
  apply consGroup c130v142
  apply consGroup c131v139
  apply consGroup c131v141
  apply consGroup c132v138
  apply consGroup c132v140
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c133v135 : Both (133,135) :=
  ⟨replayCase 12 34082 0x2ad904ca65a3f36807ef969cdb4ee518780b661cac6157e5e6f58a1a42bf9c4a02bf0bc50911633e42f92b9722b286376984d7326afafcd99389a7a32d9ea3c36457e5deb29a0b7788fc920a424750b9c6998f10c1338c79a8e146ee26e18acca71e167ad477f23d04497993b7c9c4859c66d8f63ab1b452e966b9c5db2b0124ee6c8a9dcdb7d1e6645e24ecfdc4bed0dd326d05225326cf70b422aa66de94d0913d964abab988bd8573137fbfc57b50efb01f0e4540a1aaf16ae1cf6bd14957a2cf6b8176b87a14990c58eb4b64902d93d27e713568b578b179cf1f6377e67acf5824b0acf721dd22ea6e26467995b4a63ed565c7d3cd35a83e9b72fccb9214ad72d75a22e5dbf973643b351ed83827503f525ebc065c4ac388afe672d418f9e0501ac17863e98a3abbb46c72909cbf1f8bf3c67b4094a6c1a075ba73f111178eadeb9308c433e2e71bcb3998404330188b35356cdf9aca9c74fc2ff44de9290961f35af60c6a5b425e001f65505c847fff98394e87cb997322d0fbe2ffdf1320bc2e3ae574dcf9667b9c53729157d54087579dc10ec7b135d85be9b292719c44431405114025c9aa8b38910875314ed3b6604976e6cf6dd712173103532200813dea7b9996dc944dc850184048b73175f9597072b2e42945e2a2167de676a61260ce4576a6b72ee66e677e1489f657764c2281cdbde4defc89ca49897a29f3ab2fbbf2b6734cb97ade69efc640ee263e90d69f6dce7b9741a5294739fc93dcfb868cb20739de5a1efbced2b4f33eea7364fb7cf0a53a0a71e7cbc7f4ae264b9f016fb0b6829c7324dbf4ae5abc7993e95a2d249103f472ecbb78e761694312797ef160fc524958afcd2da9b556a705bedd91f7e7c53826242ea0278a52b98b6a01ae8a3a82f3696f14db42dbebc71d273b647c6a8b95e9944d9810c8f8f62a46f52fbbd121579de777ccad8b0731011289fb3bd5452aee468534e416e63ccc809328788b17df0b256d11a3757a028e7e958e7216d0c2cd8bed162f893a08d31f63263a52719f4d4ce5a888cb42e995fe9504c7f82a095bee1ee1fce425b24ed70111c9936f7d52edfe36b7c82f6f5f868ab30636cc1fcda48051712449982cd449875390ca6d57a9879d47b6721c86fdd540d4c6d4d6fa3dd4d6fa3d4e79a1f1f63eb1b46e3e169fc9fa729ad393b4f26f31ceeb111d393cc445fd575bc873b69424f29809a4fe2e783c34e77874a778785a769e704c79c4ba7222c8590b23eac03f0a8a3a5085fa8f52b905fc47bc20d41916fe2793f1f47bc21114ac6d584225bc389b784172d27c293e52b80e245eb7c687d30813555aa417be7fa5c67b55ed1353ab4b3da57e6ad38a2e4cb6092972288688081b073587fcd8fe6c8cd4cf7be9072288a30709c0c4d779db7e9eb241e7a8bd781ff2976f18be5792335a95b85e126a8050954d6924626da3936ef2121a84cfda42a81670cc99fb0080e3859fb00824dcfd2082e7070a1c760d8e84fccfdfe619fab4b8c1cdb9fa673b80255050538b95f36ae7062212e8f196937381174698cbe4ad17c4c7039833d87becd88f692a79cf725702c1899ef3dcab9b73dbfe8d6a25c0e6af7207e6645d7c4ce5cae295575ce73c65198349e645ddae71339cc8db3d8e4b9a28abee7398e27b73797e0372f13e550079da84ab43254a68b978908ed4432abc5b47538cf80eea474f8e1e5e5de1ec4649e78171f4fa0d29f25cf77c23a9ef1ef7d67b8eaa488b2d3907786fbe238eb11c75116451ae090aa48577aa4ac690d1282a3408b978823295701e04d4ef89070267f7fb9bbaef856a724bb8525d23990cec29df6bbd6baef61478a39f9e24b412dc740f80eeeddd85445e27266a850d7a364ba35cae46f41111a52f2c979fd04785f75c8de947fc968a08e04734a211d393b0a6ebbc73ff1ec9d47a2478c2e4d854aa10af9fa4d5eca050b978f78b177b4aadbf12e32dae7275376c3bebcb7df5bef11230a936e277d7816d1ed52f9fe81ffc9de0a372d788e79cfe151c99de45d7cbf8eea495702591c47a94c272699a0f4dae86038e8cf920320cf417c88c20a0f8be6dd1366bdd0c634dbbc18b439adde2b4e2d4e4735e188e4d2ae4f735e20e675111613e70a56e778b01af95b56baaf35d5a1eea5dd01d1d48b991b6bdd3785019b70a1835b1a5d0caba723a9e412ec7536ceb2af8df8890fd56741b8f4e110472fb3c16d4d9f49d14bbb431d5ddeea6c16643a4bc2b82cce5630f42646af4e9783f0bc40226fa4cf97cc38066953e09504f9d3af9735b1cf56a25f2fcab7182076994ccc61f2b1878df2373b0e58c8c419a5dc29a7279ae88659ea7670407ccf83a7c139778977f8c75bb77fe4b19fced92f071cfff839c8ce1bf2ad7e2e37e2fcddf072ee43ce2fc7cb978373426772444ff59f168f60812e83e769e4d26be47f075dd934d08ab789db5911670de83f794e72e79c5428f25e6ce826f9d7406e4615433608347dfad05a1e39a3e7fe500e8240f300db6172f3679a4c1dc0ad773b441fb4fbbbb91e33d0e1e5ce80ef01f6866fc95aa8fdb29d81cab3172af6b6458f7956eedcdbba1dc8156f9839577202699063ec65aa34c82bee64f76c60ed68aed4c40ce1c3fa427e1813c313d672e30b93c376eaf8fe2efd9e9301aa4e30d8195ce9eb8c3b5a853522e96bcdc43826dcde78e70c728615d0f1cd288c73416664277049fb014125413d5ebbb60ed6f92d2c3176bcb29d54d782dcf05e1d4dcae3f223cb1b48b7980b2e0ab0b3dd55799f323a0f2999e5d8c7ca604239ccc82c15cad565c051d6ab22d9c8e82a0b23dcf723ceb3bddd1d059c813fde5ceade567edbed043959f129be6843b23e1997dcb977f7050ceb8d9f113f0dbf53c6a826f894ee661db977967be0f87786fd60b95dba01bb6a11c86ed1463c32e65f2c4e572b8dce75e578e682195e402833c26e79d5cae35f14afb4fde56c8473dbf6c8168a2b95f76ce43bfbdac3cfc27410e84a13829fabd0407eebe26e57a6de545a68536e65fbb58517ab256a2c12fe8a5e020d143bcba290c2cf2431b211ebc80e6aa8373af2bcf745893a6c0393c727dc65e4f4323c14391f230682b994149efc2ae37e3f1f972f3ad05caa02f68df87af411507964749cb94360014a8204ecf514507cfcf1cd526515277c79cb7b2b4de9d5e0b4dbc71b8de35bd056fc1e475f1be2d3b400d0b96e4254972ded315eb91f17e2d4ffd5e995d72b94f23971b1528e5ca741231ca13bfd71b5d7de8a06470213b9413fcefb013fd041cd74ce64d7ccdb4c9d51d465da610045da630267795339aeb0b7cfdc33199a5ee1141e4b94a2c54e773b45619b4ce5c84eeee39a653d2cb2e5a8e4a99b2596687f1ff25150791622998b6fe8f9293073c9f23164b43252c55fbc07d1ebd4615cf5e8f876ca59a5c340b9315cb9043ad5602f4ca652af72fbea8a4b2fb0020a09236657105c85689c03e17a669929968e515925972a29cf9a1772222b696a82bccd73d05fe2d88a1bf6e2dff4b662cc5c4f6e5b4b9fd42488b9afdb96d0825e39aab051f07f9963959cb93826a23008a995f05395c5f32b5d62b98127d6eb0a3ae505c171d0b9dbc625dca1807e3c7307b9fd4215c045d6fec199a8ffec1db7ee5601ccc4b1ba1742c73cb8225cfa1fe3cf2092c4db843fb2ee713aabbeb9ee22d9617e182c07b0da1e333121b1598fc33d23edcb699566dc0762d0e251d898d6c58205e9183b95e1b7aaf73ba86c5ee7f12e0388a22c0701f83f16c44837a37aab8a3aab2cfa461b6dbfb6d2f35b0dcea66a8a6639b9e6aab32532b03b3e0e175a48b15b0d73fb3f62b935ebd9f916cc555cab79be76e825c28ade3ee5eb13edfb17c881b220dcea672db910ba86991472bc728dde04084daa6b9bd43b9f43a0f5794ef6c3d19b71769bd9edb8f4651b78e2aea1efb598bc7fe0bb70878475880ab192ad789d1a34c6209af13c189c8d5a51be8c8eb0c22f8eea7009897e9e2b11f2514aab231cc1aed720c724e1b96fc47be2b1a8232d6c311b63c4e70f1cf56d88f0d36c496d1b12e7930d77a22244d79e2c8e62612eb47369e395f7c4a4396463a9652830d199d648c68e63a7c614e326dd43c895a70dbe165fe4be3021a5595748c75c3c273d1ae4c4a3711f117ccae67eeaa8ea3addb96c9ca11d184612ef8218d2f7187c5a4d31134cb71967258eac6db905e90448b4e3bb8004f99d06b65958923db4e73f13d17b7123dfcb1b63624b460225af886f1de302e099a659996c5af8f92e3a7c2c937733bacb01cceeb5353e5e659e24b136c047a02c3c84eeb8108ea3ab4fbb885a7d7d3c10eec0d174d7ee68ea1bb6922a3818e6bdb3db2b4e736d31c52880eb4f0e9808128b4a2d8a508b40977c77e49ff9112ee49a091322ef41cd8969cab47399521c8c218883c2a947232700e4bda644d1c4808ca4f82534bafb9045c0f0078a81dca27b73e0022fedcb18b826521167a8ed02d722e6ee7929ac466a42b47362604c47698e0497c7bb9f7207736229f1e0305cd8aa420484f5584f83f85d03f09c73861f17ea6302fc64f1de841722325dd1d8198f8f5724af8d290f0b224b47a6298fca31510d7eafd7c2f7e92c278d1172bae7988ba08a3258184948e60486d73551b3fd3df1ef8f7383c7832d87a008db69b405b30be30712879d907f6b0097823f531778db4bb9e9fe9bfa696b1cc0b722332eb126e42886b03441c111d7f946530ed83f0db00252c8f2b473b5c50da76c70c9114745f109533bf735a72bf62221386d3cb9bb9c171120836c0969d36adb81173fb90bf3f9e736e0439186ff5cc1b770b112e83e1f173222e044fdb89d8131948ba37aa7645f2bccc15e6f7c2f1d606b0119088ba2b9e9733c7386132064ca1cb862390a62a43c9a5b59de34c996a3af26c73dd00de8114b58362c759709b5d3c933d5179e8a1d01a0a76a2e22b343a534150f98e5bbc69c7598cb3b0d02f00d21cf012ffda2c69493f4fdff184e4edc3e2d9a70c163a087f334d31d712f7c4cd87b6e5b58716584104265df52b6975b5b429ed8b81ac7e984e5b9763ce4ddf5909b555deca6085b5d1aa7681b7d4e84af07d812972098364762f888a7d8f29fbe41288fc1a5d309ff37ec4efafc95e413bb9979b0b864d9764d4eec591bf51308f4d7508db4147489d7a09925b0a88724a414e57222e424451d662e0439cb66aa47242e495d1c084162672245ceb3c1d710ada3986e2261489e3a9c534f31ce39333d71e9671b7d3de63076fc452063918385e3d9c499e8612e4936492a73e0e118d0d66ac66e7cbbb5d69adf1a7949a82cc87248827a8507286d3cf9cab31271d628e04f83b7ce5db35e9b013b47314f39aae5c749c73c4d7a6bd8f6792cf8102fb5d1cce3b5d8b63d22f91f6b808ae53ef914f0e4a88572823d3ca5ed6624aa8977b23966f4c04dce35be7e18edf99f3355cb1131be617e66a9e65533b7c9bbfa0b4c09b656b9b1e941324ba4a904321019eb31dbe9633d71347204b6778c0572cd3acfb314751e8144e6d5e648e93957135a272e51d66ed2cf3f0ca6a1db76fcd12fc83aee51ab7309ebcc888a011c8970aefc76e0e614b33416a3a0d3a0fa47b7f73f0243694724295aa46aeb29d065a0c22b052b3363c417fcefdf50fc3458e8a6a67b19f0737d2e4f83805a0e834e4b2d83b6160f10a85af07d22426a325cfb9e488a1b4c7ab49d23d231ccb79c356c7255c9ab5792a667f2e4bf5a8df09a773d7888a8dcfc5bab57b9f7df13748be2e43fba4751965531009125bb9c629d73f1bdcf8e92b895264a219319fbe7a09334b7a86e25b4292e7db4d5b8b39404813a0bbebb70686d38411ec0c5978e997327ea75283959e598575fbfb3bd077deda619417b9e27feb4794ad898141f50ea7a65ce148f2cd0397b04fe0bab4b926fbbf2e7dcf5e1b84505c4e5e3cc4c2e2706a3d5a4222fcd420000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c133v137 : Both (133,137) :=
  ⟨replayCase 9 5853 0x62be79f18cd52c89041812c4404b164277b07fea02b1e8c63d18559813032c85e8cf2d30ef8e9e7217a318908b7813cc7c3d771d06430f9be338923a80cf31d6f0e4262598a9dac20831463138317aa0390989648c2022090bf522bc378731ef0dc4bb96a506d2431e0ab885ece305fcbaf950885e06d1e0e4cfcce84797f2f014c95db42a240858a9646d94856a6f0e2e893275ebb250dc757a7716fb4499122490d060ab2231f6f1834267082de1becf37a85ea6190943de1850706b6ff3a3449aafbc1a71879ac325e176b1abf3d49905828d8d5f0576c070bc14f930d241ee1154f80c536d9898af0ab45acf34917f48215706470ab1462b3169ccf53cdc4f91af770febede190e56caaf0356068eb0b475630d772d48be6b8ebe55b8921de1c2e2909d2d1e0de5ebef313cad00f9785f5ad9c373b28f032dcbdc1db914517166e44ace0cf219543291d5737737864363214b32560d90de4c4877f37858b172b31e8a959b19817eb70b542bf53cfb80b8c4f085e411eb44301932029d44222919894511c39898b157714bead2d92bc3a8ecd954b8887dc45cf75cd9bf19921560b046217f716effd070a79b160d0f2243682960b8121b7921962afcc2a8abcf87ffcfe0be7df14f846f3c545ae214690f6ceb986c482b43cbeaec09727c378256414c1f79c87b5320c65c40cc2cb05c49ee2f3928ce2ff9fa4329188cd389279bc2a6daec942b0d5f68548701c4c2a1e3ff3eda9a1fb39a6701ab2fc1602aaae151fe68ed47635c4168cc148d18a8e8c5687f3eab43c48ac8715136fbbc95cd72c79f62a2ab127775697d5b3cad549c8b9e8d334d1787262980e3c9b6151d415dbebe32df5a4497a713798af4bfafe5176724556f0edade158c825b78c3c9892241bca232c936c07122b332945f9898bc8aede48b7f2eb5a68eb6318b771d4c5f5a319ebeb463eb4d41ed4efceaedbcbc33e5e1248b78503316cafb475a162a2fde5a83eb4bf96ef73f73f507d6960c911eceb7ac993e3db4c0000 (by decide +kernel),
   replayCase 11 28140 0xcb601a9d272a0827d0ae3b751d29b789de3de2c66e9b19bc5b1b78ff8dc7580f78b01ec6ef127b85bc56ef73e3ac3b12e1d70a1aabd82d55f026d469b1e6a51ad6698eddec6ee1266c4bb7edea75aa7fdc71d6e15e34fb1778d16a1118d6ac5fc1ccf70e40b3a18a07724fdbabca7123a038d4d8223ae78fe0f0eb8481f15d95d8aee5d9570e083db48aacaf66c9b1ba67b979a0c510921a1b3a5cd1a54a32833dd2226e7f38dab367b29af295650a33e365085c34528306c186e236200858ebc669ac3e4ddb44132a06da84d6fd13b68a7cd7cf1b511d5dc53396d45724408dca6fced9bb376625bc6662a9c8b9cf122712214878cc45d88fcec55bc05126035a4659ee9d1fe37aff9be3a4f0e708c555fe3e9d93afe46a3e6d5824a450cb04a4788e1c6a86122db2291c449ba3b6bfa5fe27d383e4f3c884748270e71ae123286fd62274de2027b69aa8bc8ba993fcb1f9b3a1f51a71274ef43a71d7e618eb9ea3ada92c540d4d7ae3ada98ab6f363411d279cca9ec6743ec666801a3a7159dead1e84b52d4553e69cce7a832bf43a84a8752cf82e293e590e02efb0ff4b6c10c90d0e6e1ddffd57dd6de2a638e0bb1bf9163ab17b51823baddd68eb2bd734b21129af5d8bed076771d76723a59c6c6e83507c55c511554353d57e086f7af47edea995f8cfa1f81af5cb452cb512743ea5c757ae5adbdd8d437176ceddadc0defade2ce7fffc8ea2ae7aeeb4ed2d6def75a5abf88708ea6710adbdc21773635650032849a73c043a45ef0bf016382a77c628ee585c5ee4ffcea80cf3a7461d4181fb74803f25d2bb8457bd0271fb41e028d52054381c22db117db11a966a08ab5a14610a9cf49ca2989a9e1700c0f8dc3f9113e7e49a85ef488b42cd40523a369bc715cf96e8cf2dfeb696c92d905206cbf68f6cfe2204a2e80ba8614a3f6c1bcb69ff8a38d97484e23aad5ef1d7ea63e3a315c21b682877ed8088f480b72a24b44c2c38b1f65521245b3f3c2c22a47941ca9faaf01ef242a762ddc2ec0940e9788b47a423cd53861cb410b50f9e350138e2ef92bc48f5a508d56d8b3a2d19ed513828ec9638edd03e7e4f790858a86b639004ea40a3db3940e2839e91217790ca727e56aaf7893d41b85db24d18eb6cd33d15ab36be3e468171cf12ba3a6cfb92952c4aae96a01e1a8088248a80cc023ca13ce3d16bf1e7936a6dbd1e5ceeb6b10ad95934e76ed921cdd98bb7dcdd3b08f5a8599685e2a3ca18bb8c793c3ac6b92d85343844a653b4195a3ada2c20409613bc89fe7697ffe323af87e787b68f4527003a2e38fcac99e43e745368c9f3bf9074dd4f2d7ceeb00e8879036837107cdc7fc7dba3b92238213b8c4e3e3b5b346102df1e1452c4cac74e83087b64391b0e1d959214e94608f0ad3a71887b8433dc6e19003ee58688a4cc8c388557a4eab48ea006954e79d6852f06283dc452cfe1c183240f62ce07ca3f975c3a616e3e8a0fec69d9a0fbbeb383f2b29c8043caa70705c236b45830416a8a04fdc620c380ed96b19b7937c7dac500a9627202039d34e4e9f3f4e9c0cb4d1c82a58988061393f1f6208d6f56ff242a454d37ea52522a51886f2896d8b1f07383c87d9f3a74e4f71831c42e1561668b0217b1b600783acfa27c748271273d6259aa24504e0c6930f29ab013500bf55adda54f39389607b34e37fafe27f92f6941b6989443f16a5673eb5ff1dde2cc5dbaa3224c4bb52089308519faaff25fed00d5ffe3a3d99e9dc679893c7df359fba3b03af9ff8cd8a020253f25cd11271fc98216e2448b668db4e9d4f6a2c5e030b8f21e4de87cc549a764b12f96f81815cc172b832bc9905cc5ff49c299565a29a91cb2a6da518b607276cb6d0ddb2b25c9f95af1eda668ed2ed497b4bfda13242bcf0616a0d389ec67f614dc67d37647fb9ffd373eadb05b7b1d7f42fe8bec30726f647302c1466adc7dc77bfa97f2c7c0912fb0f12edefb536f73413fa168f9c74e50fb53b7be3b1edfef7eb3b39c0d1d7034b99131c7afb1d573b53b67b69b69a836d34e475a571c1761f1c7ad93d87f5f58bfbe7b4bb45b53439ab3fe8562cd1d7ef1ba94b4b5eadfdd3b537726a42c5c745c71b0f3ee574fb22e3ca9cbf9801973f7893f02fde3b69b53b05b7a0e4d4395f633f02e06b1712592d8cb39f96341fe059887a0a96a7674a1fd7d8e397e3afde38e29696b269aa1db3d82d41ffe0bf9b41b5367334475b6762cbfbc761f6cd80241146728ee8e39e4f17a9423428cf528e741e1e6fd899465c1d1820e88d11d9aa1600108e8581e2020f51e202383b6d2fc2bcf5a8df6ad0039ab5620e3566aabe1dfcee970377f2e26ecd2244280a152d3ee2fe6d4abe8ad4db686af1f72e4b86c104e06e5fbf1c94fb5694193bf86dc0da92475355febf11d5febf1cf53b2ada3a434cde306da0c4b21faaf9e27ef169eb28b7f916823f6f27dedd6de73d79f6f1fd7ee9c95fd2fc6ce9b53c90e3b49b18e9cf4e97fb92b0d706ede0f0d78df97f937f3638d8cdd171f5fa9fd2f834697e4b2e706d4db79f5ff6eaf1fdf3ed4edd43701c996a6e264d14b9b68829f7cac3da9c11f2afe58cfbd8ab2af270b560962afbe47e7dbb8e9ba2e979352ff627495b6a5d36879154e4a1d95edcad8e72621fc5294edcde380ede49d03bf0b29df8a4fa0f9ea7652ee0087f3e281deb14beaa143a1dfcedd05015fe56ea0b8cd0e33e07db4db341c4065c9705dba2603bf089ed9453d4adbe7753747b7328b542fc0bb22445aa8d5052077f91707b854843fcb71d77f1c3c9556fc525f2e2bdfcb892e6da633c115cf2fdfea4a3ae4fdbc86cc3db4bf86cab0dce30d9b8196e4107682d4df831358eda1301eda76961bd8cda29d49f02dfedbcdbc86e75e19b897e2c4d1d7e0a6a4a172e725cbb8e2dd64ff3ed7c876841355f0f3ec2ebe1d6a89c8ed042f56571484d55e7f9f83516aa9709824ec354fdbabfd1b5a4165721e0e4b066290d30479494bb8e095c53f1b0ac2592c731b2c809f735612026323801f9cf176864215a1888602c726cc595f27c2f08e11a06dd0e9fd0d7fba2e172191039eb2136ce6f3a2b3420f590e87c4a2c1ad50d0d9136d494ff1f93434dbc3fa3b2bdfebfdc7d3cdc4fb887a1b345170a23fb344750a9e490a9c511a094759ceaa6c29fb318928e9e775f57eaf8d92ac2b405a18da3a9885ced2c26049df486688aa3cc1fced93b279129629414b87ec5090a4bb732d7277f94f7f38cf393649ef03cf5963bf8fbc19b1588128eaccc91237199b39cb8398a569887a09f78e108aa24da2a4ac1586005839ca78dbc98a5c41b67d1f314369386b79768bbac385d7f6550c13b457c76d7bad0b712e37c3d7861764a56fad7ee2cabdd61cb9c6cfb592702384442c124879eb2bdf9caf22e4fcf5d077866aafa3a35100bc86a438e01219abe3904b532522a55f64f8e812d745cb5b44ede0e5acccb5d17f1bdfec71b45fa5490abcb1b7cb5b7982763768af7e8612d4fc95d9c0116164cf2de38f2df25ad8e46c114182944f37d415d953c11b529d6b9e73cf8aa4ad27e70bc25f382955c89fadf5253b8424456f1bd7f7e566555ee9de1d5378554e9d543c701569fda04f60ca7a95e29e33a85357b16a86bb39546440579f3555753dfc571d2a5a7cbc1aae564d54d31e2dd49e62c755a6ab933526d4100f95a80c6465b8796514d4b3a1a7dc7d7729f31d799f3a97834578db6c674ee8e37870f9d2f35e3a1f866f1ec6449787ff1a2f316dec496a7a76f1de66dfbf3198378a87c66e9c0fa7018433d8a154448b7861512b66c6db5b53d9c896fe3a42b3c88e7f18d4fc49b7a27ae4ef09e5a3578b69c48eed966e96e74d5533c75d3bb51f326c3bfa15d3b43f1f5a947f537efc36a405e7a840f949df9673dd9e09a1291da56f8d7d58e9cd2b7af78ba7783645e9d4b55dfc896eb27cf4967d9d15e20578fb1d475c418ea96c89d8b9155e3e4a3aec590ba70c22c4a5f38658fd6fa66ab12b55949fb8e80c75a3954c0312c1e78d0e2ce5c3cd94e459d56e7ae2091666e4bb5378d6cdfb52a70373d71f48bc3d8d7f22e48f96bb4bc41c7ca5e1bc38e93e45e20e199171d437b7bc8ab172248b8eb37b886f86747cf38ce0b0127fa6e85bd3d8bd1dc0fc213ede9f957c26a4fa6aaf12e039f54c6789643bdf12ba663bf198e45cf40e10c34b292529335151e625db5c9f78ef0f42e2edbddb58936d76f50c9f126def082196b5565ad0b85d0b53336d1f42e689e73148bb19d3b71224b37c0ff92a9b18a7989b298452041448742ce9d0b95b8db632f4ff8bc7b3a798b01718ec67682d30d1e8589343e93fad381e24bac0caf1d74eec3fafb1ae3e27b524338dcf179ad4c75efabbb7bfd14a41a24e9db53e625308f774977ece74ea9ff97e9db36e88449711d378be64ce793f1f47b68ef0de9f61a58d73d5f0be11d63ebbae91efd698bb63770b63770b3d70d745dfe896eb47512ec6ba7cabb1a060f104aa8a8e4f12dfe9b584d34e799e781f19defbf0c28e0cc74794948d58b272e727b0d53deeb373ede9dc555c0e069ba6c6c75bddc0f80e5d563a90f866432796e5db7784108e9d1d18574da18824850ae25dc72ac75a6dc5a32fda04d1c4340e79492c4b7eb4d974daa543198add92f4a6e1aada6c691c92696e454f1d69b71a977309a38a86075a5c4c8acb5cf44f9df0426c3a5fe86f8813bf9dba558bf92d26057bbafb5a6b9ad39af41fcaac6ac4fd2964980607bf1224b51d2bf3bcb4aa1dbad557d1496969093e88e885889cb5c8b2e098579e98920880310620c74a26a262a155e5a4e62c75d10826c4b9d916fbf884b816f81db0d16b90b0424c2cacb8c4fdc0ddc551270c30b3655b0853ecbf2d5fedb4da24004d8cdb4610037423ada2e48e48bfdc0dc8bb1d8238198e45c100000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c133v139 : Both (133,139) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 1700 0x1e13fd488727a73db62594a59b712cff4b138a32d6ed719269fef8c991d63e6d1d3b7934c98140474882895939e36a5431949a93f1ba71d63dbade363790b8f936d1d7f8be45f25f245fcc8a42992a5b8eb41d0adb8a3ff4001b7d66a6d60f37a755f3237585accfcf6a249ff20f3b1ede85e4fe39a0c73ef66065e26e3afd488194e648eb8113b6e0f26f1b79353f2a79b89cc9e4b271bc749c8f9314c98e9e364fb3be87d9f9ae9691f196106f4b6e3d2de87e91cc1841d31c3a36fda5c68dd2c21239b2b27fc6ee76c279ba46b9dd23cc8d9ba80000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c133v153 : Both (133,153) :=
  ⟨replayCase 10 7798 0x30070691f8694510190cd5aa8326be693bf9a0a47fed0d7b989986912c14b85f73866e00c4c2506a2586046235510b0098dcc3841eaaa9649e59ab484715b5de318956aaa9a9bcf5c9d89a834210aa1c4f06169aaf351ab1d6e7c104e0da9d5d4661552d618780c956e8ad1439ea3a49a8acb0d26b74d56ad74c2ba76559230f9c2a0b0a584a933aa0ad843a0864a3d09910858d5238b0a8b9d63d6a9384c69354a135d262ca7cebc506841ab6cc84c17a7ecdc7541c757de839e7c24278474d7be746de83f2fcf972ec6f7e458bd4b067dc6e251e0989c266235b3694f8d7a44941c746581089e9e094f508248845ab8befe59d81b8897940724230459606ddea3c5da9e848eb1641253202ba5a7a58649e81a9c17deb88eaef5e59e93d46838008922738cea09d451b25da64c18575367ac2b60a121f7ac48db342ed441612c34707680d0561224f11cb1265df93ac29330bf109244a36539e80dfc1f1d031be8a35f0ce968d2af610b0f055486934d68f17e7af1d9ad1c8f79a458923cb68f6425584e0bbf8b67ad392aa0f095473e4d374fbe90a856faa30ac979abf36d8bbd0384da3362e9a47c342deb84d775a1abbdeb4a83f48e7af83e7c24fb7373d685258cb3967222c2e0c5975a47c8b3dcdb916fe133d56ea57a037348ab7cf4a23c019177b61b5afbf516a5889649036bde63f31e668cf794c249a8cd049340810c2260af457244e37af7aeee59c9f72aa198f3192024906412234df2a8108935282c571382f4cd3b7ea449d45f37810936c5fccfb7db05f26764b05e2696d418c48217df05292aa1da958962b450389e15bdf2ee96fecb98fd15e8a1ad6880b4bb82fe0191e8b4964bbc36ebfeaa0d23fdf8f0ea2c4c018305cb6d544123424cb2c258ce23a0674f1b7741025b2f10ca684416b019b493d0b50e2654f0269de8d30aa4395d5e91cedb6c3415d5bbcaae74e12ad7be7828084c9c25f00aaade8ec4e01aa2fe47532a72a83703888e04a589d355c6765775c7df31888de20e35daf4389c9855055057a449ab779467aae1c482aa0022b2ae5f9f15f95be566f1066dd317250992d9915d27df4711d03305cdc7bc4f4cf0bed66849e9015f724f404014fe8bde3d09cf14a21ab914647041393785b85e53ae699e7cd5c04753d711b2a04d14f2991304751d2708840351c11106649e955751eaabe30882421545aa804f77938402f400138eef2ce003d3152231d4b63261ed179563a441c2e8e0e3ad247c79d0c136651df9d7b4671f8bc0d4780418293d17a2f9cf0572f186937025ca66ee6384ad3c75f1b8f6fbf4b76df050fe291a604cc9a24338026e1c7cfe90122244d7b4c919d624f200388800000 (by decide +kernel),
   replayCase 10 5482 0x2cca9a6c80c5144c2c15db81c8d5dc3b1d6a4efea60c85be31d0e2601ee091d565704eb4898009c272b70d7624e1a34b5d3972969721340762786aababa9d451ace175ecf143260d54e2351a28d503a1919b2da9e75cca193c2f5c4b9522649e1c69da4ae9b84df68bda6cac90b28fb222f68ea92cfeaeab50959924f8e09594a63bdb83311737280aeb5272fa72ce9ba27520eca42ebcd44a6661a87426ed9c8c251acc88d5daafb8804755111b83cb16ba3e5073a284c4f06aec99a2d25ed3f549c3f135674ea6a9156ea272ed3b5e8279101c23f27a24e1be28e3b66e95b23d971682d05e8260d212e9b8b49f05ebe5ef4e4cd4cc9ee09872e99e7a3bbbc00cdb2c1ba4f3debe4867d489b37c4f66db9199b31350a0fa655533de07904fbd0a260050aca89da2bd1365f9c1acf4390183752f3ea72e2b7c6dd35bf2c831bb32e1cab36559972fcc704a7d5b2a0dd03c17dee65616eae65256ea9c7044ec9b89713a4a5c50952690a8114799c07fe66e001b2c214464f855b2cd48c2b2064861ed7a3205088e27b2bf2b5e8428986c88a390084a4c9b08811123d916e7e2727c99f2b47ccb079186f6176c994d967669ecdd826267813fc826e05b58de6e8c8fbe967ec2a61bb28dd3227a3c04ba6c6be5e8ba7515bfba76cbb890a04298d7c7b5f4ba69d45fad51bd15ff45dd33cfecda2c5e8033e033b828ed20c8383986497a18a9289640c13b12c9fc14f6785952320be96cb83884e0aa634633af8cebe21a33bd3656ac4361594cc261248e61ae434b21a109b5d90effde86686601a6d4a1998d635bfe95836adb892a184c8240ed92350a09d564a85470c318dc1a973cd74c237e4c8c65bbac57b60e3044c2658aef825822574eae3a12942584983e1290aedb724249704909e1a61962ba60906b40ded2426f6b2348ed56001dd893923cfd838dec9934eb0c57431a40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c133v171 : Both (133,171) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c133v173 : Both (133,173) :=
  ⟨replayCase 10 3788 0x1f9b811d27debbc6e986bd7d712eef2478b98b36c3f2cdc8b9121bce5736cdf763f25fe8b78d3f177246038aaf37e8cff2874a2c966ed1a69d170de5c4f3edaa248abe61bf94620c28ed8f3921d378577f7e8cb1eda8c931b26e57595594bc0948b8b2fe298b2fe637538bb163986fb3ee96a89aaec7a692546a49d8f5d66096e525d2727a9156d0a37a93c5385a7eca6e5ea7e53957e48a5565b79ce7c4af8666288b6cd5c6b8d588eb6ce3aeec398e9590e3aa354f172bf9855bf8a77b3bd71d386c9aeaa8a726dd6b376ee3a897f20efcfcd5caf78e458e9470ba9b19bd31d270d90e8ab01ed62f081d53d1f5ac84f8defe4d44694b092c7411ca4d7b69c257807b88f83bb4ce52387b8838867ebea92c9aa70cfdf586edfd15658765b1f7636fe7f45b358fac7c4b47e89ad1f0d571be157ae956b6b0e4f3e5acdd221202961e3923dc48bfe3b98730ad549eb2d7d68ed955e20c316f7233101492593f84ab5e8f3d5ad2c78d78a9561255ca0343b1bb0bfda3fec28c55ff64592d7fd85fef45ffc5b72be3f7c2fb776b1cff706283dc7c292bee552787bc6fb748ebfc753152bb18daf2a74d278d6e5e3e6db71f92c55f914558b34cef4e95d2b89aadab74cd2ba81b6f4e99a69b48b5e6c67763d5b7f2f1d3522e3e25260000 (by decide +kernel),
   replayCase 1 15 0xfcdc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c134v136 : Both (134,136) :=
  ⟨replayCase 10 5689 0xc706fda5c267c20f512bc4b2c79eb2fb7678575821423b941a6c8c3120e87bfe4d01a0330d31e1dbff0c1f9ed8cbdc8cbd96423240f3e3b626e5c613dae525da9f1f22ff3d66bc27bcec5210b68b84f5d0bc52f2eb4643883296f3aed7b69c5bc84b30953f4453e0b10815fa7160c7c72e13dde5ad63246fdc7d7fe1a0de20c357ef29353feabb3f19298921a6bc071ffc5cd784f8c2ffe7c6bf55dff80435c8ea67c6a79e10bbcbcc003c309dc48fc3dac8c8279e1e3009eefbbf7ee6e3e3bcd93287adb66d78fba421a290258fbeefe0ece233f9c2000bc408090a5f2f9175c32f07356718f913f80e1ac244a61ecf1465f5cfe033da847bfc1f97ba12328694e90e900fcbd1976b23fd998c831d8571fcc3dac1d19fe379b067f97fa10015fc8cbc83e5ffe7802dfabf47a3207e4364ed6f5b5e25e40d6d1f7f3c5c0882bd70bf01dece03f60fe9943d828e91f40221f6b82f504be80e90f027b8fa403dac99a1ed45c2a1ee17d5b7b2ffc7d7b0f8fbda79c4ab83b5820e00c3fe1dbf6c117ca4e3c317ed75d13d7be4bbd9609eb8513d7d914a18f0eaeb5fff0edfb5f8552e130dfb4bd821fbbe1a5f644328044172e39b3c307593c1c03cf728b9736b70177380e1cd933b18fba8f8ecf7384bd261870e01ce510fe820c3816bd380e822b86a7df272e490701cf6a4e3b728837fb7f94c330e7bb7e128eed6925e3e0ea6e2cbde933e3bdfa0043a302e42e7a703cb28de23c1b331f6cccbc070e7660e06cd7b8dc5480b6dbce8f708fd031039de70a4b1e813be603c823dcf85163ffea56b6625011946585232cd8299665736ce40bf6b35bd8b1497ef18b93f18e6b6b1dad7edce8172f6c62219ce6579438ad868efc007c5dc7789e50871cf8af8ef1a4308f367b06ffb9943ad9c3957248748e27906ffbe7dc78d1c9fa4618f71f1adfbc3ee62e8ef48864138ec361f76dacf7186419415906d985c87ebd737c9cf709cbda3b3e3bc000000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c134v138 : Both (134,138) :=
  ⟨replayCase 1 13 0x3c400000 (by decide +kernel),
   replayCase 1 13 0x3c400000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c134v172 : Both (134,172) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 1 15 0xfce20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c135v137 : Both (135,137) :=
  ⟨replayCase 11 3995 0xf99be6355a71970848a9df6f7d63ec6be22e322e354a39cb6e6946bce3e2fe5dea1f1b7e953d0bc9eb02f700be369faf5a7f84460a6359d5275fa8a6d69955a4dad3837627f08fa8a1bd89e0cc35767f4acab773f08f9e5a5fc9f28be169f0b8da8be16bb30dceaebf5ff63b627f4f6c4efb5aafd3db1297896d1a70dfd7ed37d92fec1d99c5db13859a51695fcfe885bf9f5fcdb3edd98e73c43693afd69b1364a3dd89c99becc68aee647afdc9df31b668eaae1dc89dd3fbdd3a0c40831db07083499af50d9989b6d380c3c925752930a31e0021c978047c8edd4f8ead784ff0b7067e10e5859cce025b0a002e4c97efc7f9cff1b0a96afe0119dd45b39ff41d45483cc7b2cafca84146d086aaea33daaba8cf7fbae3db89f2d623c7d8695c8be328e3c760f1b3b7e76c35f7ba7e25eaac469d07f7bbacda9b4b917913c3bbc1b295cf8c9a34b749f74eee0322b4d9cd477d89b73d450dea386da3aa6addcb25911557830b0dfdef8752577db8bbba696789b4b0d97fb0aba95d533a6dc7d7227f415c9d85dfa3fbdfc5d7118629b48df511984966a77f95ee3fcec9f8bae4263cf0ae1dd9c55586dd4c555fbc11e628e7d4497d0746ef071724ad0f0dfc79d45dd3d9c9ffd450dc67dd3e2e7eaa586d58c55e2fc2eabaa4a72b472d71aa8878efc4b6312c3588e7f563d610b22b255cacc240000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

theorem group35 : Group batch35 := by
  unfold batch35
  apply consGroup c133v135
  apply consGroup c133v137
  apply consGroup c133v139
  apply consGroup c133v153
  apply consGroup c133v171
  apply consGroup c133v173
  apply consGroup c134v136
  apply consGroup c134v138
  apply consGroup c134v172
  apply consGroup c135v137
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c135v153 : Both (135,153) :=
  ⟨replayCase 10 571 0x8e6e9b42b7c4d26390b54966a202e7104b00cb3d57291602c5757e9d9923dd8982cda6b1ad5cec9e18eca0cfcec78f9d5baf0c1641b7a54d70fd47c88bfe745b974d1f823f73c880000 (by decide +kernel),
   replayCase 1 11 0xba60000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c135v171 : Both (135,171) :=
  ⟨replayCase 10 9405 0x1b2a9bf75e81a1e39b185e30058cabc11ccff80f8c1331405e30e7f966e35c6964ba28a6cbe96df5f1dbe36bd88aeb3ca72e97c6c5c5c9cfa0097c453c993314646e803f57aa97802d621102bc460ce411dce565519f8153be234c9b9d18ab3b698ddb3b4c7f901222fcea79104f9c2ed14bce020e6d4f4c5f7b584f19cc787f36e130de818557e14a501c96ff2567c38378003dd456ffe98d152416f1174c26437280120e31c6370001e3d0c7b18a036f1858d3d2b5f27765806fd6d738c957bf9cf9fce7e7ccfa8fb1172f51c622b9da8fa4716774cdc7a5366d88897a08224ab81383d2407fa0ae7f7238f4897bb882d463930d2aeede09d47a8ce1eed9b13149b7dab6300784a654b369b80019b4c33e03c602c5c4261ec084d4782786f027bba3123ae04e0fd5b2d99d52d30625b7c68945bb7d19bad06548838881ab6da4605ec750738a0ae66e568e53b9c6316c7948943a0c5d1621e27dd934409106756e768400d220b3865b4389fcf0239d92aa5ca7ced96c9c5bc5a5307cc791cecb3101de313ff295580dce9bf885009c183eaa9bf9560f18f108b25a59d70a833adac307cc7e0e992c656fe0e9905986399782ed4f8c34a034b093202b70e45cb727c331888a5e30c1f0efc1c7da9018a69944818176c1b247473bb2918a38837944997cb4dd33149bca24d31f007a8b39092280819c77e79592e564d57edafe1ba5401c7b3f660b192b65ae55b9609fad79ad1fe50b47b919d639d594ade78c4820ec351695c40190e2fa680852b8b12b4f9689f07c724b47116ee444fde55c3131e52e7f9f839ef99e871e820f231276f83f8233970acedf940dafb4452613c21ba1b1e18e62211e021b9e39e026fcebf079ac64c663863c9b5ece3b73b91c119c90976553bc6d36831eee0cd33cf028f90a59cfd110fe25d7bbbb3cc06554b6e1230f73e6d91fe25976558a850188ac6126330e5d7edcb30f3f65a9b73f4ab9695f112a09e557e9551923934ab9b5530fc0182472ef9187824ca98b1cd79c655e081a525606cee943a398ceeeee46962cba02aa2dd9ed998c965f1663e1a22123df7ef021bee027cde6af3856283a69d7d555cc7b24ad79dc324d26d12ad78eaa94c9ef9f95d3df3964176534384a1930904e5dcc65cc7beb83d0d7c974b321877ce838f134dfa0d0a86e74da61031ee5a48f9b63909f314c5dd8d59713e25d4bde7e08de9ece473a7f04eac01a397ee47ddbdc8367e04ad8f7c760cfd77755660325b9179ef394eb9c6b9789c5fabd0bb5dd8bba97884a011dc0329bf0ef10c7318c6602aa7f2e7eb436f94ed7836dfbb168f884798e645736a464c76cf4519390f534f3314c9fb22c61b89d2e6e93539764ce4dbdf3cdd9be388d3354971b91950627cc76350a63e0f8d790d5d4ddb7b69db70750829054c042553ab73a648c523160bc1169ce48efed64d348ebb369ed3952864b69e3929f0c8639cba75ae2dd99492e534c163e394ac66e47888dc19734c54c1bd3be4686472dd084e5c26e76e72a606174b30617e16a5679bf894786990c29903974da52b4a57172afd9e4dc89a537f67904f602995abf52c15532a7155d3e6dbebb46e2dbf86de98f154e9535cf8f0bb6a0ae889a06ddc93e712edf5a7ddc24620000 (by decide +kernel),
   replayCase 9 6149 0x554c11105dc075c736abe99d8e4b379883c76fb83bef6e55be6adf355bcd836fcb13a723258ece870ec0e24906e44155467c0ef8f3548277886ac75241660e7825064c090542ef60a6c3e4a0ce4a8c2af0324cce94b4f359f338639670c6c540f0c0782c51c8a6c6421185bec792746edb2684bb1e733e41c3d3a18b390c63678e597dce93a3332cb98786846b2d9ecce9294cbb1f0e6c798bb1d8289b3b81e78b4ffcdb813b0d93c8708f665babad7ca55054fdef6d81d92ce587aa42e1e13278521b66e43d53a673a5edcb762ad9b57636fe264a2c332fbc778ef8d4e332d9b90742b292a798f31991a1705954b5746e832f754c5567416a5d3862214b5131c8ab5c0f820cdab5e06487bac878843cf079826f5806ba3f968fd8fbda2304f99c7b4544f67ff17f0125b67cac41d2c6152c130f82c4fb1a47c7212647af45428ce15521af6bdf1978eed0130692a0af7b7d8dfa2bb7c434b74b19d70c618db3d558626740519995a26403f4477cb65696659a247a97240f050e5bf9deec8d966858e4f384cd432050bbca667962a15591a58a363fc42aa0ace8de806d81eef32cd12255532436e8149c55360c3519c5adcba3abc42ec0ca5d246aece6c9361d4636c46f845b8aa04036d4ea8d025deb843d3a78ea04a218e59356b51d6a53eac189935749083aab8d280d4bcbe6237add94d94d92b74354f8446dfc531ca44b3a86a928d96e615787ea932479f4b190bf3845b944128c87b665bce97e4a2a26784368b37e3ad4d9be722373f7e308978cdf7dbe295f71ccd97b4b520e86a8b00d4c76073ed9550631c7ff85155ffa6bf252e9228c664a3729b372ba4b4a955d1fc7fc7e5bfe540d06337ffa6d556384ccd85a2f95a80ad32b61ee561d2acaba6ca1279e20f861954c1fdf3a7deef79b08667504b7cbe654cacb622879a8fab159e2afa9a0d5eef2e664990d0cab76639559a18adcaad57a6e7249bb3958accf2a96b3160730b0c764674263321b6c6b39cb7845c8968a52ece79a87360881c09b395a7f6f717e25e24e04d107553c2381378737cc6c937ed99e194d92e924cc0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c136v144 : Both (136,144) :=
  ⟨replayCase 10 2888 0xc0471a207b42259c12fce07a7c7be4de3dc0b2c010dadbf653ff3bdac256b6d55991204f51046853e34b59a76c7d8fdb7dcd43c01fde978220415b2ffde1e07b270c20aabf07441f0a44045509910273ccf5104c87f009f1a4a11bdac4b64484f0d12a93d2294ffcefeea8d36176177c7f264b75ea9c264aa4784f6eab856a39912203421e09e913d49de41d4e9430961851a7907be304e6352994b2921426cdf23709dfbe13c32872370d8f3855a97236cda53bc694cd30a765a995343b4e5c43e21bf6b84235c3cd85d3d5964b185209e79f0c5c65b00e9e5fb50b2f8a573d5ccb088d2119c33292ad5211daa44f8d36e8018873e2a7cdc7dacf1a002a8742440120568d12899708e20f8ca32f85313c69affc6be0007ff35289baf3b2d1a6cdc7cd348010b4a9d3eba40bf63dbac549588d326e48699653441ac634e584f58d118bd33f9a0679e5026ba499e05b451ed16dd75931c0f2adf5c5e3e74fd7ab8d10a5b949ae917b3c0000 (by decide +kernel),
   replayCase 10 2457 0x1809e34869259026cca434afd8d63e6e9712f88634ebcb0a6a8d3e213cf1a1b9854968d12f0e597416024b2c598c98ab150cf2dfbbf659c963d247f1a4807cb9494e5bf32e5c640b050587806f68cb1bc691f0163d93c32f5b5b2e14bfb3c39d0735597186a9bf754b48d36ebf26d858734b82f682cb836eacbedd71aedd10034b0f2aaf356bd9e1e6aa30f0cb60df92c6453ea3180727e8087109c800a3278184294c64c0210a4c84f93d64b150d68d16dba59198068203533a9eb22b0d13d24563fc69a06921dfba1b6e8fbda51a47e273cfe46f10a89f1ddfbe465110ac145a5ce0f250f512c8842884f032cce594a728d3e219bb181f8c0ff88417e672067ccf8144f05fb49921f64d218071a6e267958696273d2c4f78899d8fc4e4b12c4e143d64a348a41c6bd787e4089961a2329e8a40000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c136v152 : Both (136,152) :=
  ⟨replayCase 9 2670 0x1cb861a604b726317c842584b1e96e4f23ac23d2e47a3beeccf90d6eef04f2678b4fdb2f16a4b84a8221e3512e15c4c0503d5d0fc8c55509909322e1450a138077997c96475e432355ca7bbc3d93e4c6360ed171df2343568407d9f5cb9fb4530bd8683560aebaa252b947bb0f6a59489b93b36b898ce08036dc2a17b1844725a16b8fcca1561af2abb17868340c650d2cd4fc87f04fc5d7b9d8c298150765a206f860576593db76a24839c206c655b92bd593766960bb2255391f32b0a30bc42b042c587dfe77a6077a11b3e5e0af37f1abbf215a1e2fe23df481c97e4278c956c17550b42bbc0b20bf798241c37c9892cc53d9a545f702f77e9cb45fe1bf396d6a1e43ef7777925cf086320c820cd3e18c1b4878b7c301b3ec5864d2129ca7a41f079f6ba06294a1a5d66ab314f5ad516fcc9e86bfffb942206f32c7c34b7e70b5bb5a82ff97357b079fdbb09e0000 (by decide +kernel),
   replayCase 8 1370 0x32c08e5814072642a58f2d5ef09d192953d7767d63a525b9034dd4eb0454eda8b3e70510a7b641bc40f1f08eb5c95a84b91812c2c83bec3086cfc91078eecf9e7256a120d8761ad452471e1496390a4fe2ead3b429d2084a5aa1a84e9298a289cf9c9d209f191fbfd44ce97ca1a11c7f492c2ab8f584b4a567ceab9811d67d65a93b3e74647c34eb9021a75f2a690f2a6d306d43ade2f2d6d3056a2aa7c9f421c97a1926ab60da7566a8c640000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c136v162 : Both (136,162) :=
  ⟨replayCase 9 2163 0x6165ca500ce7f3f769404df2280f92c1c999c5fae495c6494cb803000b6be210a33189711e795ca4fe7f1927ca4fe153e47255d710039d456d6351b94405c4655eba218c0476ec060cbca1eb846b8e350bcc7855fad31443db5f86060878e5c215f9191da5e738063e1af501080da55d57c2279e17070d70f3614f92d7a4d7798ee453cf83ff52a6f53f38e65a60f1bcfa01fcbbcf60cb4f1e3801e77407ebddafa62007979cce705fdcaa2c07270438c52309cc7e9393082072173208b600f58a0728a4e4c2280460b970895cc9e2ce88b95c289311008a04985004b94a64b161455426c1aa8f1e0b387723b902554c0bb9476cd970029d1e12eab9eadd82631003cedc102533867e2ae23cf28820000 (by decide +kernel),
   replayCase 8 1032 0xb287dfba76351ff6346aeab874e9da6efd861aace89f13103e5138f0eff46d7efe6825fbd58f338ff43786b6beaea25e70baae17558ef1232f1859a58a398aba424aae3c0a3097159fc983bf63d3694ca7ccb7ecfbf7c5460a588847241cea90afd87e6845814bdb4a6949412920c9ea0826d504c545bf72502897bb19be89928c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c136v170 : Both (136,170) :=
  ⟨replayCase 1 15 0xfcee0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c137v169 : Both (137,169) :=
  ⟨replayCase 10 3737 0x3b8cd9d677e284fe645d353cae2168dc6ba3aee699dd8c07e32c0766eee219e55d1c012c8a98b5f010e2d5963dff8372f72c969960f69778f59c26af65b51abb9fe2555a7f1fa3b74d44ff8be03a344c5321c5a7e5ece1f174913bf0b344428a197564a1082dfc5dc42088e9e61d5398a95bc9275dcbc89e2ed5d771876ea34a9975513f1778baf2257f36f2f22e90a99c19b3c9d9b9c6f8e2ed5c9ea32d33a8dd2fe27e25c3b46a985d74d475e4dd338babc69ab08d6d1ff14a65d6114c94b4695d7502c4cc20488c6f3a0205fcfa0dfe415f4cb2b1e5fd022094b3be4ff2bbe3f8bc5308a64963d6498f2bad4c85876b0eb8f9d2f24489e5ce4d636ccb21b0ab18bb4aa18bb4aaac5a0680444170ef58f3d6d8f0ac4498f193aa92b30255d562ba092c5cc57298962258a9c1eb6caacd7e3e02f4c91c421623198d6493cc64bf84271b572bb8bc2c7bb17f6a7eed71fbb4456a92c4a7a10951c80907aaed503dc6ccffdb830f1f7d56400251650a7ceee9b327c8420eccad64955e8dd9951c6ce27f1cbad6db32416ccec638f8e7177e73da0fce708588071b1e43c416ae36670fac90af021b1eb0709acb717d1a8ceffc5c4a6c7ceeaa69448e964814ca9fe4ca93e6abbc9b53f710f12b16242beb97b3b200000 (by decide +kernel),
   replayCase 1 13 0x3b8c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c138v168 : Both (138,168) :=
  ⟨replayCase 9 759 0x491f6afeb5f4ab919fbf4341b496d9c9e7341d5163aa4b60f1c62e4e1e00f818f696386f1c52be9497dcd143242899ede2f65e64d01a2b007fad5a5b4a3a3e64269c7478a0bd05a41631cbaf411f5b1e208bfb501a102e4f7f1c16d8542e440000 (by decide +kernel),
   replayCase 10 1046 0x248fb57f5afa546da84c7ed2f9207b6779cd1e7b02d8edaba28fd038089b0b3770713fb53405e0b7841c46f6b42767688e233dde750344da169c1da1e893804f139d1c5127c37653662a6851dd8af80d0b43684e1bd9a006f6aa073063e8fb6eaa6387809a46e751367da0dec377ac131fc6bea8157bea811c7822843678f31cd0c26c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c139v167 : Both (139,167) :=
  ⟨replayCase 9 6135 0x60c936527a04f4a3f33a71e61b5302be5082021073e2108433e274e19adbd31e98810c608455a0ae3d315b356caa6107a61f811054085f89a02c18aa92689b0b0729de3f4c0bfbac237e044a26af35abcd6378a0dbc9bdaa9dce286fff7ff9e3bff3f16150b2c20cb57c996dba05d009205afc3e5947e862a09baa4864b0c2d67e56c93bdde3e4bd3d5b3f020e68f2977290c6f5049598002ae0b7320f5c1705ce29df6efcea02c8538c7b85ef842cb5b4976e5b02b6e55adb71e71cc69baea30ea7cc7e23036ada713b31a76a73071b2060e4f1482f1cc6eb281c36d284d3827832fb1af1dcb8f31ada6bed1e49b7dae5babaa929839a114560acb6635823500b77b1b29955b281c137db279a05b7377476a9d6d543342484e921b6d326d2da71601d3d51b6ddd5b55fa1210a19b789de34dd981d98f90f30ffd68469593c9ffa91d6c9b6ffaca6cc66d0bbc0dcd591b68dd545a62916cc7fd6d8a396512ed1de66d62b6e4cb28335986c675db9d9fb55f0d7cd5f357b52eeba84c3c453d48f208ce90791b2f680c0a9ea3579be4194f30f2c1852f6303b7ce1904c6720ad7827e2a0a43383698ceef9272f5fa7e2472ad95f2cdf34049483149d20b86d97a57db06db4bdf4b3bdd24f6df41791109439db9be42020537c69f1a21ce6a990ae6be4075c8e842caaaa1e593092977e434a69168849f9aae7ec295cd7a64396ffc0e7ae5be274f04c8f777921d27de55826cf866d74b19b73b7322192ef5ddd4a62f362962a62fcca878dbe67fabe42f90b5eae5d98fa4ef1cc58fb6e1e41a37c598d76701250c172ef1e1cb766bed777e67b760b14559446f2d1a3e361f25a9a9f8bac63e3657c1f23c84e304fcdf0dd1bce96a8b11622316e65cbb973b99d3e42742ad3f5cb2d6d72e3d425d7e72e1d7994017bd99faf4a6fcde993730b6b4d3f3f13da156b9935b661e5bfca95c69e82bf34cec1ead6c1c39bde00538039d808ff74f25ef40b4f0147e3f1abf14b5a0b1eeb21a6d0eff2be1e540ac874878aa4357c776601b42047beb97d356d4eadae40ade3b14ebb0d79af183d7d5ca60000 (by decide +kernel),
   replayCase 9 3784 0xb040cc0ab074c0e87a606dd9aa59ae1bccde98885afa60aa20351000ecf22d070939bece811ae198ac739288959bf2a235fe12c0e5ac2217475d3bcf2caa0e28e28e31d2f590146518a4e39998e9cbdd393373109e2362b27236b62b1c6d3556f5900e6663429c4344166b7bc8c004d6f7d113746e5c5af77cc08084577e4607bc76de6e6858dab72da2089051998ce6c8b57083aa7a819e5e4e726c815d3e34659c0ecc0663036d98a33befdf76752b2e856dcfb7b9d2583bf5c7913be87555553a68f138688fa60b497748a7019ae33428ad38801b32da016b5c3300f3b6cc1402cf8c96f714e15a2b45396f433c12833b06ce7dcfa708e659bd5e542a0a599a4d942a01b25d5bcfbcfa1f4c22cc76cc2a84462e62173777dda33e982e0285f3ec5137346d653d310b9b9a48209042c34da33a15988009fb37494eb0a8574381844276cc5b42c2983b9a2147171fb6f1642bbd2ce3f76714360238fcccb002df928516ec346303e0760bc7ea21056c1d04eb35a0e973212e9aa9d75577dd8d9d2a01425a2a0c762599ac2cf1be2df9d1b76f93e6f7bce48572a232cb3dd97b85bfa63a07317c7748340b34823e98bf020b2c3066028425d213146c8255956559321096840082963b6192b28315f6da0926e170963b64ac320000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c140v166 : Both (140,166) :=
  ⟨replayCase 8 1993 0xac2e3061eae3a0232760e3f1f95541f050fe691ef346af15698c3a7db63fcd3a446a5f2e7017469acb19712a0b2d65b6acf72272433005864d59a86b819135a32b5788891b080ad96dd3278986c30aae7bb16600b283592606ec612dec723e033e233dce69c458887bcdb76d187cb972e403446ef72b5d758fb4ae4f6a21e061bb37984ec760a356af1518c5ec0921a6adb85360543f11691171e247e1f6d130cf336617afd5515905d8a8e3f554f118c3f34f382c05db6826cbd1e07397c3bfc66a2739f8c008975ccc026810b560c8ec8789604d0c367636b2861e1e9567a0887a2a686cec1c7e2383c8f878eee7f05396c1730f39de6bd80000 (by decide +kernel),
   replayCase 7 794 0x1e66a19d0475abbd8c04411a8d82dc6358e52890ed269af9a36905815b3b11b50feb1d6f1b22d9ec28b586ad44755275520adea9c0da5c6b4561ba16a0296a23926d6f0b6e16b796f2e0b6496868cdec989d8f6c0a1f69b65b5118c111961ed224dbb440000 (by decide +kernel)⟩

theorem group36 : Group batch36 := by
  unfold batch36
  apply consGroup c135v153
  apply consGroup c135v171
  apply consGroup c136v144
  apply consGroup c136v152
  apply consGroup c136v162
  apply consGroup c136v170
  apply consGroup c137v169
  apply consGroup c138v168
  apply consGroup c139v167
  apply consGroup c140v166
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c141v165 : Both (141,165) :=
  ⟨replayCase 10 4430 0x758aa895c761f07f61b86bd3dd86e1794ed100a8382f4f025343a7b6ab63d785e646d26269af68b83fbe369dc1e10166f79e0f0b4b4f69daf4f761817c8abcde82e5b4fd3dc1ff24077a10060f426f00335fc2312f78c23421e1b541a8c39af6478f5099ebf87b71d00a3c09f243541702f31fe380fc72d31ebaf83e8ee52f7db5f920685ea5e595c3e47f2cbb4284d1fa1e93dc7e84d80efca12ca2d7df613d084a033cff7d8e536d342199575da20866594d7e4d690f6e3a15fdead7d5cf1ae836425384bbd08de163b6aba005ed7f07da754abd3cf57ac7943df05e1763d792af847b8d6df1135f2236af10e77e9e70124ccf84e338c489c325a3e662dc49b6877575bc79109c4536d8fb5ffe8563c725b64db55f7bb42d0fa3ac7dfa1dc49b64bc3b7e9b3aafefb0ae476ae7b49f0a5bd473c1ac77992c79380573ad7d8f4d76af5817802c7c08a470bccb11daf3db51f0f968fc1fc51e002c8cef1f2eb570bfc7518c365f09079c42e1709fbd6ea5f0906680b85d399887843d3c11c9f3bc7a4271ec2501e15aec638e1b41bdf615c70f0de6bb5b92d71ab50a038d971df4ecabf7273aca683ae8cc6b34519e5976e4443c099f7caada361ae82f2c93273bf136449a37d105db63e5f5f335af83644929ba0843cda44e26cf7225f0be193af84833421f07482fd0e2a90644b7d2b4884f09635e267587a44da05eef2e35f3b36e05b4ed4f2842800af37c16b70150a3c90d84af3e0fe56cb7cade2ffd75fae9aae1014f0db8fd240000 (by decide +kernel),
   replayCase 10 3109 0x3ac5547a78a39725d43b0f83dc1432ea08386bd3dd86e00fbd99945f77e5c15ec37dd6b518d0d3bda19e2b4426b4edb9dd3d2e02d1707fe92b4fd3cca13180a7f61da7e9e47813e486aca135e70a71f72983df6d7e4866cc4d8d253b295748d1c20394dbbb516befb642d86da9643b6955ca631d2cdb21b34eb2da969e1f60ae90ae2ea48dc06cf07da757a79ab84d094e879ab1f4cd650b5dbdebc94ca39ef601c210fca75fbdde014ee66a6d862bdca9bad2f780b5d9638aecb092577aa8886949e2f021781041ee3858ee7e5a9a8934911cb65242decef8111c35e5d206db853afdbcca5e5d292175e20f12275e74f32993c063bf4ea523dc8d2ae2522398c65c1e526979186396464966424ed4346af7abaace4b2cca42552475b51cbad5c329933abddef2c97bd4e194fca0f7212592f7a9c32ea523df07f25bc9eaf765b0d043df7da1bad3aa166278daee2a69c40ea85fad9d20eca55c8138a2d5d678fb2d0fbd037df4f52f795b07bb5c0b96ed3f8bed3f7c7f5d35b4ffae86466942da7b51561e0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c142v164 : Both (142,164) :=
  ⟨replayCase 8 1923 0x72bb071352b585574b247d6e3393212843fb3c3bebe6c4d0598d3c13a9bad82b1c7a4b4be4ab5a8dac4273519c37ff20f90585cedcb094fb4a53ca7c41e1d098e112a5d3d51e49bea4b498a447c21a89ae3ba89b36c7708ccbdaa3964986cb3d961cce88c7beadac9c52c0dedc1c79d1b9e3c9041cf9c24dfc8836888cfc8ae171cde5423543251478d31090ff98b07a9d9efc66d761286912ea5dffc685ad61a2d6adc937c4d37f4035e028986dcfe8924e063822feecd0227f95d9f6754b67b4f72c8acf72cb6bf4555ba0b6885b0de886041193251a6f948863440599c8d8bc9df051e59bca80ca7134498878bff000000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c143v163 : Both (143,163) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 7062 0x1832d380db5bf1e434c888cf4ce6daf8da846e7d7f7de8312d91d3b7fde1e4a8c2df8f3c8f23a76fe84ef0b68c326b6e34b41a539b65f32d90eb8a40dab16c869931ef068f3cdf73138df1d3ab7c9bcb6dbb64c90fa278facc2c64f2bf45b858e1ec5a6635086fb5369911d2cb7937548c6758395fc6fc7c7d85b1cc4ff27894c9b588a92e1a3c5c6fdd5e3a62c297331c9bb517720dffb0cc6d96b2bdcdd87d87b2b2692c24f9f53bd64b0b9f497ac4a0f390a0dfa537dacc745d8ae0c1baba0b71b954d95e69db3396f9aff4a0e38f9a86c1d5ee3f8c39938bcf496daa58976ddbb255f71bb0b7307809252c2712e2463916d1b57de26398596357c42365b29a38498608b31e4dd8146bf61c30e0f61b6122210ada195d6fb52b53d966bca8d452dab78d88d9b1c3af2d75675e574713c151b1e28db7a284ad45a189bd04f055b569f9fffb64e795b56ae05505475bb278dbb820fed41c298a939b735741ecd7479392d83e143707c29b0db8f742a41e39243b2ff684c28cb7774dd19f6a6a567ed43b0922411945847a2d8f45645a8fa04f1a2a52270e0da94c770722d8c3d7c6ea364ed221dc44691a8b0e36d98a42bfa43041c2a449e2c51625496ebc04df60455ee1c6db0f52361da497ecfa95c9a26acbb65da23bf4a12f50b66055d9fc1c7eccad48e20ae63e16e19b6670e22370a1aa158d492dc6eb2c2a5e8c50f7db53b8d1ec7ecc3148acc1188564f4398668c9e3f1650101792d937ff35560ccd15358ba0352eacad752e8e5134c98e3a2e8c69156736b6c874f8fa2b39e9048d5da8237a4786b27f859a4291856863f668ecec3fd29a1a4db74a595d015f282afab2ac6d22d508aa1e37c9f557e94d06cbad9859a0cf1f372762acc27dcd493f160db0ee457edaddec36f4ec3501f6a6f4ec36c3522b0c9fcecca791aea27b4b8fd46d5cb1c94b517c6fbc719f3d34ff141770cdbf8c266ce50a46ca9b0bc29b59ce5ec190afc0b7a6caadc3534e36bbc64f92f8cee450dcc95f5773c5c840790ebcb09a36267221e773ae729593bd485c875c7e88dbf7ccfbbe7a6992c5cfa6d4baab528f9bbef73b619521ac531a9096507bd23e3e577a7c06c6a4dda2470d0c3ce7274615f5ed44f948444a385921c9c48c0fd7c3964b39c9c41fa456229e919a6523fc59bd43f2973ae72129f913ad9bb69f92fdd7f92fc40eb661475aeac5f6be30d55f8176bf3d7c41f57ac8e9a12c0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c144v152 : Both (144,152) :=
  ⟨replayCase 9 2930 0x30520c27a1b3687d9d17c696b12864295904836d634b207875f82ac68d927e7803734fc0211ebf3f355ee65b508d29ff04c6895ac06a1b59a86c7ebf5ac99d50a176929eab8b21afd1de7e489cbb9eef75eed13b6eaaa122a84c8a8471a21422a7edb91b1325a5a00fd5c9a192d57e36d9bdb7422fbdc14891a729ebf02341e846d5dcc884f44d911936de64b6bc031a5b51c6932244b2d65b5fa3b8bd29e895ce844095e9e7a2a1ed93818014cc0d2ccb92f7af69f7fc690d31d33a1e218d369f3de5ee1bd954382c729e4b43d783c1da9f2f247d331a5327a1ff5152a1ba783970846bd658543857258c211ee9c6814bf4686e306e37a3c231ad1a062f0ae30862ffd0cbc7cbebf2f17acbe29822facc0ffa7d5847362b92092981347d1e554899ea838f08ffcca89ed9242c40137af58e4b4069f28588865ecab1a25dff89a2fb10801a79c170791101f90be326c10c5e4482bc6890c2b9508bd624687af17e4b28d71af1a2fbae7935fa2f0ac0000 (by decide +kernel),
   replayCase 8 2569 0x19622f9c88102a18d03d789052f843b3478634d7ed2e348f0903ff52a8cf0a0a9120a2397123cf40fc4e1c0e7a11a0c2825e260c6839cae30634583178e2f0ea8d50b538f6b8c104b8ac4c78251ddd04ddfe893921d9aac5544f3cfa800878d0f7b29502bacac48bd69ad670b0c211f3aac9438b2c1245f1a2cb2241b161825c0e509c93d4cb0c21491a056180f44bd9ab921e542cb9524e41ced7e51a067209ff1daaac5e9439109e1979c20b2c30cc76214238d0f89a3ec909033825131f132d2e133b4984472824902342c5e8922f5921a43590ba0b5b53e6a5b4b8e2f3e2f48688f3ace402ac5d8a9a8078ec32ac594525ac18bfe4e01eb4e4c122f4831a2b20cce14831a155542b2492c38bee81ec14f8bf440f446758722f54733a401a5318ee304848bc73fcce780b2e4e540a2acc6594405f1a063e4d60a517851f3f9480000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c144v162 : Both (144,162) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c145v161 : Both (145,161) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 9 2858 0x3058501613d7bb7453613e42db0b889c742e3e8e2f5603e3ed5fdfcbe098938fdd7e24a43a072bd8cbe37af23cfb3b47f619e741f04bcfbe9e3795b0be243c92020779e9fddf4bd47584b242592b0d60f376cef77f92e3fe6e06ecde5e4e05838652dd69aec2220210497a968171f5562236b3db2a4a9eb3cfa73690c57a499ef26c168a6d576cab60d956c851f6e726fce52663f9339549b25a1ad4c710af9ca8c4340129f01ddfcbe478381deadb0b4d38fe14da69059596ce3eac47ff8f40c2b7b2caee1933dc34f1869a5e503c7e0ac2fb7b4201478e7348491c1d58a3ce8551f24a5857503b87aa2bb209208aae236262638f6c4761e28d85dcb26a409e23b64abbb2670abda44fbe40d9d3f50e6a11cc968c44589db2ca2ddfdb9166bb6e9a7595c8585f1cf76a24eed4adf2d0b3550004e404f929374dbca28a22f2526070a02ac02cdb92b49a89a8cd4e55a6b2829fc1a1e3e4f8e89aa4b2cbcef3271283226e1260000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c146v160 : Both (146,160) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c147v159 : Both (147,159) :=
  ⟨replayCase 10 4715 0x70d55e0fc09c1f813813f4d980a88fd4c7b47c2b08167c697755ad937ac228d7ad4a98158470fc23066646cad6c33b91153840a94156e1410a03853dfcaaa708f404825cc3667ac7d3fefe0b6ed86d05bbed8578f3affbf55fb4045073ce1231ed8340b687ae5db0878e799c042bb1d5309406d5a9c10427fb219b424f849e26d8530a1e704697bf90304e3db4c8d501c207db30c21b795e25897358ead40708ed9e0fae067b6847ec1ff93a9625cd6755a640f135c1ffdea0f0709b3549ac35cebba67d71ff7dab7e86143d7bd28436c2838e30a4221156d5ad4e0e146c31ec9210d6f39f61869b18615f1b8c3803e37f4f86646972cd56bab6d4f12df0ab48db35d7156a0862ac54835f7f08fd9539b0424f7f213bcef5b64ee326c393f15716b5fd37046880f1f0f5836850468410878c074efac12407048234267dadb153634ad8aaadcd64e53f2657cd7f4dfa7c23407e59f2c8e5f6ddbf08d099db1209b615693cafb619768209abc2790e13198f3a11b3f32090c221b9c3580e4c0e2af263ae353499c4e6ecb7933618dd966ceb75499866893cc22646bc9b295cee7fbfbd3f8a8c47ff93361b1f49890492743cd89e1287a1ec541879b3abbe4e31b9100ea1f8e7ba8d2ea98327572421aeedef26d006b91c613f863334b24157228208709c09ce0d438a84623ab668db7849bc3f6b1e613cdb76cc233dd5b64ee5095b46984f236db85f837f9b12340e2ab06f7caba33fb8044049fe9f93b937d3e712ee8b95ef7fa7c15fd833f9bedf042608227a7daabfa6d5356cde6769d8d4f2e2752a65434ea040362f7753cb80000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c148v158 : Both (148,158) :=
  ⟨replayCase 9 2875 0x73f938ecb1ff1188f0e491590860cd82f97cc3c97b4fda70c431b2266e16e1db0860c1d1190773718dc5568f6db75fcc5a59356c9fdfa104ae36bed3102c99838c718feb141b2af9dd30b5f88fe23554d60d8c139b25b2272533ec8a46e704a676ce03b6133df539b2bcd7a3b11c8c81ab534ce1dc9d910ee6b51ccf92a67dcd88c611e1f0b70ee69c138c77d57b9477b5c24feb81d35b94c1ad60a671910fdb333e137b080ae0a561eb2d101d6585bfd6b210ffb33b3661ad85743c06a4a906b8478c7f59f231dc803e7f6d03e7038f20db5d705a1fdb3c03b9a0aeb18e4a87f189faa8edba1e2ac5ea2aa1ffacf00cd0ab6f8c95521e7677c8eee3db58a51084ef699e35372b4003e86faafb8ff11e05578a01cc16ebeabee3bb3cd301c6375d4bd5a4772838ab76d446a4235e70d801841b435f5df0771dd81765c076039d7f465d75c4c504c6e51f7d5a852e03636dc491eb28c66a58c20f9a79fce082d612daf3ff9a7a0020000 (by decide +kernel),
   replayCase 10 1657 0x225911edd3da67606dce3b109c7ecc6cc0183dbb6f8c30e57f2c7120f661832cd686011f68adc62f6318eb42c0206849725c5c8c65fa4c103b8bdf23fe510312020c0232901b9fb74c0146e8ac37b0d82446b0cf872328ba2e31ed506a26bc8cdce870764eec0d24067c5c7f18b7bc53531715acd0633ecea12818c8e8716d2efbb8af699df6ad7488ccf630ef90916b177929642f6096a07c5aded0b7f8c3c9553b12021f8cb7a5b3ddc57b1ec0dde0e5ea29bb6be40687464f6f16b0de233baf07615f232c7bedf670281a181cf20000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c149v157 : Both (149,157) :=
  ⟨replayCase 9 3853 0x186d82efe299314a0b53e5d4b50dfc9b5488a6db44a1073186dbc2c0a78996af65d8407a3d298d60d39043a635c6b729ec99cb7307ffb56386148201ac92c16f41dcd7405b71a8d42a071eae82d98c33de4fd55aa97b9b5e699c8b68e22592044172897286ba93db5e17e5e18549e97272f2e4e0848fe790d6236f588c8bae870bceebc22173d4544442d5ae5f0a0bf3c24b7a87b83137c86bed9ba5d6bc7b05cdcd10b4ded4b31931d71f5e35b6e2c5de34228b17a736cef6c9dc45b914cf286d9cbbb913b92ee449b900d29dd4693caf9857f90f5e9a3af70ff2588b722999f5682a936d1f7727dcc16363cb3d41e612ab3fcaadb6ce4edb3da7955f99770a65f9164375de00cd2324079cfe28f50ecac078f495c92b94df9ab6028244065dc8d97f7cc92acb3276d9d72da550cabce8765f828f4bbaa5bc1ff57bd24ae7b8696f02575535282e2cc13bc0bd48bf3b4ff1ecff272dca08afcd6b2cb87beb3badb057da4e516456ab54bd71ec5501ab415b3a4451248a848bb67c58bcee871153323c7b2753323b6bc8a461276e41647ece20a36dc85f53f7dbbdca548fca90b415f65b6e4b9776cf6e572957532c836560dbc1c7bda3adb6cf72359afa7a10aa6d704f7d9ad5aaa6990397f05e7455723f10ab555534d77e5267e5f9553c160bec0000 (by decide +kernel),
   replayCase 9 5255 0x658b0db14a59f413b5195571c4ba9ea0c2eb179502b0d2fdae0c7be3e01559acf57980f3d3a314a93e80b3d7e1356724c0b5f9592e39e39bf1d8b42c4bf97f6cf58b02d48521cbd7e376bb17b1a858b2d88119272cf27b66c0a4f746aae33a9292b0c894829131c939e38909880f58135c8e4a88f25f925513c7a8524be86e6ec3c0f287836c0858d02148782bfb01b7ed76df09c605e2aa4ceff1b059e06095a9349b67da4db1eb137ed60362ff8f1c4197f6ba31eee8a3ea1183b72836f3fcd55fac02eab283d4295e594cf19e448f192a4212a43e8100db208ac0f40965875ac24effca609988bbd6b250b292e4de52809a72f29350a50b93c80589831ed26b6c13832f80304a5805298b9912cfbbd0936b0245c13317322482c821722d17461eb125ac6fb8cc146935cfb67a8cbdc7d18d3656e728f2dd1c4a30a5276d140478ead36ace3f9fb564b72d916e6a0d08582860b592596531f9196dcfd88f0164528d26ed712a4368d4a5e186ad1a780bc8c5a513dcfe3f422a28f12e2522c3da3c22d81499cdba1ce6cd94e7dc230582deee8ce87e8c4835ecd6da123b3d2e9dcbd5f42c0db9f6e4740ed1f3edc819dfa82f2dc8e64077d7b87cc80dfce8742b4ad228e8c3e28078cf31517846634bba7ccb8cf99708dee6dd0bbb5bb4097776b1ff346f13abaef12811dfd50693ae3fc8b772ee73eeed73edede7c6df2bf3ed7ab07e8c977789d6e46177590f1ff43dc8bf1bb4eb897a2b7f16025aaf851b0db8f852281b6cf20aaba0615145b7d4211eabbdcc148871c80603959710c4b8cc8305d4c4a11fd53e5222bdf8e42bfa1f5080f0fa8400baa52fcd5dd8bf042ac9143e372e3308397afc62cdda2b5d952acdb1f8d8c129a0c3041a4002a42b10604d412f107ed702db817f1596b2613c1a0000 (by decide +kernel)⟩

theorem group37 : Group batch37 := by
  unfold batch37
  apply consGroup c141v165
  apply consGroup c142v164
  apply consGroup c143v163
  apply consGroup c144v152
  apply consGroup c144v162
  apply consGroup c145v161
  apply consGroup c146v160
  apply consGroup c147v159
  apply consGroup c148v158
  apply consGroup c149v157
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c150v156 : Both (150,156) :=
  ⟨replayCase 0 0 0x0 (by decide +kernel),
   replayCase 10 1744 0x97b551fe3843ad41fad8e7b6d33db5b1dadacffe4fad9a1e74b67000e9c2c7b601e74d07706a09c8dc93fffeffff93466adc7e56879c075de821d2d9defb25a8d65ada6897ed03db5a5eae05d6d6a0f290881c021c5afce3ce96ce8512f50dbf261edb604f8b9edfe1fe0cf1393f8e50208b81409737ce853b71cea063669176b642e4ec2502eddecd6d14378ba5f6cb18479da7e35dcba8cb3404134606104d1488271fd2ff1836fed5d2fe1e8a01fd3c446e23f90007996e58e583f028040b27c80b7e7a59b7205d0dd671a916c7602ac7452132c601e39b860000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c151v155 : Both (151,155) :=
  ⟨replayCase 9 3040 0x9b6b7373f6bb0bdcf38d06bbb98e4e01aecce377aeca173efb218badcf6becd5d9bb373c4a463031c2e3185c0a9e91231588082acb281212f33aac46b8b9a99b016123227841892244bcc6618be922a0c40a6dc49beea0aef3085a9c3bb3ea0ae60f4646284e2ed59db20b09389100362443966018d6e7f0b3adb9bf91282310717ddd036df75bc83c6d79a43b76f0636ba439167601109c23d6d6efc9727619bf9c5f22118ea1001076dfc9e556cebf1e31de7756db5c5bf9314094524a1ad331da7db1a626c6bf838fd5cc6a90ae00c582432c35a144009661a6fc91822cb5b5231613065416e6d1a93aa9827836cc5b9d9c528f00de687db085b9231225b9d32c31731a008aa86baf6bd581daf220e94fa1bd3c1a663cb52c3d658d5e2e5e96298248b88e989f9525a30296bf5a61abdf2180715bbd0618f2d727016629f1432b133cad9715d4cf3638408c18518cf36e6bf28245c5d629062c26cb09622c4040925259590bdee1879b0b1d500e196c05857bf67f67d0864cb5780000 (by decide +kernel),
   replayCase 10 22952 0xd8cc218e1d79b8ec5cb052c8090626d4567aea69d531c70c8565a79520bcad75afe9ca7c3e4488341327949d715417ea928d5a5e5b54e57e1f22451e382ce58e15badc9e982d21651ddab4d8cc25ba9678a4bfa5c024ba9752fb6fea1a64ab133cdc293d35902638416481818e11e44cbfe9ad3fc708c01284e255894eba1c5632769f629df02ac94cbb08eb345d713a9f09ac8a2592cf553f0e01327213ae851112fa34291107b81d5d66529d7453201ee74f16bfbce321478e54a9e124ad0e3e9d0a2519dbdaaa603c272af70bb54e262eacddaabfbee3a81a9f29283ba959bedefdef0741a75e6acae2972c14e1d58728f04d5d5807babf2efcbaaef729752025a76b3a5e12503ad173c3af41bedf7ab0b59541055272394d01e411806f04de1358c3ab2972e424ca4a5e43a325954e75d0b8ba5b2ac42a883ec49aa24144312f0660f769e18e04a88a1c3386724072917b637f67ee09bfaf03c093ed0b84c4b822e2060b8e7b438e58752d7c90b93d648808b72d2a85c201e7bdf3d579b9753e2e19c920eaa741351a031b13a490c0321e5996f87e7d50f4364aabaac955d2c81007e2170f6a3cf272092e108283a9f42dc1884e6b2895580a32e1c87f8b1ca1f2ce393ca8352e7229f42e52084e09c45278dd2f9382ae9f095f6452fcaa5a5c24e2ffd3ca78cbfc93e54c0e1e192cf1c5fce3ca8ab42dfda5f4ff6d11ec690e4f2cf3c769e8c52192e252aa090d343621053ca5bfa99d3cef69d7f71350a02d55c488f2435dc79f8aa82b121f3c02fb2121ba81f775884e124f7a24343e4c9e4101420b4bf0915d020ac34e87be05549ccf5182ece5b520b75036da025d85787641529f58048fb4162cedfac5290d24c33a6392f2a35dec8ad8df80070f4e8c5c263e24e83630f31c12c4f0c1463de3631ca58e72b016e12580b348fe6bde303135b155ac5076c6b301565a72f3c3dd3eeaf41972d7d52ad4e3496e7868ebce33e9c92c5de359d584b78f1c852b6cb6f19726ee5b0886ffb5669f183929c0c79a4ed8401993080d7d4af7a16ce984cd0ae12d0d651eecb5a46ca356acd94ff246417cd8a446541aa0732664c776872c15a8e0d9ef3402cc515650c9722b5b299a2ca6f75cdce6c85800fe5248fe406e745158f71f316f6447e2aac7b8e4cf2e09cf89a4ea9fe9738ebf834a283afe1228033d118b483fd0fd1699d9a3316dc83478c04e85b2844b7b191a5cec81d962e6e50ff13b9e6c80c9e96c2a426528c5a5dde42c32f7b28264f130264ba3c07fcb23cae332446891e548ac24773c0079efff24812f9ef60ce3086753cc89ee605cce29b98d00dc7a01516083f7277c161a80380f7dac6e501e5006ca5cc3af1745c3e5041adfa84b64ca9ad00770c28cdcc3ef40c2488f583738f67479369896fe0c488c2f364378bfc731c662599010af7969eef74cecdc03bb1f210c09f21485da77bab6a3371c7294f5d41bcb47d1f4ec8480303bcaf380e9454e42ff1f6706a169347c4e2ff1f1159b982b9826541683684797ea1b3285f953120dd48cc856a18b0894c68f3cafe04505418afd8cb9603fa28034ecca1941d78b9365fd0d1ccf6c7bd8801fc0233972dfe0886ba0ce25a0b7e795e7f22b2cbc9874e6260985fb859bb614ccd89613059684cbab0042d5838838a560c38a5943896e3399e36a7438d41c6b84992d952f943d4a77688f080030e12c2403dc13ca1dc9a7c050932e37fd420da9038633cb0768fb29c9b6fcf01ff087fe9b747a3f0907cf04e07207b85d8af0f7a97b15d8a01845caf848d10861c3d0b9ac7254854b244de275198d46488ea5969d4ca316bd3ef3b1227104dbc4007cb7a338d94a336a6d4b1c412d101bc5bc5229abc9b53613033403ac0e024bfd28e01232eac0da860a907d4b15b0ea1c40d5664c5134713a1922efc712104ccf1bf0294751a98785c3ecca38e8728951c138219c3d7f9be861f123039f885266f64b3f34459fcffdef4efb330126094c17f9875206df4fc452302315eb1c1b38cb4eb3f66251829192b2eb2b4b4c82e6147c489dc8c4a4bcbc7dc7e9e16cc4a3a3ac0dd6fb29a69c7665c5cc58aef081a25d1195da2d7228c99b31289db0969874752f7bfd7d6c1d0b9cf92ad83a76c71d573c4118277f0bc94c8283f1bf19f1f970b2785ae790b03c2e57dbefa16e7e6815cf527291343710743b3765975070c66f5129c7527afb37827ce0d4fb62e337e09e18cb1befc95bef8eb51ea38c2fb3a949224cd9a3e26c1322320371568fd383a172b934e76c4b9a09c41d0eb0e1a285d42323751b95d70d14a710a5d16dd623aef4e9fffabecfed16c3ba7177f20ecfba767e71d39c5d7f768aff27fda073c1ee31ced3116cb91419bffd3b7684f2a6a6693a429619339bae68195a685509c40a156ba92d38ce67178a90d1f12946a28e1d5c0eafd4bb51a653cb06586b0dbb731a7d8a3f021d6b5dd6bd99406d1d674e4f68ebab3698a90dd6c54b4c106dd0ed8a083742033aaa09cbd13c54aaa869c01959f95d3203abdf449d5e8cd5ce99bfbdb1069f92adfbed6efe56b8d7b3f7d949e06b52e864c80d6b8263093941adb457f275ad2038eb1d70c28a776c8080bec213957de3a52b9a31554101dc68081f7e893f685c5221a8a78a7efb692d3e3e4f262d203baa626b1cd00b9fcafb0cd3cdcd34727c19736e6e4fe83eeac611e64de838f3a2fb2127460eb276868c327e9fbfd93f71bfc07baa428d66183489cdbc936e6532cd1d078b771f372652d1745e50e7ac9c5ad7a0f70d5ddabcdb2c9cb54b309155d32a818d4bb50c6e3ef4b2eb62b1d501cedceca000829d8a1f66e7674caf3ac4a02e3753f9021d9fd1f2d0cb721d35348a02f1f1947075c28a074c4b5ff66e0df44f1f4ed2d68fda89f3d13cbded4b17c1bbd3821c4d1fe33c0e026d10aa15280e07da8d638e969698c74adcfa00c3e4f203861a04c2072f37d97d384b9f68dd00e368948e2d56d163ac12e88283b88e8a5a31d31b458254571d776e0249d488008a4f8e1f76f897f097f74ced0e9cc75ddb75e1875da875f018ee2610b9f9cc059ac71f8a3f755bf4adcff37623c46d25dd86a48b7372bc61274611864f9e1a69fdc6977a0e5a759e368a78caf3c525a1ba0f3d6a6b91a83430df65782ba165ab73d0773edccebb52e1d3084b5841d778b4e610599500eb0b1bae0f7b90b1427599207875c56355974d16e8d614010b6aca5ac26a2c2f31624cc4ed08272b284e7ae4f9ac8d5ef4b2b59a8713ff0994d42d595794b5852ca52ca7428e961e8726a4c710be88d4831dcfe88caf8bb4d40b8faa1a8552d4d0643a23c043214981fa2132a42a8e31041490390eb03fa3ce259409103e0b03b5e082c8758019c9dcbe6ae33114adcaa98d79c27e0f2f37113bfd6bc89d35200acf14874d42ac0556560114029dac19a169d127a18411d463a8ea9ac0ea8e85068c233a6c3581801abc42aa4750e892182222920975e8fba949e03e6d05613f560d54b993902873d9e20c48d59c32728cd9eac02d787cb18e63a5eff155f89c24945ab271c5b2949353f96cfd664e8bcc45d1e094542328335854d98292ac3a2251fd9ea7ecf4290759e5aab8659b487d47a36db93ed852ff54d80d0d7a233034344e3ac077520b5cb54841b10cc04a58119833173037504c4f292983f44e3a90986251c705f9243651be62600226d1d43db13128036d1da71607531b98d9e758d73ac6abd1d141833ef6c71c03b4e5946c275cc49f757433785a682664dd54301bc0cf22179ef38a9eaec04bcefe969d2e4919c0731217f853b660f8f2412990cb5cdbcda9102c0ac988e0b3704acd6271d5c30239d6b1309ba0c3232f31327416ca38253bdc9a306c79069164959c8958b760212b2c1be493564662443ec992c02cf213eea7a04f1d9e1b259ac5a909589108108811ea402029058deb6092230c6d39c160041147b4ec948eac10470444637acf6442859abb3307b078b7c038e2e499901de41db984d7d8e06c320000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c152v154 : Both (152,154) :=
  ⟨replayCase 11 11807 0x19e18bd7df4f8f906cd9541088d8fd1a92ed75ff7c24bfd1b979ac5fe18dd5165ef69e6517296276cd970024b108a2045ebb6899aac2d35715b4461dd50a41beba6b7d3bfe5483fa6700afe74bb171791ae2b6df46d11a81b8a002be54f2cccc2dff4b7552bebe74beab01da28bc5118965f964492f17fbb57484ba8bab008bef9723f9d04ab602177a8e5f7543babb5695f2dd512d7caf9043ca59f37556236db2fa6c1ca5b1f77d8c699f1b45e977ff32ef3eeaadbfeb6eae52dff5c40b8a188ff9e446b2eb1560ae16cf9c5b456ee856d10bf9d03475f5de65bf830740e5ebeb6f3ce856cb7b4c01c4fd945e235c0e45160512ce01b7a576f1d84fc251f1c54506aa7a8dac3e5978b7c9a9c13f8ed73daa87e002dacc0051600165209ffa37f4f9ff291f86d7e3bdff5e6f5e6f383c6be34ddd8fb0de00ca4d458c25e7fec90740ee5771cede71691f9f38d78ece08729596727dd0121cc5ec18ec563841c042158e2169f3824822e8055a95fe728be00b941454517457fed2d558238e53f1c08213fc59245ffd232f3ff48c230a115b587ee23fcaa8442ca4bf2061b3fe45e026bf291fbe1c8fc144566f3cec37cb33709feff554e59b2c7065ebea152082e3b21dbe44c3e76eae91b2cd57e35df029dfa976ae0780adc5ca7380af91779763c44de7b2dbcf65b0def809c84f0f7fed6398b3b8e706e02e18fb0de1bb2ce573881b941cd3e18e3b8ef5ffece6d9a48d4fd3c854a7ef96008f9a8837ff754fb795172c87388700786b757c35800f10ade6915f117426eadbcc8078631b6a5b7b86f9666e15fa7fab21a8a8b966cb5ca0df5094ea705a470a67de3b3836b39c0276f9596b9415d2462fc607c5e8dd045663182c8a3922e8f8684b9391bcb5744fe462615df2cd39a6e32cdb91964b75569794e2d3c4b2f37cca573fa67c351dff54f98718c5fe1a6c055070e6c42f7a8f01e939c2ae7e52de5266dd8b12fca6c11859cc5fe2bf15a517c5f728c72d14a583916c91f795794165d17ff2ce124b1a1d8c142446f68fa2690221fecf9a7d820fe799a6d5ae7627978f7983061de183a6e79af0caed9788f38e21dff51dfed33a1a999cb008b92f0c1e08fd6c1dec15b0738dd5492dc9978fc6ee70763772f33a2ecbd8d30fb97397bf1a3f0772365ee3da37c19444a0c680adb6bf9c51adb4044fc8cf96277a228dc3ee69471412adb8edcb9b4b8d307627cbcc22e27a3dcfd9ce4fbea46dc60e5b39bfee4d178573d8ba152ff8048ffe01afebaf1f65e0ef806d606e57016d6fd9cbb55cbf671fc03fd623b5f6b492c7d9cd48c29e015ed67d9d9214577c37c2e805763efafbe83b5bf293015e2f8ed4c451791df74240cd9202848be2fba117c80bf05447638f86b38c804ba0e62f7b5bc8ee1aba07a2c45e0868fd7fb8bb9a4c639222f0b125f9a7e450872f61b0ca10d311762738cb77fd1ba0b87365d7907f43d8ed34588d4dd590549a175c363afac34e557ca386e5072f9730d631325e01eca056b9537dd791229d34fd086ebafbe4da17de85f827a1038c78d7919cbc791b365097fd875628dfefb6cc5e59620757e1bb599b3ebdc63ed732cd92956baf90cb5d052f9f3fb4fd9c925be41a3039656025085648dd5942baadaba79ce0e50b7983a41374258e46de7e867b5bc57e3d8d97ca60be71fdd79c3ce93796ebfe8d5421baeb97f47258c62362ca6e9e0e73fa356d7ff0d6539c3b28b60e5a3bb597ffddbbab5b5acb1c1737fff433123723723691c1cd93abd00f377f88d96d221f98791b6adcbc5b482739b7865a500b67b2d0d1986c7a0bd6c7ad74170af800b694f3383e57dca9795d587e9e8b8fd11086caa18c779e9c0f42389df17acc22f10ca08e00dea3182bac7ac8e005db5d06da5cf3e9cc00be8858f95ede02115b36064207ed2844e1f2345ce43d09dcfc008f71f18d6c5b70d9cf1430c22e6e81f742888531849e380a23c0063cb4e5bc90115c8884177e9ca72de7422a1997f9e3cd7f69b95ade6bfe5356ff9ff1eb6f8f7b9d694fada9c3eb8ae2de76ab18ee536f8f509dcfae3442c0000 (by decide +kernel),
   replayCase 0 0 0x0 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c152v162 : Both (152,162) :=
  ⟨replayCase 9 1384 0xc28b9e707e32ee40fb581d187c176de46e8d75381318ea220cf1a3e002228ed79d870fe0440737e18ee42e308572781a1e253035d5cd8f539f0777c5fc0f86ce7c0f6be229be983ae7ed79cfe72bac158697358e77530261551059132cb2385525e825945a775d111d87c587d4de78a482380ae13fcc987e104567ac27583fc876827fe2f70a09c80992d543c1b8bc0ac216d6291206241d4f39ccf8909771c9dff9b72e571f6b0411b97317a20000 (by decide +kernel),
   replayCase 8 1154 0x2c8a12e1cf2526c3ce064816483e6c9b1501c1ef9062c0a829b1456ced4813e2138418a6ce86921004a1f7cb8c44788f5547bc3910df2a1a1fa1b68c4239c1e1a1bc3c09461f9470ced361951c4a376e5e0292f4647246b114f26f937c4d17c6a01789a2f1b06d64a556a24a182e3d9becd61c1b59058098d0d0b8cd16012f4a31aa8a607099c2117c76a4776b62f346a0000 (by decide +kernel)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 25000 in
private theorem c153v171 : Both (153,171) :=
  ⟨replayCase 10 3326 0x5d375479dcc22b870570e69ec8e2412e1b4dfd57d6da53022746e944d3932994d270d702355cc1710c392b95cab2e01e5d6f977ca152b734af0898aad6a855e1f15720a1879bc78e0c935c3a6b7c047c6eb37714cda4c3cb0e9945a8a10e16465344752ce2de9977dd9406b357e38733ba2d5c3b47df4bbc3ef0d33087374a4841daf89163c816afbef3d3b537e5b4dc815e11529b91e8a5e1508bdf8b81e36dc8049d3b448839446645cd83b6763509dd29da2a02346cacb970b98d3d6179db71c5a9ac64791ed8dfcc3d8eb4926017d7b2a15d6174d259a82699a5ab86a6ad8ce64bf93eb6324949623235b220bdc9663bef5a69cbc9bedb295a4457677da71172194cb353200874d97418a4467f5a41255b2cbc3204b22a734e60235e2ec2f34e5ca366da35c3f7f4bbf68dbf957ea59e722f17617d39a73cf176aecbc0ced055a5d40621b5ec79148336ed9b5039f8a0d914862adfad561e29196b45904d0c5d38c60e575c080ee72e97794a25ca39dcb8a35eda83567c934caf4f269ac2a669efa54c8498d6202ae8af0f18b63f2a9451009f0e66941adda9a5ca157d040000 (by decide +kernel),
   replayCase 1 11 0xba60000 (by decide +kernel)⟩

theorem group38 : Group batch38 := by
  unfold batch38
  apply consGroup c150v156
  apply consGroup c151v155
  apply consGroup c152v154
  apply consGroup c152v162
  apply consGroup c153v171
  intro z hz; simp at hz

end Green19Private


namespace Green19Private

theorem allPairs : Group pairList := by
  unfold pairList
  exact joinGroup group0 (joinGroup group1 (joinGroup group2 (joinGroup group3 (joinGroup group4 (joinGroup group5 (joinGroup group6 (joinGroup group7 (joinGroup group8 (joinGroup group9 (joinGroup group10 (joinGroup group11 (joinGroup group12 (joinGroup group13 (joinGroup group14 (joinGroup group15 (joinGroup group16 (joinGroup group17 (joinGroup group18 (joinGroup group19 (joinGroup group20 (joinGroup group21 (joinGroup group22 (joinGroup group23 (joinGroup group24 (joinGroup group25 (joinGroup group26 (joinGroup group27 (joinGroup group28 (joinGroup group29 (joinGroup group30 (joinGroup group31 (joinGroup group32 (joinGroup group33 (joinGroup group34 (joinGroup group35 (joinGroup group36 (joinGroup group37 (group38))))))))))))))))))))))))))))))))))))))

end Green19Private

namespace Green19Outer

theorem private_outer_impossible {R : Nat → Prop} {j u v : Nat} (hj : 1≤j ∧ j≤2)
    (zone : 87<u ∨ 240<u+v) (uv : u<v) (bv : v<174) (sides : LeftDefects R u v)
    (zero : R 0) (last : R 348) (aj : R (174-j)) (bj : R (174+j))
    (gap : ∀ x, 174-j<x → x<174+j → ¬ R x) (free : Free R) (hit : Hits R) (mixed : Mixed R)
    (pu : Private R (174-u)) (pv : Private R (174-v)) : False := by
  have hu : 58<u := by omega
  have m := outer_midpoints hu uv bv sides (gap 174 (by omega) (by omega)) mixed
  have member := Green19Private.onList zone uv bv m.1 (private_shapes hu uv bv sides hit pu pv m)
  have cases := Green19Private.allPairs (u,v) member
  apply close_private_board hj hu uv bv sides zero last aj bj gap free hit m.2 pu pv
  rcases (show j=1 ∨ j=2 from by omega) with e | e
  · subst j; exact cases.1
  · subst j; exact cases.2

end Green19Outer


theorem OMA.solution : OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro R j u v hj hu uv bv sides z e aj bj gap free hit mixed _privateRow pu pv
  exact Green19Outer.private_outer_impossible hj hu uv bv ⟨sides.1,sides.2.1,sides.2.2.1,sides.2.2.2.1,sides.2.2.2.2⟩ z e aj bj gap free hit mixed pu pv
