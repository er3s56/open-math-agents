import OMAReductions.R_Green14_W_3_19_R1_H1_R1_H2_R1

/-!
# A red endpoint with at most one asymmetric mirror pair

The geometric argument reduces an avoiding coloring on sites 0 through 348
to a symmetric transversal or a finite family of common-red distance sets.
Each numerical certificate records the rows in a red-or-blue decision tree.
The checker proves that a successful replay excludes every compatible coloring.
-/

namespace Green19RedKernel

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

def rowBlue (blue a d : Nat) : Bool :=
  decide (0 < d ∧ a + 18*d ≤ 348) &&
    (List.range 19).all (fun t => blue.testBit (folded (a + t*d)))

theorem rowBlue_sound {P : Nat → Prop} (hit : hitsRows P) {b a d : Nat}
    (hb : distancesBlue P b) (row : rowBlue b a d = true) : False := by
  simp only [rowBlue, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
  obtain ⟨t, ht⟩ := hit a d row.1.1 row.1.2
  exact hb _ (row.2 t.val (List.mem_range.mpr t.isLt)) ht

def impossible (red : List Nat) (blue : Nat) : Prop :=
  ∀ P : Nat → Prop, tripleFree P → hitsRows P →
    (∀ u ∈ red, P u) → distancesBlue P blue → False

theorem branch (red : List Nat) (blue v : Nat)
    (yes : impossible (v::red) (markRed red blue v))
    (no : impossible red (blue ||| bit v)) : impossible red blue := by
  intro P hf hit hr hb
  by_cases hv : P v
  · apply yes P hf hit _ (markRed_sound hf hr hb hv)
    simpa using And.intro hv hr
  · exact no P hf hit hr (blueOr hb (blueBit hv))

end Green19RedKernel

namespace Green19FastPair

open Green19RedKernel (bit twoRed markRed oneRed pairMask middleBit)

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

end Green19FastPair


namespace Green19Fast

open Green19RedKernel (bit folded distancesBlue tripleFree markRed markRed_sound blueOr blueBit)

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
  Green19FastPair.mark red blue v ||| extra v

theorem branch {extra allowed red blue} (v : Nat)
    (yes : Impossible extra allowed (v::red) (add extra red blue v))
    (no : Impossible extra allowed red (blue ||| bit v)) :
    Impossible extra allowed red blue := by
  intro P free more hit hr hb
  by_cases hv : P v
  · apply yes P free more hit _ ?_
    · simpa using And.intro hv hr
    · simpa only [add,Green19FastPair.mark_eq] using blueOr (markRed_sound free hr hb hv) (more v hv)
  · exact no P free more hit hr (blueOr hb (blueBit hv))

theorem leaf {extra allowed red blue} (a d : Nat) (valid : 0 < d ∧ a+18*d ≤ 348 ∧ allowed a d = true)
    (covered : rowMask a d &&& blue = rowMask a d) : Impossible extra allowed red blue := by
  intro P _ _ hit _ hb
  obtain ⟨t, redSite⟩ := hit a d valid.1 valid.2.1 valid.2.2
  have present := rowMask_bit (t := t.val) valid.1 valid.2.1 t.isLt
  rw [← covered, Nat.testBit_and, Bool.and_eq_true] at present
  exact hb _ present.2 redSite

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
        let rem := mask ^^^ known
        let v := (rem ^^^ (rem &&& (rem-1))).log2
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

end Green19Fast


namespace Green19Fast

/-- Rows are ordered by frequency and stored in blocks of 32. -/
private def rowBlock (b : Nat) : Nat :=
  if b < 22 then
    if b < 11 then
      if b < 5 then
        if b < 2 then
          if b < 1 then
            0x8b0ba0dc06dc3483ab1e4c652e9c14d8a208f060c927a80e6ea61682ea62884ef4260ac4f190251e8332189060e6f3aa28e5a96b
          else 0x770a71d8c8cc5512b58d8091e16a1b216502b45573a81174e9c5820b98cc17062742b79540aa07653b01e282b05711ac11193181
        else if b < 3 then
            0x5f21f19cc2c050393f05b0acc77619e2e202bc7860a59d50e9058d08135d020c93a5ad961c2827245b509f0ad67584b40d208ce3
          else if b < 4 then
              0x780c906242e055c2b28e102e02693b49548e8ab6d1b61dacaba48e0a82409c847762a7a584a985700b20dccab27065b51588e783
            else 0x4e52e1ccce8e93e49d9d8869844439b0dc82b473250f292ca8433a3ab08f08d82672bc84f52c410483d065c26cd0e73e8524adc5
      else if b < 8 then
          if b < 6 then
            0x7213f896d1201404b485184f612258539f8adc2800bf85e84865643a010b56f813a51d193cea84422982879c18e7d13a952050e2
          else if b < 7 then
              0x265bd1500ec42462b885b02b07344b30924e58744206361430616e3b51d7ce6463858129ecaca56012b18ed619108849864430c4
            else 0x6932ca528c8e73159619d04d017432c9138688b4451f2861a6870c79c10c9a308650a89ca15002781370548a688760b19c61c686
        else if b < 9 then
            0x4343c8950414d047371934e9492758c25904c234751f1538498234592ad9ce5cb087242d0d678a33410283def05711311571210a
          else if b < 10 then
              0x4431ea8c064ca037c2897c67ab3d2af94bd608d670ad9111270615681ae044f8277131a1706c284851b1c91a16d5249cadec4ae5
            else 0x5e129914508ca33195a4494246980b89590284b56197b50d464b802340889a0886f325a110a38d069240d1908822a68c2c116989
    else if b < 16 then
        if b < 13 then
          if b < 12 then
            0x73126a5004707266b785ac2ca45c22e056ce8e54659fa0b4e7682e3033dbc472a335162c41c1290894a846569aa960a31cd97021
          else 0x2432e18fca7cb3c4b18514674c1450545dcaae8532a818f047252833e956828a842110a5b42d6468330914067451c70434a86fe5
        else if b < 14 then
            0x244ba89c0c1e9581173534a06e5c11e1c98ca023450e2c49c8293f19931592947286923869614a3f39e9ca92bc35721baca9c52d
          else if b < 15 then
              0x106b09d30c38a1a7092435a052600aea1550aa52030e20264da25b12d0ce50685216873600a6e92c493b459a12d6a09924c8a5c9
            else 0x3549a30cca54a188082d8c474930697a8b8a3461768b38210a434251b94cd24e714684300a2c66581aaa54149643938db46d624f
      else if b < 19 then
          if b < 17 then
            0x4a11f08cd656b1442f8578c6c23368e194d2a46521201899cac54949a108570447a2369990cc465d12d094489e44e42319050742
          else if b < 18 then
              0x4d21c8cc502086a31e14ace3cd1e58bac10c9433851c14e0450b283aa0d306547243912481b1a3256aa90d4e6470e583356509a3
            else 0x651298d35076928701b55466c92b411187563060262e8d0ce7eb097011a104da7591ab8d2c68253f51b10c085a56713084096de4
        else if b < 20 then
            0x53427052968eb3e612a880e3cf722b48d9ccbe658327993c68e43849610816286660ae84c5a4832358d3465a18b076831a108e46
          else if b < 21 then
              0x2f4971c2a40f197132996d2aa74521ea0c524cc0c43589a489e84b514a87d41eb07580c52508c4434931c49619008582ac0a6b26
            else 0x69132a128892b3b314089100926d2ac893429244152090d0448f1e18c0c29602b5b324991d08e33c4138c91440e2060e9d80c9c4
  else if b < 33 then
      if b < 27 then
        if b < 24 then
          if b < 23 then
            0x4119808ada2ca4c0a4250186422c611b48d042f2118f1c60814c0888121e86ce45b1ab854546e82d71620a124692338da86c6131
          else 0x2d4969894e408106288d44498a4809730b463ee1460232006ae2550a520a8850c2570eb44a2b01560a5851066a52a29420694a01
        else if b < 25 then
            0x4221c30d4c5aa1f48b9c51e24710885b829e0f0038cc09fc6be8590a190f8876c32213106523070f887b835ee667122911006605
          else if b < 26 then
              0x2010da038c0ca044818c05ca623f21d8cb945051c7881c3570837d1b30d84c7e93e41e98dcc62c2c70d24454186087b899844aa2
            else 0x4a09c34bce50427713988883e70b885b01611c35531ca4d484a91b80da46982cc1080818362170019bf11502a214549aa0bd8484
      else if b < 30 then
          if b < 28 then
            0x3841ba8dc86272c10b244121ed0f185a809ea4a4609d90d5868d3131794b844271970bb058c2300b5c10e084f83601ad194cc9a6
          else if b < 29 then
              0x461a098ec472435519907083471578aa03a2049017bc8d74ca413f09598aca52b29411b089424410202c410e02d6b32d852467e2
            else 0x2a10f947183871960b2c1a208403380c9f08bc1530a120bcc4cf2410f146cc2ee14209a04621e70184c86406ea45d2a725344922
        else if b < 31 then
            0x1a28ac052026b121c48db48d05533a3991c27c33d61d84ccc6242d6913085022e11587303080af881bb9930e9623d21824b4856c
          else if b < 32 then
              0x3d19c0494c40f1638aac554291136899c4581c7091839e3c7143831bc11cc8a6a4f124a92425e82d411a88ca42a2130fb0784389
            else 0x1a78d085e02450d6061c24e10902380b2146d864f0a28905882b3a21710ad44e8264911478832810784c00e00449a0c309b06866
    else if b < 38 then
        if b < 35 then
          if b < 34 then
            0x5a4ab114527433a09818b0a529293139494a4252120eb87523821678a9c1d40e904780aa54516337697389844ac254101075836f
          else 0x8203bc186064014809e4c4765304178cb8656e2a314b09d44e423310b881232611388143141480960498153243871c30ddc8be2
        else if b < 36 then
            0x47122950c68614109c88dc66ad3219894a4a52424291bc8c84051c28d105d02c414589a44ca2480f407243881830b7859c292146
          else if b < 37 then
              0x11487c03d414209284141dd1835a222851028224009f04f44662320910864e3021750ba45461a80b905a020e10607402a80d4cc6
            else 0x1730b144cc20a0f3073c3601a506202c81500a7034010a684fc24029b14c025e42d0960c98a4af2408fbc78c3901950ab8512242
      else if b < 41 then
          if b < 39 then
            0x25211b889e3af1d40e986c83301928b9454c2700d505a428e0f2062830410a0656f19c84dd86a33419784b825412018d94648305
          else if b < 40 then
              0xf287143841a30b3059028a0ec073039015c06c0144c8a585242911b18d5d28414041e84f027033709b04d446a1330988cc44503
            else 0xa202b014c0a5041011404c8623931b88d8c6813109590ac656229113849464411f30f907c62c21528a9050426e13608bc450202
        else if b < 42 then
            0x8184082020e306402901060660218095e48ec42f71688a464e21d28e9070632f1720b8c58628513188984481ec0f20698342185
          else if b < 43 then
              0x2f11604ac252126193049444a1231910c8444011f40f887603a21c08d0c6422ef14189bc4c824111088043481a20c1050c250124
            else 0x4a09c86988

private def rowWord (i : Nat) : Nat := (rowBlock (i/32) >>> (13*(i%32))) % 8192

def decode (value : Nat) : Nat × Nat :=
  if value.testBit 0 = false then (rowWord ((value >>> 1) % 32), 6) else
  if value.testBit 1 = false then (rowWord (32 + ((value >>> 2) % 256)), 10) else
  if value.testBit 2 = false then (rowWord (288 + ((value >>> 3) % 256)), 11) else
  (rowWord (544 + ((value >>> 3) % 1024)), 13)

def readAt (bits pos : Nat) : Nat × Nat :=
  let (w, width) := decode ((bits >>> pos) % 8192)
  (w, pos+width)

end Green19Fast


namespace Green19Fast


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c1 : Impossible (fun _ => 0) (fun _ _ => true) [36, 6, 1, 174] 0x40000000000000000000000000000000001000000042840000001000000000000000040000000000000040110040000000000001240041042a4040100440124b91d :=
  replay_sound (decode := readAt 0x1a650ae485e24c03c89b0908006200dfa8a2002bbdd485307f0005ac783e972ad354255676cbf2255818217b93398802d0084d70d2a42123c1a061c990c41005a02bb3880197e008042f200f271085bf2d21059c796d4008e60e2d4f1ec479600fbe09862f90a4680413c5d520ee2de68a8b449ba84b2f20aee21577100a77baa4dd81460e1aa4453ed557a431c45513d188bad3578461083c5e7b96546109650e265a8d00d02166a629890788d64c4f160ede007d63e59366596351cf786f8b782908d93448b7605139b74857726f69a8a95faa5451e5804fc0235780790982073f708b9d69b1708e326c2800ae3570035863e009841bb39c73e2179162174e7ada6ebc0ec81cf8c9f69f931c7a1a7e4d8077d06307daa2735ca7a12f513dfb7ed465eeb707fbb0c5fe98b8604f5ee2710cebd76e14055ae53d1575d307abba256d3c4242dd11f983c1deba0e9a292d12d2d13d88544a122ce095d983cd1457fd260f0b42d43e94739e2bcf4f3d9bf4b4a050a2aa39ccce0107e85ce51ce1acf156f85df393441d85a92c094a2bceb74d1576747bc0416ef3f6815c03441d897ad1d08507e7ed81c4011c58f472c8ab7ca73fe1f79e3ccb4233104d0a10f8b4c43912659457b5be27cc8e2bc85a60f5e4d1344fd8423880332fc3ef217a0ff4920550bbdf275fd8f100535f169e8cc08be2a6bf0c5febb41cfa48a7c660553c7a6053e004326026e8a7d07e68c0a75f1274f959f8bf8494654534401d273dc2a40aa31e2788410c553c5b50349202134789c19ed88d77c9016893e0c02115fa4c9b0b48f4738f8b3821ae1186b508f1157c1d330013895318f11a0eb4602ff836179154642213c42385792142b857918233678e7a0443627ce73d8100a998805e51cf0053004457278a3338421af508f97e62a8cfcd02a420a00969ad5d50a019a13866d8c6cb0130305e0fc58229b1108b9c2802cf3889f03a17833a612919ec25201d418f07e0e4192911b9060e538843e7fca4121684a78bc1684a12d292813cf72afc92a526ea12a8d06f7943c1b51f59be4051a01b581b42d0b4c1e0ea0204a40878d39c8be58f0611e278c0c0db2cfd8243c6083e0bc185b9ec21f172c8883f8544076c2078b1c4d809b9e232f3fc9e0b2c91ccc400c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c2 : Impossible (fun _ => 0) (fun _ _ => true) [54, 6, 1, 174] 0x4000000000000000000000000000004000000000004284000000000004004000000000000000000000004011004000000000004284004100004151004104104291d :=
  replay_sound (decode := readAt 0x442864e80a7c264601d7c64e8ec7ee7cf7b621c51dbc9ad53e8cc2c632701850049d5ab0f9b4e51a90dbbeaa6a8c317c09b6c1f0b086a9f666037b00e1ef8cdbd46aa29f3d4880346468430064e7486bce82e1ec608152be90711b86295f483c0b533b8444f0280ccf936a5e0dbac39f3040a6018f95049ff0114ad099005ab4001819e7e41d2c6898a8989fdc0220ac5c99db8e590067a5956fc12c9002ca2c044810c1d7806a3bc400e4ef95145093149513e124a01a382bc928100cb68c1a23213a5f262d2c88467b457a6bd8c9be1685f2b10f3cc00b28c2553548c203b0775483bd25e9100772257c15216824954a118a10001af9298908505240d94a4173e4c451141540c0c4c5be331680726abf306f9aa618b80a90839117598474c6110619e509143d285e185852738b3c2075831384607beed332738c2a0de61505e62e7580211fbc1a401c83a06e4940005622c45e94ce8e4dc98948cda0df004409680d3262c43a7c82040e4df9cda41a25ec6a02f82294c6108fdca92f4f9f04dbe8e52e2288428bc7200ab6a1c010c25490bc73574c88fccc1938c9c53e20d7d753189dcb48405b96fcd29054cea12e368da00c2240909063f3014c60f930011019a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c3 : Impossible (fun _ => 0) (fun _ _ => true) [72, 6, 1, 174] 0x4000000000000000000000000100000000000000004284000004000000000100000000000000100000004011004004284000800000004100440144800924104291d :=
  replay_sound (decode := readAt 0x444f86c61561dbb43da9d2b8a810a28a40004369b0a04240e94020bb1004a5eba6e0184215e10a581851984a8cfa5fc4558029222100609649dda2b7ba4616021f78c9efd8c9c7df66c083f9902147f781051763a6051426565a99b8029b620d7c7a66e0514b7f94f79d035180979fa15735c91a9ae01e60828d85028aa5fa2ac1e8a944843814508040c5d13463f7bb96002b90df8aa05ca0e85ace003bdd1b41415507e42ee12f16bb0a4144c0160ea842a84309051689097a8aa310202a84bd80804b77ac0c3f3a01bca035fc660d2b9d9f9155455763c8408f78407847917565a8ad891a00635ce1b3f42ce01c30c35f568d7d49000f8cf525aa3b8c96a71ba1af6c420d79b336a9a000a8ea3b40c4da3a42e7202c3cea364690a10d4d9f380704aea96b7284ab2c06c465e5cdf901421e6210d7c020d268cf4bd235f294892f4b09cb0b2d937e4f91d4a185ac29386caa40139379d36d8263790b3b93095f54e719d18de4842426225ae494f22d375719de741980a42cfb6bd2d8bd264c77f20130fbb33e2d8521289ba8e8b2e554256996dea1094c9941d9ee507b56a191455a71c76199081d1d40dae7799247d8248da5674c212b332239a57bbfe55a44e0b55dd225aedda5675933e6c99c409aaec1ce6974d6091a21403925d99ea25b93467784f0f912da3a0edd2a485aaee491ad51a2115babb8240d576aed65013809d5dc921690a09ac4164e00ba5622147f95dcf119f90824248987ab8ddac44286c052ded0b475520237a99045096408ff016c17aa80aca9b14e9b058f80b9e15935c67981f96d469ec7facc8ade495489f436ef085a16c0f4c162b0decb50826f64686dce92e6c37bc24b57867d2e72a9164f09e23b2630de4bab0ac28485b7a87b22c2315dd4a4691d06a29a274d22dec26f65a8460df98b6fcf7388456eb8d9363fcd9dbdb7b2d6c9892b09075f2c4843cea33c4e97e46225c518f93ab9826091b6115090b67d726b89d26c92abf3c253121b01d3382d23583a55ae509de6b17560516ed75425279ca6f825d0960286a2b0d2f049f8fa5a9d33a20a613a60ae46d9f4a1c01029e261bdd9b2d6618183a55237951469346446a3038203844e1471e79d0f6c5802d9657108e786a98c73c216eeb2ac85217a8c172a4deb005ab2acb058305f37cd4360c9609e32a8da3c9f444fbc31e90acef966e52df8921401305ace5a611d9cc03c9c7043cc07f72004c500a3a431ea842084801680facfa10e4df06b49a3806102be5803b10a6a0e175206a35c5492073f04acb03c3c20d786d13e7ceda965db52cb813ed9b09e1f3ed9b927569bbe088481073e431033bfc1e530b425e60f473a39c73eadf5100bb9042f10f118f1ec44581712080b408f54c677909e95240aedb1549080581ed2a42d027d28b59632291364d96d401806ff863bad0346321dcf4576ccd228ec05cf398d5ee59b2028b9e0ef6a522046b8d686c14ab9f4852e7a10aec89f699210e950d46ed13640cbc8fd6a8c85024346767cc4a719bb490c19a8411ac84348d67c82ab28cbd0d001951e9b3b9dd0a5185808f95222952146a549c701b83c9e85e88a229bb2e8468d5a52c000f3b1ba55061086184611b405e7074a128dbe6d2a6060a9a0389344ead1b422d18002005769aa6b109733e87a5c87ba005bfbb6092ed047cd5e0d474227d0251216100e11a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c4 : Impossible (fun _ => 0) (fun _ _ => true) [108, 6, 1, 174] 0x4000000000000000100000000000000004000000004284000100000000000000000000100004284000004011004000020000100440104100100064804120004291d :=
  replay_sound (decode := readAt 0x35a8c0ef29f91a7e1b1b78836f9b4618c6a8900a1a35f350a46b512b52999d72d153f02999bd18cc6847e376252a9eb969a1e79835ff3cd187b111f8c8cd061a427296081029ad6a111abf625fb937295f429954e93470dc8c4b084863cb542406109264cb04e91235f75a2189747d006ee075a033292b32d1814a0a1f666877ca427c710e9310a2843d429ad6b5ca4292031f5a95220d48bc21b7097e93112948638ada68a523ccea9ace91a7d52a21df499cccce50f84bef299b6b557600faf6930be98cbef5022110c4a6551e6b942655ce5493a6150fe528773199939c1d846dfce41510ab7546778840830c03d385251496dd51c41d4b614a87c66a0ec631d12024b44e5327626143cf5a5a9424139485b24123c85a4113c544202d40037571924605af10882f92408675973b5be240a7c41df3af6223f42556853e94adaf09a251f785218e2fac15d19199ad3f218fb74d1bd405e207b667c68f26dfbd6612dfe930b5f91f4e0048d8854938468d195445036528436a802108ad582b88823e266737655de70d952b7d970d80a1282a8e9a364de12843a406242894456c71d1c4c8031e0233ca08751a3520410aab4e118a9c445767ed6a1e7ad6998c33f4f1ad46e4650c39484a24c428613842938431e2499dcd5de2a27747740ce8a606e008a3d54e53124c1c7319131c47130478c11ed26869c2389dfaf0de1b0118e6ac03f70366ad384ca246107982424e21c37d2128301461141c13948404126e85a1cb3b386011003e57193670912a85b7a912ac8b0b44107141239f1a4713864e6c78b99d25711e489a4790c4990864e6df03a5b408879000b64e1c442a094e46bd4830f9182d4e56d0c420b00140ae4c0769487a467bd4a909779ae5bd006236f5088180500c60641b1c800ddc041549745f934341de3b149044e556942d22550942d0015102d054052bf900a84b890b8e9248c436385b78ae2505a35f39bcaa84f317a80aa31df10979185314fb32080b6f1282d1b39ffa54824af567a1b8e84a10520107c82948084214d20497801083ef73240042db28952ac4f3c5bf7b2981b10fbf3584c36f8a7cc3e01ba302be8de4371d3061083d186d0f5c530bd08150064abdeb50b9ea139ca9294610ebbf5e41434492df8406da1c608d0aa22a020c64086b0b5445117f1684e094a3061b0904591a424691661994b4276f3789850850ca11989ed6070040c2294049a2288a61d2229831c250d215a88f3b6b4208be212b4c72e609a88c80aa30c80850aad2d01845324d31094a4410d8e414d34d00bda902108dd79f852692508a219768822882284631384c80480192688b748f255d246e1b55380242fda08c114216908c8d6008a22842d08a04d0ae64ff117a56f552f6ae9d281204a64811730451a43245bf27043e3528428a247b1087f8d46a4ff1064109f10942442401cb8922026951a7114223622b42280648608a808a64986ccb2626c23f4045376fddaa01ba120328d1bad0011057f224dc6008ac496a7488a0079e4001d50423ae9ba420f383a637114a1ec5bd11f81a2683a0215cce01a46641f2820081545518452bfb56c802a92260aa10996a98028350842d5da847543a822289a119c21d44459346114f118c384c384c28251b51d66616821026d2d69802a83a23fb56e5190213e538e4558e4e1084e78f635cc6a121a44cc13a5266fac60eb9c615220a7c55b94250213a929091e40d93320b973f4a83c8cf8da1a21384ca5a1021e3c94508b10c68219aae47908cc3678942aa131c8ab36c4375324c8685510868431a0801144d0767f736749424c24409c5b117894a4c5b292034c5aaaec02dfd33a4d018645c42aec428f13f4c5a080c2208528037002918b7e7f7ca65bf78729f5a0ea038ec68a090c71d87100714c018f9c09741d1347d8f4243edb57c9d53f6d529a9d3c27d7f6d526dfc02135007501c4c007134fc53aa749c8b88599db5253a4078c1ab92dd27f6aa940c04e3ea110eb2819a4c0026f75a824a1080191d8236559221610ee46c7b22d991f4ede50eec485a74e9dc410982b2ef2c0d8181b24a0e80a00c314b2ad9dcd16060b6093255c3f85cc84448a6808e800ac8410203a81416a846797643c554e667902ddb6a8629541510a0a4820f9aa84813c80529232aa01683bc0ae60beb89402b88500dd257819e13048cc12000a4669c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c5 : Impossible (fun _ => 0) (fun _ _ => true) [126, 6, 1, 174] 0x4000000000004000000000004000000000004000004284000000000000000000004284000004000000004011004004004011004100004104104144004100104291d :=
  replay_sound (decode := readAt 0x109e140c2d56d791d73b981f68e7cc12a9784d12bb86dd61964d1215b558531784b57b3d952c08a620c262326238c1a88c48e1bd88d10964cd2e39f096c9b6a210bd1cef0c7a83084c8e3c2105b008003b473a4bc210b7f5787511ad93467d29aad465e54fa740dc40d5c5d6fda32bb214621543139ab2162eb5e2bad88402a298994cc1fb7299824275f6e0ea14082bb11294a60aa7ad07659f9292c034d4b0609726e407adbeea44108fdcc188631982f4d3700be477ec34af8df203f3d6c12c0dbde0a447728dfda4277bba3bca602fdaf7769427a2119a3b726c4888a108a630b099a1096b594cd13448140d9cf8acba0a6a22cfb8e99031300d5406e599a12837fc95d69902e5a857f887c9d901316bef7c618a4fc2bed095dd01404056f62199ddcb1866debcc0b9772e098064d5d81bcc74cbf3ca6aecc054d54371d88150075dc74c70424e10c3158231800c4cf4dc3a42f9a94c0d06158407b412fa21a94a63a66022300c58c24e9b1c6095ce9d0801845fc4f8e655b114c074038a93045004085698832076c456f641364114c308983a8300ac4e94c8d4210cf771d186d7144926205d485d2846006d7716) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c6 : Impossible (fun _ => 0) (fun _ _ => true) [144, 6, 1, 174] 0x4000000100000004000000100000000000000000004284000000000004284000000000000000000100004011004900440104004100004100920044100100004a91d :=
  replay_sound (decode := readAt 0xbdf68a7c292079c1259e65617738b3fede64879a410aa41d6909115a6264d3a4ac15311244c4280a20ce679978c28869843649851dfb84c18c294c634ba0a3f4029b8505e4618869991631935271eb400061806b87a54069c461e4630b57ee16afb900524208ecbee12038c532d6f7da7ac06881f6d53e8d08041cfe8c7de9cf7a45a52f8c3dd12389a3024b024a101448094c8d7c63881308081034f82bc0fb64ab40420b26151239f3d5000040273ada24f5a250f0621126040d91273da26a1dc2801d6d1269f124078c69508c4269765d24c1dbbb2a8fc61904250714cf7f5b29dc02a9306105b9ce9da4b24cb5a77b4f655c42e66554960ff525e9620a49907cdd9564902d1c4491c404942919c7b990139e9cff868af056dd0139e8afc774921a3e706d89430ad729425391e7497f6947910ad5010a198cf4410adc5090371b97b88c00d3c290a504e6fcce5fb8b0221203f3b8e7308642461800a500a422a525666ccd71424805654a4accd99c4cce45c73d4e6fecab940e64029090046090efef3dad4b51041e500a5398420925830a588255108337892a97216ee254a21cc880e551100b685f281124aa405a53fb62e9104086410215048430b59da125f202a12412137104aa7996b648fe6502000bfb15e61b5b2946165144183c8102fec57986506ff4194828c2dfd96a02f208400da0d8bfb7f6a24a11439f5f59ddb28e8e2cec39ba729a3a38963fc91a605f02f2b5d2999b873a81ff9d7d413f23231c51d939d2a645529294e0e2fa4fda89284c2d883edfb7c9b76c9510538cf4312d928aff699ae2b89447da8af2071424711e780f4828220a0824f94859ce55cf5c10b44916b6ee2308a0ca69739ffa461b11a5167dea305acec88915f54d93243933082e66a901411fe61368c1552168e23cc5b8262d99bd15fa490cee09bd78825712349b0571d266d90200a0dd3248b02212021d6e081dd54fae983ca04ff884f48084143213f6946e944c9484a042fdc4fde810001dca2a4588fc9baaa7944a2e749aa9da52885e5027cb91044087f65ac9b4dfda0c4bfb0020364cc0ddd280fa5c827c875420a7bfbae6fec010797f620c5357c6fb561015da12008130e08aa6f2f6c80a9880eb7f6108620a4b107742258964404104d7f750e44f642e505e10972408a612222992122608a2284c401ec22f422e40477e3ac887a3ed5dc0b8e8f3090d1aad4a7c4ca94a65297a0317e21a66499cdc0437cd617a9097a9080926f6cbb2a8021a86844180a8800a7c45275a1a0e734fa1a2752200b628021919fae72200122608615dcc1340102d5422a46115436b80327114210c36ba9283119f716) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c7 : Impossible (fun _ => 0) (fun _ _ => true) [6, 1, 174] 0x4000000000000000000000000000000000000000004284000000000000000000000000000000000000004011004000000000000000004100000040000000004291d :=
  branch 36 s1c1 (branch 54 s1c2 (branch 72 s1c3 (branch 108 s1c4 (branch 126 s1c5 (branch 144 s1c6 (leaf 12 18 (by decide) (by rfl)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c8 : Impossible (fun _ => 0) (fun _ _ => true) [2, 9, 1, 174] 0x40000000000000000000000000000000000000000206c080000000000000000000000000000000000010005140010000000000000000140000004000000081b28f9 :=
  replay_sound (decode := readAt 0x53d0850f8dfe42e7d8dac69c28908067f085a436a91c9c91c3a710628b853f80d14614015107579021d0074007453b91b401b7c1a21c474dbfe34fe223661504bbbdc1af0ad6358d0bc17c5c2a71b2110bd18cd66ca06cb01a90b4007ea11ba01250802ee7136705b0d97e2e0e91d82a47ce82720f8a870ebd880fcf581b0ae856f0a680eeaadaa02da9c068bb854eda2d5535a144f17c05f2f2de8006843b04200a00e867c8db802429812081200fb300655e6200ad2dcbd668c218520f2c54ba520349bc50e50d2e8c147e3c02d58e780001848ff631538a042c85a036cc22842c7194515b22c0483472147316948503ce250f6509fb00d43f790396c4a250b781d90b5a120ea801969e39e643169262800c8d05e06b34c50090177455784f002198ace5bfa220b233d884805e88b9d4885bdc42a089abc8012c20a00048802086c0142d8f1d503640081d0903325c962db6b3fa02d835199604667013d4c590a02147840012724029b0b59901cc83484ce8415db6a42d673ac453f3e7beafa98214e469402820467a803d2908395064eb0004a6c08c4118733aa1d2b2286a832a6be81a706a64c59e4cd41afaccf8d29dfc8087917720adbdda602fafaa007872032c22ce90b3e5b53a2ee7f136785855df55f4010e634edf621cc686a2183f6d8d9479cb1a7c9c24d70ce3801007e00f0a6d8f1d50194a48002442b05ad2034a1a91ea94967194d9194a21281654c44f19b44815622d7d15919a83fe5d307807f8d5ce5a4f51b4cde6a4029d8dad232c45c90a17271ea4480a2404c4417500900fa5988036825d43820142f35c3e574ab6da569420005034adf20be50522adcfd3f43d522ce6a74a807210f30f664057d40a1b4053e798b234390113e89f8e6702b27719401580cae2db40400367b15f4a6a7c5f4e1f7c40b1a7b489930f82bd03dfcc831b992fb6715f6e64a39ed2800a009d740208f5f26412067f1c492804b002399100356032ea6ca186bf8a9b099112598f9cc1fe36c1a14c508321a1a8f300613f54204c17422858d434c00624740d49d6f6408a52f41564591a35c900d59003546183422e405c034b724eb21fa26e480648902e4877e219d351ac68030f9ce9aa36af91a48c4a66846bc48b2dc1d1f5433434743020bcd6946954405e0cf340524b8030a050d09bf0a8096c46147534402780546ab053913a020875d00528588128083ef42add17e06892271139d162d0107a3cd4d02715e579a0a0869c857958428d9bb465344411f8cba359dd82a05ff20c10ca3e305d895a7ac6e0a188382d67a26b1e8c527288d4d0813474285d52fd874a08a0357941a) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c9 : Impossible (fun _ => 0) (fun _ _ => true) [8, 9, 1, 174] 0x4000000000000000000000000000000000000000030281800000000000000000000000000000000000140011000500000000000000008080000040000000f0a8cfd :=
  replay_sound (decode := readAt 0x2324908010fd65911cd6ec400a05681a8d285a7110410d53340d8d22085003480b04bda2a18915e401a84f4412a7d9c5294ab4921aa5280a690c2c66721600adf35515f63cc32e01156c81286427c91ad608b9d0a354a1042104a2b591f232922f7fd083d8410c8d94bfed6106260d538aa2a1125e7795e4460ae853184008020085b044b7806401bcd01d7127181f81b093884bcef24889425b09417a56e2ab04a8842209420ab895244f95a904017b455a05e6f02ff900187dba401e0edd37e8032f22ad6918b8c5f4c54a98432a6bef7b8f5795191ad7310200f022d106cdff6fdb323087c60060ef2a610d79664000742af23e8fa2d750f51801e7a843015492fdc55790960e9a220c88f720641d475345e55199182033819ec91372d86ab4c91f07c129ba9bd0892c42088d9cb2006f21f30af8c7bf116bc8d3dc87fc4d135790a4084411979524e59a5cd308618f59b270dc06a130b3b850911d6ec8400c86f4ab4bdb42874d13df9efe1d23fa7318a1d82d8600604c018d13dfe6aa61a7bf1882ab9040c8fda590dc018c68af2547ba682bef49a6b0412c4165e88f7400d1d341b2dc7a26cd33448d0163d597d1b38c46e0469a2949fb01640006923bc4adc4779203502dd9b33600290010022b6d515f33b6465949a90) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c10 : Impossible (fun _ => 0) (fun _ _ => true) [10, 9, 1, 174] 0x4000000000000000000000000000000000000000060280c0000000000000000000000000000000000050001100014000000000000001004000004000000782a19fd :=
  replay_sound (decode := readAt 0x14f42991a192dd98c0c8548b2e22cce168f7ff464e14e7908660d3cf1377e4f58e94dfa7131c17a6c1e2030360614ce2d1f9145a6662d82d52216558e6390057116fcab78d6f58b72928ba4d9a900260d428075b2ae058e52027adeb6266640028173ed995349d055140e810f945d05e3ad039e402b418c21d789e12a811747fa3a82dc619b785805179e46101b3fd28c200eb22802ca5cabeee58c2c672a2804db30121531840d853508eb38ce2367002960a373a51ca450521f710f86a14702402819e14fb351229229c0fac8d3b2c0ab58a2711979a9b6c6407726ca947bd800eca376449018ab5341da9a1aada1a9174801142aca0e40d85204632ad6d5f64de7b88090242983cea03b30726c19f26e6eb52076040de45cc384c2a3e21ae123e21e95a51d35c4050ad0a45b4b280606414a88e2a8a03dc65a95262a1eae23513a8140ab954558ab2d5a92008c42d32429380b2a520812681354c535521a979e45f72a2da1e8144ba14c8237db4299015b0168d9cabe6e75235b1621b01489311fa3a9ca7213da01e31b3c816d8ab58a03e3334bdc80b231e2c323671261495ab18d67864ad01551ad7bcdf2931405a84d42a885b43084d002b00ff092a281a6f900c3d6a2992aa03b6665801eae340c005b58a665618a20050b655181521795230169d32800b46a1a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c11 : Impossible (fun _ => 0) (fun _ _ => true) [12, 9, 1, 174] 0x4000000000000000000000000000000000000000120280900000000000000000000000000000000004100011000104000000000000020020000040000124a8acdfd :=
  replay_sound (decode := readAt 0x82a5c9d9d1ef804328ba8c0a8c0622010fd269600a8c00a448039ab002e8a74ce5e3ef594e40600656de91a898b000531018200613dd2f422f641285c186a4897a46cd13f43fe1c8060c0284392446187bec455661abe222bbfdd606eec0850f9beef53e6805e90b10bd0ff922497e5648f0206da018c10c18c687105e86a2792c09eef52377ad6fa97a30fcd13ddad65e84f49fa311a66871066db014a10104350d05b8b3ffd7d6a1ac1c75316d9f1083f401127ea01b28015260825330370e80a06c5498331a42512d32925baf0c6c8480afb4e4b3840d4350ab801a9d3f41ee46d1679f2108da90fa86843bab39c213039f263f636709acd3190252b12d6b31696c0d80a25f2127e8378f6deb7a987313a8627074d4e2282dc59e8bf116509bde81f00ea874d43a674c1d4c622e8a07e22086ad013074c8936eea36f02284442b711537e22a737ec32e5494262cc9e7ff1b5410053136f809b4aa1aa4a9312b124bc303a9a80620866230c72c8180180182204e20f8096c228bcf230134d91167eabab609763546342566dac35386bd6b6cb9dd678ce786291adb925c9cc6811a8dde5de98e9432e3ccc59721579048da99aa6328b8bb2ff81d2d5b2e48ee645339d8cf446e41e6becd542a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c12 : Impossible (fun _ => 0) (fun _ _ => true) [14, 9, 1, 174] 0x400000000000000000000000000000000000000042028084000000000000000000000000000000004010001100010040000000000004001000004000421280b1dfd :=
  replay_sound (decode := readAt 0x88918a2b15c28e7ee9a1802db81b2900219f303116a1900db95fc71c928a2af023603070e298f2b344e498185271e22083ec4588c0c21ab6c0fdd803cad81c669a550989acadbf401f2a945e0938eb2406fc2c06e028015b2a992af0b0001a5700fffbb32c1ecb2b5359822eb210b03428345e7a6659d7db988c3a8984f53d403a504a820649090205090649cd511e124a5309280550c71925000c3a5008ca1634685e6b500ae15a27c2900580ba5e9346401bb531e7f2b4c4b959190949179b014da8ca4aa289d69d54c47a8928543924b50ac1ea340c0412084896258b217cac79e34f6243ce26b206c8b899bdb938a1a4a524aa4cb8a7560492429a6b1f5d5ff599495010aa07807abcce1285b0a7e80207b824200b6a3b30050ce614a7f42cd4f42d7dfe719fe569667f988adb645b501c749936604de15dd4c5b4d930d104fa470ab011cef3d6683bd25495821ac56caa6c803ccb9582d4091714949e4cfab9ec893a4d44e1ed2f3dc987f2d2ec15b525a1a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c13 : Impossible (fun _ => 0) (fun _ _ => true) [16, 9, 1, 174] 0x400000000000000000000000000000000000000102028081000000000000000000000000000000040010001100010004000000000008000800004010206888e5dfd :=
  replay_sound (decode := readAt 0x48b26d4f0842a0928678051004a5658a0379097ac0405f617a6b2c114241222da825345fb30935805991d6b74a03f80a001bf685418ae756e770de42524955ea7626929ef9194d1a4de4abe66786214205d3e92873c67c4003792806f245315a2c48036244d9005893e88016db5401c9a4ec51068f4305ab082253bc803d012dd28f140743127ab1347f3420a5120c16ac81485429ae1ab4d6694dc2eeda9053758f1e8aa2a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c14 : Impossible (fun _ => 0) (fun _ _ => true) [18, 9, 1, 174] 0x400000000000000000000000000000000000000402028080400000000000000000000000000000400010001100010000400000000010000400004402038081b5dfd :=
  replay_sound (decode := readAt 0x16372d91b9f703fde725d3006fe720030d3ec00809069205ef3784fd90d3e5cf18a9849d038588a2c16f30b79943e84578078320c6b9a1df634fee78e0d8f37a60da87148b6bfa72dab6d43bb42975cd5bfd27f9822823930c992488a0054e1fe3edd2c3d37ada52a6c4ad3aa5200f1d40664e104b94c66545ac1bd2b1821966ac22d6664e91e75ac79e6a7de4dce64d1d2fe0145f85ceaf49ea0efb073cd6de6febc63fa204810a684b68a7ce38a8a4017369ba928d3082389630e5c29809c49240bec480c28302f8ea5003236752a61b75250cbff2e4ce00e1189c46397ae73ccb7f36ce00641a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c15 : Impossible (fun _ => 0) (fun _ _ => true) [9, 1, 174] 0x400000000000000000000000000000000000000002028080000000000000000000000000000000000010001100010000000000000000000000004000000080a08f9 :=
  branch 2 s1c8 (branch 8 s1c9 (branch 10 s1c10 (branch 12 s1c11 (branch 14 s1c12 (branch 16 s1c13 (branch 18 s1c14 (leaf 156 2 (by decide) (by rfl))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c16 : Impossible (fun _ => 0) (fun _ _ => true) [18, 12, 1, 174] 0x4000000000000000000000000000000000000004100280104000000000000000000000000000004004000011000004004000000000120024000044104380391c659 :=
  replay_sound (decode := readAt 0xc333ad6ae001b78c882fd8378c0d1040e6205b2f2a02f0f7a9bc750c4ea48d94bb04419d778e2d8427faf5bbd4eb190d187eed5b1ad5b83fbd4b9afecda32c3ccda500b5c822c70d425227d476352a3402fe84a0d71b89479d0f40d0805014eb761ef3e8000cbaecafc709425ab7b2912307a4080668c40406aebfcca5ddabaa812ea35da1e90770219ced409490caf56a53557ae7ca5cb61d7a2675763776e0625d644a57c686e822cf081afd080c8debe9f1937c24f602fb64499895d913d7199948da532142a36005335545cbb977c9a5301d9623ee86e8286e82dc817ac8186f04fdc933aba1a769da868b3c82c7029037752b19098fcdea5dab708d40f3edb3b669e826a90008bc7efd41d0812ec5324d1ff22814f0a79da36cf58b3d0d19bc12ec6b7ed9af2ebc2f48238d47ee0874a7e4a9e4806abc240534ef1c134c080dd9a646c28b4b96462194a86c8c8f2a02f68741c06039202f910d3861285015de05bd2f0ab39191806c8b421a84aceed00d5c070077ee1b070e058086bd2d6cc2fe497de2f25c5be35129c452ffb06b8114b720089d91727a06bbb30401563816f084a036b60080f1c0b0aed01917258df048034df0605e9b08c88ec82ec052bffc6804091e1174c0f031b02114351ee173b50528e94c026720c50e018a58d2957dc0fec91c2302cafe5cafb2942197310cc2f0185ccf0e55bfe5cb13c8de0381780cdd8a405e5c8fdc61761180795813d9fb2e57d97202c8d9ba30031bb00902f3720731b8a7eef5d29d0d3b421999e2ca7feeb5d13cc62eeab83f84fff1821c23097990300bffc5d8061e621f42bb35c2504bbffd808cae62c79a6332b8ba6ac87e2376114a6fed3ff2edc30ab9aaa291d43a60195c418b4459ab7ac5d8a48dc1148bb16c5394e7991bb6be4508dc1bcc8da822e35296419a69ff50b9f08d01c58e69fd1609a778c07ebe4a8c8531a7c440a81482081245316c002f64601c03025d9b5e1867a59ab07f04b8009723a2e461a02945d8b41af0482130317278c69c044bb176a4094c41002975e111794cd1cba5cf8b4a1b8b247b1a78c35e78df1cd27ed43816227de6087557af390638e180b30e199009cdcc0d720b1c94e16b201c37887989908326408d3f245d3845e34e9d624004399caa9a0693b110f14b38610005db388274e176013081040fe64cc2d73a987add24083fec8fbf91e992911740d7a5c508c3b6e9f1239c3e5602bbbe3c0b8e58cd1a537c76eb6b02d9b92ccb4aa3b4e7a73c5d8bdd4676056d433f92fd2d6e050ebc41aa8131b096012a7933266ecab7c2af7c146971eed9db09501d072daabf3579f862aaff249beecc02337c03183c92e62098def3ce4eaec68058fe9845916d70107cb9ee744c20bb80adfdb64e84a54f02ed667981c7d1f4c0e07738325e265043877fc5b351dee4c432fb9d3bb4218176fc535784ba0ef36459164402c732dc3e743150281792ef30d595b1b32d1ac8c166d1bb6cb90bb97de89a3be21b3b017decd981e0f1725e295dd60dad612723ee9ae189237262180b24776d8d022a2794ee1b22747b8770cb1c0bc1b7cdbe5ad8981ae81a723b7e68efc94040feda867df9a835099c1f4f93a0eebf4f8b34c10f36e71e2472c410f34c81f77f0ef5f9304d3814c0e03d3074079268d4091de53c97cdbe319bb6b36df1c03e2c5a61ebcd72dfd344c03f4f5c1babd332c8356ef19233f6bce204bc0b96e113f641cd53d9231054176a4818c0208060d3827934fbd272a53fb87c920458ef594b2c652db511606dba2795724640d3ad722f30d7b0be4f0b36fc0a5c792bc17ac050ebc67acebe929c1929b7fc5676010b6754db776d40891c0b51fc807f80e727f5bb23ece1f644eba5776d5e950b9c94e3a6a1c1a7de6d0e53085d80ec84a75c3817fd924803595a47fbfafa0f718b13909d1740b642554421957ced84e286b36fa868ce0a2d5269c00010322006bfd62e8d260cbad32e6a9b4ac7ceb491001b001b1ac0d9638006b0fea1c50313106758fde24a620a532e4c0e71c64c81294c76674935d7e95f6080e3062743e55c51fb9fb80cbfe741fc03278621df39ad9c6dff144802d15758011892d7802e97418161137e23b6747dd460ed346c607e81fd0d4a61167d4043973a2ffbbb54cf56c036450d28671ab929a7cc2e70835743741e5729e6338ed38d3f209fbaea1b02fa52f93ccf214f2108230c41e8614f2bad82e0c95e01c86f4a30fdd3031c06c8f5dcb6067bf7d485569a9d2febcdffe655b104e5487e653fe54834607f38c204204cf77a19da774a3f71047582fdf53aea18eb60f000548cb532694c754b74c96dc92e409b407f2ef191b9d7e0ea0511d9d9fb60e61807a0afa74bb33f45dd834c81bd29863f3f00fec6cc25cd7d9d7f483fefd8c31d7dd8675df0ea074cd5bf4f5211fb60d5b38d1184419e75fae01be3a26164a2ecd35e673071fdd60e7e8114c136444190) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c17 : Impossible (fun _ => 0) (fun _ _ => true) [27, 12, 1, 174] 0x400000000000000000000000000000000000080010028010002000000000000000000000010000000400001100000400000010000002002000404a8041022846659 :=
  replay_sound (decode := readAt 0x204d5ce623dd436102efe298338e9965c806c9ab6271821c22aa3215353c674c70e33c644db075519e39f5358667d1f3e826aaea9e310c981d2249043e5a20ca4a0002b0808b5fdd0007441547a6c0ad0ae64898aaf615e5e836bc030a81803faf62b79354d4c78c0229674ebf3173169e398f197242cd14bddce10055969481a82000d516a8e894c884085a98f28d30db6b080c672b40021fdabe0c61d2cf4bd29523ef830fa621d284a1284a018108d36132a425318db1a3e9831c81f28eff16219d24adedd611feacf934451356ae3eb002f1cb9524ff900987d00453042e4b9bf47ee660364e2336febc243258882b0890c8e7cc58625ef730f9c46263219312152409a11cf5301d20f5524c6242624c07502e68292b0ac3a3c80422083a0ea43c00841da36331bd0e9bd0d1b18918774d8164122300f481214b182e04881776f4d22b9882870ea8c6558adf11f6844aedf92ddb9316c5bd0e2d32bf846dcfc6408d08c9a03ca7f34c27c21abdcd2be7c029a46408d5a6fdd34613636da8322c4c62348d235416277ecd9e86348d2a5fa804c8e9be2d5f9d8c64c636461a76d410d086306931ed1a46b4fd73d6ae3282800c8d5b2879da821d7de49141b92dc4dacb184d137b691b3450ae66455cc912e503189a03233efd9a23495ce4244a1436fd94b346fdc6aeae33b46a6e89a32013c120f4f9a77ee4085bd0921284c40a1388567a9a16c0af395fe711b1ba6e85b0c32005da75134350d167beb4c80bccae0183075c252005de43dc5a0b3fcbf7b4bc41ea989c12bcaaf5cf89b20f094eae26901b7d00237759d9c7de7634d2369269bc8c368110e2388d306d04da56269c723a619b8d6251f4ed121d261925430671833b75daa1f826d03f04d007d1b44d1909220ab8c94d2137540f694c20842374e19408ee87450f507612ea8de0ebaa350c20c9e38c8d025e04cda912c326292104618331213d34a6aeac9210ca4a068f848b23d0943401d0140d5a680c98840ea1103a0edaa68c8c2937c261421b5d5074a1e2b075fd401d62680d20ba48e8803a0e8822e840e8c30470bb349c10c80153e298f7550bf5013634c3234d21fe0320220a703d0d0504e5ffa8f08811a4532c8d3220c46f5433a19c36cc5046400d44d1322a038ca088c4efd017c9b22688c83c6ea004cc13503440a35f1c1668995c0de65d0368809a1c0a6bf2f698641e30e9923c4f6984f462293ccd475143610e2301e04c6b3cd36f54b45e4381126c046204212452aeeab0c8d9250d91e872d204211b81b87c098b0889a935ef59d7ad0390114c2149db4c189e193e91a6993ebc00c30cd12004d4c42af169406647a1b2244912374300ffff2c4600f77a540a11ad1f08a65e188409def08bf343069ab46cc660fbd0c10910839b2588741dd0a59026e8cfb750681e63ca79533871041601d5064d08811a49525002417439001d30041811b94b61f583a0193f01d10231310885bf9931b78006a9d95e3a8e4a976d4d14b2e97f0768d9854e8a042cee4d0e074913064051d474847642464284091d980a498e0848ea3a48f33926d81347643099a6af07b222181200747d74e7240247a10e4e114658d209a97fb65420033955147ea5830f7309c2281a3ec84887dcc117551148dc64fde3970a424461d69aa9252fa7ba646d97b0d1ba52441328d965fdf972cbc713bce8542ee4cf2242bff0c83ee4a930d4134086f81a6671f4b5e6b214fc4d00e21d9c9675831f4899d228069992c1189b12626281ed47e704ff59c7a98307b00f51a219c753de6fe13d3268a733bc8b2610104d912a466e6cbfa71001992ce0889bf39141f64e87d081d1985823198efac80717304d31c30fd66c8c7183149ccc167453d00373b1a45041de247616ec8b1c34ff2d1dc968ec53d3c52c812e42eb2d87421e8811989a3a079b104ca37a119fd2e7a59fb1bcd8cb3f70888df5147604d1db1b76e6dbdc4da7acdb7f4c4765cab7cd2e5ad2ae83f799af26b20e882548821c9021c8c5ccd2f8e324c85c03a62808c8d5261d174037451f64d561ee4d047dddb91436bbb226e22eb711535eeb7c0fafbc457f795222e1220221f134a9ac607f1347d53bfd3a2c137144d1f7e90b8914115498445d164504d1f541347d4c7b4a0efe07d9355518d08aeef8f7984fcd492e4e982be05e54d932c789ddb5fc4aeef4e4a8ef8de7ac84247b24a95a466e3372cf969de5123cdfd4fc6b1e6cf00873a659f833821c43ea15274f5161d7535151764c0fe7efa37a827709b51d7268a26c8a4c83ee8aa4937f097d4bde96d40fede84bd47c6deb8aa04ec9b5f9da9888fac48eb1178ebd047dcd4249f87fd4c2b192bf3ee41f2a589b24b4e5c8faa2c2715c50afa85497358d31e3ae40080761127ffd2e29b25c8c6ccc25489a08e71ca7ebfea040efe560e87fc21f7512a43fe3000190884b224913065db2630fe4e5648c22708a662207f1140e56439ff0daf73e0edcdb926d80008a604307b2d61ec0d6643d4607699c47e9500677dcf8d04a938250ba08212a4c3f9a8c04133820846d07425781dda6d2f62c6d8d01310942034f58267a8d23491a448406c6da6ccf182074c29baa5ca11a698054d5b198d50a6fbce6de32e6b7b8ad5def8e966a800721c8d668188cd3ee70e955cc346e2848ecaeefcc2ac7f4b3b0a69fe3d153f8b8bbcf19394ee11934cc08c2a468b0bb4201c1db611e3b0021db40ec5ade0ff07788201ea3382daa13f95913043c23f49ca15254d3b96db308a3b7f69d6d60afb0bfbb0a864d3e564cf03465069d7f4b8eb4fb1321d52bb8bd08faea934a83483fc601d936b91bc656989b72b3b46bc76c26742326a9a9d8af11382bf6893fc89d5b914236a173dbd4e54084f90311163918ca846c0db4451370591b074c1ac95361d4711e561ffd44a9015180f474bf8ca085a0434708cc4764d549000a442524e0a208008c114208c011d018991493b95ba64b548900998a0a35cb1c0721c349822fea018116236f11908981b228a8d47c70d18b17be5887c6e86d978c4f60dfc56129c5c2133352e7e72ded2210a9219f3e71123952c6def9d6f0d206bba0006bb08e72004dae2b267d5b08a9714fd8c036a4081b6fbc4669182308321110fc27dc5db4990b4dc44a96f795260430d3aee0e28c100f573bf500c0b952c535a2606bae2d5bc1f1d7551b8ae4e72401fa93231810db7966d7992) 13 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c18 : Impossible (fun _ => 0) (fun _ _ => true) [2, 45, 12, 1, 174] 0x40000000000000000000000000000000200000001006c010000000080000000010000000000000000400005140000400080000000403b52402004028a100ee5c7f9 :=
  replay_sound (decode := readAt 0x8e9f652e6456206e6392662f4f48d388d1195350d1967d9269e8528bca44ca27080a84b14934f459ea39252981ec0d14789d20b9509d174350889a76d938a194322621752920c483bef4e11e0674f4e695f260bf5ec250141b37c31364250c5916fbaedfb9d2a7a75dbbea06dcb38edb6fd27425326a3e376c8d03701abad28091273eb30166c89b860684a12862128185c33e67cc251d5d6e809ca0fb901c5034d5e42cd5fd8913c086ff8e4a66f09708ddb48701a4e9824a544939c14b9a56558890ca9495b60a1a01cb0554c041760ae886a0270c46e56ad28081a92717b86b3092e8e38640d0e449e9082b7046d386211a12818bea25330e40308d0d40ee5e156068d28046b4a121be7ba0695a0680a5e8c21df4800151f802f81a99109d33cf26af0038d351185fe642c5380ccf793ee9c031b4ef92731b02631cd78c2d694801c5d30a587b010d95792dcfd4b68696bc56c6a1b3172129d30958d2e400f24cc6350d0169d977dedb67089c00ec698111b14bc0b7104864c486) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c19 : Impossible (fun _ => 0) (fun _ _ => true) [26, 45, 12, 1, 174] 0x400000000000000000000000000000002000040010028010004000080000000010000000004000000400001100000400080041000522a124421042c89101becc6dd :=
  replay_sound (decode := readAt 0x258e4b1b6f8c6fea1d232c3c2fd74e073b12d2fae8e2912bcc7ce58d0b4a70bf006af457647962627d2994347d88928fc082694c489292e74eddb02216bc49df1209eca28fc494529b74001651715bd80543b40f3973204200dd3a964bd2958d29094afb9484d02530d5fdac250d3b42ea71b3d4ff04c7a83ad0140475e032c5f8e58a6bc75f2401e618cb224790511d6340762c659d8b17c425337a53337a49fc9846110fbc41f7c2993927e9af1d6ad8018a6b4c9d08d633931e3491b04c8d0966b445d8bb49f9d3a27b52bb04a68c250f60253a540d8695a5118628ac3109695110db7431684a99a6c572a7b59d3539d1b475cb686a1a05436f760d7c7b3161898b98312bb989c31197a43cc3189bdd804a990c4753139f324e09af3ff4798f3ea1a13fb5b7a3ed2d801129fe2627634aee42d33ee95241ab0c73180627f752043945ca900013b9939d93e05702613b9939cc588057d361cf82704f6423fd3109ce98ca90c47991b10d8c736ec89964e88caae6ae3921b13840c6511f6577944c9f98c31114508356188062738311f620f3e69d3a057ee7fac9cfcea8051386f8136d03ac5f550990c52303109793af691212a1ab6f27668d40dcc2753101104a08f2478854ce9d80e12c49c95254c0260d9f64369db61d81e98d31913b21adac250148910694a95329512f91262ff19911bcba7688f25b61cc4e4299e2636c4e10c595266631225f9304a1a815ff102b86b36c252640ae4c989173c962281274c3bea8a750441b9129873778db4ce8747b8f71079d27f1a851ec1f3d78e725a4fdbde97a5ce6548f3d4a267049c25d03b45b1109992b88e0b434a98602bac4a3e4e883f3480140df956c7cfb035de944a9f26bb444e8690837bb441b1b20c236a50330a901435984006) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c20 : Impossible (fun _ => 0) (fun _ _ => true) [30, 45, 12, 1, 174] 0x400000000000000000000000000000002000400010028010000400080000000010000000400000000400001100000400080010402402e1241203c4188111ee4c65d :=
  replay_sound (decode := readAt 0xb821a708a92a52d98b50ad4b698f4c690977d913668995a7ee00280ba886a52de06f90f6eba68d42748347bc9834ebd44c99542960103dc80a2982ed91d6a30a20a96cbda6f433ae2394e963ac098bb688004e250c61622e4810e6c980a614b4d499e4ceba90f0d59dc2af57b264ee5327483fae86ba39275dbb442209d9d6e2aa2111302640063fa44e1930806fa84cf06f8130806939fbd3bea0c6276759c1cdc909c9d7575901291369409a852ec984418ecb8270d2d9b277f0c649e90bd32348d0a417c4317e6148288cad4a425c4689cd3fb66effa42ee70e9693f5d79dfc259a51197dd81e3aa85df308986204efd32e554427d4c6b6f25b5289986ef30393e67cc2e0480e367ef65081baee1b00a14d30d4adb9658f6b0d7f5913b091a6181a8ab7c46ce7cc25477594dcc227796079f3d0606fbd2c8ab5e67e9a34846301be374be961c9328eca6e055b0c4c3f4351f766eea577c9403faeca34764ee4b82ef31b3c7fee19a7e6984f6ebba003673e705c4489a7929d381ffe3a8cd3f27f1fa48d8c32831524423e49fb2264d7266adea336e69953c693965a709fdd472d2099306d9625a704b8df4e2254f9a734cc06b9131809945ca9c970e994cf01238c42e1d3022d39624091c2d34b18d96dc587bfd259f182c0662c8d147fe2b490bd746d44604221cff190b9131ab81d0cc0e646da31701c530808d5ff8dafe42facc21e46818b3b303999b690018410b8f3acbf05843ac48e06901893af1624040062036bd4105419785acd42e43906b835ca5c4589136c8bd6949d369439f16f31001893a1057c41e2011b3c4188825890019b4d427601ed6a249d4888bb64e93aa116c981aceb807b59331111107ed8520cb164eceb7abd2bda5500d4e7f3374bef3144188d7dd2e613b3ad4097999fb506be9cf0658b2c46990ba86062a7d304d9da53df6fa9123ecc16ba73f484ac6997e91ba6dba69b691a44eb21ed2c49d0d67587320cda430bb690c286abccc09898005c3b46cd71760d711a65ed7ab801ab3b51f93ae28621ad73ff58bb36e2266249390f8f332e5512c7c4f8817690610697221962612b1adae988d32f573a6b486bae93a2ec02148206721f50943daa2f886212ba9d91e4e983ac0204810d5d6f2376d49dfd0c7d9fbb67e5c6b2e405f54052267602c41c90311d3003501784a499d749dca6d281a1ec89c4699e7435b1640eb1b6e0873da65df9d73ade034089e6fbb13027587b2742d8a5873533acbf438a5fa309a1e1ca2b804b9346a8a7300bc7ec25d94d3f70084a16fb094257801af8baf8e7304c29b67021f9d7140d0b99e23a6db40f46c3a936c4a886263d3ac39e9f79094e67746bf3380c4578fb4e01002552adb1bc46add5b0df95376f1110ffd221fa1612b7b46d0b03695277396766dfc47b59121ce95f86f6f92f6a8fcc46ea07ba55ed7abb37f51c9689a91f79059de2212a49cbbf4cd2b4aa2b2740d64fc02018bd4094ec00d096592749d9a74ce2370db51f6700267c45bdd750138ad49fb8a809db7cf849c039d9380db5f3f7eb7a12d1a5af126cec49f23500d2b425c0257b5e4f28cd9ab61cf40c4ede8189da6db34ef3f34cd9ac6733b3b6f4c8d2a4696b606a29c0c1792fd276fb1ec4899d80490a4fde7a25e74ccddef72a10820043c07e61056ef5d365013973e189dbaa4fc00944a68f708a9cb7a3faa05acd1ef85f0e42cb668c4110579b15c49953d0088fcd47be2304d4002687399a616c246c79e2220cd3104750c4ca55bd03521a5527ef43af4400474dedb51707bec89952100a04da50cd30e81a208d2052a63c013a24c2a55a5d8036fbd3ac83f08b1b9288dd4ee2370901501594de990a9505624f5a422c59de4ba067c33f88bf30364e7ec052bae9df8f4b346087500ed6a89a7c15b8bfaf4da53b970df38391b4994e42de6577ce4dbfeae5b2b4398bbbcc3a20cd35a7d50004a7fa9130f787b802091b88e860d126bb013ade1b3989c929b843107e9d19bd78209356d79986366ce2f6c8588c5ba8ed97343d8ba131388038c38b981dfe964081d2c68eda8fb0005b646b6481d4695da6336a6caa308250612d256862f74bca6300ced9de97d2c02c4600ca3620971584a1c81174b4a78000530d2e537885d2a49909410ef2cb1ef68831693210ab104e5851687338ba3b73421e18cda5cec537d74b9ed2be36f5b5a16016bf03a644c03a51a44dda00da2c77961cc6def31f6368732a443e7cb92de8fb236997c6b4e238015f01a5bd4e402d3ef3151ac6d0bd8354d59d887dbd2e79525684ada887cf94e6995a7113b114e4316f425a6a54f493a6a58a5316daee729c8041f9efa923721786892702be0607002591b84b1392c6c8dcfae12e156c49c8dc0d3e7f88da038b3dfc458d20fe8cef6d483e062346907f6677c2388b6b76c2226) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c21 : Impossible (fun _ => 0) (fun _ _ => true) [34, 45, 12, 1, 174] 0x400000000000000000000000000000002004000010028010000040080000000010000040000000000400001100000400080100205402a134068050088114ee4ce5d :=
  replay_sound (decode := readAt 0x9db11bd035ead1e27149052d3d7d46d18b5e31cdc6ee24c030292610f3bf769c8231034d30864f50de27c4d2237eebe201f78cf4646fdd0865e6ac37e36a29e85ee96bc64f4292646807ba92530c53d013d090d0dfc934a6110a6f44f52f752984015334fd1a7a107369694ffd493d18e212b7402db86a644bd379388006f7431c3dd1bbef34a943bcd2bee8deec93084) 8 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c22 : Impossible (fun _ => 0) (fun _ _ => true) [38, 45, 12, 1, 174] 0x400000000000000000000000000000002040000010028010000004080000000010004000000000000400001100000400081020404442b12683144108914cee4e65d :=
  replay_sound (decode := readAt 0x779ac69d19c9e1898c344734a9fd11875f012782874dfff821bd0fa1a835061180105475235f5e8624f186e77791852da1a54f057a1b01c61293f2318030680658c0b3211d8c6eba80b10c0ae9eb93435a598e49d30941518461434b5972237673bd72c6af2edda41041cf1f2e488f298f0830ca6e50b9392633c3743c46f32267231801061f9eee5ac6f01289b31b0cf02101cc3a608f05446e02990c8b3c46e468633a75a7cf37c0177918404929320ff24c899c4ef3003f7cccec2610f057a1d5be469482a9cedd0c21e0a88230900372acfa18dd48c26393434811c9907c90702a20803270299188508e95c988309dc0be22f70c480e64cc07ea4e0044816ec4c16e948236c2062a02bbc9720b709461fba54ff2431187d4b7fcc4ff91b28399bf526074460aa7203c537204482) 8 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c23 : Impossible (fun _ => 0) (fun _ _ => true) [45, 12, 1, 174] 0x400000000000000000000000000000002000000010028010000000080000000010000000000000000400001100000400080000000402a124020040088100ae4c659 :=
  branch 2 s1c18 (branch 26 s1c19 (branch 30 s1c20 (branch 34 s1c21 (branch 38 s1c22 (leaf 136 4 (by decide) (by rfl))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c24 : Impossible (fun _ => 0) (fun _ _ => true) [54, 12, 1, 174] 0x4000000000000000000000000000004000000000100280100000000004004000000000000000000004000011004004000000104280120024004151020124aa44659 :=
  replay_sound (decode := readAt 0x6010172402054367b5405c025e8c32f6a3f4017553f3ca4210ba402a3532044b12a1b79421ae8c5aa34cc30115d49c8d9d8267b0a101a9a2f181a900e8c2fa9a29cb0c1f3dc8d6a85ba82da7234e4286639320c3861f7500008c6393054013402f4618668d4868a639330829baedc83035eb2320321e8e0180714221a327388bac9a284031201c031295f0c180806854417ba7cb11491273b2353931f634cc00cd0a103053b432660d50062ea05323006083129c612a41861fa0bd05e20f9ac20bced1040186293cd6071debbd6a54353265454f28ba426153c612a41199517b54e32a78896df5e5ad0fd14612c617e98f767d6ba8a2e15fa8a9f6adab38f5928b8876b021862ea3cd81844a86401510f921f80263931975a65e004204300394108a1114c284c11445894453a625304dd64013c114610499e2cf1a9118d1bd611c40ba53729764deb9264d5244d00518d139490001aa0) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c25 : Impossible (fun _ => 0) (fun _ _ => true) [63, 12, 1, 174] 0x400000000000000000000000000080000000000010028010000000010002000000000000000000000402001100000400400a004000020820002244120918aa44659 :=
  replay_sound (decode := readAt 0x25ae018d61afa120bdda7b17bdcedbdce813e32193074c9d434ced35ed0aa007ce14c32c613ec670b6002a813a0403511d097a3570161bf4bd004022a31610000185246cec44b2f44000aaa0044a8042fd00539a5626dbd0d04a397234c81ac151b38438067969405bda3679044e74400130a52263aa2f50408388724c20a542bc9502ac27236e67640337910e9943b07dc0983508661b38c9f0583ac48f8c326701ad4009a8eda008852cc02a40453829804480b27425edb78812013016005b104c1d62c7db588e47a2f4bea1a80bf4674834fb91159de44c09997c4dbf6402797d400805981ae1a15a2a4eb9d647a64d77b91140d0b700ce93b985bfa326daa49b48f484a52f410f602c230e6ef8e824684a11802c05989486b0f65ad0ae16df5614a10a61e825084105b90e1fbb9261be2b4a5fe015a640261003e738261585902d80b1d636c2998f8fbb79794fe4d8c09420b636c2d86fe34f3a85fc2d81320b9920db0a788cc3901db544577791a4c8416c6da35ce5c3247a33a190b725eb26409cf202cc80601b5bcb97c4e0f7e8fd188b3ca25c0de16ec950faf200b2039d3c9836c6926482042ee640b700cc21114cf0241d21c105b00b19922f58804812e521149190c9d4111b50422be3a0933c8597220446d551220288c7bb046003a51f64781a1ac03f2c39ae7997dd99802f01afbb82608cc7661ae2318c13f760286aceff122dd804050162ee64da7aec1b2402710300857c450311300dd0a10f677bb82608f751979d04e85b6bd3dda8300c9e298628206703438350e56ae65f53fc817f0bfe8325dfcc0d4007795844cf6d7f59c648a2cd1a534a7b1231886a6187182283a6462609a22844cf9d61abcc4f5d3a991149d8074132718ec34c8fd602b1226be2087244c386c4cc833ab3c35d2302b9ca08d301407c4ffe625b6f496f80aa890c29b4949524e483b5bfd4e1929ed9014e007d84bc9130c99848d530cd4f4ef0d62523c4636e607b777b47c05044d5376d67433dd9c3fd60ea9a9af0bf8072d2067314198665f5bba9b1129c35d4810fd8626610008812022c4a809a818600607ba94927741204814a4051ab925d41b648d1f60122633b53386a0efa34561a84b677c00c4e6d8d9e23217e02f390b9275f1d8c0d7189848c622e83aa0d9aeb727411801a88b04d1586b0011923a0c0b577c46c9f6bee58900457d6422462704d49bb62e89a66234c81fae1ee1ec69be3d0821cc204811a67ee0db64b98c60d2e5699008c769c834f814a45d8c45d83485b3bdd6aef88d321a80428b417fd216b3eecc97fa0bd4ff06c80ec8c4c2826a486a41022c1b104609b8891b8887bd888348d1af87b7c4c9311d65f1081d1d6900a6282618a0a02297b04ce10e40a19950504c2d6635f5afc02a486b1afc86347e958c789c1dde8b7a59db1140ce604a609aace99d83de220147c0346087a7711346128fb302d6640752904532751220098908a7a70077eedf8c54ae22fd654d2538efff5c634afbba54c14fd9320454d78d7cc5a49db2535e1cdf528f819df56f7905c3587b83601273905ed120b9988939c79ec4d4383611902418dac621cd2bd0cdbfb4c9cfacd41115416b7fbb244cee627c43be4e8422c9506baa95244c9d445440d3b64801520189a82929b20384a407246a312220d312057411485a4359a7c99f6aeba1ed4d98665f5bb929d41a90991d4f74f4648a7a468aff017901a9226e84aff98e4942bf8410c9e40a2247a14931c9642e42392244b917429a49ed4489dcab0b88694c893835387c0f4b4c795d339200ffccc83e435de54327dca32c4d1d6766af2069626a06a7253117fd1a428260e99cab0b0e65ad12ecef9d227111179561750f814c79d085d115e520892262386927675987ce873173a11426af33956164686284cf3e4356d699097f2acecd19d1d9db1dc8dee40ae40c13237430e901d2a7cee95d70e46d83a6295f9d0d548e20a91cb99861bfe76759860286a0ac2ff72d43d636e3ce6072c3f986c3fb7544bf9a9e40e720ab3d341d31b596b9d4c3d48107fd902e741d5abf3a433b501d6179d094417cc32e59bea573d693e20cea17f353c13716a05f4a8c570d44d098af5cf4bfb0fd4fe82f9872383082301d5348c06609a6af087a2b8b9d37783bb4854c91bf4e1148d086136b8889a0eaa25c8424881fd48f108a97f074412779d0842e6704ca1c44453261965a82b09a5fc62561bd2e484b6d09c9e84c274b59fb2d4a108cd0e60808c4a6287a15a4cb45b5476d92366f568d3a6defe061a90269425a9822cfa5c92226d4deb064f13a1a45ac4ac1c424a4708c4f4ddea683afcd9da988993d5988aa691f2c8ba75d06fdd26af2cb9c47cb2025bca707b2678d27743d74e1a3b1ac69ba4806f8d2f294234f43d74d5f34c8e8d2103a603a0e9064fa561098709a40992c430e2e3ee05a82191f71a4c0979868d2116a42252005005208a3ed2a7212a82602bd644083d9934bf98a272024704607be34f5520985371aa18a0a82a081bc82ba28207cb382201dff2f698626c4c8f507d188708a20495a7e208dd2452f4610a4708a7177b6084f5f6b48f5984d3759d49bd20010c4d48034b5a932cc333ac454a631d75a532fe2275321a9022bd2406b88f7298993634d19c3380ce989320462053b0362014e94a524ef34603120e9894f084c9dbf1b189d18a2b3d6a0f2bce93aa08b44cc3a9933639c580a059b33110811f1a7194aff216b2a48db4d75d4a7b13b2db2a67371979dfce8a63120688a48c8336db6bb0d7c3bf08e227053473d1ade10f43b41f692424cf03a96c229894f074212046c69d108a139894f08759e341d4b5992274b120ebfbd09cbb26b0c7dc5d08624abf03b1c5ef110c5244b269aac264c453a66890448e826cea62448aa264e950854d841098449861da4faa6c91944e13401aa0) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c26 : Impossible (fun _ => 0) (fun _ _ => true) [72, 12, 1, 174] 0x4000000000000000000000000100000000000000100280100004000000000100000000000000100004000011000104280100800000120020440844924104b844659 :=
  replay_sound (decode := readAt 0x4b1004b1284d92c43ae02ea3010fcf93a600c0c0800e22657236000e20b589408b4689719b9625e77112ad2040e4f254b64dff3460046de02a5330600dca5a8db32294c8d3bb91a7257fa1942bc7b7601a3dd694bfc03a3654c8efbca51f0766c8b7fc21ba1a36769a32ea00c02ec269a68ebd82a469cc8f42453270946c420010f910e8171a91b4d5dc99c2049195c618152d4c9f9a80f137d2afb8087f044b02c610bb963dc9903ab93804007111d44894caf0251c48946bf63112310fe2de4cf5a4750104053e5ab3a1472717ba0caff020d0408291f5d83aff2f6d284bd2f50d868dfda286c327a2dfd2fddfbbf7d4dfb40619c85fa60efdc935a63a8dbb69a0dd48b7ca1137e691a36c2dff084d81f2f63a089034529843c05397e4d91a4bea2017bf2d0ea54d88608780be4c4da8dab7050bb8db15dc6f96716ba8cf5ea40ab781f66a4f39621047cb384ce65719d52084860ab7638448b128748974cb13d002c7558026c110f598c468da683042be9c26e836c0844b4cd43b4742085e903ea3ed2a6651d06d1b7e85aafb4c8c10c096ea72192d2ddbbba842055a98a4527029da873f3d4e094a92203b421425d8dfa810905c8da90c2242324336c05979a768a6300c58c9a255d22123c792f55a5bcf53c63e7104b0e2173d36c26a724731dcb15f6d1036125008264b2e764e1da13d0bc974a0611eb02968da356e912a90257fa18225f422742a4fe0701483afa0f9d91a9312cfa5ce71acbba67189b667b62dff8947cf128f9c4201d8b4853c6749a29d7516549eb1a84a48c94f1a918d535b8670ce49095fe052bf688c30c23d7b45bd0c5a31d2a4f02b0993d8a6f80f42210921010368db041a6c120c30012ce9cb674e5c0c6c61809263e9d3b11ba44a349b269da930b081acc8dbb69c00fba405099a26c60fc5d6c1212344e5c4270836f1039da4d0c7e040183d37402220b50e501ca368c9a30f8d8e9e0448642a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c27 : Impossible (fun _ => 0) (fun _ _ => true) [12, 1, 174] 0x40000000000000000000000000000000000000001002801000000000000000000000000000000000040000110000040000000000000200200000400001002804659 :=
  branch 18 s1c16 (branch 27 s1c17 (branch 45 s1c23 (branch 54 s1c24 (branch 63 s1c25 (branch 72 s1c26 (leaf 93 9 (by decide) (by rfl)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c28 : Impossible (fun _ => 0) (fun _ _ => true) [2, 15, 1, 174] 0x40000000000000000000000000000000000000008006c002000000000000000000000000000000010000005140000010000000000000140000004002001b00a3bf9 :=
  replay_sound (decode := readAt 0x2d4f21bc49ed198a444924652108212d88dfe62138e3a21135193d39a9c1debe08709bdbe60a9ceabf0211952c27c0897c108c4ea6250a534eec9d94d8096946d1824e3fc1af1a8e9428c8f33b695cc31b4650494947c56de724090abaa109003bbac4e4d42119520245586a166a24e82742a7ac5584275920683a740aa003cc139b5035351005f0f90776d8002401d80db27a19e6e605ac6cd304602421322d85b490f0f351af14869af487e15a7033ec92ffd92f8aa2e09c76892a8893c61075c450d3e073e15a2a450da10c21c3e90a214726b13b85ce95c08a0ce149c80be0fa504a173e38516ae1528f83023385d497d18392807fa2ed37887240da24f024e18f9684398b3528e70e6948d48411c3842260935e22fa77e0c000acc8c689c418a48c603a0ee8348c06d0aa4e4ecf2c9a52a92f69a20292068db380289a603b1e8ca409a625e68001a6890a49c7cf026cc1a91a7292d2a926509ec2c1445ac901fad21cc4a0a940e94b02a02c447a214326a9a8982ac2153043f3aa06d0a842368c04c5d47a3012a3c1f779e0b3551392843900867415ea033e1190f33a4296ec5ba340786502fe829aa4f6820102072028d2bda007200c0ac49e01420aced5047b4800392d46d183913658450a3ca986d19ca1a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c29 : Impossible (fun _ => 0) (fun _ _ => true) [4, 15, 1, 174] 0x400000000000000000000000000000000000000080129002000000000000000000000000000000010000041104000010000000000000220000004002004a48233ed :=
  replay_sound (decode := readAt 0x4210a5bc61021062c410ff6920419cc25cb85630099608410044863c8f200c224b84ee230d804037b0603941172c45ae2b883ff8e3a2171195150607ff43623eb350e4d18cc0cd1801ca81ce8bc0130ce653fd4b7e71046530764cf1e7c45ff1e7c132a852310077226425c2101767f585a1cc472c70ef5277817a9d34d3c0ce04a116cfbb02e5e92e052302b1883f64048ef57cf339bac45ebe6621c0b51d07733869779c9764cac61c4133e4df26f10b091ad65a40fe6d678830428fade4c24854dbc6093107cc6ae481846477b20579d4291032ccf59023c797790262811e3cace1e6b91e46590408faccc2196a0f2966a757344c8150811886e7685508942840f2701bb04cd1e4e0e57988344d43889b4e229ae6eacacd75e7728f3369c20d14e05080594c254666a2d84c635968988b0aea34f584e98a6a1eb09250779bb1aacaa09849bab319f75816288a4635a299ba3107de53a405d44ca4e1de660c299d1c01e20f27471275007a0310d5dc7018b1c75905ff98094ec55163338f26aac709eb1e6b9123f5abad40842e79aaa48b384c1664498a7d6ac71c5a8c22db1e5e1107d1e65d1e4e624e18dd385dcf70deab68c700670b8887027d713865a8b2a827d211b19b5d5944ed944a0291c4011071966f08f48ab24a0696abad020cbf915e708b89c270fb44cb5e12835001e7af095d685c6e100409240dbe702057997212f3ac40e7481f945700d5c7997171005ce380d425e6a6d7107faa2b17036d0bcc0dc12a18012947c16ac5cd05cceb1041e7a235a8a72d44aa630b2690348a32fb4a748a8327ea2336d4b1a1af914e797521e915630d5116b8a329ff3548375c465c51489206319a3224458f326a53701518ddb14c32b9714cb872901c53160f38194aa1eb9ab48ffe28f3e085d4dc2639d19a2ead3a8064c5aa5f0f2ccc9d033caa65723cfd36fd5cfc6ec63500782d376e5b84adeb5e08c5142bea281b6844d853f86a2a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c30 : Impossible (fun _ => 0) (fun _ _ => true) [10, 15, 1, 174] 0x400000000000000000000000000000000000000084028042000000000000000000000000000000010040001100004010000000000001004000004002108e03a33fd :=
  replay_sound (decode := readAt 0x2b4fd7aa9ab8859c2cf2a81b39ffd84e6d39f965c8502547ff223ae7e0b39ba26f00afecb8b609f514f5bb3d09f88c2ceb2e99ff206c79ae4e0ffacb03750fc301b509d6664e819ffd504e1957f1c7766fc4573f11d74006ffeae4dd217a442427471c6b5695ef943d716d40b4dd1b49a41cd29bc049a3fb2d11668c034692473f4acdaa1c4ce18feab9116b8a8bdac692052ed6a28b7d235b89b9b524e3cab8e5e1a536fe18ca245a4e57212d72150574a1e7598d2ae18a2997dc84faec250078292754de14db18f2950200418b650d318e31b8a504a0140c69ad6628f134617fab2c292148512429ed7846b4a818053964e7193a55ce1ea31ad4b527475d736a55c2be467b9601dac8d4b038010ce9e1bf113cda22746f80e07635bd857c44ea28e5e6d507decc809e79b4f9e0afbc72ede3000508b1c4c68c9c05d96a2b1b2078a435e9073a4dd1f7a27dbdf4cbf6a62e84cf100cd71f7a27c15fd7e2d4ecb8873e1df3a8181226f09e186d45136075aee249b3ecccb52d40eb03d62d899c2ce3ef5152024ed773cc44f16c7df7a83bc4df2a1672d65d002376b93a8e1708c0c2c9786bf2ce91792be39f1cfb7b58e9e16a2a43596d7774c69ee00bd6d84b7fa30f85cd64bf3b8b837e4e151421a838298249c7e17c4c097921f2bc2dd446924747c027e545376866485b8564e4e1cc563a8996f56e11138929c739672f23e32f2e66e7099984a38b5cad418fc8f2fcf408d4dd6a00f346d399e6fc80feb54d600f340c04f80066ea9b81ca5f66c64a3d6e95e634ea14bf21e7fc569dc2b4d7985230daed358ab387100afe5af707a0a40ebf970577fd0476e5380f2548f26e87330a4c4cc70c44c939a9570e6a10c3cd7351ba50738cc49c1e722479426e14246282375f91e46a6710c928ca8211c204ffd35d13e8e1bf900fae57930df8c344b9c727233f23583506007803053385cb26c919e18629e3639b1ecd8e7d8d91e6c71c26310f0c95f2205ebb056518068cf9efa9d27cf397b6b5b4d1bc50c227aa6314b13330a438823996d624b508b93374cc26ec6a0073e2a4c4d73706a1a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c31 : Impossible (fun _ => 0) (fun _ _ => true) [14, 15, 1, 174] 0x4000000000000000000000000000000000000000c0028006000000000000000000000000000000014000001100000050000000000004001000004003c00a80337fd :=
  replay_sound (decode := readAt 0x7b585a60422f9cf5a8ad478f4c3d603700642f2b54e209956cd4a2157cac452b65548013a22b559ed7ab03566de8056ceb2a982109f35e0853810f8ae8b0c7cdb8148538c08429794dc6b597995ba9eb10620f0529b5e6e02b117c093c65853bad138965b7c3b5eebdac295a465851ae89afa06caa2e15a84c42017841a8504d2b84aa02de5256d0508b680f78b116b3c63bfc25005b6689936cdaa29c39f8d65ccda9aac205dc01e5cc99e24f6267933a6af38e092926ba0c135e60874c545345f5a82dae2ad772c2704517bdc5b30cfd6a0d8df008430f4eccd2ae444c5b131c0e61ddefbdb4bae4b99865725a892745b88281410fccfc158f52e560d7acea9727094513f0684ac29152848235c44989d00295c6b56663cf754712b49a8670893d77eea8e214d42b8a578de260f5c4421384005277f206a4a13738fd94be8814ce1717130a93d6a085c04988fa3485210cd26feda3b3692b5ea0ec2158cf1019327212e05b700a1a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c32 : Impossible (fun _ => 0) (fun _ _ => true) [16, 15, 1, 174] 0x40000000000000000000000000000000000000018002800300000000000000000000000000000005000000110000001400000000000800080000401e002a00677fd :=
  replay_sound (decode := readAt 0xbcf14a282ab252214306fce5e455a202a53c42c2017cd6b375e2886a790028020e22101694148cb47a509022c547a848050d50c352a280fe63d1279952e2882770b63d51e8f4a2aa70a000597622802a851552c0a82a047ac5f8f6a11e9b53c0a802969ae9d042206e908535204085315a750d414d6b1b455351d211d4d42da6780fddfbb01f80de21b458c484d41180dc88860b549bb6da8dd28def20f973c833390dafeb88cc42c00c38a96ea89af6668ee5bd343c0e4622fe46128408c1680f19b78810765929ba6b7ae550b48be6dd21293f6e00a40c138b88055f475a9be5492addc64682542a6b746046b698328470ae861c4711082a4a1122026847148a0775cc7198850601ede8aaa8) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c33 : Impossible (fun _ => 0) (fun _ _ => true) [18, 15, 1, 174] 0x400000000000000000000000000000000000000480028002400000000000000000000000000000410000001100000010400000000010000400004492028a03377fd :=
  replay_sound (decode := readAt 0xbd2228367320f506124eff8a81b8aa89c74e38c6e7004794b754182990aa0a3a7472059cea353de196df1a067194ae5e9095111632eba546e849d67284e8846f5a26f33ba1907c4815ddccaeed75e72d4f21393adae6a21dae9034fd649d00f90be4e1e4807fc98b798c14d4c39187fd2511640c76f559d620a6a6b26e863ce31451618770889fc1a54e3ad4a6a10a94d15803970942b8403eb2530e6a617aadbcc84e747213f868f49e8221586c051412e13b7ceb548b7c333038b86179a4e99509d03491e205d6c53bb74988fcde586ae47d30416f9496fc4386b5b8546e6e1f54cae635c3736de30e5f10e4b5a326e7f4740e23fb9ba27eb4e40ae48dcc4f1ffa7cd4c2b9ae5c98e67996acc8fa1455c9ba7f721779d03013dca32f3339e31979a7cc2e71c35cb8321605b1ba0dc39cc2241f88856d6a09ba1186e730ddf46fe80cccc3e8c53ccdd4e6318fa3ee9369423025666e2a31e20e0332a613cc7cee29daa33379fd08ed2675b3fbdc0b86002826e9bb4ee2a429c62d84abbcc9adb676546a16ddceb69cd2a4a06ff2039338e214400e3af53849d2a459c205d26ebf3ae9ba53f2556baee62fce29fd25083e802440b70305f61cbf31ac42dff0226e26ef3310dd384e1917ccce19a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c34 : Impossible (fun _ => 0) (fun _ _ => true) [15, 1, 174] 0x400000000000000000000000000000000000000080028002000000000000000000000000000000010000001100000010000000000000000000004002000a00233e9 :=
  branch 2 s1c28 (branch 4 s1c29 (branch 10 s1c30 (branch 14 s1c31 (branch 16 s1c32 (branch 18 s1c33 (leaf 156 2 (by decide) (by rfl)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c35 : Impossible (fun _ => 0) (fun _ _ => true) [5, 18, 1, 174] 0x40000000000000000000000000000000000000040022880040000000000000000000000000000040000010110100000040000000001000040000440022890119bcd :=
  replay_sound (decode := readAt 0x819db58446c4934b963ee606c8d8814112986f9362390d70602f79383c99032eb53442afb186adb14d64f149e9d85938f9f017f7c0fefa3fb6b036a68198c5314e29bc34eb13ad100127e9e879cbf311c5bb31f54585865b7a5d9e8210cb83353875b7702aeb1f435cca7041ff9a70081d7d060cb61ae082cd012500e0c601a44d741becec66028ff80f075d85b75d8b07e76ec2fa525500e863ab7bd79e827ab6f4801ae05b468007e188144c283a1848f64b78007e024a01fb8407e8054f3f40c12512b8dac80dde90438c762a13b24404ec0cf0ac31220fe4007e901c7c563db8a04fbc0fde92560c213e0155a94c44e07f66475ce6bec030fc82ad71438e15130e3b9310f871de581c9983f0442df9a7f31104d2722c4de6b55bd042632deebf6bf310ad2652853db0eb803ccfd02fadacc412861fbbd28418905147efd8460e991d5f9af31021d42036fcdf9e5a204a2d001b5f57d5f5f1841af6092f56d031e7d4f9a94e3db47c1ffe6845039cc2ef2cb6bb917bcc28e02c6ac4911601f98ea246a25434a63a88114f8f79ac5cf20af167baded6b4b3314e29963796eb445bfdbc2231fc2ee6ac4cfa2eb17841acb4732ec463f9c535e7909f498850da4d3d8a7fa1feb4e95f2e99384903798b62a6ceb105d2ac10b623051c20e3b2b838080efa56d2056d2075d288120f0310342924690f5318498cedc00fe0379260dc04667e024f5a57d23578fbe2bacd4181c9b3b3a45eba76b0155bae9fa0f760a08c9e200774b8a62693eb629e8dcfaee62e4c4ab7a0988000c7cd74c5c1b0c7e92865e700d28850199e6df2637b3eca9a04080c852a1a3255f50890a0a36b130ba03386ef615f3a60204834550fa4b1a8c02dbd4180f562f5a27406c126c53b054b073ce06c53508812552355940dea0562bc0af4f63ef8a635520681d6875f0f26c0c1ac0c1b58a40d5211845ac5230022dd6dc38d6559d46ea3eb645c72bee6112659e131215f5b56d3a6010b9f70c9d907cef64e97fff15695df79e62267b870193c2824d3840e3983836310eba634a6ba8ea44fbb840fc895a4ed08fc1b532dc831cc1b1fbcba76dfb0ff8cb0b80379e6a3e9935bbbbbf25f09779740be1403aa9065bc08dc8b132da9028b8d7842653aa56d336101d6f5a249cb76b32b8f3766c11438924ec10c600360bf610d7c0de94ea035701f50094690f453b363ef13390f08424899dbde448b0358b16c5e9251d46971480021060f481005b70deb589003d4940d1a5898d7dd631509252240e82d8c3e80d10481800631a) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c36 : Impossible (fun _ => 0) (fun _ _ => true) [10, 18, 1, 174] 0x4000000000000000000000000000000000000004040280404000000000000000000000000000004000400011000040004000000000110044000044040684439d37d :=
  replay_sound (decode := readAt 0x231c202801f1808069c89c8fbd39e70cca41bb4ac9ecc91403463a54219eb8a611baa68c70c5327464566ebf3d6c916c9d1e4792c3c88c8d14de413c2b787c4dee0700f9bae435b4af009c25ac3c8620b86e14058620ddc435c2b1a6d398277f9893fe7c4e013845c524075dbf4c27069d6d43590303030d9480e0c6ca588083038efcc5009c20277e4e180a38749a8a100183808306411b5a0920180631f9bf3646fcda6bfcdc53226d1d54384a500b85ee8562a70753369c206ce18b702c0a78d4eb4280009800fc81375d670f038a7d6bc50c631a6099d8dcc7499c302ce1aa4c213d6a3ef7a05d13f143bfea919e07e438fe0bdeac902e9a01d4379c63c8bff312e632f3a6d4a624a4eea4f1ef2029db8c85ce6dba4dd78435e1089c5ef245b78647848d3975de38b6f6823ce4e4dd3c701e34e4dd830db2b7e64477d6e4a75630038e86e1b38407e2673b256b3cbb5ca5dce18349bfbe0c020273842593c330cd433c6fc9c2154380c133d3ab680b6cda710a62c4cfaa3cdeab6afb709ba72c2c40469322e18c722f8993a130a6ceab6bf2410fc93a53008c01f60956c4e2b12e9d9c270b5b56f85b0f4e7e4a384263a95e66e72274980fcc1ac0d9c03865d4b70680c054ece804e19245bf37ac1200709c70aa2c0d37e601e771098287dfe0bc2b6823e6d93fde2a6ec118b070c11497a9c2468003f0319d16350c745a7601c2053b826dc906841c9c3ccc0e94d9b54d5b5f98a41e6e97e645f8bccce19a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c37 : Impossible (fun _ => 0) (fun _ _ => true) [25, 18, 1, 174] 0x4000000000000000000000000000000000000204000280004080000000000000000000000010004000000011000000004001000000100004810244a00290891be69 :=
  replay_sound (decode := readAt 0x103c9bdb13a58862cdd30b8824c0f6c1be311a0df01385008a6ba8ad88f040d2bf246b100fbaefd36e9f2141d0df9fd32afc94e547e603fd75f9ea3b34461f9b932309d75f980ffe9b354235d0d5a14a48835d184818608088d6701ca4040a2b02f5863d8046a0e05141c2b607b836a734cfd9a6140c0536131947fc94c6569faa0f91ffb00c61fbbc8f2928935961e582eb1edcf6e5cada6e84b0ff32e159fd7af514f9811c6443bf1a796b3129d06f1ac02e13b8813a9d8652b00761274492ac76760466541185077849c75140b85bdac2b33a084a1533960779532a6e2d9a73102d70ffea818f7066951c558c1d47569672535edf912599dc4c1d4dd30e3f4fd3fbf511dfd85b4482751d7291b71184ee407e20880053dc7710d6750079118167e12a62350630eaf4da1644eef34e1250721ee124cde9941ce1292dbb30ba4b88f99dbb26784ee2a0c39dc4391e441b9d3a318827b7dc7f52040b0910ac25ed39291867a6a67a3692ee233fb38400a98921c9518c49ada216dc1dee0841063d412bc7b0ab5f0b693873f026715f4e57ae7049c60a7a85273770296a045ccd220dfec0b0a9288842c14192c8dc549f601b0938f6ea0d910861e480822a64153c47fea900050c4c24010656791a7018612c17271022ee52b0cb15a1ee098c0ca70958f5a8a0c54d622ad985ce58859ed407849f37b69ffe8c75d2942393af8d911203060f34b5118446355b18f58c73742ba72308a2c661419c7ec462021f12342107583fd18e5379c44538309dc7cd1e6ab701ff9a8ac01ee300c68ca4278ea3c853c24230e30611401fe533aceb9a8c6097a8410c3c9fa104928f220462c96e204208ca1011984e12324ac28d84adb8e12266aa1f23697f767819ce50f88465b0881cd669ac4085dac83899ab74aa996a80153c75307981a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c38 : Impossible (fun _ => 0) (fun _ _ => true) [30, 18, 1, 174] 0x40000000000000000000000000000000000040040002800040040000000000000000000040000040000000110000000040000040041040041042c40042913119669 :=
  replay_sound (decode := readAt 0x15279802bd5e808780d0341a73dcd4c348116bae431f8c005b04785b0354500c35e0139635d6328bafc9b6bd4529072301819d219d6d5197a75c0a48f81403fa0a82129cfc39a0317bb2b60994299609960684b1f03b3441f8bf4819dddb6b27787e732bcbe2bf310fc1ab6cad726bacb1c1ab68d217d2dabda0004ef1aec0ece0911da7206ccb0693b9aebaf27047eba08f2c7aeb6a73b3c04adafd2f4c8316212f00ef9069aa324eb08637b276a09d6dc1a568d32b7a5c1a56c1a12eba340bae9fb88f6d8033c06ea3a85aefcb0c4c1097853ac601d923bfb366b6bf4aa21abe210c58be386ba00e13e306236eb4caa2305ecbb250720460c5b0e1aceb19e1801b61e2764a1ed4d04e444e2d5b0afa83afbb76475dbb7a435082888d97277b3dba32a881aecfb2444e28eb1143fddbb2827805d908ac5d84a304df7405a3f26046ea92b5e9277ab8796dc1bb212f0308890f807684dffd76403f96bb370e2e6734c03f9691b9b78a98b0ffd5b80b1923fe597de6dcca58f81b6a40735b7c95b4067fe53f865c7f27e1c8bdddc03bce0d53e984ab6807c06d7a593b052354a2bca6a4f2000bc16d1915a822e2de036bd123fa5b3fd3dfeb36c838c186724995b7040039240c349c0778c6400a9afb0563088ee4051abde1a875c9d257c0e48525da0215c25506e16520007df94f69d3462260174f51760206174018075da44e6b01123ecca04192dda449cfce20893d601821a4ed80ab7c542554467a48006304b008468c1ee0f77c6052bccf2d357c1a5f559fbe1c10839a02a00a8c000d3e06465aa8dd240dc6827eef53f7a0c04ebca7ecc8e00fe009965d8557f21e980ad54462265fd4238a502826c8cc58723ae4163c09bf1d64224e2408391a5c5c0a141368534e8d717e2b6bc79b36a9e68504023653043848e903c08b5a6d17479e04840c006f99914a81bac6176b0f39db8813bf005d036b101f7231908ee0631a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c39 : Impossible (fun _ => 0) (fun _ _ => true) [40, 18, 1, 174] 0x400000000000000000000000000000000100000400028000400001000000000000040000000000400000001100000000400010008054002d0084440046862119e79 :=
  replay_sound (decode := readAt 0x294c28e1a7520d9fb94c2bd14f5851f9dfd33d67ebb27e8008c6404698068725bb83073b367863f9d7b794fcb83680b43d2c67045af844e0c506ce01c116becbaf706e281418c042b009d9d4fd80469d52313ae080fdc1e0a25fc37ef8d29c4700377512fe1bf5b4fd824f6469e3023ca421c0202821ac45e22f71515e08afc101c501411a6ae768430f3e07ec890f807cd3ef4a4a330b19c1b8af4a2b34f8cdf41c56598c17f5342a53985cb3e8ac03e70d9c28aa9aa56d38820e0869293b45600bb714e4579a84569c71150f24bb838885f76b6c01cf41804e37601b24252360870e676c8f4821e45046aa54d05490aff669071ba710c4f236429aa063c87a4283a5843007cdd9a6b684b6d4bf2dd01c3500f84b69c21fa4434e24c9d1af919dc19fa70596e69bbbebda31e285794e09281824a617123f3a12cb3ed794a4aadf6b612856e83096d6b7fcdad87300e1ff309be5b96600c0b8650f413be39a53d90a710c72b8a69c02340fd4eea103409df80491c1bcf290c78c17ebbcc8de63783148617677c8c5fb1a448fc030116e52a0cb6534a630cc171a5d8e65d973c6825d2e79046c280858a0a48d6073622e4e72425ea4f3a6dbb603815e151b817d31b1a843bc67f70efbab214363748f613a35c078e35c194c38ef8cb93805f038aa0100ecd814ebd7e0c13714dd0e3cbaa403ac650dc1d1386445b2308d2b812ef11d54c5ac6c8e6c54ef53bd923978a08a09742512bc01ed258d601e399789e4be090b006b635c9aa605e4a42a41e020f9a7c4ef54c23d0a5de00d6c69d05eb8a0635fd537bdc01284f0c02f080c8b9b32c0b76d137c70342c287576113e8a77664ea1fef8d39e0407ec02ebb42e29fb70659fc36b754f33806ae6e9da104df9986b376009be53374ed943d6313390a42deb7c64ed01a74dd13bd3a5f75b7c97c7117dc34f104a6e90b549d5e21e53b34dd216a99b7c4ce5859e30c73ab24198d870700040a7ff5486345250bcb91760f26340ba17805ce5a6e8c41c7273e42e635b72fece20813831eb69ba341b0007ef2d38e09b9022d8de05ad8154bfb4779fdcddf86c04dd9109bc0b2fa9b4dd0399b22c89c50069f1988e463c6f088b014d19e1355cd036408b6678527753483df9efc88e00434da3742b2958c45c1dec8d94b8a907fc1177c11fbc88c94b2c718b6e46c80ebb131fb94a714ac88052c00073d603c65ac609623c13556022d277fd057f032460485ce52c3e32072902b94a37fb80b97c66a91fee2df048de6b0002cc15a31df0cade0702a7b33781019bc03e3ef176340c0d302044fcb32b5f1cbb20647b630d37c72ce00826e404dc82743584313af488bab600e06b675720e29a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c40 : Impossible (fun _ => 0) (fun _ _ => true) [45, 18, 1, 174] 0x400000000000000000000000000000002000000400028000400000080000000010000000000000400000001100000000480000010010a1241000440892842d19669 :=
  replay_sound (decode := readAt 0x10e39c2e4d0d1ab871d4f754ff54a67499f23af812e01cf3e7cdf0c2ea089c44f58c32708ca7eb1e479434fd097090950ceb6b8a125334f8ea027eb779809cfd38423001879d419423651c73ec82db813ec3d50029670c3c912669c9773861e45d99a6677f645ee201ca6e2404a21a5cf50fefd6906173cc18a59db28f2651bb8e139c985cc2e97702fee2611b291e6aebb2902869800cb9c2771317509a1a6eef532eec628e1ad5e53c7079c240c8af0d8c502bddd963e84a3854c10d384e152991844340ae12892002dfa5b5cdae42f650d91796fde10dd022980a20400e6dada10a7d914e423a796b735c9384a5a40af44ce11f66a9006c3d0c57527515ee35c8c370ba94668d250d2668510de5224cd20404e319a40422ea30410c70d53e4cfee6aadadc99ab69c30091f6cbbd1c224fdaf01c1a33848374604387a6a8937c714c0df8046699a10d14d253856d507982714d7518211aeb59d0d40d4649d7a75d52267d77adc5420941ce4ed73ae93b20bca9caf3c85127ed06fb3b79f984a60b6ad2b9308e17ab9cc6a97762490f04bded271ee9d200d9b9ce118c3f5c1c3606c026e8cf2da31984a4bfac39b8709e8e11d56d1d4e10c78935bfcd2a1c260516e91b3bc790bad00f893c24dd06f9f322df99c867c267d9fafce01247a53dd4e6efa43c02bf82da169399439fe703788c02207918208e304cefcf758173191634f8cee2a3ae6211cfccc2fe593c238699182996459c779b1a4ef04220c103d0c42a16188f302fb3b093f728684cac20c7998635af511ccac31eb71126a6afbe2ad5f10e43d1b25cafef5217b8a29e01c961e8432433831434238798c7090734a71031a7cd2ed09cf4f2dff0218b72a6738cff60a4aced391e4664589849d9eef4e2c309496c1f07912bb7360944015ab8250f243d3a163c95d2fed299d213adb36f18a59bbf69b9e31e723c90001b949bbd6d0bc85a842fda310470d8f01c9f2188456ba70f232f3ce00008758a7d2fad43463badfb6599c2869c231d56b22a0dbd8620b70e405e06fa4dd3a011e75dad41ef84837f71189d70475a810a7f398f354a8e08f229fad4dd7bf993a167eada10a7c03749d20561037ade9258c64c8d9cc79ca4dd0f4299692a5dc63840296d5b479286fa59580d6e6528adc541e7e900790a5d437c8c72ac0435c9c530739450457d3948fbc20fb819e858f30879a161bf5b7f52e401933080388116) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c41 : Impossible (fun _ => 0) (fun _ _ => true) [18, 1, 174] 0x40000000000000000000000000000000000000040002800040000000000000000000000000000040000000110000000040000000001000040000440002800119249 :=
  branch 5 s1c35 (branch 10 s1c36 (branch 25 s1c37 (branch 30 s1c38 (branch 40 s1c39 (branch 45 s1c40 (leaf 129 5 (by decide) (by rfl)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c42 : Impossible (fun _ => 0) (fun _ _ => true) [21, 1, 174] 0x400000000000000000000000000000000000002000028000080000000000000000000000000010000000001100000000010000000000000000084000a00008c9ec9 :=
  replay_sound (decode := readAt 0x2cd74948ce144ab14b2d2b28a94884087bf123540a7961005a02e88d05a62805d7aebe8dd1bd87a96005840172d3f5082409965b708796dc6de88c040a1284100a658f8a88b0050a8a52c8152b6c2014849e214fba50720385052850d4b51e209605abd052148cb90535a4a14805101c83f6b14b045c25d84ad84a89b5c64dbf8c9442c4140053cc9ea04d6dcf668f478ad5e16e26c40d7524f5881d58bcea6a6dfa904d00f18823f78ad21ea32f0d094f19b49996200425c766097f06c08520988bb9a4f13c789a32404b22925263dccdaea49e2b394552a827c003bd835c40a5313c42ce91cbd69ae40dcaaa2a425fb4d52f1043c0b99e642149ee181aa2204df494ac93b6247ba59e9fb24ab9ed9b2ab068e52bcc13e91d56d59b034c4ad684fd34524c4f13166961148484f29484da12c2e74152e9bf78a1d54dd11ae80b098eaf5084d0824f4f79c412af1ff7a659023fb01201aaa282a2d2d43c4a4269ee7eb51d62a810291122ab50f420a520829a85e50a635972125e24754270e38adf22006c770717349d24459fa7895e00e0490537c83bb874e7b263cf2c67085dd93b771d5253b28080148d3dede5be4a70460291d429286205271cbcad0a429090110fd0a52280f072073af9512ca3afb820e286ea09f48e3c531954e1173e1a6578f6a8851e4a55a58526192ad425c9efcc58c7309424791e68d493bfb0cc70184f17cde350845f499b7367b7750e93301a4bdfce1d4004fa4e50d3929045247c80e48854c801a6e9bbc80fcac25050eb209aa04a047cd3929493fbe2a6093bef1288d088d9826c948ac9de55eb88f433623d8db200c39cc12f33e848294dc4a280dad250532d74c135209c8408529750810d54207d10f9ea409ea170a122409004c255440da846e2ecaa2115a56e7a404a6c81b215103611c949a354488fb8bd3215108e1d4d120548f86c810891dc73513491204452af8451d9c81205f19ea48b224ff2af8ba414b1ea455b090af649451012aadef50a1d2191364819369844090232f62afa52501ae780e80a81006e65c82de904ef02d55a40f163ed62989a65f01af91e90a2af6b75118082451d32b9194e44a21de2c55b7aa2232344d1f7824b8fb508d421da87b43a711b4128748da112c7df140259875fcdf258127a09a0a3c050d745a487169696a6c06c436b6097514a861cf1566891a3ae9a2d336fd5b37d534562a858a4d4820a2af1933c82ad5246c4dab08424e085141742501b08413b9d809570a03e904cfc95c7020822c6d089ad0e8e15448a52631d462e98cad03655629a9d2ad05862eb227ceef63174c5b3e50cf9c6b28408a526935223670b850098db594524e09454b112eac638104e20c0fa9b994bdd1c5ca34299212f94829a840410e6715ca6f97283b4a1e76ad7c85c05260526487bf23a5a95006406a06e77e7102013be288b5b85c429de6b10a89fdd15807cd2e62c79f3bf116c8c754462e95ac0d5107f9e26704152a8a8606a666a1ceabaa9fb3a4206950066af2d35601c46c5d80fce20f52151098187388acb55b796e8c7f7b59f71f6469534293a7a4ed61103ae65a6920521e8c700e2054644f539623611778425c324325d514c03665084cb41000803407950010c556204188909ded44943afda10ed2bacc01a894d11a871323cfc643cee5037154316e0ebc5078f4a674b70d9b5a6d23418806ea19765d1083109964039f76a1a0c28d730841c4ece0db995cd7356c42044211cf809c91846d03c680a40d9922a8b7c9fb648400d45be66d01454256116c8e2a06c45a55439908715b735cd40d0f5c1c4c1083d23623033f55989204aa09fe647138f149711389550be64036388d21552389c6303e151921d3472ab9454b04aecfd945dfe7b40b5d616bb58ada5a82dbd0b17fd511b52d83530f85318b24a3daf1804d052cd2556e430ead414229a1ea6bd4be7ce86b5198f8ddca5922043281b4fd0944322582714aa03554fe2311c9f057a57c9be268828a7c595872244d297d7ae114274508d16be96e7b765b842145af2d7cd1ca128f4e37703601c6b3001e6102108920a69c5577eda3aa42a00b16c5ce94d235a45da92099b1b23a86fc755048e641c32ddda6bd2123d14c606752238c205d8ea05f1d4d7ef444089ce859394a4c176704a8c984157ec5b3afd39ba1a869f232b62b6f28edb5b1da4ef34222869a0968b64eac4342ed148d4d216469423690543aa341515694fe8cafef5298e35786d38a88d1945384d07aa688048ad0ab305580bb508eda6812eb3c368ab7a20ffaa20294d259080ad5050844ccd71c040280be04618219acc2017c528480569515a66119ef68ca74d8098e94055f6808a07f80b30cc5925c051055825e3d0841b5c2841771e99401d5fb0e8090a80e84a68dae970cd16d4f9bf4d19940d487a5a49d034d1085bde9510835d88300d0b4520b18bb1890577342c0dee4253a990101cd241675c55b4035c5369e0332816c40f42170e28109a2691a1eb8edc5d385247fc5fa68aa2404a89a30e94d1cd4b3202aca4cba2276956156b487a06982adc78529ea480a48be21215c00e1215c751571281b201a56a6266db250e84bdb6e5306520c305c300508cf34f9db69583bb8f2982e18b77283d2bb01b46c7cc405f71c93e4255087266557bca66e290cd85b3090a9c1d0ea8dec7592451dd9c61f22ed4e06b2ce1c438b194141c214df98b396583d524c0f482267137e58d23e64d157310f0c533948922dea40e80a11c7ca436b050a492427cfa2147ade9012b062daac4de84738de84f69f21292a49060b86512191ec86509481089e47f56244042e) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c43 : Impossible (fun _ => 0) (fun _ _ => true) [24, 1, 174] 0x40000000000000000000000000000000000001000002800001000000000000000000000000040000000000110000000000040000008000009000402800004649349 :=
  replay_sound (decode := readAt 0xa006f0125188820921082460125410014a8b627710b963c09882f3d9b70bce310562a0600402b6808142183c051019e800a8a7473e729000ee01426dd18842661048800dde249bc550de66020bcf303b03dd5b5808bc0b6a9bf6da48085113886020e97122639b8c7ad717666802dea0f1469c0f6873e08a1198003f551ed4a7a20aa9238a1d6b7c885493a51c51431007003d786127ed2ad5a4ee5f216cc725508f250e440aad6f940a50616a186e1a9153bc771cd848f1ed9480126363df28c9320ecfdfaa527b0779eca9718dd533692c4fab314a13b26f452842f31cc5f252331ac2d70e5e01431c525f0ad0a471be799dc499363b99abeb72d715c4d8f7ae9b6261e70845dcba260497cccb8fc363672f27406e735b2467cf5a7e1c6bbe4a0f6e7833e78030849f9edc4825b771dc52dc6020169c2565227710e149fe730f541ae256735e7c0e255335c4aad541d0b2a998e38403cee01aacb1c5418cb59684f14394214c4208a06b54ae29211d25f34290d685f8c8d0b1a522869b06f902f95c4e2971126af9488b89b4ea552b2fbd807084dce6444ca43de644ce7c0932841b94ee6749646c1002df2011c591ff455857c65941edf2209edc01c4b9b09104c26f12913ebb75e6237157b8e0b69021e99fe85882ace111bdea544b545e53dbd5336cd9c544dd4358d67ca77ce4878e3c7504dc7151371e000470851da51c85f3e6a77fcf179a2330f9414a00393ab8349cde758d3bd1f21e056a54dc40e5e2250ea467f001d8d3fec8056b1a66010494b904fc23096d1064da4532308b91c444b75094ae3effb21c5cb0c027d6d2e50453e9290f0abaf210dd694745580339f9cfc7d937689424f0968e8e294d9eea9644a07642f466c9f727cb52fa8e354b7a7552506a38a8312a92824301d4b98921fced331075e74f9d0b1191e1bf1c411e71450cc994a5e21179840979cce139d10c9ffa389420cc00c418d632ca0d4fd1963ec41b64408691a6d1156437c0691c444924b81903a4a4389d2383e2dbb398d24a1904a108bf3b546284671c17c3c3494907207e4626789f5a568cf27016e97e51d9c51434db836b5b4888645b0e06a52db7c9c303f294c4fce63c4d0939f92920152488213c8b3864dc8b2b5d8c06c8e2637930b7c995a95ff458bf01707756857ead37741c1089f3c058c449e7503b26013bd5b0405e49cda74154d5336c1e4ca1d4a9b86553c5ed1b15056455292470c854c478b8304aa8ece9b61682b22a94a0c0715eb60812c0e108319b61329cc8e06f48796262239c57e29362f6852bcc9be34ef511607f1869fe34ec297e400e54c53031a460a64a5ba494029877e7bd8e3dee8981fd01c6216c8f685a3e73a41f189106cd20ab482226dd2489f7634c85e6b6c399257ec543382beb6c699440fe237bb90e60291c60172b5954228660786ca8a614c03aee499ba7eb2dd36ea2f3536858e23c7ad405fdecafe92935caa68e21885b30c3cff882b6329ba596e977b18a003a7284e52bccaad579be2c0d749406c9febcd8922bd499067dd2356b5a8ddee44246284581b494d6a54d18dd180fe14f9b645dbdd265f3909cd485964097ee918ba1242f3cd6318ae9d73da6366a946350c6386ad631918606627ee3117dead8f321e72949269dccc149d8bf4e117f452537ba3049f71ed250caaf3c7352861f4a08fa7052dc52600fe1417a9bb18900ec1dcd305a2eb076bb174893ed62091f92a4fb749cd9ee07e5f128ab8581905e720e954ebe6a13840ff86f41981e60a626f9b3ca403937da4e84b840f2137c64acf66e729bd96b0213289060ffb58825129f99377cc070b8361b09ed42621b74a53654c84e931885e62aca2b4d95dece0d6601b81fd6d490185bb8d8c76c14217dc6405ac0d3a87009f3c6710d4822862138521c872b6c6303fadb829fcd9e7086a06f2951036a6c05e1ea9b182d0b749a638c6e60562b87a2e21303040e326f4950a8a5450a106291c58eb4a2678990c732411fd821bcc8cccc1df6b1aed87b48d2886115ec3525254cffd893d84a6d38711c661cd240b9b475967153b9b449a2714e61d47197fc83a95fe81a5248f8e18a8eb74d035f3c6b517cff6ebb3a5ef24d21c62223f7b0828d690e25acda38dd320cc7137d7cf32d4a3774879f511d475534dd2a6c1526c1db9ccb631ad51513d909d199363ef81522151d4a4c07de92535e2e102a4d3051ac813884f08c99947492bb909269784ca110a76f70711927e601af9620de15ad6a3cc0fcb8f8efb82b58240b60da7706bb3e25b6e0f3061b81f11e6f8bf2e53b9079807120464988c6c1843cb1318b37c5d63591e3b428cbaa397605d8865a556f0273c461ab54079596a72548f254ee20ff40383fc25db8fbeec59abdaea85f8e5a028f1d2da72cd0942384c48c0c097487ee413001a910932a20ccac05ac640e184fb595543c5340e10871255b631a5de319d7a89009c270930ce32b04539942250495820848610481022091a4799070462dc81380dd038402061e3a1bee8c903b966401049bcf66ee5320c388e238810082412cac13032a3c7908317b042442464e68260001dc12b6b9048032186ee216b2b6ca8b4903890a6b2a0ef8f7640f3e007654f81c6f90389b0db2bb8c1a08c0655c8269823a6811dbd42d7109ce79cc290b872020712151838be46a8fd9d5c1a66ec9d51ccd507046f5158532bb9376c8f20e40c99500a9a3294275a2048ab37610ba840211bb1904f67105082b337a6d020a194a1f0dd8c0482b41c286e865103d62636b13806929a330a1abe2a0ffd4bfd1043d10a656214332b092d882059cee51059593a1885c07a1af178e7328390c40ce56730d4e2814ea6829ee50c4351839094da761e91a6d4d0e4aff780e521043d22390102b1b449b2b2201c8da74c80720aded9049e1c9432ca298647b0105a2c52ca90c49bd206784ca9436a081490da8193090e1008391a040837650fa3a2938a22752aed81bd158c24cc40342e11841208cc236565117448a481566eca73598ba748469bb29c29070a9901a44101762994521cc66cf8080b8694511989450a3c26266085a651654b92e7840680e99415fa3cd295354bffe80a428310a0bcd8850c437a1e80a4072f6872353328ef34a3e431394d8424f4a431392922fd286190b43420c45d464a1995007953a803f59cea24f7b4ef34f6e8cf1b598dfea5231b287fb8ec6655c81015632402a030927c9f2932a94c431b806426656081065429bfd19210b841cb07b9216300a02982344729b98c6e7082ca9f3c89987feda0770832b0023d0637609c30829cce216368d120c8c64388128106fb4b1dd9531b8c12420d531b841c65424841e12092818fe02a14ec63920c463660420097b49c44d4ff5db8daccdc0f722a21100286b004352fffbd880b01c3af130cca88a07dce4119403dc81ed1909241423503a61a84750b4e5c18a367fd086998229cf66dece2929844b1d96b60a19b25c819c41e75c40e35b8d29ed29d4559eb795192862342e745d037f3b30ca27fa7c7466613fd0e46998a48b99a11949385143124395a4f5988285d8a614387dc412710812c24a4a9ffa81bb02e) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s1c44 : Impossible (fun _ => 0) (fun _ _ => true) [27, 1, 174] 0x400000000000000000000000000000000000080000028000002000000000000000000000010000000000001100000000000010000000002000004a000002324f249 :=
  replay_sound (decode := readAt 0x32cdeba4d2a4191d2e233db528e4da900bfc3bce9424405da89123410c6aee66ed2a4349d1ab90a9e28e9a881939a351065cd0c018d322354868973c53425c86d551845c86b4425dc0b8600aa9091b4108302610a8c68c296555128ab2200253531320172035d512202828055208125e401a9c97123732b43431ed94337086a01ed9802055c50fc6a65345353506eb9a978e9a901b35c2fd48ed4a0a0967da9a1520034d4b3345a994c379665183ce9cf685c535200950cc1512a153402125c2050efba7c992c44e68c297473f200d4bdbb2cdd2ebd576952030081525340edc2119ea01bd405450c500020707a901b35919ea22e40a07f810ad82f148ad34034d0c245eedc36855570839f6f736981e6d9f6101510c2dd4cc101b1badca46930604a43151aa52767926445fd73e8887e88f30e43b38034a43c700618716817a8c3252fab43481c0402f184a1f6ad1ca4840289e3249a8c4082309b2b61b885600c84922789a945263d01b88271bf13610a18a1904aaae455926bc73178aa2204080847ae40903d18275c9bb3099e68a6200ea420119846165b3864a8550438950c90887852460c68e40915420300a018aa72dad9e34f782b9becdc902445f20efc2157450ff842aa03215c649010009106151965b3b9ae8d08e9e40004ed233738aeb190dce2bb762d7d76094d891143840122324210469a91739090124e694d5ca08d185ea6addb8092a016a310a9ea8c8d42ea401e442a5dd4028914f000c21395509575a208f0da55d31974865470887de5384033724bad46a34c870f4a6355155233326a8c00082b99b18660972020db75dbac42ae14780f00a65518e23840ac39c35ccc102dde384c2ae46771855c519308a204674a600d548315193efd5102b7143a128e5c4617d8a117154fe9cb2ae2a6a510b871d5714a6f2169a05d55faa48529823b2ebebd89bfd1d9009e32028a3f250a401e7fd48848db9f6848c32245d1e5a03fc6dd49f60352efe28e9c44cfb0a5d1873ec6180d0b9c022400e00c3e9a9016f30d39253b5802dfa9147855ceb236d8ce70f05b8db085d2a62003fa216700dff3efa960437fa430909ab4001725c6fea5001c755c16710441c179c9d10192cc1e909bb5ca8d1d76d31c755d3e5744ccdc0fc0193f4a1c8cda42602ec3069a32bf53b8e9a80d2f0d23c80dca11a2aeb8aba5eed55253bbaae0a12abbc1b44a68005bc63ae74dbaa2ba9135a633b0b23f80dd062ad8b2e2087dd0d350baabba92add8643af20a3e44640ea5a1265909670e88f6c4434f070ec88cd01ae4d4810442e05665738556e24f85694e09d11df537640f39ba928fc23b79936d43557cd21337c2f4481903cfe0c00570c7347e0c0dc6a110f80e2c6332693240363ac4dc93ec79a854057ced208491370ae2de18f32f997c06e3cd43d1d8713505ce6ebf38cdd38f6f8ce48e13736801c7fd660cf24d0bda0866d102b127c984ea9801de53a493a38493b0c6621a3aebacb2f102bb36cd6b6b48c62150d5f35dc4171d200b8e0090aeeb9021211451218a912efc7f12bf8c8e80710d6701780708c669b474cd3634986e88b32b988cef78eeb9fc735a82789b9cf1ae4aff0ac6000e26301148dd1c7593a49828fae7599b48ef10c2be6e859c0386e111b9c33497de3184624b4c2b1189e6888f19a63266d24a24a20189e344942b310a9c5e35da70cb89442e8ba374dde8b538800c9e3f7776310f18423244c15f21c81a2820f2065442fb8c1809d3b08c310aaebbc027c54a69c06c290dda86e2dd3901ff200c2c2314197711b716a412624911d7141dec4b4e0a77d447edec9b8804d6411b9b232c9128621a312244246dc6200d20cdeb4a5cf1929036fd4fdde378bc414548de948494f8acb244a425e28251845e10c408c09131e176232e21b4993626816a8126d4db54018b83bd419d7a8b6e2908024986eb0588bcd907780124c3212f108cde39ec25840ac48e76d1fe087507f5cf60e902247f44202720c07432e4f44098d50ac6cf50257174503d84a34b6ae49ca05b14dd356d53de874c6c67823651352265af1e4a0efd6642062e3ed45c62fbef258c0efd66aaf92c8a8b91be88c73f7642d1585ad7e9dcc15fb5af957cf527fad7c69c3258c4cf2afe4b36731b25f7bdc4410802042c4623d407f711c4725bfa103b3102109a2084697c960af0099f58daa44e4b10fb92e23439cfc5d83bcdbea77e5673fe02988197eda0e83b40c098710440900e83a8ccc7a8dbec69b543d82319f18cbc0075891a5199305249062365a7c08d922d4c8c16da9332da29206a3bd26d1046c0671fdc8d933c0d588582036444466a40f022c81237627087902150320519188e09119693b78ec6027c61b207b1926da7790223f1160ef507352046f77cae699b3caef5204d228d2080e6871164f642c94e5a48f540f6698e73a01ea90b140ff2049be8cc804388bfdd99ca9ca295cc016ba4207780df832450051422400cf44812afbe33c403c7a4264297dec80839f46c9cf21028ce61df81111b930107dd99b7b003000215665864c586e4232f7bb08483344a5f5300d627c698ac64a4210062e40912151b928c43fa42ca4a92b01bb4da5a321692ac25e8463b038137429aba8) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
theorem s1 : Impossible (fun _ => 0) (fun _ _ => true) [1, 174] 0x40000000000000000000000000000000000000000002800000000000000000000000000000000000000000110000000000000000000000000000400000000000009 :=
  branch 6 s1c7 (branch 9 s1c15 (branch 12 s1c27 (branch 15 s1c34 (branch 18 s1c41 (branch 21 s1c42 (branch 24 s1c43 (branch 27 s1c44 (leaf 147 3 (by decide) (by rfl)))))))))



set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c1 : Impossible (fun _ => 0) (fun _ _ => true) [12, 3, 2, 174] 0x4000000000000000000000000000000000000000100c60100000000000000000000000000000000004000140500004000000000000021420000040000100c6503f3 :=
  replay_sound (decode := readAt 0x13c69689fc07f59d9f7319f4e674e39606eb4856158505b053d422d3c6702272aa0ca5a08a126b3a668880c9e8c72f4d066a5101960448646486a538f9c94e19411584e5776c1d37654b50294611ba18b46e44e3e7252946192dc962d20098c83f9f58103e1c1785024e907a68bb1d3c73044cd7878e81a669c31cb5ebbbb28d26d4a824b4c9a22b2008e33115007188f0902208432769af7ab000064c000304c0662022b3acadbf5603cc169cc40013101dbaba03058f03b0ca55574d45411265998664d39684cfe84afe8122db615b96c515564e01d5d34651662d4978e9d78e2d0f7a2a5cce920c064518b409416ee7aa2a497054114553bf202272064ab2800635ad8b99c2540e4e4091950046190100476d38390045afe80620d690356423004003801082b7e510e11033781ca800898262b674e79fed32dbbbbd45c6e02035101041121031610c6233a2ce3a218c30aaf9f50990610628007c74842622725ea08000882218efd4967223d5dc7515467c8fe82262f7d95f627184198e986c82272004c0a877c3bf0ed1d315591448391511c978e454a520a5474a56254033c9a62927c05ae7f4de9b4564418d8020a982377dd9f8c4908aac2406310e60158444303bee498722a420f1c1ada20098b8e9c239264c0880010b3841b66af386808281d0cb5b777e293a38c3503459c200a088ea0772a8a88d6c6da872070d873446ea8bfaf00020c3fa1002375642b14513004048e02b25298ddad12a530041862e947441bf833064c94002d3cc92825298b62a020eab3991a0b02ce104b119c4ee3f08b129505890522608c4dccc6b4c014432a50afd1b02c4c510098cdce4400af269c6c9d26c8a27f2b48a94809ba6fc85b78ccc71c681874a0a0880a648b52c8a11b2300b229cad4c84090880383b30a45b25750bc939575a946318d88ba8508c8a20c5694a21922c8a254b089948d232290728818e15a96453989157540819b20893b6ac19d36321b699a6c1104411238142a59808b63484819d208c8a6592d6aa2a8db9d9234dad09f8d31a6366ad8ce9574011245106046a88c72906cb7310421513644406045ed04580668ca0d6a0271c80dfd5120c19110b8181662026082c25220fca64b273e2357a31c8282b02cc11dd904fe310a2aa0ac22801b2fab296700fea40cab29ec48b522645be5e87a5cc192e7a8bc318050884548d20811e7880c690896ba302c510e50887c5ad4b59d104366f4c8a80ae9ca03da2c3deb281a102284c491444860255dd455d12a53975564199164510c5093acb22c8a22eadcce16702c5299043d38ef27254e5b98a21e9c26db22dfa82aca22ca0880047231e310852f4e519e3943d0c458e3282ae8c15180196998a2ac9cae6d33565e90511f4cc06e4150446565ad04463943d0c57505465f00e57018335655911591644db6ce82b328834c93fae690e49c90babaab36884ae4a4a0102a4b1644fe0c82b52885c0166d100e587628e0a8c83056a5763b3ad2e998186db004de336880eaf08e5e79f56461676d00511841148358643529608dab6e60888309772cfd81a5cd4d822fac69aa6a6c41774ede52fb910631c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c2 : Impossible (fun _ => 0) (fun _ _ => true) [16, 3, 2, 174] 0x4000000000000000000000000000000000000001000c600100000000000000000000000000000004000001405000000400000000000814080000401000c605017d3 :=
  replay_sound (decode := readAt 0xad20d0511a5c0a5b0f8442869a78bb8148282b3156ed23316c502788208031a504ee829c05018d996f944f8510245df47e5147b10a3c23bc7b10b6d8508c25fabec68df822fba5d8883056280b5e80a028a2f25230c10a2b51e28c4123054028a5e04845fc76aaaeac14b0bb7027a6e0b3964a996d175e8c557ac1034c80e41929ca66c02bf25cb27f1065853bb80c8450dd4c262419c03e19185863155afc2f4528b3016404044131b2033d27b99425e2cc698c550214b3093027cbd0b9e854395d8fe2b69b72baaa337a13d907a8b37afd022d4127c93f43da1ccc905409115a2bda2ce8200622e16201392bfd7a209414aeb000852c74877e8e15c4074613fc44f9521ffe9b88a4a8499bf1225ceda08702a2a9904381242115c393b38424ce7e961372418028ac04b22cc05849974e060f8cc12906c397020019cc482f82d559859ed3344cff596726d473042155cd80abe327488050d2b828d17ea4024060b484a744026328a2b0cc695b2d141541f9fe44b882eac2116480bdf0839b24009ff1a066bf50231b102f859ac01038c735306c98815c16af60e6a52c20fa4c70098eb0b310aa2115b359060213c40e48054a39fc584c4fe4613720be11824c7282114d00a58a95893b2d0016dc157b59d760a9450a2e08e14e14252b782636101338b0d08bcd4f0a010008514c30508ba8c54225305294aeb0210407a9efb444296d45c5a59105ce1042ef0658d98d59960847351ec5058b768d628eae3013b0fa14785f17f0903fba12f8c0480b27d870a81276f854ede30bb08c608f8d54c0855e00d902628f8bbc5d9a45c012beeb847f6321379fb873f61e1bf42a410ac2436bbe92125ea4628b8a061a2e74bb1e9823eec45118b812101228fdaec20a3fc00c97c5b70009798aa631702784c0b4402ec10350636451d766c9b3aed4c2644fbf7e204ed48186baf528b780b824c6100ed54d53661fe632e8ed2063cc2000553ed6619fbb52d484a29a40b5316d01127b500699c480af4496040221a9580d88ca8f32409ee1423020131bbccde238510b082cd0194b62bc057ae570019082100606e8492069e40085110aa10) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c3 : Impossible (fun _ => 0) (fun _ _ => true) [20, 3, 2, 174] 0x4000000000000000000000000000000000000010000c6000100000000000000000000000000004000000014050000000040000000020140200014000c6005015bd3 :=
  replay_sound (decode := readAt 0x4c102787b4888fcc246b9f4fbdfbc2f8b96c4a4f69e1484fb88fcef04e247c2bd52c67e61c58f5e7b524ec91c71cb1b53a8c8187ba8cb1ea324752c800cdbf405394600629462b486e6c1896b52c00b32ca0f48c2a728152c8d480ad29d2d4eda73152cad45bb29e596121e14e012d613ce96c433fa94e5471db0c006141cb198461a59208f664103066968c44d8665a922b90348460068bbea21ed4b488ffdebf4bff874bf624ac7e1d4ad4b323fff448ae00a33a76d2f7c874cf3b480748008adbfd1a4586649dcc24ece5908efa99d2e4703a99d3f0b52310a14a58c9a9680e47000d760141c6396936493e6627f8510e65a0b137a930901a0b924da4430e5298266c17e4ffa9466019b03c8a72f792a4f7915996302b2bfa937981859727f1b9296cc438588b33149cfbe85740700f0980663271d292501b0278c61dbc920cd1d9f20cc658b526946866904c08b2c04a08b2338fea4950dd5998599972223c2796261e4b789269129e14d22722ce44a0dccb86716ea3897fe30cea5027b9232c5afed4aac9f366f01cb232c5a92a3ded06632ab2f2850cf894e5256467128b6157fba552cd33932cd4b02796392659725c78715812c8ca92e3967451fa224c2b54d84e59d19800e2065477c29c92c090809d463d70319c8048c4257ea4420dd2ac69433e59da692840125b70148496024960b5305d53021519201d5855390248195e390de02a4b1975147720e402b8fb82ed3907d8a29fe98ca02980b2c5faf5f22435f14f2fd457053045938e0364d454776711a8a91a8a86ac42a42cc103c5857c5ea2c44f28ffcd98a914e7513f48d0137e88f0ab108d900c15215600585691bf40392ef64304662e5ed2c57b197c5222c90c0b2f2b090c32f5391eea6c1044860883024598540336d226e2b2e1f352d210d599802880b929c6af81356133b9295a2cb8304378b92f8201844c426af1860b8c4a41d1dbc9a81307dcc1f0001529707d013598e31c86674718ad0666adc6064a963029db58670c91df01b892e02e378204cb6625cf4d604b9c32f09041c70d78dfd864a0e06a5b26bcb0d1a0583268072a3b677c0049d761321d4476ce91a3092f2cf19a608c7c9f346b92410acd22c0f824302c81deb7b6f6b30049b0ea5b03c890300603a17f581016328) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c4 : Impossible (fun _ => 0) (fun _ _ => true) [24, 3, 2, 174] 0x4000000000000000000000000000000000000100000c60000100000000000000000000000004000000000140500000000004000000801400900040c600050153bd3 :=
  replay_sound (decode := readAt 0x12d5690e7f8ac2d2b012c2332a2067d0a66e2f5b619f3e64d38842a98c71128a0b423dfd8a02ef135dd334e4e9e8361950739caaedd18a02f82b44544125f5faea3836045f26e6b30894d9aa22802b9f7833444610e476a33b1cce494ce30f0b8110661f08ee269d84ca9c41741003fc73ac4e0889889845219cc41c576a5b7415823891809e371220d22269aed813e64117fbaf5dcd0cd95b75214e4642600bccb1ac1d166389da3685ca713dc02e41718ea3604f65529b5da0df89419dfb634c908920b990484de820be25e1e025a913f896bbf1266d9950c3e74e8341e1afa40e1cf51a7c48520d30c3d29861e93a3e246747c4cc284c91044ab2260967e94c408500536294f29953bb1e05bd80051acab3bc49c1f71f4356c40e042580739b00a10e314a377a8f7242fa743b314a1000e5673f2880c88508caa07009562b0d92ce94432a5300792a71204f290d1482811cc2008c23a5086ed8a46252310a40c97b7da26ef13788ca80929ad8a10eca657453900000fb950ec0204499565500800e08d08660073768043c1cfd89c6edf5b2bec59541dded595b2699b2a532a8ea08e8444d6cf24a2532a466282ba503365651e24ddf03288120e78667712d775f3b2a889464a06ed7d400be8149efd19409376508212040a9d0a0f9ea52010fef7d9c8d77085d2b81e24e2880266c680e6a216dc43915c80ac810031508539f388eb27e5e14b1917e90800335a30fe24802c96b7e190717bc60440138902798b0ed396548410816629632fba0ca88529a7cd630ef69d9b684f940a27bf92d4fe2411e629408b525ef0105290033b636b7e56c79a8023d340191901819db5dd0ac9057d89c400e37447c400ccaeda4000c8c30f86608b5202024c64261747308056b5a08f6a800021da8330cc0388298234040edecad6276f2dba0bbc6b14084098fc2813c2f8ecc5195bea8d6afd5f3c40ddac3747e13a82c9ccfe4f7506073e633b42177e330d67e82ffbd655e1d3396f8a3747808a9fa8a46bc5e18d78ba3b669096aa165c6593fcf0e320055322ecf82c8f0637640070ab014547c2350f06bc449e01f01718caf6de276e23a0fe6b64a89792d280df05b69342a00430ae7f47e522402f7c8206805c65da600001749883649f2f791bd83658905408b805cfd01220ddd53187a92ac090cf81236a3047a11ceb12103b63bef8ac31b851849f0dddbbaad25078ca86db1268d087892248d8cfe5c7631126ede1913786f0f01183f5c2f43602abf46b9daf0c39b3594e7874846187d9a5aa002076bca34726ef8406553d12d4dd8046a7dd9557bbd7ced37660a154c66546520eb251d1ebb00553753a46cae30126139153c5256a0280809ee9da74091aa99adf05d92e8c09a920e6233000a9ce62a9d3b5342ee4258f8c0490235be32a1ef1db8abc89ea57b638a9c55ed8d69d453de9ef6b4609adf5582a43d45cf26e0b12d5a9ac1eb6c71dbb63777c41692061815c81259d952161a66710531d4a2c109301ef382736d69c55fa214d683fc93ed68edd9518416262006e20882303365521b9759597c3083ba10c908104920b292101101c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c5 : Impossible (fun _ => 0) (fun _ _ => true) [28, 3, 2, 174] 0x4000000000000000000000000000000000001000000c600000100000000000000000000004000000000001405000000000000400020015002000c6000050151b3d3 :=
  replay_sound (decode := readAt 0x5816b60dab2f0808a33455f1b96f89faacb93a6d15a344a46e5cca23b1e99e8b057bc4f7466bdfd3628c81325811a6408d3604273707240532529ec2b3dc28cb8abe32e60902727564091c6b6f3f12696d33606ed0011088be34fa9a4337183b899f016d89b667200fd29e93978f091c0919a2a10003f445e10806e461e7a771be8af24f8746732dea2669456d9982ac9e9cc901c4e8cc27b78aa0bf004de11b36c6e3988c27f5295fde11cda33073e8b6cc2734580fc70e6cc14f32c2c014ea0b8ec779c970d98aa4f7cc76cd7bfa2de3178546b87cc14ee22a8cc4d1511a2511c14160435a822ab8bafa25c9204256689567aa24fd485908041cd4515046897915005cfaee6454010c394dd9cb68ed1e32fe9ca86d0064dda338ece7f7c5f8b73617b340e0458da086fc59e386507e96eda01ca96992949cb8ac417459637088a282e2b165fdc5674cb1bbdb6189bb10dd89242c4280ca878b466802bee585404001ebea2049bb376eec0940e4a65485ce00832a1aca022f756440093766edd517704550dea28282490a20cb0aa046ad3cc61502527909678cbd8dba46a092cea26fd4544194dd848309a8932854898bc48468029d1be05f46415e868b10ebef08dca722012237195e411998629bb9089eae80a11a88b4b3222057a88aabda8e5d11604c01f98b0693dc819059998b6de30511a25d1a5ae8ea5f248deb03352b026eebda245199240943d010181604dd98f5b359d55a686d011d62c79845f8ec5960451fc6121b3d42c2c9ac716c5a73fae6a8b6c5558c72192e6c0b0264aaa7302220e49c12701813a50598123581408d41815955af44725cda3710c27c4590c440181a970cc01059324471fa7223634458123621ccac0e72030212f7350725659fdc6755c91cd7ab38b58590181328) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c6 : Impossible (fun _ => 0) (fun _ _ => true) [32, 3, 2, 174] 0x4000000000000000000000000000000000010000000c6000000100000000000000000004000000000000014050000000000000040810140008c64000050151393d3 :=
  replay_sound (decode := readAt 0x10d555436ae80aebce0c013be8462051204e15dda056800688f517ea16cd41874241ad71b55579119c0342164051803507821670174d6068cbe8940b204854a841a8830a93587c8a22ac81c885d0a4e19240832c27f00610804441881806ecd9107c2808290220dcd84309a0f08b0ca029b1861805362c8802f2637f5600ce206ed01c6f38b032dcc1955566d50db8b31a348f5d0ded4ba36a549aaae0d420888cfeb9a30a4335a30c29ef7d6004d68ce1cb99fd006ed5551aa5a1b61664ffbc338fef1352c03d504067b8944507954e1511180bfc8d038ce5ac88c2256f12bc93b246b422c00568e313917061c6f42238e2d124a5e2c95a0cd9d78639716d1c4bc2af1286e841deee0458f4373097e419556b5e72810639625072e6766e11c4a1b9b895871713ac8aa33ceec0bdcd00a858a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c7 : Impossible (fun _ => 0) (fun _ _ => true) [36, 3, 2, 174] 0x4000000000000000000000000000000000100000000c60000000100000000000000004000000000000000140500000000000000124001400c6004000501511b13d3 :=
  replay_sound (decode := readAt 0x8b2823bc18e8473165816402144ce329c8cc522cc4246805ea1b41618828801d63e5e87354c891ffa06b74e4258e45108435b8e9ce124d6e24a72c1096f02632a1b2355802ef8e48194e7e42911ce13317ec2e2760e073851cc49c269ea1b4049465aeff33b46b7bfe766d9d58fd1acec7220c021b173915c0d47e1200200f87e1eb09a5bd3d16f8404b55cdef24730809c269ea1b42399c8c8496746424664c35e1eeb7964c34092074ef0f19c4326381272040c24b7a331cdd543c78670c92332d6294850da8322a6edc8e7d751d986dcad3ef95a028350feecef3a31860db80842a2ad440dd8ab4854405da44558027af573e6a6ef6da801f5029f3a08eb3a959201f01d544b8baa3b3aa6c0ca821b499d4067a41801b27ec16959ac15a54736ba49080301201f2362db15c5d477e58fac9c0158600dabc058175216c65a8123472913dc65045e7c00462d6d143686c251e18ad00401024eef50fc042150054da60673d780a02a47af891519403e0674801156900f0c008c2371912e10020e751ef940909802330934a904c1e1db196a00c0488211d8d03e203c48498fe2d3db97d8a086c1ae87c2cc2a6efe00539034dda10a9ceec51412187455e99f687b10678ffe41a0021b16451f0594e4dda1b1f4510101940104788fe4f5ddb0027a60a1bd96f68233b68aec002f3f9c62c189c435b1ba83ff145154762893a8762a07340ddc4345386a008a26ed80bc41f1cd6c95c690917f3180008a300a3e117a4403062b454103512e044b2340d005077bf9d8c3b11f9fa121b376004a3e84a801a8a80022a84c8503424549d484f9b9197c5e0a8cc098e7c2f1b08e9d0dfd4dd9e087c50f43e6e4816451287bcbf0c2ca3379655bc9eed27e91200af2827aeedc5507e41aae4067ddda7a008d0a8ca947b7b449e00a33634ded230b2008c0067c8579016451a453dd16f2a5f365d2fe735f82587488b292042d2f0b2c0b3f180902245bfc2b097c96f7b053e4652b80c59ac4843c303e9c5816fbc36c6a8ad2f0b7c8153a7a2dfac5ee9e816298e5260610c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c8 : Impossible (fun _ => 0) (fun _ _ => true) [3, 2, 174] 0x4000000000000000000000000000000000000000000c6000000000000000000000000000000000000000014050000000000000000000140000004000000000003d3 :=
  branch 12 s2c1 (branch 16 s2c2 (branch 20 s2c3 (branch 24 s2c4 (branch 28 s2c5 (branch 32 s2c6 (branch 36 s2c7 (leaf 138 4 (by decide) (by rfl))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c9 : Impossible (fun _ => 0) (fun _ _ => true) [10, 9, 2, 174] 0x4000000000000000000000000000000000000000060440c00000000000000000000000000000000000500040400140000000000000011440000040000007855697b :=
  replay_sound (decode := readAt 0xb431b4518920c7e8299df1c7472428c9e8c40bbf30a11256722fbb38be5f82888fe3a77869e8cc01d4c86e9eb0917a5d7b0630731949e4607386dd90f0ac398c013a10c8548f8c32814c90f9ed9a043b20845ab430140500117541b0d4878daa0024697a30125ea8c7404d808ddea5fba88000902dfac467bafa058a63916fbc3788ac40fb316e45bef0f310045bef0c04f5696e5e16f8000e62f0d3d02401ac5e1bc324611fec82a710d580d781ce5e03b539654e2b50aebc1c05cc264afa54ea04623d7015d224af55581d4c2aeb835f57d01992a6749a14c7ae14c7ae0593dab53d4df5ea71283af6bdc103ea0c7d4143dbf52c16c3ea006a54c5113ca0b26bb355bfe204907af8660ccf32488bd36e1cc95c7767057c4653f41429e6b1ae02b8c89ffbd039cf7fd039dadb7b92799229064d47a68654839e98bde1c9a84ca6872482b0bcbc75bb6c876373213cc7c96439c19fe7445f2694425b4ebccb3a429de2c082519254cb0e42ed455fe8843174a900324254482b402339da2c0a9d460063512f6673aa7e4141d7582366722622d129684c05222b489b5b877a88a9c36ed6de1c52c8727699c8216a3688124141c8721ea72eec15d518e4a0f409f5409215dbf581461eafa60940487a0281264dfa5101eb5dc74e9145101c80302a10cc5354cd55809613001174c8e7a698b2aa323080c21a6227651c73190ce9a40120a802362b33a10c60ac8c1072caa6c5cf5e863417c5414cd3205d3471a0af8990ce8b8a3bc629b3a2d05f14d97d4010827a6acc1507386a0083264c971a9c8b9d5d48194b787a2a70f4e48b0e476a18e4d1b6d3a648c49a199258aba802008c04b4294d2aab43d969ae4055ace6aaadc5ce96c2983320c0246003a5b485ce6af723779a2153982e702618c0192bd5943d2165b4401603d364e5460098a6002c3aa0e7386381920157c700d469464d44d9211dddb31660c662eb26b13c9d2307a749c91b2474ad8c9b629aac6ce18d93019c1a560632bd4146b04e48cd36505300101a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c10 : Impossible (fun _ => 0) (fun _ _ => true) [15, 9, 2, 174] 0x40000000000000000000000000000000000000008204408200000000000000000000000000000001001000404001001000000000000014000000400208318393c6b :=
  replay_sound (decode := readAt 0x63923f91865676e9fccedd33d7e6748f864eb9eb484613a105dd809ff00308210926bf805454004603e1066d52ff4a2f3abcecf5a620da1c46ab9fcfb00133e11fabfeb200091ebd9e901e90865854e28b833cf3fc8e211b9f260fc376b80b37896028bb0065c1641c3a91d0aa8708a491a0cb82898061c0007591946524c11bbd1bed9233cc67c92eb7847c5b2e22378524955cca8979cffdfb63005c4de7077c0ff7c01c3c3784618fb23b046e249137a73de85f6fbdfb6f090088451b5ca7a603c21102005db12fba4305ba4330717db00a28e13692086f4690dc17e10da2cead78732d46766c6f644a9b1bd210a4d2157e477bb6c6ddb63600e51c40857aa3147101133098d267e095c14e0823c99cc2a1c70d220b5ede7ef782a49636067634600013f10cf9451dc09d257db05776e05bc24080283fd48080ee101dd8d8400fce40ee431a108bd4200ee02408ceee165a3333e69bf3ddffa1cca4f24fe2bbf1e61ccea4142d095a1873a4628ad58425846a6b949ce934e08894539945c39ff0f7b3a9056a7350628eb8670cbdcd0b9362ee62fe5f59356d953a9cbe98b5f479c9a50c501a6ff12b6d1486d0d83137c5ea8733839b7aa889bc83881af102f149f104632a73b7541c4b5a3845d20222239233d8168d1273d8e4600850083921043965889c850a0cb9431c2013002b0632015596288100005221200a5242286054010085f02b292a48898f0a48431c20022ff24705f021b0134d10a3db542f1353b428545f031540c7af95d6bc2808658cd6620d18cc6386386a0ca0a2f40c1003ccd0965615650cbaca60430020aac60233bbd6268054cdc470cad08fa22f8c465626858e94936f119cec23d4d86a05f0f3297883de82bfef530e651ac210b33e18f8ebc75e3af3040e445e06a83cc79d1bf8c79b3a0bf1e6a45b0846003de8c1c658e5881189a2b8c4e5b6b8ce8038421026fa667493bce90a619e30e10c5a81a7d1c2e6516d88bd488656650193a11df4ebd4c41a7cc62c528d459a40c1ccd5285a8228102de16f10c01a) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c11 : Impossible (fun _ => 0) (fun _ _ => true) [25, 9, 2, 174] 0x40000000000000000000000000000000000002000204408000800000000000000000000000100000001000404001000000010000000014008000c110a002833a5eb :=
  replay_sound (decode := readAt 0x1af543960c83222823414c461bce14c09fca90cfb37f90bb958bf54108d1738baa12bc7535fa19d2106444416801e82d11608d865056948e6468986a0306505175e1d7ac4a4909c12fbd8891cc6a06dd06a0d0a809225d418851a1b037caf282262c662218a0888220fd6121559ba8208f18aa50028004bda01b2b0c8af11aa20a46be2828092c60a8d2219497b69fa108330432ebc4186484849905504c0f5e01ebc0901e5047884144119e016a1abb621b436863eb53855e900d9c1542ebf8bd04656a70a9c93531f4bae517c0f944bc3b123b5067778b08837e3e80fdf1ec5098b5e1d8961004d7b77d880ac1c96d3f96fd61277751f41b84960a92732a65d7c14f941fb6a7cb536d5e97c4b1b6bf2a8708d0e0a11da0f8b194b8e2135eed9bbb5348c5d968284b017d631564466575719b310d8d2d6733398e82b5032b32aacf95f645235f1414afefdf45637764555a232ce3a757a2ed89e0065d897a428740db4e3be5546c51a1ee0b98cd26963c91fcaf4b2ba761312908222de1d39ed84017fc07e7175c092ebe8ac7c3f2c40cf600bed4ce13358891d1c400e4144da429b0aa803d6a1a582ee719b22123256e9aa34227fcd423867f968d82e8aaaad43490323a8eaae8d5cad1d7b9001900353256a1a3d56690560828495600f0444556f14b28501b0fb506546085e3328428a50e5ac1cf19ac3af574a4c429eab1a1d90341533ea23a302231cbed411019d0452716220b44abda4e2086e769bc62ba61cceaf4a586bd5b674f0e604c0550e686ae93a0282b29a9217d8d62307a88867ded29b1ac65dc9a567a15702511237de1a6fcd324ebc482801b5100fde3d57b28f435e2540b95682947e559b27cf62c18b6225b430a25b6c1b290032d3340fb430f4062695674a07e75276bd0a1d90625bbb188ca510c4d05280506001748c1c9488a8344be9ebca0e6d49d276fb01610f37fee43d614f8e89f324e198af4605ff7a303241ddea484f5661c800bf0e4014bb1bf5983231f1b4a4e7033ebd026de72081946d447f9d9b0f4199abd0f4e18f51bb9eb5f711fb43574a98c7a9ea40ce3a660e4008257411f735cd22875064195748ff419018dcc71c322331128c8295d10c) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c12 : Impossible (fun _ => 0) (fun _ _ => true) [30, 9, 2, 174] 0x4000000000000000000000000000000000004000020440800004000000000000000000004000000000100040400100000000004004005400120440900040e11f46b :=
  replay_sound (decode := readAt 0xec319798a755b354d8742a966af233d1481bf6ecdce579b77fdbb37668606af314bc45fbb793286a729283f0356da93170a5fa72e336748bb1899d8770364e8765681b4298bcf036c8e30005366cd0b02dee878d46fd0b4281be415e85574ad7240877c294402250036335078106e4c66f0cf4c208af30ef85e0441504119e295d146e68d4284464ab8cc5844c502798a0cf0a0cb9ab8f19bcb48ce80ce81a51b80ccab122eaec0aff256582d1d5345631668809a90280b4e4c3535d1678c526681f6768d13bd93b59210da11abc41d2d8532b3e84cc7d3f78fb203aaeb7a3eb7b20fa0ea0a017db667768f421a0b1ea0a768005547074056359d5b60eb1264cdb18b649d3c266571c7a6d70021edceb7ab8d89d0d95c63ee9a00a19b0a7bedd5eb8cc193636568654d908102b58520e03356353b8d5cc3e11cb67065630193251d4751d5055a37cb5194b76d9e81900c513b833c0f862f8331496f445d9091df8b2ac628190641100e5b3ad9cad2b4c92b68d304b51b19853e8c9f26d903b82be067506569189d044258d5c2f1426fe2b3a104dc62829dfaaeb1a08b1b01f52758d9528ca1b819949045df8529445bd0b19e332e55be301f6cade14997540cfc63211f7d65ed0798639a96a5dd6f404e5d94b7921d11fb66af93e13a6e04e2d57d064268684d41cd21cd59f688823187cc97b46324e577c08a064ebf40eff6fc7755d990538d90a768f8ee83264b7b32b1a760b41646f409e23f0a62889b053a3ac4ccc10badea92a8903dcc85f7c5f67013d63865e4d9a17bda1506ea28026233fa42841a26cc558c41f8325240043fba6ed316d0be1c7a80fe9d4288251fa1781a857f441063883429c168426b1e8c7283031c414d56f064167061d6ce70a359bdc1a9813d6e06097923f538d918ef139e7ac2dd9337c3a1a9fbf57f56d74f548d055873da5f872f364dcbb13200d1f457969277d745d93503d9c0502e016a1eecd8034769792e4a126b139be2e51f436ed4da6888144fc56c80c4d02ed2e6c968d967cdc7ad371774264234408645d206795f715c32704567306f1c76dad31307bdcf640b5522fb426c9dbddd9dbdc5faacebbbd036fea9cb14b2c3213315053156946b4cb0cbcbba20c15bc033a1116caf200d8cd055a19f122bafd719d575426655d15684fe54766906d7641ee4c8c4352d0721dd98e19444525e3287082a6d01926508574031a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c13 : Impossible (fun _ => 0) (fun _ _ => true) [35, 9, 2, 174] 0x400000000000000000000000000000000008000002044080000020000000000000000100000000000010004040010000000000003000140811024200080ca53a46b :=
  replay_sound (decode := readAt 0x431b4a321f62b54d00967b900fae067a04bd3eb418e7d2440a00916802455557da1ad13d855ddc5c0cad4e1581790b6439ddc8ddc258be3bb2ab09e9d2b9e8202da083f16dc802bce8044a0709cd8a37a613430ade9d65e01bc412621705082200512c4a08a9231f7809633b9b7740ac4097b2100a9ea55a0bf8a430eaa861c22f579680919406e00c25695a3ead98d038e8bc420440a00a1053246158ace65097fca13ffd7bc55aee948bf866108fd7eeb4a5be2f1e03995adefaa776ab49cbc39e8ab090444a142569f32ac828622746db2518e44a8b6c9db47b92021b4ad88e2a512b4f9274ab66b1976d28570ca8a74d9cbe8532fb9a16029c049d82c82ea3ba72fa54a30e9456ca3589471001438ca0c6bca7a6ca7a700aeec84e760865a0cd1e5e74793d4833e08bb278d21951591bc51a8bda08c9184ab6461001159628c0e6a59ba3d32c218d6414004560e6c284ede35ecc05e251464d3213af5a3e3e9b485580b6ef0a142317cb38ddf35e9b44b2340a02dfc0ca9e8ab40f98b2749daf49d5055a1301628a78c99409668a996622d0c9a2558a68351466ad91a43299a0c5c657905097d72405088dec2b9a64cf2abc374001d025e32821a1843be950e6e2507619ac011ba6d0dea41978940326b99f1c012358005848c1df80e6cc94ffa131e734a0aa073d7c33517f7a3ccc40fad4506498015470a88a3586128a7b4ad567bebc0736f515a43128221a8233e9421cd15a48ad4000d5755d58079f0e622b185796a85b8184aa0a1a801c56831d09cd256dca75f47677dbf24ad2f79400c28adbd7e793271c008256a92d2a2587264e9e01fc85a2c3bbba1a2b5510440586198da088090ac274f6032ea8c4a54f004ca017f400262c7980a2f05ff9a2f7034055732c6d01b1e068064af20153d1129a580d58c264026522a80940ede78e525542082001d000519b97aaa99fd3d18f831cbd55545ed00f014248897be20811fa74515ac80678a33439bfc06bfbfaf1920b7adf9003dbfecdee348335a4006608a7bc017b831ce20221b84b8d43243be93e20b77c4a18d21033446bdb36157a1ced9f8f706732cd6e8888fedd06611130abd20399c0b77b4820b80dc4de407338c939463bafa3a72083820185a4467202da5859bdc398402a83076f3ad20e7db628c60f9ea4b6f2d451d1a070ce712571b87f800f8c3fd9f0d770865447913086520e999d11f991d4a005503cc7c28fc0030d0119c60be13d1069ebc727a603a6c83a0d7345a17a15b42b5050815cde903dd31cd8077d3a0e5903e028147fa65efe330a8f4032810555897d05b47ccaff31d26569b2e00b4037a0002a4bc50f42f4a736b34521331cdb92669430d27ba69418d30b18f18ded01201da2f4cbeaa98a91488997d5d18386ad2884d5569a5b656acd22201d300806656801aa94222d0c31eb41a8da5213a0b865fbdff6b154041877d6d0bd2b0cdd5980e6d11200a0aa08d1641cd3454f69552b43522952843981106a08805ea0ba0c92888881f3fb300ad6811228064015663682230af31e8da5032aac0ef5a158aa02444a184aa3f1c7adcb9b9a83ab0020c80210227002b6c912028e00b92b6da599332cc02f34503097ab52b43544ba414fe5d680774bd44448e2f70673275c112284a84451121559beda424b430a221ed4634002b807ce066aab1a78e869dd5542604) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c14 : Impossible (fun _ => 0) (fun _ _ => true) [40, 9, 2, 174] 0x4000000000000000000000000000000001000000020440800000010000000000000400000000000000100040400100000000100080043444088040010184a79a46b :=
  replay_sound (decode := readAt 0x565e71994aece242f6194b6c3fe642833a6911cc5a55082db909313c6100b30fd1b4c64046989f7e45f32d8c16594c53dd5b2ee0b82959c05cb2049f7ca18f5e65bc9c81fc481fe610220022039a03723acb332ffdc8be15d0600220483af0798fbe08c850c81481d20640030f0cc2b0cff33c7fcc7ae1cb1248c38bc158996847318445de78dfd9301067bd0bbd7356a08906574a9e62286122fc2f5632441488fab3f646b3aadc7affe8320cec30817e0c8331975f7b37b38a4ae8ee8693d58450cde729dd0a7ead5d21dd016e17e820a691c40539d4c90574cf9e51106422866446481118a994847214329c2e408cfc29ec0d32d1ee3044149032004291c689f3c2df1a321bca5284218ea3a94a5081219713f8cc60ae6df6eaad8377b056cf34cf205dceb9fc573c8732c81bc68867f8ac6196589e088338ad28b4c535411055fdf04618b44d83211227df04467fa68c62c4a312208832628c32483779e61d19053778539e5750b650cf2bab9b0955b9a3072e682ad67024ace96c5fe3d7285554c641a623a8eb12c4b24a5c60a25b55f5898906faa4088330ec65d50982a31c6298a321bf61aeaeada28e8c0cb00a8c3685eac1939056263867eaab925676770146f8eac6b92eec912b3e021df9a8d634e20bd94bec35d76180b20d5044bd3885d411f04e56731aa68b3b7680b78485465a8ef09a2e6d6301640aaa089a2989f3c193891204ee74e1f31f7e63a8d63725d17443b8b3e59727fd8abdfd1861bb7d098ab8cc4f0e731776fa2ec73265972409734c9327e5ba0eab325d8ec89c16c8131519024195542386f5720ce13faab977bbfeb9b09bf9a6b9e0b8ac8c561480c82a02f230943082a324502a32f338ac72cb15448004b20b38a9b0d651cc0aaf32ea9569ddea8aab1b9265294ac2f2b19291120331eba0a8e84a0f9e4fbf3c8d3118cd8dfab9279186906f57d0334440a1a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c15 : Impossible (fun _ => 0) (fun _ _ => true) [45, 9, 2, 174] 0x4000000000000000000000000000000020000000020440800000000800000000100000000000000000100040400100000800000000811520000840203084a15a46b :=
  replay_sound (decode := readAt 0xf7312b5fa9ed3000da7f0f94773451e69b338d0f29b344e21ed79c6179465e420a9aa06910fc5f8b794e19657532819687a98cb7c49d6865205d5f1058357ff1175a19e7de686dce630ad33886f4fa9bc92e193c632bc92f4181e2c653cf9de2de6e5a1a05c5d195b96a61205c2f540908e30078c3065a16d94214025e01399630ebcbe2ce19742b4d9024220c2969cf7b502fded62306fd39b1024e5361a9827c8110081f29e5684090d76187a6c91451434b2b4044d01f1b3f0fb213421afda373875389e6e4111e71022f00dc97ad71107bb6e01e8f3537b6de25006049da10b406b8461824f19660af25e82230bd44446efbd1f1045cdfe3a683194ce339f6b11050138e498ba79f6e5ea38017968669a544a4e12cb505670065a321296d3742c08af2d0cb44910dd39a42001260055e341578db2534bc8d5eb43af4359819027d82d4e2d2e01a81e27a50ec46c4b0a71365f1456f2a44491a328abbb4418cafe7197a9805e25a7dc35a1632d7a16f2979522d21dd0c427b21bc0ee52dfa2c28886eecc3a06c3ba0464e2b1cb58a4273000886a62da8e9ab14d30a947b0a2d00b8008c5a93c01cb99c93c632919c27f74010518ba4368666d0550e5acfe9cb58c677069b80a6857ebc84c0503f16942195390b019566ea6eda1e36340c0f3e2373163dcc32bc65042cb05bda2821e055ad0708a5e601e9a648078f013cf96b1740047649c9734154f565724ac8669993da49ee69794794a175bf063a7b793dcc28c00e640cc9c848ae02f2d43b0011686044a92728bdebaf2b159872cac5683ff4547d507e0c822558ae6f19b967da8d2cd57295ce5443498a53ba28c39c43487b118dda1f6aee87a50c5115c55e2afa27945ef146555b4ee65ccb18518dd4ca1a70f825b0f5a0ed0c35066c1488bf158234d7a33eb42ec0e5ef014c93e3f81aab1fd5f5c0d5e94060b3e8caadf5284154919465a1a46a8cae9f1f7d99d4eedbb7a9a5264c03d4d9aa1e8cde82bf2832302a309aa05001708f199278c6118f9e14700050bd14df8abe659820022139b6eb9bd4cb596b194a18222efb3f05193c664aca90ccea4b2a7a335988abde19c9f6d8d3ed0ce901291c110678214df6de1e0403ff2c6a7443f29115722203edcc3763c2864c4f68a37b615fd4c83880090fe1130f45bfc1adc00b848610824101e80324927200226a9c9d8d8c13ce6a32000b125d4c112f4618ca1d5ee6c00120201f34c93d352147a05908c314eaf0b215e4b5a5d4e13884310034f4c01bff430a11074db1563937e78f15805343a942bccfb004fe91050fcacee8f29439cc2f64e4a1d0305366719c520b05488008be817964228402267131cd81adef5308151815d06328d5976d843159c150540a04) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c16 : Impossible (fun _ => 0) (fun _ _ => true) [9, 2, 174] 0x4000000000000000000000000000000000000000020440800000000000000000000000000000000000100040400100000000000000001400000040000000811206b :=
  branch 10 s2c9 (branch 15 s2c10 (branch 25 s2c11 (branch 30 s2c12 (branch 35 s2c13 (branch 40 s2c14 (branch 45 s2c15 (leaf 129 5 (by decide) (by rfl))))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c17 : Impossible (fun _ => 0) (fun _ _ => true) [12, 2, 174] 0x400000000000000000000000000000000000000010044010000000000000000000000000000000000400004040000400000000000002142000004000010044103fb :=
  replay_sound (decode := readAt 0x6d5e9a0ce9246d5cc48d2aaeccb8e1de9b6a81acc2a550574042bd3005a550314d8820ddc8966d03a9508cd915e5558418d98ac6cc1007a47802a7dab876ae98320e0035a200c468d3e8321abd6280229b536f11b310b091a000af29b585e015d06409d03d3b0511b9c0cc3d0129480a555d10214bbda96864c02743d55476e000a901291e38a4c9112015e0452047cd554c96144a542b6630321a90200ae986ae0a225229748455601b8342baaa08a0b1d71889eca6092cdfb3eb138ca2ec1c58bd23522a8f7c52306710c27db74eec52965061e4c44119032707c799230ddc41235214bb890c0c83284c670e4446304415000c971dd9f705b97ed2b2cb87ce0b2c9f2747a66e1c7ca40cc8195cb65c31110f7817e8402046dab6657d4a424150ed4c80880c2708c0802041227c80022f0420842328008cfbb056a9d21cecad8813014d31039692514bfa72c394023845129405cef6933ce8cb510049e3004840445cfceec188618139b027d9f426d67ede31018ca7409f5caf4c92350187bc39b66e2101b31b58d86466862ffb47528533946a95072b9f9c2a1bb7a11872ddc27ed2d07cd9d6b0a610ea5410c107d6a5cd4c39423aa5733842ff91cdec0da9ca02c39bcc485a910e54191a02c399dcce90c9a7288220070e3604e09814109f4832a57041060263043c44f378a334a7281b0ebc06bc642333cf69946cba4676f4418e53f39d139bdbd686235be4a4dafc1011a8580ae3748c971bc4649030dfcc94141904403064478562bcbc6c129044319820335755d0b31b4a307a318a8a709a578111b44308d3140a94051325194f9af4e77672472a4272a426aa09013c75019054161102418e5844c51b551aea2ffc151c801ca8085d05c2054a4050121984082e76d7a0ced258fc97258150517fd7b20c72b93ab02764a7ca0c6d814b504067c526111a9419a96bddf6625b68fac09eac09886a22273021e91831cb3780ca0291846a5264d4b3a8c77ca28fcaaea0354ae0d2252d48860c834a10c8180022c4d8600f7613f0446d034c0441100c41ad836d8a5397f9edfcc42121fe666891ccfa3a718219063083a0cbe8cc8dca92e399837778e9f2509f38e8c44431431cc2b8b88eeccd4671d49666cb226710808632a31a3989288abce91369a94a53662019c5918654666849393f0c5af0cb51b857878e863c76a513464b7651259d637b2e0346c9ace9cb4b8567ba426ce755d7e119e18c72b1a5cd02e60c59c762d2e7c8aca363b52a42063484e54b7652452d1a110a517d4e9965d2d19fdd96520810b2f3e863d0e948858431887df034219d2668c745a4c8226b7d9629396f29b31123a5cd1ffbea72bfa74da2139291d52c80c6489010e9325a009224063d161d161d161055153821f01510e39211816244c74219815244e4566054e81610c4a144a104352c91d92245bd8958131c58850cc9c39e355d645915755d52d803eed4b2288321afac4608148b149ca22eb12a5aebe1a322ab1fa5396256e650d4dc2272fc533618e5846a5c2238c83040c70ad4b916c91c7d63fee91157cec21d2210c5599a0aed64917fa044154b6109d3a94e508420840118e10d1e16c91215d9316f7b0da669b4c645167f4a6197c4b24e5113100645a979a9c80c8344eb24e5104984c52461a5938153a05886009c8db3946da500c06b49109594a257360eb5a2af00c08213e1076b981d2a5b6e872201fcde22f842dac800391b4c896c9896291b4cfe6dade39fdae6f5935cdfd344217845d900023e292109823731b5d5b955180729ca38f45401b5ad13525cfb31816c384608cfb1ce45786748b2681a68cfa597736d37d86f2b1d49c16158e691a2dca5e08b098339528885fabec0c0c101c24833964805d9f220bb5876105407645bbc00e92302152922b08cfc20e74ca3c2e874c4c49033a4e877a1081872069f08fbb10358431aca80c18ded0cd0e22a50e61ced50d4cd48c244e592d597a8ae866c9a6c3de8a9228aa2ac0a2a0089214bd00917ac099a1033a7d431d4f57d6044d981567ad8214f60591b6e9b1d7ab296b9a52cd9422d5679509fa0989893cb6088269ca18e2d23658465148e244b97a4d990b2d68a9018f4019cf10fa66fc91115455810045d29491d81d6f5ad604c82a50e633ea6a7294f919159ca317e04d112a580008800d089d129c5e801ab2204225ec8c19b1871cdccc0444d20c7e6887226cdccd10046e962e9641b53529ca714bfec88444020c66d6f58cd3d01594f4d9396530d9a2b6ad594b5153124540db6c1bf44565b1d8adccbee244b083a7a2c94200330d625d4a08da2f022627a0897b4ab731861e61ca6008123f8b5a0e822007bd042d5b7339e9060ea5b224bac431fa41c84320bb58bddb206653959c8c72b218fc85103011025d49c4e965b6a923da16d3f530e9ca196a882373394407407f4e918724991f4d164c4061b319f74d2109f6611ad58223413ea0e8d89586d9c330413ea03722b2ab2a4d817468a8b21aa2ac0a0330244f91991981145d57f48564031c4e431889c86349652165505118543e5fd0bb98b85f123051ac451ab44416455755506505144d5054151019146193e4258c262cdd3da9b52155541516fb2211b358b725ce45057cc61ffce318d9a4ede0979a412e42e24142c7705914e4bc49650f798e8fc08151063158d127a186537ec68c92aa30b1b1a08642223858ad8608145dd9cfeebb1452f85c9483de84d5d802cc617ab306410720bf08e38200548844511b01450550851cd90630c3f08ebddd1764cc614ca78cf3e36d73f5ce4003c034a6026698a4a58a2b0d66fa0eab4b559871a473092c30867119920214f960b56a788cc62f67305f36489c3386b8305078e2ba288406c6271c37105f3761c10ed719dbb46e7907c3e2e8392f9e29ce032e69ce6aab0032628c79f064890475f20c51f1491f96f42b0c6388774513d4b18a2ee972fee8228b22340b296304e5b25272219ee571c90ecc9c1a79f716e6b9a84fc7f4e18d24af51cd32664d47875e9abe9b3278141f0de8646331dc7441977d943117d190560e5f55ae608bedfa9487b62443075ebeda3914a18836bcc1884dc3155cec499325388c4fc2668274cc1ff84447046ae87b322427f08884c2730587bb0f1d8955b225ad054062310563622cb2d6ac72c6233693044851c1662bac4c6574510f529c771d49dd10c9bc64149c68754a56d19862be26322bea43c26246db0c8982322732330babea52151b206228650e6932690f1b4c1a042c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c18 : Impossible (fun _ => 0) (fun _ _ => true) [4, 15, 2, 174] 0x40000000000000000000000000000000000000008014500200000000000000000000000000000001000004404400001000000000000036000000400200514881feb :=
  replay_sound (decode := readAt 0x8922f2b080386d001508010549191d7c2d376a460e66f431825225ad03e5ad6dc5266fba8680a31fe4980448b228818d6d829e4508bae3253d82b6d898abc3514632d990b7c8a36c62b6c4846218012942736c8ca38960a700b5c22c88050c59ea6e5184402b119a40c6373d33e30abcb19037fbb131ebb320af7fbaf3c63a11716c6a7b9239838a38066c8a16f17481104a54646846113863845a5d225d927bd206051a4243706af0bef7820620d235769d46970228bc81291795bd883f46911a65a07ca5e037b20418806963716200390c6bde9031ff44051784069735ef0c3a05c55e52f9240d19fc9240c928cb9b037bd19c716297f4f3831f51e580718dca30151297bd584013da7b58c796596d98300611126137fc3149c5a9c41c4112b1f58f90726338f3f111bac39024b5e081931c85f040c418c30125ac6bc014162ef500780e85de328470ed788092063e8062f8809516048035e71f47d79435024bfe00c55899b06bd6260c4b3809180978800786e4010246207c7c048020083302034f5fd00232f5468ca43cae7337f07dd65ff7c260fc2ae70fbbc9c3eed0ad5cc5e045e4c51002bede5ac571935f69a450de11733690f40625eae7063913d4c65d62b8cc10065486520c217519110c421c977c60e42f99d733c5808c5df1839a3528e44998ba8b58ffc9ed238ca346208189bc2d4642467f305f8c30830052384717c75c0cb1fd68af2db09d996b6f6f16322650d7a5027809e0061c5d8a520e332b182799d097d9a40c7c75ed6c898a5e07480c0af00f02ff0180e2c07858f30ce77318918bb4e8da30baa1c44c32c61c007cd414f9acc20a5f199cb8d08e54c17f20fc274a67e61816e0b78742046a251d03e08c52e017263a4ca776388728301fbc1e1dfc5419c9e5d14b88345bafb32f0257d88e90df93234d6c9ffc14e7ff756f1392151d52088a3db244d31180fdb992100208b9626f27502e4872b4b520626381201d78893c158ca00dc20b18b52145297ea59232de3b0d7189be8d004deb8ccd833ccde03c019eaeb0085192019da348102ae12524825c67e0080bf1d7a0b125610e475e06d5a4c700276499cc20ce2830ebc6008984818d3ee024c99a66b1bb28872c221aab0bc4357c610561085de7af027d0049f54b254274b5184588df32ce8ed0b139566a8026750f9d2008718bc0be8b710d5100434050d51228e66b3200f35648e5ae114e39aabac439d9c41093c0facedda708b0c755a3cce93263af6c421f4670515d738d6b9ac210fb3a8ebf010ab8bb56884eafbfc93a71f0863809d45fe3ebb9f693d666a1bcd55f565a6659039f561596118c181debca491c999239324c9aaa2d46b3a82c2ef54018d337a52cdb1bd469eded944328) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c19 : Impossible (fun _ => 0) (fun _ _ => true) [8, 15, 2, 174] 0x400000000000000000000000000000000000000081044102000000000000000000000000000000010004004040040010000000000000948000004002041914c5a7b :=
  replay_sound (decode := readAt 0xd3b8c4a27426e611ca72802500a11c80c2354e20051015b24e520e38429a8e17784380fc24b612e3120e989425ef84b282afa8c50818fcd92305481006e728eb18bfd7d842a49481f274a91415108234e52165d8e90c656801c72f400e59ca4907013d758c969422c50c968466e429ae420aaca40851236b7908430450c0e9ca30c0bfd2a5b803801ca689a272c502a214b4ca2e91de244a8b7952af48c63feae82109c43d3f1c4e8a3275491949d19549e025912a6ff298fc38f2746f168ce3b526e5c15138093e465d0487b74bc5e9094220093b054d48e12166210851133e1319bd84b06b80124733a711e6c5df1e8b3e6d21452381ce108b24480460a9613d840947690c2e8c04a837aa90b205ca00b3588b3e08ba04bbac4ede47aa44faa5afaadee21c5b0889cf4ad8b6cc74f7aee23042224600892b54df8603e534ad8b7e6c069625d7f25fe91a00d20a7de5dfc44e04495a047233725ab2bb965d8090129c96a93722cc6bc48901a6e44ed256e732ee95802c9044fc56a7b097590310bac2486024e12a585a0de47a028c0eb853842935291c885a0c5147280338dcd39cc0bff140c3d4a70c3c2a944da96e1180f8dcc0afc60aa49445a3674623c1346f57c500f842eecadf1575d9a9885e2fd54d442e80a922ca4b6d78084e5a8) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c20 : Impossible (fun _ => 0) (fun _ _ => true) [16, 15, 2, 174] 0x40000000000000000000000000000000000000018004400300000000000000000000000000000005000000404000001400000000000814080000401e005501a5bfb :=
  replay_sound (decode := readAt 0x61120e9b2550eb2f0b0881e090300418157887d4150efb73ec1b37e29aa8ec4773b1a3151890378e3eb294f3ea0a82a50974f688a2a310471e8040c04c2a1004f23ad84296b4768ca496279b4969aac688914800abc26c3ff8b6f6d2214b4c328cecfa757d5ec40ef18f701f1601f3c620640f68543903ecf4091a151839da91872342bb0c04bb3854b521d9897c648654e628f4655361746bc628f69dd3bd8622d7601468f547839d76ccc0b47f0568eed0fbfd16d23ff8b68ced2d0ebbdbe5d7c471ff8681e02871fea2d91d0e41d788675408019ef861468daa77680f5a38815e47433ccea810184dadb6b4c44de28bc93c900cac6e17c151e20692f518182a6a28feaf102253314a5231045ea77b300d29022f3a706f416307d14a508183bda50851001062c3928019f519f50965a8c76ff840918a1035d91eaa4344d0de2e082b0e5ed8b7f0d9ffb0d9364a908fa07b42010909fd2307099dbb6d3ee033a0c700ed243a4308749154f01292206d0e4a10a18f9410da31023c2536238f1838430c1cfe25094e8840eb8844a6717d1673e896c89fc391838430da2f52008b4fa74a0b18b1893a9d23ef0a21eb35498f98ac470ab8c21a9af0ac33546016586263ca266851001191f5d8b3636e1e0376e65ab701217f9d0541e32801ea0bf133c6b5adeb360e75265167b280a335b81798aeb1242636f094ee8b475ea7449b468170e6e9ba493eaf7847c5b7b5401e2018ef040c731f983b6fa780519adedb675e14442a8) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c21 : Impossible (fun _ => 0) (fun _ _ => true) [20, 15, 2, 174] 0x40000000000000000000000000000000000000108004400210000000000000000000000000000401000000404000001004000000002014020001484244113091f7b :=
  replay_sound (decode := readAt 0x2b6d14441872ec118109a38eda9c66669f260d54d6521d7e01798661596f1cba40db383016910a3d563eddcacab183043b373594cd1b65952d2163a157f48964f98546586521c7daa66993087e68c1cd13352df0a108bfc69e40d4918a5334a5e668c1093a66a2be17e12063bf22f83b4884244ba297da5da9606f0bbd6e7b0ce02fd2f30505f8cbe68b754c2149c161548211c78ca4ec32c2a8a9c068c06912f88e3cc1949304c4962cf8b01421223da47c5910abde2c213052d8c1134c16963d45405024c8f7c2dbc7a611110d290a48b369565256496729204f00fa934890e42ae11d4dc6e61093bced4ddbb3462334d38b9c3332bc24a5aeaa2b6efea77534b52d216085dea1f177a0b18ca19d3e6208f9725c9cc4cde0f923bdd28def6a58c4382ccc3a6944859c9319933bdcc56192d584ea283263267c94232cb08fb056553e1b47ea50f631cc7fb06ddcc4e228027a51e842f69024aeb086157968ff0d68e711a778270426089a778918b72b169f30ab92e4f53e084b463e52a0354b4859830c3352416b188ae5ae9138f979411794b5e8f2d2242c7afc29ca375314b83ac8ac28ea9a5eaca5e36828d4d3c33c147870b16e418123e8ddcec0ef8372234e870d3e9062ce2d0afb320210891323d6a4219c7fb9ee7e162645f9d6a53aa54b61520691cb3aa2be1691a95c7248bff0c2f4691c5692ce32153a053935854ca00) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c22 : Impossible (fun _ => 0) (fun _ _ => true) [24, 15, 2, 174] 0x40000000000000000000000000000000000001008004400201000000000000000000000000040001000000404000001000040000008014009008444600310193b7b :=
  replay_sound (decode := readAt 0x14e7b4904c7787168b017c1b4584351a75db636edb1a7273674a28238859f94506bd29cecd33f28bb3f7634f1844a6a9ffe8d3c43939c738e6956241c500ab6ded4b699fac775c6dc16e909a2bda443a37720b8d2b8c610e112191dfed902141a869c84802358d5b602f7a06701fa67c428f840678479c23c39c90017118d1a559040ffc01f9c8850128b3dd699d288c14ea121becd99b38e2251d1677bb0e790a08bcf4e417407905c45fa0d418a2899180953631451c501337282daaf78d6240cf0f3d56bb7ff9d56bb424c7263c41cda11be132795b48fd519e1de201001de423c689d9c4a0c09bc4a3f78807c15833c67062bc4a13b79db27d5a424254e873e10153a508fae0893c822c988f93a780cb649823694228ec951469471ed2d23b25c1216727ee5ed8af14966e2aecdf92d0ad1da14ad1523bff0f615a3a0b416e0f596a5cb48c35a07b83c4dfc3424009cc600b80001a8ce50e8e484e6e1fcf522173da5746c73e090b328024e7aced1a249d1c9027f01e1f554d89e64ff093ef0c01ffbb30063cfcea307b262336033b469c333b66de19ead77391de2df38fd1a4259ea4e9fdb636db219d04631c7c06efa96480248c066a9235d77f74ced21d9d3a04914adc18a03e24f7a74ac29f54ef481770454feab8240d1cc8212dfd5e27002117cae8a00210781aa7d00ecc8ff643622ef7588500d6fe34845de17fb38a13ed96deb98d21082097b06232338a0ab9b5a005c02201d232aff69224d766f0c2f3c767c1d231d84c7cf0eb223bf5346634a08e9766309e2c3104b4469d961c944d73871e21470090030853cb924a4340ee0156e8dc15c094deb5a00c113251058e9182282e112c6010201ddb1282056500724348025f0bf81a08d698e3c258463bbf4a3ff39bdcd4820e2251944e044e9104803a6c48416400def5248c551b4eb8224d3a411ea883ac49e80e728080a6d2b0a2283a03d039ce127f400894c21deafc1f44636ad2033f70dd59d6e9394a5608865c4397be104fee9705158850dceb82e0e0017274688a38401c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c23 : Impossible (fun _ => 0) (fun _ _ => true) [36, 15, 2, 174] 0x4000000000000000000000000000000000100000800440020000100000000000000004000000000100000040400000100000000124001c0046406002101111b1b7b :=
  replay_sound (decode := readAt 0x831c85486e98c3682cc72329c30b31087dfe184d1344f86f059f80a3f8c26abf88d1061445df8451a334ac68a41d4b384b0c68e485ba7a5530b5196b1e892248a366c608f5a75c18e0eceace892ced1af68c967127458927272209236fdf0e9d9d16fed2f0c89a359d8e44205d0248d11947696f8e6f0de1813e2f198bbe2de80496a049adde1c2ba01348cd6e2c8126b76ab8c9c96ba259e399073f3e46d0511a21ed232bbb44f8db45b2776ec40e7f8742d4092d46d2d42d17a01241c27f4a440e46e4612c05ba45fe2cfc6b7167e1134590e4d6e92c39d76cedc1c42fffca754aee1f548a43147e1f8710e0cfeb09833fd1d77597766e97144f5ba6288ba00c447f86a363df0598a624b3882c8875a214d39f840fa8d8f54aa628fcd57d04177e1f86b2f54ded38639193a39a4b6744cef0e8d10849495295bcf13ad28ab3063dd762ef6f76187ae04a8eccad00439a8a0d029634a29188cea013f6bb8540115604fdb42af34a32a2b122a24ec048856c2a71f0054187ed0a8ca10b6a8ab3a0576945d96622c384dac522114adeb2455be232bcf22bd361ecf3aa8abe3a043aa91ce88bff150390a6d7b2485f714480a5f08f0401fe881b7c7b2858aef52bd87b3c10dd59b66961f39788a5774cb2eb37fc48176959ebd1d2295bc22820ab201dce535214492154a5632d2b20411e4969afdbb3481007a5e9496dff08402bf9429cf31d9233f0cf9f210a4312de9f171563e2f05ac4008459854e7762c803efc3aaea9e267073ec36eabf842006d1f41d1963d157f1f28a84a44da3004f9fbe18c3b43187317ed12c8581a04b00485b39f003e11463d72bbcfec9304f989f12d7c414ebcea727cfef1f117f8abe756842d13cf02f27fec1afc219f4e571bb30049de63018ded0813ac7a1175040f24eee0045dd5e19f67f8ab573f92117c5b847cafe8eca980b8f6034a981a068512c8d8f5157e78ab88ed24f8f5f39b45f9f3afcb8fe3361005c5940421c7a4686a8aa40e74b0548593bc55245946fbd2b8fc501355d7e2c2a03cabefcd56411c7b4aa0f802e34d6c981691496a47b64f892ec9306c9f11dc7b02b6a709a0ca460af0d28e51c53d472260a2cc5aea08b3f04292c8bf4883a328caf0e9c8127d23f25bc8d8252488a525945d317863a73a603c0ac8ac73101b9d344d48b37d01358a813bbd065534643a926ac5903745e8b08463e4c7525b9137a1be3980210c2a32893c59842049ebad6172b1c795308598176a3b7b6916fe8dce63de80f0c5bef0fbd20011ba1a297870a8df0dd40b1488a0c5f08a0c2a200169a2724d713e084296659da9179764c563e31f0a600e0a210040a21740442e004becd4838422df13ba41cbef0ac52d774c459097b6ad08006812fd9e263d230a885c596d4848c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c24 : Impossible (fun _ => 0) (fun _ _ => true) [15, 2, 174] 0x40000000000000000000000000000000000000008004400200000000000000000000000000000001000000404000001000000000000014000000400200110081a6b :=
  branch 4 s2c18 (branch 8 s2c19 (branch 16 s2c20 (branch 20 s2c21 (branch 24 s2c22 (branch 36 s2c23 (leaf 138 4 (by decide) (by rfl)))))))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c25 : Impossible (fun _ => 0) (fun _ _ => true) [18, 2, 174] 0x4000000000000000000000000000000000000004000440004000000000000000000000000000004000000040400000004000000000101404000044000440040d74b :=
  replay_sound (decode := readAt 0x2f0c0c84f071965014c780100501cd55555a36a0020042cb403aaaa00f0aca334d8ac2d88c0cdb3104b6499100594585600f4ea4da5554429a005d84a2c202aa3b7b5688992a5b24c88b5ab9f4a4148b75c5cfa8888d04d2b4b01034f00e6c982ebcb5c9016be9e2011ed7f906815501ab648e850980026b4d638ca8389e24838fbc42c6617288007358aaa00c2eb4b39a614c5ef6b2350c56a069e5941035576010058529694058611618a100502445619600050e439b742014480c4043bc5118130598a4d99cee7e460a94e13859cc0c0840b10460401b38391994460581083feac097dc48a5cd11f11051773b73277ff628b5b810725621612c3afa02a3fc98e4cfb31900579c236264e63977c10c9f069d7fd811de907044e20040429157806e5c919690e59f0f1770141c327522c112e993ac830b39ce6378c6192d3963155e61d2006ce4186b1b30779b3025d916005df9ad6fd4c48f98e4ac34064ba9f768780f518b3c297420ef3c7c74fb88124bdadd5a301a0177743d3841802e30c628802c84c4108c0165aad3140f42cc554c9080d5843257d32020680e58c8a41064123c418006c0324bfd9ae1c80638c64fa835d08b5b34b56309ee96b4540d1efc20fd3462044f5a72d27ba930d79109f90602242820db3227b95da28f529469b1c0a8ad24f716420ea4c59083bd9d4807226b227841d0c64831c7e10727bc81ef58a186a4f70838b228dd33ea93610686295a68a19a81caed0ede020632d98b210781a1812ed3480c61bfb438106a7a88a890202cd1a7c98f1986bdb833191a1985a8c42c3873c3ecad8d6150a81051639e310bb604107b61e8cd0b282b22cca68c40648b88534d3635941859306733e6b3045981c1590e5a565e4678bb6c6e671a0564a144841021a7f5463489b391b2e6228a176eca62b228b8a2898b0005f163bc05f1ffa19c0bf78d4b66b487bc60141979a094352978c33f10629a794f95d18c604b192945602bc67ca704a4499b20c1161111b676cde8870e64476ad228951ced227832501a6088284387585132423c3b4b14d2b4387177ba309e48b884e98c13a06992f01a204535006b0ed19b56f100681af287083f153efeac0d88625f2b5e10b95a4189075f5632565ae1b83e0f1e096f0410d038b636b78f14629de28a30691ace9de2ad32b9a9cbbbf05e31a41e61061440014515308fc6449036b86bc2ef8b040adac902b42f6f0bf09c8aa0b45608142520c104166041660564e581065060581ce5ed016604413a555810959d063fd37762caaa241c8b0212f0181095ed995ddb9a839a772314f22c8f4e2ff5e45c958c324a58840821c807c408390f4e417a8d78122bd38a0f6000f88520204127a749de0a264a414a1003a62d9dc0f0b335593d7c8803ca9803ce012d920c36dd012d4b6445616e837000aa6c8700fa802bcb30200f565aff040a42a03335e856c0f7ab2e00c3ab5d2d455f1ef515900bc6f45a12f4a002fdb97248639148fc82ef394e856b18fd814b409185650598d6db89158a0221fe0448aaf3c1ce2ea830ba300f01a101a0684128928a867de088520c3120e08f81498ec66208ff04ee08f08e0b644c021760c106391e0c6241e052c69efd1f670423c05e506676297881f40035e922605f8400be5b36cdfd7d9c238159d814220c106454408f0e43a3e144006f02593983097d3c39e1c32f6cd5d817df3a11059147813a51642216788a9610322c84045b8ccc91851a9642b2341309102c88c18cd9d164639648c406568b5ade27f9bc6f33a6298a235a341c4882498b5884b147e8fa21c25b3af7a0f7c4460f24d18724895df80c6ec4472b7c84442d801e0802ab7a0cfc337f3f41702828835b3af469066bd38428a1aad604204f55afed6f1237788c91019174e09ad18a804a74a08a207d298e07d2819067861ad20a41440215a8729b37f78159619afb30a90403b7012d3a6b13b4d2123f3ee62f01a74a5a567b04e9814cc5614b4001652180211804092b67200d3d780b4e0796cd7000e4f0a49ea62da97b080c1cb16acbecff5886e49cb24fea428a3e8b02ca033e5ecc6063a99270cfba11cbd4f1324c146de021903dd03a9ea5e622d22359748de968db6c0ffc8a0b4b58177b06cd600590067f46e2407f563206059d8b008bec1b04002bdc06040656414a50c651d860cca33ebc345b0f76555684c8905e14451294199ebb28a3b2900cc0158b0040c894ee1af01153a24da3003188250969f701e206f8600a0c770482a6db6b6f33a2888540649d86880bf177fa222cb087a2222b48082ad3b2aab0f4d530460b855e9daaaf619caa8420018ec33a5586224ad28289b0eed714891bf9921e80f061c07bf1a5b00c3a5e4062ef9e4cd86419329826d266334460526b58a26f63ae958806d8c33861f482ac6306af520223060216d208f814c982c53041054733be1c70e120b1c3b6328b8bbc89e122263824498153a109c2d02a3d119440556aaf81db9930ce511080155acb62915690f287ce9794004d5620145b61d7a74830381a46910c9d86101b248ba401b62a9a201a210c8d8002584e99f5554451144565b1563066ac) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c26 : Impossible (fun _ => 0) (fun _ _ => true) [21, 2, 174] 0x400000000000000000000000000000000000002000044000080000000000000000000000000010000000004040000000010000000000140000084001100020692cb :=
  replay_sound (decode := readAt 0x9418c02a7aca20635a45e9a99e084480510a2b210005554102446b2e42d07362b452d0ebdb7ee83508d98f4ed1850b40096cc6de835b56ae915c3dfdcf9a107bd51e02a52649b2414d8cc953442151167901e88501424104f0ccc24d1a330888992a88b5cc9697cd109dbc4a028275a6980961070f4afd37eb8db22a07c4589d61ec840555bdc8a81f58408a4d7ac9af50452743441856a42500e2ba1112042eb4c6b1a40e35a199c43462fa9291187855ec860baaa94e8c19286e8de9b4eca9eca9eccd3202d0993dcbb236ba332d578afa611b3cd9076d9bc118d3879f064e5740643801ab804d5deb01002c048064ee8a025b12099ea828d9b1562b15d1448ad201075264182c8b3452beafd5ac511452ad2cb34214d2ca2cb32827b8b254cd286ca82041c43059a00ded144f7083d00182c98b4cc195e19660832f626ac59d140cb89562859a28a36508d08a14d2941510da49515a66281c650e30c698b4534218608709ac08a34b3d4c166e15ad1426c220b332801403abf54d125d9ab48432041c21083900041c0164c7089867e10791c2c5c2b6d0ffac44fbf4a7385b66e0e3280d8b584380949af20549cc01426c9fa902e8b21eca074b52b66a4ab66f2da33dfeda2d2b4912ac8c7655b3d34ab66038d1a266ede8c6245748bb9407bccbe0e841e8b067042b38107526107a295b9785e1459cb4c18bd0a18b13dce5b6a0a8f96a8b13de950764d1c93e5c93e4cd99408399b49c2c90f38438650e3032ca8e107a3b1a1683716a62b70b470be8b947ab0740227c8a2cd8a362ea49603434734b5132cc0f5c097e0951c9df4420f41510e871fd292a249166829cb15a47626706666e497241643d9a851c9859fe641543402122901e88509808922c8ab48a1e98d1443fa42c729081e87a408f0893c22590bc964294c93cf24210d293f219a932a38a30cd8ae2e33c66d8ec568653121746918251a2ea5260ab74636812a06a201a909c911fce122485c5144513149da3096369145b301505414810c6bcd6c76cd08ed2a11cc5b418ca876d10caf21084996a1d19d134a634b6cf8cf781181b40d016fd4e5d19ebcc10f93844842328a02080def34d8dc30831556ba179e28628902890b0d2438a618aaac40cfde746d43bdd6f61a9ad359b2069c6cb8275a364f9d0ecd91f4d9b466cfca83f8540d225e156110f60a33f036654e66579513070ec8cdbaf0d59e465af1b1c9c3bbecc8d10d0eb98c7ef04f104af07f98ded9f8d8c290858c7291a5386e130148385be368e1f0dc26949036bc967f65479dda4eed24b3a447f602792814bfe607175d1953d39922656c48d8c5d5229c044ee93c349e20c33393315a40a7063e13234a9e5aa584c8d78ca1c483d0a8c57458a1ea4e118ae8b75358ddc89ee8c9da5741c427523d060c723709e13a579e9b3d8c26115a710dee51c0a91125348281053cf59589e7f6aa7fa45623398aaca6a535b5eec830879852eaca4f7284e968469628b87a62c56738e584915a18630c23e12c88847ca974c6a64199aee25027aca44fa34a3f555547a93526246bd41bd49b51cbabc4680d604346d568270cd334252680e491d555f644925498ea1083a84b2b4e2aa3a9e9e91a46f1e27b2105d345ac69335ac8549a42762c6bb309bfaac9bec31b0fbc7b0ca7dd6984cae25700bec04e3022c51425ef29661c3c3aba7872a3a9d288d112c3ea0487dc89d86d10357ee06b1689ebca130a15291afde41942914228ff9523c3bea5973222278832c7a609b6af09d33cace54728626291766509ebe228baadca14d6bf75fbbea3a85c04c6ca095531ab56129a3a98a9170353eed2c62a93f0c10b05dab3222c641ec21142a34d293134d4c11015832a390b18e50e176fbba38cbc03e1995c2daa53bb470af2ab28aa46b1423cb2930fca84fca2d9b9a8cc2aeabb56b85384396cd5d1a7c1bbafded9e8342ab98625564ffed6d145bbeab2afde255a4aed6617169a070e1eaca2107af186b3c645228d2b20b20fa50ad5f5217c390ba3b14ed606d9843140db56b19eac69316d5a0a88b8ae81b4343a8c3c2fee28d6c408c5e2cbca66bc10830b216982e4fd18784d642d7c2430c04d093143a6d3e08ce891e9131ccace12f876963f082bf41db99b0fbf58c88132b8848e66ed5a836c438f4e904ed70b88eae1a2e96bb284f7f3448f6d984609afc453481d45ae47f09801f959c80870f1ea732d7a0a3a8f63be1489a732d76334683db5b34a1946c3557d94073203925550901a22124234c03a6699358a8884b21a76839883a585f529982dbb10cd3188be198dac18b4468084244ed1db92324ec33b52554459565218c84a48ba2244c4d34425f68ce7f45d634a11dd44446369c7ac4450cd6a8106ca7985e78a263a222673a4196a4c446199c749f242ca2f8cb8edd45e0172b6595a00b9d2b144041073da98d4c5e1303794bca406a2d5539196a5119158d94534a2c2175a950f5e28c02e88d2d813ce1e6a68c358c47640dde2594cd0851d90ebf594e09e909afeb04d46a2eb52b2032840cfd9bd8253821db6118da2dfd1258dbb48122ccb13b748e6ce8e9fd9da59d8e6204a368edd81663d3aed602aa612b01031c4db462ea51e84a20ca7241067c81763d0988469089242563e288409230f75fa497d351016026ab97bc83828ea478f46dbb428e12231967ee368c3e2d96dc6d07beb38761d7fbd9b108d8ca0c0ba5914095368098a1a9ea4c60c11a8bd930c6174514513180ff646d449303b76c6e2a3c02eeec333f4c154b8906f622446649115fb84c742662b8f4c9a1ad4641f316907684989453baf0f422227cb0c0508d89f52d240e7691128a5ed043d30d1934340c8488ac5332b223c41c500f22beed4eda44c1d0665092e94eaf723e33284214b938631385a478cc810ced49be570768ead74a109406f1d5a110688fc2d4833d7662c50f3b5628228634832c029e233697f35bf0ac25fc89336f2c7aa47afb912c04248844e130fbbaffe5024210c8f63d204082102195d9ddae1730c5478411976da34851a4638a2cd75f54f6166497643fd3146a188f736423018e26ab0378b3e8d3aa096ed261c1da3d284c1944144a1024c087571a0f7b3380b42473207a8c74fa443887a7c380bc3c3459dd62ee02f0ce4a8a046b44986658595a0840b409a92539eab0db8cb08a3c3c6262f2d20621498c5d8bb5f640cf0e487dd65a9033c3d9a5a88e27b9852297d71a9283d6022061e208428ecc70f1eec62e20e7873c389bac42d5c288a0c02c) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c27 : Impossible (fun _ => 0) (fun _ _ => true) [24, 2, 174] 0x4000000000000000000000000000000000000100000440000100000000000000000000000004000000000040400000000004000000801400900040440001034bb4b :=
  replay_sound (decode := readAt 0x34e81d322039b3a6976ad89c1ca6c54dac242eb15c7306ad8887074859e929a03c1c9975fb62a76a0252457a51056f9211c407b2a0326dcf23a065b1992ae80d8c0ed4c90f54d832d8a41e80410abef4914cc9adc2b56914c2781038f8080850c01943de000d2e6301420d70563d0b0d5111207000d50ee4f3fdc9b2053b38650d4013cd87603ebbec1908c1f3419029db82977004203835946818b60a828d206551cab10190d50530ff6a649c62a100f346fe9bed5898ab146a670852e1ab638cb8a5cc910073b94847743d40fa0be6c08140cc0eccdc09c42e3636483ae9c466029118dbd05ea0100054082d8df4ac6539fa0b9345deb084e00aacb1959e90e023a0fd1465cc04099023a5d99053b323fd98fe6026518108767686a5210cc1942d5f6bda902a886b6cc408e613b0c496cd0830c76a6c46f68cdfa2ea0dec4127c02efeaa6d198042a2da9b0451fe0c90b1e7ace69066cff8460593347fc085533abcc75780e98e0644030595da9e9ed58220cc35577b519650421e1c800053a64457de7a798762f53b589712d43dfc4bed5422292d6d675180f60ac460d9774c9b079431018ef8e21f05945ac4127f6ae403592be9484cebf40a97401aed9084c828011b14805008027a05132008771240014cc297ca4093e49f87614e648a29b100219c108d0ca01824f8832c93eaf750394230e6f1bfc9a00849fff4a40219432002b0027b1190e51f60440bdf5880420214c45271d0671b8900810271ede20da50c90da127312fbe5d2cbbd9c0d57b88dfb55743d0f5f104440660cc11575cde6c927e859f9e70ebef7d4052002e1e947e700b87a56fb24f80a2cf06449a51f9b125d0dbc3b2eca310a1940e12c6d1893e94e0935a3032400737446a9e7af07746445039a5cc0003c01e649520100f93899005447b10c3c454c11cea00230a6873b05f3ff9c20a408c25ded21ba44002207d53e720a2140c80a024338c2fa4af40e1011064e48c5495d1a6dd1a5911844a409fda88028c738f080a31324032e21341029c11dd70828194864098e58c291c5bcfcb18c8ff206777c1186d67bf18e20431605880cb5aeef8c20af708b98a32d81802f5e98a220415325208beb2ea3fce1a65d284184182bad9cc19ebd8e942fc72ec9deb7a2ef8a204505c82ef05f8124ba10c32ffa2de28ab98524ba530b148707e946d503c9d2d3300a1981dfb0a67e009a580379c3c0216100051bf842ef8338c5c21bfb5b304ee823c09bdddda612432f860a7660bf0e79d3b6a01d58e04c6d188634a3a661915858194bfb4ab7e29476d18a665ed24fb5b9a8df8eb141611d3258252c00840ae87aaf748213f9dda9091f1c7fe21edc4ffeadf1e49f7c4409f9f9c7ff3ef535f1e244c4c8596507244710acf5f1223873f2b9b003be324ee9de25ff13fb9b4e4a0d541b9b0e4b0fd1cfac394bfd1047fe270a6c4feac75354db9b09cda5feb5b24837361cb9f286b2064af604874d94b4d7b17fad6a836b699fcbd38a0d5d737f6ebd5969127e25074cf3f385021ead881d5f56a6c9363d5a9a82dc53611c0c158cdc9b859aedc81cca622911c28438ad06530455a50da5acae20714d715d826575c58420679d310c9c62ecce9e9ede368a3f8563663982d60400520eb0419af521044e6d1106444a8c23928920abd7b4e7b4eaf4813802788368d2c3b5c2098820e3b5014f97377290157bf2dca4055eb046fdf60cb8ecd3deecc41137bb3a46130b48c23a61242c57bbed05046672080bb9b49097cb00ca0ccc089c2207005de1647871bfcaaef0f0a09c9d7caab411044a225df487102e696b66940239c40431505747fe2756ea062a1dafca770e68b0b693903aed88718aaef3a2e94808d2e37f955d7121036ee1034b5a110326419e0241ad729d194a645c738510b5fabead12b558fd380ca464f81845899f3d20a64ddd410562650ba8ff8069ed0e10576019471cb4845202a0d25ac829a5176bd10c19043ee37fc4706c8fe43749aff6af8f6117bd09b4a9197cfce13fd5637fb7441475acfcee57e04498174498724232404fd2923f90dc052a6121348e15335ba1e0b9302304081eb0022e10381c8339d8dd481e10f4e53b8e9d198011208808e2439a058e55c5307b80840e801148e20472010e98264047203a60409d990814108280876e6c2dbdbd5ef5ec1a1ef064821210c528f5ba58f944af60a1b84a8dbd11b4f24da9c45348386f94a11f9452f28211bd414696b5698673c955ec1dab63a57c4bf7053a53179844e707bc4277d532a20538d3d72a5d084fe92bdc691abd0a0d8436cc4140694335b88c61b487278c52bba8a4af773631bbc31f943d54781a64a444ed5ad3269933d7e15a53dfd01fdad622f0f53178cb3d4257bbd9d865fa0233f5319cc20eb1d735ab29bd60809b1e1bee8890e1a904e6fa1a4671057155b0ea947df20688f4331a295e045afc224aef5ad9580f5c0d077b86ac250eeda0b31c64f42651ebd442630933082b928b21ce6155f0a708aac6d1a515342604281cfd2c9cac6622c28e96b8579c17006912508509d38dcb92b8534f51a010e417a9243cd020a08ca600d8067173e15f8d89848c5059ea33841d2a37a20d5ee5ef18a51bd288683c5b182fe31d2d6cf221d366c628e957b8c5005ca201139bd5478c314097295ee76cc329f9db6a7493ee2307148cb0531c494b0f3a01e53bac5fa21cc240cb8eeb80c9c22422422632979423050ce178cb882d4bba52fa54c91ca6b17ea4048ca7245d86c586359288284a174460a160a1186f5b1e736c6504341c4f066e05d3b2b83e57128041f6a20cc91b7892127af98a111077b03ca5ef806510ba507e38862c1bd62608c9027e0a1d85ca376b037a7409712917bf45137f8a8f683c004fed6a9acb8aad6f4e45fa631b8ed582bfdcb60d8505871fb0b2f87255b8945c0c28c25f034102eb1784e82623c520e3166812dc1e114690c6e0427e57a225dd8675c1e776b46afa40c5de5314a110510c528d938e6b4690652ed4c9a5758c0b19ad884693b69bba7a8d84c4e181bf94938ee853c19b04384380c88418b76c8df2894c700ca4c30c27b1a7850dbb1fc82060cd110b81111388844e20894714883045c431511e18737d113da9056db187c7310d1ace9f9fa7d5ad8c217bfd1f946ebbd4a2d8404fc04422466b3a810dfe41a47bdf4466f6f1224657d6f16049db676a877582d26746548fcea05f28cb48c7eb4d1be88c3d86063377e892211211772bd67c7d08bc82211266e1db106c408bb091130bbe69a0d92420466177ed393424a0b667cf87662c6834119a6e9911921203360bf3d7850d66b713013c3b5b4fbb5b80659e1c43f6240f0c6ef42d87a1962ef18419690904023aa5a9500d5e313365a8bbd212d46584e2ae182bd2197ecd0599b2d45dfc0cc2df35b9c2423d71cab3273049250451ec7e9f76a402e1ed2232da98262ad16f5c08a10802c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem s2c28 : Impossible (fun _ => 0) (fun _ _ => true) [27, 2, 174] 0x40000000000000000000000000000000000008000004400000200000000000000000000001000000000000404000000000001000000014200000510000081a4924b :=
  replay_sound (decode := readAt 0x6d589b22b5260058ca41a92ba40916a503268146a732c110697be1c741cd80cc8860c8104d7857419f8c4345d7bf5eb100e390820560a9a944180683004224579a18e2e31ca537318c61311c6f3452ca4c4a29a42cb0a41a10c6644189119e6b74c06456841882d0c7d0424d69069e0db8e3044e9856c4c4113a6c3a3500c154c40acd6ccd8ccbc66637902cfb5319b9d2814bb1ad6c6535614d20d4d9930a580602220cc02298fa378ec107a42c28b18852d39044e56a482af18837f3840e7fe30ef019911cdb432ca4c17e7d74076f22c3c17e057044699428e51590640aa9650a0d35b204aced1abfa83460c668a182b149ac3c17e31fb185b24e46609059a2c28ab6aa022051cb208329832855406190046d5215a2141141cda0d684ad29319ad11ad793573608a16a8c2f7154c1b9b527630215d4db3285511ade4441550b051b0f18872927c64045d63ff42c40556861046306d694308f00ac042022c022ac8aa6898319cd9e3fd48f45ed1946ef5f9e06f037befc5985fe19496fea5b347220c835ad14f7f36a51958ad258c320f340a79359d657ee60c85e56134d0802020d8558d68452050aa335af0ab658000af02204d89684b6d40966e048bb222a135a1023025b18ab61a202f7cd159bdaafac24125818adfd182eef37316c2ad6e872d9c894820728c37fb08181a66ed5d80702a8ce6c600c18004d830c0185541ac0575cc22a1c2f661206cd0586007d6573ef21dea156842ad1ba2de32623c0075022d62ad9de893eca96ce8d666b7b91ef7bdb2a5edb9ac6f682d2de44816782248195923911105c88206cc6565c908828551846f568aaf0aa8083a348656128dec44145ed20314a4c0d291b2c7c4e50082c6088c81415872e42358801a208f2fc2a2037f03d1925f9e039b2c60103c202a8cd24825ac3d3bf52d40a2a3d8f4d2d28098462e54b5011b9eb0ec1cb9c1fd5c3ad684accd2acb030ea9bc719533d2ca426aec284b0e540a19f81618c483790da0234bcf10e59ca20a0d4329ac3283f866198a44d10da89a88b67410dbfa72c8183392380c6c5089cedf8841b14cb7b27c4192686d01b6fae218fc805db080ab5abe20c3aa0cfc0d86bac3947467e1458c802aa1b10a37fa43775919c2ad8fac010401bfab22ad911cb39fd39782c00162b361c47443ffa9b883634d279dfd436745d0060c55e9d9a1b690980d3950345090e5395a284b1ad154556906b50e474d6ac7d7829423015872d3d882aa02aa054cb3db0b42f7e342418004ff1e0a60c8083b741e8847fb0829c8d1927863041543ef54c6538038f94a4258b323bdd8c10a11362cc59802ea1b22623f145e50125f824c3da5e1a66f59d8551bf8c20da0886c551ad9888a91230aba19611225f791d19622002b637848a248d5bc31880aa233a635b00c4f380a96820c84d4c0a119090e3f4790d05120cdea3106d22188915621544d8037f484d14d0554a218a1e13f14427f0accb2238888058715941f210d9ea074858445621b006e85542e99bff693bab26be50f436c2d01bfa0e2d82ac496dba352676c890222b1e1656cfd8a028845ae63c2aa6a68a28586301ecb1923cd476f18fe3e450db4f31322786b3a1b70bf1f23a1b343764cf10f34a68350557a515b001570db009948b0555141b402054770d4d45521e59adb8b0805e4405d46e2dad8058f5d70cb9ae2de497fa90feccad6c879e1830e2ab4f6840aa4353280d6fc1534551b47a65156657889a05cc101654b3676029fbd644517f5618bdc2d5628d63c061323f6c510bb99df8f91ce567f78d61842ab8b56f84be6582186fc640cc32c0a75a418aa2af5635c891d0db20423e084511d0f23d0f22510f31b168c34a1b1c78d3830a6c84e6a1b1985766c29b3e373d7d9864b6c8b421c78aac28d329dc2f85e776325a50abc0ded862ac3242d20d1d65b91c95a9ac035a6cdb192236952c4dac4512059236980ff1d8da25a6cf4147d59025a441d1a8ce82472d51976519014be417fc6a002896a2e8e3fb9faba11a5e27cfea449cb52ec328) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
theorem s2 : Impossible (fun _ => 0) (fun _ _ => true) [2, 174] 0x40000000000000000000000000000000000000000004400000000000000000000000000000000000000000404000000000000000000014000000400000000000043 :=
  branch 3 s2c8 (branch 9 s2c16 (branch 12 s2c17 (branch 15 s2c24 (branch 18 s2c25 (branch 21 s2c26 (branch 24 s2c27 (branch 27 s2c28 (leaf 147 3 (by decide) (by rfl)))))))))



end Green19Fast

namespace Green19RedKernel


theorem foldedRoot1 : impossible [1, 174] 0x40000000000000000000000000000000000000000002800000000000000000000000000000000000000000110000000000000000000000000000400000000000009 :=
  fun P free hit hr hb =>
    Green19Fast.s1 P free (fun _ _ => emptyBlue P) (fun a d hd he _ => hit a d hd he) hr hb


theorem foldedRoot2 : impossible [2, 174] 0x40000000000000000000000000000000000000000004400000000000000000000000000000000000000000404000000000000000000014000000400000000000043 :=
  fun P free hit hr hb =>
    Green19Fast.s2 P free (fun _ _ => emptyBlue P) (fun a d hd he _ => hit a d hd he) hr hb


end Green19RedKernel


namespace Green19RedKernel

private theorem distanceAbove (a b : Nat) (h : b ≤ a) :
    ((a : Int) - (b : Int)).natAbs = a-b :=
  Int.natAbs_sub_of_nonneg_of_le (a := (a : Int)) (b := (b : Int)) (by omega) (by omega)

private theorem distanceBelow (a b : Nat) (h : a ≤ b) :
    ((a : Int) - (b : Int)).natAbs = b-a := by
  have e : (a : Int) - (b : Int) = -((b : Int)-(a : Int)) := by omega
  calc
    _ = (-((b : Int)-(a : Int))).natAbs := congrArg Int.natAbs e
    _ = ((b : Int)-(a : Int)).natAbs := Int.natAbs_neg _
    _ = b-a := distanceAbove b a h

theorem avoiding_impossible_of_check (w : Nat → Bool) (j : Nat) (hj : 1 ≤ j ∧ j ≤ 2)
    (cert : impossible [j, 174] (markRed [174] (markRed [] ((1 <<< j)-1) 174) j))
    (symm : ∀ x ≤ 348, w x = w (348-x)) (endpoint : w 348 = true)
    (anchor : w (174-j) = true)
    (gap : ∀ x, 174-j < x → x < 174+j → w x = false)
    (free : ∀ a d : Nat, 0 < d → a + 2*d ≤ 348 →
      w a = true → w (a+d) = true → w (a+2*d) ≠ true)
    (hit : ∀ a d : Nat, 0 < d → a + 18*d ≤ 348 →
      ∃ t : Fin 19, w (a+t.val*d) = true) : False := by
  let P (k : Nat) := k ≤ 174 ∧ w (174+k) = true
  have signed (x : Int) (hx : P x.natAbs) :
      ∃ n : Nat, n ≤ 348 ∧ (n : Int) = 174+x ∧ w n = true := by
    cases x with
    | ofNat k =>
      obtain ⟨small, hred⟩ := hx
      change k ≤ 174 at small
      refine ⟨174+k, by omega, ?_, hred⟩
      change ((174+k : Nat) : Int) = 174+(k : Int)
      omega
    | negSucc k =>
      obtain ⟨small, hred⟩ := hx
      change k+1 ≤ 174 at small
      change w (174+(k+1)) = true at hred
      refine ⟨174-(k+1), by omega, by omega, ?_⟩
      rw [symm _ (by omega), show 348-(174-(k+1)) = 174+(k+1) from by omega]
      exact hred
  have hf : tripleFree P := by
    intro x y z hne he hx hy hz
    obtain ⟨p, hp, ep, rp⟩ := signed x hx
    obtain ⟨q, hq, eq, rq⟩ := signed y hy
    obtain ⟨r, hr, er, rr⟩ := signed z hz
    have ordered (a b c : Nat) (h : a < c) (avg : a+c = 2*b) (bound : c ≤ 348)
        (ha : w a = true) (hb : w b = true) (hc : w c = true) : False := by
      have em : a+(b-a) = b := by omega
      have ec : a+2*(b-a) = c := by omega
      exact free a (b-a) (by omega) (by omega) ha (by rw [em]; exact hb) (by rwa [ec])
    by_cases dir : p < r
    · exact ordered p q r dir (by omega) hr rp rq rr
    · exact ordered r q p (by omega) (by omega) hp rr rq rp
  have covered : hitsRows P := by
    intro a d hd he
    obtain ⟨t, ht⟩ := hit a d hd he
    have lim := Nat.mul_le_mul_right d (show t.val ≤ 18 from by omega)
    let x := a+t.val*d
    have small : x ≤ 348 := by dsimp [x]; omega
    change w x = true at ht
    refine ⟨t, ?_⟩
    change folded x ≤ 174 ∧ w (174+folded x) = true
    by_cases hl : x ≤ 174
    · have dist : folded x = 174-x := distanceBelow x 174 hl
      rw [dist, show 174+(174-x) = 348-x from by omega]
      exact ⟨by omega, (symm x small).symm.trans ht⟩
    · have dist : folded x = x-174 := distanceAbove x 174 (by omega)
      rw [dist, show 174+(x-174)=x from by omega]
      exact ⟨by omega, ht⟩
  have endRed : P 174 := ⟨by decide, endpoint⟩
  have near : P j := by
    refine ⟨by omega, ?_⟩
    rw [symm _ (by omega), show 348-(174+j)=174-j from by omega]
    exact anchor
  have blank : distancesBlue P ((1 <<< j)-1) := by
    intro k hbit hk
    have inside : k < j := by simpa [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] using hbit
    obtain ⟨_, hr⟩ := hk
    exact Bool.noConfusion (hr.symm.trans (gap (174+k) (by omega) (by omega)))
  apply cert P hf covered
  · simpa using And.intro near endRed
  · apply markRed_sound hf (by simpa using endRed) _ near
    exact markRed_sound hf (by simp) blank endRed

end Green19RedKernel


namespace Green19RedKernel

/-- If the symmetric board cannot avoid both progressions, a symmetric prefix
with no red triple must contain the first two terms of a triple ending at 348. -/
theorem endpoint_from_full (j : Nat) (hj : 1 ≤ j ∧ j ≤ 2)
    (cert : impossible [j, 174] (markRed [174] (markRed [] ((1 <<< j)-1) 174) j))
    (w : Nat → Bool) (endpoint : w 0 = true) (anchor : w (174-j) = true)
    (symm : ∀ x, 0 < x → x < 348 → w x = w (348-x))
    (gap : ∀ x, 174-j < x → x < 174+j → w x = false)
    (free : ∀ a d : Nat, 0 < d → a+2*d < 348 →
      w a = true → w (a+d) = true → w (a+2*d) ≠ true)
    (hit : ∀ a d : Nat, 0 < d → a+18*d < 348 →
      ∃ t : Fin 19, w (a+t.val*d) = true) :
    ∃ a d : Nat, 0 < d ∧ a+2*d = 348 ∧ w a = true ∧ w (a+d) = true := by
  apply Classical.byContradiction
  intro none
  let v (x : Nat) := if x = 348 then true else w x
  have before (x : Nat) (hx : x < 348) : v x = w x := by simp [v, Nat.ne_of_lt hx]
  have last : v 348 = true := by simp [v]
  refine avoiding_impossible_of_check v j hj cert ?_ last
    ((before _ (by omega)).trans anchor)
    (fun x lo hi => (before x (by omega)).trans (gap x lo hi)) ?_ ?_
  · intro x hx
    by_cases z : x = 0
    · subst x
      simpa [v] using endpoint
    by_cases e : x = 348
    · subst x
      simpa [v] using endpoint.symm
    exact (before x (by omega)).trans ((symm x (by omega) (by omega)).trans
      (before (348-x) (by omega)).symm)
  · intro a d hd he r0 r1 r2
    have ha := (before a (by omega)).symm.trans r0
    have hb := (before (a+d) (by omega)).symm.trans r1
    by_cases e : a+2*d = 348
    · exact none ⟨a, d, hd, e, ha, hb⟩
    exact free a d hd (by omega) ha hb ((before (a+2*d) (by omega)).symm.trans r2)
  · intro a d hd he
    by_cases e : a+18*d = 348
    · exact ⟨⟨18, by decide⟩, (congrArg v e).trans last⟩
    obtain ⟨t, ht⟩ := hit a d hd (by omega)
    have lim := Nat.mul_le_mul_right d (show t.val ≤ 18 from by omega)
    exact ⟨t, (before _ (by omega)).trans ht⟩

/-- Convert impossibility into the usual red-three or blue-nineteen alternative. -/
theorem progression_from_full (w : Nat → Bool) (j : Nat) (hj : 1 ≤ j ∧ j ≤ 2)
    (cert : impossible [j, 174] (markRed [174] (markRed [] ((1 <<< j)-1) 174) j))
    (symm : ∀ x ≤ 348, w x = w (348-x)) (endpoint : w 348 = true)
    (anchor : w (174-j) = true) (gap : ∀ x, 174-j < x → x < 174+j → w x = false) :
    (∃ a d : Nat, 0 < d ∧ a+2*d ≤ 348 ∧
      w a = true ∧ w (a+d) = true ∧ w (a+2*d) = true) ∨
    (∃ a d : Nat, 0 < d ∧ a+18*d ≤ 348 ∧ ∀ t : Fin 19, w (a+t.val*d) = false) := by
  apply Classical.byContradiction
  intro none
  apply avoiding_impossible_of_check w j hj cert symm endpoint anchor gap
  · intro a d hd he h0 h1 h2
    exact none (Or.inl ⟨a, d, hd, he, h0, h1, h2⟩)
  · intro a d hd he
    apply Classical.byContradiction
    intro noRed
    apply none (Or.inr ⟨a, d, hd, he, ?_⟩)
    intro t
    cases e : w (a+t.val*d) with
    | false => rfl
    | true => exact (noRed ⟨t, e⟩).elim

end Green19RedKernel


namespace Green19RedKernel

private theorem checked_cases (j : Nat) (hj : 1 ≤ j ∧ j ≤ 2) :
    impossible [j, 174] (markRed [174] (markRed [] ((1 <<< j)-1) 174) j) := by
  rcases (show j = 1 ∨ j = 2 from by omega) with e | e
  · subst j; exact foldedRoot1
  · subst j; exact foldedRoot2

/-- A reflection-symmetric coloring of 0,…,348 with red endpoints, whose closest
red point to 174 is one or two steps away, has a red 3-AP or a blue 19-AP. -/
theorem reflected_progression (w : Nat → Bool) (j : Nat) (hj : 1 ≤ j ∧ j ≤ 2)
    (symm : ∀ x ≤ 348, w x = w (348-x)) (endpoint : w 348 = true)
    (anchor : w (174-j) = true) (gap : ∀ x, 174-j < x → x < 174+j → w x = false) :
    (∃ a d : Nat, 0 < d ∧ a+2*d ≤ 348 ∧
      w a = true ∧ w (a+d) = true ∧ w (a+2*d) = true) ∨
    (∃ a d : Nat, 0 < d ∧ a+18*d ≤ 348 ∧ ∀ t : Fin 19, w (a+t.val*d) = false) :=
  progression_from_full w j hj (checked_cases j hj) symm endpoint anchor gap

/-- For a prefix satisfying the symmetry and central hypotheses, coloring the
new endpoint 348 red completes a red triple already anchored at two prefix sites. -/
theorem reflected_endpoint_pair (w : Nat → Bool) (j : Nat) (hj : 1 ≤ j ∧ j ≤ 2)
    (endpoint : w 0 = true) (anchor : w (174-j) = true)
    (symm : ∀ x, 0 < x → x < 348 → w x = w (348-x))
    (gap : ∀ x, 174-j < x → x < 174+j → w x = false)
    (free : ∀ a d : Nat, 0 < d → a+2*d < 348 →
      w a = true → w (a+d) = true → w (a+2*d) ≠ true)
    (hit : ∀ a d : Nat, 0 < d → a+18*d < 348 →
      ∃ t : Fin 19, w (a+t.val*d) = true) :
    ∃ a d : Nat, 0 < d ∧ a+2*d = 348 ∧ w a = true ∧ w (a+d) = true :=
  endpoint_from_full j hj (checked_cases j hj) w endpoint anchor symm gap free hit

/-- A reflection-symmetric red set hitting every 19-term row contains a red triple. -/
theorem reflected_transversal_triple (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 2) (R : Nat → Prop)
    (symm : ∀ x ≤ 348, R x ↔ R (348-x)) (endpoint : R 348) (anchor : R (174-j))
    (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x)
    (hit : ∀ a d : Nat, 0 < d → a+18*d ≤ 348 → ∃ t : Fin 19, R (a+t.val*d)) :
    ∃ a d : Nat, 0 < d ∧ a+2*d ≤ 348 ∧ R a ∧ R (a+d) ∧ R (a+2*d) := by
  classical
  let w (x : Nat) := decide (R x)
  have hs (x : Nat) (hx : x ≤ 348) : w x = w (348-x) := by
    by_cases hr : R x
    · simp [w, hr, (symm x hx).mp hr]
    · have hr' : ¬ R (348-x) := fun h => hr ((symm x hx).mpr h)
      simp [w, hr, hr']
  obtain red | blue := reflected_progression w j ⟨lo, hi⟩ hs (by simpa [w] using endpoint)
    (by simpa [w] using anchor) (fun x a b => by simpa [w] using gap x a b)
  · simpa [w] using red
  · obtain ⟨a, d, hd, he, allBlue⟩ := blue
    obtain ⟨t, ht⟩ := hit a d hd he
    exact False.elim ((show ¬ R (a+t.val*d) by simpa [w] using allBlue t) ht)

end Green19RedKernel


/-
# A single asymmetric pair on the 349-site interval

We compare a coloring with its reflection about 174. Adding all the reflected
red sites and retaining only the jointly red sites give two symmetric tests.
-/

namespace Green19SingleMirror

def Free (R : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → a+2*d ≤ 348 → R a → R (a+d) → ¬ R (a+2*d)

def Hits (R : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → a+18*d ≤ 348 → ∃ t : Fin 19, R (a+t.val*d)

def AgreesOff (R : Nat → Prop) (k : Nat) : Prop :=
  ∀ x ≤ 348, x ≠ 174-k → x ≠ 174+k → (R x ↔ R (348-x))

def Joint (R : Nat → Prop) (x : Nat) : Prop := R x ∧ R (348-x)

private theorem reflection_free {R : Nat → Prop} (free : Free R) :
    Free (fun x => R (348-x)) := by
  intro a d hd he hx hy hz
  let b := 348-(a+2*d)
  have middle : b+d = 348-(a+d) := by dsimp [b]; omega
  have last : b+2*d = 348-a := by dsimp [b]; omega
  exact free b d hd (by omega) hz (by rwa [middle]) (by rwa [last])

private theorem reflection_hits {R : Nat → Prop} (hit : Hits R) :
    Hits (fun x => R (348-x)) := by
  intro a d hd he
  let b := 348-(a+18*d)
  have edge : b+18*d = 348-a := by dsimp [b]; omega
  obtain ⟨t, ht⟩ := hit b d hd (by omega)
  have small := Nat.mul_le_mul_right d (show t.val ≤ 18 from by omega)
  refine ⟨⟨18-t.val, by omega⟩, ?_⟩
  change R (348-(a+(18-t.val)*d))
  rw [Nat.sub_mul, show 348-(a+(18*d-t.val*d)) = b+t.val*d from by dsimp [b]; omega]
  exact ht

private theorem exclusive_of_triple {R F : Nat → Prop} {a b c : Nat}
    (ha : R a ∨ F a) (hb : R b ∨ F b) (hc : R c ∨ F c) (noF : ¬ (F a ∧ F b ∧ F c)) :
    ∃ x, (x=a ∨ x=b ∨ x=c) ∧ R x ∧ ¬ F x := by
  by_cases fa : F a
  · by_cases fb : F b
    · have fc : ¬ F c := fun h => noF ⟨fa, fb, h⟩
      exact ⟨c, Or.inr (Or.inr rfl), hc.resolve_right fc, fc⟩
    · exact ⟨b, Or.inr (Or.inl rfl), hb.resolve_right fb, fb⟩
  · exact ⟨a, Or.inl rfl, ha.resolve_right fa, fa⟩

private theorem exceptional {R : Nat → Prop} {k x : Nat} (agree : AgreesOff R k)
    (hx : x ≤ 348) (h : ¬ (R x ↔ R (348-x))) : x=174-k ∨ x=174+k := by
  by_cases l : x=174-k
  · exact Or.inl l
  by_cases r : x=174+k
  · exact Or.inr r
  exact (h (agree x hx l r)).elim

private theorem locate_pair {l r x y : Nat} {P : Nat → Prop}
    (xloc : x=l ∨ x=r) (yloc : y=l ∨ y=r) (ne : x ≠ y) (px : P x) (py : P y) :
    P l ∧ P r := by
  rcases xloc with hx | hx <;> rcases yloc with hy | hy
  · exact (ne (hx.trans hy.symm)).elim
  · exact ⟨hx ▸ px, hy ▸ py⟩
  · exact ⟨hy ▸ py, hx ▸ px⟩
  · exact (ne (hx.trans hy.symm)).elim

private theorem three_distances {U : Nat → Prop} {a d k : Nat}
    (hk : 0 < k ∧ k ≤ 174) (hd : 0 < d) (he : a+2*d ≤ 348) (mid : ¬ U 174)
    (r0 : U a) (r1 : U (a+d)) (r2 : U (a+2*d))
    (lo : 174-k=a ∨ 174-k=a+d ∨ 174-k=a+2*d)
    (hi : 174+k=a ∨ 174+k=a+d ∨ 174+k=a+2*d) :
    3*k ≤ 174 ∧ (U (174-3*k) ∨ U (174+3*k)) := by
  have cases : (174-k=a ∧ 174+k=a+d) ∨ (174-k=a ∧ 174+k=a+2*d) ∨
      (174-k=a+d ∧ 174+k=a+2*d) := by omega
  rcases cases with h | h | h
  · exact ⟨by omega, Or.inr ((show a+2*d=174+3*k from by omega) ▸ r2)⟩
  · exact (mid ((show a+d=174 from by omega) ▸ r1)).elim
  · exact ⟨by omega, Or.inl ((show a=174-3*k from by omega) ▸ r0)⟩

/-- The red set and its reflection both fail to contain the triple in their union.
With one asymmetric pair, the third site is three times as far from the center. -/
theorem forced_third {R : Nat → Prop} {j k : Nat} (hj : 1 ≤ j ∧ j ≤ 2)
    (hk : 0 < k ∧ k ≤ 174) (agree : AgreesOff R k) (endpoint : R 348)
    (anchor : R (174-j)) (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x)
    (free : Free R) (hit : Hits R) :
    3*k ≤ 174 ∧ Joint R (174-3*k) ∧ Joint R (174+3*k) := by
  let U (x : Nat) := R x ∨ R (348-x)
  have symm (x : Nat) (hx : x ≤ 348) : U x ↔ U (348-x) := by
    simp only [U, show 348-(348-x)=x from by omega]
    exact or_comm
  have blank (x : Nat) (lo : 174-j < x) (hi : x < 174+j) : ¬ U x :=
    fun h => h.elim (gap x lo hi) (gap (348-x) (by omega) (by omega))
  have hits : Hits U := by
    intro a d hd he
    obtain ⟨t, ht⟩ := hit a d hd he
    exact ⟨t, Or.inl ht⟩
  obtain ⟨a,d,hd,he,r0,r1,r2⟩ := Green19RedKernel.reflected_transversal_triple j hj.1 hj.2 U
    symm (Or.inl endpoint) (Or.inl anchor) blank hits
  have nf : ¬ (R (348-a) ∧ R (348-(a+d)) ∧ R (348-(a+2*d))) :=
    fun h => reflection_free free a d hd he h.1 h.2.1 h.2.2
  have nr : ¬ (R a ∧ R (a+d) ∧ R (a+2*d)) := fun h => free a d hd he h.1 h.2.1 h.2.2
  obtain ⟨x,hx,rx,bx⟩ := exclusive_of_triple (F := fun n => R (348-n)) r0 r1 r2 nf
  obtain ⟨y,hy,ry,by'⟩ := exclusive_of_triple (R := fun n => R (348-n)) r0.symm r1.symm r2.symm nr
  have px := exceptional agree (x := x) (by omega) (fun h => bx (h.mp rx))
  have py := exceptional agree (x := y) (by omega) (fun h => by' (h.mpr ry))
  let onTriple (z : Nat) := z=a ∨ z=a+d ∨ z=a+2*d
  have pos := locate_pair (P := onTriple) px py (fun eq => by' (eq ▸ rx)) hx hy
  obtain ⟨bound, hred⟩ := three_distances hk hd he (blank 174 (by omega) (by omega))
    r0 r1 r2 pos.1 pos.2
  have rev : 348-(174-3*k)=174+3*k := by omega
  have back : 348-(174+3*k)=174-3*k := by omega
  have same : R (174-3*k) ↔ R (174+3*k) := by
    simpa only [rev] using agree (174-3*k) (by omega) (by omega) (by omega)
  have left : R (174-3*k) := by
    rcases hred with (h | h) | (h | h)
    · exact h
    · rw [rev] at h; exact same.mpr h
    · exact same.mpr h
    · rwa [back] at h
  exact ⟨bound, ⟨left, by rw [rev]; exact same.mp left⟩,
    ⟨same.mp left, by rw [back]; exact left⟩⟩

def OnRow (a d x : Nat) : Prop := ∃ t : Fin 19, a+t.val*d=x

theorem joint_symmetric {R : Nat → Prop} (x : Nat) (hx : x ≤ 348) :
    Joint R x ↔ Joint R (348-x) := by
  simp only [Joint, show 348-(348-x)=x from by omega]
  exact and_comm

theorem missing_row_contains_pair {R : Nat → Prop} {a d k : Nat}
    (agree : AgreesOff R k) (hit : Hits R) (hd : 0 < d) (he : a+18*d ≤ 348)
    (empty : ∀ t : Fin 19, ¬ Joint R (a+t.val*d)) : OnRow a d (174-k) ∧ OnRow a d (174+k) := by
  obtain ⟨t, ht⟩ := hit a d hd he
  obtain ⟨s, hs⟩ := reflection_hits hit a d hd he
  let x := a+t.val*d
  let y := a+s.val*d
  have tx := Nat.mul_le_mul_right d (show t.val ≤ 18 from by omega)
  have sy := Nat.mul_le_mul_right d (show s.val ≤ 18 from by omega)
  have px : x=174-k ∨ x=174+k := exceptional agree (by dsimp [x]; omega)
    (fun eq => empty t ⟨ht, eq.mp ht⟩)
  have py : y=174-k ∨ y=174+k := exceptional agree (by dsimp [y]; omega)
    (fun eq => empty s ⟨eq.mpr hs, hs⟩)
  have distinct : x ≠ y := by
    intro e
    have rx : R x := ht
    have ry : R y := e ▸ rx
    exact empty s ⟨ry, hs⟩
  exact locate_pair (P := OnRow a d) px py distinct ⟨t,rfl⟩ ⟨s,rfl⟩

/-- Removing the unmatched red site preserves the near-center anchor whenever
the exceptional distance differs from the prescribed one. A missed 19-term row
of the common red set must pass through both exceptional sites. -/
theorem missed_joint_row {R : Nat → Prop} {j k : Nat} (hj : 1 ≤ j ∧ j ≤ 2)
    (hk : 0 < k ∧ k < 174) (different : k ≠ j) (agree : AgreesOff R k)
    (endpoint : R 348) (anchor : R (174-j)) (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x)
    (free : Free R) (hit : Hits R) :
    ∃ a d : Nat, 0 < d ∧ a+18*d ≤ 348 ∧ OnRow a d (174-k) ∧ OnRow a d (174+k) ∧
      (∀ t : Fin 19, ¬ Joint R (a+t.val*d)) := by
  have er : Joint R 348 := ⟨endpoint, (agree 348 (by decide) (by omega) (by omega)).mp endpoint⟩
  have ar : Joint R (174-j) := ⟨anchor, (agree (174-j) (by omega) (by omega) (by omega)).mp anchor⟩
  have cannot : ¬ Hits (Joint R) := by
    intro covers
    obtain ⟨a,d,hd,he,r0,r1,r2⟩ := Green19RedKernel.reflected_transversal_triple j hj.1 hj.2
      (Joint R) joint_symmetric er ar (fun x lo hi h => gap x lo hi h.1) covers
    exact free a d hd he r0.1 r1.1 r2.1
  apply Classical.byContradiction
  intro noRow
  apply cannot
  intro a d hd he
  apply Classical.byContradiction
  intro missing
  have empty (t : Fin 19) : ¬ Joint R (a+t.val*d) := fun h => missing ⟨t,h⟩
  have pair := missing_row_contains_pair agree hit hd he empty
  exact noRow ⟨a,d,hd,he,pair.1,pair.2,empty⟩

def onRowB (a d x : Nat) : Bool :=
  decide (a ≤ x ∧ x ≤ a+18*d ∧ (x-a)%d=0)

theorem onRowB_iff (a d x : Nat) (hd : 0 < d) : onRowB a d x = true ↔ OnRow a d x := by
  simp only [onRowB, decide_eq_true_eq]
  constructor
  · intro ⟨lo, hi, md⟩
    let n := (x-a)/d
    have mul : n*d=x-a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero md)
    have hn : n ≤ 18 := by
      apply Classical.byContradiction
      intro h
      have big := Nat.mul_le_mul_right d (show 19 ≤ n from by omega)
      omega
    exact ⟨⟨n, by omega⟩,by change a+n*d=x; omega⟩
  · rintro ⟨t,rfl⟩
    have hm := Nat.mul_le_mul_right d (show t.val ≤ 18 from by omega)
    refine ⟨by omega, by omega, ?_⟩
    simp

private def fixedSites (j k : Nat) : List Nat := [0,348,174-j,174+j,174-3*k,174+3*k]

private def candidate (j k d t : Nat) : Bool :=
  let a := 174-k-t*d
  decide (a+t*d = 174-k ∧ a+18*d ≤ 348) && onRowB a d (174+k) &&
    ! (fixedSites j k).any (onRowB a d)

private def hasCandidate (j k : Nat) : Bool :=
  (List.range 19).any fun n => (List.range 19).any fun t => candidate j k (n+1) t

private theorem hasCandidate_of_row {j k a d : Nat} (hd : 0 < d) (he : a+18*d ≤ 348)
    (left : OnRow a d (174-k)) (right : OnRow a d (174+k))
    (avoid : ∀ x ∈ fixedSites j k, ¬ OnRow a d x) : hasCandidate j k = true := by
  obtain ⟨t,ht⟩ := left
  have ha : 174-k-t.val*d = a := by omega
  have none : (fixedSites j k).any (onRowB a d) = false := by
    apply Bool.eq_false_iff.mpr
    intro flag
    obtain ⟨x,hx,on⟩ := List.any_eq_true.mp flag
    exact avoid x hx ((onRowB_iff a d x hd).mp on)
  unfold hasCandidate
  apply List.any_eq_true.mpr
  refine ⟨d-1, List.mem_range.mpr (by omega), ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨t.val, List.mem_range.mpr t.isLt, ?_⟩
  simp only [show d-1+1=d from by omega, candidate, ha, ht, he, and_self, decide_true,
    (onRowB_iff a d (174+k) hd).mpr right, none, Bool.not_false, Bool.and_self]

/-- The distances surviving both symmetric tests when the unmatched distance
differs from the protected anchor. -/
def remaining (j : Nat) : List Nat :=
  if j=1 then [8,10,12,14,15,16,18,20,21,22,24,25,26,27,28,30,32,33,34,35,36,39,40,42,44,45,48,49,50,51,52,54,55,56]
  else [7,9,11,12,13,15,16,17,18,20,21,24,25,27,28,30,32,33,35,36,39,40,42,44,45,48,49,50,51,52,54,55,56]

private def screened (j k : Nat) : Bool := (k==j) || (remaining j).contains k || !(hasCandidate j k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem screen_one : (List.range 59).all (screened 1) = true := by rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem screen_two : (List.range 59).all (screened 2) = true := by rfl

/-- Every avoiding coloring which agrees with its reflection outside distance k
obeys both the triple-distance constraint and the finite distance restriction. -/
theorem single_mirror_obstruction {R : Nat → Prop} {j k : Nat} (hj : 1 ≤ j ∧ j ≤ 2)
    (hk : 0 < k ∧ k ≤ 174) (agree : AgreesOff R k) (endpoint : R 348)
    (anchor : R (174-j)) (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x)
    (free : Free R) (hit : Hits R) :
    3*k ≤ 174 ∧ Joint R (174-3*k) ∧ Joint R (174+3*k) ∧ (k=j ∨ k ∈ remaining j) := by
  obtain ⟨bound,rlo,rhi⟩ := forced_third hj hk agree endpoint anchor gap free hit
  refine ⟨bound,rlo,rhi,?_⟩
  by_cases eq : k=j
  · exact Or.inl eq
  obtain ⟨a,d,hd,he,left,right,empty⟩ := missed_joint_row hj ⟨hk.1,by omega⟩ eq agree
    endpoint anchor gap free hit
  have ep : Joint R 348 := ⟨endpoint, (agree 348 (by decide) (by omega) (by omega)).mp endpoint⟩
  have ap : Joint R (174-j) := ⟨anchor, (agree (174-j) (by omega) (by omega) (by omega)).mp anchor⟩
  have z : Joint R 0 := (joint_symmetric 348 (by decide)).mp ep
  have ar : Joint R (174+j) := by
    have h := (joint_symmetric (174-j) (by omega)).mp ap
    simpa only [show 348-(174-j)=174+j from by omega] using h
  have known (x : Nat) (hx : x ∈ fixedSites j k) : Joint R x := by
    simp only [fixedSites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h | h <;> subst x <;> assumption
  have c := hasCandidate_of_row hd he left right (fun x hx ⟨t,ht⟩ => empty t (ht ▸ known x hx))
  have passed : (List.range 59).all (screened j) = true := by
    rcases (show j=1 ∨ j=2 from by omega) with h | h
    · exact h ▸ screen_one
    · exact h ▸ screen_two
  have cert := List.all_eq_true.mp passed k (List.mem_range.mpr (by omega))
  simpa [screened, eq, c] using cert

end Green19SingleMirror


/-
# Checking row certificates with one asymmetric color pair

The predicate P records positions at which both reflected sites are red.
One orientation of the exceptional pair is red. It supplies additional
forbidden completions of triples with each pair in P.
-/

namespace Green19MirrorVerifier

open Green19RedKernel (bit folded rowBlue distancesBlue tripleFree twoRed
  markRed markRed_sound emptyBlue blueBit blueOr pairMask middleBit)
open Green19SingleMirror

structure Compatible (k : Nat) (P : Nat → Prop) : Prop where
  free : tripleFree P
  extra : ∀ v, P v → distancesBlue P (twoRed k v)
  hit : ∀ a d, 0 < d → a+18*d ≤ 348 → ¬ (OnRow a d (174-k) ∧ OnRow a d (174+k)) →
    ∃ t : Fin 19, P (folded (a+t.val*d))

def mark (k : Nat) (red : List Nat) (blue v : Nat) : Nat := markRed red blue v ||| twoRed k v

def impossible (k : Nat) (red : List Nat) (blue : Nat) : Prop :=
  ∀ P, Compatible k P → (∀ u ∈ red, P u) → distancesBlue P blue → False

theorem mark_sound {P : Nat → Prop} {k blue v : Nat} {red : List Nat} (good : Compatible k P)
    (hr : ∀ u ∈ red, P u) (hb : distancesBlue P blue) (hv : P v) :
    distancesBlue P (mark k red blue v) := blueOr (markRed_sound good.free hr hb hv) (good.extra v hv)

def seedRed (j k : Nat) : List Nat :=
  if k=j then [3*k,174] else [j,3*k,174]

def seedBlue (j k : Nat) : Nat :=
  let b := ((1 <<< j)-1) ||| bit k
  let b := mark k [] b 174
  let b := mark k [174] b (3*k)
  if k=j then b else mark k [3*k,174] b j

end Green19MirrorVerifier


/-
# Interpreting a one-pair certificate on the original interval

Common red distances lift to red sites with either sign about the center.
Choosing the red sign of the exceptional pair accounts for the extra forbidden
completions used in the finite certificates.
-/

namespace Green19MirrorVerifier

open Green19RedKernel (folded distancesBlue tripleFree twoRed pairMask middleBit bit emptyBlue blueBit blueOr)
open Green19SingleMirror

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

private theorem exceptional_completions {P : Nat → Prop} {F : Int → Prop} {k : Nat}
    (free : SignedFree F) (lift : ∀ x : Int, P x.natAbs → F x) (red : F (k : Int))
    (v : Nat) (hv : P v) : distancesBlue P (twoRed k v) := by
  unfold twoRed
  split
  · exact emptyBlue P
  · apply blueOr
    · exact forbidden_pair free lift (by omega) red (lift _ (by simpa using hv))
    · exact forbidden_pair free lift (by omega) red (lift _ (by simpa using hv))

private theorem distanceAbove (a b : Nat) (h : b ≤ a) :
    ((a : Int) - (b : Int)).natAbs = a-b :=
  Int.natAbs_sub_of_nonneg_of_le (a := (a : Int)) (b := (b : Int)) (by omega) (by omega)

private theorem distanceBelow (a b : Nat) (h : a ≤ b) :
    ((a : Int) - (b : Int)).natAbs = b-a := by
  have e : (a : Int) - (b : Int) = -((b : Int)-(a : Int)) := by omega
  calc
    _ = (-((b : Int)-(a : Int))).natAbs := congrArg Int.natAbs e
    _ = ((b : Int)-(a : Int)).natAbs := Int.natAbs_neg _
    _ = b-a := distanceAbove b a h

private theorem genuinely_asymmetric {R : Nat → Prop} {j k : Nat} (hj : 1 ≤ j ∧ j ≤ 2)
    (hk : 0 < k ∧ k ≤ 174) (agree : AgreesOff R k) (edge : R 348) (anchor : R (174-j))
    (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x) (free : Free R) (hit : Hits R) :
    ¬ (R (174+k) ↔ R (174-k)) := by
  intro same
  have symm (x : Nat) (hx : x ≤ 348) : R x ↔ R (348-x) := by
    by_cases lo : x=174-k
    · rw [lo, show 348-(174-k)=174+k from by omega]
      exact same.symm
    by_cases hi : x=174+k
    · rw [hi, show 348-(174+k)=174-k from by omega]
      exact same
    exact agree x hx lo hi
  obtain ⟨a,d,hd,he,r0,r1,r2⟩ := Green19RedKernel.reflected_transversal_triple j hj.1 hj.2
    R symm edge anchor gap hit
  exact free a d hd he r0 r1 r2

/-- Interpret an exhausted root of the row search as a contradiction on the board. -/
theorem close_case {R : Nat → Prop} {j k : Nat} (hj : 1 ≤ j ∧ j ≤ 2) (hk : 0 < k ∧ k ≤ 174)
    (agree : AgreesOff R k) (edge : R 348) (anchor : R (174-j))
    (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x) (free : Free R) (hit : Hits R)
    (bound : 3*k ≤ 174) (third : Joint R (174+3*k))
    (cert : impossible k (seedRed j k) (seedBlue j k)) : False := by
  let P (v : Nat) := v ≤ 174 ∧ Joint R (174+v)
  let F (x : Int) := ∃ n : Nat, n ≤ 348 ∧ (n : Int) = 174+x ∧ R n
  have signed (x : Int) (hx : P x.natAbs) : F x := by
    cases x with
    | ofNat v =>
      obtain ⟨small, red, _⟩ := hx
      change v ≤ 174 at small
      exact ⟨174+v,by omega,by change ((174+v : Nat) : Int) = 174+(v : Int); omega,red⟩
    | negSucc v =>
      obtain ⟨small, _, red⟩ := hx
      change v+1 ≤ 174 at small
      change R (348-(174+(v+1))) at red
      exact ⟨174-(v+1),by omega,by omega,(show 348-(174+(v+1))=174-(v+1) from by omega) ▸ red⟩
  have signedFree : SignedFree F := by
    intro x y z ne avg hx hy hz
    obtain ⟨a,ha,ea,ra⟩ := hx
    obtain ⟨b,hb,eb,rb⟩ := hy
    obtain ⟨c,hc,ec,rc⟩ := hz
    have ordered (p q r : Nat) (h : p < r) (eq : p+r=2*q) (hr : r ≤ 348)
        (rp : R p) (rq : R q) (rr : R r) : False := by
      have mid : p+(q-p)=q := by omega
      have last : p+2*(q-p)=r := by omega
      exact free p (q-p) (by omega) (by omega) rp (by rwa [mid]) (by rwa [last])
    by_cases dir : a < c
    · exact ordered a b c dir (by omega) hc ra rb rc
    · exact ordered c b a (by omega) (by omega) ha rc rb ra
  have asymm := genuinely_asymmetric hj hk agree edge anchor gap free hit
  have extra (v : Nat) (hv : P v) : distancesBlue P (twoRed k v) := by
    by_cases plus : R (174+k)
    · have ef : F (k : Int) := ⟨174+k,by omega,by change ((174+k : Nat) : Int)=174+(k : Int); omega,plus⟩
      exact exceptional_completions signedFree signed ef v hv
    · have minus : R (174-k) := by
        apply Classical.byContradiction
        intro neither
        exact asymm ⟨fun h => (plus h).elim,fun h => (neither h).elim⟩
      have ef : F (-(k : Int)) := ⟨174-k,by omega,by omega,minus⟩
      have revFree : SignedFree (fun x => F (-x)) :=
        fun x y z ne avg => signedFree (-x) (-y) (-z) (by omega) (by omega)
      exact exceptional_completions revFree (fun x h => signed (-x) (by simpa using h)) ef v hv
  have foldedRed (x : Nat) (hx : x ≤ 348) (hr : Joint R x) : P (folded x) := by
    change folded x ≤ 174 ∧ Joint R (174+folded x)
    by_cases low : x ≤ 174
    · have dist : folded x=174-x := distanceBelow x 174 low
      rw [dist,show 174+(174-x)=348-x from by omega]
      exact ⟨by omega,(joint_symmetric x hx).mp hr⟩
    · have dist : folded x=x-174 := distanceAbove x 174 (by omega)
      rw [dist,show 174+(x-174)=x from by omega]
      exact ⟨by omega,hr⟩
  have good : Compatible k P := by
    refine ⟨fun x y z ne avg rx ry rz => signedFree x y z ne avg (signed _ rx) (signed _ ry) (signed _ rz),
      extra,?_⟩
    intro a d hd he allowed
    apply Classical.byContradiction
    intro noRed
    apply allowed
    apply missing_row_contains_pair agree hit hd he
    intro t both
    have lim := Nat.mul_le_mul_right d (show t.val ≤ 18 from by omega)
    exact noRed ⟨t,foldedRed _ (by omega) both⟩
  have ep : P 174 := ⟨by decide,edge,(agree 348 (by decide) (by omega) (by omega)).mp edge⟩
  have tr : P (3*k) := ⟨bound,third⟩
  have gapMask : distancesBlue P ((1 <<< j)-1) := by
    intro v bv h
    have less : v < j := by simpa [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] using bv
    exact gap (174+v) (by omega) (by omega) h.2.1
  have noK : ¬ P k := by
    intro h
    have other : R (174-k) := (show 348-(174+k)=174-k from by omega) ▸ h.2.2
    exact asymm ⟨fun _ => other,fun _ => h.2.1⟩
  have start := blueOr gapMask (blueBit noK)
  have first := mark_sound (red := []) good (by simp) start ep
  have next := mark_sound (red := [174]) good (by simpa using ep) first tr
  by_cases same : k=j
  · apply cert P good
    · simpa [seedRed,same] using And.intro tr ep
    · simpa only [seedBlue,if_pos same] using next
  · have ar : P j := by
      have both : Joint R (174-j) :=
        ⟨anchor,(agree (174-j) (by omega) (by omega) (by omega)).mp anchor⟩
      have right := (joint_symmetric (174-j) (by omega)).mp both
      exact ⟨by omega,(show 348-(174-j)=174+j from by omega) ▸ right⟩
    apply cert P good
    · simpa [seedRed,same] using And.intro ar (And.intro tr ep)
    · exact (show distancesBlue P (seedBlue j k) from by
        simp only [seedBlue,if_neg same]
        exact mark_sound good (by simpa using And.intro tr ep) next ar)

end Green19MirrorVerifier


namespace Green19Fast
open Green19SingleMirror (onRowB OnRow onRowB_iff)

def permitted (k a d : Nat) : Bool := !(onRowB a d (174-k) && onRowB a d (174+k))

theorem toMirror {k red blue} (checked : Impossible (Green19FastPair.pair k) (permitted k) red blue) :
    Green19MirrorVerifier.impossible k red blue := by
  rw [show Green19FastPair.pair k = Green19RedKernel.twoRed k from funext (Green19FastPair.pair_eq k)] at checked
  intro P good hr hb
  apply checked P good.free good.extra _ hr hb
  intro a d hd he allow
  apply good.hit a d hd he
  intro ⟨lo, hi⟩
  simp [permitted, (onRowB_iff a d _ hd).mpr lo, (onRowB_iff a d _ hd).mpr hi] at allow



set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1c1 : Impossible (Green19FastPair.pair 1) (permitted 1) [4, 3, 174] 0x4000000000000000000000000000000000000000001ab00000000000000000000000000000000000000005111400000000000000000022000000400000000001ee7 :=
  replay_sound (decode := readAt 0x22775a895900240087eb09c688401202a00c64860804e735fcca7da93843fad6198184b83512b19306b71630400800471956548380fe5c0087f70b3386600c52f18f9b85e598d3cf09710a2b18c13f6a4643790b0c020e6d04f4c535790c7cbfd3d0869c5257f97ae18bf71436938eea4e0c8389d41eb0c811cc55cad5955cbd6ae32a0ec6ad478fcc90e21448a6c203c64d0a6bf0055726af7e55311b8700e0aba4a9322b86244fe9c067c84572057931e99699670e5979321981428142b93394299e4f462902671a3f325890a62a40466931323e14ef67793189cf28462ce0c300b488f0846e31399aa56584f244000d310426b015e8081992ce6350da00183d498434607060bbe599121a3436804fc77e416374af7c87a1d20c32b90267b486590bd401802412709fc33b6374605bb205d96a961a63002033d32c04cb3861ab1a4ce0c706a235c9be2183b02452cc11c6b96736c46151dd2e769d9d81018f70ac611319fcd70ea0e1c20a39d3091ae9133695fc3662fddf7f7a997ec84952eb0ee133012120a398a0f236251309308638a0fb84dc2b97bd4ca1e596197988b1844c24c2386117af426ff26446b192b84cc2561ae5d72f9c738809e20a6e7189094201e802094b2035ea1012ea06123612125301751e47930e15d4e108877731bba708f26bf383cf5c80847803fb8f207db9bf97fbbbd0a3c038441b118621616ac22047cb842183612b65b3b458e0072a00f2810726bf926908035fad2180ff90c99231208080d9d94d63938d2113260dd284e74d630f2108be9934d358d84ee3468840fbd43a400a6dae6a18f24ece9d94210e936298160907d4200624240bf2b516c2709375412c1504efd0020c3c99ab2db8809ec55043344082ce41f10238405cbd72709c621130af299a70802d4cc432bce297ea601926688332de017fe5e84919a668132d75084656a5fb00404fa40d73f5a11147cbbcb56c2faadfc50ff823042f8430c0f60ac40f095d4e10c5e6e4cd335e8a6145310ca065efe70e794a749b314a56065e6aa227192002a628f3d6624ca64f92704a5e68df189366827d25d3c9f2b0f8e4d862c21372f85221300ea18080111602a9584036c2ab301ae20f25ea466e198020083cb0a217ae5fb1013e90f1c8de8364fa8a07487a83d09b006e35b00194141e471b8d332445bc9ff723ee7bff253fe0141d498d332665802c726de5d6dc24443151210c5670c7079ee1823d54ac21cb1924adfc011ca0c29523161957cca3b95874ad124be3c1fe938750062a622b31e6eb0c072799d2219a7bf0b0004934e13975300142a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1c2 : Impossible (Green19FastPair.pair 1) (permitted 1) [6, 3, 174] 0x4000000000000000000000000000000000000000004aa4000000000000000000000000000000000000004111104000000000000000004100000040000000004bbb7 :=
  replay_sound (decode := readAt 0x7bd0085f1090a42fa64fd08808020260221860642d584c1e3fe204d84c05108510b0008c21184fc84eb036404c6230a71406467f1d3e4621fec476f34cd1e3ebf246decf10fa1088cd0c15a7efe7d24e46786233c786be4466711fcd34f388926474d3963c4af80923cbee41c06004b28e7d2426fcc895c49004d18a9e4db6b41f9c30929a720014664002a0848e7a2640029f3b3d8c9d72fcc90a4021c80919fc3723084908060c73f882a90a438e1406c4970a893ac52c33b62b85c036214259fdc0b388fcc2b84a70a3b421bf859c428ece24c2ce36123a3225c98a1cbc8028b4c50c30c0141677060b3ce2872322bc1350c3bbce9df10172ed4f51ec975a9021006082a9820aae5ea7088fc8906c47e4cb8534f68e0d858113902515b9d83faf783c1c23ae51c3f40c76341841ef23405897a91df53583835c8167746a29a751b614d08fced8d1de34dd1dab09e1007ae00b9cc17179a3a22c8d620de118e59862075c6c9bccc3260087ad77906386bd08f6e84608a9c8bea6fb098793ad31d7086be60246665efae640b3e12397a86b902cf32c0188732256b67f1934f5aae5c6c46fc803ca0fca89c4d2678e9a701029fde9254f1ce12002907f6c3fb03bbfbae6c39a4cf1e40134e06123c9478f01069fa69c7901003bb91af499e380d3f70e1ad459e51e3ca1804189ab13982370d1a7d02690dd202a67c2726167b142c243e6a04a0a7c025596121fc4dc887f50895971149f793ae9b676284547c10fec6320291388529c64edf7aaf91c8cf727f85aaf075396dc057e456e76ab843dd1e59d5730a95ce3273040f231efca0ef0a3fcd1e74bf2d8d5b0b7de53073e72c8c15c816720841ba93cf0da16c4c81059ff15f7729daa4fb14222fa874b07301eb33610fec3c290c9a304c07accf755f479398965808adebe8a5c2934643fd8a3c7b44860e4d4e2024e6593981cf983c85183862e78424812ce7bdc6f49b33c148eaccf110671a4d665a9c08996dc056a58206ae4818d1e3c8add8056ea9024892004c1a3c8ae109268f03118520cb463aa4c11f47dce4eae402a3982cca732083b0afb80edcbf4c16654de4690020d6709a3c89813484e4a6c50b092b143fc4287f15bbf241f226c53825907f6943fcc273168a1fc3d008d02ba2bc1dabb347ad26b3318609293a7200a30004f1a4906098086924d1806269342ceaec6347cab0849008305e8a6de46125e25798def589a4ea603040391670831ea001063f5962a9dda50712659c4c0450759c1973eb00e155c018e98412c4a1070018ffc431ef57198295829624dd2c14a46e32162958080077e2f495bf101c42b9db22930866ebcc2ccd0ff5ab33ad50feca761f91e46fb402edd701fdd83fcb12fed87f60777f6048130e3f2c4b9f68c017614162709ca7f9624261c0263080b51180f8a8e3040113c40884ef89a8a81ccdec4411f99b300669433ebca1b79ac04c51120df00e44572309c59f5fa4e923332d2b8087b46b14e0ca37d462616004907a93284041af04fa2bca0d7feb0f51920a984fce0ef99bf443c788530e2ca65301810a994ae767985c60a1072e78f19415cfc8049b26acccd419373d8490fcf6107a52b03178806089e86f05fa15e4526114a40018929ec598261c6121c640509ff23b1430f62c1b0964098f4425b1405ac193452e397b164d9064d935670641a) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1c3 : Impossible (Green19FastPair.pair 1) (permitted 1) [8, 3, 174] 0x4000000000000000000000000000000000000000010aa100000000000000000000000000000000000004011110040000000000000000808000004000000010ae6f7 :=
  replay_sound (decode := readAt 0x11087e834a87fc24649201200429c9e4414f44cd2b4c01538a804d8495bc8a287f016413d20070011922279915983405a4704c07366029c415bdc4282f681b8928d9ac3bf738d2ae1b25ed1c494d09588c27007e6cc6a1022716c73890b4021e5ea77e821008842b91978eb572846fe82855be2e8d99b0f88d5ac1a30583e226ee97379d6583ee0632cacfad60806a400c4350c4d99c03631a0d702a04de54987d9003f3954ae01af28c1234ade9c844579e4210f8402f32519f2db33a14218029adc44c0e56f2c422b793bca3b1104395bd46467040363904288ade52c352b850a609446f2915088aef07a07337002d4685f2480c43158e1a81aab210622470802d3b833155f7a5581f52e5b8b6d3674281a10cb04a245e4c1810122f2600302a16236c83ea01a172b204b0b2b148bf9055e10f01dae54845f9967cbd4b9a81a6cc671b1f01ef0c7810314a8156c50b00c1470801a3a10166600a128b46a4c2cb8509815411ac771438028700ec2812dd4054fe1c030210700ccfcc6588858d6222c521fc51bf61d743f90b0c5988b488b51c586423b164a005938593884e444d527a79c1372182135521d387d3924d52120cf20b00782c9ab9a6d980d50a89613f09f8041f3e082782a77c6fdb95c01059a09ee050839e4b3110fe908e50568b310b50db9020b3e14301b213558a4b467005f06a5c0a67e0d202c76a4872a402f6272f0290a0fde4706a2dbe6c88c10bcdd18496940078963644ec7b11c614c52fa7a88b874b9885cc46056e422a10adf0d4b456e424c1f586225a3470178bb2c44153882e503133c2a9411a67e460fb92571a2b2612c9875877ac852d61b89ab8530425a588442c6076161062a490b11a450490ce2fa126a5385694e0d42032ea87fe1616560c56106387159059ab234db4e5009688b31b8121235803c7e080c2c0283c31ec1003050d844bd401811f561f56b34008ade700b46245f8c422b78cc08400520c5021cd98b300d1958484556a737236dd45537e00856121a9c56129ac642a) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1c4 : Impossible (Green19FastPair.pair 1) (permitted 1) [10, 3, 174] 0x4000000000000000000000000000000000000000040aa04000000000000000000000000000000000004001111000400000000000000100400000400000040ab13f7 :=
  replay_sound (decode := readAt 0x19e7a0c2906be28a8747273028b03c84c1093630d6c0f5d02f66fd2213586fca484fe78e127485e4eb070a4d8c79f8283509ac37e5223e218326d90090c53d2029b7e90c4a7447304999f48c049101677a3e2351fbf306d488849f99087ae17e47933e3c789b00449126cd20e2026009004877622c25827ce4801cb72ef50262fda39c85e928908137ec0ad7517864f7eb81c01217bc9012a00900240566bf2404c0a301f91e409c43aeb7f073f32f13de71612005450e2159027148488e4222714983049215aee8c802429d1afb5a33a2f694cf9c9de8f87751fea286f3d40109fa323efd16f0c015ef8f5d0de22de1827ce4a398e401ac45bf21f09fcdaf2b35c45c736e429151e640148495c613e3936428033c80700396c87e79f9d523600e5a749b4acd0b49f9260c19c09e213812348e302e0070e9a332372710a6d0248227171e4929a4f48eedea13831470b8308444a8b1c2e433e456026eec2ced6cc54e324da1670242cf7abf29117ace334f721afc161acb63b92158bd4289606c4dc4b896bcde9c4b5e78690b6e69503725eab4bd35a5f956613cb82806e6d9229fdaf04c2430d2130255720ce792af50c40900d8a2060157250d425a7286bd8236f1c41645d89038e7c0057809e72c782f5f06460a76a70587b2e0d8578c8d88e5a4583e969ca1481c73f88ce9c17da5ac1d9aa9842302e17943c7cb351e3a6919678312f31820a4ed39a4581cfa5a39f0db8e7ce9673c4125aa2c2a739571e0c1f343a898734384b8d4160fa81301af58c4b529d645d57709aab21ca8acdaee67aa5b0729e3e31b8969ca969cb32cd6b5b32c60f1d7188bb36289c248a3109b0060e188f5ee502409392116b0ce14542455c10078e3c73051de013aaf2b9c81094125f93bff5a8f5a4c091539eba88004bc8aa8206783bb08aa840a13033f4c5c2a4ebd4dc311891e4023bf4ad81cfdd9e48371501420541f790318de5e8af5a0af89a8f7cbd62a8c8c1d61f4f793fc5c1e3be9ec141f26f48364f4c25548930d796eaadacf1ef4c49c025a624c0f954d54493b00167ef772070d6700143aa1bd36d677fd060298a9c962a1267f15498312d5f664db34a4797842cefe9c72909cecc449d16248fa7281d81093e4b9a9d2027207f9bfd1bcdcf0ce198a318802889272c968028ac30760561c8fcb5ab00650c4fe2c4815afda5117ca5cb81300e8c8be33f3304c2594cfbc84cf80a02390c93840d9021740745765407b85e4d4ad40601ddc3148031b8c87640bdfc8203b311fac1f036587262a8b6c1190646c607121c815af6b5ab63f2779894018281dee34881e4e161468569f26fc95ae0a4030fc80a34a1322a975449754e81bf93b85438fdc54ef26c2424df160f1f5a89390f1e8ef48e7e62efe4ac37e51d02f10315618493cebedd53f3ba30afdc23d75962af4b65c8049bfb5f9cd5e1b31c7dec5f1a6d095a44f1591f9466e1894ec527e493f4cf190772013690a76f5d6709c31c23cb12b0cf1e1615a8cd37723a7bfdd8c1c61439e3dd538561a7bc7d2bfe9b28e586c48e25b88e49561e9cc5620cd8ac4e22f1a93c8d60e18e590541e264d2190e428c1134b4c1e96aabce1ee47234e521633c972a5b0529b058150022b8f1d80e11198e4b06a57e42144aeef2a4e0f1c6897a8806e74b4e5605cd45ed373829eb960539604059631b1b0913a9059d83311915fd1231180605549860c1b01b93080a401157e46ceccdf900c788312a4707eea7307906247084c0c07fde4e11bf96005a8a4f206918019f9a1a) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1c5 : Impossible (Green19FastPair.pair 1) (permitted 1) [12, 3, 174] 0x4000000000000000000000000000000000000000100aa0100000000000000000000000000000000004000111100004000000000000020020000040000100aa447f7 :=
  replay_sound (decode := readAt 0x89b6ce6b405f44c34bd23e597a01c3445db173f8b287f3d4e11d1e320a9f3c6710429d2faf2103d5fd4b5211183e737fcb9a5a088840d5269cd1e43f21073f8b282e9c44b4e7e2302b7210a934fa68c3543f019358a2ba9017427008633038569f81caa02b74d38cb2dd1f7ece15b875c0165d1e320a49d0aa1c8823a0fe9da11ea96baa968adc514b481aa4934ec1f02434780b4a4ade639320010957fcaa4a08a243f110dea082a6209a72f5ad4d5260f80c11e49d300c6b534e9003af3c784407037aafde9843c79091880edd1d10c165d1eb0c60f3cdd1e81011cbc0e03f013b89909307ed58edd61f1a8e822abf239549f5ea0fb04f1e10bb14d52c848c42a4d390fc600b161292b798710fdf5e0000a002a6206085ea69ce8565931413803934e3af53427880e21bdc012c988f1e10c6214c8862c3183cf331d1e32078f91887611cb7ac1160e2028767151e27d678f18b1267822208b4b58136dd1584b4c513b13c684faf317de40f82404749e3d2d4852d134588204460e321539ff61486c46c07b560392e7f3add06444f4053478fb7266490dfa89868f347b630f78a5c005701c3a69dcffc8cfd0023123041dba45d34e314b893ba3ca598f7a3112ae7e8c0247452210300935a00c227a026a21817d290a2b50b172f849e24f28f90424e56f5301962f2cefe3b790476ea0a5d59ce71103c979768d44e16d3065b58a679612c82d3f226a4dcfeaad4b68df5e1532f2e24e56e0654a72ae5dd1e78f394879f5eb8c9cf3a730003f863e49c654a72ae5d718337d78556dbaefaf080823887e23909939fe532679670c9de9d2e1ccade1281a862d0f43fb4ff0d477930043f95a04cc123806281330b4ee0cc1a90d6f929a773f983137dd1ee7f4dbba3d74ea44024a070c7d57a20048819b469182c91bf12a650543fda3990feae884cdb6eaaccb8cbee2085c253003024e00891716522f5edb1ba3c6a9c) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1c6 : Impossible (Green19FastPair.pair 1) (permitted 1) [14, 3, 174] 0x4000000000000000000000000000000000000000400aa004000000000000000000000000000000004000011110000040000000000004001000004000400aa1117f7 :=
  replay_sound (decode := readAt 0x268fb3413e18dfb00e13751f609f3929abe010f1f68af3821f9ec210f95bf022b9d96e258b3ce09e5236e3f7948d9a3c4307e287fc16eb208a1cd1f86ca1f86d4084314ca422ffafe50121a6f4c10e35f3abde07773e7a6f07c74477c602f01578250a8cbe91fe642b6b4803a4b272d3afc2b02fcb40855356d721c2a7947a520932283834dc61e16121c08733fe11971539dde73e11c06076000cbe4827fad213e66070c7e7c69383c39185f7cf8c20a39f3367840307002a5fb0eb8882c3ae9abc304f9ea22c41a6a68f786f0c13f1ff473b9fce4801787d95bc0092600112e90052fe600a418f3941e1002a0f53d984dd218784dff989b0af4e1244b753819c01d7e1550403921005b0e009da7a89bd18e037d6729bf6a0f236030659bececd9e6e7f384dd5354b38fb4d413e7248af1f64271f7f695bd213c5ab9c7dfb11e016120021d44843bad347b720bf5e6dca6bbac73e663d80242718fa33daf99484153a42dac31e00cf3e15b5803aec8150759343fe36f39d9d44038a5c09e6f8d41005419e600e52f0712ba81cdafa6cafea201c21778f3db5a15d418ac9e52144dad201410072d0039f5ec30e6f76d69a98fd3501238c410de68f32562850e147a235cdab6026f75b9781fa5051aca59c8ec1f347eeab0ce109618cb116b4bc2ac05d7859ec9e56bd70b9fe82b7b33446b5b7560fb9415bdd9f3b51e9e0b0e8995bd79eb232cade1148192b2c3347ac826be1dc3601faa051ff5d6f64feaee92a2a0ab0179ea257abcc00dc2b8518e9c7875d9a984130ae140a315551e7ac515ab3c31cac55024cb43784bcc79eb4c5a65c4dcb07e6d3050f40f6103b14d687878e28f0803d3f6bec4c0c403287955d0608e8d89b41931435eb62302434624a6aa4d212689ec2100e335f2d0c79d8ae5a26ce01f1832ea8a9c250499eb81fb785602835663cb522ae7002315d065611f988045380d0bc03f113508c960fa41222c1f11e60f883c77113e22d2ae713dfb113ad796fef0027c30178cdc54e70cdf2d13673001941d2608b796a468bf64cb36240326d2af86bc79f40c24e3ac209b4d449493511c13712b5c04d4e676cd097dd9a01c908727116009865a9063ceb0f8471a1df1806157cc3826662a7c0e5e02fba10ef7e4929c000ad264d90251d21b1cadc662949cf6c604526e360ebe777bc76dace6124261373abde5b267b2071539801c5867e774656faa4ade51b1cc512a9284aa6b5c54ed2b1527baab2b7b11ffbc5619d12c21f601f7462ad09b3366610021d7ced64c8e73001ea0533c6470fa89d4cc0ec5d1e2ab0cadee14abf4bc5c651c52422544c0d06bef80023b9603aa54c908e7f38f5f235845ca5ee7f01c41a) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1c7 : Impossible (Green19FastPair.pair 1) (permitted 1) [16, 3, 174] 0x4000000000000000000000000000000000000001000aa00100000000000000000000000000000004000001111000000400000000000800080000401000aa04457f7 :=
  replay_sound (decode := readAt 0xac43f584010196004eeb3e30044d6325274d8834600a09405815597b0949d378a16772c00540fc4a71040156a7b801b32ff7a682c0140286b7351014a8e18a9bc29005845bbc33cd4e9b020c50034704620ce2143c11436bb1022a883480fe2c86168820023ef0486f006b2380ae17bed1593969569325849c8143c04f329998842d70c4a57104014308bc400a5a6d14029671c1a8407d145b551bb6a100f6791c5a2837804be800ca8dc00e98f1178403abccd88be47019e9ac10e128188b828a8dd62b493c7b8e289d69b618913dc70800a09544e0280657d45e2a65a659c41546eb442a74d64ef5b6d1db9c9c029c18a2045961ac52032d2a2c18ad2a0954d8d526e4612e004c2146284aa4c229c8df100a51e29699618876a8b14e2126d62a672dd286a2a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1c8 : Impossible (Green19FastPair.pair 1) (permitted 1) [18, 3, 174] 0x4000000000000000000000000000000000000004000aa0004000000000000000000000000000004000000111100000004000000000100004000044000aa011157f7 :=
  replay_sound (decode := readAt 0x181542021275987089222b287f4939afc8081be21c268ffa4430618821546e30935138010121dc4ce2003eac89369fc83063c6377e50311ab24300613fac069f99d0c4b86ddf9447ab8874d8b36ddd77a1c3b836234fc05e008c08626b7d78c2490a187d667980a37504217f98071c4e9062c339baf84a1fc490961ff2d3f7e4aaea0821d18cd1e634fc640d1e70ad7a94c0d4add760fd4b2505e42b4858b9e50cfca2b86ced504596195bd458600450c84e1d72ec09c2b973f4e15a8d9c2a0029f0aa51e44a9581085969fbc21c2b5ea609b02cfe0cacc30273c2e68935805568d84b0a228b4fe919f34e47913093e752a7384b02d3f5940161d9fc2cf10872fbcb7e71870f212c35f6faf41a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k1 : Impossible (Green19FastPair.pair 1) (permitted 1) [3, 174] 0x4000000000000000000000000000000000000000000aa000000000000000000000000000000000000000011110000000000000000000000000004000000000002a7 :=
  branch 4 j1k1c1 (branch 6 j1k1c2 (branch 8 j1k1c3 (branch 10 j1k1c4 (branch 12 j1k1c5 (branch 14 j1k1c6 (branch 16 j1k1c7 (branch 18 j1k1c8 (leaf 156 2 (by decide) (by rfl)))))))))



theorem j1k1checked : Green19MirrorVerifier.impossible 1 (Green19MirrorVerifier.seedRed 1 1) (Green19MirrorVerifier.seedBlue 1 1) := toMirror j1k1


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k8 : Impossible (Green19FastPair.pair 8) (permitted 8) [1, 24, 174] 0x40000000000000000000000000000000000001000102810001000000000000000000000000040000000400110004000000040000008080809000502810004438549 :=
  replay_sound (decode := readAt 0x2ca80113bd048281bd3202427da95f4960011d81480081bbf3030948402e11e5c1063a041bd27795c0a530412005889cb89c532a508204052170b2a4697dc69834228657733f84c2097864f5c5bd8000943af94c161ca60249e3fe01d48f1de3e82433ca25f7245acfd83ff84e00b7ac002001c3407dc010825774ffd3270dc277b884170d8d277802147ff91680103eb0b050201c2778854c22c9e66556d656610e012549595656001c408bc4692640d1f998e2501c0fcb1c7d190ca94432b020e0e280b51c50df6169bb10504442d840882595288037931780411a1ae013802dba105b00106760800bfe900a8adb00c241332e2cec2d5260ad9bd6f501bc6304b5332988b6b10409ae580a12f1a707130fb9a01a60056cfbbb6640b78ba595e3d165422835e2d92a0ec4dddb203838f0100e622ced09033d9efd69404072d9be5c294d9446faa033b197d056e463a4afbbaafb36ea56eeb6c9c1cf2246838be401fa386d7d82f9519d85ab8ae231c12e2b3f3862833e03e36ef38028a6f7cebbc0cf1f5c427c75d834b5f230a6effa75d08416170163e21d6e0b8528234111d04845372778d30c4200a6f04943133aecd6ef10782266d9c02c2da64a790e1c0e09c370a3ffe0170b1a77a981e010e65fe11c329c0d524fb8a02e4003821017ad8b123b821694e14038304c408100bcc42805ea069c02834e1100e73840342282fa4a107913821e5e9611440f2374b67621518eb51e439ff601900a4ee04181b01713849b154ffa930180404c007a91cf281b107608f212e3c179d2d24e103188458076a210e221438b81c2980e1200a47142426eb8ae270972c4c41a88e2561220e292f81007076847de3ec2d09250a60392397b9289ce05e0c7180e487970a8025c4eb854ff18c270e684249600871dc69088453c00215a0085253d487a06953ff021d493fe570307201450844172a4268301efe434b8042b19020036499820161c4388020227515a4e38428e2b4ad206580050e1021751d013dccca8bb300a2904834cc41c58c0034a150003b8ce0503874cd281dda58c132a50d1495eadcb3082714416dcc6e201789054ffd819542a) 11 0 _ _ (by decide +kernel)



theorem j1k8checked : Green19MirrorVerifier.impossible 8 (Green19MirrorVerifier.seedRed 1 8) (Green19MirrorVerifier.seedBlue 1 8) := toMirror j1k8


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k10 : Impossible (Green19FastPair.pair 10) (permitted 10) [1, 30, 174] 0x40000000000000000000000000000000000040000402804000040000000000000000000040000000004000110000400000000040040140401402c04000110381509 :=
  replay_sound (decode := readAt 0x485e10bc58ecd06fcb314ceb346759dfc25021f2600fbe65034018b0e3ef4040c372800d0dbceb511d500d3b67cd41160232a6e433c400c37e1198cf04827081bf0037c6f376872104e1083bd3c80955d81b439c84236536c8b43b0ded0e400c3719b5813c971e9d020ca6da9c04041e3687f14d59d26e5518555e723039019d8c0efa5a3a0182ca85b74af1c0181d9c40016b3b4678181d913529d9509b59a6223137701166d1d986235d9a4d9c24fe648719dd136542d847150e4c180299863a43e108ba64893632cb726e5f216807283adcc16bea84046af70e0339ea70c0ee09b29cc31cf6caa16fa3386e32aa881f2cddcc41412c0b64169237c85a3035d1d0b5efe5e59351f701a6b88e416ad12c2684b9a04e3e85ab3c349b7821b49e90920549a0ca42e2871f640b72781dc9b955b5957258e98d00ce4aa03cb3d42d60269961b29877f29999ccce69fc45620a1540f16619431788bdc5b2545a4827223318ca66c0cd1f8b3389ee51b032abb03685c18cc9a) 10 0 _ _ (by decide +kernel)



theorem j1k10checked : Green19MirrorVerifier.impossible 10 (Green19MirrorVerifier.seedRed 1 10) (Green19MirrorVerifier.seedBlue 1 10) := toMirror j1k10


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k12 : Impossible (Green19FastPair.pair 12) (permitted 12) [1, 36, 174] 0x40000000000000000000000000000000001000001002801000001000000000000000040000000000040000110000040000000001240201202a01400004403805409 :=
  replay_sound (decode := readAt 0x9a268bc40ab04fbc06720a70a01b3c12773b4929bf00ed350d4d11f425d79ec0dd79932d1675e8467ec1dc1a268134748fe38c426c06df217bdde92eacde802d008cf7d490542410216c1005a05e3e2f93e26f774e7e9378e22b6c12a827de1a2ae465aec89a6ca0276dad09c3043a00ba0670c68bd237aa6cfea70f52200715717bc3a71102f34285b749ce293a7ec03e069270c6685c25d5676890e8dc8fbded883061f691891830fb308cf6943af0cf6d22b4c11ed9f1e15e8af1f13408567899a1e2f1fa6581bc7e997883c61da64ccf678a330127a1d967a1825ba8ce4d9e34c9cc77380b7623975e0269c4298ec7d83d95e626c3a06866ebccae3c2460f964e83c01bdc365b40192c004b6dd4ca652f00a644486306d106d67309aa5c4d278f8d2cd8a84dd7c6137d55b5c025739880d14a66e86dceae7244257cf120e4afdfb204d9e264078a4f1a35084264041a2f1f108085e8d6f18359b14f93fd51d802532297bc998314df45d0616e405ac99e4c8c4640c5240911da9acf9e8b96897ace302d046389de024093a72056dd6a90bc32893c21810a1d6ceb78630ed7625ae7d44967d9c60c9287384d6b56d6d1ba084cf22cec3610c30522ce20c127d93b404efe8cf33229daa5d93f7a5a831c1ac01a3db4b888c46aaf3901809da027ec1ccc8407080fd8863a42259a910ca44429160e0ced2005f36f236e0c3fe3f7236e0ced616444f4b8ae0f45ca669cb403b585bdb3f72ccad9a72d356304e0ced207157067153de9715c19db549decc01a72af8442da760242fb38ed809d84dcdd9664293b9a6b6d4bc25ab674b37640685f1b5b56fc0b7aded85cccdd7b6153a710c4f2edf1a602f0d52758402e4188123c59389e605d74059c37aa1181a7322be4e98726bc00e400d666827488274056dc1a56c1b20c76d42b4fd0d443e96cb10e4fde7ccd9e340b8a862189841826ac5d84316261fc315c03100d5c502852d784fa4a0361cc12045d843091dc19d64091ccc831c150ad3f4353e66cf18251a49d3800c543b71d77710e4219d90d3e1c6ba01ca000197ac038e25ba33c0ff504e66ba34f181ef005b0a0784a86a6bdf2c400e21832fd93b49543f44032d8034b103076c59e00023f36d6d6d75e4ec48e9bf8811b003ca24d37140cb7865bfa469135d6d6006221c6df0149864093875b78ea9470a799a64079c49841890708a04427356224b0183ac135003f5f9991ed42d40cd529a8a073c2f0cd540f02302329911d9c408c6908cf640f023205a64c10ed6064229182c243c455467388ab02331569d684c1f10bc6408cf55821d78c3883c60154408460afdf3241009a008b247b3c4d19e545344c1855406da24c07443b781b8e1b3b7558340a74d9a2e0c0688c31a2e0c144a1148c2284788ab3880223d201dabbfcf4551544084080a99e4078cd367ac4d380086213c4450068279036084c08468055408347c0c8cc85760edead5793c428842788f8800c5b42a2689082d08f93000b579382cf6f8e1e1c05738c002d1188569ea4109448c8ec093b6f0810e49fde02826c711828ca4ed21901809190d446df6886dc01694faf10120088009d3e2a77b11244260ccb06aaf1020c468c80004802052b4844d629d12127402374d06880d40015624bd6e80226a329114912c88004303a9a9093ca20688ca9eb8b815260043053b69f1741f14cdf469f3428026c026d2b42f0101b42a6b029ca08400627c99bd20c42880194d16940384c14012065400921e788622c15ecc48d8432a) 13 0 _ _ (by decide +kernel)



theorem j1k12checked : Green19MirrorVerifier.impossible 12 (Green19MirrorVerifier.seedRed 1 12) (Green19MirrorVerifier.seedBlue 1 12) := toMirror j1k12


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k14 : Impossible (Green19FastPair.pair 14) (permitted 14) [1, 42, 174] 0x40000000000000000000000000000000040000004002800400000040000000000040000000000000400000110000004000040001004442900440400110038015009 :=
  replay_sound (decode := readAt 0x361f500def1f42fdb77c023fa79d0b47e468f430860c8e30e1e39ce49c021338b390cb694003bd98c9d21bf664d84c026ef5be09810502144fe305d51750143d611c64d934cec74f68f6763a7b479dd0f05e8782da3ce31e3fe2fb78fdc2015d0cac9a994903acfc25fae81af1fd759d959386341489bce403878165f0829c956909f9084d8eb8ce4b5c977d35b084b33e48b6e2f25600b0615735c80c1c54c2d116c593fd0b63db2f9dbaea3a1e36114e1882b382d01f9b178b942193853629c031c05b0646c8008fc96cbe105ba64a705a07162c191b216468b9358ad9660597f25a6dc9c11331c36e8d34366a66237a86f5426000c804a50e1b866298ad400b40926ddf61694e10b1a624f3a0d90a0180b429e26168470d437a80575a01502d300a68290b5669c9d6c558c682908ad384f9dc2005264c9e9854c2373e4a16a87ac0385ff8ecee742193c338ecec96219e3602db15631ac84) 11 0 _ _ (by decide +kernel)



theorem j1k14checked : Green19MirrorVerifier.impossible 14 (Green19MirrorVerifier.seedRed 1 14) (Green19MirrorVerifier.seedBlue 1 14) := toMirror j1k14


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k15 : Impossible (Green19FastPair.pair 15) (permitted 15) [1, 45, 174] 0x400000000000000000000000000000002000000080028002000000080000000010000000000000010000001100000010080000002000a10080004008800e0c2a189 :=
  replay_sound (decode := readAt 0x671a21cc682d0a591bc2f0852c8d00713f43ce01904d03a8e235c38b46221c31ba01a806ae1684efa880205b76d4606374b301a3bb8018b97d60f6ff52ac0c9a84bb85255d049fb700228b88801414d57003ace34438f2d05a01414a8aaec756140646c29c3ab0a00f23a8622413434c9f186598ea36c41186598ebcaccbd70dfac1c24e7ed5b47be23c3018eaf5c35c38b5caa3deab8fdc160f873a3250c7004515a185a6ae10610a30585136aec754df8e2c8c0a26892054984503182525c2f50c5eb75401a44391a8a4b18f31dc148838895c028310a4312860f440f44186184fb6ca9c215511a894b1ae0a4429624db3a318050621486250c307a307a51fb60e0a8c602a9bb9806e2aa0d618e46c39cd95294a161887a3cf0a761e87214c4bac685943095c8aaead6e82402ae656a1bb8070dc150a72f95350ea14c63cc6a0957bacaa8249310ab90198311d5c11438ea80c035a807eb8334d6a18e0934a86d7b1d5e9803211c03e684753792847da8061c0c60c188938d44921e724c0304d08926f880708307a22886d5b10fa5b504194110dab620d62c3d99a64d0ded652898ed3b10062824ca66ca0866cfa008702a70021f1c031191140c6c5b8348c441caec4a86a085e97a02320abc02f434a5584010c20415434c110d69403045031b16f2cbd50e10b989a08a0c25e801881e4fa30c4d8020d62c317262283094b7841a64346d00649a5694314346013da96a309968b60a80300b087e8c0505532ba9c7ec1530a1490d38c1860a8c8871a658e1a8b825c14034759fa3c9d94ecd845471404e601a20973d4717003fa8718d093d2c4903748d411f99c7086173a95d3a710929818e12e0e1b7a6a1c34047937799f333865879f8611e68435aa3dd37570ea189ec93996a66149497770668b606fbd8f230988674dbe052746536edf71d4fdf877b1d618e28f537dd0c46884a18c124c054a510a543441968466280a82a6682a669d0488d16fc153f4a52966ed431d6211c475124e3e67ee005ff544884030a91c5abf40c3d03425a0662e244c04e388ea317328790c46113068893f4cd5049bd705154055a00e10cab4e326d297110dd6a358d67ea8a02c34c62f33e433a19da0c50d1d46543684e50da0e11a4940170e00860625001c862a00d18329fa068ca229a070a6a9a04540cbc181287b4001ea80502142007a07aa3694d0d50e2d0c625de69e8879f66ff9f614d52e884372aa22a42628d4423fa21d6ba7eeb471738b81187583fbb84d3cc9960048998a28523ecfd38c2847551438e61bb50c75465451d6251fa3277c60c22cf684c37fc82d0981c7027f0623a801fcc1e55ff9cf2a7bc8fe0fb9860d14fba804f7c8852e251022e370ea388c30f46114d4efe7365711c1ea9a058311c253be0628290a4a1c69d87a715779bd48046807015295c00f56138049402860a4a1c7f10f4abae2a092340fc6202a7f39c0145ac716c46203d8829a8a0f5bd282908b9155c02435c429a06b88e386c7188e5c46dc4750c429886003aa3f882b019580caf8188ca686230954cd05a4157ab7b965438791d4311209996a391c02244a379a007c1799c8c31897794a5298249be3ae145c06f6b69094343d6aa0c44443a4acaddd4a4a3aa52a28635063e68ea307ab6a8ab6f9a18c1218f9a3a8c2548871269775aa824318d6e4dbc12a28eb81bbeedca189773763503561e660c18a8a3cc31be59518fd9995c4ca8cd01b55580aad029c3d6ae8842c626f3221f0958c795fe4e799be03abe2306298e090c70517629c533431c131a824d405374eb3391b82378d50d07b5001ccc2f450e1ca7b7eb23390d78cf4620d70cf30a635bcccd27d6837c6330215e4e71021c048b0c435c3d19c30c22c707480443b4d0814702553181a5f08d187ecca72cd09405203e270d1f286212cdf0371593d68abe1898b1943e2651f0ca19f0ca6862b5066730f4350a6b5545f10c464f7e6a8319be168f1dab14310b4315ab87224c499f3ff53d0e4316cfe0308c23c230ac0d2d8034880619a22cf1016bc434305ac0c1568401aeaf5695d8c16abb62380730312618094bee9a52eba32a00629a18881a8db6eb2aa8c401c9083513001cb4a1c880501a8c9eb55243d91e7374b756535ecd5eb0c294a6de8ca49be0515652b554513565292a1b5a6b9250191ec0ff37e6b2948698c6b6947233ffda0a6bcdca44006307ef16ec6818521eca983708608031a405d5456cf9ede35f356df1a4e01c23478a43484b2a7d6a0077a20001145f8a9ff50cac45d72928607bfdcea8ad28a04e894968a25118096d752f557f32544122787370a6b5a995a254539ba11d81b03ea443978852d50970f3d91995013b9458251af34d4349ea607bec4953b49da4e1c85292dc00cc0a5aa80c14521481b4006b94521221486e5a16d632d235ca29091a3606418147c14f064a85a810a2152a0612f9420c14dcc0c2d897ca2e4438050ca149a8816b17d099a65a8e556932010c763b694d3e6143b57c316d654862668069e107051ce012104bea113ace3deb399e99023f1de5cb642fd31e6a1124e55a637a64b613c257a896dea8a3d81e128895dac071025500306682) 11 0 _ _ (by decide +kernel)



theorem j1k15checked : Green19MirrorVerifier.impossible 15 (Green19MirrorVerifier.seedRed 1 15) (Green19MirrorVerifier.seedBlue 1 15) := toMirror j1k15


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k16 : Impossible (Green19FastPair.pair 16) (permitted 16) [1, 48, 174] 0x400000000000000000000000000000010000000100028001000000010000000400000000000000040000001100000014000000180028001c0008404400380054009 :=
  replay_sound (decode := readAt 0x279761bedccbc91524951008440208004157d4d143d486c808a85431e5d86f07f288a86f767970038b1e62880d793fc55356572b30c06c236d68d5124500bca88019061ba550c269e5ed19986e8cd25f13c2a9530d360301b015179ca4e5732a2452dbcd6b6ca2001900add283ce797154f2e21e5f3581bc3ce454dc9e5c2004016aa86036ad8251266373bd26723994889337965ce990f68ac42b7884878e0112526a2112109a51d3daa2939034209639988928419128ccf2f273238cc93922c828641a5008655c1a489800602020654a18f2fbc907cec290cb4a5c9904002732908797fd6ada727972365894b873cbb03d8fd5c4a006101ecbb2927223f9b90a2108e14441523f900d862813c4004abf1d6e1e5dbd224215c405c54d8a4f36f19b1c5e239908add72d3462213501314e4d108f2f314936b2884af59123c7d19224704014a4b211321014ac84200442a28f2e9a9e5cf2f51551e5c61927240a86284204a8011b9022e2509500a2ae3d55908879718215c4f2e12deb854210044abdd8874d489228f2e914a0022f7d415a4055b7bb2aa52450ebceb19e5ca92649a4400555b15520351e5c80035e8bf6d69440742e82b2901004980dab616f92225f496d81a79712a19c9648a8412a19bd12a40a11bce8623cd28837ba36cfab7a400300a5574c704c4a90245e2135436414900d1190aafda1c4c87803ab90f28854908e2ea79700403cb90309baeeb7cfeaca70064a40316344a9155ce9bc109d32141103cb8c32490c509128c91432922214ed71054bce50053030541de00a855f2f6e8a00b036115937d86064182028e225f00c4e009d321e12fb030139004a486a8bd0864919a540011add6d44b0585e4691a49186918bd4202be97d623030046950151be910ab07a9080c84a29565d9600bc25f233853031a028628657702882732114c0cab05035481c4672098165de40dd58800de92751882f918150f46596f918a10400a3544be579054429480154069b2) 11 0 _ _ (by decide +kernel)



theorem j1k16checked : Green19MirrorVerifier.impossible 16 (Green19MirrorVerifier.seedRed 1 16) (Green19MirrorVerifier.seedBlue 1 16) := toMirror j1k16


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k18 : Impossible (Green19FastPair.pair 18) (permitted 18) [1, 54, 174] 0x40000000000000000000000000000040000000040002800040000000040040000000000000000040000000110040000040040042801040040041510003800150009 :=
  replay_sound (decode := readAt 0xd23e1162fac20c5523c440c0a79a8b0593a47a5378e29bc70310ac5ef24eb78cdd52fe13c02a062279b46de52d391cbc540d4580e13d1d23d45a4788b29bd79e7205782c8942732410568a7232a183d40209b57988b91e500a6a715502ab581f791a040b523163756a338ed198c42be2ed6b0119c20c606a60374e18e108910a6f6708214314a6f6a79c20852148f9764512452f46ab7dd9b6ad18ce26a9f9045820129471a57c71c5254f4317184a93921185848461025d3801c6400c8cb2d4ff04e7c60681ef58c529836b000c2bef00318064380149f646094a43a0210408b21228c2110094a6a8e3874d520640ae6721206f7623fd2da66e42201a70026526e9c20cb744280482ac12383e869ac6a1010d320505f231cd4d0a2ea958de508658e914795990a8520c974610810d558c9746a43882ec47e0e6721ac7908430e3c40b38418c41a) 10 0 _ _ (by decide +kernel)



theorem j1k18checked : Green19MirrorVerifier.impossible 18 (Green19MirrorVerifier.seedRed 1 18) (Green19MirrorVerifier.seedBlue 1 18) := toMirror j1k18


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k20 : Impossible (Green19FastPair.pair 20) (permitted 20) [1, 60, 174] 0x40000000000000000000000000001000000000100002800010000000041000000000000000000400000001110000000104002a00012000020004640038000540009 :=
  replay_sound (decode := readAt 0x979c094a600c04d4300af8c8301be4724602e1e70b1722531a2916f5436d390b9245c900a1d774aa0110ceaa6a8888690c1182a90919700a05db1b1d8a3f0589b76c05425e53008f9c9792c8951d2e94d99f92c20af9ea164a70fa164a71000034d50a980150c8662b4a65590019750fc9f2b8827e03e56d013d0b9b08081006007b000b89da480a1bb024760a00960940427d26a2e204cfcae2b68c914dc6937037006148341500338045382a9ae4240a0201e8444dc1632d0920072a794048c70c706773b7005c683a8c9792c27948ddfb98072a7079a0c5a64e9ca0c328abd984429003927f37b21992195e501230072559003865170144d455e24b8ae345030030545590a4e09b10f831c91945c0107007a89a0752447348e7f6a13424ab1304d4a6666a074c4f4808c134c0a66f79c6549403ec04861192500500462000a39306f742435e3138c30f75333101230050040306a9898c43f20c0860189180f974684cec6c961ece66791a1006333e89935c7d087258fa07fa93eb3200931a8ef7539e9ef6ea918028c0ebfa301538b89a2688c10c520cc485af49ba2a124e487d84657c3e3009d9a067bad722e260003720641179ed71a0e48bd00c1b501a8b012667eea7595c64c78c97ba995182308920acd8179c09486124c1a2100dd3060cf2f3afa94c02a9c6a0f99efe010fac484004be9c448441a355d0092f7dbb2e29f14e0ec223707815520212cef1d126a90245a1ae41f4e92b8bda491cc994875957167624ef20ec1f6bc271d3e23a40af4484063a02ecabe85b28114eca43c603bb8d6d09f99841fa00416af2009c928c6180ee09b2) 11 0 _ _ (by decide +kernel)



theorem j1k20checked : Green19MirrorVerifier.impossible 20 (Green19MirrorVerifier.seedRed 1 20) (Green19MirrorVerifier.seedBlue 1 20) := toMirror j1k20


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k21 : Impossible (Green19FastPair.pair 21) (permitted 21) [1, 63, 174] 0x400000000000000000000000000080000000002000028000080000010002000000000000000010000002001100000080010a00002000000000224010e0180a80c09 :=
  replay_sound (decode := readAt 0x3702b534d02b55dc68912803882b519704d4a08677b751826bdb61d0e65ddeea967533332d090c310698a90505001eddd51228282135362a304d61edba1d64d50db000083045cdac810210cb8310c7803098486189c60021032808672221ec48004667f03a804029a219500bc13e62153db856f6c4b8830c134a84b8830c134a91ae91f856c097283acd2541edc2b3801947ee5075941edc2ba80d0001b81d20486f94fd518c24d281719a28fb203a16a9aeef0805342d0b40201d781d0226d61284a16b6a16c2d02d10b627b483fec94df60b7457d5b522d922d920394b6d419784a575e7d9b26469b4ea3034e10491d2f5f6480e4486bc2d3c5b260db2a480544c8ca585a86e40b441464918d1ce313b322af8047250aa18d2cfcbce601bb01a1c65c10fe32377f6b26023aa6c4f179e22c7963ee8f64ca0065082a14a485b3c9c4c98d1d7189a85a3ec80eadbdf5076208092d9bc4ae179505fe529216cf31893263401970130e25c402841ff54903742ee369a8e1ae2282d684d08cb84de759931a32e225990e7218d19749cec86348d723bb53982d922222907420b42d9119202938d0b620b4017402a6bcc62087c067f7d06209008700818c4e857c4a03a68852a8e286e40b405081464838231a46425000b400b4023c9a339ec2d0c4c50481c76a0fa24790911d6437347fe89b206286e8538d1ffa3cf3005c418a9219a5da5d25c4ef93e57205aa8a3342873c7d930d38c0b615d2277c9d1f53be619a19761b2197297492a70e616a8009a11eaa440181ae55b82d90013423d6400c091983a10c80ef3142af89b237dd4189fc4fe44e26d0b71971970075c0007197041aee9e78d8a27e26d0b71971970113f21b9db9551d8472eee4e74a574302d6a6b187c2580a408021a90720101c9416a0a6c63111cac06ef8eb994d0b4020aab49b843d29b1e674943496c5b12e4a0b541058e654184c05a52016c9ce8120d2b88e2c49400ca8808c569092024544a61640b4414025a0846310122dab89b1d8482404d2580122674929ada00692b087a1e9404806b65e4a061205e73869f2019480832a45b2acd699006278656a883165519e20b2b84c397d6caa4014132a028130c850cc2700b48ba032a85db8a0ccf1a6a9d308054d028359926ee2c4e2ac0074823018931069e153635d035e677fa2446ea8c16dca9807201ec47b4050a2a6849a2612d896ff820b58528a43b04cce714b6242be11c220d247ce100dd50492d546009d6824a8280037d4d0c40d52c97831011d51a988d4d23e60d9a86789821759848193ea9392985328d5db50c40e048ea00b3b80d6d4c47b650f48fc4b50058624ea97c2980b0d6d4d87c611024021ffde151109d274fd88718b1721489e923a0ba14dc1845ad5fe02d31c078199820911153d4839894b8640438c1d017daca1512bec290d0f900585d090298e03d09c42414f95e3604f3c90a8c8500cb98a4087fc94b7a6792d73c84388e016c55372a208055a28154c58ac2a49633147d1da889f5499849c60ed4209b50826ce399802bd45e9623e75f4b11f389ad88825ea11c9d2c47ce100a0091a00c5f59925c018b882010489c5c62fb04348905e925f319c055b22b136aa9c19801826f2b80de6ef2f00c1346d8f9c4de5481f389b1efc0733048ad272fa7195145c92e5ed426b3304530ca84512e912a99848248038249260b18948908e212000e083886128340382336984dc985883bf42864038d42bc8c7f2c0058ccbd820ed0c4add484d1f40918209999018fa9181081a91c61235080086184080e981a84000350b1c4512a30211415302c0731c602ba02b5195123a44a00a820233f2ced8c05501a83a18111a0086243e75085e200204313159f90218b0802ce8865510c0101679806123b10717326cf160241c5e7d3005034a9adffcb0a4002d2eca0af9d41887d134423b843894913441b6abf98ea8424445a826e40951821c5df174ea84a8c936a1025d4e08411585ec20fb3a6a12a3957f325b6c4b3cf09eeda270901c282ba8040021810afaecd28e3e7037a4e3c969533aca8716b5084845f4450741352317d50811858bdd438813395963ac350cce56418aa181fc8204ce558e5679ff33cf9540675239857d1395fe443175a907e6613055a2581e3a79ef5cc009dce98200c12c58eb7f7cc8f2a07a415208e2258b7f7cc944159490a30a508ec85a16800ad7162482179018913c686241562d40b400b6e962481a60928062616e06724043ad88d6005b269254ab94e13fc941688a0a0068f2168f21e9000d25413b8e2002d102d0b400b42d0140c40ce4e2082069824a6268e4ec363ec8960fee41f0a5562589bd42d02551142d32660288e9884b53a4e0b6515ab91148a16a4311d85fc3882aabd7fd85c4ff09c52ac911432023a62382d904550679dc4005601c1670b545bd44d6665538b59071012921089271fdc8008d0b64d21f9514e486c32362771fb42dd27f9dc402e791a49c4c85a04cb14808a10f11566091896ed0a46d56084485b90f0a0b6d110b084e7905ee6378908f5824562bb13d404a6258800a5961bc56610f452920a58c1e0013d462b040590e9ea1edc20540103db07c9014ae644e64155800540c743d88a100459ad562d560a31382b20c41693100b48805a52842294a108b208a5e8448c44145c45de6218a22260091567105bcc9ac8426a833ca1dae40937e66b33ca104d31f4610081913f51fc801810033ca0989060400cf2858b89fbb33582029280c4d12819c22cc2008a4992687b13449b4e1171d114c765e101500421e0450221b51240124423a44533f9b055ddd33e803ac9d2fa803a58222f7b1140139614d4e20e616e9f0049986a8) 12 0 _ _ (by decide +kernel)



theorem j1k21checked : Green19MirrorVerifier.impossible 21 (Green19MirrorVerifier.seedRed 1 21) (Green19MirrorVerifier.seedBlue 1 21) := toMirror j1k21


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k22 : Impossible (Green19FastPair.pair 22) (permitted 22) [1, 66, 174] 0x40000000000000000000000000040000000000400002800004000040000040000000000000004000040000110000400002c010040040000101104403c0001500009 :=
  replay_sound (decode := readAt 0x12e45542e776e7729ab82690b8a68a99c29cb9ac9ceee7722e4a7273316f3739bb508c239ddcee45d26c8308331da940cdd1a15c422175c6308e773bc7fc7d8994bca218c0d03c5073b89149885c20d73063060d50a19463b2132a90b239cd3f13c09f34fdeb28d2ee6a9805929192848c8c1653149086ba242168569f23ae876464c414d5c27d2831f489045bc64f7f2fe58433abc52ce7538830ed8220891ac5047ec184569329058a40663647372588f582297427360847024ab083e8470cba74879d40ffd833a4c09642040608a8043b09944438cce20522ce3119c34438abea084312318834e771160902d2d1017c09eb9dff59ba4403046e94b22cff015201821747ef20e8b21cd39c506de117a230beb9dc4511cee229dac405ff114694bd61cee219a282362073d17b0120384c69a5d8be110f372844592282670a913a1ec0a88aa8ccdbaa204beb9deed09c988a20ce4c0111cef310112240bb302a24c22ed2204638831baa0f114498834b114cc14c8ce3c2142a94fdc30459efc423960e4978431c08c81010a0065131c81a13420a9a8) 11 0 _ _ (by decide +kernel)



theorem j1k22checked : Green19MirrorVerifier.impossible 22 (Green19MirrorVerifier.seedRed 1 22) (Green19MirrorVerifier.seedBlue 1 22) := toMirror j1k22


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k24 : Impossible (Green19FastPair.pair 24) (permitted 24) [1, 72, 174] 0x4000000000000000000000000100000000000100000280000104000000000100000000000004100000000011100000280004900000800000c40040b800045400009 :=
  replay_sound (decode := readAt 0x13801e4a1e463bad8c50930d8270080c862440b63207ec4b10a294661621480ea214528c4ee159f245fa202a00c25e97a30d9c4d902f4642abb462e4e2a77c803082002cec82e723f2a107492a90168d7c90014047634e0371fd630026000dd6c7900a38a10001baeb81aa200275b1901101aa2a7a00542240474f6ef2653d24035e11bd21e74f5759c9e95539b48e91a7b5143143aa75ff48908a8a136340328650cab84235d8d76c0d79045c0452e528b7ba9d52fa41521bb21eb515a9099bf848bcc4d9a32a2d8531881853d1081aee54d5e50841464f1062a09a32a28d520f2ec22001257ea9e0816172571495c2219ad23804fd6f0deb6b49c442b010971402a4a91835e24c405d2124761a00fb80a3c01f4290a10b5130d20a157ad843088e9c2146e9bb868c808244b76e1b74b13bc9050840090c56331003148545413521352015fb8ab94508fa401484d482572450e09426abaa214aae2e6a29084892400944b521284c4a2dc3c9116ea480b95dd470901425d51fa8403a8dd8835e246b1235a53e76a28822bc3b0bc2125baf3bfc4e28210b658880c275bdf655cbd7baa4165d574ad39f6244bdca1cea03f6111500865af69730d7af206fd01b44037e815706fd1ef448535029c4a1055568dd508a121508817222a49773b52188006aae9eb6cf7191dfc7ada922405fa20d7ed4811285c900a25dc23f60c8ba50200a808948190f2e846a680ea88401548a0ca08321b001ca98f940b703f8c554005e8d354ae426118cbca0a6ab8aa8ab945d96269a72405c410025716af0ae38497201c0d7d84b9a45a901100213510fcb5004516a411be55498d2d9eb2aadae9c0b3c71ac660be8ea85bc6b8ae86509747bced4562745f6a01394be8443c3fadc431f54550028a500a5f7ad8c841d6ce104a3b0a64638794002e651aa84f9e2cbbdf5c7ce3c80477277ec811fa1baa8005a9005c50c9716203ab71428175fad84049404dd310d66f2d48d2d4a7e547540d0640aa902e50b8b91271af7596a14a085486814ed35f42942ae8645d501054a289235442175c41c175b18e40e508538e8e4e2141b676dc2f7aae38d0f5487a9eb88501250c0b91947ce10ea1d481c860a2d571ebd6eab8e3b67d9bfe7d811c58ea29c5aafa304f0a040550b1c6d9da30171ea10c328d50085ca2e4b026a2a1d6c6787ad8d5400ea171ea31ea3545a8135071ee3d6e50f5a800a423bada085485c7a848172854769d52014dc0011d3151725a114a8a302bce190a8e40e5146a99db9408545aae28631dd6ca98d71d216aa28c43f2d46a90085450c755d1287a88371ca29eb55c711fe7d9daa21285c028a721d6d0a90942aaae3900a6e02a0a6a5c42923f81710705352076811d20042ba19c11001000832444fb4862121808e05c84718200dd03dd023c93e07e5848c9010c021a10deea5b17a5111011c82808e40971f364cd7fd6e250e3f4f9e734d7f1b3664cb99c204bc0210c9885242159cd45c075e77ada8bd6ce1b7ca9f3514fd2a59d1451160f1035cfd0a7da5d6f09102be69187a14835c3d0a401171284517511cf80a2f5b1070784b987a204a287a2673971112023dd5cdd535452ffacb517bda8a90ca2879fad89258c21a7d9bfcdd5346424008290f57118a51a1dea28c1c74808fd6c828b9ae241c3cf139f4a1024e117a309a049ce224e10259020f3151b0c4e10a0b4a014406bf3a3052bcae214ce276ea7082488400c2b2b0968c811c2003eda18c6023812cae25086e9071d2023b132952c7462baddfa76ca9683174b109191946d11228d52022be112023c2240416f192023a440908902141019c6677ad9031639f6308816f10629202a3e7addea53f37a94715d6ca13a1aea100ba8025436d38e148004b3252788402bade126ad416f09211e9384195752aeea4010a08f902e2844f26547a016a475222dd504a4c2032220020953f23cbf23c96acc802557271c09007d2d6abaa51400240514b5b8ee87700a2e8baf3740b8a4f129a1432872054574302e282970fd85c000453b6ea4676a320693094768ba00952497871424fd86a420923c751d5a37d6c82e4ed42247d080da13d6c2a46eaa86f7d366f727736baa71548d45dd6eaa8a3ea8769da547a0096a7af5b2e4a66529b509eb65c8f2709b49c523214fc84957ad43d6d4282938b9666f9517095f40198) 12 0 _ _ (by decide +kernel)



theorem j1k24checked : Green19MirrorVerifier.impossible 24 (Green19MirrorVerifier.seedRed 1 24) (Green19MirrorVerifier.seedBlue 1 24) := toMirror j1k24


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k25 : Impossible (Green19FastPair.pair 25) (permitted 25) [1, 75, 174] 0x400000000000000000000000080000000000020000028000018000000000002000000000003000000000001900000a000003000000000002200040e00600b803009 :=
  replay_sound (decode := readAt 0x214b94543501b1286829a85394065547c42165464096a9415fa767b544a88dd21da84d2af841a84b1462f794811f5e500019dba04e51e0c4f06e547ed44861d32b98709535073d62b429f34c5ef290f29ea348446e55728b9401667b22477b6768a2478567089a28d3a2bdbf6442f82851f10c194335d7b643836d48f1605847ae8835c2f6c8b34810830254a5293060929205408784630af884df088d7efe011c57f714645666b352698234c61ff88e5b4ad320804e9ee69c385c210812d3a65c212c34f6e3c471dadc7086a431c4715c552399059d58c614c2342884ae5b8edc702b96e39cb572234b8825a3784b6ac6401d71a634e017ea314a552bfa8840c1884b1eb51b8e41d12840422ce11c51840965a4e52b993661380ee56216407fa95a222345694f9a5401d702618d3e16eef1a7e030fa34f0035a4aa05008c8ade518445640812c06e6113a12c5586c1526130614c2b4c2b00157212c249b969ab266e95a42ae4c81a66794cb3330100ce70eb28ad4a269c9c260c970b9e662d30143064b8d50c0859985e089c9800d735221476d83082588e1541450ce15ae2d3c01af18c6a2ed6681fa311a1f8572a1ba7005bf38401231c72ccab3d67b42ae4e033a82a08412a82b1c9299e6a827684e1ea1513cd41c16f2666b2e18b0133ccdd31859e7cad726e9cb1c74f328b805a860ef9515432cb2fb71567169ae90844a8421faaa0498e1a3bd8866a962ac669c7582a2c66aca25726157cd511c33661a0d5182d80049c3454d172dc75842e66101646f1ad4aa169e350acb1acd29beb3d66a1a2a58c4b6900218221036af1b450d30318a2a71181fe3501a80a7ac05cab434d2982d4c08b04b45217fcd0a200a30c235032b71c050005d0d5c8cc012078451e1148303119ce214c0109d7c9804eb5e401e9ec030078abb1a6fc6710148862163c401f0233036b919b8ebc9466c6d7f7c0148ce67b04cbc8433810922275080165e429002970a3e44721790a4058f519c2a038428269c461806136157723f136a2c15cbaa128a02c9c2507039a902010dd2d42188b00ae5130746e96bd2d3c027009e724b8a2abb0005a2689014c101c193f93984bf5b8ee2d72a4010070d12aeec1cc2dc7333e537a3551601c664f599c49fb32040e0860562e10413198062e28b248001986f330c12ad8b527884526fd49f4381d08c0a4293a6172f9306356b58a500e4054a63a84298047029a8466b2) 11 0 _ _ (by decide +kernel)



theorem j1k25checked : Green19MirrorVerifier.impossible 25 (Green19MirrorVerifier.seedRed 1 25) (Green19MirrorVerifier.seedBlue 1 25) := toMirror j1k25


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k26 : Impossible (Green19FastPair.pair 26) (permitted 26) [1, 78, 174] 0x40000000000000000000000040000000000004000002800040400000000000040000000040400000000004110002800000444000010000114000439000015040009 :=
  replay_sound (decode := readAt 0xbc57b332e32e21e411de4cf406790b873ecaf934400640c61abae406580529e10a6ae7907ae98ab845a18e68ea11a596578c81068c643618c12ee648b863198caf0102231de26021c641e11032e8c665d710c732b6db4a4a7668ee85bf08565a6b0c2280501cae1ef233a5bf2039596be8c8720288c873116fc8586ba82195e54bacaf657a06117182157542d133cc22e22a1296034ab265bf9dfd43739447a52c50d1e94949540fb302168a68053622073e405a6317e3fe40e264eb66d45ed65a9835136bb884206d76426a65171001ca489b07cbd3e5e8325b367e5afa740816a732bfed843a08106ea81022925098228b7177502d127793bcc98043e5e8710208acaf222d8c81f997dd401052bc9baf8a7d2a00deb0220708caf2195f6ebc41fde621c5c997244384223f9228449ccaf02f1304bc715a1789802f414657bc429b1c5d06578fa826a67cb5244d1b7f2f41be58c6cfcb28623902d595e60c250375408126728128b9a1103107f829847f260c149121ba30a8ac1835427189afc660241830977f2305af35200d26c291a8b8d9657b2bcc98c657884689a708a62050aa30907c812a19a00a5c28450b625810930b578456263399a86619610c1266b2) 11 0 _ _ (by decide +kernel)



theorem j1k26checked : Green19MirrorVerifier.impossible 26 (Green19MirrorVerifier.seedRed 1 26) (Green19MirrorVerifier.seedBlue 1 26) := toMirror j1k26


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k27 : Impossible (Green19FastPair.pair 27) (permitted 27) [1, 81, 174] 0x400000000000000000000002000000000000080000028010002000000000000080000080010000000002001100a00000080010000000008800004e003002a007009 :=
  replay_sound (decode := readAt 0x2ccee1b0612ca2fb00a196004f17d8c8392c775e3b8a2119cc1b857d9c60afbca566663e84ca79e6f652b1882bbc26661001009ae799c009e2fb4d6c0c83452c800c2f984602d1c651fb2c39406097da00500efbb0249961961bb12af9000cb05b0b42111699096178032894dba16d1430c2f4d5b583549782520659a9bd5c85af1e66414bed4942a998426e99049098986f464174e42584b04f74e660298a6618086cd420e4698550c6597777a1ffe37481207f6c7ed02631223c504a4fc88f123a715377b098482d2d749bf23cb11ca60631cfe41a6330c0c291770dc1a04db3cd4308aae5f93803a4e5869dc33cd4309633ad18a27f8d1ac1a7005462fc8cc357080534b4ca6fc7a9ba35c231804c9b2879002976614d8302f538ac6400a669e6c4f53ce6c6407f94c430c20e679ecb006ae679b49aeb5a2818d38803349405c09b64a665111d6581230d49321414a6b8801160052c0d430bf0d1a70d9063a613b84b32942953036856245ff42e6a41c51ffd67ae83587be32035c6320451fc04d753c5428cce70c4910c480b0f6660968f54e03589ad4f8900204658d42faa7ee3dd85b53aed0a3dbc59d277887c892007a7d52838042c5049317081408c50b05421501b068439065002373c8c11482d4001243e82f6aa1517f428c12bbec1ba9e2a1462a612c547b520c2fba63d5a6328a2b74a3a831a71aac60010f217d84b193cc64efc7b2059c31e74d24c56f34a88ea8d040ef975a15b8add4280904297d8c23f1f5698468ad3344c1f51d12c1e36e5187d0856e92851eb4857212952877696a6758215bd123687fce08a93028e505220ade798d3b156520fd8ab187ac56e026be16347b5c8014f0b18401a75c95234f5938c2148172c4260d5ad6114587fc7d08a9c0c013dc028f5ab076a9826dc53040ff8c80c214811cd5200544883c893a247113b1ca4c8e4efb509de422a403379b04010a0a5a23a518442821e54f5140a24790ba98aad004e962082912384446aa2907393ea7cd20a946b967f042551b3dce2024463c900051c4b14292ba5bb440806a091805768480204fec052882bed266b51820a6e51060265a4194201dce68506bbbdd404be727007ac1d304d5a3d2afa4a30fb30a12b1d3c2dd242d3041d9c0ed600c59794b06b024de4f580b1439f28250b466980b646a68ea8149c50a60142b0390319a540e7c94299315a34c0667250b32c31d9c0d65584b7190019010642aed624cf2545081527cd7da1510234e490813061f401f42d84c09c41a3e851880b301ac3fea056288bec640dda3bdd6b50ad60d0670b3b38bfd99983c7667d23a62eab2eaaef08032c5328ae6a00e1169e9bf768e91d30ca3eaa79b0bc600a0e228170d50030bd952d4a3d66518695950384980003146282d68e280185f14bca1030424181ac252562a856967887c400880068f4c898498a185e10fc3286000783191e800e80d28d4342ee625a94c0c050350049414016a014334c2f42e) 12 0 _ _ (by decide +kernel)



theorem j1k27checked : Green19MirrorVerifier.impossible 27 (Green19MirrorVerifier.seedRed 1 27) (Green19MirrorVerifier.seedBlue 1 27) := toMirror j1k27


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k28 : Impossible (Green19FastPair.pair 28) (permitted 28) [1, 84, 174] 0x40000000000000000000001000000000000010000002840000100000000000001001000004000000010000112800000100200400020004402000780200054000049 :=
  replay_sound (decode := readAt 0x49be8557552ea12e8aa7efed60379101106a4c976a325d42a4c64512eb37bd78ce42e7aab848afa0c2c9a85decea17926e5488de9998227a9878442a053c732000371055010793cd310004c9b96813265a1216aa575d524ddf9b4526fd4b12eb231a444e0b79b643126ecac1daa6384e8caae42e1afc4224e92608d77310aae88e492dc66002259cc42a628097532b7152c4c894c0e79981c725bf211c149068086920548309412861b02a9a00aeb82d2665c648c4e0569200090490be202099871411950eb986129a0a8e2a62ba64626d3a05a25ca93922c3aa9ee9b97c1c518b6212a9c09026a90b9c44f80f08e0c9e842a42a784310310a9291c786842e4c7acce387cbb38088ec0e034d354e62419bd1b3b4d113ac5ce01919777ace60d4f30d659cb2c59e7301403523b05ce1ea0c4065242feb974b9d3485e9674822cec658d666a7e97d8f3ead9c3ce5b4ee964284bd80c7cbb0009c02c40c2276f9c937120ded2cdd17623b06001ee2611acee7d49b809c753926e22da5c9fad2ce60c807901e1755a59b4c8ae14abbc5cd8c00dc439dc64ba43938c3b4d784e1810cc4d538449b9fdcdd3fb8a7cd5e966e9c767a3634cd2eff1cbb4b6672e8bfe69f02a66558918d8994b082ef2ee59bd78c49b6e15f7e199e6d79402993740bd621c229f38cd760390488e51517298a4e26271897810000cb571b13382e6c2d1b2165d8875038e6317148c66754e65c589097aed8cc208dd2f325b2f298878ef68e20152c4ccc49c6ec636366204072f5354e49bc6b976e19766d9b542e6f633b8d3b38e13284f6b888e540097098f01540b11c9878ecac48252137172a6966aa0338438b5664e100328b872e705a680bece0209760a74a1e9bd2c2ee58c15fa6bc29ec0c880c89720970204a5da7b070298a4e4527545e82379bb132d5c4509809c02a184a9aaa11c875d56cfbab3485508a0a4260d30e85504909803105ca1259dc9889041001c0084300509ec64c11910f6e1c268b09951a2609520b694a62cfd3560df7b37601cdbbccede7a6c8529a222e800e4c681c5318885006700248039191355792174d38d564642862900a2a8275902e004128b84d01790db9806d05ed493712693f6f5b12ed9914f9c61fa02d42303a021d8397661cb8a4dc47843042d6030a651711a68dd45493710e214a59766d9b6a1cf35299004216200dd38c0048244a2a8804c5d5128399930e4ae432) 11 0 _ _ (by decide +kernel)



theorem j1k28checked : Green19MirrorVerifier.impossible 28 (Green19MirrorVerifier.seedRed 1 28) (Green19MirrorVerifier.seedBlue 1 28) := toMirror j1k28


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k30 : Impossible (Green19FastPair.pair 30) (permitted 30) [1, 90, 174] 0x40000000000000000000040000000000000040000042800000040000000000040040000040000040000002910000040001000040040110001003c00040150000049 :=
  replay_sound (decode := readAt 0x4bd90d680ff8802eb97b036e01e01ab8018a036e03ddb4508d370d8c79f62c732ecc4a2f662f2826265ec6d8118efcbd9920cd3db50bbc1c80314514d105212d703140ec6b8a6887b3db5b8da2142f0adc12856c1c8aa00cd2c505205cc0c082429080f064c9527924bf017100a900b86ac6e1a4710b451f732a5eca5c74d85b75c0232049c16dc417b1f390562b28d8241441705605c14123891741370170053f0b59f35250079840ef71dc50d9e85250e23683bdc771431170e255d70174b5f12f8adc0049cc8b871b8029f8434c120ef71dc50d74dc0860ae0b41595750b187985a2c09e8e20a606414face10b4809853ae84be1300a33d2194168f345b87a5057513083d274a1b0b0471b83d2ae824079b86fe094270883a4b75d0480487ca48388824a147ae3a2dc0acbd907423024e0b482b71dd741203eb3b29c56eba0900bd9822085a8cfc56eba0901bbe4877202c5a0109287dbd325f84517b7c41d20c6801c4ad2c131a01092b4b04c89b9624ece932e6a380555238cbd945ed35524bdf05ecc6930f18a3318ee320bd90528435241414d53700b145ec2968bd8523c97b0a486802c49da85c3998511b55b0a4020a202968c2082bc980612a12a349cca426e29a30830a0f5c5626e293a1212d489f3d50bcaaf8c542db16fb87a14a1a049821aa9a14c6bb7638dc02c9d798fa972872dffd520bd8ca14985eee00ed5df8175d2ce0da87ecbddd316d128652a5ec21382930bddd08d5999700ecf52c9d070e97b20e0a4c2f7742356665c027330bddc7899700ecf5eb9fa78e832f64194ff3dbf010daa0bbb8e1d4c2f770076e7a26852508b5c92e617bb8f1874cb802769af3f4e58797b1942930bddc026bcfd3961e5ec650a4c2f770172a2606aa8987897b3aed05da85ec36e717b77665d113b3b40bae017cd321e2d9753c9516d09db291182ef61b4cb9bee36a934c8789c64880f021d2f7a0d42f6601266da0043748617b2b5211761a8da36a84ef3db9b9cf662422ef8b9fdc4472b4c8e40ca3e9c3e97b544030c096e32e3c549c626b56c97b20a25f9c5ec8b8a23420a68050bbc84945157105212d69c145ed4b8ab8850bace0102cfcc62040057a26e4ac0462beac315ece0302485700f24bf6e4cded6b69c2f062668500c040b4fa318d042fc80a871c445fc6053f8c19f11569a80700f49c048420099701a50537a9414852b08c700014028d738b083b08560778cb860cd2807cc9ae1c68c9a68997179d49596122f998542eb28f68c1690a175885978e42c0395097b203df20ecbdae253d3e4953620dee6571005cf9c2045cb346415f9c18bdc6b5882963597b2f63385ecc6a2597a407d800805980ae8614a4bf004058040b1c3585b2457530bdac2106b00a5074c0d73e9c4bf00808bd7c4b90b64bf284bd0945984bf056446b96236c3d9bbc97e98c9b491044bf2f7a17b2f67489e99bce084d245f52f7d081fc914c4bda7a1685ec2d8c585e09352d6017b085018fbb540105488a4a5b549105423880e1122a2ea01d2c4ec640407277882069c52cbd8732f620bc5ec0315d97b8803883ebab388b1265e0025264c4f62597b2f6004a4c97b302e469ca52dadb597b09394a4ad4f695d8bda1a5ecd9cb686849ec52aff2f734ce2e0195eded694bd30c9ea286bdb11dcf7b284c9a4bde0b30228404376150f9b7734a1bb0a7a2af2d20bd8932f601ffcbdef2017af69da105ec219e0086254527d197b2189daa48e811da0901013db40d051dc064bf1a40524cdd64bf343d13484cdf68d1338bd83bccff4c9f270bbdb0a27217b134e08bdd32724200404834e6bb24fd291b762f710cf938bda8de97b51bd2f6a1c5ed488eee1c97b134c57f906687185ef4e94201d28402440244c2f6f70629245da02f0022ea0015738b8066d8681a2c3a3c14826d325edc92f6717b5039505dde402f6a6c60c02c801660b1cb5aea4bf90c211ae588db0e61270a6138aee712fd759e5851a662ca4bf38299d3d098ba8c36df594b4e9840d3a6181002c73082c412e8ac31435e010d202294c20485d46435c50867eb49d4084ae72c75434808298c7acfdcc5a130298c86b8a7ea1a618d08431da2c72097e401b21c416b47497f10521853f91e9104890c0a636037262181219b336164b510ae0323c29ae81a007b984050e43497ea4ba8ce6a2ed4a366025c050e587a434e9727299ca282e8bbbc8ba348060d038610414e690535714310d5c50cd175d42e9a9972c25e788c18802b190229c533b055e4bdbd24bf2f67441097b29a0ebb6b07642f3c7a2f750f07692719508014ce200c617b5a640c0491d0c07b20e7854b1073ad1c050202535024039515e780053538cb8bda123745ec8280e028971945f592c11c41d88b11616a2dc3cf048004f4753b0f42d20a0b55d73024647400ab8c121a9ed612854906e8e02480278138092003882ae5b2) 12 0 _ _ (by decide +kernel)



theorem j1k30checked : Green19MirrorVerifier.impossible 30 (Green19MirrorVerifier.seedRed 1 30) (Green19MirrorVerifier.seedBlue 1 30) := toMirror j1k30


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k32 : Impossible (Green19FastPair.pair 32) (permitted 32) [1, 96, 174] 0x40000000000000000001000000000000000100040002800000010000001000000001000400100000002800110010000008000004084400000838400008540040009 :=
  replay_sound (decode := readAt 0x2f0d708f0850c3202a805322c88d530362b7d7b18d2043558adf5ec7720930c187cdd61202a1480606aa8b64d8e9159ef71d09e602a185320f0068251cc03001b1c628a0835657d537650c1ac0832b000ca932ca81032b315dcc00013dcb800c5097142558afb1dc70f2900041e3a1778312eb1715f630a3b802152421e30e9e30ea172078890e9e210f1cf142e630d40262dd8870f08d14013e955e0c13e067b00a703d19621940577932e0f87402842b41b8021750f0800cf4c0284a1499c98a1aa1084f11a8aa89daaf0853c214e05c2e220429212e51d8dcc57d8e672318d3769da10529677c693c31b71d8301c18aa1e186a12714084966479378635647831281ae199c8a65dd4235155c0a9d37869a4151826f5e0815992217dd212189900424801aa9a4e2e3218ac6094118e2f348032097ba8583406077862d50b801ed13c1aa700a0440f140f18752a2a7c42180412190a9e1ec6366a04e2bec642536c00ba1ec610c754f4099c466020a52024a2b46a002a8410a809ec654e28763345e18ca4cf42506a940b480515df05f537b1c400080d710a8037dc9f6301063b1bc34880f0f576839dcd9971cb940cb5078feea33283f2ccb015cb009dc22e6c305a8404c47637864e487723580f5dacc9b23210052005232104cc05faf634185c50019dcc823328f9419da0e2941263d8c82178abd2e0425b5600708cf6e30110e15d8e6ec64003413409edcbb8d84f4f12339097c0c10a10c9e66c5cbf4b5026d8b0d886be680a132) 10 0 _ _ (by decide +kernel)



theorem j1k32checked : Green19MirrorVerifier.impossible 32 (Green19MirrorVerifier.seedRed 1 32) (Green19MirrorVerifier.seedBlue 1 32) := toMirror j1k32


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k33 : Impossible (Green19FastPair.pair 33) (permitted 33) [1, 99, 174] 0x400000000000000000080000000000000002010000028000000080002000000000002010080000000a00001102000000000000010220000000e0406000a81030009 :=
  replay_sound (decode := readAt 0x51ae5d76038e1c76164061350baa0a4401db94d6877f22030955c80c911b55cb90caae7d65ff527d84b2d9199d4957f59867a551a05be130464863406c4b55c3974284c5042642a8b8561029282092284a107284c5a58a703cee55208ae1f3d999244447550a141ce840752230d5611211e9b940eba6d0f4b8b4c352083012ce2fb353b952098d6ee62d31852bcd4530711131853518b383ac9b14d337d29293ac0ec885c6675a4811020a5f6b8fc109ec41b60bc88cfc181e5ac41d571eb2e487facb0911b05d1189bd8645c7a0b8fc2441a4d508290e9506a0d410dd0438f00f91acfbc369653c0a82830f211fa1009cc5029201804250943dc82118b8fae435cf30ab90139e33103e544171e714ab8f2041c1a52c8a0ca14a8c8c10c069c301a76158c893101945d5009a0c78834860c3aa0356a30ea87b21cc31e218220486ab0ff78cb843fe02d06a75ac5ff10751f990218c51660582137f016e0ec3e02ce7061235e27f70c0210c66002d0c2011a0190c906190fd61192183263190507056611d219218341a3208d70e3ae3d5984be4618a4a22239f78182283c8944f8be9c026099684a4b748f84a6231ff5ee21c7506eb449e47009c25c26282488610232f30fdea213d18e1ceeb18852746494fd3b75f14304cb6a4e218a04a4e98304a3485c49a5a98933300985915983d6e531049516b4a821400f1a51584a108a2d66945d46aaca15f0965d6e1a14589204c420d2a09a2d5c72cdcfbcde900389b3b65859f0596747378cc2e78c43118f86c25502553037621f541d56c298df7082595f9ba1298b41366bc130d7d9b66bb53b2db3e8df8824867271c94ea299aecb5505119bb3ccca4615f2d4b5384dc725cd412d56328784a0dce708b06bc00e72db328aae0967045878f969e225153d20485e19b2526442252d5cb2f7528e1f80426d35bd545692a279b0a12d37eb08519359e89918cbec9a8a40d7b89f5addacb1a82d4982282129d21e228b36784a2b4b488b5069e3bfed615f33bd8d21283f09bfe425a504c293c7b5e0bcd23013fc8c811145f931035428b9acb0b3b32d09b2e4a11992d4e3d42116649a134a2fc9fe7669d708862ce0dba9c22157a310059d22157eb4068646a9820619487fba9c253220d521d0f435012341b01686974d480fd8a108fa07ed440ca80ea3f502c79d82aba99b554b2c65ab68d4255fb6232d5b1f364671cb3b664752631b422e632ec328dbcb2f1172368550726a73271ab03cd4e90f607b59d7dc7bc65c7a438ce62a8df9bbc0af217a7a85274202e42f6a4845a2f8cbe0d1af912f6a8153b6238432f1afcdc6c621294c9cbe7a5597e1ccb9d005adb50e32764d93e4486a02e0dd140810e46c1a1a9c4683a0eef2103b00c020871a44598c3d3c624543626fb77d4890d6229c394385e8c2e35313951320985fcb982694f6b7d5fde17f0d74a841edf530450d730d3953cc334706f4a4c804d4f25d3526dded8347d32a084d9f4c986b13405076438419cbe0d0541d77785fac6913759f7b07544d7b2dc2fffcd4810604a306260d50c21c20c189835532886a80ae0f28c2a0c121a5eb13302434bd1a2508d0cd143a6f4c310950d1a412f4a532dd295f150311aacb612a91a8580813ca655c8fa1314d0ca8e30b84258b08430250d44321932a387502a672379fd314434cdb7310849834ec8c27d74e84a18129841c56993034355449d2ab99a043062367197e13c22c7965ce347b0980871ac59c34d7901ecb9257aa27b78bf852090218aedc9d0f7facdb106241856dc32b425c44310d7912367502508ad59fbe21284a101a4ec8300fd26dfd022c76d391a53347367901cd9e118a6844af676f686212844070af9dfc232c593b34d8b2c531e68ff58d25573340862ef853af6d0f61402a893a35fb1658d3aa0455726740c4c5a6012b431c443162391244862a04a10cbcad0961108ad096c5c03f4863a045895a58dfaa15a18cb244862a041881a1eceb16b2e9aea69c58a63ff58d2597d74e544aae7073a0434c9439c8d0f634a1a08fb20e5d0a9210dd910075458e5e442a1cbd5220304abaa1a86cd300e9a78cc4e54d302531751823e357b19412652c8c8a8acc2bb7e4c25205d5606fd66a8ba4055d318ba6a8d00c2fef881b00f6bdd425036015c7c1b229a1afd754597aac25d854d57ae95a1c84b8f197511808f8625b74c738c7543424c6fed80ab8c8381143207ea0d7c85024c05a068b412860d5ac5fe767a8a5286a28511421e7a8b00b1150b805dc508b32f27a8532cd505ce098c5ae33481ea13ebc6d0d047c75fae5146f90344a4f4309499750514a308ab0bfff93539c508a8343ab43a9543415c2ff91e9944c5c7ab5b4679a3b18c4701d6645540c7a4d6a5314c4c685fe80c5081200ee5a0e8cd20308800a344d0c3aa1b00a334c382149888988cd4c60962d4cf5219fb800b5168ce0dc8a4906d010d940c7a4f9c831fbcee2e47260057404097a06243920da9aaae3d71e2732fa9880460c2573301905c7e7a3ef7061652f283a26e1f18b4e0107703640584830108a0e9720a94fd0134cb44c29fa0fec45301d11429fa1330c1b5dc5b2) 12 0 _ _ (by decide +kernel)



theorem j1k33checked : Green19MirrorVerifier.impossible 33 (Green19MirrorVerifier.seedRed 1 33) (Green19MirrorVerifier.seedBlue 1 33) := toMirror j1k33


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k34 : Impossible (Green19FastPair.pair 34) (permitted 34) [1, 102, 174] 0x40000000000000000040000000000000000440000002800000004040000000000000044400000002800000114000000040000000510000000780400001540000009 :=
  replay_sound (decode := readAt 0x1b871881af776716312604145696aec550945d842ec42804a2e9961c5e5b0970719b49bd7a862140f0bd32c2502488805de29a8a2aabb4168a730470947da38c4969720ae6f624dba83d32f2b8430490f614ca67606e2520274b2841e60580546300497a614080d7a953212a88fbd8090970801c7e4a4e5890bfd9c38e03a8e2427125c377bd80e3f235ea3091088501ddc1a38425f0229b1307398fd58d42cd5518d3012e3c2308007b6548875c22000d6e048c55d44c038fc8c64a346441c98ac1e80644a66545d32c44065a8a015cea4a00c52d95ba847a749436420f9a3d0b66ca65887e001234c3083da573610af8d1cac7569965a44738004038e3b31b1de179e99620aa0819061c620f086f18d80fcb4f6481c964459841e37032ecd52047efe4ce244214f60bb638ce1841e4083c8014253ad5754c107c4a61006f20ff02fd9626c8002b8c88fb3ff80b4806083c88005005e4c4870213041e20f21e3041e00875cc80f5107d5a400a4cff267a9c20f21f904cf107883ce8269980041883c5be20fe56628b107b020f008f272c89240bb00d1c0601baa48c04083c4d3433403431c8946475820cd041e04883cc895c107e9b0c90e186083e024441e114b4ec2562488944084d30c32251149124480842107baa3083c01b4f53a49110798e1036a8220f1875107883c6a4604b220c4d8e9c4107883ce1088043041e60cc0c20f120206d98680f13401041e2df7544d006f464403a906037ce20419c4042b4994b09444b044b00c8083c68e20f0a6600188d1079fb0821a012715a810aa041e542b1286e441e20f10a946b11a20f432107a020d420e0914c41e65025020f3064162229a0b453eb44c9a) 10 0 _ _ (by decide +kernel)



theorem j1k34checked : Green19MirrorVerifier.impossible 34 (Green19MirrorVerifier.seedRed 1 34) (Green19MirrorVerifier.seedBlue 1 34) := toMirror j1k34


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k35 : Impossible (Green19FastPair.pair 35) (permitted 35) [1, 105, 174] 0x4000000000000000020000000000000000180000000280000000a0000000000000000380000000a0000000190000000000000000980000000e00430003a00060009 :=
  replay_sound (decode := readAt 0x2b0890c2ec662a610214c4252aadb62ec40983aa60b5aa1a199f0ef46fd5b56ac600d484455a635568044b5d2997ddde11f42451fb880d505500294b54a48afea50aa12aa811612aa0ae554a774ed4c9620cda283b4551289b2c88b305f813699652680a11bd2018c8b42ac23014058b942eca09a58557d4a1645229aab5a2e519f01ff09a03a55846a628c285f5d835088ed2f20892826a8b90949479dde6c1a1680c4a6dd96fc2e96ea0c1a1152ccd410b406248b8fde55c46b306944129fcd834ed37603f1e613892cd04e5218a4b7412505b72555c4080bc316577dd5b6895c31988b044b865a54670b465a4389432d5de4b7ce715c406aa7f94781e686394c0292893b82da99595700be01654e1e409554270f4960122c1984b82936792dc29cc7705aa97000b8eee1c8f30aeee848892f9b8dd725b47442925ba6e95002882d4a2e05cb4f3a46e1bc2569200006a97504013be9395cc20e6f2fb2ee9d7b080a826242976531284cca6531872ac1857c00e8bf3742aa664262b0684c594ad360c2000feca9ddc21b59508ada5210802e809d88534062a46845bb2ae1cd4c4e50498cd9b544a80d3085a401057e211e481baaa10046b2d00ab857e549aca710aaaa31a915fd42d4b405aa55c214d0afea2aa12c112a1b9611a5001262057fb38214a24a00e08370a12abe40484a9270401310371dfd30f400847272129abad5b81d795c1841cf317c18d08fcfdf50d83081d034229a03591b9c1029ba62826a4082688b6b0552c24f37145aa00a9999f3b701d7225a6e2c8e92250450e23cceefb2ea7285c4c6a79f85ad1ba95acb5413b004286dfa0b3369ca1998025022c43f20c72f921c0b655ac48d79ac271a1333204a17507f8dbe119aa2717cb8651503bc2084666e78503b6aeb20180e80fab9c2c0d503500c24688f41de13da2154357240285e80b5f284bd22a00422ae546d8afc2186308d3ee6d4ea7fe162bf9e636e2bf8d457e14ea2294276afb15f90ff852c185c1c108657f0052f875c62e76f4a26e1a1270121057f609c4087102bf15f83abed83094be7e90955bcd32025bcd32000205f2c01379382e9445787a1434c8836f13760d40ad12044949aa050a109758040d62491836ebe0e922169acf1b36dacf1a91eb0b6489866d446bbfc3ee609a7ac2daebacec1f7304de35ade209a36e6db59202985017a34c1d92610f8586b834cd00e80116012a60d304345912860d294015fd5e0afea3e3aa3184ed2f6751e750816c6dfc2c4d5f7503a549c509014c28175088d42baea6313de4055bbf237cf9843c71020623cc3190440a995d47d8120bdb17a7ea9a7eb15cbde82bf65e89b0801e7eefba1681884117a901a06261c400252b4ac03ced2ba40201134aad3dac99b4bf59f6b20c5c021aa441730f384bc2914ba3ab4be5597260fbfc47595731721479448037594399d2a0bc314efa4fc258d695a54314343148c0045ebc47ef1d4c03059024686261fa1c80ba17ac2d8a15550fa08c892423e91ea48846544a70ab84a6c59c23e26c0fccbe84f08f91a6b7d92988b487b6441d07423e11d333813531bb525ab99c09ab5793578faaa5e2c5cc384aa30e1c92211faebecb24457e1c89a48a5b14b0e420770db64f5304df281961ce15f99a233fa54825f54c1342513cd1e3020e601d444942711508290820ed83076abf62694271011f20c480d11585a8c9889cd6a202c9760cf5525298db6978afee515f9724180e80e04218d18d1b2c17c544a8a2826ae077dcd59bda08c6822aa10a2826ae580d952a6ee077aeab2953520f0a40697912ab82da81de1680a6c4d002aae296999772b882282d134a1c7b95a66cc821ac4b17a14e525601549244aac73632a0b5ca4ed2f22725a85155e2e754297909a3ff9425438d4353f80205c2da5eb2b8a4b1a852529b824e5e2eff902b4e8df224812d139a50aba441c0055aeb4f31f5b731f20e0024a622b58484ffe4050842ae3f457e210010fe0d0805317803edcbfac9b2ba80a34f2362bf5d4c392b568d03410a2f6abc2bf48012f849a907252092272d91480e052200382110a7e0081ac821d72f6410b19904bd81f842194ceea728711c0071090862c35ac633701202bcc95db637cea031a7eea706a218be29915feea20080e253162bf88a9086dd21410c3091d24df6df28644701893032e30c9bd09e53fe1696ca7fb6902bfd0c115194b4a80a8bf5461cc6a15540d3e79200120d2267024ea4c04050533395ce0726719097be5632c50029826c96faa13ce6f049a222b812c40a4cbf10524213c08d40be4f12f60110cd213be22c1caccf379583b017af1905320e9027848b8d56310c813bf08cc21a9c47138525ab52521a0178014b501052e2168020814c0b05b6c8861c238c4709edf2912614845c038e111a50cae04c25380094456882aed757a5154088a20257d796813307d6840a42910c236eabc0213ee9443814805383304826039aac4a6b51a77c0288ab482a294d63538868fee5cd45114e234d11d02d13af90e48ab42ce1af02352d6015b8fa5cc800a1042afd82ad306609ba9cd49cccc0234be4c6a6344c49689517b5b525a8aa04cc800729d90014e0000854d12bc244ae03bdc108214537449c092893812598a7c699d67bc8722bff363599c115c115c803911a01c306928060cc0a5256ae91080b4e0ee00fcdc824010abf4618d633ee2c30804ccd533dd716825aad4ddad52df629298544d05a02753fe1b115d9ba41731251082861797a5b4ef85af470067a879c0302970428c11f98876fd38d44184c6a67002676ad5ab0802f0a480a5e2262845d54fd9935f2b76b7359f9a0afcca650d52cddd4c990d5266975cdd4c11a0b2) 12 0 _ _ (by decide +kernel)



theorem j1k35checked : Green19MirrorVerifier.impossible 35 (Green19MirrorVerifier.seedRed 1 35) (Green19MirrorVerifier.seedBlue 1 35) := toMirror j1k35


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k36c1 : Impossible (Green19FastPair.pair 36) (permitted 36) [17, 1, 108, 174] 0x40000000000000001000000000000000041000020002800081001000000000000001041020002810080001110000000700000004640020007e00488045e0008830d :=
  replay_sound (decode := readAt 0x2d0c88551c9a7c258e4e7e7409c30cea04e102194a16e811b83be998548d848372a589880fb10e08c38618d565504be8985a72c5958471525489330648418ca82846118f5132a4c6d4250860a9d081508630a97141dd02aec8c8042a20040e7e63491009c6b85061241e5b0854aeeb51a99c4008b357d1a046ad681010c8098c04cce0e2d39c54b3bc0306b9033c19032171860c0503a8980183215115cce0032ef2c83a2d0f3c4c109acea068108755f685478903c0ca7193c4b13c4d5b6a01930983aa0620e69c711d4afb42a207d470018fa8f1a83d1d50ba0) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k36c2 : Impossible (Green19FastPair.pair 36) (permitted 36) [51, 1, 108, 174] 0x400000000000000010000000000000080410000000028000010010002000010080010410000028400000011102002002400080046e0000003a40422045606220049 :=
  replay_sound (decode := readAt 0x6e12469184da39a881ec4431071820834722ab84a846323540c1aa9f665c318ce986215243606be0ec840cb5042a84655bc835aae29ce2983116a99724388493223470a505c525666913b8a849052801368c98789614893ea8c705a92a1c29386602d3920b4991c46019538e092096202b024840f94049100a81aec1aac007322040a6a9dd2e39ce6d086b883d9cc00e2a820111c9ab20c12c03841a01d189d40d02c6e0538c36f995c3980daf733803a4266250642b4e0a8118e30c354690fd023edf989eecd5128119004389318e000c435048d7486614a2499503bc39a820a94aced411d7472736b7aa31219db40ab31010e3002202a35420e81b840a631382938605620835440f0f3daa22c6334010546a80a06e89bc1296c0a80d652197200520485270da6ff102a89b903c45daa1e718cd004151aa0281b8a19e2049cf4ce1bf105605440f3b4832e8d614bc2198ac2378d53281284632a46465e103a0270bc18c16b8a16b42609b40dc9040ebd3afa5ed23120e9a7c1d908098928622c79136daa61f21ab6b88973fadf985f4821cb9c031006ce10634c86bf6c7db13009d627ae9c0ebeb3ade6d711380dd81dd8cfb75af5991ed386db5425202908154467346bd64084c99dce019726a8c878b1881b189c7102a8c1b20cc1093c9200067c859f21a9c1a9c008655500261c60c65d3ed21d03b14a1197eaa0447d6ea055989408d40dcc733fa9d80c7880b0a15733fabf9ce3c49df550a921ab36c4e3860041aa566d89c1493a20d52436081f70d9ea1a06a1c4e30628756b350c200983208088541c74165416d38d580618301a08021506b50980182015071d84b2) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k36c3 : Impossible (Green19FastPair.pair 36) (permitted 36) [68, 1, 108, 174] 0x40000000000000001000000000100000041000000002800001001400000110000001051000002801000001110000010328002004650010003e40438045610130019 :=
  replay_sound (decode := readAt 0x135468e58826d18f1c0b477c72747271040f9c6e0f31e4030426ada9d96c62e34452e4376a9182efa2cbf991f7a6a249c45d1ae5585358bd9087085200d9643103d7988487a2100280612e4184982b4612559d588805c7087097083106105285c271f21693b7289326c42275ebb469f34cbc20951890021026410e060e210c848c90aa81) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k36c4 : Impossible (Green19FastPair.pair 36) (permitted 36) [85, 1, 108, 174] 0x4000000000000000100000200000000004100000000290000100100200000400080904100000280400000111a002000204800004640008803b044080c5600022019 :=
  replay_sound (decode := readAt 0x46009d2049004ab0a54ad666817b642c40102c54181f2c812c5083652a0a88d3c83a02ed5e870d20ed01632506d48f81c6075c7d1b548f06d48e76b106d48e02155aa0291d82d3a065436ca5a86618b57998d52a3b55519da94e3c8eaa55b86d0879b04080729122954e1134dd4b894393f8914aa70c401025574d2d35d3882c5bdf9612e7388e23029c404a8f49449930319060550cbcc6467cc4900657686e92261327fc1e5c9ff918d7c0376459c218450223c22bb20c0b4cf06165e0d2500803c1c41688b88004aa88d0d20b982c44922316ba2316be1408daaa0344f2c49187944681da20fdd00306a6c5eb18ed61042a033d454f9c675481dac1aa83036aa9163c83180b4e22555e460049c6e1406bd660c34080bcdd888989449854e4549ca8cabf508a54c926540215a99857b400ef55db5480c4098ee24141bb2920e110c41e8aa247754eaa83166b20c62fc515458fdb6acd2114b5072d3102a541890012b8630c42ab8630c42a1b770c321525b685a03a608ac4f2a58847a957d41f44c074f7e16dba84cb8912a4abe26dcf013e091134c06fd03d2d19246d53066191dd40d5b6aac8ee436207bcba8a9aaab8a9e85c3684601522b22a784b881ec18013240f54680150db51cbe81c55518950025028ac0310b8a91b6af64a9d02f64d9395189a3680721aafb3b2f24ef2e4962621e71153d43f38d2a821954c66681786322132ea05b588568db50371c00f3501dcdae40fa043cef0436a801e7a0460281b801e6aa879a800ab89a369da8770ab903ea96610c9264b31c6d518c20caa59bc650322c421836d0245daa85719703a56999cf475c71d40cabc6e61eeae417987550355b86135b5096250318fc1e5e5d031109cb5389910ca06053843021e3210f19c2053a610064a7918ad6d600eabae2b464032e621e0cc1a792950c3cdaae40dfe354c0c432a60640574aa60c2ff5ebc61f0ba77084e8d27fa046a06e7960776061357cd48750e38c8cd8fb3b9ab968d579a87795471cb46a85a100c204a985477313409860d50e6bab3d1a26db10caaa1954ea0471186916bfb21d72039ea1132bcd62a8e208f9202696750370ea32f280d2a9ba80e2389d22cca058940a94a0) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k36c5 : Impossible (Green19FastPair.pair 36) (permitted 36) [119, 1, 108, 174] 0x40000000000000801000000000010000041000000202c00801001000000000400001041a02002800400801110000000200402204642002003b11c08845600020009 :=
  replay_sound (decode := readAt 0x3dc9c300837004a98390210a8ea762540243671a624cb1018a04e01634c1de4ccf2019408d00b333c9858947ce54462946420140e182d9880c5280f8a0128d6ad4369da177330fc0d7b17802c4997aa1b3c99043c803c86a05441131e48899500812a93f8f32a9c205f00812aba695da0d73080879810130879c6af2d9172983045a79b618b61c09a461b641c5494335fc82a67083100e08620ebb5690c705862172af2c0992dc6544899c1a8d23235f952c6991b638b99d8995502aed0d1c46294250a0911e1080a41088129d20408200cc87901254111bf205492a060f93277c6300402a483918e40393260c23f3106407df8b40809c418cad4490681a04419061233c489910ca8d51aa416d4289226008940bf3793ce40000800c6a803fd75993223c4e73c58190332ae68ceaba691900678834a03ea03bdcea823018cf0bf6938db09f7b6973b037d02f00308037aab9dcf2eaa85d51b9dc83f730078441032a1ae7550d673590615fc60268195162103a2288a86b20e8094844c21e26d03708af2d19467723a138b72337144590603d102604e420649b4912002021244f6f70f888117591a4690b4f9ae8118c197029d51126c332804ac8f42acd484bd9605588baa2df9686b245fe413f5e9d02569fa08ee90463e9c6162e0d83f7e9d574e345b85703bcb4c484136e5cb42db4b9e4e8465d409d1cb3b46c83abcb61d510cca5258e6815b72daa09446a8fd107fd55aa63c2ae78873ea2a759bca15c85dd0d0a06ddd035442579c640f02640f3159ab3846ace81100b540112ab46e22e085ebb3585b8c30d55cd0dc668d68dcd09013cb6846c46c484548155d303b9b5c81e3bf3540693b87c6686ab801b65bd3d1519e118bc21b55a1a046304010546aaead7e93cb40ba8101b96e6abac919a15e38580c668578fe68436c6b8e0e03f45601fb9be03da5a189636c668511842c788009a16842186d9bdceda9a162421b40a9d3e90c6d007902a0ab9805476a1dc2ae40fb56e22e12a05471a0480842a82017e5b64915181085aadd409c22c8734831787215c70e232fa75a19a46687492642108cfa681fa639307c10ea04838c4e4e1a388d08871940d726acea05a1304192a86ad72103e47f380050231f5ee0cba631d711d540808d77964195103ed5a06eb56811a81b9e581dd83105f408d2427e0de90ca5e3390700812a6c7d9dcca80410ee20960cab2a8c01b2610254c2a3b98940c184f1e7660c27bb32a496b5bc318866b6650308227a186215162f29974aa61835426c88654c65ab6c0008eadda87a074f11b8a06091c505e04ab049c610569c407a15a588ff836762004e56e32744b20d11f57947670540dc20d2a8e261e203740057740db20085173c46301dd02bc8d04c920002803188774a0) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k36c6 : Impossible (Green19FastPair.pair 36) (permitted 36) [136, 1, 108, 174] 0x40000000010000001004000000001000041100000012800001001100000000280001041100002910000001110100800244004804644006103b1040c0456000a4009 :=
  replay_sound (decode := readAt 0x4c7e05461db93097b3ba81012ca81c86106410aaeabcd8decc436ffb334bdb3fae56cfb310ea9bdf78901c80e2058689918237bbae677a102060ef16e50333e49876a640710cbc499edce5554297aadef514b2f36237bf20203c4fdfea65465c356571821ab207999cf15a40a9a1d080e25440f3068e60975440712eaa1ef40a140a102f2dab6a208664306deeca2dc86aa812f39dd5b391b1c4b670112a64711c58fc471134723a5d9ca8c020086591ab384a8ca82d2652ab26f612d471730d2e1695686dfca40e75930027d6c4065d40dd809cdee4de03808171a39749219132921913311a24085508391a2697d3238b90305461324c903f2a949e4c9802e40502c5f264c089934481e4cd4c5f5278058f3801b078b07893265c46e81a8d13c5bd93266880ea26423461942a2377551a70c7a061eb90ea8dbf955905408029f010b8c14fd586903a5407700cba019b5c8bce1ac188d7388431a46df95fedbc09af2c2c815f8ed020eccce6dfa072026ed2790d03a4c4d2625c7197103ce332a8cbaf51a398720c8c8b38caa459c1b7a8c264c108) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k36c7 : Impossible (Green19FastPair.pair 36) (permitted 36) [153, 1, 108, 174] 0x400002000010000090000000000400000410002000028400010010a0000000040001041000202800048001110000880211000804640002233b08408045600020009 :=
  replay_sound (decode := readAt 0x573f40a00502c4b9c45b6a8d63343bcba05803bbcba056d881155c45f00b1e00c422e5695211d0219ad45a75e72c453939f1c4422b6002fa156d31678ea30875e4800d4420918f21534aacacae0656000211b40845ee32ec260304e03bbcb3106879ba021bc8cbc2be720600241f4f242ac2422f50815081848126121e845d2020402328140439a9a0c406ac0126132b90ab99fc0da5b00780622ba6388569c877a84a50f440f6a1018be589a05250eb8a3d6d38c4925a04408a900c494d512b6e03140a4b064314a70232e405a020002e81e77089b7cb9e7716aac5020ff381ff40eab01fa02e07c4a9114e01701ab57880c34088a0ad0b4083b4200203bc897c05b597e983fe4217732a1c8efccb248d816d995c8efea966b6812f4d2b680646a3bf074c1dfed36096f02120eb40982087648cf32bd439395855e81e762573d646ca5fe5f5902d9aa02c8de0bc17408002c8d80b9395c03169ce7eb9dd2ccbc75b71368529671022aadbcae1a7cf26aa0f2ee1496010e007c0749292df221940e452d4cfd2cc7eb9e3f4d04968580dda244884c7d72e70a040a9aba92c94bfb5bea1a8698746770c5cc790a869945e0354a581029504939c656b620dfa3219a0c238a9d2a80ca04caaea928e62d6d8ea8640ed242a02580e1261e0bc6254f0da1532109bca9d3c89070b12a30c12241f78cf4e11a5f2236718241c85540e57045ee1ab39e6f5d426ace4a09281b54e30d19e67982d59079e62db410b07295b600edd9c5ccbd6b6d0410ab202a18a5eab4181be810096e73c57f2c6a149802b85c6a21085fc8d81559200d1c832399b6cf910d17aebe58100c26a11e795845c4182032390fc80caa420156aa4c903ea497a540daa929736aeb396bc20436a8064126cf0a09a8a9db5919681481d0840b8898130d6c9e54b1264c79610036f6254c461044ca92c4b4e5a7084c0740d5601f634730719e3265e300921e38d1d0caa019a1cd0ec155c43aaa8a960043be3265c06d4203065435313c6ef1163719b6ccaa6ae6313ea03395258a636281badda87591a3af202af211865c057a8559ebc8540bcbf62260163124c4f11f84011f4cb9e050204c4af0015e8182759904082ad246e0dc181de06fd68071854e4413ac8ca1ed5096a93bc0950845cc1b5c2a8f9c1ea124003c27d31c4206b7193456621531761de2545ed6944abd9b64c9767429d35a03e2383987076d3901cd0f20038b55694f18246dd54b1d57d938e0f0a74d680f8b552c584b15d16f1e8b5b7f64e20e38993bd98465cc6aa21c05f3062f6432f2ee813bd96043bd94d675027531f453a288204670534a058bcb207885abcb63193055b03a892e1098bf6423c44304286e0ab9e29098b63551abab340239807feb324b84f2f9960aae20b5c1fe54d411c1c8dfb3719718221409e36ee81aae1281a044b56d53ae2376aab32339ab9c640f7ae10abe6acf179026481e60018f904a9ffe731409eb398a050236f6cf5a140c93c8d9ce4e4c4e7952c5513d652d595ca24c2004a86dde6369036c2aa39bd60a980339dc50a3801646cfd640110ba119d23061abaca06aa152f321825710cd562e644aebcf83a26e178c4179200de58e2323f520783632a9084673d1cb1631115580aa343b0f4703592c52e96a84646eaddc5880800dc8de8261b500de4830) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k36 : Impossible (Green19FastPair.pair 36) (permitted 36) [1, 108, 174] 0x40000000000000001000000000000000041000000002800001001000000000000001041000002800000001110000000200000004640000003a00400045600000009 :=
  branch 17 j1k36c1 (branch 51 j1k36c2 (branch 68 j1k36c3 (branch 85 j1k36c4 (branch 119 j1k36c5 (branch 136 j1k36c6 (branch 153 j1k36c7 (leaf 21 17 (by decide) (by rfl))))))))



theorem j1k36checked : Green19MirrorVerifier.impossible 36 (Green19MirrorVerifier.seedRed 1 36) (Green19MirrorVerifier.seedBlue 1 36) := toMirror j1k36


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k39c1 : Impossible (Green19FastPair.pair 39) (permitted 39) [10, 1, 117, 174] 0x4000000000000020000000000000100000800000040a8040000002000000002000010100a810000000c0001100004000200008800031104e0101c0002a040381109 :=
  replay_sound (decode := readAt 0x4793007b741d321831504c66a8233ce35862ab950019aa865319f068a257b532cd0e5c032bc3b1283119d2cd74313240eda9e3ef526d06e03b19f9ce625f58b8030cc6a832841d33f28491f68cc1cccc05184bc1e000c9cf21a83643c86c25324e18bc866379321b3300a40721e43cd6630556a57f205432867e4ea74090c0d73a81c6c572a6b0321e4371404a64a74c58c194b17894fe4a60ec2756d6536bba40ee30f2034535b89456e2535465216c04d67ef8d535e9474a43fe16d01b7de4908634cb7f374d19c02a85b660cbab4b14335fc80a1c4cda2665065dc0b610c94e070b4a3c09ec5667fc9eba4521f923e690a890060cab8ab96e464ff483f246213e5d514e02353a800cae5658aa1455968516ad5d403e690a5f382ed72750b02b51ac3c18004f200026ae2cb633723002d4cccd690031ab4a81a7901a580308c550d46300628c01657c6dd36394d5c234c534a0a8c03b0349886e5c86364300c0b509da6bff88a7f6c3801433030265b2) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k39c2 : Impossible (Green19FastPair.pair 39) (permitted 39) [30, 1, 117, 174] 0x4000000000000020000000000000100000804000000a8000000402000000002010010000e80000010080003100000000000008c10490400e1003e0102a110380409 :=
  replay_sound (decode := readAt 0x8fa70051ca0063408e670a5c6670c68088698a767e03097f098a6b2c2e26f8d128701748fc6b9419a711ca09adf71ae48586ea080d4d6fe549d0eb5b77fcb7ee4a387ff04677251d28e687c055506ba240435a88e9920c43e8faa0066baa680704b880e0efe5427477f3c80618a16350e33b5806592023a64562da980608d300693040721a6bb8ecb4ee921327550704d7726bc39da82a29728615232ee5139a02d279e6e88e306c46bcdd862318e336d9e46baec0c138c1a24e680817203c4ce180b8d0f1273a1445f36cd30218d7289ac6e7788e79004d0a7003a00631c660268074f235c32430ed0b84426825eef34c18801ae51016a654a8b4c69ce41d9e202800430872d3c4c7d437ed1f324476791f5b59801910faaccc4744d5170b700e41391201af23a02e4e342d0021a1407a42d517507387c4018a085bfcbd254d45042d7a6a0e54d40868501599537a504e1bf2a61bf3240b40322b162871b9d813c853800548eff592a44d5101c8791414817141cb33fe4000abb219c34e601422fc54a38e20b2e000338090e2ae88800a28ee66710a1c70055c562a51c47071401d71c388800ad24e0b40288dbac5ae216dd714a5fba0902c59c3705c82429423a4b8add20c05d20d048537498273c87111110014cdf5285dfae079360ff93c9c54a6248ba482a099d42d67704ab3e09717953c54802462628242de37f9b75419005046f74907ac692a05eacc861fc892d8b50882401c5201a2c454e2ff21bbb837edf795576ea5d173a16d59d4127a97e35dd10624062c2b8bee8240b16e0b9355b0c4ec2dcf81c6049c0e5668b4cbb43132ad95383f7dc5f863be25f7c8fc6006d963cab82e28c0e88ba2e17d4c062a5410754103951b738d4380727002407644bfa51c72e0ec83069ce9eeb75238e5f0c0f8fa397c240255e025fc72e22bbbd2fe34ce0dd3cfd9003b01e4361f9fbdd6e39783405778e5d11c0feadbb3f260d02440785c1ac4a8390ded53381a1cc3d81b26156e099339289f401df493338a9a8301418104cc5072e947126a73b4d61ae61b8390c96e24dc1906716) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k39c3 : Impossible (Green19FastPair.pair 39) (permitted 39) [40, 1, 117, 174] 0x4000000000000020000000000000100001800000000a8000000003000000006000050000a800000002c000110000000000001c808014002e0081c0006e040180409 :=
  replay_sound (decode := readAt 0x962950b142f7296b9c0e517351a9f0c8723590cac8ea901cb21a4e10509554c94817f2b258b9a962a0197390f2195920248f3aa3aa4052c86055404dcea882aaa12506d2984db5d3de5f07c7f2c83ba28055ba25cb964fac08e2da8d261da7849fe434b171a470e280aa658820019e139a3c746ce806b140ec7b99c2241a01a8fdc9e7485c8c2369d21d7ce1aa3eb80b98a728655239cb801ab9c32005807c6d505c8d04d6b9c1f2525ee25b8ce7038cdf2a1a00654a02a18bc8751075c920201035435490c2364321202a2046806c8c05128f06cb970d9f454424e54a29faa5764f9e391592490d71d75072432fa2552e72e6405a4aa3fb014f24e02468019a01caa238a2aa487310555325940a55c849729acf1aae424b9a96836a14a05590fcda86c881803b3801ada7c72ec659fd9cd0bb141a02c34d4016927529469c81ac6fd730e0d2e4a59b7118b19910cb94d153ec32eb17202452bd30241832f438f6d6d9a2464ba8a160541571aee76354e5aa55c5cd43aae42423e51d52d2ccf12269876e00f13aaca6a72833390f27de73a8ca2c70f82644bb18a89e990a18e008806d103201800d5c92815065da016a3218a9c6b4556cc3750916ae2e3a57559ae82f401856f0ea872874c439f0c850c58baa0c68a4e08dc670a515bcd2e0c055a0dc000d5c92a554c2b7a0c594d46b4e721408610caa30c521dd6825ccb155271d595330a429495aa0a0d7dd38f2a16d73591dc064528d00f9d0326aa23399018e528a7e7487f691cb070c5e5d445ce2f1752a80486434253e6321bcec6a373a12a1a43fb26662e354343190401aa59e9b9aa0ac56a2af968a3a3b4a29d5357683734b73322a49421956ebb15086a485fea0f0503529a01a7a44ae3043718) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k39c4 : Impossible (Green19FastPair.pair 39) (permitted 39) [50, 1, 117, 174] 0x4000000000000020000000000000100400800000000a8000000002004001006000010000a80020000080101100000400801008900290000e4007c1103a0501a0409 :=
  replay_sound (decode := readAt 0xae392d42dbdac83d4885920a40d5b2296966d2c55006e43545af3860b78b96b07092127178c34ac624767266ba8d356403db5ae68c8d7764789d57d37b791072e375055491f5040753a841ab074d1a9257b62b7a14281d003fed156ae432c09c7931dfe990025500127580007c18015430c28918930929177d256050d965b8a4d28c19f494d2d5f228c0b68332bd6e22e2b1518ac801deb4345540395285305c00b723935957055d710cbd0b003689da8a14a2c50dfc80e15d4d5b455721de8a8a046b506bf22ad282918aa880a465b41a9c38e48aa9afe4020c034a00606b0ad1c61c510d65935534c14e1484f000db941ab2606d703c1fd47a41eeef9740d27fa8d385115503a8a3142b51915cd631a1f39628f70a7c6ab8d5ad1014d1562b51c45c06a31d719758514cc8e190) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k39c5 : Impossible (Green19FastPair.pair 39) (permitted 39) [70, 1, 117, 174] 0x4000000000000020000000000040100000800000000a8000000042100000042000210000a80000400080009101000102800048800210000e1101c1403a440980509 :=
  replay_sound (decode := readAt 0x95500a3538f2030a26c129aa0795d6dd09402ab56802aecd780144b59753719363b94555f480a155a933608f2f2d24bd1d428fc0caf670030c300c4462e80324307a006360d5d4a454a5f4953504af4d513200c2baa837bab157ed2732a96c911affda007225be47894c3896829153e202030e246133dc074d170ca80af0483a00da5b4c0746ae6015c996e815cc096dd70a1e595a909a8c70f1cae8c6e6585c294943edd738849e2d643015cbd726b21e452974a3b90ea69c9d5aad421e53ceca0286b2c8753478b93aa894e43bd5abb9db05dac925c96d29aa0fd5b5a267294a40195731dd20166265aac2462ae2a7957288775a8666a9540a8053a4c2ae01789b7003534b24356827880351e2a5d568254803966a5c956bf4bf266aa157d55f92a31b41578c718da0cbacb26b1f7552960abeab3af8328e38955ae23a67f7144377152950330a943777cb0e780d7f20193175431dde014baa8034c2d30368181a60c5492dcc60c53f865d681facfd829ac81db144e0e34c512c29e8e66b21b818bcb60ca90) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k39c6 : Impossible (Green19FastPair.pair 39) (permitted 39) [80, 1, 117, 174] 0x4000000000000020000000010000100000800000000a8004000042000000022100010010a800000008800011002c4000000828800010004e0401c048ba04018440d :=
  replay_sound (decode := readAt 0x245193c5374924467cf2bbd52945494d032bb2ba82079e78d096db1a74c4e18d3245bfc05e90d418b1aec861e575b746ad541438d5afaa62ea32c4670062879463e1a8d136094d09231446538e70028999ad2479797f4d49882a6e5815ed4c26300e061214196a985162aab7482b7dd542465bb90d8c440aff88fdde5996ed32c0add2b9738e256005e4025c1d7056e444a42c2e1951d324445a3292a4af115545a02f6c40f130f16da0ed488edda0bdab2216337929a7321ace4c53f89015b2194d5332aaf2fd77169963ed12b3555f58f170cde54216236dd0afea2fae398538132d44885c899c0fe0c20092614c41354aa7881e0d6ae8c7328ab2ba8caa88a6a6ec91d0021b15c01ebea53c0fdde721cc62ce0c915956aa5f72e3f581e43c2aba86a429ed63514ee22a8cb219e2e6575195c7e94d6492bbc82cf55c94ac14e1564c0cfd63ad127556642ae8094d2c526b500dba4a6b91a9ced64d63723a1cb74f5a12b28a50cb1541545487758ad25a7085a830631a0359458c1aabb5dcc43891592ea63806b253771818d91a2dcaeaf780aa14f5d1945d946ba2e33218c3cfc9edc8bd754dc34031a8d54034a6849665a5a6d01dc012479e60caec1dc351c1c698c16d9981a6698c8744bd40e819523483d28cec828ca90) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k39c7 : Impossible (Green19FastPair.pair 39) (permitted 39) [90, 1, 117, 174] 0x4000000000000020000004000000100000800000004a8000010002002000002400410000a80080000080029110000012010008800011101e0409c0407a040181449 :=
  replay_sound (decode := readAt 0xa1a0aca1b07d6add62365a4f85c341370014bd6098013b2c5652fb62fe7bf39c8a71b79f1c829398527ed560c6bb80a0abd5b9dc4c5bca5fe3719046694cb65431c65d646e4442c7686f7729434258d43ae77f88688c8ea2eb86036a6188d94e0188a1f043481e4059ac006a74657ef2a9252f39555001f7199e4322525ce6646b0a7c6925c9edacd28050d170815ec4ae579550008091fc9957061e2b562a45c3528b88352c563c69148408268caec0c5d19f00321d4807f34f9bc7076802765880b5147676963c6af34293f44afe6d4e5190ce6d6e5fdc62be019ced43f703f700321ad3c16c24b93b02b7169eddc7ef3baf6c176b266bc4bbd42af7a865d62860abb31ee5ea2c9deabb9543960cbb4f103274946553d4b2d3486ab7547315aa8085799eb4a3daa32c89cb407a429fe406879a3a5734198b52290d1569833e6a1eb1067332a2b327018ad400c109804bd267f20e73f9028286ea119d2d5cc8e85070a86b9411aa0171a145a82951799a0ca2ab97996fde51603685a93090f10b2c018d28f2c5cf75686c90) 12 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k39 : Impossible (Green19FastPair.pair 39) (permitted 39) [1, 117, 174] 0x4000000000000020000000000000100000800000000a8000000002000000002000010000a80000000080001100000000000008800010000e0001c0002a000180009 :=
  branch 10 j1k39c1 (branch 30 j1k39c2 (branch 40 j1k39c3 (branch 50 j1k39c4 (branch 70 j1k39c5 (branch 80 j1k39c6 (branch 90 j1k39c7 (leaf 84 10 (by decide) (by rfl))))))))



theorem j1k39checked : Green19MirrorVerifier.impossible 39 (Green19MirrorVerifier.seedRed 1 39) (Green19MirrorVerifier.seedBlue 1 39) := toMirror j1k39


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k40 : Impossible (Green19FastPair.pair 40) (permitted 40) [1, 120, 174] 0x400000000000010000000000000400000100000010028000000001000000100000040028010000001000001100000080000044008004003800c0400054008000009 :=
  replay_sound (decode := readAt 0x12aa38ab824aadc7733b75f216eebe589900981d846ec202a7539045ca6cc98e318d0300a1c42ba44ae49595847acc2da9d5f3275d7cde32adf200ee024d9c51d724389323891213372534055c11055555d7c808aef94738e7c0aa4a19190240b422aea8018c737b00a1c60be641006937705b31930b4299619b9926554e388e7e628848ffed89ffca180565527869141247cc3d26424801aa4b15ac693dfce936f7f0027bfee34aa70fd4250970a12aae9d5cd353878d0503b69c69aa113e7eb878f9bec955afb27ced5c447dcda48d62913e71cbf6995526247fb20aa1352878ffef0d954546895be2ea716a371883e8ec4468e72dccce708df33047b941e29e7ac677eaa7394624f1914e58e48813c5c4268aae346eac81f78e9c25f43212cf34c66f0043f7fa6698505c3096a9996e1b5b0cfa17fade27f4a17fad817ad7c754cdb42f90ea8d02bab0011e313a351fe29ceb4f6eac11e3037c8d757028cdc35863cfd1f60d7483bdd20280623f550658aaa4e8b50be11e3ac7e0a8031a42d25c2ee429c1219c795b5cd5b6e1814fd214287f8166e05e2642a17ce59e12e6f097391d59930209b9b83ab02e1e67c4ecd42f9cb3c25ccf1bc2eadc551c50bfd502756cd7890bf02852cecdc0bc4ecd42f9cb3c25cdd5b9a08f814853968053e43ab2aad756312320021b12941b09e83d202232963611c010241fb2866e4c3ec6ce03f52a406f9442cb39b1853a3af09d9ce40a7bab096d684ae754756131b75692a4bdd5853c875727fa34080e07567041ed6a4742b219ccd802cb64985602707bc1ecbab59403f518e3915d7370f8247827ee07bf9da0a97ec608829a27659a9aa24a31d02ff33a3eba710359a78f29f8276533c6710a159b42f90a72c64f3ab9a4a334550554b05a10e29a9153902cdb0b52b36e18442a485f08bce7d7b35b5842b48410a47782b505157f7583bcf53a42a13109449c007a85ce872490affeb1b78d3cece168292a47eeb5708508214807286868e7ed63868e7ed6388457d01685b41d50ce25235aa001a01a342c539435701a6cafff967004247742eaf4e85220f59daa3ab388756441b756048267896049d58d568dc8091178fa39b6253724430843521cd22a8131015fe52e00931ee5f124403f8286be2a6be28d1e66bb901e25c01ae65493d99322499085d599332604151d17fd84f98c5ae49a1a1249ece12460985390d85464aa80d57250ddd5d5993095d58535960fffcffdb93fec33f2ac0434f1bab21ffe31aa10d98fa1f2b98fa18c2ebb7d01e63b86eee2d67608bb01add0d23630b1d0d00f86fc6e57a1355c9086990298fb246347a0677f355435bab3fa4b7ff2c7eff496fc2836409add4595d5a5b222d18f19ce563966e6f790bab6b05b9a9aed27a8cf142f9d5ac292f9a820050bf33abaa8d04bdd9ab813e85fa89108bdaa8f568a2e3c644c68a9d59e3b5d34c4315a14ccd2a334eac613724895d99756eaca756d24569ad59a9673c4b989272cacc24a8494e4a868e5a4eaea955229aba8ba22a29827ce1c686b0528690ad7578e8c7e8c27041cf411b58576fa925150e341439f9a8aa4d8438901cc83341ac62104d5524847ff5aa2ba5013e571a16ed869a251c10cbc94d5cd3ab3272342cc9d3220375641d214eada5f62ff985d59530bab68688e975730bab694491928819ad04a2a8a90bea002549438a4ab07a0a10b5a8e6affd06d90be5db331091aa6b7334eaa64b05a5463454d934e28cd08808a456dac3d2f4238cda2a6a5bd3829922b7f199228600481d39ab48839796ae3a89b469907da623ec41396bacd582ae7106a99aeace6966e471f27c9a020068681db553abff5d5b32ead6fd4a28856727faeac668298e320533d5d5b4a29c973aeac24a8692551522a8294d8e23352cac72d454915b2d0344eae49d6193f6459d5c94041cc8348cd102d2927fb700be9014942495290bc24243246a3972a4e22211391e8ce09a9b465f482a7d3448114453344d8d5cdee107fc21371acbaa2dc5c410cd405412b348cc61dd48c10d30fa12d4139cc3d3bbd824af00295b056b054f65eec549abf7461196d361494354304c6a54ec210c23350484321304b4b4ddcc81c50be30e3e0fe4c4ee66853c60909449cf420a7b9823ca9206086e1826c7e768d2ae7a77708771a8b12b8c7ea17c650dae60f2371f8b1c463453d1142830756341236c9428935e46514f118400a462356827612bcfa92a12344a4baead099871824659a732) 11 0 _ _ (by decide +kernel)



theorem j1k40checked : Green19MirrorVerifier.impossible 40 (Green19MirrorVerifier.seedRed 1 40) (Green19MirrorVerifier.seedBlue 1 40) := toMirror j1k40


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k42 : Impossible (Green19FastPair.pair 42) (permitted 42) [1, 126, 174] 0x40000000000040000000000040000000040040000002800000000040040000000042800000040040000000110000040000110001000043840040400150001000009 :=
  replay_sound (decode := readAt 0x81bcc6b612ae6a95300302500aae55b2513214b49cc0de635b095718d353bf88c0305dc6c84504634067ae4c1ee6873e01552151415421863db2a8136c032394dbfb669500d129a983bc300861842f10a60a027d41ac8aa899f500d59a01485c55d514d62205c4295200e7c85ee64ec856003aa12e2a671c521754214d5d51c8175d4baafe1f73e721455c7362a262da8570428344eca0b9d38e290ba65d7b96d057354cce09468759f642abba9ab8ea84ba21216aa9aa8e109dd442dd535736a05427b25d76300a21056189c9c9c5042085059da50ae7420f5a0085e0155ca12d5933a212a40111d427d6c42407234c4fa71c50824c2968a901e1f0641017212f4f0aae56a09795d94f5106a09a08cc17b4c22d771c83d92ea075a07644cc1f5a096e29f929d038489a9536fee086db8cc10e54f52efab3dea88dcd6abab569cd927800661e34497c46ab80433d8cb3d789bdbec007676c2d1408abb926c817ce5115ef48718d071eea824e7005ab4a55759232ee5f502438594a33c2ca4000c0a54b9715f50cf509b8ea909bf6167036d0153436e3b71535343684bed5720155771701a1ed4734369cedf6802438555cd56a1e9d72633db804877642b94b8ea94214e6919636a07ad212067aa559480a5c83b2e453d95a3e7003cad4cd382614e1e4c433f5a0652635cad46900e3c0dbf0b066601eb0b0666028027ab6b5bab500c0c7cf300032e57fa129295200038e7b3e3bce28cac271e02ad94e170201c08ea8c6b2f6625c80b974db70fb31cff73125042e110095e8b729e028e06458f242e2a49b76c3f28109f29bd36963b355da174082170878c497761285bed41a6b2c9ac0013124b0175a02cb00722e417a47b758828205240172990ae4dc9c802b0c0e4dd360295390072ede44c844c840ab35bf6264205422f350856422dbdaac9090e11266917495f254149ae09500a612def2dacb03d96e4d0a4d0a011001b7e3c80036fc49a9cc9a7661ffec93b764c0d75a99e89883db30c0a0da0e0bb3040e093b40cb766153c4c4002ff804818e09db157032211401570301fe2ac458c400edc1956205fbb5a130262385555e0ccb84bbc19825442c83c999419ec0324302ba0ca2998821741903bf4ee090320c9d9090e07037920deabaac092fc34041ed9da2848184ededa3dc4b342310c809079421fe5489342050a932e26788f1801526544cf11c5e6188004eee08c12e32a4335d42499701b714dea004aab90a6e2a444d48532a422989201914de96611900eff04f624537f7a858eba218813b1fb8012993881e0cc1540bb4c80c1162102007604f449ad4a912402a60827108c82cd4f4450842310caaa9e300b8032cd32a4038f5593c207f933ce300ab091b6eb36cd32a42006ffa3214400dd2d4453ed1244911ad80bff5049b35eb89d384b37a1bb24ece08488449384b9412e500ad6e1447ace003824eee512ed2b6a02e8c6f3823edb512e08a6e23c2481518c123b53b10466b3ead4702a70efea41f1334a98982a05486d229388d2b04e4d642136439e9df7bec209494f2147c9df88922631ce922f2fe742115c532408c0760de2289a76c1db4641142136433951344508cd91ee209a10422d46210393334a97531b7e254831ac8938ced9db38ced4844104c0185d44a8bd310815fe201ae08406cf8977deda75881ec433561080a8b1404f99b2111aa4026c841296256806c849e01ec5c58040fee2ed35a5c52c707645dad26cfa67791d675e02d24b701e9ad256a02c07539dc46952c6e5ad3dcf750b0d776387dd43ecad9046d0844347d8c27ff79b7e3084245a255d48c230dcb8a9d313f1153a20d416006a830dcb29620851ac0230b83008c28081bb96e5b9309b7e12d427bb88bdb5137dedd825c121b45efea453ed4aff52a0942806d16dfbc189dfc24e4410999b74ecfb3e8951320a89504a18b01e0109622a427c4252a6a00d91f67ff2779c00e23a0825fde45dcd381c51f1a4c0ef6943816384d258a3b264ea54312c4e8064ae62723601005dd880fbc94b277e92773a1d70409b58587581f96c992e393be412bb9dfc2be20b6fe20aa31750079e0b700ca54caa1d3121a97530038ca8423711cd479ef698118a8d2b527388c3b34a7262a3519509a10a76ea629ba90716) 12 0 _ _ (by decide +kernel)



theorem j1k42checked : Green19MirrorVerifier.impossible 42 (Green19MirrorVerifier.seedRed 1 42) (Green19MirrorVerifier.seedBlue 1 42) := toMirror j1k42


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k44 : Impossible (Green19FastPair.pair 44) (permitted 44) [1, 132, 174] 0x40000000001000000000040000000001100000000002800000000110000000002c0000000001100000000011000020000440000200007c000020400540000200009 :=
  replay_sound (decode := readAt 0x1416a84aa81281281f6d5ce709151c448a8a104881b10dcaf85821825244246b26b45410d5203048540d745784b192233296404b188cc201fa8350c9708611ed107b4d107880b45a56328b8812a3a117107bf9c84d709c2230e1cbc7970ede09f40691d78a8e28ec03a7dd4e3827d66cae2e241244242169b7b58526084494ee432a1ed958260ef9c02aa3e490d28ccab8f68870c90900528ce192604911c42e6f68e90340f08d6c2f140d50e804303134621f3677a53f3622d0c88436a208820c944d08239106328d80c2eb1c743238ff9c0b08710f77bb6709b8c07083663b2c0816fe083644c9a8042173d29a914c6ed610520d0086349077845d7e28860c61c6175841043866887e33c3471aa4c44a8811caa88e4e2123064afc227187173396a192ef4a359e1a868c8d63544133c3918c0db88bacc3a8d06a8e291aa104a8219c102ee438354403dc671e08258710e4630608410ca0718a42308586a9ca14884e1352446a165c60dbb6a4256484206ceaa08608e24e3da74ce2430cf28d1ed0910dec8a0c64bbc359b21efd48108486a1abad16274dda313c0df8b6dbd224824cca8f082ea50c87b21898839820e4865e464ae2deee1df53d1ddb38912e740a21177acea8e21042a98ea64350f6f7f21242a48e994c0e93ddea2031976a07b8005c1307b8d622c4d084322184a724e54667844eab25b4aef79860d3c5714985c994ef14e855a550ec00d303b814128e6550e8543bfe28fbca606877c11f66cc255a2eb0c9894c89778806fd410c835182ea4bde4aa5e664d00864c969f0c5d0c747043917663121ed6a74bcb6de981c990eccfac21b4c4a219c609520bcf442aa903f72cc3271840e0a630a430a6688c990e8721043cc284c87549925d4d1a538942124f20984cc29e92f922d3395267dafdd9334099c90385ea43171f381a31728529a2fe14c5085fd2998616ad395cd0532603af5421820865421954d4cbd508280b82208eb104d5e508833291d2c4128527f0ec4f290f73264ac9e88ea8b78589841601d0927e6d7ec4eda4312d361487b5d5d7309baa8820684624e709ea8218218609504248907243f78121212705d89c5fc3b8617720fd8fde48461130bdeb3aa0149110a1505271270ca9018840c1388090b8ca2e21fc9a0a85521550a772f4a5398a905374544e9040713422238829aad42c8340d748cdd0a56a825c267366446662293e73382ba835504350a8ea153511af9230b2e66971fb220fec5a95085c1cf42aa015aa2d296a404aaad080f44f4864413a411742ac834451510f272609e8c9132a31a49e21e0926861608792a04384a124d54b4483a25a855e42a80100583062a154487d4ad17a8914616ad1a131e30b488c0531a1b4c1347a8184462669a2844484a02b8ec943be72c20951822145dc7c742a61942c223b728810fa1207ec44b399933cb199eced2685e61089434309206d79214211e30c1e427dd5e594b364290be7dbe42508be4c04fcd3ed3be8a011d2128a49b98222a189657103a5098f1a75643bc4a38acf74a114af0da6bf704233441c99a0a6cd32f96d4cbe4f1425e14d5e895c584fd6558825f721d946634f098dab49090a66778d5802e3d7ca124cb8d542f39a18b89029f33499cf2e8980e79782134a9138f6930bd1bc64c9a96fce7ba956fa90aac75fc205ffa8f1d7e3d2dfbc11916c64e94c26c6038c10c11e584862b04c118a2c64cd65306f8c9da553b3b2064f14c2a9320a8d1c21e66fb5df26f04d4d94cd2ebcb3232578463422a9ce9a5d9054ee0a92be609bd0839725d285c99a06f83ad3c23275e5c788284c293bce351e269c8d4431e1101d31c814172ad0a5d68bbe26c2017c1f0635e0cc1fa4051080162608530e80c8192ef49b88259c6901b2) 12 0 _ _ (by decide +kernel)



theorem j1k44checked : Green19MirrorVerifier.impossible 44 (Green19MirrorVerifier.seedRed 1 44) (Green19MirrorVerifier.seedBlue 1 44) := toMirror j1k44


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k45c1 : Impossible (Green19FastPair.pair 45) (permitted 45) [12, 1, 135, 174] 0x400000000080000000010000000002002000000010028010000080080000400a10400000002002000400001100080400220000080412e1240380400a81002e04419 :=
  replay_sound (decode := readAt 0x9d31153fbe90f1ffc6816f1035f247aa7c810955041f6e69c612a712a432b9e4151095117521cd38cd8e10420e209552629392a34c7104ab933e4e2015ea46df485d4bbe604a3153c09509c994dc801bd726e4d49e54834600678811bd1077d254690b630efa4aa804c7301c005402577930950024a648c7bd1b4a29f4821d46f4690c112a16860d899830127c7104aff18e2446d161613d5fe34d20a7bf2c82f4c18c91095ba01000c60f03001a2037d285bd0842039e77b9214b1636ce1a021a7e4616c7d0a783da22856ec21a7bcdcf98c70c34fbebb24897306922617336e230cbe1cc91e5648bea02fbe0d11484a57d500038d096a71b129cad41e779d508e351d906fd500038d196a44a5d27ad7d0162080006fd4216ff06b2dccbebef83403a7f8ad3d2e35bf35f7c40073583ba9f95c03dcbea64f0082261f3bdc90a58b1b680a2ddade82f04668c5de02290b0a55ef4e0d11421b7d7642538913b0a560ee118228470dbe9c08cec295b74230230e1b95df5d9666e9016400764b380222228d2000999ba4059001d08e22710fd7087c402c27d54000e35f580a23aa25312821bfe754211d906fd500038d88050394a62e3437ea1162e27e5880b0b616f096bcf2a0c7511423821b9501717f0a787730cf08b9501d306e54899c710cc91469000414d4c0098403827b42507dc85b18b18881f46c924b925edce357583c1acefaa0194680b069070026943f8c1a41822fcba3485ab997c25338498f6b7ed12f7df84720bc6ce549d00aa365bc1a08e2dfb403dcbeb4c80bef834915a7668fc1a488e7c91c6201c2285840b867d2a1445cfeba560d1b952c5e5efb30fb33f91f7112bfc92a20094f3a453a22b8a62460cbbf31d818310951b4e9b554a7550b6d175cf85bdf54388d1154e74ede0947b357be92a4288bb6fa4a984345f7d2576337d38d7f31c475221d9cc27388bbecc429be88612af493be92a7492a3edb5e06fa6093cb6b9a796ccbf3af6f4a940499526993be790130e718920270c28e44dba20db616c2f7dcc6dd126256790949531223ddec08d6be74c44956ec0f3d77d4add304508d014e1111efa62f7d2d3c7bdf54df46cf13cb4acdef732434a61ce7e22950f7cb981da2e14766f851cdefbe88a1ffc370d136d1445001985000de57a919c999795624eed6e2bfb6767183186f8c3ffcef00b4d18a981a3484748402ea6402405dcf9529499fd3e9c5a1711094c34e01e3386296792bfd11c2e82214ee5548985df46dbfb1873c9837a4dd205d994e3465c8db38680f2aec929f95205403fc452998113ca847d7510b9ea4447b99ca8eb60994b7a5b85becf2312a5c9724aa63c0830225531ef3128f37c37da2f972014a249945f50c0875b45c8d52210c3351d2a660162c0109500ce744302617bec67f7db644bef097c09f4c0063249997d22619a0f718450823279df6d9c0b508625429f4cd76c10845254208688c037d18e854611461c008d7550b7d13501e60c61d16fa10023131af92b10066afbc91105ee42822842704d292a41d2210244018669c1080a94a109c119a4a88118008229821726692a718158b387ef112a46c42bf92a646a60c06ab4e983f7888a74e484e08c02b982a70c22fa60482f0570102014c02b9810c6f76260a8066a5221c114bbec4532b9efa82f39b91bca9b12ba28c499a458b794cd091d50bd508b1611d3222520ee710058b38210dd0ba908410408856d48002995321438013008e104da82284308019a008aec411423340104238de74411544e530e214a6694a109489000822b0b37befafcc43053e20830804a983006a8c674a10c9519f988646bfe802408a08ad0952117220dbecc22faf29d42d4391d2e4c3279d62c6d9c3003d908ea8007b1046dcd1102e982e877c02c4edf2a1a7624b9174c48c19c5cece49f266f98e10b922694c1b31c01db0940a0d0a690fe20ac8d224b961f87b3a61b676c2c1c5354b91b670d01e55d92552e57a9055b3e079320270ec58db616c2f7d989523491004f139ee4c7c77d006950b4646debc00430f660cc097adf70474b92453908951aa) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k45c2 : Impossible (Green19FastPair.pair 45) (permitted 45) [24, 1, 135, 174] 0x400000000080000000010000000002002000010000028000010080080400000a10000400002402000000081100000000220400400092e90091c0402a80004c01109 :=
  replay_sound (decode := readAt 0x2374bfb7ad25707041ee70a7ca1cba52409bef1510a2545af8a982434a5549292b94a4224a20400dc1c8b53cbc4e28b5f36e83467efaacce2054ae02f8b151b41a9d296b56c2352ad98dd316ace68b1518a89203671490f332c790b4a1a6f9c542d916161f6909ce71f1383f69440910802a4a4153463825249441aa91e6f95847920437623841aab87983479120d485dad4612311f77d1f66093a32250b0354192bc39ee6e1c4710a7dc65fdf66ca78d1e46ef06c1a38b2dde5ecbdf5a183471ca621c659a5be85b94c420880c79a8a404a1264aedc4a0fb8a1c7118eee9cd01502d283909621f339a1f3650821c8f24aa3b705a900b8060d50898e3ae9a9198d3a83cdc3493fcf18371192a328556a16d9526f8994d44a853ba2b87145b8e394882745becd9684ba8765893e26c7e5ad0d4316fa8ea820e30c75071e26389dbe883c8e2723a24d76535158492a3c9bbbe8e3338275433ccfd88389504b2a78a02cac47083cd5dcf5d2c0325667044254aba0d1bf52040b675e744724a00b38691678a91890229309c448b60624dbe833e2a1788932a4a88708932aa137ce108b827d428253194375eb9cdcf6a3371094bea71174c38a125327c29e15bb727de216f827ed20060ffc02bd6310a7a802c4beb4a14dfc8c608c92a1355d10e010414f4bf95020a79436a455437f3249d755718b07bd4384a470d4508d175371493fe5345c29fbeccb257c15c6383a894c8c8a3c68e70a5348b5f553e16a450e38acd5083fd3fe50c705a95ea06f5063444a9c419bc810812aff4712e74913493a1d522084aa4270784dbb7638bfb1120a612c89aa6241350efaaa71aad68b85a78c5cc8e2e4f2544d2479e666d9039fdc7be853f991c5c9e4a897a9432025c12201b2089b640424531f331013ca4a9092a325429e13f1c05889502fcd2029dcaf7d75390b1046254b1c5344b1b4a1c4a0c6255209f8ed17df4952570df66488d5059520218e0ef8971abd2eeecc8289520e2840d3853c448a197214f539d2864acd250f088425792b173a388cb28a18822e4a843888311eaa1444c209491fbb2d435fe156a46ea8e5f385ee447d964af8c7feceaf732e599bb155334f3b12d6fea6111c3884316a11ea00d1d375421252547ee4a84a053ea8c742c212a199550e48a114654a988214f2559550498e0a7944a9c508131a214d49c4a85b2ca98d7100f7281ee16138612808c4a809d1d9844bc99132451551eb12896fb35529288902bcb910bcfa49c11fbc2405df23bf62700922ab548f1174a1e58184324b18c61c6f90b6ab80) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k45c3 : Impossible (Green19FastPair.pair 45) (permitted 45) [36, 1, 135, 174] 0x400000000080000000010000000002002010000000028000000090480000000a10000400402002080000001100000000220402012410e1002b88440a84409c01009 :=
  replay_sound (decode := readAt 0x1cf5d9cf539f72a0e315c58885f551d71ea234471ec3b04d11a430edc80f254460734856ec4337509676d2709cc884aa8d2c210ce666dc4ec9fbaabb262424904ac5b44217d55420c23558921025254c2552d96a43a3aecb31b846bf88d7e6104aa6dc217388fc5aec2c2d964aa86142f4ca121298f422540ab2daabd4eeba75d39df4ae1f7d7656db7670824f7d8f6e2a9de80eb6b8bbebb24a8800ddc058eb1444aefa038a278007fc9508c2a6e2efab6b8a612bbe8400ebbe809c02c6dac41b9d76780b3f46ef06a87eefbe6cca366990a0c7513299e481001262ee790801e54c1ee6af8849a8c2d4312510850c9f4c92a16fa4280388c0ab925434e200046300c0806761084ab0b1d75cfd26bf385eea1846eb1f4110226b3043fe626b4c758c8254808c107925626171eded9c41fbc499f3254c1705f2f0695ff2d25421953df4956844413efb3c9c4001ccc01bc46cf2a6160bbf8bff238bff23b9be5bb0586c412a108bb022e4d7c8c5aebef05db8f3e46a6ab88ccd16134210e200cf9a890d39aeff3d1e46a945b956e24f23f9f8200f99f3c311a8102b1b440803e67cf0c46a2431b9d8417fd965a84a1f3c04da8a35435406c609219bddc1b362003cb54595623041084e61ca2d4241ba61baa2a3260c3c9c2688678261e0835571bb8284df3e6118a009c847081c80655ce9820460a1ff93bba888d42a7160e0a47e853d9654faa9c1803cc254f5a7fcd7e9543216d186a146392355c218904037a16ab9696071ed29a6e08ca8445ebd0a62404ab510b767a9ce3da49cc1ef84ab51fa22caa208be1c98887e8e2c0ccbe523f5818c308b9c29b4c2d7a95c3ee03f48cba618eb519e692a8679e46704711062e07fa67c30fd969834401cbc8c25438905efdbaa32ea93d20c3062546d3045c0a98eb0aa1a147548e30f16238152435df88a00d421c71aead600d2079b8243494c289254c0fb8106d6b0138478aefd77e04cd588acf002692886ac39e6095cf13176e3459e8ea5173f705095884e009530f1df72) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k45c4 : Impossible (Green19FastPair.pair 45) (permitted 45) [48, 1, 135, 174] 0x400000000080000000010000000002012000000000028000000480090000000e10000000082402000000001100000012620000080038e104018840cec9001c11009 :=
  replay_sound (decode := readAt 0x3e12a312a35c4ad5a4add9ad2ab4611843063444a92bc64880218f96932272189502fbc13fa45cf44312aa75af4445ca0d70910816424f230c308c144395c539a7e893df453e112b1044a809c22542480cb0537d514f7f9042623255455145257ed5777ad1204c15137acd88c95509108473495c8558d77d2542bb49a5d4f8a90400d96f324887d257d6490b05146017ed0234e10184e1b6030406fa9ff0b35965c2180da7614c6904910f28cb1029e2531bed16ce4c5347a9107cc7a1003123e65766b02a08aa82b1676d2d8251a659891289208446f21a89551c185325b0f3230d977d24d6254dade99020450db40541941844ac032542765450688014392bfa8911056230917e10c02bbc4a82257225450e3ae6ea52cb75021c4a86255e21208950844d61303766954ffb03abaa3796c39df62765d910601182184df407ec2d83bec41492ec88312b04a4a20beb086be54087111ada4ba9a3514cd1aac9a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k45c5 : Impossible (Green19FastPair.pair 45) (permitted 45) [60, 1, 135, 174] 0x400000000080000000010000000012002000000000028000400080080410000a1008000000200240000001110200040022002a000010e1008184641a81041d09009 :=
  replay_sound (decode := readAt 0x26ff4877152e2d44a8015d5075ee254061794d112a118302fb33bea81607e92bba90a6fac2a8fd0ce4a8eb15438bc974c19dfd408e12546d0479fb4e255c508b9714ebd72ea4346559a537067e82df7d3828061009dedf428c67eb8aa00644a007003cf6b2e441286728065b25484f0c92a40c3cc03255418e18a992a1009d489b58a64a985c625585624625421e6a75a3cad3112a70f2ba92b8ae0e0c9508b525479189508c6861cf4c18522da2ea273df646e0459e809c63065cbc416a4a8e24a821d2981448e344f5b44a913c1009f7d78200c50158d3840183d9451e312af040693cc82a6ae3ba490d21382f35a9f32546df449912bc9ea848c200c5c8c3308931138c3bea13116a3892a0879167512388930804f10b324ae02270a23255d94019599aa4a893c7495e74150b7d0b65589a9a8) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k45c6 : Impossible (Green19FastPair.pair 45) (permitted 45) [72, 1, 135, 174] 0x400000000080000000010000010002002000000000028400000480080000090a10000000002012000402001100400028220080000090e1004581409a81041c41209 :=
  replay_sound (decode := readAt 0x6e28a3c6ab9a9508aae004b8a4c755c008c2ee288a8a6aa3c6e28f1aae4c64557002147e9e278b4414055774a41c00971451e355dd29155c0087e8171570862ca6a4aa89dfb200d70151551cd5cd412f2817c8833132844e5094d16bd45e7538e273b708314d18301098f5ab94c8a9a82b86d50061774cdfe36c02540286bf715d4808481754265bea88485d2a840011f06be9b1b0d80a315f7d184287915635256895149509450849256f5514550389e0c29636f65a84a0ba749c10f97b8f2cb7df596e6a738f98e5ceb3420041e62101620dfa9aedbd852aa8a423dc8515992d5e1f5cf4b5ce011d2b7894542479df62c3a5df655bd588e11e274c4b74cfa3cc33ce99542d2360945726700b6285a52c2d3c5451e6c10b421e449053a8b647a3b8923c84710010073a8e9000c108668021e27491bee015f0b4055029f487b42d00a6a8) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k45c7 : Impossible (Green19FastPair.pair 45) (permitted 45) [108, 1, 135, 174] 0x4000000000800000100100000000020024004000000a8000010080080000000a1200001000202a000400001180400002220000044010e1201181401ac1201c41009 :=
  replay_sound (decode := readAt 0x4c1dd5623fe99109f007500548bdc48d4a2aa30c4ef2d455c5690618708d54d5db68eb13e3baaba350071a94d29500bccb8bff512ad488635355cd73b364c89a08fa0bea9b551b5512ad5c929801faa13b12ba4b721260c91b478aa328468299601557b2f5c3880238b478b4335508555718dca5b45aeb6e0929551c1c431710c60553410c22c46aa967d570e222631802b2ac3943212027c2c9817d4a9b845604ef0138c48a7fd44c3cd2848c6033c916ae3080e54448a8489f3c548684220716bd98c4202e3082aba49ca4246928e5a419ea8d512460afa2a12d6aac49971fa848c8494a888aa50a9872ab9010ea4894d645c853c01aabf86da58c22aa1221490c45a64a8e24a842a8e2b68aa488e24afeb3047138011a5d1b8d65afaa160a42bd5d80f263787baaa551dd5c03cf7a80219be81dce9d5701d70bd491427796242d825093355df5f50073e48cf10015884fd595bc211b1c1cef08c9da8e1353c820fbdcc91153a01e2be9fb890919296a6f178020a6a8) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k45 : Impossible (Green19FastPair.pair 45) (permitted 45) [1, 135, 174] 0x400000000080000000010000000002002000000000028000000080080000000a10000000002002000000001100000000220000000010e1000180400a80000c00009 :=
  branch 12 j1k45c1 (branch 24 j1k45c2 (branch 36 j1k45c3 (branch 48 j1k45c4 (branch 60 j1k45c5 (branch 72 j1k45c6 (branch 108 j1k45c7 (leaf 66 12 (by decide) (by rfl))))))))



theorem j1k45checked : Green19MirrorVerifier.impossible 45 (Green19MirrorVerifier.seedRed 1 45) (Green19MirrorVerifier.seedBlue 1 45) := toMirror j1k45


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k48c1 : Impossible (Green19FastPair.pair 48) (permitted 48) [6, 1, 144, 174] 0x4000000100000004000000100000000100000000004284100000000104284004000000100000000100004011004900440100004804384104820940540100824a91d :=
  replay_sound (decode := readAt 0x18cf84b2141284f8a8008504a834fed8284bcba04892b189580acf914969399426e20208492b02400a6b3d524c1256310a4b59edba8483b2881c4a5c631ce720d9ea737f77af28440000a6b3dad40de50cd632503be89b940a2446861a6350a5060a13e988ce7a250486b6a4321e486b6b17af196d487549224ada8062ab12020946124801028868629f500a4086841ab118a40868ed62029a5180e6480a48d4a90801406405a082194d3cdd018ed60425621433476e7be8c410469a4060e4600641041a8a0941a00f5e7a76b05172809babc13eab680a4ade19a11008409f53b56d4c6408669882498c231420400f260f5b6c814480a4c8f38cbfb2575489f6bf31020042861821820121bfb125b57e6508fec9dca38a123cc8b12218a0080b3d2cfbfb267bcae2d881a8f830a6555c7edbd780a3cc5108d2a82a50dcc81e0c492abd80a0a88148894a1aa0630153910fed6c8824932c600e3200a8868c4cdfdb40776c7b43143149cb41157c8c334d0506c37f214800319a4879e8eb097c8d41b40c1f114d41b11f140441a50a909469090002a406bc8500214020d2431d719f28451621aa6c98e226530144436256300a4ac64979bbec7e36ba9db1e2b707b80dc0509580b8262a002b7189581374b8da00adc6de40ae2692b8844013e38d5286f23681cccaeea173fd4629ac74629a886a95021071256005234aad55222810e24ade00297f634aa034a2c43108814bcb61c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k48c2 : Impossible (Green19FastPair.pair 48) (permitted 48) [9, 1, 144, 174] 0x400000010000000400000010000000010000000002028090000000012028080400000010000000010010001100490044000400482038080400484054000480a88f9 :=
  replay_sound (decode := readAt 0x4992aa42467178151024425424945490014307b00ab80ee43f4102e62542ad55f4e2542092521250d70c458401841062ae7d3b0f0d54a88346f7006aa565e00d4834487953e0d343353aa00121cdfe048c80c37559c9585110310572084a8789ab52eb7a7190a801c1a577a1b10c818310520c1b510bb1d4f5c184320d67ad887b114115a328c113a3205545048067ee22a0142ae55df8943115203898370072d312f6a4c48e86a6b791503ad0f01e2077f20ad2f100ed55acdee817a3142308002058f72337a7ee335142deaea3545e8c021b50400550dbed37e10c3558beab179150c208c058b2c50eefa7020d8b5d17e5e8c5492eaa2d8f765ed9025c104341b04615c9cc7b54823146c728669022ab8407bc2b904abae106690d6531dc2482803dc429ab84aae4021131dc2557200f77b770954dcd0c81625e945200ec3a134d8f5bf95512b285b1f543a1344ac82ae0ae6aa010a9310bb94515a8483160a53435631086804004241ac738ded8c72e410d40190cd6d0097fcf4d5d520d6310800641edd5208d53432138c801aa86898773a9a2ef3504d2a350421550976ea9cd4bff900280af58c3392b482157331229c8bd9040adb9429042ea8aac5a104bb99d5741b097a922080b132e2785cde26dc9430c114d64b9aec1803f9d8ea03f602aed0513db92418a19a412) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k48c3 : Impossible (Green19FastPair.pair 48) (permitted 48) [12, 1, 144, 174] 0x40000001000000040000001000000001000000001002801000000001002801040000001000000001040000111008044400001049003a0124104840540104384c659 :=
  replay_sound (decode := readAt 0x306e7903d1920fe055a15480030c6bdc9a9c009078842a1a7950a592a02a42a0035405e10842a18ed7278104e2f36a1801903b4ed6202c4b4e67f203a830d32000112b92686d5b1b2db63babf5c95ec03dd4849cc4f4df006ec421e86849c2002006ab1d0aa3bf84c4eada411d42a8150aa18a119f15026465e8db0c96d0d284bd7c421aa9047da83281189c6434cff1bfc9693f19e52564ade086a8b1c069000e9a3a8602412a19000010a987705190180a9849c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k48c4 : Impossible (Green19FastPair.pair 48) (permitted 48) [18, 1, 144, 174] 0x40000001000000040000001000000001000000040002801040000041002800040000001000000041000001110008004440000049003801240008445402a00119249 :=
  replay_sound (decode := readAt 0x6bff21fb248313b405015026e08c4c644e962211404eded80a08ca08d820c2de9e9600c1ae0d19e91903b49dc0d4c75967d9d9040837cfd706233b8882075d3f5c1884ed9d9823ac44233f4f4408ecbdb20012599fa456a31002f1095d5b12b51a7d8d11020c248cb6e0106b838a31c2225bad46001bf04e31a8256b8095a8174c9dce3795a17160d08758d3a0c50086b6f792b7a5010bfc81af02450463f4c18ae5b9495863c8d81e3007e7be608eb06f0c5434668d18e188428f777a33f918c60c4507d762494958402eb081ae18806ae2f44219d96a73df7063aa236c390240eacefa2222c755766060e15042299e94e1115984556a20de09066f8b7252867b61d700fd0c5c98105030ba51375e06508321f6932c8d1dee6c5301405ae5918f203cd2c460815c9fa24f25716234a70bc21c24ae9d376a9a77e19d5db90a44f6f0b9b84a31d418ead2dcd789585c4e09c13c24b1256200fce32428902087d251452035f1c0c254c24a7f63ad012e4a1a31190486fec75a0207740605e6a6742311a43b4edba6432250d188c83fb3b54024ba64ceb9c050d20d188c80450d188c85d32e4a1a31190ba676eb2d27304c11b0184ae3203ca0044bca3046c04ae3203c8076c1f4842141884056a107a20d74c40f442ae6e0141635c50e31420c50c00490fe90842831080ad420f4419218eb267f6b3b057fd22085077f898821518c3d2643d0117e20c92adaa0fe94342216cecaca43188ebe061b306b50849882115fd6585bcd8200cfed843c8c4f95d45d91300c110a027ae46506013886688413a207b00d708842030d2100b84a101fb60809b95a56c410c18f9b99426a61aeaaecc0214f10dc92b3549592b086f55e77be326e987c838461e441d967ae404ba84308a0546c2526d9012db077a87ec88240ba902f5480d70292be3192034736c958d268d9ab4b0a0989328436e23c8ea113bcd190240f1196d9ae867502a36f10240256242844eea9229d20210641a) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k48c5 : Impossible (Green19FastPair.pair 48) (permitted 48) [21, 1, 144, 174] 0x400000010000000400000010000000010000002000028010080002010028000480000010000010010000401100080044010002480438400480084054a00008c9ec9 :=
  replay_sound (decode := readAt 0x15446bf720115720a1551171f24d79088aa10a42eb88c96a10812e51010b1e4087c9085575570911623ad0b9eb90daa9c755c48dd51bbd0baa09eaae9185b8d2882f694694826d5d54137aa6ae890b86bf211528d5d505d5c81db72ea879b88122784b842ae08a118d00384555754957b881222cfdc5cb4b502a88a84c7f88aff2ae12a1e6ee96e12229ea8c12ae1e6e08aa8a347d4ddc0cc1894a84cf725b891f5141dabb6525750f2ea76ae8b3d683d256435712bba28aa1d426871b8f1baa503d6aaa94baeda87952e89399db9c6c0b5c2b9029a0ae29442ab8a200aaa4df92b009dc472ee10a02a68a42a6907e227da480a6ab8012ab8a2aea8a988ab84200aaa0740387bd2d48525c60ea01aaa44aae41842a290baadb942b99d555c22885dbc8175426e22040ffaaab80aae41c42a42ede40baa11c633d6a4a29a9013195762345f942167a08dc1842296bc754e60f725770cb08a8826b3d69bd00a1cbadbc05178179081d622cfceffb913641d4b3f9e83dc8b8a6a6e52c9bd3ba2cf73d4e60f73b4bbf755b4a4f100656321052d67a588405c505200032800829689db8829eaf1007885200cac6420a5a9c6ece7a58eaaec84201e244a8004f2c884b431769490aa969a9e8829a99099922228457ab104400a0edc5351285080bb5d3749aaa9213eb7072a004545da09a978020a6a649c652973570404e303b8eb712) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k48c6 : Impossible (Green19FastPair.pair 48) (permitted 48) [24, 1, 144, 174] 0x4000000100000004000000100000000100000100000280100100100100280004100000100004000100100011000800440004104800b801049009407c01004649349 :=
  replay_sound (decode := readAt 0x89708d7152a8050c055515def29b84aa59bf35009302393c41ae7e50424a180a86b8a186a90608eb6e1c50006d2605455488d95aae086bbf182407a605485d31967eee2880364bd64280b86cf4798c06c8c694388c05c40e2301b25ea388c05d9e90388c44c9e4ae2505230172734ae19029e8e84d435460dc0274004c6b8a1381156eb1187ee82500090e03f4256994054830940014a2bbfb945610852002150cc09729b6f441050aa5912952e814c8dc34027fb106b84124a954a1859fecc651ba500220810aa826546a995086024808ab8a4342bbf128622ad16dc987e6d0ae2aa826e5b6e08801118d86c20a42180b9118c8bf082908602ecf4b3e6af0ae1438405c287182b82280b850e367a59f4052aa22a21841ba18abaa076548c20d8c8841570eb610a90a866022aa912eec13349c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k48c7 : Impossible (Green19FastPair.pair 48) (permitted 48) [27, 1, 144, 174] 0x400000010000000400000010000000010000080000028010002080010028000402000010010000010400001100080044000090480438402402084a540002324f249 :=
  replay_sound (decode := readAt 0x25494c6dc30d51bbdf52a8df1d761fb17d42a2190c24201bb5b5ca2803701b8d22035c80c321749b688424629a0964d88ab0143b434c37ae1a46179ac842e3c6aaae288b8f15060aeda861251aa2cf6314370ab56d28dd130bcd726c6aaa9945509a874818b9b88da9571500a2aaa3bb725546d29703b5b676ec9076d0d55d70c86150d73441e240562ced9574424550cd0811db2cfe6b60a986054800814c17904ba1ff6881220366b40029e56a501982e234354514d5c037880856c1444ad37489b29427f88535849b28044a35800835104015b34a3454bdeaba49f6a00d20a54d5c134574f5574fb9226ae52aa125ddd5177d400ab7619b4725880147f52f34d1428fd86ab90604d3c4f17867d414f804049a099b0fbc5a4c9b2bf5e9ee665100e81803b86c8094954fc4c28c143a2694a0ab104f072a004133156426711fb786f761090a0c4f1001011fb29ab92) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k48 : Impossible (Green19FastPair.pair 48) (permitted 48) [1, 144, 174] 0x40000001000000040000001000000001000000000002801000000001002800040000001000000001000000110008004400000048003800040008405400000008009 :=
  branch 6 j1k48c1 (branch 9 j1k48c2 (branch 12 j1k48c3 (branch 18 j1k48c4 (branch 21 j1k48c5 (branch 24 j1k48c6 (branch 27 j1k48c7 (leaf 147 3 (by decide) (by rfl))))))))



theorem j1k48checked : Green19MirrorVerifier.impossible 48 (Green19MirrorVerifier.seedRed 1 48) (Green19MirrorVerifier.seedBlue 1 48) := toMirror j1k48


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k49c1 : Impossible (Green19FastPair.pair 49) (permitted 49) [6, 1, 147, 174] 0x400000080000010000002000000000020000000000428c00000000018a100010000002000000000020004011004802200800100010e14101600240a80200304291d :=
  replay_sound (decode := readAt 0x7e98efe45109c482a403b5d90a5000600371676c3a8320a9c26b5f820b77108789e7b74685900df4a742a90f50bf4c09560077f4cf1d24158e21098c3c206c8596010b09e0d99a007da3ef78834bc42ccd001e2dfb8853244d40dd1793f5af10b3c256a0ff7640185083092a579e1e084f06c15e4d1340cc3162acd31f98ed0a8941e18e5e1300583b4bae530ed2c05952e46c4262bb0800678402833162a841393ce4909b4ea4d1c2026600375bdbc3377bdb507100827101c449d1344c0865280062f30c4e6ec3811db006372c01186ea9ab180086cc8167310f044c796021f2057c901670a09842cf30b074c35cd7304aa405b628414c03c778485e18b4b5160333deaf084401f6ee33d654c0457384b105725a85301a43c354bcb29c3d878485948098200d04fac22a4a06f27880c4d73e0d893c58900f1601da2bd6695d101a5ae779744c580a03a2f30e3a2100e8bc039030124a42c7888ba5f265aa0100770091973c812553644745408440a257844335c5eb88421114ecdb20d8e0ecae64a710202ff0ea1ddc364029899e93340204956610251a27d80a5c1082881021b0425b853d7c804072010219a4200093e8015fb16c50082b99d248355007400a00b42c071d0f4888299555d8e2e4dc4c201440d5e10401b24042f713cf6c2c47f613184c1c41c23a240412a33440805d8bb00440088183b603b62047ad41115751021144088ff331a0021760c088082dc6a108a6880229811db000ae8f4b406621f9f13e9aa6713e9abf4875f6520c98a5186e56c5e5333930e1031e76a1e23127d4379696ec53049b4c404a91a4c1175e1057c44374296210afe670244f2947cc6e211d4a231029ac5a66c8c6174575405d199218889805e100350d42a575214430852043020045085d1135d108c09d191021400ee888a15aa22e83214192b88ae0711401147d11404221c76350c627011cdc28e4c30201871a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k49c2 : Impossible (Green19FastPair.pair 49) (permitted 49) [9, 1, 147, 174] 0x400000080000010000002000000000020000000002028880000000088a020010000002000000000020100011020102200020100080e02005628040a8000ab1a08f9 :=
  replay_sound (decode := readAt 0x63939211bb09085af4a554004903b757068003287d84be581a8a628a9eb03912302911671042ba322c5ff951d16e57db423cd59b724372e8bc6240099b003d6942e86275d2300d13d20009614c0b34c0050b822962e5107c0910d360dc7290140d17e30c1b9b4092a4184a9b4b54879cda308eb3cc09194f2cf74642a828005b8121545007fb184a866842e56612c91fbb5250a4a273ccfdf3cc2421188417a075515e13a4514012bb092843bf93f8800c000c1145a1251e7842367c042254b800492040a7a00300a10b815a82a8a2aa594004080a8a405da1503b52454bb87c2dd93e0d62261580217804759ecaa06174635f7479e5499d2851dd19cbba243ca9f7479d8d50d746caf68883afbb51526897bfe80b16b9faf09c17f00c5844a731730c02e483e746bd29abc2c94e74915da1012012040a735461aa2912ad2aaf610053f317a880a900b50c2810fd600a056816b84205417b517a114300b90045c85295400517b4549503bf0ff98b600006816b8400c39ffed63a16416b941c4d0afd9c3d51941c43e069c43a2557202135634b86a150a468a8941e85b7788e44e72dff200c038a41a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k49c3 : Impossible (Green19FastPair.pair 49) (permitted 49) [12, 1, 147, 174] 0x400000080000010000002000000000020000000010028810000000408a004010000002000000000024000011800006200000900400e20421600040a801003804659 :=
  replay_sound (decode := readAt 0xa512850002e4d003a181074338203a1c0300011263632ba7ae88dbdd180213a93989028124a7a63d0e0291036f16b9eac2b1004e884704e8a4e8c6b6884bbd69108477c080b98a4060281d1620894011d17452010a980f000a32e01973a6a5388c0c4636d2bf5010fae24041c5e8058abfc80eb942024301c40db0b65ec465720e11208f19c16e283a1c05220810dde2d71b7c0e8c6b07f21d1486de80b5c038274600b7141b05b81d15f4213642a004a18025b8a50f4d287167babba37ea05c9bbcf18dbe0402d913ad33920cc40894c1afb02151dbc2c0523d4fac8817afdf00e9fe8980d7986d90c05bd37605695fac54809af1006f4b92d19821f25a30ca15073e8d475422e9a1088b2087350f3aefeace420208664569180a9cb2edb02a169b53605668fcac39c15b5f9040836d20b6edf780d02db321085a55504205eb0e6108a705fffd9c7a91db94562c77a6a4a7911133524408b8683bff9081d7fff3a26b120190012323e88c216c2a86de0e8050d6ee6540005e8816ced02a4045112dc55522229a2c8b12a478d5d1034745e6ffce23007ef154377a44202a286a11421173502c930ed808d7d6f142faf43184e603a1a52c2008054618ea7ccb14a79c46985af53a9514e193f2ff054b131ba813eb296a005a79998e23c4cd28a448a48322926225b6d9df74bd0846afe2261625a7b972d9032f8802cf8dbcb6fe962fea53729c35f7f4b1c158538b1b9fd93c2cb7a0cbd85080c64e5467040163357b09a5923744a938b19bcdae9c5d4a6d10e5290e4c284088cf44010671f3a6293073cfd999db0f08c217681939cc8b4d174a1106208879686da27c989c0745b9226de019e4e5e51301ce549db8df8936952665b3a654a4a96d66d99689133cb490d45b875cf8e00db7d551862949880cb9c42281a525498e893342d6fe74f745297149931e5a442d62f2dd9fe3cb4572880e8985c843483917e6bffd618a1a88de5ee8c93214c990d745e5b6271afe63888d4487b986270044a5d12778ea1880600b155e4cddc14c7d404c4813403005af88326c262ba766dd3a662b90bbf3c94b1b6b928fba2952229332e7bd27477e7889c41b5de5a321ce8af2ced74e13551bcb96bc8a106ef03530ef01b88edb8888a54ba270422953a5ca72a3b24e08c0387d4e89507d6254004bdd3100108869b7643f7a854cdb1340fd7c0bb264c7b7c38aae22f8609a91c644a00884e3c77f27f40807527f4d9eeaa82a0baac43b74845c8994140cf76808a1caabcc983a26f9a20621128840821cc0b09fd434928d87346d01942480abcea440d7c5cabc44eb43461aeb0f79f4c6e11edc3ae1e8402ea218a2e01233c5a128b0a4647a50209c0a2c619aa76973fec28f1aff36260075c2e95e1ff6f0ffba87d6356602911aa22f05bc5244108f9d9daa40c1433038068e49876172e781029bce6197ff010b79ba302f95f05ffe04c35379e02a045c8452925ced80a58243e22e2089cec8bc201db04878e5d2e7c5a723b7e6dafd3c0cb94e59fe58e053b605d3937f19175d1e7779c0a41720af5026d781b6b36e2d309cff4f102ab382f5ba220c82008302f9b31ba9008201848de0835f02c494bd1c92e58bd25e303e1ba234f6d81a9486bdd182f580a1c20aea105b1261781881b028806ba24085c99cacc324b8ea4e71d7cd24b879c750247ebed7d32b80fc788210ed62041c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k49c4 : Impossible (Green19FastPair.pair 49) (permitted 49) [15, 1, 147, 174] 0x400000080000010000002000000000020000000080028802000002008a000810000002000000000120000031000002300000122000e000a9604040aa001a30a33e9 :=
  replay_sound (decode := readAt 0x4b51065e8afc3b622868caae74750eda821c43d277f7073a90aeaa87183cf08401004211e784200b6b317100400857160600427562e8fc757b00852319fe5d1385dfcbcdd188e3d401164252a90a10a91ba7ad6aea806e80e8fc6ea8e8a2be26fc9eab8bdccd9ac0c718e7febf222fe687ddb4214a3e27444590f246442747270840bb487eb7380e8c51ccf500ed10e212075b5213101b50840d002d4850e03c7a41d3d383a10fc025b48b7c8747632eb8539594eebec851145b420538477f37563129002bd62261c25b4258c384b256d32389489801964c2584543a6ae070849242702cea2802262b6987514acc1c6a9adf56a4e0808b6fce33d447245af2a30cea2b5b52f57b02a7e60c6beb08b79672a19daa7137e401c5f9376821563a832e0857159c39c328501dd3402e3340201db26a0b6015648052c0eace111c44742148f4e0ea4200010fc90f3da2a9c00813485eb8842034b2ec02a8186557b2609717b5b8a06cf32d435efdf614e5842d609a9c056a5c494eda7100d253854322f4c60e2be747204a1229f846ed4e041173069ed87403b01d638811e58ce86188656ae2f4f97a86458a32f10edad6088e29942237efafbc1bbfbe74e0370006e438007304eb7e1ca53fa02a130158443821c406deed10ca20bf40cd5017598b0815e7b148b069110e1289814513004032a96656a0791045ae20acaaee1c35f915190923741588dd18714c133be8266515613454e2ce369dca800e709438b41943d145454638ab515612b380545af71461ba2628a0153702b2481e789416a40fa0185a907319d6b04d51a7b12b1c23123cf0044380128e9713886a5630dda2a51a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k49c5 : Impossible (Green19FastPair.pair 49) (permitted 49) [18, 1, 147, 174] 0x400000080000010000002000000000020000000400028800400010008a000110000002000000004020000811000002204000110800f00215600044a80280311b249 :=
  replay_sound (decode := readAt 0xa8856b3ae0502534fd9082e1295ac800064781d97e4efe048e8991c422058082e8c88a09e4845eb7b5d495391d796df98477d3e1c2202188d33ff81d97a4c1b7602f8d74081d950e494280754025b75d49584176e68fd910bc016e48101746480c8ee8a324302284232137094207ee7ea3213775559902d73f4e16b9db3f6080fd904ae12b321d909483e5893023d9d96d299080b8a4035e0765d9014201ae2178101398302013a1beea82ed91f9fe86221c35a84f11ba8586fc1160c425080a001a159601481e92e7de38080a08e5628e103fb8b02ba2a4034c25200c4d1c0e896bd4926dad4260e15d6e8bc548fd5de12830c2da8201a174a18905332e8a8b6ab5261b47c7558021632bc7b08752a04016e3aa831d59d13313961e62013978c10c771782107550e18439c2b18f48505db3ecfd816856b4120c0b042d761cd58eb356e940202e559cfb00dd0c425b5cd3f4dd3f78933bf8492ad275322c3c00e14901c26e98332009ad829cc590e161022940140bbd8021c2e884c141c0226de856294283f560850c6ee8a871c40016e081190188022242a012bf0740020301dfc3176642902ab9ca6ca60f2b6fb17090f4c09d101e0c425b480d78156703450e06f384c150795b4808401253ba516d308fe165b394307920c0c6fd8522ce32384608b2630c4390c4d7ef3b2a22b1d720b1c2e80508800df0ec9c129077b00c5a7dac3a9fbd01a8cba263ca128408201a32e07e1ff08432c132c559e5d8a4973845021d6041a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k49c6 : Impossible (Green19FastPair.pair 49) (permitted 49) [21, 1, 147, 174] 0x400000080000010000002000000000020000002000028800080080008a000030000002000000100020020011000002200100180020e08103600840a8a08038cdec9 :=
  replay_sound (decode := readAt 0x27bf58440a01642ad096280a1919fa1480b5434155c270a0163f53ae9ae4a8611d125428543c88b01420e202ecdcab397ecabf60347c7d0afd8239ac1c8e0ea9c8588ac568e157ec1d795118000f423548944028f2fd98b5001f606c2b5836a540282a59a4e154397eca42aac662cf8c8577a4a2047ea142036685c399cccae11c5372080bbd84b3802c88c5d03654973f11824fdbb202a301c01c5a622b7e60504872e10a3925433130eb0070802878a150090a02ec98e52b8eca6a48f58c368d2d7a42730424262d41e320b5ec60bdc5195462889460c5889dcd0042e) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k49c7 : Impossible (Green19FastPair.pair 49) (permitted 49) [27, 1, 147, 174] 0x400000080000010000002000000000020000080000028800002000008a000010800002000100000020000011000002200002100008e2082168014aa80402324fa69 :=
  replay_sound (decode := readAt 0x9480002140047a2f4711569002969c9508050cdd63a6269e201541095150d04157e42aa142a7b6c14d43be6d6230f118d0053da67fae6ed89f5746489f54806ae560a90dfeb354cca374c6eb48f881fc2680173d422e791f9e66cd91a9887df5486bee8879c8500e0003881760ad20a4a866d1a6692050f34c8018c50415401b00fd69e806e0338808b1526096046d089bac89bc1c59f3b6e888a12f8907db761087c8030d00858a1e7946ad6134aa079ebb7624ae28790ad84a31dec34b17c790a0031fa03b45ea26948542a80fd6464c411930619934b4221f628a9a5ba340145482de894fd4ae8215dd142248ca861b5b05b9ba8504a75919d1528e8e3278f48cc0745d1a00a843f76879cdda1430dda1874662043ec5150d0020d2ea1a3a9a9b4ee8badc4587ba23add1ea6a5a4297ae8c84c3701229aa36d62855bc15e15b0214130dd86e2a89a06ac26f053541924bdf8e8651a79224b6803eb204bfc5ed321de57e2d15431b490d7e2f2b140b9e446643186d798eac865090f7f48d28042e) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k49 : Impossible (Green19FastPair.pair 49) (permitted 49) [1, 147, 174] 0x400000080000010000002000000000020000000000028800000000008a000010000002000000000020000011000002200000100000e00001600040a800003000009 :=
  branch 6 j1k49c1 (branch 9 j1k49c2 (branch 12 j1k49c3 (branch 15 j1k49c4 (branch 18 j1k49c5 (branch 21 j1k49c6 (branch 27 j1k49c7 (leaf 147 3 (by decide) (by rfl))))))))



theorem j1k49checked : Green19MirrorVerifier.impossible 49 (Green19MirrorVerifier.seedRed 1 49) (Green19MirrorVerifier.seedBlue 1 49) := toMirror j1k49


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k50 : Impossible (Green19FastPair.pair 50) (permitted 50) [1, 150, 174] 0x40000040000040000040000000000004000000000006800000000002c00000400000400000000000040000110040110000040010038000004004415000000001009 :=
  replay_sound (decode := readAt 0x2faad4653936dede253cb1542098f83008284ef454b10b3407f0022ba131a797a496be108b474e374f13921aa93739041c9301107899478815d0d012ce3affaa3372ab80fc03885b42124181356a101b400e2b421638e2b19581d416a2a68a5ba140a9b416fa0688483cb1145d3018a95e4c0205e2900c2041055502e2739049b9b6e14963b2a081071bd4184f39508e6d949552c10300fcd7e04d26e60cff335c48aa54804ee74cc4029870c664ab51c4e0a6db1a89d07c3387100a6558017101951813e332b2cd0d271522ab9426b95314b10fe8022dad8a9142c1490b14b155494277a2a8d605233c4e04fad3c240419c96e3917dae275532ace3126d4c9b6950d48a01e35180112e917c8108c8b52c81e209f48eaa6a58c133a554915505340005219ccc502a46cad39a42128066378f948250e48c41bd88d90d45d8471802c6cc411ce18d517185c62a0f57c539081018c68dce6171863205bf125020aff6018a43712049126ad807d02008841a714c6261350003003f08200849ce5a4049fb4855b4494085aa485aa448e0f7d04c177bad3d88ef2ada96c007bbbdd69ec471a5007bc024f8bf69a7fc55a7e8260a0280a11119c33ef2ea3aa7e91abbbdc75d9241f002bec477c70023c2373f08ef61088e13b9042b43c75f08cf4cf94ce9309c138483738d4ebc40d5c034be93125039fbb2647bb486b640464782458c31afc243ad9b613d39b5038cc54a9942ee06ba42e93373ebac40e09417714fee2dc85dea96b660f5ad8b5b00e26710f2e0d8314db26429754d81ad9c40f24ce04065841a44289c7e56a2e824183e95a4df98cb8a57e4d8d9ccd725548a20d2a08e56cd5a7800203516a145956aaea28145554cb88cb880634028b8e8264db29a21232830a5f5299c6b8234131ab969e68d0f002774afad35170dae94516ae47332fb29cbaa516d8020080b25509212cb6aea350d2c6171f42917e15a0ac12fd2770faba4d61b00bdd292bf9ccc4279ae1d26b5032cb2d3c24afd435545d26c81c48054a03111c5e1a4da7226721f8e2415510b4d70c8a899f9cac426a43c42c55f230e238cd537a010d0cc90d53941c748b58c2a458a7ce19a5005885887f8ad0015ccc88f7792a3d2013e16d0554a875e79d9ed230f14169e725b8e31416d08713285c4eaa5049710a21c6559db8d23371c8b8c400e86be1d7ec648515448e9558dc6615a490450d2c5505109a89b42cc3ed0a74dbeaac90729029640240228d55a8aab5b4b48e088509021251050204bb0b8969e8ece40fd012216d9748e0cf98b0fb29f08653161f56310a162a059c58090196602852a86ae6d56179890c40996086b4984438e205ac4c7f0bb893a490d1128932369252c80024c084b318808081c288dc71c9416c8def4926621f4b9f004705b0000092f0031162aa561424200a21a28032a9133c9b21acf6449b21a58d1f14efa7edaa4efb6cdfa4c1e38b82788d247b4c4f149659a4a03081032078c63e0f1011ce12f04b923de2021b54806d086d786d41e00c9b2) 12 0 _ _ (by decide +kernel)



theorem j1k50checked : Green19MirrorVerifier.impossible 50 (Green19MirrorVerifier.seedRed 1 50) (Green19MirrorVerifier.seedBlue 1 50) := toMirror j1k50


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51c1 : Impossible (Green19FastPair.pair 51) (permitted 51) [6, 1, 153, 174] 0x400002000010000080000000000000080000000002428400000010a12000010000080000000000000080401102408802010000010e104103100842a00800604291d :=
  replay_sound (decode := readAt 0x4d2eb2f88d2ebff882184291a99916bc9cbc001785311016000584d13769856c0431d19f191a495b187cca4b9ce85809c740297226982b684c933846ce74c7c007f6fef3d70509c25a1e33fb01c161c7c78e994ec22f460f4609751820233ee2c514320803a248cd15b0065762442334334d970041162405c1ba52a4c18433dd12bef2308c0133716f353130418adad3ad041395b6303740966c15bc105762053aeb530f95bdc770a7a80c2aabb364453c44236893c443f6ec20245bb85b3c40074f10744500583882a743c73d8aa56ff5384af9ee8519012b6f49b28279c46140adb030d6a56c61106140a91b4990204c0d20120c8783326) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51c2 : Impossible (Green19FastPair.pair 51) (permitted 51) [9, 1, 153, 174] 0x400002000010000080000000000000080000000002028080000080a02000010000080000000000000090001180018800090000080e020023120042a00024e2a08f9 :=
  replay_sound (decode := readAt 0x119f58eb40eb53e26cfc3cc0a76ba8ebf0061fa90146c651e0cce73b38152f3d08051bfe6590da90da77a19534b36421899a5460c17a312235dc6ff3fecbff95f2b90218230866ab5fef1abef9d8bffe9afbd67217ee65c80e6ad20dace432678a4a92c99edd360a18bffcd592535686804c616ebdd100d23564287c68cd505c81500bbeea0a401f352569f1d14cdf6624c00f15293025482fa2bded5ed0ced17a369eb356b54622bcd32ed318a04d2660422681a5202e32e9902187a18be4a1edd2e3474e64c012896da2a69740894b97d08f5aee9298cffcd4cdf7db83bc2187fde5e0effe47d1b59013100475a01e79809d76ae8e53af0adb948c18014c7c58141ffe5655042e402a1006128a9b4611a648a6063017cb59b038352222bf95f385fce002ca077340d9d0900cdc740c32c629ba24fe42d5470b04151860b68690) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51c3 : Impossible (Green19FastPair.pair 51) (permitted 51) [12, 1, 153, 174] 0x400002000010000080000000000000080000000012028010000400a02400010000080000000000000480003100008c00012000400e024023900042a00100e804659 :=
  replay_sound (decode := readAt 0x2610fc45114c1151010a97540bdab6d8962d754185910010ab953001a89d32645460fa26884e8864421021910017f50458ec3e32043ec4087deda610800bcc5d4b5a02252a098c2d7fb92e582223a673040850c43201b0754faeadf6214b546a01a3e3bfa90296407a91d0540a9061494778d5240cf1af4939dbac9c69d4caddc2902ffb6a5313eb4742244c47482d7c6b5bedd50465e0e84658be364d3c5dd4895f699597f1bbae05e4a642e3743997f25e3d75e7d7db627d64899c6dd2759bb7597ffcafbcaae4125d41017f95839c17f08772c27e672b3d67958042f9e61bea32c9d9d429866a79c79e9e61c962c6dbebbf6238f93929ec64132349198741af88b66cc3a1c22982eb0a8ecc37a4c5f4c9867a7544cfe5a1f10402a9240988ec03147c5a1894ca9ce986413a9498711fae20bfa8362cc991a489840b0a659347400299a3b72c088eda4454c4cbd61cf311dd0fae0447403234913081614c47747891e044758bda48d244c20585334275414757d687dc3b4623ac591fe01e3701338d284457d666d2489130cc53fff2cbf3ebceac49c17fe378d28409058e70d28078d1b380608b15f614c497be2cb7244b1f4cc82007f7c9f8dd244c3e574ce01e378d8941e5642b3e5720162cb1e8704c45e36dae8eab391e3a3996b76244d5bbc79c86241d0a01e3435f1a17f65bc79ff97d728f61fdd7c80b05c530c09301bc126240b0a6172ce73d60190f5114ce356ee66fe376984223598078d0d6fb753f83bc6a9ac2b35f11b7549217d134cfe480894e623bd0c2e3648078de67c694222dbacb798617fe364b162474844744235808b598a6f410e10e286654130a119cae6500252549080397da664e37758afb15c0244ce573280a4bf7df2ef48121c76cb10aff1a07f904b583a6015c3586be3629d42ff1042681f8aa7d897e6128b517ce98ecedaf1e79871129e20a618121db545853149900be3a620480253ce474e000311d3091e34c00e54545a3a0e98132fcc614b5e866c7163caa530865577f2f41540010e8827d7571a5e8805510538e41db5061500a4a842ec2dd918ca8d0ea0a03ccd0e308cecce32b7e8cdd92a09459931a7c69954821730c7e705500ba995217aea189be0129c640ad82a655512222855ac20042739852d7d89b50cc34a0a863768cfdff373996bc10d714b58de6be236fb093d193d18c3e44434a1995133983108a9ed62871d58d0824e287716bd981c24e03bdc00c5318f3c00ceb2e952e46ee4495b5ec041bffaa8b8bc390abdb6b7cb8031dbae39c24e704fb70938401d8049d659800401c376b86fb1a1049c24e10018b8a36fc024eb2cc0109e4b786fa63cad874a4e372b56f3bfa5b7dba5ba4fd5b4c78186334a804b7015100c7c469831143a63c0a3f12d52f15fbd60f5ec695839c10cd2863acf028fc4b54bc421f1a6288693821ac5ccf2d202b8886a1a119c043049c24350d08031d9317576421899891cad9c377434edb158c4ee1a730fb9b4e8c71ba7069f55504ada8fdc193360b92665af1bfd566c16bc2d55835481198437dd167eaac1aa710c89dbe5585bb2e0e75293e00167c999332b7e2869df1b22ba7002c9781ab9330a2be1323c1b7e61000d38f55eb95b0a75086a0bb320d124bd61898e5434e023b20b05299ca93376729b2206aea3974c6c2d8d54641c) 13 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51c4 : Impossible (Green19FastPair.pair 51) (permitted 51) [15, 1, 153, 174] 0x400002000010000080000000000000080000000082028002002000a02080010000080000000000010080081100008810010082000e000923120042a2002a62633e9 :=
  replay_sound (decode := readAt 0xeb37080340a88d5d2514072b326596a2a30a909ab8e5f555b5ef08d6c97aa19788f5465c42c42aa9783ce65527898d0c64e81b1364dca4bcf11ee83bcb58816b415c16b4f1504885155100095154ec42851def55350c62c54eb5a231aa1b98cf5ad8cf3acf3ad780dbde6e30000d5263a8531ad38587c88c5ae6874c75ad11e010e54fe885f4ea1a84f4fced8cea0d150bc100b387c019092a850549a8e13850af1ecc2938dceec91a8b84c5822a3d9db0e401b0db87f0a8461d5478358c1121f3600370101e7a7a80ef4387ea9d3c6a300c673a6914807d2c9d8c086b9c) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51c5 : Impossible (Green19FastPair.pair 51) (permitted 51) [18, 1, 153, 174] 0x400002000010000080000000000000080000000402028000410000a02010010000080000000000400082001100008800410012000e100907100046a002806119249 :=
  replay_sound (decode := readAt 0x9830010d21884342bceee02630e3e5b39adc428e1383384c4940197205c210c709870b58223384e18047748fbeddb0e108d4cb123b967cc180ad404467ea630e3b83acc014391dd23e11860c98f6a688cb3ee085b88a3cc084c3611875086dc40ba774dfdb82b1d838a1ac601848fb8301419035c801ce29ddc60a38056c3ff2cce20d5cb3587bd2e0c34f54e82929fb38218c4ecb3f4884465b23151820d3967e3db10accce433be3928ad8432d00f1a0063e79c8e0c05e1095ce634200b9766f584e6b2276cad99301cd00ad812cf55d134e7e33349c1ae46a656dc1ad08ca23fd18adc5216b47fb72404fece1d6c00a09cc0012da2901bf0880837ec2d517008520a2365295b6201397805485c9c073300828ad80710252912043341a72b76d70b634fc00302d9c31622476a656ced95b001de56c60834e56f153800800863b650d2405d4958c06d7fbb2b630d234afa1af09618c686bf23f263070bda65c2c015ec09231c2b6d604856c21b0418315b384aeb40602286ae4e2b758c7d0e395bac672c1af943b835994f84856ce12b670ac61c2c4bf2e0b0e09c205d38cf58cd5a70cea9c330c018a869c80803858c1a3d3d933ccedb17ace218323ce2484242b2b7769fa7e86276d80c65aed4dace1ff2cfc7b2b616f55b5b87fcb3ec15b7a6f0e1c73b6c60247618c35d10b88631ced82b6078220cb2b6d4ce60adb007eb3062b600412999d6dd5f98852f9ef6eb0022c508358a56652c20c15833cff928e9e6c1c27d3297de8792f0984a60e49441d6c00e0b035823bf3d58598e34ce34ada532b61c7b1b881af6a63e8424836699b396fec483805c2de4d6780d600304034c63f59fbd8253fbb586690) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51c6 : Impossible (Green19FastPair.pair 51) (permitted 51) [21, 1, 153, 174] 0x400002000010000080000000000000080000002002028000080000a02002010000080000000010000080001100008800010080080e020823104842a0a10068c9ec9 :=
  replay_sound (decode := readAt 0x1b56ef34f1a81d28910880a5a27fdc1047f2da46490509080292d879da0a535dc806fc294315a88cefbf21a6bdd880a8661fa87510ba852da0e1f6a6ec55aaa61ce1c4d4b600ea24b811312973c5a1175113b88981526b4c684e30065540e94488d7c20a5a27fdc105297902006df60d35a634271b56adc96d0b0661d63a892e044c26df46a38cdd011398d4a0d479e0dc8116b297cf720c31bf3d40aa8eb90942aaa6e03cd22e2aea90424a0a6a9b8061c3e14a1546baa6e010158abb4210aaae426a0265b6d958ab2322e30429c542921a03d9988c6462e55c60c5e6852f18d053700b019ea10a0a4a49e5a57053b09010954da2570a76179695c050b517035d49637ac74f91292909db48d2650932b9eac2d6baaa2a42836781b56fd9096a90a0293115aa13f7cd2b4d321955d45d6a905047ed5690af6767684a0cba401c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51c7 : Impossible (Green19FastPair.pair 51) (permitted 51) [24, 1, 153, 174] 0x400002000010000080000000000000080000010002028000410000a02000410000080000000400002080001100008800010400002e800007900042a800006649349 :=
  replay_sound (decode := readAt 0x101769710200503f10040152540a076931e4802143ad1d9a222698020a98028a0b46a89d0a715304bce500c778b0ef610da05d34a6016d39c086d494212b80e0456c22b6c249052bcdc0a4449571a2673fdc6e3b24b70a4be409b809c0b724ebc2fbde4b6376ddd571283d99c4b75363fea95b3badea038103b400dc7e0cad87ae7da915b91f9dc4a2b6e4401c2c0ea6874982b656c03852480902dc614f3b08000395b000702dc650c18f2b600f1c070adb8c7422f4bb95b8f6e3006e203056c290c7e1a93003834f3e17008d3f8d5c629e6a0b138aa4c013772569b0b49d282d982d5b4ec9693016987d263f9918757499b71d43a76505a84b090d5c2d20e99870e160a1e392dce9eb254fbb4807e54cc04b68fdd2386bd8510180c60e122fed8c6cacc22456c02b6c0570b2bc487095b00ad81888c56c872e968780408e24bc2090d9ecad801688b6b2be0c6457843009c68e0ed0e34f55c4847480b642b616cc56cad80168d54ce2822eb071046b8524f2884690e15b1a520158db1a804384650dbb49c192235954129d4640a02e) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51c8 : Impossible (Green19FastPair.pair 51) (permitted 51) [27, 1, 153, 174] 0x400002000010000080000000000000080000080002028002002000a02000090000080000010000080080001100008800012010002e80402390084aa00802724f249 :=
  replay_sound (decode := readAt 0x11b601585c014015728233cb1043fcc9f5f4d95509205ccc03c022aab1676ec5cc91010d709cc801175c6400310182aae12a119d5407a823545d74a83b762e6486bb002661885574d2a16a01dedeec2875a458cae52126c92222c5508d86ca4db8d36ab1206937c222615fb54693642c058e6a740784f29520c2c71acce63cc37006b74c006285d794019ab98) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k51 : Impossible (Green19FastPair.pair 51) (permitted 51) [1, 153, 174] 0x400002000010000080000000000000080000000002028000000000a02000010000080000000000000080001100008800010000000e000003100042a000006000009 :=
  branch 6 j1k51c1 (branch 9 j1k51c2 (branch 12 j1k51c3 (branch 15 j1k51c4 (branch 18 j1k51c5 (branch 21 j1k51c6 (branch 24 j1k51c7 (branch 27 j1k51c8 (leaf 147 3 (by decide) (by rfl)))))))))



theorem j1k51checked : Green19MirrorVerifier.impossible 51 (Green19MirrorVerifier.seedRed 1 51) (Green19MirrorVerifier.seedBlue 1 51) := toMirror j1k51


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k52 : Impossible (Green19FastPair.pair 52) (permitted 52) [1, 156, 174] 0x40001000040001000000000000000010000000010002800000002800100004000100000000000000001000110204400040000020380000000402454000000000209 :=
  replay_sound (decode := readAt 0xc884b7ab142b21232b3d0958802610e9d1b2d408b1153cd1978c06bad792e65220ca08190e04a88f4481046ab60356436004aa800441ea8679602ed80f1821c054f0da498202b4668cd60001a8b9ed33b9fbbe46a9cbe7f18c5b1816dc1b1706bf5cbe6f9b9789cedf0da5de63800b629106f19871608213de334c70d000fc81b7e4082427667209463c79a57e16ccb49ccac0dc584a610848cee2e8d3248ef33bcc3416e8c24c82fa811a94bb3f6224e33a3017094019e25800a4edef0bb59726cb2c400e04b239408b11524a8cdb2b4e304a0458ca1a33bd4225308b2155150865421150bb48e12098a41d6e4db685e544898839658ca177e9500971261b661280339bce0006a400bb78c98012820c405c69632842ef66445311e610d75c99f36688c2044ca408f087c01d3aecc468c009403b401a060eca7669d70ff538830459611ede64782677003cf38e05ddb816349bce1580a0a47fe9fb32ef79a47de161419612fa8001b1849586132999dc84fd689e099de5def350659e40491166e5e59e124cf648d83f5ebb8165ad9fe72d66d1de242b7e587843163109767203fa99dc4100e6081a5d99de43a000498a29ffb8863a5d8c427367981ce8c6725dcec231ee38a8ebc54017bb0228423276cbb89042912428c408b19df79d3bbcce9764291865b83b91f64d80ceefcd9b1f4033bbf36e87a42cc009c3d6f7910143b34441a9adb8ac208c2ee718589d30ae158cb2132923c878c11a2047b5d34f9c418b4a8e4ee1ca625b798835ea95713d1b81eb90b3c46e9c7123da17b6b911e58c184684a1a56d4256d4ceeccdf2311fa8132d78906c7580d9c5007bf5216a2a01b80255748e084e118db1b408defa04396728689d1c54037509ba33c918b5063e204ce0fa76e29542e0527017aee255fdc6c180a895bb899dc9dc2f57c679a4e4c70c1776c661a868672e198250b183202b3936de30898e5ab93043a8bd66db8719408f0ce05a02d47702edb1af3864c0ee29bc9194549673b402521124c5e88492c388f1001931cceb8300b1943c36c004204901c8020804c23943571d149041103bb4aa30bd136607ce1a884084243177f6a1f3c000d514c5200d578d4f1800d4f54611a002a254410601027a608253a21905483ea64936e462f48434bd57fbde8cccb463a49fcb2121039e8a3e71b2f2f610711308dceb77671831d4ebc30066c06bb76ded4058dc45c19d66cb8331176cf96350d0c7614a999269af7b12fa54c8830bbb77638cde66f20798c06c810c2375997a624079b00430350d4c1aa22a22a10e50c6e503ba1b22489d359632127720051001e30e5253e74cc4d48a9008b8021c63c74d078820022a2a4cec4e9c6f2c06f79ea48c0319d303919e3359e06ef7407c962e6337d13d301f54f861a790b10d3eab88ddb00849f11a49ecab0ab3c8790d9f69d3b6510cde9cf108318d0bbd3a753b169ba5cc8310ba2ecd5cb669999f01fe62eca534fdfb1fbddb88671110c91f03312af32a874432461ae49200e4623634eb21e8d4e1f6b2afb000ec923118d380da846d79ce7e09a66df174c2f94c7eea3b310ce20c41c33b99dde13ad57625eb04b4a300d38acf7e74ca02e4fa608b34a2346c711a6641510c8319695bd200696dbd609726f197a84b055a13ad034911a11a52355d80c74431c5154bf5f98ab80a2e32cffd95da39cceed09b66d5dabb3b6636db44d395dc05cce2225da4880e5d7b11d8bd7d10f50981e11e3a6242b0f09c40027838085ef102aabb15508299420eb5e530f1576615205fa25e5cb4c8b7a86009f001385a0970265ec692767b20c3049b2) 11 0 _ _ (by decide +kernel)



theorem j1k52checked : Green19MirrorVerifier.impossible 52 (Green19MirrorVerifier.seedRed 1 52) (Green19MirrorVerifier.seedBlue 1 52) := toMirror j1k52


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k54 : Impossible (Green19FastPair.pair 54) (permitted 54) [1, 162, 174] 0x40040040040000000000000000000040000040000002800002800000040040040000000000000000000040111110040000000043800000000041550000000000049 :=
  replay_sound (decode := readAt 0x4b2ed5a2d54f10597c00f7600c83441550455cd1faae1a45ebc522030dbad7c2bcd72484a44500d0000970c2af4b15c50000970c477aaeb86401fe0377c6dc2b3b79adabaec25a20201abae1e3b4404044ddb56aa680b8028609b56aa680b802860a26eddf6efe0362a324331997662053455cf19518203a620c0415ca1352ec82632174d0972a00a788e2aea816e2157d3101bdca830b0085c25c0713188ef0af992319386b9646520186019c98254c2930cb6b714a4910d71055c06922c8dc303ad03ad1f1858e80fb2e0a870478f82009ba8dc268170c8089adadc01a3886b88f6434eb081d2910a014e5e00924c650a69401a08360d19e988340520127288106f74828642220a1aacf67cd9a709f6c44034e5085e7be4bce50078c876843885238972e2f5c644042287193714cb95ccd0bfb6ce945e74e6115b8f7138682e3dcc4b0a745b426375220842f38400ea64c41c4a2865143893308438a1b121c5e75361ac6b1c499a3b66a8cbf51f5717a2dd445b9413eac2d32ede9480869d1fe223220a83382420ce7bd912bcd1dcc643841585a073242a23400ece1c1a4f3305f2c4da388eb34c8d479a640a044bad3ba719d4719b363ef7e4059f8022f85fa02c5d326f863806201d9cdd0a72e38eeb6029141c575dfad8ce7d8916d1c5758030d80a0f7631fc44efe4d4c566d72fcdb218b667acc00448af5f5f9293a9b3078070c1200c540700208dc0495021840e1085c481c4880fd979ef92020b51d220388c348002902808be46a839cc6436b42c66545d0d6050680ba4c884ca014d32f2142ca8cc4010723404ca06edfda7b2645d106014d0964672246220c41a25d0b106800aa69ccad43fd647349c1d49a468a25269104e4207f7f6c8634e9a606546133981758030855d06fb16163af90018b28410395220720af74a4160a569a7300cbf12031890b09a78a5320ac148055420430aa6271883c5085f71e60202081ec990bc295e6b0ee34e64cdc140532e223ff45eeadc84dd0903885e70d3b82c14d5e38acdb64a7a5498942c405006a4a65d45a4228c58ea26ac22822de2844b200810881d6282cec2c808b26a20758a284103d45e722350a6d9303538c70429266e0ac14982e90e0ac8cc81a7310930c9132e4cd670711d7cc3ea333f710d3ee2997f6429f242be624a34d632a4a950808c90c300da027aa2072a441040f2e98801ab8bc20e272e202068d25edabdcc835d63040f57ba12c70ce5b0110ece6445b3914ed89002c214a34108536a609bc3b24c907c90533a2694d45b0cb6adadb26432b081d6103b6b16c5ab1da68426081e44c4042e9746976815020c4956c9901883421438fd19435b7f572442081102999e40c92e015c2302de7aeb68f32cc4e85d106011845f11180c693a11634d6351458d2405007a275010f45ecb1ecb010c83441420c41430080c640a104b04640499c134a88a710450ac243d188fe808eb23fb1038280c002821480b04ff9165a802174c99b1028214048541b225401050428090a4bf85b8bfb23c041015048d4eeec07000dc3a65612800852024ce0386fed6fb405b7754bed1d00469c5ceb80a005541274dfe090ca8f5c50002aa13bf0ba8a8f5c54cb98207103c4b5e6214f092cb4d177c42045ae210c997407614cbbc61f1932e129cc925d71797a65d014cb849970865085e60aae222c01780d5c665717cc8958979c8116f082a354068c68c5a035767265d51970c9cee216e213ae10a7be66cd63b8904fea920edadce1faaee26b4d400412a30daf71821865ca401d69a955c25462433869cc4ba3598b3f1c46302118432aa80de4375d6f093c2c294c4403e9058be70c6f8000630400600c67d50c00c0097382b14aa0d9c9d01721f37d614f33cc1b906d35e20b9d323671fbd41ce618d9c42c6a1a4d06a3201f231f722bbc6a805d4c004600418018610aeb2ee7918b17f7520a8903e8c68065cbfb32a80754bbd06a8065c8849708b9a863978fb97675404d1ccbe02eb56b2f4cca8642358829e997c399c550d50ccd64e1eaa90973a663510b14cb8dbc610eff508517d544a805050821aefef8994a529bb21cbcc81f048326154a08aa7f6f42920566c3f521af06e4ad6997ea419bd4cd7201d020d361ae6eb2350d50d352a50086b8d0c99501241a619fa9c1541aea9c35c6920d1f6dace0aa01418bfe10d500311350c04902ea6550435c45d54589518254317a30860c108d014a64f235430860d014a60d500846b08bd7f587e7cc617a60dc833ea07aa618268c20e8c2403a0163a08d30b631860d5014273f600bb6cb9da017a354828c894ba8e19799ddd316464a805304d30a14c5d54c6a796a074029750c61035401826d4326250995008401a786b9c37061ae70cdde66607a66983435c4a8095643f784a863864cce1a6b53ea5e96320ad2252a60e332a1c7ccea128ae3efb9bd16a8857304103d334c0d3d43532dce9af0d427780210d533b72f4efd7b998c460378827799ecdb922218c0297a114b006a9014d48a961117c185fff27069c9108c99d502a214222c4b51894fa81d5b6f0040fb296ba9d267bbc4724d426bd2b0bd2c29842c8abdd163869d65d420855ea075b51a4456d42188613c0085088645312db136a198b9a0554084298be16d4854154218207510684b9a02a4e6a30abb25bdd28b00a902344029496a5d94828814d081d010640ab9c9af63aa07e8024b370400d70fb188a84576548214b3500834ec9c35b4800229d9382190285256940210386554e0b13aa0bcd9940718c73deeb12c270c410bce52dab090bea0300628998c349c82c2c50b70436ebea871031cda8011c1e90713ad888400edf59f8d728c71c10855ca005ea83e9565e03c627f76a38607bb50c22b0acc02f460a79fb14834db296b5cdb20cc1933a19354611aa33450aa12ad15b1e14fad60186f7184c09d9074cba531a8c093183ad8f0cbd335010d7386e0c43e2a08076584c610fb32a0105b2) 13 0 _ _ (by decide +kernel)



theorem j1k54checked : Green19MirrorVerifier.impossible 54 (Green19MirrorVerifier.seedRed 1 54) (Green19MirrorVerifier.seedBlue 1 54) := toMirror j1k54


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k55c1 : Impossible (Green19FastPair.pair 55) (permitted 55) [6, 1, 165, 174] 0x402010080000000000000000000000800020000000428410a10000000201008000000000000000000000483108c120000000010e100041c000906a008001804291d :=
  replay_sound (decode := readAt 0x28c84168522153047342eab110804582616e7254fcbc8da0e9da13073010c7242efc4980c7ea2f3948416980ef4249cf00da24082835f196520f06f5c232c84f839c46184308e0d00c214b950d808612a5e811f6a0a04e0d0097c85bed788104beb08e2eb127118610a500138414c63967e6d336049f6ed88f610c2840541210e2321322e6910a4e684c0b6b0c2c28040b440b4a2cf8eb202d13fd0a7009c102d102d2a459016e1b1827e5063fdc1c0a609bad66634cb6a1214cb2d8052e60c0d418c0ae587a62c65eade98115230930b63d581d9046996d19c1156d6185853386052a0c52f0b4471ed6f261845302d802dc06ae41228153ac15083a98ceb054302c2105543104a3153c8ec100392be9fec8cac36cb70f62c0898dae0d03f1e29961b5c83512e52939c15094280290544294451a013528ec201084c182682a4e77c7c6ceb00c263030a031eb18615043181e6814a2292264ea3407b71af843097d41f6429a332e582a86986ad3326fe034cc618d4230e677dba1ea8637b24f31bd08471a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k55c2 : Impossible (Green19FastPair.pair 55) (permitted 55) [9, 1, 165, 174] 0x402010080000000000000000000000800020000002028080a020000002010080000000000000000000100811088100800000080e020008c420106a00021188a08f9 :=
  replay_sound (decode := readAt 0x548e4e4984121251e205286112f8d55240eb7667f5c47da050ff8c6e9888249f5c4964f892429d0ea6238f0b2a52301df3cceaa2a7ac18a10a77c94731cfc22e55ae2dca4a2b091837d18f8e6330124908eb0ea86ceab3652d8da22a204e0a2002841b17674e3e03b3a8c810a65c617326a1514d02a792c409dce70812030f32a7c68e22141618463d05c40194b8a807f0839c54e9360ed202404f32e253f7c70633f721e9532c3d5c463d469f14df103e461f54db52a8b5252d7e65babb2d0508ba5a9cf442bc50a487d2069157b2f65afb03fecbf064b8d96bee628e2a6334b5aeb58c3cce48e202b9bd3923e54a4b05a6009d71007452af18341be79e06149ec57b547c6c53101803d41a65d03adedd80ecdfc3fe0c5c6a719f1e1712940d52c02a01d7582549847b68193ccba0a6d622085ad558a487a2a51e722775162a51c5415403a8515463f8de8a50601bf1a32016a1a5ed435136feeaeb1ec624494e49708bd31630c11c62ca7ebecd5047297294efc58d67c6906a97a6a8d56f21201fcdaf7e6a01cbd0ae5d6bd220419b88dedd5bfa8f719a8f35b645332a6dd301d4b2d2f432ec6cbaf7b2cbd2b4012b4c0aa20230a15f789b87012cca909c6a546a304bd586a36bace212d38d412985562fc22625eaf20ef294a5ab6c55b53460801941227ca548a2c7e8b3825c3977ce2a85e6a2f66292ee401904d0fb2d8de5792395a489f4a8584a2a0a52eb103cd69538153351a5420813d54546bc9c26d71c60ae53e626cd2d4c2084d581ee1401da989b9e825e5daf29ce00f348cbcc1bc4d04b955e24041efe68f350a014c7e4143460100b1e8fab77c075136a41a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k55c3 : Impossible (Green19FastPair.pair 55) (permitted 55) [12, 1, 165, 174] 0x402010080000000000000000000000800020000010028410a004000002010080000000000000000004020811088104020000400e004200e800106a000109a804659 :=
  replay_sound (decode := readAt 0x551b0710908d5105e9ea60f25a4350dbc63078095217ae2a90a884861aa2d8c78495333b4bfe9ea4945b50c229a210da1b3c89106a9048cd384aa9be75441520aa426c2a5333b46813daa1ce9e80bd40748e853da92c066af1144d3b67a7987ce912dacc8c78db616cbf58ba8fc37f3290108580cd5e36d858425f751859844d6ea3bcacc3497a9ac3f676449128e9918f134d5e36d859dfc891a4c246638a130414a66357a40ea51d87e4091f74a3a426d4809b55eb108b96668893139abdecef8d3b8d054d1cbb2055139eaffe83a0aa40a9d508b5108e9a3626a07485d4812e59d312d4faf1bc6fbb4a2204a825a9298c82a764c403d9885430c34cc726f88d520c162c1da34e3a8c2a7b0377d650544e537e0aa24143c6823316d83a62d759d4680499d3a16909e18327a60802a83b6fa87b799be0b0fe66dac8e674c8737cbf810f50c17ba4309c2372ef9053772690938c448218c3be59024c21b412f8490431ddac5dfcb2ff844249edd1821301bb270c6da02b574b698fc2dee34f6b30219a1ea403bcbda12ef3ccc25547850c2c4aee2ec2c9443e37425495b56d4ab610d888eba163e79279a33a7a02a52b6f7fa4ed85889b3f01943679dffb5c93e22d7f3ac2a8589db267e850beb094383daa27cccb7bb1a77d210d2407375b8410c33addb0e18a824cc1ab86fd42c693e7cc638b84c9f88252354a1658815cf9e111f33bfc4768cef0880c480e40c418162334579f2c53bf9ff0f670db2c79d4a9910b9c4fabc204a429a2472f3f3694440730df84a6603764e184a6072c501493f3b04d76eda912237ee646ccb2f12950950d79fb7b72e3d888473e661f3685e884fd5268759987ccf6e84713dd99bc521731e48c5108e273a909399b9012c29c7d8c38d44797e0c070963d9831c18e513927374544c6f4c2025a02f9faf618dcb3b05249e34d7b0939096216b5391d6257715690486a5380c412780c259f3a1df3620460d521bdac6105c5c0620d236c62b79d8046117533c9d8410e176b1885836153c12e468b57dc116c7b35588185a0631c52d1b5f70181d51e56080608d5185d8d7dd605d9a38c79f30cbce3c23b5881cbe76a87573b50d167a85c9aa56a9804c8e6351f9f30d4210f9aa71012971d15c05c781425516b4937cd5f0284380eda5b4c7c03030bfd618e158e0e7531fdacb10d610e03b63283fa7758b00891f03e700f90240a82f7e560ab756d5134618901c69e670187299d0dc94ed60d0ec8f0ffb97f010408fc0ba8fdfe9127026360ed9b3ce910f9830ca68855f83dd5d7019b3ec1c026eaa405ff645913b54206060ca6669127050318e41c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k55c4 : Impossible (Green19FastPair.pair 55) (permitted 55) [15, 1, 165, 174] 0x40201008000000000000000000000080002000008002a002a000800002010080000000000000000100800811088100100802000e000842c080106a02008ba1233e9 :=
  replay_sound (decode := readAt 0xc8b7e616233460f7e344eb4e2148518e33e3d7b5c729093cd93e9155cd1be3320be909e04223d260f3c45452984277c45d3214e186ea26d7f6b3d547e7ac471092fbc7631a332758e4e1063be4c4e1084821277c074e084851088e4cb89ce8c753c1bca231a4bd310c7a8514f8caa047c64e7a231debc2c228259c551c28f9f47f4a81ae453a85aae2544911dca18f50338c50853aa50c75c1705a94915a4c6ba610e0a43518290e4f51b353d4676523ae8c381dfc1b394742dce10c1a338ddcedc0250e288fe4cf0108fe51da715e0ce02ab8aeb04dd3046b05a41414ac32854d3ac4a0aac53810d4220dbf55c6842148ce4582812cc1085bd5425093ea70390a46a0a6e9549475c6672a3842116dc1b53054916750c3f423939e75403ceaa0f11ffb509da4e7fa751e6a13463c9876893c83844a75403ceaa0f119daa02a62df68862eb78ca8210c384e7391ae26072e4ba618e509c44868a8ca12310aea28523ed42938658317fd0e303ac5c95bd33f845c4e19a) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k55c5 : Impossible (Green19FastPair.pair 55) (permitted 55) [18, 1, 165, 174] 0x402010080000000000000000000000800020000400038000e000100002010080000000000000004020000811088100004030000e001180c400106e0002818199249 :=
  replay_sound (decode := readAt 0x425b44404c10a027515bf345622f8a007b955e0f1581d41eea155c45d38427d3804b68922d0096d5d612da8057c2814589215f8105d7029f39054305b57a4ed09a18381049ad428f64e851d392176e8fb274f9eb5038d5c5fac2616497507040448f068c53f4104e737147982ec8432a3eca09c8fed4d89c647f4e4861038584042f56fddb0b1203b7001b633583392ab843653030a38ac5addc1891d6d6d603b6c8f8379f0b1260a75b770d83bfae9e281a121665976da90b6807d6d00fc459f50252183b468189b7e0907189dff281deb7a8854fb623f832811c222c12830500d00cad5a018e1f050329f980aa07fec050505031b0794a8344582337acb09068d828fd63f7a53ef0e11fc1c9ae7c751961bbb07ef6270e84f1afafbc4a07020c1410c6e739f9d2653035bb31fe10680dda1f2d7c02606429d20a3974e270361b6148184c01eea8c4b387291b0d84a971bb9edc0befc9592c491657887455c2bb7290600bf8a8cfca076e020fd282710a687a834ada1c8472da1323ca084c56dd5b581a4441512905b4680f6e18d2a1888708422c40ad00c1a304bcc612f9442c00f3b4e088276c10b30b087d51cd58976c10540306b005c1d068d8ec680e08ed8433d212f99910084a89ab2374ac050ea1083102579b20351163d6a64b506a08700a34fb5ab1b4b5151a56043a59967084b68cb10b357dd3096fb5638466cfdc23c89068d3486232afcb14d7d03de0507061b1a42bd48118c30498f37a9abd288341f6a6fd1beb11be02108ce20d7c22260b863f7aabe01083186aeca329b0199d61201acc2c204c0922f008c8346606174480e41a) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k55c6 : Impossible (Green19FastPair.pair 55) (permitted 55) [21, 1, 165, 174] 0x4020100800000000000000000000008000200020000a8000a800020002010080000000000000100800000811088100000180800e002220c010186a00a40188ebec9 :=
  replay_sound (decode := readAt 0x3fada3dfd48581e3d08f96ae09aab4792b21aa29922aa487d84ba084d0d4899de10a6a5d32e4c67cc8357520510a6d35d47cda94068263f64296ae1b3a1ba88f20149550ca42e40293df8ebc1ca49cb0d441fba05227cb91b388814a4d4603dd84ebad28263110b0421d41ee76f236aa4c7c0548dc806fc690ae4091a931b9061647f63d9123888052872885c6e006120437280191704503dd00a5692b88904d54c0eeb9482e3acd3ecd27cabea884b15a00d43dba5b546a0e4a68c6951a2ad0842b8275516b418da1263e9be96fcd1d439e225901bf92f9d60f4b640eb9842960a46d9cba06052120c07098fd6c2a22201c55a4815338f8d962283fcabf56cd588a3a86fc25127d561ea889c204301a89aad74f506a28f60750eb6ef844622d93eba7a8a92e7e22ca74855110e32aebd16063aeb34b646aba8a9502206d243e7a909010723a89c00a3690b2c539a4270ab28740e7850ef06243a8f03484e4841843a8ab310b9c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k55c7 : Impossible (Green19FastPair.pair 55) (permitted 55) [24, 1, 165, 174] 0x402010080000000000000000000000800020010000428000a100004002010080000000000004020000000811088100000404020e088004c090106a280001c6493c9 :=
  replay_sound (decode := readAt 0x330bbeb52433ddd04a1304dda4c29926e501082e12e2341a81c25571d55d4ac42e830768231c42b97109898c783dcedc681da14d5250c02740295df8d30ae98535390490b0784b85a70c630b7fd88097d6224a8a5245c42d0d0d42d496daae987a532b608f350615c237a86011b601143cca04214b070b700b551426e1c97c89084426a1b4390844666654392ae384282dec6b1fb608f2845c65ce5033d51086c2a12905c59598e2ae42401c137105e4111f9b85c1f84178579432a5c6efe68d80d5003c1951bcd0a5c6156d6156d388fe4379989d4af456d21208810e675377754e2da1146eee8e5c9b504914e4b77d6a8cca8bb32ffd1b28e7118f70c88e1088093095170428e4029d56d1a0) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k55 : Impossible (Green19FastPair.pair 55) (permitted 55) [1, 165, 174] 0x402010080000000000000000000000800020000000028000a000000002010080000000000000000000000811088100000000000e000000c000106a0000018000009 :=
  branch 6 j1k55c1 (branch 9 j1k55c2 (branch 12 j1k55c3 (branch 15 j1k55c4 (branch 18 j1k55c5 (branch 21 j1k55c6 (branch 24 j1k55c7 (leaf 147 3 (by decide) (by rfl))))))))



theorem j1k55checked : Green19MirrorVerifier.impossible 55 (Green19MirrorVerifier.seedRed 1 55) (Green19MirrorVerifier.seedBlue 1 55) := toMirror j1k55


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j1k56 : Impossible (Green19FastPair.pair 56) (permitted 56) [1, 168, 174] 0x4104100000000000000000000000010010000000000280280000000001041000000000000000000000000111c4400000000000b8000000000004d40000000000009 :=
  replay_sound (decode := readAt 0x9423453592c535169326f818bb92e4bb4217549048e7ac411dfc9ae26c4061b2cfc918c413809713401c4bc80164d2cbff70b0ea4fcf620e05f64ecd109909b9526c19e3cb17ae2a8a770dcfe2c126c2d1e5461cad5200ebe27da9544ca4013236afa01328e961c4c659de078110abaa90268ea0c34e5eb80bee177fb78dd0b0139fa2e07365d25a6250217843ac0626aea0c23280453a3aa7cb29c5f328ebb28402027fe58815eb7cca4640fea0c2d00404fc9848eb63ed475d9400716a0a8924abb185f34b26b6490ab211c29a7352cae29a133e9326eed0995df38820024ecae2be600595cb183384a8150aabe7508e08d5f42a39491340d9d6140a006b9231525890203ba0c4a948622b715b4308b8b3ac312b6b109ed86fb9aa242717265912670886dacdb2a54b642d87f5675cdee61772b44bf588403bbbe788d3b0a20808a75a6b42dadb5b7bbc401cc6fb9d920dfce42b94203e902b1737b9e6a12cb637195009a7349b5f119027a78bb3ad44d6251e95135933c401ce255cbab024311c475e181068428c11043e0252d085365e8d9abc021165daf9c5834e1db244fd84c19a1099a21d008ba87a7682357f408436b8810b0846b6f44584040e716a0d8eb68f257dbeaffb3bad7e401194e55c248ce936ea9c541f6b1cc9c0244c887085163e04e100b8157121a3a0102a90821d9a80c38e4f1b725c910e4aaca6402604d8b8404255d27b129a0c7a3ac8c47c6171b38919c275afca3a72a9c1510a08033629004e3846a0304405446961e36e0d5db484a9c6c9182bc6c4b844446c8c10f44a636a89e36468cbc22ae12c714cc13ae1f67d69df69f312f9b1c46f6c862aaf79651dc6d4eb4e136538409a389dfc6e89363b5802a669c34730548a6aa77078cfdbc6ce4a78d8818f68d8f1762557214424cfabd6b424e0221327157a87a721248f0d8878873da9966a9e2d5fad420005e02873450f2868fca8749daaa98cdf303040d910a384ad70dfcb38a1544be0ff8b8df5b134565bc6d448746e4d333d1bbe620135dbd3fc09e0dd403bc96a80bc0114ac368697894846aea8abb23b251b42f984b4dd513193847e214d1df6913105540e938a88410a6803bed504a3613dad082ac6b11fdf8d85104714030aed0186a6f109230f5b7cc61be710010853328e8e3d6fab8ac412bb0af8130a21bd7d683b53709013ed898034e36cc8528932767bc28862553f93054429a728880be6501bd0e0d142adae2ae71a2af9b49a98360a154e232ce2d5d97e2d8801eada74478b731618ab721148a7012188a09718009440a3604075cb0a525406e2114c02b718621ea905132ba0a088eb64790381e8ee04edc6075ba8d6d8a7f6853069314f71d4e0f26541f8e21ea8cb040beb812fa7403cd14e4cb8a01a2f5038d8fe3d702d88055d44405423f4270588520eecac95ae844341b8b027c220061d576720455421ea10a084a8ab8dff51574fb6322238153788686ea92554731082e100231a25470aba4130d7246f1a123a802b1550d15da3274a3a86c10069733402e3d91de1d45030794d7832244da8a40800d47367674a112d2287f3b36715bee05765cd8b16532e65cd8217d6324110f214cbd81e600b6d1011d0ab99477db15cb9357673ab00032f2e758d62749c50941dbce4826e76f39008415f804ea8422ffe69c0248e09b842b6a056adbc095521d4018427648eceaef77bd44d3d719ca2405d98812ebce4044109b88c4164709a0241374bf58843b2a9014ffa3d4745f4312040739e27a4debee77af9989d9fb6a93abf1b06fe8a706ca2bf49fb645ff4fd26af8d241be2aabb307d12aec406f84326d1ddffd402bf8bdc6aec419bf8a23def3e8ed17d8f4525c10be60044d719680c3f69d5c9aebcc5a0952823310e4bed3843b2a803809376253b10cf9812af89e989400ea5642d40040d580044195e73c6d4fd78dc4742bc6c0480901f9aba769df01585101210d937cc9d50158126ac2188e854000d5ec021b44768b10c09fa68ce7242d24903b7f1b076ddb65d44023aedbe66aff5e361494e809a9a202870995c4d712cdcb632d0bd6d774044fa6899d5e899d5ea99a6757a26757aa6a9976004dc49cd309bb1171b716012f58cbe041cd0bbf13a269cf21689a73c85619cfc4fe1c4b71bbe7ea932c7f47f88836217713edbe6033ffc9b3ffed10ede3c843c8476f5ba1764209bc01135d613698023b79484020f3b2891485dc7df70d0aa78d85dc4fb5aa570403dd5811012558f2227be690c793344eeb2a95ad659d5410b7ed8a9031264f80e980211069c185d0e4b80f512dfecb59d7fe5b1bfcd912945d995ae80e98d0047272ec4755b1e677af58093251f0cbc03c87a278220052d33288b153b640a17f5afc8f307aa26d2b21c6e3aec0068c1bec7d294c9d62cddd745a7485f4bca74ee5a2493b54a532041bf54fd294c9d0bbc73badda80c43e9624c2dd9a809f3686ed03e9df3c108e41bfb4fa212c0be683f3007506fd520dfbe70ac250e60073038622d5589696c16b7e729f5d685dd0475a5dda3ac0c273174e49b9d198e4b9a002f09f99f7104ceb9b54823ea92156fb40818477a010e964ed3bf4941778099a75892250016be6866270e637cd0413932b4535b7290079e879c977cd29faa875ad773400409d2160df610c106f786837c7de12720683dded06f943fa8f38050f82790176e837e0413f4040dabb246a02da80b276a92e3cebc3675a3a041a808ddc8fe76d411610161eb44003de84500127594d5f04781488132a93ae7581a18972b2ccaa225cc9e0023c49d687f3035615989a802d0313505d034029f95a705eab1483415f6872d0af9ada0df103593a8279a7a0250f766062f984b0c421271b008f01100d706fb354f41ade9008fec202ecb08278a018827348502ddc4e68913d3735e9b9afc88833bbe714500a8a0c3d387a64405b42be7d2ca6f634b7b38402847a624d23ac4c68b84940df299da012df30c43d094a1e44b364ce1a81d0c011f21a94e4e1312c42906835bd435bd56e866eeb2811c25663527eea02fc0230beeae6862acc8feecc535840e39db3ec8db8b9d6f9c9c0c223676987f81987c0be614448f79b018f62fffbcd673562af9973c36a08e69e367b985ca3d44bf15f3e7614ef503cb94aee6f9b9ae6b4b2af9ef30a31f5ae69e3280d2e77cc2e86ad9bbad40ef9f95688bccf5094850875dd5482f985dceaed0fdbd6ffb68779ac20ebe31bafdafcc42903a6) 11 0 _ _ (by decide +kernel)



theorem j1k56checked : Green19MirrorVerifier.impossible 56 (Green19MirrorVerifier.seedRed 1 56) (Green19MirrorVerifier.seedBlue 1 56) := toMirror j1k56


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k2c1 : Impossible (Green19FastPair.pair 2) (permitted 2) [36, 6, 174] 0x400000000000000000000000000000000010000000444400000010000000000000000400000000000000404040400000000000012400550446404010101012ed417 :=
  replay_sound (decode := readAt 0x81110bd392b790a27ce40ce4bd0b699d36faa8aa27000b4744d972f6151384d2857684a275e4bd006516215208e328fe02046f04708390b428a0901802d1c14c963222180154013634110a0734fc0b4581808103c7a0e4c8215c9b0340f690c10a09f6240049206b04823ae29281f20b272f699fc2e200050a0406d77eef600db5a200cc6081ba0225feba48fb4ddd758a462a81031820a3d02e7be2732e8a0e386deb78863d1822119463698154c13e3582289e89473eba2495be99002ce7e0742a251ce9ed131095bd3d40c1e12f4f664fe2b938a7ebad0d8027b1a101c1a26202c0a899d14fa65c9e7223f802457c7a7ecf3f4c04579a3dc5a4b814e2b7d824568f61004989e129cf108860fda0401d81f0c68deec4f1ec027cf1e32161c401e09f220030003060a24b3fada3f3668f9bda01900868080040123051221814e1809c4400424f44687868466f3811fdecd59cf4c203c1f76108d10065e50b0c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k2c2 : Impossible (Green19FastPair.pair 2) (permitted 2) [54, 6, 174] 0x40000000000000000000000000000040000000000044440000000000040040000000000000000000000040404040000000000044440055000041404041055044417 :=
  replay_sound (decode := readAt 0x2420d2030080f48696955019a665993108939a3d0329918a34b9a5d018a8b6f3c31564c6335d6962c640cd449d34e02fd88007d182b64c64fd2ec288d31f1084cd5c4912e39a2b2ca0412b6c01014010a92f505d49b6350e984b8acc4030a5c638cd860181a57e9108598f2af0508219eb18c9d7e18ca4b75c2d802cc6c2c62c12d0300042a4c7a028b7c35a9109680e938cd3a403356500c1ae10f7492c792360038c30663c0f409e0173a65920ef44e938b8e07c274cc268f388999bb0e61380196b04) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k2c3 : Impossible (Green19FastPair.pair 2) (permitted 2) [72, 6, 174] 0x4000000000000000000000000100000000000000004444000004000000000100000000000000100000004040404004444000800000005501010144800ba41044417 :=
  replay_sound (decode := readAt 0x151bd8a01066a0a67b031f7302c04787a317ba88bb629138d8a00880ccd10841a737ce23c95be7ce708315bccd3344084cd33441906ad5b0aa2723405cbd1b885857d461ea67a57a8147656b37a1fc11c46e2e731be0a411c2516fd508151385dd4823819cf612e6a5da100c280a24d44e9f7727bc1c04e45502d1dab00158ab60b9d85513bc3d408789dd1dc340c345ce11bac2d82373bbb4b0a08f6289ec6145d08063a81f0e1043d832fa8bccf3e74ba5c06965b70fb8168e0b561005d98e327074e9d85d7f6ac200bc572f476cc703fa8b6cc2ea35ca6a1d2b2771fb15f698efc5d24784bce3d3a5a0f111309800208d7ec13de0ead581248aa81cc473f7b0a567a268db0b68d19d1bb09934bd1bb3d19329c9cc2932a378b7dd8a2da351b923fd99c1c2527932eafb754156c5cba43bb54b0990946e1272723344fa972c4a30f615f5e2a8106c53e4ca8a5872528ebb5d992d60b1851808f3f43f51393360a7c24e58546423980008053ec5a314fcb24ccb229f466809a2ca34aa307ad2800acd121bda801333ec0007a32cb3e81117227d2222e10d0375df538cddd23c71981d93b264122b28f2a48d1179e63d003803653188de48e1a305a748112a0b24511e12c201d312cf31ea2dc2193e1a0ea9a30a10068161a1443a0ca480c5f63f806c942669d3019a404249d214824e1201707385b6c84df3a7558cdd70c3c424c8c117bdf9884d1e417904d855df20b852442b720e90cd98621787f018783b901031d4c0226f9d3aac66eb861e212646d5640510add82e768f0929507e4c912c8933e90bcade1eb4bb6cc32484777b94762b97879a5c9988425626adc43c0c2934e366d1cc2358211136246d4f92b78adcd1eeefa3666971c80a478786211a7de1e6971246b2764c80f7e1c258202784e9237cedc888ed08e9258550e5a3b120c0594c863ee65cc651b88d3f3367d4093e71022cab28c1efe98e6408b08c007b117227d810c15d1f047129143fc49d44f1276ebcc230f216188b9d117747cfb1276ebba3e51893c45c62f76d0c7b2cab28c441068a3789462e79c40889738812c11b6247a183a3312a37411d90dab93503d8845944188909ce30c5074b78425088184280606f973286274b190b0a) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k2c4 : Impossible (Green19FastPair.pair 2) (permitted 2) [108, 6, 174] 0x400000000000000010000000000000000400000000444400010000000000000000000010000444400000404040400002000010101010550010006e8041200044417 :=
  replay_sound (decode := readAt 0x2a771ab5c96142583543200be4314906b3cb540286be6233233c41c000b801de00c1064031e3358cdab0a5c5e8078d60425607008ced5597a4b11820c831508048c420a10a01ab2c52600c01a12a1f78260230429a01052554f1e9078889ce30a2887a4dc9b210ee00c91885287dd528018228e294220428b5004220428a084d1143e36ca51c5108775e7907088774fb9c20c0340208cc042409a10a40e154f9004830130808557c4978831019a34fd0a57eb20359444f006756897847e149d8a94480619b11fe92f57907d00c69883d5892735c280d5850024ea55865801c44dd568828e00440a2f077b5406ac2821893a9565aa6692658711bcc0b5a2142d288deea80708810d0c23090d59b2b53ad86108303e9912baa66ca53560c9b64c8246b288f1a20a94d0920c7001dfd6c1784212190749e3c2494228913a8978a7e39483c4089c98e4d4110214410a2881f40de48ce31a2bd5ac341a004901a51bc87453f85284680447b423c218500b240df8538c28401e107d10ce666d38010a23b1e14e31a404978830490540f86201efd6834c414e9460450840f7984f08538bdb0c45d0a02339c5e214421449c4ab0a11f1f62f09c0c710a31e1b0c00a057c4521fec6bcd88448853c5052f053e00f58214f016158cd821830c01179226850081d0a534309fc212d9036528c51bb430b4c4e22df893c29c24b5663312685686d86cf476c884cec597608539388078f1f4704941c2886286b27ccc4059393658789e09546e618304039bc261570f10450d1294b8a80251c71430168c2ca4a52801c54e283d1ac69bae1280f8efd10b1b75f8505785a348802ca3488d05ab28150ffb956e4f4972602b9371fcab236e0f49b005b16b2c4acc2b166ef8c405400941595624acb58d8221a0ae3a71402c4aa371027c6f32b089eef0114f8a658a788f5c354dda70a89e7097b9d1227737ae1a24c8a78913dd68e2427a26c9ec79f036084a2407b39e80a242e26151221914f788984427a271572b9b36ae899af8412d1260880233304e146601961037ea768158d0aa0770064662141013e15e1106784d8e81450800568f438024625b0cd0218aa75a154009a286002600966dd7125ab0ddb040e6c10a01d5b6463ac10a78dd1821ab995c573363d73e02e640d54e1dba4364c0d0c198900641ed021ac318540234b932b0e96342a8a7c0ee00a7ec15447ad9bc44b0c23e1080128508ac6661f90f50029125e13b8c2dd7e14a21d541d8e3884ec782388f6838ae5f393fba69c4d01d41e0172f46d72e23c00428c008440c9c579754c10023824061a16b18f4a0903239c130b10421432f2eaa071c5047bf3979e514b429480412f3cea140108a1bc594a646704244b72b4beb42382100a7618ebcc0b940102d8990ae507769a76266208040869c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k2c5 : Impossible (Green19FastPair.pair 2) (permitted 2) [126, 6, 174] 0x40000000000040000000000040000000000040000044440000000000000000000044440000040000000040404040040040404041000055041055440041001044417 :=
  replay_sound (decode := readAt 0x41d8229ecc9a2e333448fa108be88e20660aaa73002f104af38c3c2f68946d8b0ae15b1606290c03a3af9f167b0361aeab960c8521c4082b18190b642b770080b0429a29e827146687e3051242d12a51313d9c24048a6373258c856021495800e8f21a3ec09314777df03eddd6155d650c520d2f234e2208510bd6858aa89c27474488f687bc857b549eeb6109ded0215116528a19a28430540144e0031c2404416518a508629a70ed83a81133107553d42c607d99a008740b4e9c6418e87aa0da20c94a5220ca4f0b74200c43405387d82b8e8894c45c45d63ed659a429a4018c5139832ca617acd75d42e974ef82393a75e331d10151acd021ac602b0c716) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k2c6 : Impossible (Green19FastPair.pair 2) (permitted 2) [144, 6, 174] 0x4000000100000004000000100000000000000000004444000000000004444000000000000000000100004040404901010104004100005500ba0044100100004c417 :=
  replay_sound (decode := readAt 0x1d06c527bc2190713527bc2332a8f66441f4470c437180f385c25538c670b64fb7acf1e50c81b5ec40a6941e01480e80a19e480534148b4dea27b1a27150229e63c318d4122d37b1550c50c6a0e262abc43cd58518e01dd81d7a37e78f4cd0a309fbbacf1dc96698825c19e0173d401856920717da0af1f60affb78543ca7382be654299094582bd1cf117007d90381bc0df857b45c6b9e38c2e4df1f1c2eeb1633a15ebe0371a850b3bfa08fbd58e32331ac0a449788329d8cf6caf0044f70d1055e18490562fd6038321600aa27b1e82ad51b85cc90018bc6d96c420346f8e0a177db6b10632030b852d9b2e2b67da3210581e8c3dc19650040403d01c802234064608f226114b710ec4204784c291313ba7b081dc554581204858434fec6b099fa58504921fdbfb51b9167a318082c5cbe33b31995bfe9502fe5084bea8c2e0b203e3adc151b80a56fb00704073f0ac3fbc66ceec004827e90e4647fd937f6e1a3dfdb8c59f4b62010408e4d9d88304dd34e09f193827ec9813c02f2e85c4458f926e5937f7cc9051935fd3d588e2a163fb1d61188688451cf3eb098859a0c3eaec08c72665883fb61fd8cdc4300510c4f5a3e9ea1630b664c40899881429ea163107a32f4639b8c2358660a230b83d9e1d0a0510cd565ea8dcc6760af4be14cb1e1300185814430a52f4c019d82bd2ce0f119660a2249d8547fc4000a140a219b135c1bec281f497b6294bd2dc99c1e232c26719fae629f10043423a5fc2158109619aad73d1d50ac019912cb1610900a7b0c480328b0ac1804341ff8560c63119f716) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k2 : Impossible (Green19FastPair.pair 2) (permitted 2) [6, 174] 0x40000000000000000000000000000000000000000044440000000000000000000000000000000000000040404040000000000000000055000000400000000044417 :=
  branch 36 j2k2c1 (branch 54 j2k2c2 (branch 72 j2k2c3 (branch 108 j2k2c4 (branch 126 j2k2c5 (branch 144 j2k2c6 (leaf 12 18 (by decide) (by rfl)))))))



theorem j2k2checked : Green19MirrorVerifier.impossible 2 (Green19MirrorVerifier.seedRed 2 2) (Green19MirrorVerifier.seedBlue 2 2) := toMirror j2k2


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k7 : Impossible (Green19FastPair.pair 7) (permitted 7) [2, 21, 174] 0x400000000000000000000000000000000000002000844200080000000000000000000000000010000001004040100000010000000000140000084021108020358cb :=
  replay_sound (decode := readAt 0x238da2082963a208c380147a8f18288542ce0090e0489b26f8428f6c6a047d71478a21162f690d8d19e0484701eacc0917f06e44ed28db627d06704118067a1efb93a05e9bea6c39288c1720e22005a80f7f5322f85428b2c608542c6041de1a3196c48165a59655a8686500fa45ff4aa3f1ed4499d3020f7a81e82225fca06a05ca6a8595a2ac568aa0a106d1002fd3c84848a0805a46328576831d20865095231658a686b3478c22a1d90550077356bdd0ad6cf80059691be5df78f1f42b18df190e40165ab156034e4e151d1478c6500c9c8485c84597166485d166c568298095784bf74827b40922d1831d2022ee28983ac41401f3d43495e2e9c44412723b8ffe2992200a12580a19d00f1d1a90a34177c20321ab7214a86843c3e8a005a8120ba4ff78876787dfc427e1cff9dec049a5a33be1f02095a1ec2179262e2cdf17645984bfc10bbb320b3536409c5d1ed084808030acfe3b2a4cb742f742b26bf1c6d7a1877c2b6ae64a5aa803fae696a1192e019fc55a2d5e3b8b3cce8e32966e10c1e259badb2b5c9af33d01750279603671a1845aedd840363687f28b26cece135c0e76049117bc0096f06199a65da2776f3d2e3221ee65726608cb6680a80005ae4e04e20a5347af0efa877320241402ba5a8441403918ad248e97eb22a2b1c0166d916481a4750025919e727035c1646973615a4892003880059e812c513b6364591e61003cc2024144e4e3d770a534bbe4111d4d705dd8401764226714d17409060ebf7e9c2c713c20dc5a844c13c410104d0bc400aaa0ae2aa4033d70e138e2d410613bb32d5df5024464906b2c69575c51a921c00c686de29759447f1ec4b283fc23e44f806b1f08387bfa9917c87a851658c13564112b1810793d99020fa36370cd2060cf888960cdc43ecd80ac297c27248994e089380d51e16610750e48b852306cf602520c1eb982f2cf0b368664d54d82221e66b332899a73cb0f031668d106f39241943526141c76e7279856df30aca949cb3da32a0dc59b7643017ffa62ccce341fd96002e7279991c9217b324c5a05f19452eb2bda2977b46570910f787bce4e8ef0819fa8c892428a67e7fa2b28edd91a527274859c47c9c904725e8949f6166f690c18b382c923d4fa991310d8df9ee1c9c21648592930e4ec4fb21ef0f48ce48610de2c9940101fda03fb0004f82af036f5636bda2ec529578a48d2919d728b3485d89b2836a8b4c8d36100144e144e0847d0800746547ba3df6000ea710497806c204a42c7b202212d97db7be002cdd910c23bcc5019eb8228ce7f9ea403866ed410a180ff407917d4920666c07c8956390e3940066d05505ac91d040c618d4584244cd00a5f6101e043c0a2768238d1c2df2338eff0d69428878baf0c74f1cf69cc4098e65ab4b776d2e43c3c4a1127480041c5d0638496eb881feb4c092b6cd0248905d91478498e45d7b319090a3c2c35402518514a3204727cf48b84ac48d8c25686bad69505d608816290211c81304246443080144054860f10f00ca0e588bf18963da4c0020ef8acb234391c0f667019f13dac107274a40500f9f08f1d91a7012d2b4320048b90101e88b392392183280169143d6a5656a42594029c08220270ac578aca14772ad3868b30838ba02d2dce1a016b10f024090002301167210d374884884803e7a9a75ca8cc8a1ab483ee8c80150d0b7cf97d76102fbc3d07b69d06e118004e03b4bc33a398efda5912708c012f7223812f7656004a12450dabf2d15a63684a61be2807821c008110a437be00787605d13418811838ce5ac214627604ea42714a23a5f00356f2c039e50aaa8024145ddc93b971de9926025084ec58002306578c02595b4b3b651e30c112d0d973408ca1bd115d556e75f2812490e203e61985c20af1490740d40799af10630e301500690f4acb309cb196ed01b6372dd8406fda4e8f42323d306507fb13248b2419423b21e939631299652027a4c1940be80c8328596275fac60511c9246312650c0108f0a453a1180709d29c008b09c112ec3311116199518d116332155581d46533441e42425d00929348918806b2363e1108600dc842631938c558cb1584454b158300306888130844a8701206840289084628118104624038a70404982013e203e11dbafb20098232475f9561a4c6a427000f5a90368690) 11 0 _ _ (by decide +kernel)



theorem j2k7checked : Green19MirrorVerifier.impossible 7 (Green19MirrorVerifier.seedRed 2 7) (Green19MirrorVerifier.seedBlue 2 7) := toMirror j2k7


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k9 : Impossible (Green19FastPair.pair 9) (permitted 9) [2, 27, 174] 0x40000000000000000000000000000000000008000204408000200000000000000000000001000000001000404001000000001000000014200008510200080952263 :=
  replay_sound (decode := readAt 0x1774e417deb79c1188229a9946d3442044119212f25aa98a5bc0c8f4c4c2436822443a015dea4915432beac5529a104229a5ad58aa534123329662a584d6f7a428aac22fe46b745024554bd11542612d09858d1605dff0e7735bfef0d7348e0870ea0b2226f2dc06ea852102fea5b42cdc2f5652f00fbe0481c8aa3391c8694e5fc6caa843c74d458869e2263026578e19548ac57b4a2cd6872bd42cd14134b403b2a56aaa35ad36dda28210550a803595396809a15765861ff1ac3155e0a82462561621a62509ad08e3e36bd6e9cb8af31ad00aa346920038aa109b00d0873f153942082b00615465a2a8544414cdcc204406b43667872a3d021413cca8d231f7766516c0cc6502a8411cad70cab2a0022dcf044e3ec2806054112118de7e100e7aeab3d4233ff0710cad0930c3715629d3ae8b5d3a2d5478886629009070e9aa82ea82bf0d085579911540ee26f91d8e14cf405d4085561b81a61b82d3d24a36cdfb66c8baa3cb346ceb1a8358e60bbd5b38aab2cb0c2ab430aa13c430aa0825cf503e1e00154600557642586f04de416a6cc68f6cb4bc94229ad980d097df065f4b58a603bdb21722577ba68473fa76c51303a840034805072064e024b7476585de378bb2c2cede40e3ff508b8feab53f36817f05170742101d8218c0f16d3467499519d0b5f34e3d539630433e9872d30dd84638a5c41534654167484d32ab08d3063172a8204b097298d21b1b4e56e644731ad78c5185a869950ae576b8813ab4433424c51bc4594a1f10443d81461b4252121b4b585a04f5ec24366262f678771dc4931109868144a2049a46f601198eb06c049058ccc124500008358fdbda528e730436c9b31c218310b1c90408777e91af100410224b4f62148a5603da3c9a9020ca460a224637a08809615db16f4eef248043c208c63e7df766477388637a53240770a618f853ce983be9114e9022452c3082486648651122860eb084131be62ab9aa3208480484587fd9df6ce98aa984abfa358de94c9085493d16a40924b4a34ccfc800e910439e74b1bd298413279d3054e9022450e3c6a96950215dee9a01a005178a4e9c1ca10d1a883104b1811d3400035be04e6501c80b08a011ee61163066ad1900d16474c24c0c8cb42c4722cc0bd0b22df8f6c0c0246033c0948a16601430a3d45809b8158aa089e1cd530bb9c402b0ab87207fb7674ac0105d984446a8dfd1780e8b212527127be402fe02a4ce928790f07924098e229d99695d5361650f995876782c848a4f79c7c54f98912880d2c2497a9eab050c60c3930255bbfa0882320726a799f822c28db34c4b7f7744d908c9ab48c04640e41100a8eacd831818979ab20b0ef65ac4c4423fed8486d300d367d62421fd61217b852e915dc8ea47b612306690) 12 0 _ _ (by decide +kernel)



theorem j2k9checked : Green19MirrorVerifier.impossible 9 (Green19MirrorVerifier.seedRed 2 9) (Green19MirrorVerifier.seedBlue 2 9) := toMirror j2k9


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k11 : Impossible (Green19FastPair.pair 11) (permitted 11) [2, 33, 174] 0x400000000000000000000000000000000002000008044020000080000000000000000010000000000100004040001000000000010080140201104800020215088c3 :=
  replay_sound (decode := readAt 0xa031466c60a41906b82252e45b6f1048127c60e320d2d20cd04b50dbeb43d108ce450d94b44f0ba50424530831f257a11e441a884466f21bc1889e10c63040bb093c31885018d62b8af5a309d167871dd20c69cc263d7887c8f2bbb887bca30f508f048498318589b324e8923a21f4181398ae89cfe8316621e40b24494d20d1482a152f917f46423989edb61433c8a5abff5a52d76639ea204206473c93e32064ebb08650f5065079a14498ee288cac68e7bc28a80c721e10c5854e31931cfe44191a4565c6738ce25a2cc73fcf2053a39ee032acc73dc564c98e7c73de8646301944671e6143c66297a9489c83af5113d47d3e5c104ca955d71558482c7d3dd38313d1d70bb6b141b95fcf93be5310446955248885025971bc12c850b5ad6516b2142f6a1490cad2500ee88c7bb563281d64644c58ece6501203ca9a0b642139b18615a8104aa061bb681850a1069bf533b3a83e4066b5062a142b490a28cc6234594669e93b0a402484866124f4c40ae44a18527101050a95c3763722b394293db919bd12851341023d7a2894152da10a2409310165c69baba057574191963eb142ccc5a1018468b504155906499d4a72faf62a719c6b2) 10 0 _ _ (by decide +kernel)



theorem j2k11checked : Green19MirrorVerifier.impossible 11 (Green19MirrorVerifier.seedRed 2 11) (Green19MirrorVerifier.seedBlue 2 11) := toMirror j2k11


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k12 : Impossible (Green19FastPair.pair 12) (permitted 12) [2, 36, 174] 0x400000000000000000000000000000000010000010044010000010000000000000000400000000000400004040000400000000012402152046014000101054b11e3 :=
  replay_sound (decode := readAt 0x1512da4836192cc2710edb147b0c43ff76beeb88027697f34a39fda8a0817b648424bda44d8096f4009d472cd83a72768584041ec8e7620914226c2d04d9423a7da44d85a8c74e96d226e59496217a2211ccbd8e7fcff9487e42c1931d1604c50af0a0483fb191a227690d027680dc2a0324b196c144898a91f407c37c32514813f259c2898486f864809b040148888ff74d8bb58ef642b4a8d22c197e1236f8484865ea604dd38bef93d125dda5620c0ca83ea10b9d8195440519bb6107766ecddbbb4144ac024802501950777b5883bb4863836f68bcf088abaa94c3175e4bed11d516181b32bc900f6d27ac9086045435780536004426f05040a3c224f24f00931f2520bbf304ea568a2aa096690590abd2000ec72f19fde85564f67c87c04fe02cf9357a29fb4b46c48629b01d49e5115904016c6c06a20114a5601366bc32a163a3d540902506022cb81362d3b105067b693cf4b363c04d9de62c484d2d1085ce04967c03c268f0cb206bb3e4001964499640911157b7988800120081a24bc56f804f804a561b5c6510494100009d10d06d1770d42c68682833c23c6ef518fba78012c4d5e02541944790855e110173a32a3cc00049bbb081276131e158af931f8fac0241de0131c7dfac0254c17e1f4c11660ac4c1167e42cb27e6d632f001e9f806847d366c1961538d914498f82b8b8152b001147051652384d967c513459496741b0ec281399db1478f94ad814e1a73c0df96653ac8e3f026c50a9da09c901267385180e0274144049ebfc5fb10ca042b7ec99c03ac12397846f45102c4abc7228d4305195088f7388c04e362114bc43c2054488335fc69ff4fedb7b0897e59fd59df07f9c722890bfabc310af473f08210dec4784223db12cb7204b7244b204b7204912cb7230cb80812bc912048c04d63f3724012dc8ca049158fcdca0360a19f7767c8b33891dd0b2b1c17e195e1646813d53478f93e48427119016515a27e716f08322b4488311fd8b021fa278211941a462ac40196605856211310044212588320012205f9e2061131f842008131007e00843056f4442c48c) 12 0 _ _ (by decide +kernel)



theorem j2k12checked : Green19MirrorVerifier.impossible 12 (Green19MirrorVerifier.seedRed 2 12) (Green19MirrorVerifier.seedBlue 2 12) := toMirror j2k12


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k13 : Impossible (Green19FastPair.pair 13) (permitted 13) [2, 39, 174] 0x40000000000000000000000000000000008000002004400800000200000000000001000000000000100000404000010000000200001094110020400080815022243 :=
  replay_sound (decode := readAt 0xa053532cfb5361615506e78ab04f6876ea413cc5a80160e55099fc16d2104f6904b6643650eddb9e20c13ca6a803ca0a69018020d923b96270061629cca1e247480de50033f028914858d9e28a0811a3439da41f261a1d820e20c3e54a054e2976021ec2d20cac5001a1ced22802621fda00a0a69041a110677b2c106353511918c122d1c6578625b04f3105eb4e290ed234d216015af11096be3c0de63096c864a272c2c18410625a00d04f355010af870f65895622c05f3141064209ed3d210fc73e5f0f8e025958691c27c20427ac5d10ef925fc21896fa989fc09380938ccf4448d6e775348c014d5344f94d384464cf871e31cb5220117fca44073413bc13920286cf9eb08521a133e76d045fea600120387ac71f0e80b18e28b8a1d012d1a78c10c83004286ee0a84320c42801842964b62afbc44f84d8abf3d4855e20032826a943500aa5b41541c0a9c20c96c259c408817054a38400e20628405442961be1807e2ff08465c3af48df262039d4adf0813f0021c54ca5e2ec69e05fea740abd2dfdf2836cfa67c401650c11c19a14b953b17b11145c99a414cc5c221099a50ee0914bf417085a8311050184f864b589c9000388413d430070219f644c44191c4209eeec904f30417f80643a44e48a6113209e8387244cf0e002a7c77a9b802030860c86fd5be23ff7c7fc70024520cef85d207fe00abc031230e1064089c4a864aa249967061067140e501c7ec18b4921893141cb0029701ca44ec1861279bf82929e1c050a8cc03e1db68ae3a43d4e41955ac52f5d55c6dd688028690600857c2502a320c57465202fc6dc01a5ae07c321463a221bf00104a418d50151e058c9228320a5e1d8b0184661c6b2) 11 0 _ _ (by decide +kernel)



theorem j2k13checked : Green19MirrorVerifier.impossible 13 (Green19MirrorVerifier.seedRed 2 13) (Green19MirrorVerifier.seedBlue 2 13) := toMirror j2k13


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k15 : Impossible (Green19FastPair.pair 15) (permitted 15) [2, 45, 174] 0x40000000000000000000000000000000200000008004400200000008000000001000000000000001000000404000001008000000200115008000402020150088843 :=
  replay_sound (decode := readAt 0x18e4dd97ffe00009395084338f7de197a26db113d71ba81175c5d8875190217a3162fac4dca1ef8c40012f2dab1b54d93900816fbc38e772849edca2897a31bfc5bef0c31007be252306b8dfe7da7a288ba9c905e8c928315a042a7af454819403e022a91bbb963df5e7e023d8030a5e95d23a56b2f488067fcabc80a3c9012a7d4aed9893f7d4ad4004777f3ca04c2a9ccbae3df1961c7cf459854e13b8ca8ae09ec4e0fd3c13d890da4d0d09c4016bc0d0271167054be080164e1251811c8821025f1efbd0aa7a30b338a7b58b724efcf69be07bedc802d4c2854848c286ee858cd69644213f96b987be1e8c77131737731090d307a81710690e7ae03d13f8d12f5a49d297d7a81f41610f31c4c7b675e88de883df38754d12fd5ca828877bac6f11a9d37e35ee25c2e10510804780f421aad0f4638697748415d2e20c4725335a1a9bb4842b420fdac49081af47c713f8cd686a7c748440b97348d21121b9b577b4290821c34a337731c828f7e610849c188821ed3890f9ec9bc86e90debffe8f7c83af113f8f7e207b94328f7ee1887395f698ca3df843cc902ddbd1463dfea52bf47be20cad08f7e208e28ddd230d4b5e13fc26287bf36f707df9d226b8724cd5a20c353451872436260c442420badaf20e48a264e4377d9028d51388294088243e7a50f76529890e13629ff8e7febba92a23df1e61e843dffb76070f421efa427821e8f7e609228e19050884968e117207bf13823df89299b18d3beddde07bec6c4c6c5355bc64162992636639edf07fe0970a63885c71243083df78424a62848e67783347338a2007061e8548a21c030e6e6018dccc1a911efd4a700887392d1967b5e51efb73083c07dafe4eb3bec80dcc64b46594ad7c510ffece5180a447be8871efbe20353277d988216626e44cc030240c9c829c7be5d72115013918657885008307be10c01c61e7c1ce2ad76e1293af188a8d10ca3010abda34fb9644ce4071d4965e192591312d1c514554f86b4788038c48495d6f00a18b5198849071d60285a11580296a35daba044b2a76f541e00a237b2b2840852c02c1c819eec3b720392001dba45c39200a051fb658310285ba500a5a81b431403a31f5df6a067a1ea93896820a006fa21128d1049205114447884a2085114400851116a222968825805a80e451d7784c220a12c00c3dfc660048ae2b024c00e59c6f0818c31bc18de508b9611cd8c8564c49154347beaca2a702a22b284c4057c9387be760037348016e6a8c7be96a0a2373484394e50347bedcc699a47bed680918e3f003d733a4608e6c3d100dd0409098806822069872ab1155981e97a3df19391bd944384200b2282a200402a8872880c602ca9e8851ca32cc08c4490307b9082a22caac9aa307a364288716424f45908828bd9802a65851a4644a7bea8129ec5b4f7d5f169a951c00253d12219f204a58289c0b200471c3df013d887a9a127a21147b2a0022c3287a101a034dce4e107b9080f4cb4c247b504ac59d30840b9c0498a1801090982256ac0dea7acc55e1ccc210050b2c2216f3545187a9093041ecba22d401a02c10b3e6974c31a194a70db28ce01694652ad30888703401110eb20ab19b517a21c0d200306f8c01600ca0354f67dac887f8071449f156a00104927ac1c83300c14662d237f443c3bc0bb40313d194d0d44996106686050d0de50f521c470abc41c420abc518ca001a32f244e202cb427de713f510e6aa21c45849c4699840065842483f28d202d40e1c0d580776c598c5e4a517b8dab42330330045579081a1012101a90840006cc210058a30f7da) 12 0 _ _ (by decide +kernel)



theorem j2k15checked : Green19MirrorVerifier.impossible 15 (Green19MirrorVerifier.seedRed 2 15) (Green19MirrorVerifier.seedBlue 2 15) := toMirror j2k15


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k16 : Impossible (Green19FastPair.pair 16) (permitted 16) [2, 48, 174] 0x40000000000000000000000000000001000000010004400100000001000000040000000000000004000000404000001400000018004c141c00084101005429112c3 :=
  replay_sound (decode := readAt 0x527b51bc67f00a19098a42d1c84a45515784180948a8d467859b79d55e26f28507b51bc069410d82cc33c22b3c00f13c214214f04f0450c858300424e4081405763d9901015c6970c92022866f6029c9a001c28a09c1ac59613e7c05c380525b6c8ae100daf214ad114bf037940044940044955526e048642228967301c60429029787a58d25966484307c51210cd10a298f35318e1d892470e2d701cc84a718c8582ad510a866c3821054f00ed0ac734401409a4a79400419455405555e10800a0e028400902037220293282521dd9424080a250832aa42aae6b9252aaf0883d308a35480ba88756c923443977a93182803de960f7463ec752015c885058b3c8d58c280a5284b32129d9b1fea5084c87212b21204c84ac851908a106d47d1035366e4f9b37d01246c324b204527212aa5923a979094214e2d27d439c84a488174434442a600878912361225bceac91324b48850ce3ba28835c416787aa2f285500077581a24010050541af08db91a6dcbc1ef0042a65bc2df28789f753846cc743780214001a3870866540263b8000e15a2e44a658452b850c53857c008e0c52cae74b28ce2ca44e3f0de0849fc47cdbddce11b33afc4f062f51a21488b8c0fc1ae493afb72f4cae14a3383a716651482f07029c4a566891a7110a080432) 11 0 _ _ (by decide +kernel)



theorem j2k16checked : Green19MirrorVerifier.impossible 16 (Green19MirrorVerifier.seedRed 2 16) (Green19MirrorVerifier.seedBlue 2 16) := toMirror j2k16


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k17 : Impossible (Green19FastPair.pair 17) (permitted 17) [2, 51, 174] 0x40000000000000000000000000000008000000020004400080000000200001000000000000000010000000404000200100000800110016001000480801500222043 :=
  replay_sound (decode := readAt 0x5602440c0809170e650d0922a143d434320464480cc50834b0ca14646db84f5a5cf0e9341c6b57300888c64c880719cc020b042780857a1e992649030cc2000004095d1b560e02bae462e192048b8c70e30421923871805a40af5050260811b5b174aef411861ff191be6384211123388aea2241400ba5ff188af420c43df5e942907bc31095d3c387bc672d2eaabcaa8a2636dd555a23b591724c41a10c4150e4436e4c8827f90429dae63ddeacd00069921880214b4cb08e3279427981c80161905a0b0c713e255a01844862b196284d5a5c0130469609a606838f82a146250812ca6a84311229052c0082a118b6fdd9830441800acd01238f29381188c069c54c30410c10c65122ad1884b5030d429a301ad3806b30f7a22819129c7cc915d0e4014b80aa9880a5c318046a4f52aaeaba6388aac200a2a00cc8ab02dcf86786b31c7c8908c38f9800630040d8c09c055c8358991c3189da30a6398910c882426e21697d0ca15505fd5a187590576c11bbd1805764b042183c62158249708490c3c9232062d82908130865cb128d002112306490560218722aa62eb3cf910587631aa81420c0a8c0aa13882a321434823301c9af689a00428845c9604e59111440424100c7129e10c038d0730414e13a398c73c931e30589e42596028ed64c005d40126616c0a355ca1894558006c51000358004317540c964e10c01c6b2) 10 0 _ _ (by decide +kernel)



theorem j2k17checked : Green19MirrorVerifier.impossible 17 (Green19MirrorVerifier.seedRed 2 17) (Green19MirrorVerifier.seedBlue 2 17) := toMirror j2k17


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k18 : Impossible (Green19FastPair.pair 18) (permitted 18) [2, 54, 174] 0x40000000000000000000000000000040000000040004400040000000040040000000000000000040000000404040000040040044401054040041404005414444543 :=
  replay_sound (decode := readAt 0x4418160d189020c01900ef90d2cd1038c318d648ad4a04e813c41794658c5090531405882bd9f0113a1b70f690d847f801025e046419610b86037b3b05786176c59a6f4601f50ac3a46b8768c0c040204c7583bed0c825a08a1648b11f4163ba5354631623f5ed990833390586036c384103582fb98b02c619c81aab20a8642ee8da31848fc856190e8e00a1c62e8cc00629cd423089438e0594aa8c81f0a000680550ac20c68e4b4e5a23e96903394c1c761062c10c0b1911f6e6625b62c644ab043c2841eb120ef45496080851f109ff832613a65941e4d5841c842c659309cb25b08d2d1c660c5ef257a9619a15e33960667c8331af1ed220b031877b3104c6ec04a2f3d1dd8d4b07447cb1a5a21788fb16447cb1ec5838d2d58c2223e7103198cc41b0e2839166d9906708d9939822c196004) 10 0 _ _ (by decide +kernel)



theorem j2k18checked : Green19MirrorVerifier.impossible 18 (Green19MirrorVerifier.seedRed 2 18) (Green19MirrorVerifier.seedBlue 2 18) := toMirror j2k18


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k20 : Impossible (Green19FastPair.pair 20) (permitted 20) [2, 60, 174] 0x400000000000000000000000000010000000001000044000100000000410000000000000000004000000014040000001040046000120140200107400540a1110a43 :=
  replay_sound (decode := readAt 0x465094656ab901013c202790a0bf086cafbe7644251cf91182335551a0ac5fd388d952db1fd0082068ef48ed9687a498911b26491102a58d204bf89992c89ef9090058aaab231e33246e4720e6d5046401fdb1c99139124f408803233e491ac517b9243fa401029012f0a6488b362dac72ad596f38460bd6cd8102f91232b20bf8b64b06167bd9246b228369a35c9200516460378ba303bc51202606001c4b408281572e14d96b4b8e325438d6bfbc481631b92aab625a12b340b343fa4192acf1293fa938ced116b3a28cd70f91a2e1b0316f139193c4b9168cfebc82f51806cea59b3b1cb32a0c) 9 0 _ _ (by decide +kernel)



theorem j2k20checked : Green19MirrorVerifier.impossible 20 (Green19MirrorVerifier.seedRed 2 20) (Green19MirrorVerifier.seedBlue 2 20) := toMirror j2k20


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k21 : Impossible (Green19FastPair.pair 21) (permitted 21) [2, 63, 174] 0x40000000000000000000000000008000000000200004400008000001000200000000000000001000000200404000008001110000200014000080c01150002220043 :=
  replay_sound (decode := readAt 0x16a4269afe634008851d30888502a75a254424c26682ad18d00d17a03480ab28d94150304e9086bfc4c522601110214834e87b1a743bba9ef6e763db2905743b426330858743b003a1ce5000538032c38032c914261d0ee87743d8534b48cb743b470c220bcae87445ed8cddd0e0142147e7065888a11d0e620b4725d72eb892447a80caf5dbc8904f5e001661a9c8931c8828a0444287c28ca3b05110e147e9c48510c51050e510a44cb1edc2b7b68aa87d7b051311551bdb051311ae91f856c3db006262c4f3806102afcc60449e8511062174c86215780037c908e89800c5d6f000090c58009c60894528af964a3ba68a35353628579500b00d01a9f3b601b28f11b462ea810cbd86bda58b54b03765a659e01a6d4b1e910a9c0d003adbd842e2c8e3e85036b3c02851ab9c06ec4e9f22cb53b02ec76da671fb02b0293b9c62101fc9b28ad8b44b22a069d3008a98203036341141392c6e852891801393ec84e6c802c3b000247989a806d3a1491b921291205851052d62e50a3ed4410051d811c3ddfe8a81649a689df41f6a40db5bc481a81ce85da7636ac7fa14229e0d5858f7faa5052004eae327471a838f31595d230efd9577edb6a8294f59c2b73b5619b731c6aa95339aa0047799fd327b53d40da6a69af2c77848a2a509a2ed4b2464605793d40a16850b25081d096291528911a640e7b5203036181cd4d5161dab806406a0cc24f671482ba06abb2332aea01888aead2828fb2483eaba1ad5de366142c444056650327a064a2ef07c16d8dc1a29fc97c7a9ae3f21b9c91c7d5108a5f4ec16967d1405377945c85900c906099362f59a860bead49050eb39990e5a928e610a3449226774193057d487a0d1920a9818e05f3b69cc710c447cf13309474805d8284f27354458593944246ecddebe94f8f0e666e49ffe57df2480b6d88d6cc2a11e497be19b8fd0b1e5293d932509becc551a520511e8a408106661755d61680574d3a2473e8ad2c51a249130c3fb521bcd3e6604065d9606906661a4196169587a901105210ec83d4220a42e928428f5093da8232e67ee173e7e3b1065c1a3570a0d1678ba4773d521378506cc70998c42822195b5df895080b89666bac24842811927e2efa0c65dddca0941fe50b006040417d9847195667898585e00c5f4a5f41940652061926ab1282006aab3a6c01a664e5b0d9807346ccd5c665208ad88048ea002163c0283e84068b3610ac33a3e8a213db035414502162146ed3909f822c8a2736a22001160a2218b663088d1185014bd000100303532665ab45428944894c913bcc1c106aa8980590ca472c88eb128a2a669c66b152c819c918c0816501ce5aafdd5dbe10224801031eca70818c01d16145581322598eed24a2daf4c66555ac38e9b33d4d6e749cb0a8049a74b020a987490b09d382d01b128aa8c4d1880657a92035842934adc74d9c7401ba55d3a4032c428) 12 0 _ _ (by decide +kernel)



theorem j2k21checked : Green19MirrorVerifier.impossible 21 (Green19MirrorVerifier.seedRed 2 21) (Green19MirrorVerifier.seedBlue 2 21) := toMirror j2k21


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k24 : Impossible (Green19FastPair.pair 24) (permitted 24) [2, 72, 174] 0x4000000000000000000000000100000000000100000440000104000000000100000000000004100000000040500000440004900000801401810040d402851102843 :=
  replay_sound (decode := readAt 0x2aad61023cfb023a462885032047f1671421c475b235391121264812452864e565023cfb023a40c811ca064a63408e21bfc08e31b216fc74a84442bad8d12cd918b94305bc6284493d0969e95c0dfc1174bf5b3943ef89f102de570225d6cad94812a59f640aa08f5b39455737c0f5b486bd5e4a4f6c1217929792844808f644521339408e10da0473889008e148ee9bfee58004728293bd02394339ac6c917252ba425c6023a94854fb00e4984f4a5b34e0646d896e5c89e9574f4d4980ef822ba943011d2065cd3952b3408f5e9e33a19394e53c6717fcc55e408e2a842a9eb04e39cdcd8ebde121202428f1d53e4204113542183be82c7aebac5de1601489010c9cc69ca00b2024c1cac809e80315618a51c248a0470008ed27f948d94410b7bc216f08a81e2e214375bd9400238420cf171008e9c88b09d2289228c5155eb32576a21bfe7df5b181948d90b7940c898ed7a33004720a126f89011c4163143d0fd48efa421534b585102df52fa2424c7a240857fa21d39ad810a6042195b9b36616fb06111e88dfd9deb651b33d6248a080800eb6f172b651452200901218ac0691c248a321bb21500e6049de3a6add1fe00e667e3ab100d550a843aca16f0b78497f23e9bdc9d8b27cfd22f14485fca0a340f02248a75bb3251c16f480c74aef8ea8505bce4805d44c6640c318036fc67f0d53388496401c2aebb1a20282ece9031d2248f3ec5d242a1033a4e282df0875942de16f09220dee04a54afa8be137b90a48cb1e89b8ab1b8bc8be221203e19446d4971c75ec1525120a39616fbc616f48e59c054aecf1d264a04439dd61c806af5be140067f5d6c49382dfb29aa473a96fee158dfd6f658819e77c1c900003c2de0143ee991dced4b7593bdba14b628248761872501b1ca96d76ca296209428e022513d9c9293ce28813c877d5949f679785d87aeea81226dd50c626fe17544dbabf0a8711f095110a4e3a463a574048529f5a38ca413b20a27730a843c9c3920a3906e057388d8e38827641c7118e94fa8a3c59e8ea77b142ecfa51c7144c91124b230de27fba425164ec89f4a00a5079018e2d76a108ec8c775da9aeceeb7b2eca445d6e7dea6220428048d5c02ea71c80975bd17b49c92ce8e7e993bc3087e484c74ad97ad9dd6ced48855d6725d6c0394b97c4e10d5002de43fdd655080b7a416f38410b7a416f20e395211d520e854dee3e8870426f2d4e7e32ebbf8f94be50e20400a1b6523489f664f5b4811eb7675b21fdd956523add9b2a4352b76784c0c04091eb961c09388388009da4327bd00c3c31258488486aa6bac21246cc4b0e8c840e702406c63d76c6049198bda400325603252809ed922950ca5bb2f5b512af54392481981204782b1b37b2a43022eeeca900476a04720704c2076a047466611b431cc240cc270c00220470c674c045c3af6190c628f11fd7a710189b34653d02039461651981231c259b482df088416f023a53cd19811de2e428334b1aeebc5e031469b960437dadca04763894ab1204234d89d812e8f5589b2d48180023f82ac4296c3411ea40178f6020558852d9402381b31e8fcacec4310d21ba2d401bd14f540238124303011d81808e04c02eb045532253d198124800433664c18eb31f7596aea9004811e514678c8aa829d8e932c0040c02d7654f4f5023a7a047d9522069c7a1550d811c4290) 13 0 _ _ (by decide +kernel)



theorem j2k24checked : Green19MirrorVerifier.impossible 24 (Green19MirrorVerifier.seedRed 2 24) (Green19MirrorVerifier.seedBlue 2 24) := toMirror j2k24


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k25 : Impossible (Green19FastPair.pair 25) (permitted 25) [2, 75, 174] 0x40000000000000000000000008000000000002000004400001800000000000200000000000300000000000484000110000030000000014080800415000023200043 :=
  replay_sound (decode := readAt 0x2969960d1358edab0a18b9a252c60146b12d79a086c176022314b3c225a6aec284dd663c23472da156c64710222a9c2abfa72e21554e94204010ab05539782da8a65ba1bf8d866b89251e12289e10c3e4e212d0c536d1882a8c2a8a24093174b05a865846fe3155a50d98aa6cd7ee1582f75865875f12c10aad0aab4c60055b545ee968aa4af5861c7873ec4b4ca16444429e81e1a069c4fc2d682a558d9c0d282888b1503db335a505998a19008d1eaa14d0a2f2f7e278a6a019e10398005025f15b510c094ce44c06679f24031478c58918061b381a794454cdcf22186cd46b5e58d9c064f20a78845962860a05843065ef84200601af196280a0860d03560dbf01250f8820089f8008b51928552180f845dfa4f28289c289c1080a38f07561f1a8afc36f0bd67e08f98be23e4ed5245108010ca539aa042310ddc628a58598092c42969b8df8a1f8014448931bc44c26f8f8b09bc20c13f01995842885e17b98984ca104288bf32c28a918548cacc575bc2662f0520c25801a820e281572b8c52d60c01821476710901f7c929a25002cf02a0093012324f0c02899ff933ff0862866ca4ef0b0b000cd0146744c66b0049fb15e08c106a1a0f4c8667871db9980a5dc35402e664ca288a22e4333d4201b96e398340605b307d605196e38049f03fb9bdadb146da94d5df6a8c041408821c494d210dc044c0011812ce2683b2282ab0ab202ca224ace3aacadb914a53b03340736578676a51474b7892298340dcc04f440201b91fe704157d48c1f51bf68d5585b8b38462ab055c576d1aab1d7a130a605419204816a57ee5c993d11f805868a3f2d61f969e273415cd837fd1d1df92bdb6e94c11888fc30d204230682ccf695547a05e1d216d4e0d02283409cd6900b02edcf5a9a442e15a2f9c66f6df308885894179e467ff18b1578bb01449e3160698376adc70446206b01da8c55aa40ca616d59e4657688947b41304653141047846a6624aea9b6988883341abdabaa334abede813a8ae9c218cea42000c8ab2079e9d38dda2ac42f469ff000081a318bda9824fa1871f6c144686b199001bb21e11e11679618a4544564a79c9a4a58ddd0adcca454a7055454dd8d40aa96e1aae19ab2b60b706988adf585100dd99529bb3662ab8aaddd31601553041468782017db735b6984b293a576d0c4cdc1a96e718ac0115c0189198b00249c66adc8d10e711689e2949c450cfd55c6652eaa4ccd5a200a1a59166b0812828cd12cd2acb08f3810a2b14b090cc25059a030385166331b08406b80fd49da36e3c4b1543c3af3346d3633c037370270cd185c1aa5754299210199004c20020dfcc1b916b2) 11 0 _ _ (by decide +kernel)



theorem j2k25checked : Green19MirrorVerifier.impossible 25 (Green19MirrorVerifier.seedRed 2 25) (Green19MirrorVerifier.seedBlue 2 25) := toMirror j2k25


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k27 : Impossible (Green19FastPair.pair 27) (permitted 27) [2, 81, 174] 0x40000000000000000000000200000000000008000004401000200000000000008000008001000000000200404110000008001000000016020000550000088801043 :=
  replay_sound (decode := readAt 0x2eea8b3701c919a0041d4c4c168614f78074a500185a406118a19001e56566e03fa034c2f3250ac6119a8353193611212cad162258d08d19362858ccc6239250f268945544b42783111ba2ac4833058f7a8a90d30bd2281539350179066800eec85217280220d09a500634c30bd85ec2cbcbba42d97ea702520234c30bd68ac7f51168c90102354b2201851a4141102a7db0c2f9985ea288586143d39a3dccb22310012144640c4985e00f0e46c76218611f4422689108c410a0c1fe2379d5ce10c4b1d918ecf51957e9190a98200c7db6b603ca11600fcc1315e0c60d44660ae30ac05798262cd33c058f28b10f3c42cd6a396fd9ae2c30f27221163e195d710dc5bc040b66c33fa9060d8a4c655689686b240269ed4e6a245d0155b17d9e7fbda7bc9c88578e895d6ec771732c568400560010c7ce056401620abc8d5eaf232235ed840aaa150ab34148f10d69010c90f647a43e418063469190d91c6a03f8909cd20607c2a21ba1409ff0aaafea5a1131d8d735e2b380bcaab4295d0f0322658d985235a9aaa32000820063881bf508801618e216a97a0c850f9c7a40096a0b294920a2c49900603395928d204114a792be84268034f3429eb096a9672fe32ff96b449b3007ab205862bb232aa58134b84380a30f5025846a6674874a2420b906b251e11d5103a6c755020a4e6247f9448e4771a412391dc2395dc13a33d042c574fcf64831edc6b15db105763df9e943c89f94b54023d46b26123a37c8dd16c4d4626a1d4690477ad67a8f9d8d28246f9da2e511842756984b08c82e5123bd58462a66264bf1b02445844789402325249820a44401e45f92675b1c6e722362233041c943e2017a118b235998a662148894649c42888d815888b1b4f7956710124c0dc4a435105b1311a2d831cc6cd60336385803c02e83afc4df330908d61d67064cc911de6674848498828498811022275b8c7c8287a9671246f18797fccdc62807b62811d231d285d318d9069ea2ef2060ace938829203e1b648008c36d910c21af3f5b648b1020430668efd49190014f316008aa87c64180842943ea1f6143e96ac2f30b0bc025b10198a5a718f1574d880c314237b780127d9f4431a556ce45a555092c2fba5b620b4b5a1193672203c3056016e82fd218b3b1e1838e3c5985b290acf4f780f5831832fb190943884703500204e85e56427355518641e29c9e26489845589e5e22391d4d90ad87248037b02c803208061cd5b146b1a09ad12c0860e7dd38418a1005a8) 11 0 _ _ (by decide +kernel)



theorem j2k27checked : Green19MirrorVerifier.impossible 27 (Green19MirrorVerifier.seedRed 2 27) (Green19MirrorVerifier.seedBlue 2 27) := toMirror j2k27


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k28 : Impossible (Green19FastPair.pair 28) (permitted 28) [2, 84, 174] 0x400000000000000000000010000000000000100000044400001000000000000010010000040000000100004044000001002004000200141020005402a011100a043 :=
  replay_sound (decode := readAt 0x15862a833713beb01c4ef4c07e3010044061506b6c0add80f04fd00291077d8c285320d686dc114063e201304fec4b5196461200574b53d83350201e6321a96968ab6aa10afb326b0a854b58612804a5af2423c5d0110045f59d20862cb38c42593950dd881831f012110e044e41f5beb58611c7188182ad8c08f17404614440117d708beb48443126e22cb32c11e2e808c2888022fafbd912110c49b88d699602208a0fad21053a4212f310154cb1839e2ef17436843296a5a90a4dce126344cb1aee60943883ca8bc63896732840d1b76008e562328896026161dea4748de00c4c65931aee608a00601ba39458224dceb27d1019b209f5046416ec68401b3605053b41800b73b9136704b1e0e444efa6b032722969d60333e89020f363810b0c2650d1c1305310264e366e1b341224790ae35a718bea15eb02e18b088d69808c0945ac8c249558145c3a11ab484a5ac349c1c61df3a31ed5c31c8105406c8a03715d09c105d1b58586042cef6593558354058bbbfcc182dc154c520355ce32c9c5079c4a0e83f05669179a3738acb7a683f4172ea42731aac19d365d064ecc58596415706f484043a83f7a66282b22620a812032c10b2ef4d4a2d754193a85e4bd61e00292790a62124f2f29e84f7aa6142bc88c28bbc230d16142328dacdda4b3407926eae833eab324cd0b42db29aec2f4ed9a15895f4298e30196044c68790508449bbc125b684924dde11617926ef04900507555311ff8462a8b84614ca1c52c0d56018a08c7fe128b501149553a80655d60c4107ec68893749b884ca10ccfa9514259c439849c49ba4ddca3667281181181145ee23b4960082a88e49abdf71808043218b619122d86721f66f088838cbf60559695423b810c963d99ab22cc882e27a671248419d352170850184b4598652f56d68329394077cc58b5359812e0241e67280a4026622eeb7f19b84bc8ff24c96c32162d6471c81200c20b4b598e52d49c39298819728404332) 12 0 _ _ (by decide +kernel)



theorem j2k28checked : Green19MirrorVerifier.impossible 28 (Green19MirrorVerifier.seedRed 2 28) (Green19MirrorVerifier.seedBlue 2 28) := toMirror j2k28


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k30 : Impossible (Green19FastPair.pair 30) (permitted 30) [2, 90, 174] 0x40000000000000000000040000000000000040000044400000040000000000040040000040000040000004404000040001000040040414001005400540444014043 :=
  replay_sound (decode := readAt 0x179cd28e20a388277958500634477f66068a944c585a011538a998d19208a3a0c882760a518d42bc881db2103240e5100292c944a327e9b025109b109b10d40024190ac947810640938a14793215633a081b1391ff52f76768d49db13ac280216145602161001d7d5d5026c29731c0704c0a2a83718488643d8a21294b0946e461e43b7c0d0a0044195841902c80c58ad82c0355d58354555d8972675b26f5c1e757bc287a14073836a8049d6016642d032b04b01677791c0395cddd3b858835cc4898321e8410eb9afa700157a058d22b48c07ce889d921c39a83f273165e939e93b8f859380f67e8547d0271f87cf80df80d514f303b24e6b38022ae773b4ab27799899a06620480b6488b33022ac08fa74162ba11d988120c8a25ac3dc7419c7415f241936409576cf84cd1443d82c70a8b471f02710d7c92c0a44e7a4e03e027afbe286d1f82014ea29237942f523f10669f75a744440053f8cc8031e92166e4cb1b980cb1615256585601e959350739c154a0390a99b480400648e37202d9187282265b2625b65a2003a5099037a744a1075808c04bf4b4cb1c83a9264020332200920a5e0399090b77b28b862c82a42a23328d3b5cc0388300705d82418ba14066561593020ce4464b003ee4337080d185e867c295e8d3c2c288f016000990209260182b0a23ec09cdc979b0d984d2bab54b2b5c4346d02419024e21ad801d9ee02131259806dc1802a3b00390634b485840b1c8019c7515b66c04419b00720315551e020fc70056061c01c8723256c80957499c048875422000c282c048d436f0b2632386c528aa4b50bbcc09800229c92fd05a2b3485639ba29ab0ac79627700a3618aa8a3639b03c058e4add3c02ba0ca230189698129e7f4525f9c6394ad425f9ab3a69382320b09ae60842ebd98e4a6285f00fa0c025fa8f045eed01786a263d3e79168eb4738d188030d9590de0358c8d01e50b8155f325ccc40574c25f8152c58ecce695058e00a2f4f45455e865ecc497e03bb4e6a5949dc3251589cd324c9a97138e4bc12ba0ca2ae2d90cb80bd64d804ac3c094d548a5e500195e8a488648dc7714ba374faefdc64542eb2c6c813025c25fbaa03cb24b716b1a084e8bc38088e2c731344f925f9c045669a78702350e00e4e700d2b7a90e6204edb60511c4bf700d142e04eccc542ee23bd4604ad1ce5805a1570059cb1a25fbc0743c285ece0a03542e50042aa50e3556c74798afb30bc38ca25fabae2d2692fce080388295d20a02c80642a26494ae90058aef028ac44fd49c410500487807c9c0d932e8451c4105019eaba4c9471002ba110d88ba51c4019eaba1e9432b6204b621e9c400487ae6e48a02c47aa9a95a049ce3bb50bb9d0c8a108b210acb28952890a17036455a85faa7c92feb10855b4bf0ec9542fd4f5136562ac30833a1e44e6448454e6827b6a17455ed1a155a395b9999091f8ca15401545590a154073608c2b1545d69e18600aa7284b4f24bf710509c00413f387a546b11055d3af4800e01110248d8688ca2540b303d0d4b455b9f670c98034608466c02813c0001cc17a4e00c004e00029c59e194e92161016304f5b866e620046680e42a6112ee2304e00f8fa00029cd67006e65342e92fded0c50baf2634a8f045e25fa0aaa98d2f20090f01211725fa8752fced0013000f5ce255611d289c7c9007c201082e40105296c86) 11 0 _ _ (by decide +kernel)



theorem j2k30checked : Green19MirrorVerifier.impossible 30 (Green19MirrorVerifier.seedRed 2 30) (Green19MirrorVerifier.seedBlue 2 30) := toMirror j2k30


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k32 : Impossible (Green19FastPair.pair 32) (permitted 32) [2, 96, 174] 0x40000000000000000001000000000000000100040004400000010000001000000001000400100000004400404010000008000004090114000854402809110068043 :=
  replay_sound (decode := readAt 0x5316650290ec6007bb0429cd8c0580e8c10d81ec08c46665e20a10a10a183dc7bc273650aa50d63161e37363097dcdbc2a8dd8db1b5a38f227b1bc80f157b1d810f63989979ade4589207b1c8b0c5593b184b0807363510ed84ee8e610601dd2902846139480d0741a801a80513204cd8805462e00500a8c022d25463da94140002bd22662da9ad8805362220b0005132d6890cc46f40813dcc214d6c0275c76a3582500154192117ec6a39d8dc4315f6398aec654700595a6401ca262b15d0f1090962d0e8dc2d69ede0af179c43b1f5d8c8ec6f00c3880dc53f66007571231519089973b193223ba037a3480e516193052a05b3020316a20d6ab3328d9919071b104524c666082f406052d86d8e2bd101db84237f27641720044041c185148a5776290926315a0847349e2665da035990f63bb6d880309364a40c0ca142ab38f63195e9d73064c9280556eff9000811c3500811000406a03d080914ae8410ab04429791b618a0dbb4282c0b002de5032076360629043b1f0808523a1ac83d051d98ab966ec620339caaaeea08a700357354d835f19cdd8d4df6326bbc5e7111bdc3a214c14f0f3555794b73ccc55e651c23810bc67b1b9af279e51bd42895fb1bc062b7bb1af2f7631bb19413c2ae8d00f933d8c0146567f28d267b1af2065abcf631b699a2f27dde0a4e1ea6bbc0361c291d5596deecb0801833e5101dfec6520a34b42ee9502c073603ba50d324c383018afb1b0ac82200bc20ce50000200a6ca11c044040bd400998728274a18f98318904ed5313b1f6310d9cd799a400521d8c40dbb73284286ec657120713d8e518850cc2b2064a2ac4147b1a9b11c2b660d40ec6c684bd8dec736a341cdccf1709e2f34bb7361ab9b63316579c88576328a7a644f6b667375a8f35a4f7017b1b737064b2) 10 0 _ _ (by decide +kernel)



theorem j2k32checked : Green19MirrorVerifier.impossible 32 (Green19MirrorVerifier.seedRed 2 32) (Green19MirrorVerifier.seedBlue 2 32) := toMirror j2k32


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k33 : Impossible (Green19FastPair.pair 33) (permitted 33) [2, 99, 174] 0x40000000000000000008000000000000000201000004400000008000200000000000201008000000110000404200000000000001080814000150400002221000043 :=
  replay_sound (decode := readAt 0x4469010642c11a40419d3f66f2ac563a0bdf1838e8d72ebd8d2061850c52063223235c38e55998d05b78c8d760bba7e1db066821ace950291aef6d6624564a16811b24b0656427e8061de9095941e786394628609fa0d2041ca828b782e845541a408c9bc882017422aa0d2044882017422aa0d58bc5679fb061945a0128d64960cac84fd046bb77d0b0292c196185fd49c8814acb23620e4a9340842c0860f62a8452936efc2b98653fb1009fa03095c609a408187620fad019d3e849280c72a0d1162dd3fecb0929fd59505dd823563d2d202142cd03562353484d202142cd02a3d82356082d0821533020a0835d889e2c4d56f670f7c4729c2af44084214729c85844a0d29245cace733b5602284490e641a90e509010a41ab0210a41a09ad09010a55fb072c554042a65a813447282279932c2a1ae0562bd1555e69c290227d0d2d2c8f52644f284d29a73e1af64575271298e041d6301d9100c6b14f2d7ad18d2912e222d38918a07dc2598445e6c89e017a2230a41c0fb9906d62278ddc9ef40ebecfb2e26b6980827127f425887039e50b2570647a6690aa813e2a254fecd8b1a9d1c2f36249e98dbde984b32fd55995502fb892aa05f733d4a8301958a130259c6917086d0246d0262cf686149d850b36432d2e3ec556534968b230a240d618a74f13d2d8a520cebfa38c856549d896a032e3d0b39132c5550296c41555c7d968d45750b027acdd7b28a2aaa93403913ec04b913ec7941ac5428d236540231a882b051224518bc1130d656f0a228c443c44fb05108431667502ff095ac6de77acb3dc6d57f6624053a3445d61c839ce1921a438a250822214617db0bbb089b166207ff483738592dbbea04c511f31cc74e1ce1388e74f9010ebb497b7c26c89d45d1368c8b31b098ba90e26776f88fa239354878ed02ece88f8ff839486273b46b89b174ed7640c928b19b9f22678bc5867f053865684f6e448bfc71e42f6307691440109dd8a210d1db43f049442ffd8e1077f829247c2c9c7e2794951958c108022ced2dcec313722df78646c3f44378e9842cc6dbe1877ff296484200d2200bd488d48802a6016d488cbd88f07e20448cd8e22fd2270d72a6310cbdc84236c41c35045fa44e584d21632f688e59ca331f157eac915d6539b8c90d48c7bcd10aa559785cb5422fd224042e02fc17e4573976989559e01d22f85e8842313b12dbb4c6910b6146e6c5ac7ffe0de68b310596a5a31c32c96e5a728c42d41834c2a10214b7db031d450788a0b3db618a59ad9d2a0c3157a820abc210a124b5305f0ea114e831d41161a820d128cd39778ca196c862549c29ed166a2c59882c8b3027c137c52459f36224adf3642528c091109e2ffb07728490d48ac1fc268d8294b394575fe98c33d616f0b9db3222ea32c4319108fbd35638c90c220e8446384580935464b2107f923c4004423d1517a4e6c6714205df8e8a45d8ab15009176239d3e4255df3d7b4f12cf080df125f0ca2ea9f801200a2dc88ea1de480311c21eb1801004421230859c976499aa4ec4708b1aa6a9c47bbf09c20c330e7faa84b46ab18350d43aa0820cfa74aaaaa822a20888cddcc15408859f274b2aa99b19550446512c56838aadca3222328d6ca06302b2a520d225a82ab52a235283288b0315788644a5291f581490403ab24b7564649ad401149c97464b58718119c618190e530e51b629294a15948dd666845cc4d8836eca70da69f2868c7ce8bdd7b491b0c73284b999afac41063397148db8e863396ac7c7557e66bab8ebeaeef815d629846e84e48c182290abc6d044694941b559324d9f44224114889045230670661319f529f64d21891a1d4051181d49c7a66a96c8ec1ca4c0a1b6a62bef1ac0b0a7ea08c8e7630c841d018c555754851c744167d8af4d65326b28c90dc2db27ff1a5e106130195c7b23348ce20a7efe360d70511864f025c7c8e032aac9e8e00cb906fcaaa8a3243231890c40f1d8a23103194be39706623a41e3b50e5cf90390684718f5af55d55780485897d38b6d80148c6062eb9c220fda16858fa602842446219d2433a4c68b51b99e4ad8a7148c4075e51450d4103ed78d19fd0bb681bc2943a6244d3c82232c0c8c280ebca19fa13a0a0666db489b8598659e206a0a43d5f6b22623aa623aa40cb83f2d9826165b4da197ef0ccc0133cc41240cacc2da6d1226dd3108e8822e9884918118b50a2c19554c585ce0c8872420b9d55c0c5a02d056064c406d3562a8290ce44d00094b5a80a85a14a664639fdd35641119c6810018a80057d1f625a1de20532c010801a0cd86a222b4cb48620d30b2c80c525a330408fce61659858419640458629a59ce0661089104a445599155e904fb805f55b9bacc167de9482052cc47be6587cc50932ce3428c82f204823212a0321b1818e34cbd1246418d4474e04a041ea3233b08d21e7f31136f0dfceb0f0903d46c6461a73ca1bc050890d8da8904039d0392f170a9d13bb144dda1b8a29c6716862367b161261236584847fb68812de234c61746108137f04beae13d767ecfdc2f4489e20c81932858f03c48c538cc8b370e31ae24683758f7598d38b69a3433d0caa8d34056f507064455451c14d94b705755986411064ffe34c631ca32) 12 0 _ _ (by decide +kernel)



theorem j2k33checked : Green19MirrorVerifier.impossible 33 (Green19MirrorVerifier.seedRed 2 33) (Green19MirrorVerifier.seedBlue 2 33) := toMirror j2k33


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k35 : Impossible (Green19FastPair.pair 35) (permitted 35) [2, 105, 174] 0x4000000000000000020000000000000000180000000440000000a000000000000000038000000110000000484000000000000002120014001500400009880000043 :=
  replay_sound (decode := readAt 0x1915a30cd68c6ac2046857f618506310a914c68027661c0a9c24c2728519739440245054a531a414a2bc52881257e10843591ca6582e8472d8534a19a034bda5f1483b548308b548281520cd1116ecc82a32c2de25d3019131a08a204002de0cc154f4c6b210a664cb2c395a6a4a326132c556014120a018d0afed5b231b199684290528318afd7918443057e23592ca4c4395596894ef3dbec7b785fae965bb2827e210aac88d0aaf0aa108ed7b05900a9826b419e43c5379e49fc64a7d84e57ac455e0859d851cad0ba1352480158524938649023c2d10215acf91b9624e34900d585240380e8010708391223939094d045299b528498d4a768068845642757794b8e66895882a210d05f8d31a452b7672a4069a04534e3ba00830bd379ad0d46121274643810c2d6bc424522a99f7c38894434c24668adcb7b41ccb63b8f5c04664084fe66143def6f09271e03911961386cd81294099ac81568401a33417ed00238506a234d64734201935a10cdf1911ad166ace10a976206bc09c214234e2c506a234d640ad154844b1a10ae04a6835e04a694c65a108584d6b2371ac962a5182a234506a2359085085341ab4264b4c057080156c300136c39562953f2ef7542286633f500e50ac6ac02c395e68c32c35390518d0038ca86663438cab559968c6a19a0ad595894d26212ca14d001ef54f94f34035638dce67888f54716144e98e455c58e50931888344098ca9560151daae54a02ce1cb11426b86cc221c31a326018af2cae942b4c2315e08c57965c760e3d0b75b12b8ec1cc12c647a067a16e554f8fa03e7c7d98daecac1af12c55c7c0d5e5d2f42f0505da98d14600d33a1753a14ce46a599601a5e61ca07221ef4b5e7329e6b4d11927f1808196b1890e35ae25308e584093e83e74d6032e10a1da88f70401e9b842cec7647ab03d3db489b3204c0096c802282385c07200ab9ca8f06600afd51e1c908df0d660145fbdd3289c008d694be49a823e3c6980b376035ae5812ba62d841178f78489b063e08bbaf0f102fedf824384005a8166d34ecefb7f6c8020f66a51a71097765607627110113ed70121cbe4af00e20852ad200b1c711d8e9d8d18fb22a1d04ca6490bad4382498565780f2195b9032b196c6560cec3a81e1efb0e70809cf576ed6b0821ee9f386d0abd816bf6e9d61ce3ba41166d34edc3a050eb0808880f57389417616b671380b4bd99f66cadc81416fbc30f48220e246982360404cd686b4cd4db9da8aff355139a8e37ae2ab8057f0151e08c457e027b6754720512446a98337139a90417c61f06f12e0137b36352f66a0c3c0d160e25409fd9120bf6603890789a5f02b5ceef12f5c1101119e7856f60b26b46072c4f730229000cd2014120d09fc106d902421f1ec1538a9d4710ded61dcd070b52d1724d2361df0b8b85a8238740a6ce65543ac1b44b1f550e82643449a8d2578894c7000bf0e7a80bf5766820b264f7c0a42027318a54cd5d48eed6601c574c54262388cc086cc869c277984127b5ae40010918a918b66ec9b891b6c9889921b0c54a6b95cb08656f5f477c3968a90ec14f68a860d82679b899b8b205080b83ac7085c6910a1164561075862b9c48d320e21c8029ac80e2279b86290a1b5e05c706d371cb14b121708a358dcc7279e51901081efb15d9e7d8e2d215d374d49b39a85ffba400e6488440a383cec2a688da99e52dc0e09da803d5d427d5888d0b3367ffbc5119c74b8440e1d33049451c0cea35212964c405616b6401001c2b1cb12139c20400a994e699d0ad900a129d10a300b64c11a00c646b4c430a7ab9f8014214d0a2220b60d89380538282c15f98404cca802b22cd29c25f603d05870708478a53704faa63b585e780e44e4169698be882142287ec5416a08eff58649c9af3c00880ce910c6955c05a4b50df1187e0da224284018b104fe97dc5967f90fec028f12889232111a96f2aa12ecb60bbab4c1658aae62eec4429009ff419938b39e4a5067058f1861f09dbeac90b77002b864082890ae8e07b01c041565bb1443dac3237b9b4ed115579108c102080591a76392ace08b893c39028c928a90acd848fe1bd59f6978b360a21393e09007e379a5f32b0aaa91609034bc22b384fde6e42820b00683db057e12a3ec0801048020f42ae740040107a84c010a594eb91f9a02a862736ad116652329570c915fb9000b82c200c44600ab8afc002010c6b64d3a5e366e195ec2573971c40f425841da5f318f192acccf382c893386400c89000b52823688639b382345401267915d0829f888ae6a0240ab7a11874f697afb9afc929882a6a7044c05785840e9ca18d0d89f530210c0163e4fff06dea630c4ea6639b27fa8f047c9154653fd8409f66496604e1cb0388ae6dccd527d99a5ee2574d63e5998350e4e5b840636243d98028672d4b934e502c58260d48246252d7038e06af122aca7a1a8a2e54b038dcccd3460a953db45e99200e572a5e8d102a58c5ca5015980e57f5c00113020805205433457e86f686119a1e8842c33015ac32e41bbd1d0a25296d0c119883864242008ecd311b4e659a4d33447807a5462621d9274c3b9966f7589b140d0e08ece45f054e0ac99366000533449e4bfe48cf2004b5f065cd82a1123bb6f9f0a1d8053f19bbeb51054141129f8490800afc3d6a42fe075289004d40e1ead3500102bc44257802bf7679b3ca7ef9f99402bd393cbb48853662e345457f62810ec8af11f9fb15567e789400209fd4a13f084015ce017b32ccf09a0e41ce63d7001110c455cb28) 12 0 _ _ (by decide +kernel)



theorem j2k35checked : Green19MirrorVerifier.impossible 35 (Green19MirrorVerifier.seedRed 2 35) (Green19MirrorVerifier.seedBlue 2 35) := toMirror j2k35


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k36 : Impossible (Green19FastPair.pair 36) (permitted 36) [2, 108, 174] 0x400000000000000010000000000000000410000000044000010010000000000000010410000044000000014040000002000000103400140056004a00513000a0043 :=
  replay_sound (decode := readAt 0x103314a45585412814172128121eb7617b215840f31451380d8d931524a8d5c63ee806c6c886ec81e12001c86d04e4c54144c92b00a962cf0b90a223fc8c1b7752b1944964a01c628500a36258e8b2177024005451145210099140994c5996c10ea0681fd58498086518e3488caca044a344106810ca810041814090e6a33232a37c1137ec258da3ece650dba4a4f008c864836f408804e48ef246824939310060f8312448d201c960593e52032a05ed47c0cab6c48392de710059b3142efc0f4b0dcb0ac28655b2b02138d520aba0431bc4a3b314f922603e595488031919658c958049000845840f408207816012f103c83f602a1d50e80d319e417a19e41501900328ad18a2b450b08229dc3569903c65a75558d10ca85843cceb1bc8081646cac6c2d9527891919103d98e46496a28584071a39031a3aab43256632595840040f49e106d9570e448025a239ae68966da209a2ca00112427b484e15138831f84424d2912859e09c42447aa11c80c638808848438b807ce2135e0808481fb291ea9c40f48840baca6a8c7092efcd8c71c200723b08e48d5c542808ef1a3d0bb162077c95cdd97947792857281eccbb182384c8c) 11 0 _ _ (by decide +kernel)



theorem j2k36checked : Green19MirrorVerifier.impossible 36 (Green19MirrorVerifier.seedRed 2 36) (Green19MirrorVerifier.seedBlue 2 36) := toMirror j2k36


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k39 : Impossible (Green19FastPair.pair 39) (permitted 39) [2, 117, 174] 0x4000000000000020000000000000100000800000000c400000000200000000200001000118000000008000404000000000002020001014150001400088800000043 :=
  replay_sound (decode := readAt 0x267f28618c928802c3ac008289d962b07a67f2aca0a89a56e466bab2c19a16394d28b2dc8cd6036a7607a00cb02256778116841044a0066a7464d4c6066b359149cdedfab38ddc2a24f198ca7ecdd8d928e00714377a34a2532b28b840e0d9435871735ac33636430f460cbad6154001977385e8e9e1482166a5a9016b5467286860032f8cc0586728c6f9002d434419f0c7012709b3be2305963e13857310e7e2e58f84e15a4541f8e6f4e3e48bff215ce3e7e1a2f06976418097ac7c5d53d8784c12faafe79409c26a5f62beeb3e6ecc3fff3ca3025cc5ea453cfc18f8e108df70b2c96b128508c7073c0de909f35890624bf88f925d63f14267f30639c43613d8819463be1496dc93b6e525843f0a9d103a73b6165e1b724423d4d8599fb33bd084c3f692c600059402503eccd004b32b56281fa0c981249f3d652f38e5ba99d204bf7f85b95471867cfe3d6a07242c908125abca048f5d2100e000938c2d785bfbaa03720490e5020f4599a20dc106dc985abcbb48067d228c50aaf5124808cf514568c9a96856f8619c3331e5187c07ce2c76536304ae61629170219bca00f301c1c6507a52221ecfad50c4cd17a82a1987a5473794cd28556b14e141ae917d7dec403ce345e861c0ef7618bea32154a713d0f2a22e49390c00f64d01ac86406e00b0cff607a00c525634b581e946095650523b724cff60cd141ef8abf43359ad1db920583142c71a6c18724c6b03d296a4442e75822c8a2707a94b3f2aaa0592cd832f3a6822eaf5e5a045a0335a32089d608c95193d90f3e7790d1101c0100f90ca0321e53a8da034c2e4300ac6752e493529ef41b8d42229ef680b3bd4f6e38320bde91bd0550fe510e869c935a901055899992e00919390f21d80399180cd62b26bbd1b21855ec453b835851cb2d60333a4aa12922baf7ca836effbb632cdaf006c8194a8b180033e01ce2431ce1440d6a067e02cd8b1a0abf5d6a1d9ebb18a996dd646f380a063368c04c18cdb15d98080d01a0b266b19a700338d35208b5202c2a8ce0d950338e0d2724c3830184f85845b10f68696732686237ccc6ab237b0950f302a9a2b518ec015585a8cac18aa86dcab5818055606c03c04660d6249603dc8a417918ac8a19a583d4921a83e4c68651a7143d6b693120f5254fa6262b0e0d458748d434b175ca126325464702b4065e86b69224cd48629258b220fec14649c5a58f84c84a839e500c184168a68ed8ca0631ed8222cd42866256398920e0f4c19a165830bd186a0af8648c8f435921c2ccb50ded8e2bbfd58c007b0e405870e7fb8c907e05238e21238f6ec593a8c00198b910160db0c32e5289fca51b8d29585c618ac35941c1ca5763bc200d310faca5e0659996a1ae1400185b28b686340480b1c900732d1832e020b31c4ec6f1685d624a23648e7ea32c729d251935fce19610592ca2c52c518646c4643fe18704700335a0bfe6f180c0aaa30e64b032e42392865d86052b54072c3146db121a96c3140901129611c8752d862865dc8ac29661b584b6f19ca36f8a60ec8440f74e19338805e3fba14f998718db0b0dc8f6c4c0cc5a0ce2d72c196113b8b39629726325875fd05b480316c01c5e39ca7e362cab682811105e18a5e4628b52860646416641411732a95351a6c8a984c99b231aef72ebbd8f46cb2b3404e6a3435e469c793c5aa2b635ba36057b22145e4389e53b2181258f8f802039ca880a880cca01cf49f3f2c426a8b1f7c502240539b5341fb53135a1a87648ca02316ba6d64bb9767202ca7c10138603603519179c8c416a1d61448f3803869cc0fd4ab0020a067e50082a403789b0e38820ef14ab1671c45801562ce1b82e0c358064300190648867c4a2263f00a4464000d316c3140b08066c5b82e4c0c98b304b0646d963cab820c8160da0802ec031619960d52b02e3f6e79c0ce00cf920c99234c5654a0586463e29960ce2cf30b5140d167924fae7d7616a069258fc62080bb7986857713eeb0c3f7a397186708320bb19e61157b78c66835163436a6401a19cc012506690c00700b191241f739400cd28b0e695cde601202fcc9f646061be5c5df3a8cf6c8398139600b53883065a9060a242c00c6643608fc60003d85e448380455693f1a47d836673db5b4d21890f78002c630a1cf564c63914555ee16c5d80359269072c11f43488546295208611fa446295c75769d47118742a329298c4a098311c109091ebdd6a181973d684fe467add51a83a8384d5923a799eb17632b398a1a372a9507523488cb4fa42c33899f32753a81352599470b4d6268c049acca54ac6390d800c8e0272e4fa7ecc6668d98e243252cca4ac8093990c0a9465f5c486db0724e0190e4a963e841c01ac80f90000c006162b42a624c51248126b329514162c1cc2c72c05fa70ca022a28b1c45e60b3b5163c138049c2c58294e5a91196153b31c490add8a279127915ca5f44845112d5fa990322bd4b02496002cb9b388061c5a81b2032c9630e396396008aeb31252200d62c364cc7f0561b22ac28602c28858919cb51dccd18ac9a037c9324b0358c090e00364549fe5de538950ce72c613c8e5acb380640ae45356ed632ee39fc41c8cbaa70065ca74e2347379403b31906c2e43d9880c876e48ea67ac0de28c0356f4806431804991282cc6db1ed9911ca0b3eac6a7f4982c59f98fc41836560d9af2898fb24d6358deccfb2aa767d80c0a079bb06ca95e595861091c300e7cb32431ca30b8e6815272c2a76012037233031184c662c48aa9581f2300387294b90e110128d4c60a53042ec085f75e430211718931c0064a2ef202b20070c99e8b32429f33031ca9302b75d7b940575006dd6668001902d012c5872ca04) 12 0 _ _ (by decide +kernel)



theorem j2k39checked : Green19MirrorVerifier.impossible 39 (Green19MirrorVerifier.seedRed 2 39) (Green19MirrorVerifier.seedBlue 2 39) := toMirror j2k39


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k40 : Impossible (Green19FastPair.pair 40) (permitted 40) [2, 120, 174] 0x400000000000010000000000000400000100000010044000000001000000100000040044010000001000004040000080000101008004145400c2c00111008280043 :=
  replay_sound (decode := readAt 0x2a5f39b9002c250c50d07b318630651128ce0a009fb432a5180339015c48131c4ca5015c482202c249f084108a906e6db149e10899065220a48070828491a0cd602009abdcd4065688a22040014af7af40812b67f0321bd6f4802519c40d274a300a2ffe5b1890557b0111db132480127740d2c3ad2648bdd0528045f87a407a13ba943320019cb1b95aa58059415b129b918c8e67f0078c5ce06a0180298d146029592656444594162d864839406bfd91c494420bfece58838d02c431be094d5891471490d34c914055aa69c011fae5a01c53876d14443d36e6108c72c8196244e58608402120861080108ce217c85a2d02872800671698019cd97c1a0ab66828098e2a8386c8480c6b1c72f9242c014e29b70019ca2b1947348a0ae19c0d92612d439ba00d0801055c03c55a65a839a38639403a618e5f1526b415ebaceff6feb810c3212432b3b2f8332b26b74924758100e720397a336a5803af82d539cdb4e52f5ad9920451d38e5183948021ad6f5ad818117613ab386064edc1d5c0ace40875e720a62fc2629d0047258e9c92ba30c83146619cb381c66b153a8d8cc1128919433aba005045d582242d013d2ead6846acc6317c5992757569cead62e7073314bd42691c4178b4201461738da85f083508e982c0c54a435522f4219d59472c25e4a0a853733ab50e590bea6e65a869cd68705735a8854eeac196f71d6f461a42cb4e08117574043c19082691104579da70cc195e431b406a0a828025432560ab06a85fe0638e19383559a1c6534b74521aa023dd5882544b6a2280168a5e5a5a6446959037e3d75011896297195b139b5364095ce50ebc211d7b4bc853f74a68c5f76616905064a5ed2882a0b5ccd506555b4dc940885389204419bb4192e7410b42d58ed92c390d89f2415439a5500ac658e919651aa1622648a42f910df42fa1a64f024842f8400a17e649669221a5984a48828ad1821a8a0a2b6519144a3ac57922b17757951a05bfeb324429abd9a13573aa33a090a0e70b05f75cd53354f731f3c01734804464862865e4268ea1a446dfe8cb49340cc33a1a44619045cd087b28b065d58c9032d42ab50d433683e086f683c83af7561271ae3fc2e11ce2951239b49d5b4b344147d79c56a2dda544c934017513d24520d664945b412c551fe94bca29795468a6ac850478511cb78b5a835471bab355d5cc710a349768c28772c4838e09fd42fbd3b14ec16199920c652410c5eac714eac61a1d597b28c0113722872c85f38bad434039471392914712c6f812ad1064e165d5d131caa8b342c9aac74cb18cd36451be7f69a9c0c4cc9c41c31ca5cc886684f3b532cd0b4c04f3146a0a7252865591c6eed2864e734093955971a1c652c9e6139466a8736958649aa2411e048e26238a212065ad2c39d9a9bb9466ece29c7b511e102be51a7dce29c6b461a83e3aea91037fe06e0cb24451304314c694ba94d3c32cf0c5b949acd6d92c3edb9a931ed9c16738915430372c2c235e337726a5ab2d54b5668d46eadaa2191474dec2f0b542b2e78242c50d424571208b7359b990350d432e0d4333d842025e1756e6c4739ab1ce392b394152ccc55070ceadd599326c33851231d38628fa980c051d79c2f799271a032) 11 0 _ _ (by decide +kernel)



theorem j2k40checked : Green19MirrorVerifier.impossible 40 (Green19MirrorVerifier.seedRed 2 40) (Green19MirrorVerifier.seedBlue 2 40) := toMirror j2k40


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k42 : Impossible (Green19FastPair.pair 42) (permitted 42) [2, 126, 174] 0x40000000000040000000000040000000040040000004400000000040040000000044400000040040000000404000040000404001000055440054400444001500043 :=
  replay_sound (decode := readAt 0x220a310a61ac9a2ac333d4e6e186894aa98d19bacaef4c68dae63594c1d2df07bd69d9b6fde3d61d893140554041b159a024d8825a858fe9842b444fb049064c433b56456346201c78089ea0bcd6903785c410d817de1e15e046bd4b4e3049db6c6cf51241979ac8a8e8723a08aa8122859d0942aa0d34a29393d9610164a682b3d961c40e5f06c41adb8b215bdf058db7f00883430f80722f2d1413538b481413453483190862128c489bd32c276c582498f6d0110318c8c508eb15d5664524421fa6b6b0a4336cd057d1b35cd91841cf046df14e55d7e2b905a3e2c834a89fce9187271b6fcbdc762cb7382b98eb34b9a088ea70f244117f671eab16e5adbf317c1d56ae739554c54044a53a4612d60b1605dc2d1166d1396a572c1026e96c058c0b0458b20b1e674b8e2091698b2193161cc442429c81856eb3d751bc357816790087b0b20b1451eaf2d281bb8e62d5ac132983ace6ca74c4e0a3016a80b9d06372065c3b68efff76092f201477167964327849b0a70590641972c1107f0ed9f0b8b3801087e9a5df0acdb4401918423db9528da76d889c820296699c7aa8335cdd92862394dc474870dac596ca08402171fc0662df5684c2582240cf9045eb0cd46704b0639150c8e145fd994ed942701d564229cf04e1356344413d5c2a49290134eef126ba97291671057215a90eb200088558e6461632654b269414c9e4321263ac34e5b4e4326a103966ca6131c49ef4e59c38495a951b58426b64b52ab58b1823571f7158aa62e9a310d8c651090a2cb06d78745910c4ab88c30282cee987f2bebea8f0a0f30288fb055fe6805bad07b2790cacfe68efb2cdc5a5363064e110b36710b10b3276b091738c9f645a5cd88844d46111338488727b410b2422d217c14667303664c2b2b198ec00ce3ae2b3c0c2c74d970e07565423db8728224280b006a5a96e59025eb8ac9ce2ce5b3c17107204b60bf7c1046c30dfe8197e22ac3bcd882468818e4542c4b427f565396f3671548759000448b4b9a8b08b5b3e6d640aca452664971658f210e7e482d95866a38b519d6652484841b4e426422b2990ba00ac7077ec596ce2eac608d305d7886cd11acb288448144414e11a60bae0cd794041ca0b32432b369e26c84509b1b0889e6cb8ff4e5d3879f9e256702066d1111c622da020d8968c296aab02008bcb20b96db816aa917c60fde899dadb993da8ff5784958bae865329de0e422c61538b54df61aca60e55808f10b988520510a23453481cd18a218aeeb4818a82138a0d13b10c529a42e9944288533b10842353ed804485398d29a1085634a689de425898a0d65b230158e68aa204c1cbc211cc9010a124c88485327b083191534051390f3782984ed8b18cb2b251982222eebbadad030b8e50a7bd26262162220cce8fe2a0627a62faacd8eca2264fcb58d0314ee9e89ac2f46ca8a77310b395144c9566d184225be2f562b296822638b2083476d0f019e1ef08a090588558cef561c22368a3845a5c78895f13416b24284d2cf2ceea931443d77569176511a71a2a384d8de72218b72131a7356306d0983a230f189253486d205f065a433ac6031e00e3923d6096b35168d30140cc0d3c1289262c24b487ea72babad890a23164821110c62042d1da3064403398dc5ee2f7882294191b524f13c245a6384299b173b430acad0c20c8c2b2cb307301598388118ab17ad09ff08f6b485342b738c558a58e554a59a15b8bdd68779d20c284da2f5868bd98388d08579b316314d98d2c5d7426c34211c208d3462975c1958c4002e81458fb9c40cf00b8c28032ec708518b5e5acd422dc341ee4b872c620a53c0c832f2c24b6fc19590104296245b13c618a24c41177ce8f92c22aec83185c87611620ca13484c705c41ac80) 11 0 _ _ (by decide +kernel)



theorem j2k42checked : Green19MirrorVerifier.impossible 42 (Green19MirrorVerifier.seedRed 2 42) (Green19MirrorVerifier.seedBlue 2 42) := toMirror j2k42


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k44 : Impossible (Green19FastPair.pair 44) (permitted 44) [2, 132, 174] 0x400000000010000000000400000000011000000000044000000001100000000044000000000110000000004040002000101000020000540000a0401110000a00043 :=
  replay_sound (decode := readAt 0x5e308696297644b20d11a3022410b19608f58d1c24cb271ec10469daea342323d05a64b88a3072d46a658c6905a0f11bd151550fd4e3578c62041861060d608f20f084109188102aa8a19630b1840758fd906ca86cec7a864b9c91096724387092890d8ad9c29eeea4a400c832e0b8236212450e01261192e9109087712404313282d2754881058eb0648704092796c203470efa4404e0de20a44024c27f8a620194a661024a53e908493ea34fe3606920270199888abcc9084930248882c805fcc52e61ab9c130c2bb30e592e124725308e207ce1ac4032ca2017638942703e1c81069083221164bcdf284b71bd09b13989a2aee3bad883236ab98eba5880e7c3a4725311c2f8bea91003301d0795e9b2d69935e9050c6704b2b1d3488107905ecbb298b627b81e78918c85813ba84048c681ddb0231a68e8a5a5d7e29cd77381678c9448c94eef6051e58830410cdd9421286bc512811af56673c5a6ab2c21866a84343042210950208d3821910b55dedac484913f308c04f195ed212a1a7c4a98daa13a10abce49d5c69002f28ab275f57762ad3ce90b2f8805e25e8a1f210ab4f3a4eee2a456552455a869b149b149c19550efcf686dde7317d3ce54705298c307e1fc4233b2cedd33919639454c1005e52cdf879c90a0932eb08567a8216f1c216a1a88859e38ba3b44bc40aac3325c45a6b3643c9a91fa8832482fe9d3a24cf870e765147be1fbd084a1f56f6d1bc25022a389f5584a1e484212a05d64bb7ab4d68de9841881287887105d033eaf08444f2c66982b0cc977845a6b3643c1f7fd446842110590e50a1dc0b5b4d4e5cd2ca6ae20408f48ac0833a4ca1c9ccc720a0c9c46d8e63a91c25b276f10449afd80810625890d00c85823c74ca70821d613bc993e5dd4b782364c62d22ce2d44b08bcce260c21c20490d7a32522a4207a917a20d42533c669b60652165a4569e198820c4168184b2e630913272c3350a2f39e323d184c4861a31d79899a08e4a678ca02793d304a17c52268538d939aed72d26facf3327e859cbba300a5690112de4e7563f22f2659af110a9c06d0a6083a0e659e7935d0e365630518fa7ee736864cb25d09b25c65a7d50655df266f4898e1a8d2023880a659796a45f5f508630d938c06421264cb25c21a66f48388082b64e59a51a1b037ca0c88d30308d28931f2a82262f509aa838df17866923a7f0e244bb43498a1a6a45a1ddf8a720ad28228b3d4032b702c0e3ed7b5584a36230f0cc2422b348190644066648818e4a6af584842046869032118210911e8e8fbf7054792b35478810c1f86009f3f0d5bf9ca5d4fc7a7397a7e1b43aaa8218508407798498203bcc91cb50726a9a9cb1c108b2a8108750a2f51788634c3091cd5731e396b518ea4718d20d578848106588656ea0c920b3b15882503525ce0884882e6750d0caa1133cd28e50a24b3cf5040860802a1f286d4616da8827290882a0b32ce1d463a91c21c82a02163ae48a21d33486e8a36328e0930885b2e2c321a6a140e3128128410a064281c6a0da6a145e3397428f09244cc27be648419880a6845dd992325409238c941855120ae93439ccaa0cadd2830e25309f325c4979ea12194c024e56a192ef2d3100aa00af9d7b090c40aac33c838b0cd88d1d0728992999590f18acad4182a04332) 12 0 _ _ (by decide +kernel)



theorem j2k44checked : Green19MirrorVerifier.impossible 44 (Green19MirrorVerifier.seedRed 2 44) (Green19MirrorVerifier.seedBlue 2 44) := toMirror j2k44


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k45 : Impossible (Green19FastPair.pair 45) (permitted 45) [2, 135, 174] 0x40000000008000000001000000000200200000000004400000008008000000111000000000200200000000404000000080800000001155000000402220000000043 :=
  replay_sound (decode := readAt 0xaca4eb42223e9569c8e0085203224531a20250220a88a684b0c7f612a03c58c952544209508078a447816147084ed656895396569b6e4aba328facb6cecf6460e36b1330e8462014a844428019b99caa8f2d59431802373386280501652815108914c915a9080300df157530668810610a2842061060b790d0c202250a353856e67177da903e98063731895880c046970290531466b2015b18edec436f722618d34b4978ab6c98ac8ca89426345116352d3508a9ec94331d1980142d3a39e781c18d5b3b355a14678c52802e462eaefabed505288315e4147d087cedf5083d98d0d41e4a328504bc8c03c418d22a318ae97bc5968b4e337319b99cd6ab9500344a880584ad8214ac7976a5016518038e98020c520310a50b5e215c48cf5f626e2e1112118021cd351b7b070099938a11a286c9a046c04495c0010a61774cdfe36c0689512c009510a39655a3a24c5044ec066288a60828036c0254a6b2a0dfe90ccdd84a8a3000552c146030b3960c92a4a80d0220c84c6b46f7c0672d5900952540686de5357bc8b4fef8240162b310a224846490a4a82bddbe9684be0592aee9936ad5931561ab2f0d604f57bb6d9d0640af62d8a58ae8b1d5d7802540fe7988474c2b1dd18ca3a149dd0061184e85dd8d24aa55e6e85e480254510842e950aaaff2179308426b02ce84640720b819010a24044084aecb01e49d1804a92af244a8c2c08c34802cbcfe90558c0b024ad8039225124a8036c58f93d64d98c434a49d372886933a8ad8077b00d910055b268958f448aa9611c0137d8d2bdc8c43989545491f222aa403bbb559d6b60649016723672314e15f2396cd79c5f2204c4ad9fedddc80503ccb248124b93f225451b017e00190813db96e4f1b3c815bca020307fb5fd018b27cd1dc9ff01f676209501bc7c84074b10b2f4922c81677a902bc9b98c80f083d82c84688c38d62c8e579725652786005902c50033664c9d6e610b2044c0aa3d01f2a28fc1992567232f85912dd15df5c9cb260599ab2a8f066e4f06bab205844d244d8ac8c4a8b34a8b330803a3084b041869546a508444895182c81514690992ca4ab02312a128c41b3164801d1e41144a8aa4a87fc854790012a2a8d3492a4a977d3584b28a5c022d592a401b11232540d0ac1e4240562bdec000047b5ba16012b62ca05ab0ac1921006e119379405179124ec9a06427df080dfb6e2c0080d4841861254950945e28de58c20035c4517840080312a3092b908447006422259345675021108084848593319254596562182ca833f74606aa4aeab1c8828c77e2edab61690845a92a36bca180692b130b894096210c2e2814432d198152b1051e7aec8bdcecea4c75a4a18247b6af5548a2e567b56116a13c3125ee404408616a111227b2c2e5ee4049ce3d31448cf04402c455401ed804e803184e88e28b3f29c12ccd99b20cb67101a6aff87e0c1b6cdd918951473931f8a2238a60cb83421240227c11d7e005b30438649f5a77d61711020084c89714c1ac21439f8858c00ab214c4e463049207dbb419e2af227003e88832417aed0e53922214401306d140291bd1eb82ce768568e00845c28859df7b033c0063bc613b6ec21f5157b6e9309d1889002322705248e227e50c7a780724416a11c66c80064540186578850083259133d1dce8b600d2cbc360b0772cba838f336701118e08c625f0102fc7602cfc1191cc0baac71e39035530835f9803b290e3d19b94e4652f37f0c213a425a12aa3c5abc0cf507aea16a3280084491a0045c0125481cffc55ff2917f42867108ed21db430a1d953307f93be5a14d911e0841088f690491c47c0043e71106508432981121f7c00684e2d685d847e0033d410c45547a3d906513109800a21ac95f895304194455419c18021ad13829822ca822d37801051f89578418c01e305130618c7041ee96574efad0c64e55ef5e947ab9bc9509774cc4507cdee1c893e2705511240d2b8992807c247241053da2e15d310a323789fc11f3053c60e4a5e4ea4746a332fc39853c0d28e1fe340660a794370398e48ada4e4866f79829f249414f7963083292afc74a3128450a1cba07c35485d9481f6f4aee7edaba244307a169b7507ecb1473059ce1d5a41eea089280b72a1984501a42ba10f2829eeec9a912b24c622223c11992484286a27a9b24fa7fc24ffc420a436913476b46977441f562150cf7d2151704a13fadbc4fe535af08420a4212bdacc57cb12fdc798ceed7a22494c310892bbda9c92d2341a1095e855e89188854fbddd03495e16c72e11d3ef775dd0038bdc6d1045eeee9c66c4288b3c52901613afa335fcbdfc49c538233b36033e219c170419f124cc84e09434c28c394978bdcafb6fe76c4e48aab57d08a3a354046984264a014c954665b09fa94829e3151cc83a67d521a45053ca9885348486b0953364aa0dc55f033ca4aa4909f214c46b7a7cc3bdf5a15a3cc9c92a9712a19bdf6e56564ab2b50950e65efb042ee091bd95b8df0e1c18b7d988b0c94ac486d016bd095db0198cd6853d2ed7758414f3afe2fe21999b45c8df1240176b6f68c731b125312b0efca088d31008927c3de744412ad17df418e333bbecc941b6033c03208d0bcef1a52185b45c21f39026f634bdea6f1f3832e0c1a3587077c47d72092a9280292b32cb5ccbed665925c62349501495ed4c5196f88c3ac47e112a34833774690ac1e3486a0f7fb7e0cc920a90850cc4ffd9c132214f0a7cc089494330a79f0ed01ab40586615c9c18ed17484c67f2a023ae2ee276ad68454c95ed5e9d05c89067c2a3c6b02db2b0a7cc9092a913a4ab7b316308955f5a9b011ea4c5245ec08a10950923822566b122842006357fef2ca22332f2f90892ae49cf0818c31bc18de50851bd56505257b22a111e1d9d6186491b658b1b670d22e606a032228e8265800320cd836e620cd00305188830c8342b15d416c2c4ed98a8a91a4aac2243242b20022b8fc68fc1b11db256c3121468d3e4f5f26c531c0a8b2829728ab92d29f2acd94a82a2c9c5288217025931645389d39f13a4505495084fe038b3a118c489efb1a94a714a58d80422baa79ebd82aa41dce595599ab089c6a8058c4574b9323a520caa1cd5e94b6b035501591c004a4193ac9096828fa706a3af1d7aba0c98baad84cea545459354ed9db1460d256c4ac510e52a3851c7104864c0452d144a553458e33889c3221870f7d38e000254e189672ad6917c210a5e1702612a25836d011642b3e13b8530e50095f5607f304781306d9c326680efa5a7455856b634e3682beaec455d2f29f2178451c26b5e4a4d949781bd40445154435e1411337db14c000476c544c009576495b01932a5497c4a2cc52cf951504485b0b064190019100256c2d3933056c5ba46d2041500430a98072c2765a2e9ac6d01517746100231d9df52100c00954077d10bcd41748b9b3235d5df539395e5c8a469880a4dcc012a5b0013666197f65ac33663074e46d1872d046c69401366a0636e674f394110c648c40d4e246f886a219cac01a969511b984aea44a9896fa0c984a92bc95325dd0021ed2847292adb768611cbbeefa011a8a9a20892a11804cc546669312397acfc759cbe6575a192a112a01338f6d6eaa249cd698d172540565ad124c254e01059a60b0dd6d681bac0564c4554dd6ac99aabcb4ac064b5b27d1099447c33254438218f736fa5e844a8986bc4a880892a25866fb318f19e30b936c2463a7d9e50b7d326055e382b28d666cdfc339e867ff31f4e382b043975963112196) 12 0 _ _ (by decide +kernel)



theorem j2k45checked : Green19MirrorVerifier.impossible 45 (Green19MirrorVerifier.seedRed 2 45) (Green19MirrorVerifier.seedBlue 2 45) := toMirror j2k45


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k48 : Impossible (Green19FastPair.pair 48) (permitted 48) [2, 144, 174] 0x40000001000000040000001000000001000000000004401000000001004400040000001000000001000000404008010100000048005414042808411100002808043 :=
  replay_sound (decode := readAt 0x5eb33584d59b4a0c035dace7666b994255b6d123dab1e57986901bfe6bc94556b35ab22ab0358312b12c10a7846849e20aa835b257122a864b6322f135c95a2a81b3593b4bb960cec7b35b06cd591bfe6b4115156c11e1103666cc556055b026a112895a0551a210fa8483eb00a290b0a40c4e00428709fa0366b64761483c00530d01982efaec68a40a11a7b5a7d6342b61598b517a201019a500ac290226a6081136a41545169ec108b01923c07a5911a41a10a9f6125a2894d64a50aa108d21e2ca685968a11a427dbeb7352dc14a29a16798b450b368a154469062f182253410d803d6347eca257b14f347eca1560500694f9417f006155cd6b81bd0c943af89e6b558050ab13cd3d20142ac4f342477a19285eed169c99932c281dc0746a0d89892bb391256e6d8a1afdb6f96eb26ae4e45e75515b095c4acbcd6bcd6d811096630650cc7c0c1942c810fe407099c090d852f4f69ec021c8101575196a5c4040106585071dd0381a00cb103010f48462040db90e21c01606a018ddc8021e301029b2046b5c09f8cffd58160490c9390dfba5c1906b781887c882938e389c99a43033610421bec206464381b8420338b6f806b00b2293ffc021056db48421c388f28452cad24d2b4408524ee94d04ae84d1052858aaaa00d8dd912b84f04d38843a538107206508b2438a4d2d55cd3f6534813dc4f86417dc829a4091ef20a213290d2d24f7165d1b052428b510751270a8ed14e123c86131e17b17124008771d6c7b288e8d2200551270409beea4f5576641d6e11aa92b902708720591c21e6921491daa21245348029e11911e93dd8706b28860a8214c6ca434d19276e3173e5e870ec12b11a0a959108b450ea53520cca60006476e04403011f2d0851420554c210429c63557001d48526014e5b3092b1552654045919324ade10a789d90d29e6855ecc52c5fd8ca00aae80af6325101350344ac89a495a9340a3f804ed792a54011256107e45e9a775c08abcdc8d20d051bff630232454e8810ccac40ba50a241a6907a76ad49a2b09fb89ed9db368825612b505736985a682a374ad36ad02560971664526304a42f2b5a64456011412bfaa5acb9c6bcb8f17aae6aaae6c01284b24086eb5642d8bb7c3a15ce90460223803c86c4112152d455edb08ac8d42b60592149b198b3b6efd992bb764ae28142204d0602b4123c286b34bbe119ff41800ee4308ec899426c5ea964aca53a57ceeac0ad725716c320653ddb89d65181912018d552700c58bd4e8dfec22e623c210d581072b3bc0cdcdbfbd13d050a14f11836b50f3e18c0cddb40a083bc3281ead7b3cbb020d41aac080ce2de22042041a0944ce5e0915810dd7130302dcd2e5e60505a561417a20a41a7bdd20a2644f279713933e8818192870e5471a7919e906602bbd106675e186210d5880e1da7864325065917bbd69e52613476b0f34458f67e4420ec0d9f0de1847866ace4555788b0619a7b6320f5880cd29379a3b6c66b79a336f1b399495f2366db204690b66210808458234f0b2a123c869552041c3d938d88025773b5a86fb6049584a14ca12c198c6402f86310814f7769466c4818679b19978192b83318433421404ade08841a6901859686690164251a081025611b325703423da4afa43a5ab40521a5666be2ede9313932c2dbc65efbdb20418a198108a6886866880658204a11a6b5b1b02cb431023631170e76b63084ea476ec41623b6746456f19b5b620c8b671203eec51204406e85e433871c82895bda2a721408ed1daabe4823c95a008c512345810295581e20468008acec8c033411906210b106b5ad00cd383c8310858768c0212e8c02108a161da76b101625a7064608cfe10cee8330011256f39a30b2d68ce8c2057bc10d652a0cb13b0050477585657b7b3d810d8eb426c8c50883617a3040892b7959256316380d204404067907d763eb876c02c40661270a22e184dff264677455e136201423e9c95bc4af8081ae312b2560892b1890f3ef0064228a006243840032114ee80b094367a0ae3a79f0142045e21610c4ade08958c58be9d208190081095548200fd0e51ff9285231deb9afa70db9090c304f2ddd00828e582a008208aa22ec28eb8008ca7c0296460ace0c9f7ce5aaae68c90c5342094fa760429832402f7b9b92a022301872924bd5f67728830bd92a45109083250d2f483a017b128020242210ee80210f35b4be9d801a10052151875a786121220a975868bd2a9d031dd961d022604201980512b2575692b288107518852456a4409a12b257a0daa53412444e2acd2c942606087b0902b62a4bab012400c8d240c9562aead0c2934914020210000538e3e9c80246b4617862574f7902325e206440a519a6551120000a7d3be9dd18d0aff44200a519a6b46857fa2112b2065de13c06730866b01969cb106409053818eb5b0af09dd5640b64958436037d3b8ac92b467288c7cbd528c88a0d2d328903104205557dc155011be4af02bdb6374320d382c8a20092b1062cfb41f03f719145157464ad199f2c0bcaf22a7eccb6046c74a52620a308ca094988334c38314fe9088b0288a22acd13a281f0c958459f40402cfa0203034492b7b452d3bda2a9dc95c9a28580c99b9804a30352d75f03209590d6c05d7c0d81996adff0c95ab25f725600d3292b0062d3bc4cdc689dbd52cac060cc59799192b7b45605059506b45c9481c3e62d202ce4b9290387cc5a89bdeff25167252082106af7e76cca28c428a06bf888db63192234288d46f4320d6eb1468d236d8dd0c8342476a65885120b13b459064a68474659f79a164b8e2303b6de256288cc0b25332d0b212ca810303234d8145811d62888d0d46b3bd0a722308884d109c9924ada4004b2) 12 0 _ _ (by decide +kernel)



theorem j2k48checked : Green19MirrorVerifier.impossible 48 (Green19MirrorVerifier.seedRed 2 48) (Green19MirrorVerifier.seedBlue 2 48) := toMirror j2k48


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k49c1 : Impossible (Green19FastPair.pair 49) (permitted 49) [15, 2, 147, 174] 0x40000008000001000000200000000002000000008004480200000200910008100000020000000001200000604000081800001220015014a900404222001100a0863 :=
  replay_sound (decode := readAt 0xa03a54c38d1d960679cdd26b3a0339bb9318733ddc9f483b75eeb276b2cca2115b6744ae1755ba4e3eb3a21283c599542a385b9011442c10813800942695410f72b2945ee10bb2067eb1ab90833dcf8558e92b1dc096305d9036f64f9c12ade868269c855c524e4e31f6927e384e8812dcb6b300931b951671026f3a5951638f393afb964c19731034c7e329032b6b744869b812a5ca40cc4967df004e146b2cea76fc7c1461e7df2125b3a460a67c22401718f84b196894330c7d70e509c06a87d7d55412dd027980bf18f943b74e99d0a75170e2890a56c317f8c7da236594e396110e21220e056254552166b2f32254b5d155bf9c8822e5068722f903786a2ce53565842e89828f6525d111e96948100de297153a838f17f9892f810e6bf8a5c96f33fef52833c6be59ebe7456808c73dd0928d7b59d65919ee9e2ce8504271d1b06b1f8b38e3f31ba2b0fd8701f027ac48c4d962beaf716e65842cc210aa05db12fae0320c96f20ccd49f5d96290c6724b09f5d158a5d54962e729c617fca5a9645af696ce1054111d193731ba2129ae88b3135cf36409e6c808a21609c08448d529afe0ed0a7f99fb19df6f7cf1d78ebd4feb173875e2d714b9f7d05bedef9f08ac2970c3c921246a84b02dcca146a49ec4061f67022842700128d5104451c8d5a1305965b945628d5121485745e384063982086013fe167bfce8e62dc9800e6204ba2b1f153da2a3afcf590339259f7c0110c20431fd697f52163075ee8bc408b18d4fab299a22a339d14b44d6079c2042e8b94067ce20513871fb002608159221006a850a5b59368a85033e9d2d48212a059e9a945a2ccc25bd92e89000b860cc067d038f733a4d45717487858e720c217720d27afd0d06327656c34188374809d9756b688259a54618caa0c8f6b2de123915628c09da626d39bdde4bae467683a0aa1a1319c1171b4e103bb0fcf0836827a1111ed10b193b589da4f5c31e67a942507473906238116b4ad2a0c51229c69e865411c794b0f8f32339c9c392b865620da4179ccdffc51c484fe269b70a5039eaa5070d2ea8721cb872cbf0396c4a18c5e583979cc8686921c4694ce381500ad0d055dc6e7f0cd3331fa99e084de5aa9af0cfcaf2210246fb8d48cfe41c22b5c3a161021a1acd77de6bbeda148525c6b8d71f8b8fc5045f64d7856b1f8e60645381570cdc520e99d1b0eedfb3556f812938b02a3eec3356838a0e5d9684e867f1eca0e5a716706958dbd43023041d67cc2304a5712c22c2194ae229aab43905b9c508f4c42516e398e9cc8b6197727572758b6549a6894a1022e45b524a7e7908cfcdcf3085f52fe5ca1468a5865e8c5f4e5a126a561c43cce4e14ea9025ce3e72738fa8550e52330a2111cea457353883af18fc4ae88c7c839b9bdd2d9dae170bfaf7ff9fe471e03709fb47275f5e8e6a85429b16d620b6f40abe2db52b072be9c7e828e137badd1208484dfb48490864c108214f9829eb2c24832e13840c7e609e17046881043235395d120421213447284a755c4296ba340a5c4692728694231f8891a2b7d728943a2097a046cf8461042ba310c4240442510ba212a36e7909516ed89d68f55768624971b5410113fd220272f4ed0a4b0ee570791318405411434435411ab4c55a4f3d2a78f3d32a44081100eb8e89f5e658459c10808b6e26f4a2d88416dc211c246118fde12839d1387ce26c8ad716d21d691c210dd2326bf1677db83a96ab6db92dd4153af9f659021443710a50b6e50876d41e7ad4488ae37f183f536b7addc96e30718f8abdc6fb2c60ebe7507b97c42d79eb51a49853a3af9cf67bec2268436d2a1c9e0e9afc28a62e40de2d6c8ac566310c705e7e266388810cb963974761ccbb3df6120b511d1d8447442c76e888411fd28f71a88434156b23fc7b59c48d4f6572d44746e598b8d5ced5636d2a0519c11f10a716708d12dc1d9d548be188134b05b0d1ae88cb109d10fa2e896a211e8ba221096d116bfa9c823ac5188930b49a6ea6c219cabfbd4da3578db38410c8f6b3811f1023e268abdcaf4ef54b8abc8509d11084a7d092a1a6e908211837f3b742335597d4cc7fd1870e9d25873cf5084c965e23a20c854423fda533840819754613845e24232e89c14e7dd16a39c42e33b5210a037a5b40cfce3e10b846d3ad004fa0ed90af3aacb604c6a4e5a05392721571c6e6629292dd51672cde2210239788855060421cb74f05d19d1825e244b7dd13b4852041039728680) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k49c2 : Impossible (Green19FastPair.pair 49) (permitted 49) [30, 2, 147, 174] 0x4000000800000100000020000000000200004000000448000104000091000010100002004000000820000040400008080010104205505c01110442220040401cc43 :=
  replay_sound (decode := readAt 0x108b84049931256709cb248c407326959e564eba6aad09f7c59267058e2c13b2026286e05247ac10f22e5896833c8c0bb0d6995a63684c26e103368b853851560103847e3137fe3137ace8e4b3c9a48d9648c68e505a6c3247e30a1da1743b7adbe05d1d90885b233552348d5f702e562aae2d02bb200440a1b9956b007440720e476198b92cd322e8b8ec9ade6502682c1d6e3902139a44440284de564e8e51e91ba16a06562c63430aca1505c9a193fc271a18b2b3462d0a453a058d3a2e396722b2e38080a0b15be43841446d8beec280877d0041535820d89202c8d9e566cb5087184b58518072248c7b42acd1c9cb570671a1378270671ac50ab916204840186819145069dac811c1634370c1437618ab1053ab625be64b68e58d4542ac7d2db4369b950ec54e7df83f184414d006ef015a4b5cb231932f46cb0a59cd3224407f938ed7b0a1c9ab00524020163a03615fab9a10ded996448f78829012c5d9cac68b110be3b6bf5106c2a3c858c1034c0b56181d59b009a42c6c1d6c79c2888f17ca504f15f2c9069a62cda089fde8b560b2987c8dab616332c02d34cbd8501e29b9f015059c4fc3745e5812e140e58f4992e6496e502b80ce0570a986a8d91c8090a8e84f92093288878a317882053172b1b5eb14e0eae14b9fb5791b5573ee64ec8064c5a9ff020599fd0338413708858c5284181c2a059887f6852b2e241180829c5652d58ac819f12fef23e2562c5b9c852c5df039191c2850edaf314820258a922b041326052e605c841c8d93279d0dfc0b00f202c617278a202fe100daf580c985b2052b8d2c4a72010655eb6402c532bf2a1bb171b8027fcc9a972555c2b894370483af280c5b0828c4e5ef58ac984e20ba201561ebb0e8504411836e0f67f813c0eeb046ccc53995ab58c0f0edcc802b287601132bd0ec08765474363ff8a9501b9bd2e7016289eea4e6572c50e) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k49c3 : Impossible (Green19FastPair.pair 49) (permitted 49) [60, 2, 147, 174] 0x400000080000010000002000000010020000000000444800000000009510001080000200400000002000014060040808000056000150140108107622040e8108043 :=
  replay_sound (decode := readAt 0x172472c81ab01183919927019720b02ef415682ef480458d4828b012000a724c88ec35542555a56692aa8df024d10648108090815184bd7f4219f9934032f0772afe002a4254222e499399787698f65604e3995926f10511104cbf79d33883171b5bd3180cec09c000403124441999400a12369558d51120c3242ed49eedb796fb2af2b69c238850c1c3ab2139022381c9d5c802f448720b0c31ab1dae118d59006fd3ae91814c19d66aac29ccfd21d667a8441888d0e00e8bc6712ca9ea0005a90e00bade324ca32613913031e6720b1fda56e5162b516cc3a2dd1118404951fcce6ac326c10460596c70c4f5233fd8c343a302ba204c0cc1a9192b5f37b882349c03ba125310a0790d559649001531a3280163e418e006504006392644000cafbdaa5345b4865fca439028d4d4222649140411ebc51a805fad281102050048a21291fa70c573871dd178810881d611888c001090141924014013f940200426f5fa635b78c445cc90) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k49c4 : Impossible (Green19FastPair.pair 49) (permitted 49) [75, 2, 147, 174] 0x40000008000001000000200008000002000000200004480001000000b1000030000002000020800028000042400019080000100803501409080542220104380a04b :=
  replay_sound (decode := readAt 0x10f7bd2e8bd2ad7b45ea16613a932a841f58128022e8ba281b35bba403a2d30ac2cd312c8354061da616831f580c29060ed546fd08596151c04149b1008a3b7d95902a25a8537ad0722d35640c284120ab41625b63cb6705b919e0fe56cfec94a0105298b46a0b782c557071221586c0b2b5e056b99c4c1c4ac6313043243cad779018853a31bfad62c0d20f242e3aae215d85497d02021d55e3a6b613aab80c41155d404185485c04607f516e82911cf3e0a832e408583082a5e94077a6aa4534a6ca48f8442b72b3454f9c6a2e243bffb2042e160119d5594a75da64d4fe63562b63aeae8aab32461a00a08597a11731051002240182a76923f9af35972b672f68680a06178aa13de6682a009852cc6285fc0101a432) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k49c5 : Impossible (Green19FastPair.pair 49) (permitted 49) [90, 2, 147, 174] 0x40000008000001000000240000000002001000000044480008000000910000140040020002000001200104404000080801801000015414018001422740240008143 :=
  replay_sound (decode := readAt 0x882d0c4172c36793a2db7fc703a212cbafe3b0410e602b20b70bf45b82ae400a7a0151842c80557913b298ee48e5ffbd6ac885de4012ef05fba313804bbc03882addb80ab85d59d808c0088eb6162e04fbfcb57515b8140bfc35bfa52ce5cb20a6d0d14ed047e3a1b85fdedef470acfc741c1162baacd053824986a0430e45247c033600525b3320c0072b15533a580a0c6e5814fad2c4a6162c2c0c298051401b659dc41880306a1f0056c9a10625b001db228672e4c284c2c1a061d6de5e8560510e1e000cff05800c391546463f2a0cac30ad296c9a3661876a7f8e3d09a166ddac525a45bb105c882395856160080a142b48733993b2ace21952d54b0a176559e690118b82083896672df2ac01e2064652ade5b410328dbb52b01644d14b4c81740855479b2e042b3125a1b9040390daa1c033245fb5314082b52e4ab9bbca2e2fa6cf837dcea14da9b006560c65e1d8e88000530206548446e26b4d6aad40a642fa046200fb6142cd966de00c7f581b16800556605360b80bead61542635ed31af70650ad008e47df295855ac832687055a20dd2464601a52da95ac9215c8ad7455d173268763a260faa08fced1648c92d586432cc948a3408441b0e0a43167f4290c216a1d1c80b0c6b25889746cda5d1032280920c8b7616ab4d4cc4097dfbca039c0202de62448014cbd314ae94a82ea8f10e8ce2664eeafa1ab8a6f20a3257d0968293b4eefd93432e0107439d4ce4004e804157e944039f01744a33723851005894bea0881238ed1596c0264d5d555d34cfee26b3227031b72158dade20c9243ac044e6869ae4ac487202e7649b5cc8336079753209240a019556e01000b073d41879f5c8336382bf54dd875a46e14d4a8504e10050a15f8c8e24a55f4a6844f3e94a5108880b004ec85a654c2b408df39eb24e3f5d530faeb3735d793b065620a20a934a69c237bd44844f7745a717fea2dfc07ee884e8d13488934d7b0cc8e628e8aab721d744a20a688a00c90) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k49c6 : Impossible (Green19FastPair.pair 49) (permitted 49) [105, 2, 147, 174] 0x4000000800000100020020000000000a001000000204480000008000910000100080028000000110a002004040200808000410020350540380094222018502080c3 :=
  replay_sound (decode := readAt 0x288b882c0834dc9ad28cb61ac0504043016a1a68071a0059b4e4964165993905830da20ab430befdcc80c8c5a2d172c3acc9c6a4295c80a5746c90761f305461055c0015045758003160845c744054630b961cb5aec315cb207267e014b044a5822770b355cb159c0b00226ab84485d7b27db9a29004167bb593d5807468c8a204a0d0f60dbdaca80153f95cb78f8158459c689ff02535cb61082c8de82b8cad8234250c2a71f213e5f940b3e500c5896505352b2635ec222d5a17d800806594b35384e65256b7235ee8a5202282c0801181c24726140a1c366651258fad3ded64b46200103854cb00ab2e1f6000a992e50fad3ded64b38500c29803947a25599013391d6bf92df2d007ca03a2d40fae05afd9018ae00535342c3da929a980ab02feb5f367cac11296c69555af803f2367d80359009ef73229a99730055120ffcc90007082bb572010a530d3075ab482947d10a68a01a5c640802d7290b223010d00243b7466ed480671078739d72a4201420b454a569d158401cc90) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k49c7 : Impossible (Green19FastPair.pair 49) (permitted 49) [135, 2, 147, 174] 0x40000008008001000001200200200202000000000004480000080000910000110000020020020200200000404008080a80809000215154018001422282040008043 :=
  replay_sound (decode := readAt 0xcd7c26dbfe300b5e551f8f91907952b836045bc0bab990f5d919805975f950ded0c2135f8d20241b8b4120e82acef735b5b0d699ab00177d163848e0580bace184d56817f43efc9ff068c3dccbbd177ad9e890767fb5d411046756860405c963088c396b43bacd5707ae53420d1fec4ff90320cb906490ac7d219f98b06883f0d0d48312714452d438b4b7da8a81c3c4e01648ae73164be982ff209e33cbc66282326026796e45c982886698ca28788b952137d0cf708c615b9f8cf7f1c09ecb2b120a0280389d8c3d098048e87391fc6a0f0962f6b8e1097a1281e0503d8e58ac81058037014af9142041d35e23c83be14dcf85aa0071a5a75e89bee5237d0b6402d341404140a0a1cbe453420b4564b26df9d927ecf95231e00cc8cb2c58e315ce14dc1a6bb1aa01101a0cbb87100505af0b2b1603258848c93ef81650508e8fe3a24171d17460485c14beb35f3c90309f21a7a42e0eff20445df00cfe259011481181c8972215b5f3b7e4529f30fcd62efa361cfa47f3266b82488033231384ad70963f4fbead709ca3a98a9c80a5cef0738c5949b8d37a00d553596352a937067e02c0181876e67bf216a2b3ede727b925c259b9cb9c0480a3b98d298051259a69540b3291959aa282ac7762db09ddd80883e52ac6bf80b1556d0548d295e654b69ad45238dbe91c4652ba0ab17d90c99c6c2701c2c5c83e594475b62e1834fa94d548e5701180a5a5603391723800899b616ae8a99ca8440a00c729185702b10b58aa139eb3e0662177e648c3c88148489d5c3ba2010519a90020c8460022d741425f762aea704e8cfa00324490c80089aa01890466e9a0187242955dddd4d721bdc2981335a8b802c7dc7e2af08f80a574db989ad430117102edcc7ae94a9f272b340196af028306921fbf5a7014af9ab4a1916dc70ca1c905d120a3009320b748ff97e7f1241057e3426af7fe4012602c9237804033177a0b06a130042827ff28dfc23f30f08f845dc1088220f62a5b1b7846480b2566f83ef885045ef5a60e88550397313900047c0093de5393dc2f48a37f85888819284bafcedc5aed8c59b76daff3421d5ccc520e718cece3fe41180abb489948674281afc6529930683328b181b5e0bf564fbe6071cc5803809c68ac0408f2c229a23416e2a44a29a70fd502a2691c97a426da7e99421b3142d86b29e11c7c7fcb411be1da4e8ac619409daac84c23e117700c90) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k49 : Impossible (Green19FastPair.pair 49) (permitted 49) [2, 147, 174] 0x40000008000001000000200000000002000000000004480000000000910000100000020000000000200000404000080800001000015014010000422200000000043 :=
  branch 15 j2k49c1 (branch 30 j2k49c2 (branch 60 j2k49c3 (branch 75 j2k49c4 (branch 90 j2k49c5 (branch 105 j2k49c6 (branch 135 j2k49c7 (leaf 39 15 (by decide) (by rfl))))))))



theorem j2k49checked : Green19MirrorVerifier.impossible 49 (Green19MirrorVerifier.seedRed 2 49) (Green19MirrorVerifier.seedBlue 2 49) := toMirror j2k49


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k50 : Impossible (Green19FastPair.pair 50) (permitted 50) [2, 150, 174] 0x40000040000040000040000000000004000000000004400000000004400000400000400000000000040000404040404000040010054014014004444400005001043 :=
  replay_sound (decode := readAt 0x90a8eeed79a02390472c84851a6794240a6268aa2af69ad0ca0bf334671a3c60372328412050487520490d10dcb3fe72f238f0cad64c4deb115ac666f26bb7fc226b8aa66f763a122f155ec9cc9a3e48f6666e4b4f21a99268ae04a6b258a396131a800814209420a1a8e3220a19353191cc421773a64ef0c627363c40b7f01784cf02f20e1d3c3a73c0099327b0c41e500e1079590a8ca62082c555a78cc1966131906087946b1e68680b35331a09cd06ee29062c9ce6c617738867569e42d3de8f569e909065827f4085a7ad1e6eec2011c635b7a55bcd570bbfcf2096f5a7bcc10f04dc6f95adbc75ff8c153e783160840ccb05a8603af3eb104b32c4051b46604a44d53b47f2da353632c97661d5e65fd4e9f643761b5c3a42d69ec04710b5a7cbb0067138cc92316d5863a3704ee4d77979f9c987ee5194d64b09dde69a237d51ce417396b22389288c8c2b3d828f8b4e6d4dc1cf728ac09a1c3b1f42c8e1672166e29000cf48ff779e01fee364c7f21b5386674599c41c309b9106cd0b329fb97675864ce2c11e0363a6963f2052144ee5491c852bb9c42acd23be1feeadf5a7990c8482d9c94d5db189d62c58c4ceeee85b08303638b40201cd58c228) 11 0 _ _ (by decide +kernel)



theorem j2k50checked : Green19MirrorVerifier.impossible 50 (Green19MirrorVerifier.seedRed 2 50) (Green19MirrorVerifier.seedBlue 2 50) := toMirror j2k50


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k51c1 : Impossible (Green19FastPair.pair 51) (permitted 51) [11, 2, 153, 174] 0x40000200001000008000000000000008000000000a044020000201102800010000080000000000000180004840021200018000201500944038004888002a11080c3 :=
  replay_sound (decode := readAt 0x80fd9170a0e03f283b22138b500a8ce18a864aad0a1af908561ff35654714610d7d709213459a654100c3a0139a2802864d22dca080ee81541012c6098d5c65a85e4532b1b31005f2142a32d57785c0e6208c9019e598ae0c6288cac88f83862a0b34342d430f6d612101444590c8c485031a746e373e46e7f1a652bf098813349cc64c49a195197ba297aa8c613161105a0c40012b4c2a871c31a01f8cd3841863486490a0d3a3700d08a2b63e84815b35442906b808acd5a0a15b028885c46a6b5b3746cae4e36a0e06abac881ae15bc2bdb84a72b7587064e624241212825bd8aa8c20d5690896f125b8abdb37d51c3b9921245ac5a9b0c4f876828482a1db580206880694d2a25d22eacf680dc0270ac02144271c6a8690c98696628628698916086f85a3f20484d5584451065c906c2d466a0490b22d45db634629553e32aae4c2321c6293399848dfe31f1cbd41686b4568ad1b009aa181db99262d0dad62a1169cc9d1d8a53a3710724a58bda01528d5486356618641858a10c9e) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k51c2 : Impossible (Green19FastPair.pair 51) (permitted 51) [22, 2, 153, 174] 0x40000200001000008000000000000008000000400204400014000110200101000008000000004000028000404002020001410002154814111040488c40004041cc3 :=
  replay_sound (decode := readAt 0x140c6906b51309db5908518d21908c0440e440115468313ec3a41c47c7606306432197fe13c9ec824388664d356188022d21959918d3056b52c1c66422c689492da41c41c96b2690712776dcd6bc7640b5df9e4142624b1851a4b1851bc4c79e19049764942818dac6496411dcdee92c640cc8c4b238c41f88e6de31a22228470e33560e328a1497b4e6b8534d586110a9c9ac2a634daf13a8f89d465702907246e3b31aa590e24648cc71ac81195bb0f9f30a1c4d914a1c09161fb41656c6b0fd916c99b1b356e503ffb72eaa0e2163aa4145aa0429ea9eec99950b0e8e48986210595b0f5c0904862575bf915d6fe7a8487127ab856cadf127a9ce1162456dc974110ac993d8d9a95bfd789b082a629c5c764a3288128) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k51c3 : Impossible (Green19FastPair.pair 51) (permitted 51) [33, 2, 153, 174] 0x4000020000100000800000000000000800020000020440800000811020000120000800100000800000800040400202000900020115821c001311488842020408a43 :=
  replay_sound (decode := readAt 0x34301a98a43732504452282326409112863b6ee94838330b3888d2a152a63864e5430c22210c810dd218c94987183881029075b0b2e31f4fcf52c8c24aea060cb1aa53b692b262a5ad6cc732a18688ae107637ace3035dab0b3a94e484711de95948cca863808e61229261d97039f22bae0eb1041d6c2d950c61a32d3a24c924ecb80cb83ad85638332a3919c4fee17066d97784ae8b72bdd59791dd863790dd67182249d8843c2183ad85b240612829152e8cc24159c24184d24d699270463556f08a7278053cb213532d4300c9c634c2c924b4e3f0108de41a06ece6e53d7953d6e461865025b916446e0484b0907826d6320624b4e3849da1144e084be320631bd872c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k51c4 : Impossible (Green19FastPair.pair 51) (permitted 51) [44, 2, 153, 174] 0x40000200001000008000000000000008100000000204400000000110200001000408002000000000008000404002024081000002150054001020489812200e00843 :=
  replay_sound (decode := readAt 0x455a08a1a37fe480ab408d30925be4c00a46690b08d50b007c1d085cd044d66266e7c3242133014bd41612868e541a99669c4b27aa56971b5609f0c20047fe00b4257f00520ac90a6b8c44890e60ac16f1166a5939270b5c961c06b882b1b006c149c0d5238430401c0f900624db86a95016fa1a59a4105877420a6ac3b684436124204e04250c05e2a4b52a24b2731b11c6b2555870477b84e65425318a20b9608b21b2f7d9b6fb985420a79f5c6acd2106141808472c59eb124150562c172c197899ac0652b365c4e0862c59310c6d05d9324158309c400eef2d89811e731b63731c94ab4080929ac31419082af5c636b67613f9245fa72ba56ceb0e9860678a366388098d106584a171a0e31b3266118dca22175598d5860c3cd3a8ffc471622b83a12e221e0be19e21233633c2382d084324209bc2108728557a54202323fe075232f8d464e24de840cf1a3242213675e084c850e15bac4543010c208c6c7fe22df24350250b08121342c1105a6de4b285904185b18128366c043123112d0a8c14607bbd211c92e650845969c685a8f96110c8c) 9 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k51c5 : Impossible (Green19FastPair.pair 51) (permitted 51) [66, 2, 153, 174] 0x400002000010000080000000000400080000010002044000000001502002410000080010000000000480084050020200054010001500142014044c8941700600843 :=
  replay_sound (decode := readAt 0xd9c8da2112252b250c851ad59c8965c290a564a190a35ab1676cedb3a2875668d699d244a5668d698de0bf244a56545e23cd1db6183e422455939b8cd02fcf91ab1d1a334c6f246d1162e671e6b91b1e69a5f223722c6e4a9698b39964664a96b59298c8d8439323a82d90ee1dd824c15815882015962ba967476c444a4751d29052075ccc35b29bd39a5853f70969d83575a6504c2d8b25118a1189867e609084850de48c8061d057569982820305fd0576c58cfc629092511b4ac247755d6dba002a0c8908222523a4448e9198a0704823a6ef415d09091dd576c581be441047405415d23bb87c225b8432bae1f287cd00761ca94241c9309190657b614a40c8216152898f352ee62c6b43874062b761860ebdbd3ee5ed6dede56d072582b6da7e44f909c920ad8c83cd2d60842d0984841399031bc8ad8706af0521d282cb20fa80fa21d2183ebd2249d0b00111d5b45e9eecd1539810e9052d564c9a95315613038860c1663a66627237222cf2360c81952d4a10d6ad2d454432cbb6c894320d0ed53e32aae4b37c210c7989886f26405431a05ace998d303189351a26820cf7938e846c98a297bb419318728) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k51c6 : Impossible (Green19FastPair.pair 51) (permitted 51) [77, 2, 153, 174] 0x4000020000100000800000002000000800080000020440001000019020000108000800000a000002008000c040031200010000801d0014203050488904202502843 :=
  replay_sound (decode := readAt 0x74d911c8812d658ca28f61356315fc016b6424f4c65a63dbd31a8ce948c4fc8812cd6b6258c4f4055b24b0395a4a7eb484b48aa834903a28c217942d96908016bf1888005849a41c0d461e745da250067186391848616a10a0554091d084e39113c6fee8d65a724a8627877d8556e5956fba347586b6636fc8d51937eb30858b28842c4671a3ac31aa564844808528ba74810afec571be42ca0c075000508650199214634802834e3a340ace88d0e59daa16632320a3ce8bb5558c248ca86684165650a3b91911317a020e329ccad98dae5832d65eb02a50c2699ae0852c288510d66c8112a051fdf89492ca53821542191932cd0e86b2cac126f2c44770b212caf5c6b2af640b2765c06511b335077e0749d943c2107b8422f3ab9c10ffc45e51fe051fc51f3beea63d70a259782a550b02b52fc0ab49ad6a015b1aa01560ec76461c91416e84dc59c9141f7226d1ebd5d5ad9951dc19faaa7494d04a534b3a32c5d5e889427f58196b24185984968a5d6816f52c03712dc862965a86b3c476d969ca1380ab4232a3684220158456177b40c8329032c033005550056a1a0668735cda180a438196126955b422a70a71483a3a18a4735c95855ca8686fe8cc5568a20853555594d6563a38660c9936ad84fd0ba4155ea453633257dc77ca086d71c1ae984714eea15ecc5165e6928419a1983464adcd2520a3480b7f21d95b3f7a22e6ca1a46961228ad9fbd116b442b6d68dae048039e9da4643cb4e817e39183892409c083049c653ae588e086229d19430fea8433ca10a32338414ce3e4774904ee0921df7f1a9443cb03bd3bb6e9d20611c1988ef347b49c796c309d78f7367a50f5079c32d04eb99290d8ce1223f8901cd3ae049c3a9c048df8a054c194383d765de1c2153b23e0ca9719057623146d113ae0cbba80410da9d78660cb1148349488a0c2491427f2b6e2120c3db94a5a565a47c7906048720c9c4053cdf168480a918900708449e5a49d77241a5c064adb8347086d147eeb056dcaf47d20461c2826b6d9bbbd3631a511b2d5b0b15420c2450d424b37c23a32d6a072c964d4363b150b265a8081528210a0bfaa33860821054a5a34ecac611696e451a3bf043a52b79614c43784b84108ce4dcec41479c42a121a6a021a2507908410d01fffa2e750c9e) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k51c7 : Impossible (Green19FastPair.pair 51) (permitted 51) [99, 2, 153, 174] 0x4000020000100000800800000000020800000100020c4000000001102000010000082000000000083180004040020280010400001d0814029040488b0020940084b :=
  replay_sound (decode := readAt 0x3c8d5d2c5c8e814d1c208420bd49d9c8d5d39022b841e4417a93b271b19eace04322b2667cc6ac6a6c069d8590b0a1971c6a349aac936f967b57ec7a26ac9388d464104eb49635259eeaf9f0404df649c129c640b15986355994892c92549a0f3c434116332b4158158f1622176162b6b5060987182542250c70450870cd4942ff088e9e086915598465924340ff304cd31a910a0279440462ea468ad67adcc63067072b718809f3e334968c60c342bda21600afb31a196551661c3da20c1a2cf4c29a90863066b3dba6b26a215bb3c28881080bea88633a7df854399804fc7776ff9d989988864580d85d21a6a215bb3c98cc7e568a3bc62144ce77f19fde1215b37e084d0f14adf1d8892cc180d102f3600515124c1122cf527af1fb6199d133d8865145211e4779eb64bab13ea27c21c118270c6669ea2e26738e9a92109c2012008892d09f68d49694b2e60843f18210e7a11f3f3bdfe48e0a231ffce5708621359b24e49620db90042179210c21c045616771d318b14e91039644262188a9961c37d5810bfb02634a8abbfe4b0e494ff4ef8b384fef80665f924604c4b489948904cb129a7195b310396c32c9042f0ecc9fbd228203e4b0ad8818c719122f034b5e915753a42883520e5b735d7e290118c15b3107aa5d558190adb12c18358e2ba52cd4daaac718a70e6d552a1ac17bd696a054f3c843de8d808c950c3abeb58cd50424c48118907302fcd401af9fda6484d9b584b6c5e8481f31511f401ad612d43428c24bcd09a44565e92aa63024c90932daaa43171f50cea2e230615ad4309032c3022ce2c09a0b418b2e090c12ea304d67a41020a5c01527918df42a40495d3a0bd00582215a44191c8c3b4c854d43062ac5c11e0423555532462649a432) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k51 : Impossible (Green19FastPair.pair 51) (permitted 51) [2, 153, 174] 0x40000200001000008000000000000008000000000204400000000110200001000008000000000000008000404002020001000000150014001000488800000000043 :=
  branch 11 j2k51c1 (branch 22 j2k51c2 (branch 33 j2k51c3 (branch 44 j2k51c4 (branch 66 j2k51c5 (branch 77 j2k51c6 (branch 99 j2k51c7 (leaf 75 11 (by decide) (by rfl))))))))



theorem j2k51checked : Green19MirrorVerifier.impossible 51 (Green19MirrorVerifier.seedRed 2 51) (Green19MirrorVerifier.seedBlue 2 51) := toMirror j2k51


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k52 : Impossible (Green19FastPair.pair 52) (permitted 52) [2, 156, 174] 0x400010000400010000000000000000100000000100044000000044001000040001000000000000000010004042101000400000205400140a040251100000a000243 :=
  replay_sound (decode := readAt 0x16752026826386d900fd603c386ae10a6c3d7b604f778cc677480119d39298049b5c07306779b8920e13ed90cea530094c71040020867761c18b0e276a033a90134c01c908008d6b103894c458677684984008004a09da04699d4847bd958cee43c80bce20b0891943a301958038768451601a480131949e32820c31face3cd08ffb100c8ef0062d4206775846ac53139212234848ca09d9164531a996300d3284009e04f11a58079600875f99dd610c00e2254886759b38448b0ef0801030049e3b6e48204226509138f5278c21a79c00c399d992380204a2c586b0068c20c1935ce22f1d86ce51594810624a2d211cc5a48c821668c5fd4cee01c23c708d10a4c7a419b3c321aa3c60928c421a21a33bc22d19a04f2045bd1b9595812309b880913711038f524423e89245639a46d4f8922c3c2af1ebe20048207b08b1f51e20c68859a317feb59a4d7393db4410a3c6003ee9686a0c6a67161788944439e6a869ccecca8d28942b3da90e4ee8e48c16fb4a49a634a31944c73d28c4696a46f2b274cb34719349331a994388384a0f921659485a8308106a0478e108396a1aa46cea44571818e0e9c3504103504106335b50b1144a358871a33b88b352a10b0833cb38a0c93cf10250732306390b2ce50601f0d0484226126490484421998e52044a1971e1bf9d848e118b4e396048e572629724c5d8082c71bdb92647394081c193d72cf06f1913382e1b290021c40008b9618b161c421a2162161149fd2032066f8550204a0c2c542002c3d23c37c41aab9c02c3873004021248399a426a050b002250ccd0ccc938d0838cc2e3809f7bc628c0215ae7013ef1c19e91bc6c10331a67711a376355318b13880104900d65cc9ae71178daa2118b611592af40e3246b1d017946b10e4ad16d047826775a65a8734884471b9b78c671a981133b90400c4c41095230d4e61c1aa9822677226436b7060047b2) 11 0 _ _ (by decide +kernel)



theorem j2k52checked : Green19MirrorVerifier.impossible 52 (Green19MirrorVerifier.seedRed 2 52) (Green19MirrorVerifier.seedBlue 2 52) := toMirror j2k52


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k54 : Impossible (Green19FastPair.pair 54) (permitted 54) [2, 162, 174] 0x40040040040000000000000000000040000040000004400004400000040040040000000000000000000040405404040000000045400014500041444000014000043 :=
  replay_sound (decode := readAt 0x14062b214d745b7240aa8349ae4353f004010643538a05043908450c177817bc30a043595abed5e99470c32d2eef1dac837361e9055996d888f0a06b52df6a6edcdb2bb4c820a386ae670c15708090f74591b494ae8caeec2176a532b3a50528090a057484041ea36c4af55b10acb1b140a209d167855f2d48561825f816f6ad78012edee4d40820a031db25587abad8aea520a9c04bd650b01b953780dc85a2c60c73ec4a00e3ad2942d297a58b5a72d9018dc90dc987ff64615ca089ffc2aef5b267aadc90006a123a4181ab623013a2c09031db6431cfa0055c013e581c75b979b920800ed163b728a9caf0c3ff0240189745b72009180cc4040e38c40e01f16579080b0606616482c83dc0ac2072836fe0bb6133e46342c3d4f680ba4c8d5ec04bd84c9c1131dbdb7b533504bc0c584cbea73fb7d53db012024c80def482842cf8b87655db09aff084c7f4443d3f7853e387a17483b215830d03085535b7d7360b1ec5230995853c5b0c642c6c40047f52628d17ca08c47163dddfb6b3f63656823cb1e0cfedacfc357f65f740a5ad18ba00b3a4640fe152cc04996c566c440f1219433085ee32162c52cb67cb100aebd3cd5c75bbede9ce09c3fb691738413ac05782bdbda55d4dea1d607a12eb1a04f70ee0314e87663706764102c076741216089d600f049ee0c74114b38229ec04f6faa2af18a6fe0760daf069d7580c132364bc0c0c7425f60636a6f7f66703c74256fac28ed2d836344159b0e2044e9062c80a4b7b006a50aa53b1d4271c840e4ed84ed836590a7b5c3ae1f2180de00c308d93c0670f46187a06a90cc20db8ca680b2c3808db000a13af2d62c2b01808006b83f800440ec0d5d8f66b22b58440e006dc2c8cc0440e207e06f0126fdbe0600e42b0aa34aab18636b7b6c4e614d8007a2b1423158103bcc1c30f566c5e3354103bcc00f406abcb4030bdde38648f3967ba5534203241a61fdc037c2440c48360018e61b5180b1bd935d2ae01b5c0388057935e85c13ef61800804b90c20205810b3103b6a4025e419c5b1fc871631184d4b025b91086103b4b702d7eac4a31a018fd7306511026c1d6c0c0c9c341739f187f13670234524010c9c3103c43f14e518e5382afe0f032024c625c07914b6dade9395e908639bdb030e780ed931564bd0d5addd7b3d231cb1610e802e4d4ac2b20ac5a04c5a759c09c72a0b52b5ae2e4191c0c2327c4b52f01e448a36729c5e872088cf494a378a5df624398396a5396000415e0421841977739f08ea3670516bbb674738b6d411046c38638e5620fe6c045c1386c100aa0aa0c10c0ac5a6aeb00a3f29d92b120d050546bb716804d70051d018056ed82fcebb792c30c309dd12555900cc491b40202e88d163680dcd820728b1c86ce6ede73dcde28090b52ac3ad90822b2554c6ad9c830c16561444e0136a5162997c9c5b412f6d4e1a6a12f6d5c1fd4c20030e30cb200e9cfd9097b6aec869d39b8393132160032358808c414bac04cbb09cc5017183362732666293220d80cc82819c77658ee905032c2d32e9cc99b8299780e20a008280b035b0802c3932eeed808c65d60265c71e6280414aed89cca395d19423390139832536a415214089c4ce028652c09511809d7d8300dab77f0f30b0a9b2230441500c50047f81010d3ad0aec736366b856c45a38d87862098b32d2b5b5e071c7337f586549026118c149ac8dcdc921013fd5805c88b5e1c5601719bd9040c622b8b2dec8fb728c09887eac0914b81234836f6401214591810d8da8fa719959e0fdb6d72304ad097acdacfb349cc0c64330ae06085821094d9c1e8ca8a5b447977c98ef0b923082c26320d0108a8b22ff1ff99fc63821802180e4c6008531895511bc96755a9591c8260133e9135458853b184e418eb040e207317b4856171eccbedbc3dcc66f6645c77828b7b9ac7081d63040e714b564c2e6d6d8c182073040e10ddcd87842b323ac800def45ac01bd68b5b12040fe2ac7081d632d93840e207517eacd1f5797b310716d1adae0ab042339b103b9b1ac784e6e5b91039848bc3dcce21259c6773103e40547dbdb0f0819656159cb5108039c911080240128f3909781e6c01b3922210978a3027831d8cae5008f37958636332704786a829d9cacfc86c480229027392229814802052018e25f6080229bc58f364585432c6e3b7e803b4812c58b28adf0831d8975f73f04d55d64773d36b10c6440bc75b1ee6bac5b109b2ba9804c0b864d5f8670c319ca00aebd34153bb9b624ef716469a318bdcc153a05980081c4) 12 0 _ _ (by decide +kernel)



theorem j2k54checked : Green19MirrorVerifier.impossible 54 (Green19MirrorVerifier.seedRed 2 54) (Green19MirrorVerifier.seedBlue 2 54) := toMirror j2k54


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k55c1 : Impossible (Green19FastPair.pair 55) (permitted 55) [16, 2, 165, 174] 0x40201008000000000000000000000080002000010004400110004000020100800000000000000004020008406021000402040015000c1c080010c890004409012c3 :=
  replay_sound (decode := readAt 0x3bec60e0ab05080ae433536448076d3c560d4ad5594d4c56642f7c842842b21961066ec088029c2584fd21d84a1042a2996b3b528471059cb021d84459c1b4398b85e845a68a6a1bbce0914c1294252b634440ab06a2aa145769aa84cb64f1050861c86e930800af44f30858147166567447b5da32c97d4cf485a4249ed96d8964490db00b1ea89cd2b8880e46147eaa632413c438b829024428bc90828cf5505d406d7628813101afaec9ff2af5a693f6bf607c1bf902329a60710574057276f038110839060244014a222a5fb57748944453420dba041528cc49f737a52378b31400708626442974f3b799c80e6ef6f7200a12e43da338b2df2ee5f81019f87235531b517e5088338117bc5c188815787231024d0cf12d126f94230e0c0c711d7e408c258cf099c3f0d992026a1023832adc89ea4c42851cc3da9fa4873d4652047200e4699034c3998a6045f58dc09c28609f872434a508338368bc6b02311c470a984888a109fe11f21c190b39d3d544a420c394a26ca4131ca1248e6a8852ca6f17fb6250abc80aede624045093ff144279c1a5782c20c3bb7f98a1fa910618dfdc517ba8300b217bee370b682051f1ca1f60d9482aed733c0325222c3878103a4ac348406361a52d9d4d28455446063f39021410837f326bd1bbc4eaacb0ff75612028a58860821061456b28) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k55c2 : Impossible (Green19FastPair.pair 55) (permitted 55) [32, 2, 165, 174] 0x402010080000000000000000000000800021000040044001100100004201008000000004020000000000084060210004000008150a1014040854c88001010038243 :=
  replay_sound (decode := readAt 0x15903656a0a098539fbd3331a8dfa6c845203121dc40d948871dd502bf4a02731202420653d064acbff775c196522b7a5c51080c908c983c119b90e38230a2e7195c247a4f26298b842190e3188aed9f29853f9432c2149051d4febd70e79c1e861602981565311978e96b7360871674772020409641b2acc008e438f1ae59a78585dad304827bdfbe707765b1a03310b514888b1413ce202b1db710644a5bcf0a81ef1d981c5bc520309f1fc512185512e6baf31441828024a958430c1eac61b724f41b9fb31fbc10a3e1076e0247c3230ebc641b8ebdcb4614741521e34086560d009fbb35a809f84af74185c806e10c2a942a8cb04fc27fc0d40c935ae14324214e1ea11497834012aad4bb3356f4c3320633711610754875516c047d01e52f10e1e497ea5cf0a444c919780890e214e5016c21f6ed093c005f3f3897de58612d19f9c683a9147c865628258a21915bc122d58a53212839631472e69af6e338320ac8c804a017dada0a1b782b2e14e72a3b7e55c1a5c5715170a1827e432a07f0809444c94062e201fca499510685fa41488c3312fd09ad615c3678d6e6408a5f1902105cfe058ab240c6caa25cd75e628830aab1866970640115ac) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k55c3 : Impossible (Green19FastPair.pair 55) (permitted 55) [48, 2, 165, 174] 0x4020100800000000000000000000008100204000000440011000000102014084020000000000000000000840602508100000001d00441404021cc98120102810043 :=
  replay_sound (decode := readAt 0x4652e3bc2372bcaf3b0bc9ee4c37a3290b828890b7decb2b124b698e7b4ff3063d91ec25063c7b60edbd6309473f251cfcdcbc9ea590c9e8d9113e043643067c2110606b061048a5e4220b7ddbb225e60d1098b3a51419e916521229785bf38a0c2f29ece282593cba0ce266e714f72165e59c5214624b2016b14904f5849c5d25fc196501562ca53c890a0165b510a16e4a1e126250f6e506e565a4b2f72c17cb00163248421e9418b2d98ab30f987b4a288ab668b320b927a2cc049ca96c2f34aacd961b3ea01beb155020420847024075b8100a8192918dc270212c99416f34c02270940581ddf82809d484b669bc1a1c4a14b204b72f7e25adcddfdde1c23de5af6902817686a24124b4aad3c6e48888b7212ab96fb396e03ab112fe2988ea139b5682dd4cd696b3cee261795fd3d841d6016e98e8212130f0a3db3e56cd835da5695599a74d8d31055773d12e5b39904d63d748597085610140665716e2094f407a868788ed4881402c9618ce70af4f8cb786f6238b99018872ce076007c4710e2672c710e26182fc451cf5c21024acb3c1e632c40b85ce7324220e013d113ab894df8e04265d8120e75d11305649ae203323c046ef5e1fb643903890228ca040c1cc9654809dd0869774241cb0698a188417604320b166e47b6646f1962e60d81f3231fd1ef420a67b505bd3642b417a6c86112fc433e19e147b0a38ec58b2d8acf7b0119e38f602fc6607c07cbc337b0592c78b2227ea4591139638b7fdb924253d598902ea08dcaa56af70f1bc94f724616727d64203747282a20d057b5553dc03d5644992c005f25a1d67c2b566484acd8007323f2a58d95eebdb65e1bf6082caf05f2565337968dbb0205705106f1fd0906088f7f8823a2a082160ca4c64185d8447f6c3a3b5afed91a8cc0e1c4bec2aa7e691908f731caf58e68c35850c6397951ac40e5c07c0de2011395819235668f6f049c81687831dda184930a7cdb4f171822b79b92f42354418aceba90c55a78d55cb5cd19018941d601d894bd0ac55d5070640d9b5ba29b3146cca118d9f0805608504852a158304e6719c047884885248ce25ae0b2a4977c61364109042564290c5ea452a4327ad0b098a05309143201641582a8ceeb8b1855a4521b35910ad12e42567522aa1d2010c304877a2eb8329a159eca9a4085d0440b8864240810336cb85c3847bb4238f24a9a0f777580ac1ba51bfc03200b74201811f30f19c58d02820d60c6d854b07011d485638211e494bd20c3f5d603d38b12673a2244e9d721270d549c5c92224238304d0e1bf348baa687a9042ec1b9a45d5e460c3a8348428e75bb54984190c9a) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k55c4 : Impossible (Green19FastPair.pair 55) (permitted 55) [80, 2, 165, 174] 0x40201008000000000000000100004080002000000004400512000000020100810000401000000800000408406065000000080015200015010010c89828140014063 :=
  replay_sound (decode := readAt 0x6e990a768c90ca14e1d491d90a90c90d92554d09e1a3289cd8844140be7152e563220e50a8da872ee99bbb2bd8fc2175a509437795146ce59ffa8eec408851f2377a8e20e54614606864646d94af196009a32404119ed046c71465508b2882c6052986898681b204431b9328a436d657348b07614811d84e9404122c408d49fd6106362d19a6865a1159b183b563f44a4ec9205d71f50fa6f6de50908939e6b015068612cd94d7b382c2412a1b4065c22ac4351447d40591452c87d60506a1dc480b2248fa3ab8376d828ad41e3396c6b0342c9172eaab31111d4845cd04415b96728236742c0c84e005411054112960accc40d47556cb97351ac31a78c84f72196a1a71fc1d18b057bd4a2524d8a0f6b8125fdcde84a262c010d78a77e6067a530c8e9413f8811bf423762e7ea9d7101ac0e51fec205043712707655b1494d506b069df6505674c20114d8cd310b3b4f988e3e1259e80a3eb63d20903b5237764c94e5c7d02401e9592ac41845c3d826157d2fe29ac686a0fb018bd2f563ecc80452d9c8d9822a6e0e3e43788ed704aacbb9b71950842ee02255841cb7b462b25841614819c50c90996a0c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k55c5 : Impossible (Green19FastPair.pair 55) (permitted 55) [96, 2, 165, 174] 0x40201008000000000001000040000080002000040204400110000000021100800001080040000004004408406021000028000015010114100010c8b808108054043 :=
  replay_sound (decode := readAt 0x11127b4620668c5404504693d1184a84864176d554c51108852a06486a1acb888d1b1e9f163e8cb90b2928965160a2cb182a419f110b00989a18fa04e46c8b2257bb1c6242065718fa6091bd39f6ae655eec71bdc22966bd7329a8cc683020a8932031466c75212014705a0a91b290fbbef05b820560123ea004e4250d0cc519663047640a27a9302c0b5b340c244402894ac0b02acd83072182f5c1a8845c193d185d8ea34f296712163633a326980ac666ede145661a318ae013eedb6262b8e14d8e8b01936381b7b1c292475848ddb163928ec70a6064a516abf73020ae3ca82b0943b597607293833aac30425dcc0e10b4158487d706284546d5b624007caed4624fb9bc6b1416be6327bb83e845293147897c8755cb02ae3401cad0450946c9913a3b74f3d8038d7484804860b025f5df712f7dd7b82c3d1f5dd28881a9420e2622842c65310150cd020420701946258508c40c13bc10e6df5274808a11880698429ca0a70f9b4a1248ad0a2c28898a16444a22121818f16bb134898aa1cd888143173e3a8d089a813330ccb769734c596bd398aa065348a1192a811792862a82f7db2408c56733461350a0a0e6314d076644d402c8c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k55c6 : Impossible (Green19FastPair.pair 55) (permitted 55) [128, 2, 165, 174] 0x40201008000100004000000402000080003000000004400110000800020100800044000400010000600008406021080001010015001094500038c89000100850043 :=
  replay_sound (decode := readAt 0x44d8d90d90c7eb11239fc4473fccc0e90d92090ccea0209242ac1ecacbb196c391096440890c3a7aa694ec2448d60d95106c2c9f104d3662f7d450a3746ec25833ec7340814ba011f8e69086acfb60e9c6856105bc4ac44ea6b1d462508cc8a3093271084a8a14c9a11ab326963652885249010f9c745ef02506a3819a0c8952ab38eb8b705249590abd35523676d728a08ce8cfc308f4aa6543533baaab03a0902151dee530ba337ca86b61fe796b8dcb0327ae2c01295c716567297fd97b80d8acb7360a262df5d5ba2c9370839637f355465055e34cac2a7aaab890dfcdb980301ca9e906bf602151810961074e95622562a0ceee94c96ffd9961cb8515020478a27c3f088556244731b51efe6a1c0e9c8294d81b9446c6c4aff7c1101882e5083ad925f624d400be4283e9563da20c2144770460b7ba620852afe682d989010214cc720a20429028c531447b4410a1ac1ffa33589147f20418788441589004d018edb1cac797dc4243cc417b06297bba90890f50628c11086ee0fb51ac7946b0a9a421da908858418354b873d4b050ce14c6cab992073b7231f8099997b94579a619d5b0cc66abcd56a2fc6942c6c46d41cab64be94cbc2bd0aba15eb95ec090850870e6fd4a202914ac83189c095654ae3aa305e6542ca364508a64550831f8f658c204bc3423ed2c212c4383b7affc2d062582ca9226c4be2c8d47f1347ced2d3d10eded2d39faabc89a834242044bb1084364d540b258c) 11 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k55c7 : Impossible (Green19FastPair.pair 55) (permitted 55) [144, 2, 165, 174] 0x40201009000040040200001000000080002000000004480110000000024500800004000020000001000048406029010100108055001014102810c89000500018043 :=
  replay_sound (decode := readAt 0x72046e9891fb5047bd476e5c90ca24b44cc5919730955110a060446c85ff058328eab0ac266012581b12d1a89f431932908c0eca91735540955424842068de96f365558ce2c11189af60c913360a5b2c5b60c90c08a18cc4128d4632020c5678041ac114c9aa04556558831286846add8d7ea3110d478cd551041a0d50c21e2567c36083612610c8d9706d1b3be2e5d8c5c29b20f70bc53360f7d285cac4ace1459c84104d1f659885d98fb0203ee10762c0e3b02093ba747b10056c0aa1d00676d12e5c00c840cab38eab31249e0ca5c177c19a9581355c1447840858c05a0c0a12b34900b9d9a9c05b14d5d0419716735cd8654de267057a9be29a1598c792bec59b9db514d0955d64f56b5cc955815550a8598b065b2615e92238cc2b02c0c96e4a42d44096a9ddcc22a95ad6e704152b032bf0920546d992bf702b82bf08490b92ea9848308f559bb22340a2c01d86307188407357f44dbaaaaf92648b3fa15d5c604199032b2e0b8648124a7e35c714c9055adb3198abd2c556a3342ca509cf508a16c9a29082517b6fd81473b523b5807bba113b020a406c845100cdfb076a1ab55c33e208c53ba2233c818619c290806fe02f88cf80240a184145bb8474a50c1032d6b5a1121c1919c7d5cdee1010ce0eb8044921049e8ea5c2888e82b5a4240aa63bba14c197d54156f7f0b3d191168384348417925fac6519220850323e95c2ca3c751f447e0cd010c90a51110067d9bdff19ca288f830728408895b883ec0eec1c08fc02f56a2325f1a0284c1ced461d7318dbe6e631b4e9294de5109d7243b903080dffb11a698eca88be19e8a408576a88faf65b712240a447897e94f6b5325f29009b1e815a4306c90202296da50c25fad6822c3963522094808341b31052da1850e7c3a20d058835007e20b251b3a1191444dc767a8825020d8b505204681bc26c741ebf4191a521628b0825052c551115408c0631181280a797f45ffdeb0b18ace11dbcace11b29cdc1cf579590c8c) 10 0 _ _ (by decide +kernel)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k55 : Impossible (Green19FastPair.pair 55) (permitted 55) [2, 165, 174] 0x40201008000000000000000000000080002000000004400110000000020100800000000000000000000008406021000000000015000014000010c88000000000043 :=
  branch 16 j2k55c1 (branch 32 j2k55c2 (branch 48 j2k55c3 (branch 80 j2k55c4 (branch 96 j2k55c5 (branch 128 j2k55c6 (branch 144 j2k55c7 (leaf 30 16 (by decide) (by rfl))))))))



theorem j2k55checked : Green19MirrorVerifier.impossible 55 (Green19MirrorVerifier.seedRed 2 55) (Green19MirrorVerifier.seedBlue 2 55) := toMirror j2k55


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 15000 in
private theorem j2k56 : Impossible (Green19FastPair.pair 56) (permitted 56) [2, 168, 174] 0x4104100000000000000000000000010010000000000440440000000001041000000000000000000000000141c1400000000000d4000016800005d1000002800004b :=
  replay_sound (decode := readAt 0x271f5764298d9c01da700521d0801475728350d48198429ed080f8627c3b64428c963fa094c5084cca22149eddd10c998a731fe558854d018a15b2628178a05133301fd1909297407d4a800015801c066b0e235eb8492c2940822264833014cfe4014c2200440ac08020a0414418bc40b64898761287e73370280217895240b4a42e5b3067502404e4466011198a100fc60093315ed7ae31b3a6284000d4856119f84d6f464840af395595089dd15314200a30e14970254c50906c22ec5e378df379fa3266d228ed60c97262b80a628482c5944c04459a11a98a68448440d419f41ab62551408e5b20389ec4695588b31fd9ff14933414e33fc070356b39d44a9eb4ce1518f52ad866384a6948094344f702899c4a8525a00e10598801535074838945c914deac1da009a800ea00a0a690194511452a05128a3a8a04876b089243434d78e67a10806c512d104571b880d9089d87c6cadf642991dc0a0f788d9ce5c6a8b14a6909846969899602f55808ab64a02810aa0e0026ba08089a284692dbf011d10d20cc0556274a54760c500205780708d4b022ba07412c518a12c535318ab5006b41c2e8692a41841e8d2d4a3a28282038dc42007cd2d0e40fc400ea90013960b211b36078da3fc45a4604515905a02a5d14682c2208d8ac2084cac83408f0041662188852a501014a81576817cf8dad05da01020977b77cd401c10168106b31f425348ac89f0445939584403555298146d27206ace0881441193e14d41f0fc1e37eaef9f1b036d3f004a78519228a7302e72b34813aa0a28cd3b9cb8b071b0042e6b08c088b71b5841643d40a27542846915f462a76f9814e85d30004a24bcb00b228b17cc2f078d823ce034012d9ab489c3543e141d08b210a2b153c80b4810414e80519326780aad2845566ab62214d8db34eb62448012c6285a2caee74b1c6c46acda7e09489e971935cafe60a428fcb0c59177611b87df61011d8b22e8bb4e8a3b08044ae347610b3111ab8c594b7bd2ff700620e6277f839a2bf0bb101c0fc405b51001174012c9f89d8804d54417a6c3b1f2dc8b219f5438021cc21a4433e10734e761104fd36a2ca0291c542200891c04a2015300759296c20ac158bb15e2e0a0dfa8af10045849d080704a584471c18402cbe8fa2b2de3096a4761194514a91306f18822f7cf6f01d880a26a291707c4042ab25b2c8e3c399a206b21ceb583b4883a38c089bdad663f0852003983b7cd01194089c38e901fc4b3aab5c394681b56a151f9b5a810a9969a8996a0d15340381588ef365080a79164505442b81e42728852d1002292109ce71b033a9c0c42e64c81a8caee25046f089902611b101c58e2f22903eb01917c90802bbc2224233094019caef177337788aef22d00acc1217d0022efc8b78dba022e82b0808af1bc6515a51a24eea0928d0b1cd422247389600b73b86e2e114b409af98a22ec22158e4b03638e2c4b2098c5738dcd619a818ac4132582cc5992d324c599270d9ccb02458748436662a4e272048b52ec8540b7621c66ae0200896b0822ab09abe2164cc480591cec409ff1799a99bccde38fb23df333628e6202a0400a88acab37ce605433ea5f312c51c5a4e1d0a9d14f1b12592b8d8914f1b5a9df1b6356a211945dd94433f289c02b3ee55c734c21c7085067cc5026598e497a49e648aee70922ac008729b08a420140bba190f408750c2c901c012ee9da3f144405f400b7a2227004bb914cd814eacbe80a2f44440843a51535b96c69d38e9480af425155932b1d40c7d01df345be1408000a6802eb6216f18f8922886693318f4704835c0a0d8b62a97926638c90efca248f94433f2899208e640e03210f68102c84cda0441a7f3a1359214c21d47931cb08d023000de56a8b0809855e953401964e8c3a0048abd80935619fa7485f4c44bd16f1896904971b3980924b7cb2137e3696f35778a32db746569a6bf8a8708dcb9a0e9ab9905b60e9ab856591976412da4fc40fe8fff36067664f3e177359668c96ed65f73f3614c4b79011fc6c036560b4d58c8e120aad0853b314d553011261d398b31c14da68526b1f29c901bdcd73616b217720494ad6b6124e00a0aad14e9ab38448c991dd6f744e2b0464d3a9ef1b2b565544e3746d15ef13af133fd3a9012897df8dd15d55a38dbd7c45286c565b728c4a29548781d1c814118332c54e5128198598acd07aa2c26285401fdb1c3e5378dfc115362775e099f4103e02c19a863f28c9430007a464cc253a0e9f3403bacfd35a3d146c873d794c0ddc51efbd1b2e171b1e7323fd45a6e903e81540dbd41f1bb2781a29da541d32cc6b1ad26a72db3a6be742b41433684be65054ecc12267dd0dc94477384d8422ca153996be6704b155ffc6704450cc4a0753da18592128b9611763613889518594de7097d2de21921283957a41edf31f3df3a354755acd77cd1198fda3a6a10be6d3137cf04135a23406d2ab835055696ef998a30df329a405da198d3a925b4280800d68915a88738cbaa2f21683d09993901973540656c405ba1057d5a58e89c6359768e369eb7b3824b41c06626403a795a74f0d515f0d89dc6ebda1a5ae1a9be6c84e4289b31483a4d39a804e6b590d1c6c248e696a25957659697d777a5002655d0a65840850856725bc1cf70788632c2a44a112d09b0171b102a742da920f7413a872456943a88e6c4a020d0a00052cea3684e964654bcdc8005326a71c2e84b2cb202001682100b39bc6d85a4a2658678538e631589a6510258443961138db09642566b284a04002d89a82d42c82d908990d8a72db413d93b2c94177224abd56153a708971b33543985a86a45c76f4ef99937cdb10287368e8a595a6c66a3216c5bd84d881406ade98aeef416f692f37048a6a810aed40680194a444656865f540f5402a819660a8bc68af4a0d47980b0ed3b7761d45674f6bcd51cd4a8a1a115d2aa8ea059ca79dc994732c4caba14c714d07b6b8daba4c9dc6e51a29dca343bac07ad889428553b016a04293aab2833f0897dce2a1deabd5843d814099556908b2) 12 0 _ _ (by decide +kernel)



theorem j2k56checked : Green19MirrorVerifier.impossible 56 (Green19MirrorVerifier.seedRed 2 56) (Green19MirrorVerifier.seedBlue 2 56) := toMirror j2k56


end Green19Fast


namespace Green19MirrorCases
open Green19MirrorVerifier Green19SingleMirror

private theorem cons_cases {P : Nat → Prop} {x : Nat} {xs : List Nat}
    (head : P x) (tail : ∀ k ∈ xs, P k) : ∀ k ∈ x::xs, P k := by
  intro k hk
  rcases List.mem_cons.mp hk with eq | later
  · exact eq.symm ▸ head
  · exact tail k later

theorem family1 : ∀ k ∈ 1 :: remaining 1,
    impossible k (seedRed 1 k) (seedBlue 1 k) := by
  change ∀ k ∈ [1, 8, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 39, 40, 42, 44, 45, 48, 49, 50, 51, 52, 54, 55, 56], _
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 1) Green19Fast.j1k1checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 8) Green19Fast.j1k8checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 10) Green19Fast.j1k10checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 12) Green19Fast.j1k12checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 14) Green19Fast.j1k14checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 15) Green19Fast.j1k15checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 16) Green19Fast.j1k16checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 18) Green19Fast.j1k18checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 20) Green19Fast.j1k20checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 21) Green19Fast.j1k21checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 22) Green19Fast.j1k22checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 24) Green19Fast.j1k24checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 25) Green19Fast.j1k25checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 26) Green19Fast.j1k26checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 27) Green19Fast.j1k27checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 28) Green19Fast.j1k28checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 30) Green19Fast.j1k30checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 32) Green19Fast.j1k32checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 33) Green19Fast.j1k33checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 34) Green19Fast.j1k34checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 35) Green19Fast.j1k35checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 36) Green19Fast.j1k36checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 39) Green19Fast.j1k39checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 40) Green19Fast.j1k40checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 42) Green19Fast.j1k42checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 44) Green19Fast.j1k44checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 45) Green19Fast.j1k45checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 48) Green19Fast.j1k48checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 49) Green19Fast.j1k49checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 50) Green19Fast.j1k50checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 51) Green19Fast.j1k51checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 52) Green19Fast.j1k52checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 54) Green19Fast.j1k54checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 55) Green19Fast.j1k55checked
  apply cons_cases (P := fun v => impossible v (seedRed 1 v) (seedBlue 1 v)) (x := 56) Green19Fast.j1k56checked
  simp

theorem family2 : ∀ k ∈ 2 :: remaining 2,
    impossible k (seedRed 2 k) (seedBlue 2 k) := by
  change ∀ k ∈ [2, 7, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 24, 25, 27, 28, 30, 32, 33, 35, 36, 39, 40, 42, 44, 45, 48, 49, 50, 51, 52, 54, 55, 56], _
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 2) Green19Fast.j2k2checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 7) Green19Fast.j2k7checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 9) Green19Fast.j2k9checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 11) Green19Fast.j2k11checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 12) Green19Fast.j2k12checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 13) Green19Fast.j2k13checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 15) Green19Fast.j2k15checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 16) Green19Fast.j2k16checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 17) Green19Fast.j2k17checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 18) Green19Fast.j2k18checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 20) Green19Fast.j2k20checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 21) Green19Fast.j2k21checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 24) Green19Fast.j2k24checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 25) Green19Fast.j2k25checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 27) Green19Fast.j2k27checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 28) Green19Fast.j2k28checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 30) Green19Fast.j2k30checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 32) Green19Fast.j2k32checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 33) Green19Fast.j2k33checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 35) Green19Fast.j2k35checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 36) Green19Fast.j2k36checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 39) Green19Fast.j2k39checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 40) Green19Fast.j2k40checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 42) Green19Fast.j2k42checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 44) Green19Fast.j2k44checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 45) Green19Fast.j2k45checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 48) Green19Fast.j2k48checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 49) Green19Fast.j2k49checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 50) Green19Fast.j2k50checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 51) Green19Fast.j2k51checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 52) Green19Fast.j2k52checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 54) Green19Fast.j2k54checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 55) Green19Fast.j2k55checked
  apply cons_cases (P := fun v => impossible v (seedRed 2 v) (seedBlue 2 v)) (x := 56) Green19Fast.j2k56checked
  simp

/-- A coloring avoiding both progressions cannot agree with its reflection
outside a single pair in either red-anchor case. -/
theorem single_mirror_impossible {R : Nat → Prop} {j k : Nat} (hj : 1 ≤ j ∧ j ≤ 2)
    (hk : 0 < k ∧ k ≤ 174) (agree : AgreesOff R k) (edge : R 348)
    (anchor : R (174-j)) (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x)
    (free : Free R) (hit : Hits R) : False := by
  have restriction := single_mirror_obstruction hj hk agree edge anchor gap free hit
  have member : k ∈ j :: remaining j := List.mem_cons.mpr restriction.2.2.2
  apply Green19MirrorVerifier.close_case hj hk agree edge anchor gap free hit restriction.1
    restriction.2.2.1
  rcases (show j=1 ∨ j=2 from by omega) with h | h
  · subst j; exact family1 k member
  · subst j; exact family2 k member

end Green19MirrorCases


/-
# Two asymmetric pairs in the red-endpoint case of W(3,19)

The interval is indexed from 0 through 348. Red is any predicate on positions.
The protected red site is at distance 1 or 2 on the left of the center. The
strictly closer positions are blue, and the right endpoint is red.
-/

namespace Green19TwoAsymmetricPairs

open Green19SingleMirror

/-- With at most one asymmetric pair, there is a red triple or a blue 19-term progression. -/
theorem progression_alternative {R : Nat → Prop} {j k : Nat} (hj : 1 ≤ j ∧ j ≤ 2)
    (hk : 0 < k ∧ k ≤ 174) (agree : AgreesOff R k) (edge : R 348) (anchor : R (174-j))
    (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x) :
    (∃ a d : Nat, 0 < d ∧ a+2*d ≤ 348 ∧ R a ∧ R (a+d) ∧ R (a+2*d)) ∨
    (∃ a d : Nat, 0 < d ∧ a+18*d ≤ 348 ∧ ∀ t : Fin 19, ¬ R (a+t.val*d)) := by
  by_cases red : ∃ a d : Nat, 0 < d ∧ a+2*d ≤ 348 ∧ R a ∧ R (a+d) ∧ R (a+2*d)
  · exact Or.inl red
  right
  apply Classical.byContradiction
  intro noBlue
  apply Green19MirrorCases.single_mirror_impossible hj hk agree edge anchor gap
    (fun a d hd he h0 h1 h2 => red ⟨a,d,hd,he,h0,h1,h2⟩)
  intro a d hd he
  apply Classical.byContradiction
  intro missing
  exact noBlue ⟨a,d,hd,he,fun t h => missing ⟨t,h⟩⟩

/-- In the prefix formulation of the red endpoint test, the first two sites of
the forced red triple lie in the prefix and the last site is 348. -/
theorem incoming_red_pair {S : Nat → Prop} {j k : Nat} (hj : 1 ≤ j ∧ j ≤ 2)
    (hk : 0 < k ∧ k ≤ 174) (agree : AgreesOff (fun x => x=348 ∨ S x) k)
    (anchor : S (174-j)) (gap : ∀ x, 174-j < x → x < 174+j → ¬ S x)
    (free : ∀ a d : Nat, 0 < d → S a → S (a+d) → ¬ S (a+2*d))
    (hits : ∀ a d : Nat, 0 < d → a+18*d < 348 → ∃ t : Fin 19, S (a+t.val*d)) :
    ∃ a d : Nat, 0 < d ∧ a+2*d=348 ∧ S a ∧ S (a+d) := by
  let R (x : Nat) := x=348 ∨ S x
  have gapR (x : Nat) (lo : 174-j < x) (hi : x < 174+j) : ¬ R x :=
    fun h => h.elim (by omega) (gap x lo hi)
  have cover : Hits R := by
    intro a d hd he
    by_cases last : a+18*d=348
    · exact ⟨⟨18,by decide⟩,Or.inl last⟩
    obtain ⟨t,ht⟩ := hits a d hd (by omega)
    exact ⟨t,Or.inr ht⟩
  rcases progression_alternative (R := R) hj hk agree (Or.inl rfl) (Or.inr anchor) gapR with red | blue
  · obtain ⟨a,d,hd,he,h0,h1,h2⟩ := red
    have first : S a := h0.resolve_left (by omega)
    have middle : S (a+d) := h1.resolve_left (by omega)
    exact ⟨a,d,hd,h2.resolve_right (free a d hd first middle),first,middle⟩
  · obtain ⟨a,d,hd,he,allBlue⟩ := blue
    obtain ⟨t,ht⟩ := cover a d hd he
    exact (allBlue t ht).elim

private theorem agrees_off_of_distances {R : Nat → Prop} {k : Nat}
    (same : ∀ v : Nat, 0 < v → v ≤ 174 → v ≠ k → (R (174-v) ↔ R (174+v))) :
    AgreesOff R k := by
  intro x hx lo hi
  by_cases left : x < 174
  · have small : 174-x ≤ 174 := by omega
    have ne : 174-x ≠ k := by omega
    have h := same (174-x) (by omega) small ne
    simpa only [show 174-(174-x)=x from by omega,show 174+(174-x)=348-x from by omega] using h
  by_cases right : 174 < x
  · have small : x-174 ≤ 174 := by omega
    have ne : x-174 ≠ k := by omega
    have h := (same (x-174) (by omega) small ne).symm
    simpa only [show 174-(x-174)=348-x from by omega,show 174+(x-174)=x from by omega] using h
  rw [show 348-x=x from by omega]

/-- Any coloring still avoiding both progressions must differ from its reflection at
two distinct positive distances from the center. -/
theorem two_asymmetric_pairs {R : Nat → Prop} {j : Nat} (hj : 1 ≤ j ∧ j ≤ 2)
    (edge : R 348) (anchor : R (174-j)) (gap : ∀ x, 174-j < x → x < 174+j → ¬ R x)
    (free : Free R) (hit : Hits R) :
    ∃ u v : Nat, 0 < u ∧ u < v ∧ v ≤ 174 ∧
      ¬ (R (174-u) ↔ R (174+u)) ∧ ¬ (R (174-v) ↔ R (174+v)) := by
  have another (k : Nat) (hk : 0 < k ∧ k ≤ 174) :
      ∃ v : Nat, 0 < v ∧ v ≤ 174 ∧ v ≠ k ∧ ¬ (R (174-v) ↔ R (174+v)) := by
    apply Classical.byContradiction
    intro none
    apply Green19MirrorCases.single_mirror_impossible hj hk _ edge anchor gap free hit
    apply agrees_off_of_distances
    intro v hv bound diff
    apply Classical.byContradiction
    intro mismatch
    exact none ⟨v,hv,bound,diff,mismatch⟩
  obtain ⟨u,hu,bu,_,mu⟩ := another 1 ⟨by decide,by decide⟩
  obtain ⟨v,hv,bv,ne,mv⟩ := another u ⟨hu,bu⟩
  by_cases lt : u < v
  · exact ⟨u,v,hu,lt,bv,mu,mv⟩
  · exact ⟨v,u,hv,by omega,bu,mv,mu⟩

end Green19TwoAsymmetricPairs


theorem OMA.solution : OMA.R_Green14_W_3_19_R1_H1_R1_H2_R1.H2 :=
  fun _ _ _ => Green19TwoAsymmetricPairs.incoming_red_pair
