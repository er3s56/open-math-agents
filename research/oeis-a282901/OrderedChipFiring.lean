import Mathlib

/-!
# Ordered firing schedules and a fixed chip

For each n and each d ≤ n, this file constructs a reachable stable configuration
of 2n+1 chips with exactly d inversions. The chip of zero-based rank n−d
stays at the origin. The remaining labels follow a schedule that preserves
their order and leaves the sites −n,…,−1,1,…,n occupied. Freezing any rank s
gives exactly the distance from s to the median rank n in inversions.

Hopkins, McConville and Propp prove that every even stabilization sorts in
Theorem 13 of “Sorting via chip-firing” (2017). The construction below gives
a direct existence proof for the particular even schedule it uses. The
universal upper bound for odd stabilizations in Conjecture 26 remains open.

The firing relation and inversion count agree definitionally with the Left
to Solve statement for OEIS A282901. See https://arxiv.org/abs/1612.06816
and https://oeis.org/A282901.
-/

namespace OrderedChipFiring

def Fires {m : ℕ} (a b : Fin m → ℤ) : Prop :=
  ∃ i j : Fin m, i < j ∧ a i = a j ∧ b i = a i - 1 ∧ b j = a j + 1 ∧
    ∀ k : Fin m, k ≠ i → k ≠ j → b k = a k

def inversionCount {m : ℕ} (a : Fin m → ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun ij =>
    ij.1 < ij.2 ∧ a ij.2 < a ij.1).card

variable {m : ℕ}

private def before (m r : ℕ) : Finset (Fin m) := Finset.univ.filter fun i => i.val < r

private def pref (a : Fin m → ℤ) (r : ℕ) : ℤ := ∑ i ∈ before m r, a i

private theorem before_mem (i : Fin m) (r : ℕ) : i ∈ before m r ↔ i.val < r := by
  simp [before]

private theorem pref_succ (a : Fin m → ℤ) (k : ℕ) (hk : k < m) :
    pref a (k+1) = pref a k + a ⟨k,hk⟩ := by
  have he : before m (k+1) = insert (⟨k,hk⟩ : Fin m) (before m k) := by
    ext i
    simp only [before_mem, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [pref, he, Finset.sum_insert (by simp [before_mem]), pref, add_comm]

private theorem pref_all (a : Fin m → ℤ) : pref a m = ∑ i, a i := by
  simp [pref, before]

private def move (a : Fin m → ℤ) (i j : Fin m) (k : Fin m) : ℤ :=
  a k + (if j = k then 1 else 0) - (if i = k then 1 else 0)

private theorem pref_move (a : Fin m → ℤ) (i j : Fin m) (r : ℕ) :
    pref (move a i j) r =
      pref a r + (if j.val < r then 1 else 0) - (if i.val < r then 1 else 0) := by
  simp [pref, move, Finset.sum_sub_distrib, Finset.sum_add_distrib, before_mem]

private theorem moves (a : Fin m → ℤ) (i j : Fin m) (hij : i < j) (h : a i = a j) :
    Fires a (move a i j) := by
  refine ⟨i,j,hij,h,?_,?_,?_⟩
  · simp [move, hij.ne']
  · simp [move, hij.ne]
  · intro k hi hj
    simp [move, hi.symm, hj.symm]

private theorem monotone_move (a : Fin m → ℤ) (hm : Monotone a) (i j : Fin m)
    (hij : i < j) (h : a i = a j)
    (hmin : ∀ t, a t = a i → i ≤ t) (hmax : ∀ t, a t = a j → t ≤ j) :
    Monotone (move a i j) := by
  intro s t hst
  by_cases he : s = t
  · simp [he]
  have hlt : s < t := lt_of_le_of_ne hst he
  have ham := hm hst
  by_cases hti : i = t
  · subst t
    have hne : a s ≠ a i := fun e => (not_le_of_gt hlt) (hmin s e)
    simp [move, hij.ne', (ne_of_gt (lt_trans hlt hij)), hlt.ne']
    omega
  by_cases hsj : j = s
  · subst s
    have hne : a j ≠ a t := fun e => (not_le_of_gt hlt) (hmax t e.symm)
    simp [move, hij.ne, (lt_trans hij hlt).ne, hlt.ne]
    omega
  simp only [move]
  split_ifs <;> omega

private def Above (a b : Fin m → ℤ) : Prop := ∀ r : ℕ, pref b r ≤ pref a r

/-- A strict integer target leaves at least one unit of slack at each cut
crossing a pile, including when more than two labels share the site. -/
private theorem cut_slack {a b : Fin m → ℤ} (ha : Monotone a) (hb : StrictMono b)
    (hab : Above a b) {i j : Fin m} (hij : a i = a j) {r : ℕ}
    (hi : i.val < r) (hj : r ≤ j.val) : pref b r < pref a r := by
  have hr : 0 < r := by omega
  have hrm : r < m := lt_of_le_of_lt hj j.isLt
  let u : Fin m := ⟨r-1, by omega⟩
  let v : Fin m := ⟨r, hrm⟩
  have hui : i ≤ u := by change i.val ≤ r-1; omega
  have huv : u < v := by change r-1 < r; omega
  have hvj : v ≤ j := hj
  have hflat : a u = a v := le_antisymm (ha huv.le) (by
    calc
      a v ≤ a j := ha hvj
      _ = a i := hij.symm
      _ ≤ a u := ha hui)
  have e1 (c : Fin m → ℤ) : pref c r = pref c (r-1) + c u := by
    simpa [u, show r - 1 + 1 = r by omega] using pref_succ c (r-1) u.isLt
  have e2 (c : Fin m → ℤ) : pref c (r+1) = pref c r + c v := pref_succ c r hrm
  have hleft := hab (r-1)
  have hright := hab (r+1)
  have heA := e1 a
  have heB := e1 b
  rw [e2 a, e2 b] at hright
  have hstrict := hb huv
  omega

private theorem above_move {a b : Fin m → ℤ} (ha : Monotone a) (hb : StrictMono b)
    (hab : Above a b) {i j : Fin m} (hij : i < j) (eq : a i = a j) : Above (move a i j) b := by
  intro r
  rw [pref_move]
  have hle := hab r
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · simp [hi, hj, hle]
    · have hslack := cut_slack ha hb hab eq hi (Nat.le_of_not_gt hj)
      simp [hi, hj]; omega
  · have hj : ¬ j.val < r := by have := hij.le; omega
    simp [hi, hj, hle]

private def budget (a b : Fin m → ℤ) : ℕ :=
  ∑ r ∈ Finset.range (m+1), (pref a r - pref b r).toNat

private theorem budget_move {a b : Fin m → ℤ} (ha : Monotone a) (hb : StrictMono b)
    (hab : Above a b) {i j : Fin m} (hij : i < j) (eq : a i = a j) :
    budget (move a i j) b < budget a b := by
  have hv : i.val < j.val := hij
  apply Finset.sum_lt_sum
  · intro r _
    rw [pref_move]
    split_ifs <;> omega
  · refine ⟨j.val, Finset.mem_range.mpr (by have := j.isLt; omega), ?_⟩
    rw [pref_move]
    have := cut_slack ha hb hab eq hv (le_refl j.val)
    simp only [lt_irrefl, if_false, if_pos hv, add_zero]
    omega

private theorem extremal {a : Fin m → ℤ} (h : ¬ Function.Injective a) :
    ∃ i j, i < j ∧ a i = a j ∧ (∀ t, a t = a i → i ≤ t) ∧ (∀ t, a t = a j → t ≤ j) := by
  classical
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,hxy,hn⟩ := h
  let d := Finset.univ.filter fun k => a k = a x
  have mem (k : Fin m) : k ∈ d ↔ a k = a x := by simp [d]
  have hx := (mem x).mpr rfl
  have hy := (mem y).mpr hxy.symm
  have hd : d.Nonempty := ⟨x,hx⟩
  let i := d.min' hd
  let j := d.max' hd
  have hi := (mem i).mp (d.min'_mem hd)
  have hj := (mem j).mp (d.max'_mem hd)
  have hmin (k) (hk : k ∈ d) : i ≤ k := d.min'_le k hk
  have hmax (k) (hk : k ∈ d) : k ≤ j := d.le_max' k hk
  have hij : i < j := by
    by_contra! hn'
    exact hn (le_antisymm ((hmax x hx).trans (hn'.trans (hmin y hy)))
      ((hmax y hy).trans (hn'.trans (hmin x hx))))
  exact ⟨i,j,hij,hi.trans hj.symm, fun k hk => hmin k ((mem k).mpr (hk.trans hi)),
    fun k hk => hmax k ((mem k).mpr (hk.trans hj))⟩

private theorem ordered_terminal {b : Fin m → ℤ} (hb : StrictMono b) (a : Fin m → ℤ)
    (ha : Monotone a) (hab : Above a b) :
    ∃ c, Relation.ReflTransGen Fires a c ∧ StrictMono c ∧ Above c b ∧
      (∑ i, c i) = ∑ i, a i := by
  classical
  by_cases hinj : Function.Injective a
  · exact ⟨a,.refl,fun _ _ h => lt_of_le_of_ne (ha h.le) (fun e => h.ne (hinj e)),hab,rfl⟩
  obtain ⟨i,j,hij,eq,hmin,hmax⟩ := extremal hinj
  obtain ⟨c,hc,hs,hb',ht⟩ := ordered_terminal hb (move a i j)
    (monotone_move a ha i j hij eq hmin hmax) (above_move ha hb hab hij eq)
  have hm : (∑ k, move a i j k) = ∑ k, a k := by
    simpa [pref_all, i.isLt, j.isLt] using pref_move a i j m
  exact ⟨c,hc.head (moves a i j hij eq),hs,hb',ht.trans hm⟩
termination_by budget a b
decreasing_by exact budget_move ha hb hab hij eq

/-- The increasing list of occupied sites with a single hole at the origin. -/
def evenSites (n : ℕ) (i : Fin (2*n)) : ℤ :=
  (i.val : ℤ) - n + (if i.val < n then 0 else 1)

theorem evenSites_strictMono (n : ℕ) : StrictMono (evenSites n) := by
  intro i j hij
  have h : i.val < j.val := hij
  simp only [evenSites]
  split_ifs <;> omega

private theorem sum_sites (n : ℕ) : ∑ i, evenSites n i = 0 := by
  have rev (i : Fin (2*n)) : evenSites n i.rev = -evenSites n i := by
    have := i.isLt
    simp only [evenSites, Fin.val_rev]
    split_ifs <;> omega
  have eq := Equiv.sum_comp Fin.revPerm (evenSites n)
  change (∑ i : Fin (2*n), evenSites n i.rev) = ∑ i, evenSites n i at eq
  simp only [rev, Finset.sum_neg_distrib] at eq
  omega

private theorem zero_above (n : ℕ) : Above (fun _ => 0) (evenSites n) := by
  intro r
  change pref (evenSites n) r ≤ ∑ i ∈ before (2*n) r, (0 : ℤ)
  rw [Finset.sum_const_zero]
  by_cases hr : r ≤ n
  · apply Finset.sum_nonpos
    intro i hi
    have h := (before_mem i r).mp hi
    simp [evenSites, lt_of_lt_of_le h hr]
    omega
  · have tail : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2*n) => ¬ i.val < r),
        evenSites n i := by
      apply Finset.sum_nonneg
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      have hin : ¬i.val < n := by omega
      simp [evenSites, hin]
      omega
    have ht := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (2*n) => i.val < r) (evenSites n)
    rw [sum_sites] at ht
    unfold pref before
    omega

private theorem shifted_monotone {c : Fin m → ℤ} (hc : StrictMono c) :
    Monotone (fun i => c i - (i.val : ℤ)) := by
  cases m with
  | zero => intro i; exact i.elim0
  | succ t =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := hc (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    omega

private theorem ordered_unique {n : ℕ} {c : Fin (2*n) → ℤ} (hc : StrictMono c)
    (hab : Above c (evenSites n)) (ht : ∑ i, c i = 0) : c = evenSites n := by
  cases n with
  | zero => funext i; exact i.elim0
  | succ t =>
    let n := t+1
    have hn : 0 < n := Nat.succ_pos t
    let lo : Fin (2*n) := ⟨0, by omega⟩
    let hi : Fin (2*n) := ⟨2*n-1, by omega⟩
    have first (a : Fin (2*n) → ℤ) : pref a 1 = a lo := by
      have hz : pref a 0 = 0 := by simp [pref, before]
      simpa [hz, lo] using pref_succ a 0 lo.isLt
    have last (a : Fin (2*n) → ℤ) : pref a (2*n) = pref a (2*n-1) + a hi := by
      simpa [hi, show 2*n-1+1 = 2*n by omega] using pref_succ a (2*n-1) hi.isLt
    have hl := hab 1
    change pref (evenSites n) 1 ≤ pref c 1 at hl
    rw [first, first] at hl
    have he := hab (2*n-1)
    change pref (evenSites n) (2*n-1) ≤ pref c (2*n-1) at he
    have e1 := last c
    have e2 := last (evenSites n)
    rw [pref_all, ht] at e1
    rw [pref_all, sum_sites] at e2
    have hh : c hi ≤ evenSites n hi := by omega
    have minsite : evenSites n lo = -(n : ℤ) := by simp [evenSites, lo, hn]
    have hisite : evenSites n hi = (hi.val : ℤ) - n + 1 := by
      simp [evenSites, hi, show ¬2*n-1<n by omega]
    rw [minsite] at hl
    rw [hisite] at hh
    have hm := shifted_monotone hc
    have bounds (i : Fin (2*n)) :
        (i.val : ℤ) - n ≤ c i ∧ c i ≤ (i.val : ℤ) - n + 1 := by
      have hu := hm (show lo ≤ i from Nat.zero_le _)
      have hv := hm (show i ≤ hi by change i.val ≤ 2*n-1; have := i.isLt; omega)
      change c lo - (0:ℤ) ≤ c i - (i.val : ℤ) at hu
      change c i - (i.val : ℤ) ≤ c hi - (hi.val : ℤ) at hv
      omega
    have sum_eq : (∑ i, c i) = ∑ i, evenSites n i := ht.trans (sum_sites n).symm
    by_cases h : ∃ i : Fin (2*n), i.val < n ∧ evenSites n i < c i
    · obtain ⟨j,hj,hjv⟩ := h
      have all_le (i : Fin (2*n)) : evenSites n i ≤ c i := by
        obtain ⟨h1,h2⟩ := bounds i
        by_cases hi' : i.val < n
        · simpa [evenSites, hi'] using h1
        · have hle : j ≤ i := Nat.le_of_lt (by omega : j.val < i.val)
          have hij := hm hle
          change c j - (j.val : ℤ) ≤ c i - (i.val : ℤ) at hij
          simp only [evenSites, if_pos hj, add_zero] at hjv
          simp only [evenSites, if_neg hi']
          omega
      funext i
      exact ((Finset.sum_eq_sum_iff_of_le (fun k _ => all_le k)).mp sum_eq.symm i
        (Finset.mem_univ i)).symm
    · have all_le (i : Fin (2*n)) : c i ≤ evenSites n i := by
        by_cases hi' : i.val < n
        · exact le_of_not_gt (fun lt => h ⟨i,hi',lt⟩)
        · simpa [evenSites, hi'] using (bounds i).2
      funext i
      exact (Finset.sum_eq_sum_iff_of_le (fun k _ => all_le k)).mp sum_eq i (Finset.mem_univ i)

/-- Firing the smallest and largest labels sharing a site admits a path
from the all-zero state to the displayed strictly ordered even configuration. -/
theorem evenSites_reachable (n : ℕ) :
    Relation.ReflTransGen Fires (fun _ => 0) (evenSites n) := by
  obtain ⟨c,hc,hs,hb,ht⟩ := ordered_terminal (evenSites_strictMono n)
    (fun _ => 0) (monotone_const) (zero_above n)
  rw [ordered_unique hs hb (by simpa using ht)] at hc
  exact hc

/-- Insert a distinguished label at the origin. -/
def freeze (s : Fin (m+1)) (a : Fin m → ℤ) : Fin (m+1) → ℤ :=
  @Fin.insertNth m (fun _ => ℤ) s 0 a

@[simp] theorem freeze_same (s : Fin (m+1)) (a : Fin m → ℤ) : freeze s a s = 0 :=
  Fin.insertNth_apply_same ..

@[simp] theorem freeze_skip (s : Fin (m+1)) (a : Fin m → ℤ) (i : Fin m) :
    freeze s a (s.succAbove i) = a i := Fin.insertNth_apply_succAbove ..

private theorem fires_freeze (s : Fin (m+1)) {a b : Fin m → ℤ} (h : Fires a b) :
    Fires (freeze s a) (freeze s b) := by
  obtain ⟨i,j,hij,eq,li,rj,rest⟩ := h
  refine ⟨s.succAbove i, s.succAbove j, s.strictMono_succAbove hij, ?_, ?_, ?_, ?_⟩
  · simpa using eq
  · simpa using li
  · simpa using rj
  · intro k hi hj
    by_cases hk : k = s
    · simp [hk]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hk
    simpa using rest k (fun e => hi (congrArg s.succAbove e)) (fun e => hj (congrArg s.succAbove e))

theorem frozen_reachable (n : ℕ) (s : Fin (2*n+1)) :
    Relation.ReflTransGen Fires (fun _ => 0) (freeze s (evenSites n)) := by
  have hz : freeze s (fun _ => 0) = (fun _ => 0) := by
    funext k
    by_cases hk : k = s
    · simp [hk]
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hk
    simp
  rw [← hz]
  exact Relation.ReflTransGen.lift (freeze s) (fun _ _ h => fires_freeze s h) _ _ (evenSites_reachable n)

private theorem sites_neg (n : ℕ) (i : Fin (2*n)) : evenSites n i < 0 ↔ i.val < n := by
  unfold evenSites
  split_ifs <;> omega

private theorem sites_pos (n : ℕ) (i : Fin (2*n)) : 0 < evenSites n i ↔ n ≤ i.val := by
  unfold evenSites
  split_ifs <;> omega

theorem frozen_injective (n : ℕ) (s : Fin (2*n+1)) :
    Function.Injective (freeze s (evenSites n)) := by
  have nz (i : Fin (2*n)) : evenSites n i ≠ 0 := by
    by_cases h : i.val < n
    · exact ((sites_neg n i).mpr h).ne
    · exact ((sites_pos n i).mpr (Nat.le_of_not_gt h)).ne'
  intro x y eq
  by_cases hx : x = s
  · subst x
    by_contra hn
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hn)
    simp only [freeze_same,freeze_skip] at eq
    exact nz j eq.symm
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hx
  by_cases hy : y = s
  · subst y
    simp only [freeze_same,freeze_skip] at eq
    exact (nz i eq).elim
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hy
  simp only [freeze_skip] at eq
  exact congrArg s.succAbove ((evenSites_strictMono n).injective eq)

private theorem lt_skip (s : Fin (m+1)) (i : Fin m) : s < s.succAbove i ↔ s.val ≤ i.val := by
  have h := Fin.succAbove_lt_iff_castSucc_lt s i
  change (s.succAbove i < s ↔ i.val < s.val) at h
  constructor
  · intro h'
    exact Nat.le_of_not_gt (fun e => (not_lt_of_gt h') (h.mpr e))
  · intro h'
    exact lt_of_le_of_ne (le_of_not_gt (fun e => Nat.not_lt.mpr h' (h.mp e))) (s.succAbove_ne i).symm

private theorem inversion_shape_left (n : ℕ) (s : Fin (2*n+1)) (hs : s.val ≤ n)
    {x y : Fin (2*n+1)} (hxy : x < y) (hi : freeze s (evenSites n) y < freeze s (evenSites n) x) :
    ∃ k : Fin (2*n), x = s ∧ y = s.succAbove k ∧ s.val ≤ k.val ∧ k.val < n := by
  by_cases hx : x = s
  · subst x
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hxy.ne'
    simp only [freeze_same,freeze_skip] at hi
    exact ⟨k,rfl,rfl,(lt_skip s k).mp hxy,(sites_neg n k).mp hi⟩
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hx
  by_cases hy : y = s
  · subst y
    have hj : i.val < s.val := (Fin.succAbove_lt_iff_castSucc_lt s i).mp hxy
    simp only [freeze_same,freeze_skip] at hi
    have := (sites_pos n i).mp hi
    omega
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hy
  simp only [freeze_skip] at hi
  exact (not_lt_of_gt ((evenSites_strictMono n) (Fin.succAbove_lt_succAbove_iff.mp hxy)) hi).elim

theorem frozen_count_left (n : ℕ) (s : Fin (2*n+1)) (hs : s.val ≤ n) :
    inversionCount (freeze s (evenSites n)) = n - s.val := by
  rw [← Nat.card_Ico s.val n]
  symm
  unfold inversionCount
  let idx (k : ℕ) (hk : k ∈ Finset.Ico s.val n) : Fin (2*n) :=
    ⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (by omega)⟩
  apply Finset.card_bij (fun k hk => (s, s.succAbove (idx k hk)))
  · intro k hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Ico.mp hk
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (lt_skip s _).mpr hk1, by
      simp only [freeze_same,freeze_skip]
      exact (sites_neg n _).mpr hk2⟩
  · intro k hk l hl eq
    exact congrArg Fin.val (s.strictMono_succAbove.injective (Prod.mk.inj eq).2)
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,hv⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨k,hx,hy,h1,h2⟩ := inversion_shape_left n s hs (x := x) (y := y) hxy hv
    exact ⟨k.val, Finset.mem_Ico.mpr ⟨h1,h2⟩, Prod.ext hx.symm hy.symm⟩

private theorem inversion_shape_right (n : ℕ) (s : Fin (2*n+1)) (hs : n ≤ s.val)
    {x y : Fin (2*n+1)} (hxy : x < y) (hi : freeze s (evenSites n) y < freeze s (evenSites n) x) :
    ∃ k : Fin (2*n), x = s.succAbove k ∧ y = s ∧ n ≤ k.val ∧ k.val < s.val := by
  by_cases hy : y = s
  · subst y
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hxy.ne
    simp only [freeze_same,freeze_skip] at hi
    exact ⟨k,rfl,rfl,(sites_pos n k).mp hi,(Fin.succAbove_lt_iff_castSucc_lt s k).mp hxy⟩
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hy
  by_cases hx : x = s
  · subst x
    have hj := (lt_skip s j).mp hxy
    simp only [freeze_same,freeze_skip] at hi
    have := (sites_neg n j).mp hi
    omega
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hx
  simp only [freeze_skip] at hi
  exact (not_lt_of_gt ((evenSites_strictMono n) (Fin.succAbove_lt_succAbove_iff.mp hxy)) hi).elim

theorem frozen_count_right (n : ℕ) (s : Fin (2*n+1)) (hs : n ≤ s.val) :
    inversionCount (freeze s (evenSites n)) = s.val - n := by
  rw [← Nat.card_Ico n s.val]
  symm
  unfold inversionCount
  let idx (k : ℕ) (hk : k ∈ Finset.Ico n s.val) : Fin (2*n) :=
    ⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (by have := s.isLt; omega)⟩
  apply Finset.card_bij (fun k hk => (s.succAbove (idx k hk), s))
  · intro k hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Ico.mp hk
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (Fin.succAbove_lt_iff_castSucc_lt s _).mpr hk2, by
      simp only [freeze_same,freeze_skip]
      exact (sites_pos n _).mpr hk1⟩
  · intro k hk l hl eq
    exact congrArg Fin.val (s.strictMono_succAbove.injective (Prod.mk.inj eq).1)
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,hv⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨k,hx,hy,h1,h2⟩ := inversion_shape_right n s hs (x := x) (y := y) hxy hv
    exact ⟨k.val, Finset.mem_Ico.mpr ⟨h1,h2⟩, Prod.ext hx.symm hy.symm⟩

/-- The inversion count is the distance of the frozen label from the median. -/
theorem frozen_count (n : ℕ) (s : Fin (2*n+1)) :
    inversionCount (freeze s (evenSites n)) = (n-s.val) + (s.val-n) := by
  rcases le_total s.val n with h | h
  · rw [frozen_count_left n s h]
    omega
  · rw [frozen_count_right n s h]
    omega

theorem frozen_bound (n : ℕ) (s : Fin (2*n+1)) :
    inversionCount (freeze s (evenSites n)) ≤ n := by
  rw [frozen_count]
  have := s.isLt
  omega

/-- Each count between zero and the conjectured maximum is realized by a stable
configuration reachable under the original labeled chip-firing rule. -/
theorem all_counts_attained (n d : ℕ) (hd : d ≤ n) :
    ∃ a : Fin (2*n+1) → ℤ, Relation.ReflTransGen Fires (fun _ => 0) a ∧
      Function.Injective a ∧ inversionCount a = d := by
  let s : Fin (2*n+1) := ⟨n-d, by omega⟩
  refine ⟨freeze s (evenSites n), frozen_reachable n s, frozen_injective n s, ?_⟩
  rw [frozen_count_left n s (Nat.sub_le _ _)]
  change n-(n-d) = d
  omega

end OrderedChipFiring
