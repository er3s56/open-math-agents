import OMAReductions.R_Erdos552_erdos_552_parts_ii_R1

/-!
# Prime-power anchors for the four-cycle versus star Ramsey problem

The constructions below are integer sequences. They isolate the consequences of
Parsons' values at q² and q²+1, the bound on single-step increments, and
Boza's two-argument inequality (Theorem 6 of arXiv:2409.12770v2). The jump
count is the one used in the merged reduction for Erdős problem 552.

Desk notes 38936 and 93524 record the telescope and the comparison sequence
n + floor(sqrt n) + 1. The delayed thresholds below give the opposite
behavior and a sharp lower envelope under Boza's inequality.
-/

open Finset

namespace PrimePowerRamseyEnvelope

/-- Any prescribed length of consecutive integers can avoid all prime powers. -/
theorem prime_power_gaps (B L : ℕ) :
    ∃ a : ℕ, B < a ∧ ∀ i : ℕ, 1 ≤ i → i ≤ L → ¬IsPrimePow (a+i) := by
  let m := (B+L+3).factorial
  have hm : B+L+3 ≤ m := Nat.self_le_factorial _
  refine ⟨m^2+1, by nlinarith [Nat.one_le_pow 2 m (by omega)], ?_⟩
  intro i hi hL hpow
  let k := i+1
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hd : k ∣ m := Nat.dvd_factorial (by omega) (by dsimp [k]; omega)
  obtain ⟨u, hu⟩ := hd
  have hu0 : 0 < u := by by_contra! h; simp [show u = 0 by omega] at hu; omega
  have hprod : m^2+1+i = k * (k*u^2+1) := by rw [hu]; dsimp [k]; ring
  obtain ⟨p, e, hp, _, he⟩ := (isPrimePow_nat_iff _).mp hpow
  have heq : k*(k*u^2+1) = p^e := hprod.symm.trans he.symm
  obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hbig : 1 < k*u^2+1 := by
    have := Nat.mul_pos (by omega : 0 < k) (pow_pos hu0 2)
    omega
  obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd (by omega : k*u^2+1 ≠ 1)
  have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp
    (hr.dvd_of_dvd_pow (heq ▸ dvd_mul_of_dvd_left hrk (k*u^2+1)))
  have hsp : s = p := (Nat.prime_dvd_prime_iff_eq hs hp).mp
    (hs.dvd_of_dvd_pow (heq ▸ dvd_mul_of_dvd_right hsd k))
  subst r
  subst s
  have hbase : p ∣ k*u^2 := dvd_mul_of_dvd_left hrk _
  have hone : p ∣ 1 := (Nat.dvd_add_right hbase).mp hsd
  exact hp.not_dvd_one hone

/-- Boza's disjunction (Theorem 6 of arXiv:2409.12770v2). -/
def BozaLaw (f : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a+b ≤ f a ∨ f (a+b) ≤ a+2*b

def tri : ℕ → ℕ
  | 0 => 0
  | j+1 => tri j+j+1

theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun j => by simp only [tri]; omega

theorem tri_double (j : ℕ) : 2*tri j = j*(j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [tri]; nlinarith

theorem tri_pair (j : ℕ) : tri j + tri (j-1) = j^2 := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [Nat.add_sub_cancel, tri]
    nlinarith [tri_double j]

/-- Iteration of Boza's bound backwards from a square anchor. This implication
does not require monotonicity of the offset f(n)-n. -/
theorem triangular_lower_bounds (f : ℕ → ℕ) (hb : BozaLaw f) {q : ℕ} (hq : 2 ≤ q)
    (ha : q^2+q+1 ≤ f (q^2)) (j : ℕ) (hj : j ≤ q) :
    let n := tri (q-1) + tri j
    n+j+1 ≤ f n := by
  let base := tri (q-1)
  have hbase : 0 < base := by
    have hh := tri_mono (show 1 ≤ q-1 by omega)
    change 1 ≤ tri (q-1) at hh
    exact hh
  have down : ∀ t : ℕ, t ≤ q →
      (base+tri (q-t))+(q-t)+1 ≤ f (base+tri (q-t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      have he : base+tri q = q^2 := by simpa [base, add_comm] using tri_pair q
      simpa [he] using ha
    | succ t ih =>
      intro ht
      let k := q-(t+1)
      have he : q-t = k+1 := by dsimp [k]; omega
      have hprev := ih (by omega)
      rw [he] at hprev
      have hs : base+tri (k+1) = (base+tri k)+(k+1) := by simp only [tri]; omega
      rw [hs] at hprev
      rcases hb (base+tri k) (k+1) (by omega) (by omega) with lo | hi
      · change base+tri k+k+1 ≤ f (base+tri k)
        omega
      · omega
  simpa [show q-(q-j) = j by omega, base] using down (q-j) (by omega)

theorem anchor_exists (j : ℕ) : ∃ q : ℕ, j ≤ q ∧ IsPrimePow q := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes j
  exact ⟨p, hp, hprime.isPrimePow⟩

noncomputable def nextAnchor (j : ℕ) : ℕ := Nat.find (anchor_exists j)

theorem anchor_spec (j : ℕ) : j ≤ nextAnchor j ∧ IsPrimePow (nextAnchor j) :=
  Nat.find_spec (anchor_exists j)

theorem anchor_mono : Monotone nextAnchor := by
  intro i j hij
  exact Nat.find_min' (anchor_exists i) ⟨hij.trans (anchor_spec j).1, (anchor_spec j).2⟩

theorem next_at_anchor {q : ℕ} (hq : IsPrimePow q) : nextAnchor q = q :=
  le_antisymm (Nat.find_min' (anchor_exists q) ⟨le_rfl,hq⟩) (anchor_spec q).1

/-- A level starts as late as allowed by the next prime-power anchor and by
Boza's bound on how closely consecutive levels may start. -/
noncomputable def delayed (j : ℕ) := tri j + tri (nextAnchor j - 1)

def Spaced (T : ℕ → ℕ) : Prop := ∀ j, T j + (j+1) ≤ T (j+1)

theorem delayed_spaced : Spaced delayed := by
  intro j
  have h : tri (nextAnchor j-1) ≤ tri (nextAnchor (j+1)-1) :=
    tri_mono (Nat.sub_le_sub_right (anchor_mono (Nat.le_succ j)) 1)
  change tri j+tri (nextAnchor j-1)+(j+1) ≤
    (tri j+j+1)+tri (nextAnchor (j+1)-1)
  omega

theorem delayed_lower (j : ℕ) : j^2 ≤ delayed j := by
  rw [← tri_pair j]
  exact Nat.add_le_add_left (tri_mono (Nat.sub_le_sub_right (anchor_spec j).1 1)) _

theorem delayed_anchor {q : ℕ} (hq : IsPrimePow q) : delayed q = q^2 := by
  rw [delayed, next_at_anchor hq, tri_pair]

theorem spaced_mono {T : ℕ → ℕ} (hs : Spaced T) : Monotone T :=
  monotone_nat_of_le_succ fun j => by have := hs j; omega

theorem spaced_id_le {T : ℕ → ℕ} (hs : Spaced T) (j : ℕ) : j ≤ T j := by
  induction j with
  | zero => omega
  | succ j ih => have := hs j; omega

/-- Invert the increasing sequence of threshold positions. -/
def level (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((range (n+1)).filter (fun j => T j ≤ n)).sup id

theorem le_level_iff {T : ℕ → ℕ} (hs : Spaced T) {j n : ℕ} (hj : 0 < j) :
    j ≤ level T n ↔ T j ≤ n := by
  constructor
  · intro h
    by_contra! bad
    have hlt : level T n ≤ j-1 := by
      apply Finset.sup_le
      intro i hi
      have hip := (Finset.mem_filter.mp hi).2
      by_contra! hh
      change j-1 < i at hh
      have := spaced_mono hs (show j ≤ i by omega)
      omega
    omega
  · intro ht
    have hij := spaced_id_le hs j
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht⟩)

theorem level_step {T : ℕ → ℕ} (hs : Spaced T) (n : ℕ) :
    level T n ≤ level T (n+1) ∧ level T (n+1) ≤ level T n+1 := by
  constructor
  · by_cases h : level T n = 0
    · omega
    · apply (le_level_iff hs (by omega : 0 < level T n)).mpr
      have := (le_level_iff hs (by omega : 0 < level T n)).mp le_rfl
      omega
  · by_contra! hh
    have hhi := (le_level_iff hs (n:=n+1) (by omega : 0 < level T n+2)).mp (by omega)
    have hlo := hs (level T n+1)
    change T (level T n+1)+(level T n+2) ≤ T (level T n+2) at hlo
    have : level T n+1 ≤ level T n :=
      (le_level_iff hs (n:=n) (by omega : 0 < level T n+1)).mpr (by omega)
    omega

def sequence (T : ℕ → ℕ) (n : ℕ) := n + level T n + 1

theorem sequence_step {T : ℕ → ℕ} (hs : Spaced T) (n : ℕ) :
    sequence T n+1 ≤ sequence T (n+1) ∧ sequence T (n+1) ≤ sequence T n+2 := by
  obtain ⟨lo,hi⟩ := level_step hs n
  simp only [sequence]
  omega

theorem sequence_boza {T : ℕ → ℕ} (hs : Spaced T) : BozaLaw (sequence T) := by
  intro a b _ _
  by_cases h : a+b ≤ sequence T a
  · exact Or.inl h
  apply Or.inr
  change ¬a+b ≤ a+level T a+1 at h
  change a+b+level T (a+b)+1 ≤ a+2*b
  by_contra! bad
  have hb : 0 < b-1 := by omega
  have early : ¬T (b-1) ≤ a := fun hv => by
    have := (le_level_iff hs hb).mpr hv
    omega
  have late := (le_level_iff hs (n:=a+b) (by omega : 0 < b)).mp (by omega)
  have spaced := hs (b-1)
  rw [show b-1+1 = b by omega] at spaced
  omega

theorem level_le_sqrt {T : ℕ → ℕ} (hs : Spaced T) (ht : ∀ j, j^2 ≤ T j) (n : ℕ) :
    level T n ≤ n.sqrt := by
  by_cases hz : level T n = 0
  · omega
  · have hi := (le_level_iff hs (by omega : 0 < level T n)).mp le_rfl
    apply Nat.le_sqrt.mpr
    simpa [pow_two] using (ht (level T n)).trans hi

theorem sequence_anchor {T : ℕ → ℕ} (hs : Spaced T) (ht : ∀ j, j^2 ≤ T j)
    {q : ℕ} (hq : IsPrimePow q) (ha : T q = q^2) :
    sequence T (q^2) = q^2+q+1 ∧ sequence T (q^2+1) = (q^2+1)+q+1 := by
  have hq1 := hq.one_lt
  have lo : q ≤ level T (q^2) := (le_level_iff hs (by omega)).mpr ha.le
  have mon := (level_step hs (q^2)).1
  have hi : level T (q^2+1) ≤ q := by
    by_contra! hh
    have e := (le_level_iff hs (n:=q^2+1) (by omega : 0 < q+1)).mp hh
    have := ht (q+1)
    nlinarith
  simp only [sequence]
  omega

/-- The delayed sequence is the pointwise least one in its class: Boza's
inequality propagates from the next anchor back to the delayed threshold. -/
theorem delayed_minimal (g : ℕ → ℕ) (hg : Monotone g)
    (hb : BozaLaw (fun n => n+g n+1)) (ha : ∀ q, IsPrimePow q → q ≤ g (q^2))
    (n : ℕ) : level delayed n ≤ g n := by
  let j := level delayed n
  change j ≤ g n
  by_cases hz : j = 0
  · omega
  · let q := nextAnchor j
    obtain ⟨hjq, hprime⟩ := anchor_spec j
    have hq : 2 ≤ q := hprime.one_lt
    have hh : q^2+q+1 ≤ q^2+g (q^2)+1 := by have := ha q hprime; omega
    have ladder := triangular_lower_bounds (fun x => x+g x+1) hb hq hh j hjq
    have he : tri (q-1)+tri j = delayed j := by simp [delayed, q, add_comm]
    change tri (q-1)+tri j+j+1 ≤ tri (q-1)+tri j+g (tri (q-1)+tri j)+1 at ladder
    rw [he] at ladder
    have htime : delayed j ≤ n :=
      (le_level_iff delayed_spaced (by omega : 0 < j)).mp le_rfl
    have := hg htime
    omega

def DeepDeficit (f : ℕ → ℕ) : Prop := ∀ K B : ℕ,
  ∃ n : ℕ, B < n ∧ f n + K ≤ n+n.sqrt

/-- The exact unsigned counts on the two sides of the project's H3. -/
def JumpCondition (f : ℕ → ℕ) : Prop := ∀ K B : ℕ, ∃ n p : ℕ,
  B < n ∧ p.Prime ∧ n ≤ p^2 ∧ (∀ r : ℕ, r.Prime → n ≤ r^2 → p ≤ r) ∧
  ((Ico n (p^2)).filter (fun i => f (i+1) = f i)).card + p + K + 1 ≤
    ((Ico n (p^2)).filter (fun i => f (i+1) = f i+2)).card + n.sqrt

open SimpleGraph in
theorem project_condition :
    JumpCondition (fun n : ℕ => graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 1) (Fin n))) ↔ OMA.R_Erdos552_erdos_552_parts_ii_R1.H3 :=
  Iff.rfl

theorem jumps_iff (f : ℕ → ℕ)
    (hs : ∀ i, 1 ≤ i → f i ≤ f (i+1) ∧ f (i+1) ≤ f i+2)
    (ha : ∀ p : ℕ, p.Prime → f (p^2) = p^2+p+1) :
    JumpCondition f ↔ DeepDeficit f := by
  constructor
  · intro h K B
    obtain ⟨n,p,hn,hp,hu,_,gain⟩ := h K B
    have eqn := OMA.R_Erdos552_erdos_552_parts_ii_R1.count_jumps f n (p^2) (by omega) hu hs
    rw [ha p hp] at eqn
    exact ⟨n,hn,by omega⟩
  · intro h K B
    obtain ⟨n,hn,small⟩ := h K B
    have existp : ∃ p : ℕ, p.Prime ∧ n ≤ p^2 := by
      obtain ⟨p,hnp,hp⟩ := Nat.exists_infinite_primes n
      exact ⟨p,hp,by nlinarith [Nat.mul_le_mul_left p hp.one_le]⟩
    let p := Nat.find existp
    obtain ⟨hp,hu⟩ := Nat.find_spec existp
    refine ⟨n,p,hn,hp,hu,fun r hr hnr => Nat.find_min' existp ⟨hr,hnr⟩,?_⟩
    have eqn := OMA.R_Erdos552_erdos_552_parts_ii_R1.count_jumps f n (p^2) (by omega) hu hs
    rw [ha p hp] at eqn
    omega

theorem delayed_deep : DeepDeficit (sequence delayed) := by
  intro K B
  let k := K+1
  obtain ⟨a,ha,gap⟩ := prime_power_gaps (B+1) (2*k+1)
  let r := nextAnchor (a+1)
  obtain ⟨hle,hp⟩ := anchor_spec (a+1)
  have hfar : a+2*k+2 ≤ r := by
    by_contra! close
    have h1 : 1 ≤ r-a := by dsimp [r]; omega
    have h2 : r-a ≤ 2*k+1 := by omega
    have hg := gap (r-a) h1 h2
    have he : a+(r-a) = r := by omega
    rw [he] at hg
    exact hg hp
  have htri := tri_mono (show a+2*k+1 ≤ r-1 by omega)
  have htime : (a+k)^2 < delayed (a+1) := by
    change (a+k)^2 < tri (a+1) + tri (r-1)
    nlinarith [tri_double (a+1), tri_double (a+2*k+1)]
  have hroot : level delayed ((a+k)^2) ≤ a := by
    by_contra! high
    have := (le_level_iff delayed_spaced (n:=(a+k)^2) (by omega : 0 < a+1)).mp high
    omega
  refine ⟨(a+k)^2, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_left (a+k) (by omega : 1 ≤ a+k)]
  · rw [sequence, Nat.sqrt_eq']
    dsimp [k] at *
    omega

def ordinary (j : ℕ) := j^2

theorem ordinary_spaced : Spaced ordinary := by
  intro j
  simp only [ordinary]
  nlinarith

theorem ordinary_level (n : ℕ) : level ordinary n = n.sqrt := by
  apply le_antisymm (level_le_sqrt ordinary_spaced (fun _ => le_rfl) n)
  by_cases hz : n.sqrt = 0
  · omega
  · apply (le_level_iff ordinary_spaced (by omega)).mpr
    simpa [ordinary, pow_two] using Nat.sqrt_le n

theorem ordinary_not_deep : ¬DeepDeficit (sequence ordinary) := by
  intro h
  obtain ⟨n,_,hn⟩ := h 0 0
  simp [sequence, ordinary_level] at hn

/-- Both sequences satisfy the two Parsons anchor families, Boza's
two-argument inequality, and the stronger restriction that every increment
is one or two. Their values even satisfy a common square-root upper bound. -/
def Constraints (f : ℕ → ℕ) : Prop :=
  BozaLaw f ∧ (∀ n, f n+1 ≤ f (n+1) ∧ f (n+1) ≤ f n+2) ∧
  (∀ q : ℕ, IsPrimePow q → f (q^2) = q^2+q+1 ∧ f (q^2+1) = (q^2+1)+q+1) ∧
  (∀ n : ℕ, f n ≤ n+n.sqrt+1)

theorem sequence_constraints {T : ℕ → ℕ} (hs : Spaced T) (ht : ∀ j, j^2 ≤ T j)
    (ha : ∀ q, IsPrimePow q → T q = q^2) : Constraints (sequence T) := by
  refine ⟨sequence_boza hs, sequence_step hs,
    fun q hq => sequence_anchor hs ht hq (ha q hq), ?_⟩
  intro n
  have h := level_le_sqrt hs ht n
  simp only [sequence]
  omega

theorem opposite_jump_behavior :
    ∃ f g : ℕ → ℕ, Constraints f ∧ Constraints g ∧ JumpCondition f ∧ ¬JumpCondition g := by
  have hf := sequence_constraints delayed_spaced delayed_lower (fun _ hq => delayed_anchor hq)
  have hg := sequence_constraints ordinary_spaced (fun _ => le_rfl) (fun _ _ => rfl)
  have equiv (f : ℕ → ℕ) (h : Constraints f) : JumpCondition f ↔ DeepDeficit f :=
    jumps_iff f (fun n _ => ⟨by have := (h.2.1 n).1; omega, (h.2.1 n).2⟩)
      (fun p hp => (h.2.2.1 p hp.isPrimePow).1)
  exact ⟨_,_,hf,hg,(equiv _ hf).mpr delayed_deep, fun h => ordinary_not_deep ((equiv _ hg).mp h)⟩

end PrimePowerRamseyEnvelope
