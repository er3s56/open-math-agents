import OMAStatements.S_oeis_a372032

/-!
# Delayed XOR partners in the greedy sequence A372032

The pivot at step `k` is the OEIS term with index `k+1`. If a positive
number `m` never occurs, each pivot whose XOR partner with `m` is still
unused forces a new greedy choice strictly between 1 and `m`.
The definitions `terms`, `choose`, and `a` below come from the project's
original statement for https://oeis.org/A372032.
-/

namespace A372032

open OMA.S_oeis_a372032

noncomputable abbrev pivot (k : ℕ) : ℕ := (terms k).getD k 0
noncomputable abbrev pick (k : ℕ) : ℕ := choose (terms k) (k + 1)

def values : Set ℕ := Set.range (fun k : ℕ ↦ a (k + 1))

private def allowed (L : List ℕ) (t m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ 0 < m ^^^ t ∧ (m ^^^ t) ∉ L ∧ m ^^^ t ≠ m

private theorem twice (x t : ℕ) : (x ^^^ t) ^^^ t = x := by simp

private theorem changes (m t : ℕ) (ht : 0 < t) : m ^^^ t ≠ m := by
  intro he
  have : t = 0 := calc
    t = m ^^^ (m ^^^ t) := by simp
    _ = m ^^^ m := by rw [he]
    _ = 0 := Nat.xor_self _
  omega

private theorem exists_allowed (L : List ℕ) (t : ℕ) (ht : 0 < t) :
    ∃ m, allowed L t m := by
  let used := insert 0 L.toFinset
  let forbidden := used ∪ used.image (fun x ↦ x ^^^ t)
  obtain ⟨m, hm⟩ := forbidden.finite_toSet.exists_notMem
  have h1 : m ∉ used := fun h ↦ hm (Finset.mem_union_left _ h)
  have h2 : m ^^^ t ∉ used := fun h ↦
    hm (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m ^^^ t, h, twice m t⟩))
  simp only [used, Finset.mem_insert, List.mem_toFinset, not_or] at h1 h2
  exact ⟨m, Nat.pos_of_ne_zero h1.1, h1.2, Nat.pos_of_ne_zero h2.1, h2.2, changes m t ht⟩

private theorem succ_terms (k : ℕ) :
    terms (k + 1) = terms k ++ [pick k, pick k ^^^ pivot k] := rfl

private theorem length_terms (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [succ_terms]; simp [ih]; omega

private theorem mem_later {k j x : ℕ} (h : k ≤ j) (hx : x ∈ terms k) : x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_append_left _ ih

private theorem pivot_mem (k : ℕ) : pivot k ∈ terms k := by
  have h : k < (terms k).length := by rw [length_terms]; omega
  rw [pivot, List.getD_eq_getElem _ 0 h]
  exact List.getElem_mem h

private theorem pick_good_of {k : ℕ} (ht : 0 < pivot k) :
    allowed (terms k) (pivot k) (pick k) := by
  apply Nat.sInf_mem (s := {m | allowed (terms k) (pivot k) m})
  exact exists_allowed _ _ ht

private theorem terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    have hg := pick_good_of (ih (pivot k) (pivot_mem k))
    intro x hx
    rw [succ_terms, List.mem_append, List.mem_cons, List.mem_singleton] at hx
    rcases hx with hx | rfl | rfl
    · exact ih _ hx
    · exact hg.1
    · exact hg.2.2.1

private theorem pick_good (k : ℕ) : allowed (terms k) (pivot k) (pick k) :=
  pick_good_of (terms_pos k _ (pivot_mem k))

private theorem pick_mem (k : ℕ) : pick k ∈ terms (k + 1) := by simp [succ_terms]

private theorem pick_injective : Function.Injective pick := by
  have hne {i j : ℕ} (h : i < j) : pick i ≠ pick j := by
    intro heq
    exact (pick_good j).2.1 (heq ▸ mem_later h (pick_mem i))
  intro i j heq
  rcases lt_trichotomy i j with h | h | h
  · exact (hne h heq).elim
  · exact h
  · exact (hne h heq.symm).elim

private theorem entry_stable {i k j : ℕ} (h : k ≤ j) (hi : i < (terms k).length) :
    (terms j).getD i 0 = (terms k).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [succ_terms, List.getD_append, ih]
    rw [length_terms] at hi ⊢
    omega

theorem pivot_eq_a (k : ℕ) : pivot k = a (k + 1) := by
  change (terms k).getD k 0 = (terms (k + 1)).getD ((k + 1) - 1) 0
  rw [Nat.add_sub_cancel, entry_stable (Nat.le_succ k) (by rw [length_terms]; omega)]

private theorem pivot_in_values (k : ℕ) : pivot k ∈ values := ⟨k, (pivot_eq_a k).symm⟩

theorem prefix_in_values {k x : ℕ} (hx : x ∈ terms k) : x ∈ values := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i, ?_⟩
  change a (i + 1) = x
  rw [← pivot_eq_a]
  have hii : i < (terms i).length := by rw [length_terms]; omega
  calc
    pivot i = (terms (max k i)).getD i 0 := (entry_stable (le_max_right k i) hii).symm
    _ = (terms k).getD i 0 := entry_stable (le_max_left k i) hi
    _ = x := (List.getD_eq_getElem _ 0 hi).trans hxi

/-- Steps where the translate of the pivot by m is absent from the old prefix. -/
def delayed (m : ℕ) : Set ℕ := {k | m ^^^ pivot k ∉ terms k}

private theorem small_pick_at {m k : ℕ} (hm : 0 < m) (hmiss : m ∉ terms (k + 1))
    (hd : k ∈ delayed m) : pick k ∈ Finset.Ico 2 m := by
  have hmp : m ≠ pivot k := fun h ↦ hmiss (h ▸ mem_later (Nat.le_succ k) (pivot_mem k))
  have hx : 0 < m ^^^ pivot k := by
    apply Nat.pos_of_ne_zero
    intro h
    apply hmp
    calc
      m = (m ^^^ pivot k) ^^^ pivot k := (twice m (pivot k)).symm
      _ = pivot k := by rw [h, Nat.zero_xor]
  have hgood : allowed (terms k) (pivot k) m :=
    ⟨hm, fun hv ↦ hmiss (mem_later (Nat.le_succ k) hv), hx, hd,
      changes _ _ (terms_pos k _ (pivot_mem k))⟩
  have hle : pick k ≤ m := Nat.sInf_le (s := {z | allowed (terms k) (pivot k) z}) hgood
  have hm' : pick k ≠ m := fun h ↦ hmiss (h ▸ pick_mem k)
  have h1 : (1 : ℕ) ∈ terms k := mem_later (Nat.zero_le k) (by simp [terms])
  have hp1 : pick k ≠ 1 := fun h ↦ (pick_good k).2.1 (h ▸ h1)
  have hp0 := (pick_good k).1
  exact Finset.mem_Ico.mpr ⟨by omega, lt_of_le_of_ne hle hm'⟩

private theorem small_pick {m k : ℕ} (hm : 0 < m) (hmiss : m ∉ values)
    (hd : k ∈ delayed m) : pick k ∈ Finset.Ico 2 m :=
  small_pick_at hm (fun hv ↦ hmiss (prefix_in_values hv)) hd

/-- Every delayed partner charges a different even-position output in [2,m). -/
theorem delayed_finite {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    (delayed m).Finite := by
  have h := (Finset.Ico 2 m).finite_toSet.preimage pick_injective.injOn
  exact h.subset (fun _ hx ↦ small_pick hm hmiss hx)

private theorem card_picks {m : ℕ} (s : Finset ℕ)
    (hs : ∀ k ∈ s, pick k ∈ Finset.Ico 2 m) : s.card ≤ m - 2 := by
  have hsub : s.image pick ⊆ Finset.Ico 2 m := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hs k hk
  calc
    s.card = (s.image pick).card := (Finset.card_image_of_injective _ pick_injective).symm
    _ ≤ (Finset.Ico 2 m).card := Finset.card_le_card hsub
    _ = m - 2 := Nat.card_Ico _ _

theorem delayed_card_le {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values)
    (s : Finset ℕ) (hs : ∀ k ∈ s, k ∈ delayed m) : s.card ≤ m - 2 :=
  card_picks s (fun k hk ↦ small_pick hm hmiss (hs k hk))

/-- A finite certificate for the occurrence of m by a specified prefix. -/
theorem forced_by_prefix {m K : ℕ} (hm : 0 < m) (s : Finset ℕ)
    (hs : ∀ k ∈ s, k < K ∧ k ∈ delayed m) (hc : m - 2 < s.card) : m ∈ terms K := by
  by_contra hmiss
  apply hc.not_ge
  apply card_picks s
  intro k hk
  obtain ⟨hkK, hd⟩ := hs k hk
  exact small_pick_at hm (fun hv ↦ hmiss (mem_later hkK hv)) hd

/-- At most m-2 values that occur have a permanently absent m-XOR partner. -/
theorem missing_partners {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    ∃ E : Finset ℕ, E.card ≤ m - 2 ∧
      ∀ x ∈ values, x ∉ E → m ^^^ x ∈ values := by
  classical
  let d := (delayed_finite hm hmiss).toFinset
  have hd (k : ℕ) : k ∈ d ↔ k ∈ delayed m := Set.Finite.mem_toFinset _
  refine ⟨d.image pivot, Finset.card_image_le.trans (delayed_card_le hm hmiss d
    (fun k hk ↦ (hd k).mp hk)), ?_⟩
  rintro x ⟨k, hx⟩ hnot
  have he : pivot k = x := (pivot_eq_a k).trans hx
  by_contra hbad
  have hk : k ∈ delayed m := fun h ↦ hbad (he ▸ prefix_in_values h)
  exact hnot (Finset.mem_image.mpr ⟨k, (hd k).mpr hk, he⟩)

/-- Outside at most 2(m-2) points, toggling a missing value preserves membership
in the range in both directions. -/
theorem xor_preserves_outside_finite {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    ∃ F : Finset ℕ, F.card ≤ 2 * (m - 2) ∧
      ∀ x ∉ F, (x ∈ values ↔ m ^^^ x ∈ values) := by
  classical
  obtain ⟨E, hE, he⟩ := missing_partners hm hmiss
  refine ⟨E ∪ E.image (fun x ↦ m ^^^ x), ?_, ?_⟩
  · have him : (E.image (fun x ↦ m ^^^ x)).card ≤ E.card := Finset.card_image_le
    have hun := Finset.card_union_le E (E.image (fun x ↦ m ^^^ x))
    omega
  · intro x hx
    have hne : x ∉ E := fun h ↦ hx (Finset.mem_union_left _ h)
    have hnx : m ^^^ x ∉ E := fun h ↦ hx (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨m ^^^ x, h, by simp⟩))
    exact ⟨fun h ↦ he x h hne, fun h ↦ by simpa using he (m ^^^ x) h hnx⟩

/-- The dyadic occurrence result observed and previously checked by RoaringRagnar
in team note 664929. This argument only needs the fact of occurrence:
if B were absent, all entries would stay below B, contradicting injectivity
of the greedy picks. -/
theorem powers_in_values (e : ℕ) : 2 ^ e ∈ values := by
  cases e with
  | zero => exact prefix_in_values (k := 0) (by simp [terms])
  | succ e =>
    let B := 2 ^ (e + 1)
    have hB : 1 < B := by
      have hp : 0 < 2 ^ e := by positivity
      dsimp [B]
      rw [pow_succ]
      omega
    change B ∈ values
    by_contra hmiss
    have below (k : ℕ) : ∀ x ∈ terms k, x < B := by
      induction k with
      | zero => simpa [terms] using hB
      | succ k ih =>
        have ht : pivot k < B := ih _ (pivot_mem k)
        have hpartner : B ≤ B ^^^ pivot k := by
          by_contra! hh
          have hc : (B ^^^ pivot k) ^^^ pivot k < B := Nat.xor_lt_two_pow hh ht
          simp only [twice, lt_self_iff_false] at hc
        have hallowed : allowed (terms k) (pivot k) B :=
          ⟨by omega, fun hb ↦ hmiss (prefix_in_values hb), by omega,
            fun hb ↦ (ih _ hb).not_ge hpartner, changes _ _ (terms_pos k _ (pivot_mem k))⟩
        have hle : pick k ≤ B := Nat.sInf_le (s := {z | allowed (terms k) (pivot k) z}) hallowed
        have hlt : pick k < B := lt_of_le_of_ne hle
          (fun h ↦ hmiss (h ▸ prefix_in_values (pick_mem k)))
        intro x hx
        rw [succ_terms, List.mem_append, List.mem_cons, List.mem_singleton] at hx
        rcases hx with hx | rfl | rfl
        · exact ih _ hx
        · exact hlt
        · exact Nat.xor_lt_two_pow hlt ht
    have hinf := Set.infinite_range_of_injective pick_injective
    apply hinf
    apply (Finset.range B).finite_toSet.subset
    rintro _ ⟨k, rfl⟩
    exact Finset.mem_range.mpr (below (k + 1) _ (pick_mem k))

/-- A missing value has at most m-2 missing translates along *all* powers of
two. For 2^e > m, this translate is the ordinary integer 2^e + m. -/
theorem missing_dyadic_partners {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values)
    (s : Finset ℕ) (hs : ∀ e ∈ s, m ^^^ 2 ^ e ∉ values) : s.card ≤ m - 2 := by
  classical
  obtain ⟨E, hE, he⟩ := missing_partners hm hmiss
  have hsub : s.image (fun e ↦ 2 ^ e) ⊆ E := by
    intro y hy
    obtain ⟨e, hes, rfl⟩ := Finset.mem_image.mp hy
    by_contra hne
    exact hs e hes (he _ (powers_in_values e) hne)
  have hinj : Function.Injective (fun e : ℕ ↦ (2 : ℕ) ^ e) :=
    fun _ _ hh ↦ (Nat.pow_right_inj (by decide : 1 < 2)).mp hh
  calc
    s.card = (s.image (fun e ↦ 2 ^ e)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ E.card := Finset.card_le_card hsub
    _ ≤ m - 2 := hE

theorem xor_large_power {m e : ℕ} (h : m < 2 ^ e) : m ^^^ 2 ^ e = 2 ^ e + m := by
  have hp : 0 < 2 ^ e := by positivity
  have hq : (m ^^^ 2 ^ e) / 2 ^ e = 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt h, Nat.div_self hp, Nat.zero_xor]
  have hr : (m ^^^ 2 ^ e) % 2 ^ e = m := by
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt h, Nat.mod_self, Nat.xor_zero]
  have hd := Nat.mod_add_div (m ^^^ 2 ^ e) (2 ^ e)
  rw [hq, hr, Nat.mul_one, Nat.add_comm] at hd
  exact hd.symm

/-- Every permanently missing value has all sufficiently large ordinary
dyadic translates in the actual range. -/
theorem eventual_dyadic_translates {m : ℕ} (hm : 0 < m) (hmiss : m ∉ values) :
    ∃ B : ℕ, ∀ e ≥ B, 2 ^ e + m ∈ values := by
  classical
  obtain ⟨E, _, he⟩ := missing_partners hm hmiss
  refine ⟨max m (E.sup id), ?_⟩
  intro e hB
  have hp : e < 2 ^ e := Nat.lt_two_pow_self
  have hme : m < 2 ^ e := ((le_max_left _ _).trans hB).trans_lt hp
  have hEe : E.sup id < 2 ^ e := ((le_max_right _ _).trans hB).trans_lt hp
  have hn : 2 ^ e ∉ E := fun hv ↦ hEe.not_ge (Finset.le_sup (f := id) hv)
  exact xor_large_power hme ▸ he _ (powers_in_values e) hn

/-- Any finite collection of missing values occurs simultaneously in all
sufficiently far dyadic translates. -/
theorem finite_pattern_of_holes (H : Finset ℕ) (hH : ∀ m ∈ H, 0 < m ∧ m ∉ values) :
    ∃ B : ℕ, ∀ e ≥ B, ∀ m ∈ H, 2 ^ e + m ∈ values := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert m H hm ih =>
    have hm' := hH m (Finset.mem_insert_self _ _)
    obtain ⟨B₁, h₁⟩ := eventual_dyadic_translates hm'.1 hm'.2
    obtain ⟨B₂, h₂⟩ := ih (fun x hx ↦ hH x (Finset.mem_insert_of_mem hx))
    refine ⟨max B₁ B₂, ?_⟩
    intro e he x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h₁ e ((le_max_left _ _).trans he)
    · exact h₂ e ((le_max_right _ _).trans he) _ hx

end A372032
