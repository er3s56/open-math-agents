import Mathlib

/-! Modular witnesses for the two counting obstructions in OEIS A397501. -/

namespace PascalModularPartitions

open Finset

def weight (M n : ℕ) (s : Finset ℕ) : ZMod M := ∑ k ∈ s, (n.choose k : ZMod M)

private theorem divides_next_choose {M K n k : ℕ}
    (h : M * K.factorial ∣ n + 1) (hk : k + 1 ≤ K) :
    M ∣ (n + 1).choose (k + 1) := by
  obtain ⟨s, hs⟩ := Nat.dvd_factorial (Nat.succ_pos k) hk
  obtain ⟨t, ht⟩ := h
  refine ⟨s * t * n.choose k, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [← Nat.add_one_mul_choose_eq, ht, hs]
  ring

/-- Every fixed initial segment of rows just before a multiple of M times a
factorial is alternating modulo M. No primality assumption is needed. -/
theorem initial_alternation {M K n : ℕ} (h : M * K.factorial ∣ n + 1)
    (k : ℕ) (hk : k ≤ K) : (n.choose k : ZMod M) = (-1 : ZMod M)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 (divides_next_choose h hk)
    rw [Nat.choose_succ_succ, Nat.cast_add] at hz
    rw [pow_succ, ← ih (by omega)]
    linear_combination hz

def evenBlock (r j : ℕ) : Finset ℕ :=
  (range r).image (fun t => 2 * (j * r + t))

private theorem evenBlock_nonempty {r : ℕ} (hr : 0 < r) (j : ℕ) :
    (evenBlock r j).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_range.mpr hr : 0 ∈ range r)⟩

private theorem evenBlock_disjoint {r i j : ℕ} (hij : i ≠ j) :
    Disjoint (evenBlock r i) (evenBlock r j) := by
  apply disjoint_left.mpr
  intro x hxi hxj
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hxi
  obtain ⟨t, ht, he⟩ := mem_image.mp hxj
  simp only [mem_range] at hs ht
  rcases lt_or_gt_of_ne hij with h | h
  · have h' := Nat.mul_le_mul_right r (show i + 1 ≤ j from h)
    rw [Nat.add_mul, one_mul] at h'
    omega
  · have h' := Nat.mul_le_mul_right r (show j + 1 ≤ i from h)
    rw [Nat.add_mul, one_mul] at h'
    omega

private theorem evenBlock_card (r j : ℕ) : (evenBlock r j).card = r := by
  rw [evenBlock, card_image_of_injective, card_range]
  intro x y h
  change 2 * (j * r + x) = 2 * (j * r + y) at h
  omega

/-- The row may be chosen before the requested residue. Any desired number
of disjoint nonempty subsets of its first half attain any chosen residue. -/
theorem arbitrarily_many_modular_subsets (M g B : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, B ≤ n ∧ Odd n ∧ ∀ w : ℕ, ∃ S : Fin g → Finset ℕ,
      (∀ j, (S j).Nonempty ∧ S j ⊆ range (n / 2 + 1) ∧ weight M n (S j) = (w : ZMod M)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) := by
  let K := 4 * g * M + 4
  let period := M * K.factorial
  have hperiod : 0 < period := Nat.mul_pos hM (Nat.factorial_pos _)
  let v := (B + K + 2) * period
  have hv : B + K + 2 ≤ v := by
    calc B + K + 2 = (B + K + 2) * 1 := by simp
         _ ≤ v := Nat.mul_le_mul_left _ hperiod
  let n := 2 * v - 1
  have hn : n + 1 = 2 * v := by dsimp [n]; omega
  have hd : M * K.factorial ∣ n + 1 := by
    rw [hn]
    exact ⟨2 * (B + K + 2), by dsimp [v, period]; ring⟩
  have hbound : K ≤ n / 2 := by dsimp [n]; omega
  refine ⟨n, by dsimp [n]; omega, ⟨v - 1, by dsimp [n]; omega⟩, ?_⟩
  intro w
  let r := w % M + M
  have hr : 0 < r := by dsimp [r]; omega
  have hr' : r ≤ 2 * M := by have := Nat.mod_lt w hM; dsimp [r]; omega
  have hrM : (r : ZMod M) = (w : ZMod M) := by simp [r]
  have limit : 2 * (g * r) ≤ K := by
    calc 2 * (g * r) ≤ 2 * (g * (2 * M)) :=
           Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr')
         _ = 4 * g * M := by ring
         _ ≤ K := by dsimp [K]; omega
  have hb (j : Fin g) {t : ℕ} (ht : t < r) : 2 * (j.val * r + t) ≤ K := by
    have h' := Nat.mul_le_mul_right r (show j.val + 1 ≤ g from j.isLt)
    rw [Nat.add_mul, one_mul] at h'
    omega
  refine ⟨fun j => evenBlock r j.val, ?_, fun i j hij =>
    evenBlock_disjoint (fun h => hij (Fin.ext h))⟩
  intro j
  refine ⟨evenBlock_nonempty hr _, ?_, ?_⟩
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (by have := hb j (mem_range.mp ht); omega)
  · calc weight M n (evenBlock r j.val)
        = ∑ _k ∈ evenBlock r j.val, (1 : ZMod M) := by
            apply sum_congr rfl
            intro k hk
            obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
            rw [initial_alternation hd _ (hb j (mem_range.mp ht)), pow_mul]
            norm_num
         _ = (w : ZMod M) := by simp [evenBlock_card, hrM]

/-- Any fixed modulus, or any fixed finite collection of moduli via their
product, admits full equal-weight dyadic partitions on arbitrarily large
odd rows. Equality here is in the residue ring. -/
theorem arbitrarily_large_modular_partitions (M d B : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, B ≤ n ∧ d ≤ n ∧ Odd n ∧
      ∃ P : Finpartition (range (n + 1)), P.parts.card = 2^d ∧
        ∀ s ∈ P.parts, weight M n s = (2 : ZMod M)^(n-d) := by
  classical
  let g := 2^d - 1
  have hg : g + 1 = 2^d := by
    have : 0 < 2^d := pow_pos (by decide) _
    dsimp [g]
    omega
  obtain ⟨n, hn, ho, h⟩ := arbitrarily_many_modular_subsets M g (B + d + 2) hM
  let w := 2^(n-d)
  obtain ⟨S, hS, hDis⟩ := h w
  let R := range (n + 1)
  let T := univ.image S
  let U := univ.biUnion S
  let V := R \ U
  have hSU (j : Fin g) : S j ⊆ U := fun _ hx => mem_biUnion.mpr ⟨j, mem_univ _, hx⟩
  have hUR : U ⊆ R := by
    intro x hx
    obtain ⟨j, _, hx⟩ := mem_biUnion.mp hx
    have := mem_range.mp ((hS j).2.1 hx)
    exact mem_range.mpr (by omega)
  have hnV : n ∈ V := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (by omega), ?_⟩
    intro he
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
    have := mem_range.mp ((hS j).2.1 hj)
    omega
  have hVT : V ∉ T := by
    rintro he
    obtain ⟨j, _, hEq⟩ := mem_image.mp he
    exact (mem_sdiff.mp hnV).2 (hSU j (hEq ▸ hnV))
  have hinj : Function.Injective S := by
    intro i j he
    by_contra hij
    obtain ⟨k, hk⟩ := (hS i).1
    exact disjoint_left.mp (hDis hij) hk (he ▸ hk)
  let P : Finpartition R := Finpartition.ofExistsUnique (insert V T) (by
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact sdiff_subset
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hs
      exact (hSU j).trans hUR) (by
    intro k hk
    by_cases hIn : k ∈ U
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hIn
      refine ⟨S i, ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)), hi⟩, ?_⟩
      intro t ht
      rcases mem_insert.mp ht.1 with rfl | htT
      · exact False.elim ((mem_sdiff.mp ht.2).2 hIn)
      · obtain ⟨j, _, rfl⟩ := mem_image.mp htT
        by_contra he
        exact disjoint_left.mp (hDis (fun hji => he (congrArg S hji))) ht.2 hi
    · refine ⟨V, ⟨mem_insert_self _ _, mem_sdiff.mpr ⟨hk, hIn⟩⟩, ?_⟩
      intro t ht
      rcases mem_insert.mp ht.1 with he | htT
      · exact he
      · obtain ⟨j, _, rfl⟩ := mem_image.mp htT
        exact False.elim (hIn (hSU j ht.2))) (by
    intro he
    rcases mem_insert.mp he with he | he
    · exact (show V.Nonempty from ⟨n, hnV⟩).ne_empty he.symm
    · obtain ⟨j, _, he⟩ := mem_image.mp he
      exact (hS j).1.ne_empty he)
  have hparts : P.parts = insert V T := rfl
  have hU : weight M n U = (g : ZMod M) * (w : ZMod M) := by
    unfold weight
    rw [show U = univ.biUnion S from rfl, sum_biUnion (fun i _ j _ hij => hDis hij)]
    calc (∑ j : Fin g, ∑ k ∈ S j, (n.choose k : ZMod M))
          = ∑ _j : Fin g, (w : ZMod M) := sum_congr rfl (fun j _ => (hS j).2.2)
         _ = _ := by simp
  have hR : weight M n R = ((g : ZMod M) + 1) * (w : ZMod M) := by
    unfold weight R w
    rw [← Nat.cast_sum, Nat.sum_range_choose, ← Nat.cast_add_one, hg]
    push_cast
    rw [← pow_add, show d + (n - d) = n by omega]
  have hsum := sum_sdiff (f := fun k => (n.choose k : ZMod M)) hUR
  change weight M n V + weight M n U = weight M n R at hsum
  rw [hU, hR] at hsum
  have hV : weight M n V = (w : ZMod M) := by linear_combination hsum
  refine ⟨n, by omega, by omega, ho, P, ?_, ?_⟩
  · rw [hparts, card_insert_of_notMem hVT, show T = univ.image S from rfl,
        card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hg]
  · intro s hs
    rw [hparts] at hs
    have hw : (w : ZMod M) = (2 : ZMod M)^(n-d) := by simp [w]
    rcases mem_insert.mp hs with rfl | hs
    · exact hV.trans hw
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hs
      exact (hS j).2.2.trans hw

#print axioms arbitrarily_many_modular_subsets
#print axioms arbitrarily_large_modular_partitions

end PascalModularPartitions
