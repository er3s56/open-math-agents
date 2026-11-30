import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Johnson

/-!
# Cyclic point symmetries of a proper Johnson coloring

Inside a point cycle, shift a consecutive segment by one place. Its two
positions are adjacent in the Johnson graph. The segment may be padded by
any disjoint invariant set, including a union of other cycles.

This generalizes the prime-order obstruction discussed on Erdős Problem 835
for the 17-coloring problem on 16-subsets of a 32-element set.
-/

namespace JohnsonCyclicSymmetry

open Finset Function

variable {α : Type*} [DecidableEq α]

/-- An orbit of a finite color map with prime period and two consecutive
distinct colors uses at least that many colors. -/
theorem colors_of_prime_period {q p : ℕ} (hp : p.Prime) (u : Fin q → Fin q) (a : Fin q)
    (hper : u^[p] a = a) (hd : u a ≠ a) : p ≤ q := by
  let : Fact p.Prime := ⟨hp⟩
  have h := Function.minimalPeriod_eq_prime (f := u) (x := a) (p := p) hper hd
  simpa [h] using (Function.minimalPeriod_le_card (f := u) (x := a))

/-- A set together with the first r+1 points of a path and its one-place
shift share precisely the r interior points and the padding set. -/
theorem adjacent_windows (B : Finset α) (e : ℕ → α) (r : ℕ)
    (hinj : ∀ i ≤ r + 1, ∀ j ≤ r + 1, e i = e j → i = j)
    (hout : ∀ i ≤ r + 1, e i ∉ B) :
    let S := B ∪ (range (r + 1)).image e
    let T := B ∪ (range (r + 1)).image (fun i => e (i + 1))
    S.card = B.card + r + 1 ∧ T.card = B.card + r + 1 ∧ (S ∩ T).card + 1 = B.card + r + 1 := by
  let M := (range r).image (fun i => e (i + 1))
  let D := B ∪ M
  have hM : M.card = r := by
    change ((range r).image (fun i => e (i + 1))).card = r
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    have eq := hinj (i + 1) (by have := mem_range.mp hi; omega)
      (j + 1) (by have := mem_range.mp hj; omega) hij
    omega
  have hBD : Disjoint B M := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact hout _ (by have := mem_range.mp hi; omega) hx
  have hD : D.card = B.card + r := by simp [D, card_union_of_disjoint hBD, hM]
  have hnot (i : ℕ) (hi : i = 0 ∨ i = r + 1) : e i ∉ D := by
    intro h
    rcases mem_union.mp h with hb | hm
    · exact hout i (by omega) hb
    obtain ⟨j, hj, he⟩ := mem_image.mp hm
    have hj' := mem_range.mp hj
    have eq := hinj (j + 1) (by omega) i (by omega) he
    omega
  have hd : e 0 ≠ e (r + 1) := fun h => by
    have := hinj 0 (by omega) (r + 1) (by omega) h
    omega
  have hS : B ∪ (range (r + 1)).image e = insert (e 0) D := by
    ext x
    simp only [mem_union, mem_insert, D, M, mem_image, mem_range]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl h)
      · cases i with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
    · rintro (rfl | h | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨0, by omega, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i + 1, by omega, rfl⟩
  have hT : B ∪ (range (r + 1)).image (fun i => e (i + 1)) = insert (e (r + 1)) D := by
    rw [range_add_one, image_insert, union_insert]
  have hST : insert (e 0) D ∩ insert (e (r + 1)) D = D := by
    ext x
    simp only [mem_inter, mem_insert]
    grind
  dsimp only
  rw [hS, hT, hST, card_insert_of_notMem (hnot 0 (Or.inl rfl)),
      card_insert_of_notMem (hnot _ (Or.inr rfl)), hD]
  exact ⟨rfl, rfl, rfl⟩

theorem iterate_image (σ : Equiv.Perm α) (S : Finset α) (n : ℕ) :
    (fun T : Finset α => T.image σ)^[n] S = S.image ((σ : α → α)^[n]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, Finset.image_image]
    rw [iterate_succ']

/-- A coloring equivariant under a point permutation transfers every
period of a k-set to its color. -/
theorem iterate_colors {q k : ℕ} (σ : Equiv.Perm α) (u : Fin q → Fin q)
    (c : Finset α → Fin q) (heq : ∀ S : Finset α, S.card = k → c (S.image σ) = u (c S))
    {S : Finset α} (hS : S.card = k) (n : ℕ) :
    c ((fun T : Finset α => T.image σ)^[n] S) = u^[n] (c S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', heq, ih, iterate_succ_apply']
    rw [iterate_image, card_image_of_injective _ (σ.injective.iterate n), hS]

/-- A prime-length cycle with a padded proper segment forces at least p colors.
The padding only needs to be setwise invariant. The color action can be any map. -/
theorem prime_window_bound {q p : ℕ} (hp : p.Prime) (σ : Equiv.Perm α) (u : Fin q → Fin q)
    (B : Finset α) (hB : B.image σ = B) (v : α) (hv : minimalPeriod (σ : α → α) v = p)
    (r : ℕ) (hr : r + 1 < p) (hout : ∀ i ≤ r + 1, (σ : α → α)^[i] v ∉ B)
    (c : Finset α → Fin q)
    (heq : ∀ S : Finset α, S.card = B.card + r + 1 → c (S.image σ) = u (c S))
    (hproper : ∀ S T : Finset α, S.card = B.card + r + 1 → T.card = B.card + r + 1 →
      (S ∩ T).card + 1 = B.card + r + 1 → c S ≠ c T) : p ≤ q := by
  let e (i : ℕ) := (σ : α → α)^[i] v
  let S := B ∪ (range (r + 1)).image e
  let T := B ∪ (range (r + 1)).image (fun i => e (i + 1))
  have hw := adjacent_windows B e r (fun i hi j hj hij =>
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega : i < minimalPeriod (σ : α → α) v)
      (by omega : j < minimalPeriod (σ : α → α) v)).mp hij) hout
  obtain ⟨hS, hT, hST⟩ := hw
  have hmove : S.image σ = T := by
    simp only [S, T, image_union, hB, image_image]
    congr 2
    funext i
    exact (iterate_succ_apply' (σ : α → α) i v).symm
  have hper : IsPeriodicPt (σ : α → α) p v := hv ▸ isPeriodicPt_minimalPeriod (f := σ) (x := v)
  have hpoints (i : ℕ) : (σ : α → α)^[p] (e i) = e i := by
    change (σ : α → α)^[p] ((σ : α → α)^[i] v) = (σ : α → α)^[i] v
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hper.eq]
  have hpad : B.image ((σ : α → α)^[p]) = B := by
    rw [← iterate_image]
    exact (show IsFixedPt (fun T : Finset α => T.image σ) B from hB).iterate p
  have hset : (fun T : Finset α => T.image σ)^[p] S = S := by
    rw [iterate_image]
    simp only [S, image_union, hpad, image_image]
    congr 2
    funext i
    exact hpoints i
  apply colors_of_prime_period hp u (c S)
  · rw [← iterate_colors σ u c heq hS p, hset]
  · rw [← heq S hS, hmove]
    exact (hproper S T hS hT hST).symm

/-- Passing to a power of the point permutation isolates any prime divisor
of a point orbit, even when the original cycle length is composite. -/
theorem prime_divisor_bound {q k p : ℕ} (hk : 0 < k) (hp : p.Prime) (hkp : k < p)
    (σ : Equiv.Perm α) (u : Fin q → Fin q) (v : α)
    (hpos : 0 < minimalPeriod (σ : α → α) v) (hd : p ∣ minimalPeriod (σ : α → α) v)
    (c : Finset α → Fin q) (heq : ∀ S : Finset α, S.card = k → c (S.image σ) = u (c S))
    (hproper : ∀ S T : Finset α, S.card = k → T.card = k → (S ∩ T).card + 1 = k → c S ≠ c T) :
    p ≤ q := by
  obtain ⟨t, ht⟩ := hd
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp [ht] at hpos)
  have hper : minimalPeriod ((σ ^ t : Equiv.Perm α) : α → α) v = p := by
    rw [Equiv.Perm.coe_pow, minimalPeriod_iterate_eq_div_gcd ht0.ne', ht,
      Nat.gcd_eq_right (dvd_mul_left t p), Nat.mul_div_cancel _ ht0]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply prime_window_bound hp (σ ^ t) u^[t] ∅ (by simp) v hper r hkp (by simp) c
  · intro S hS
    rw [Equiv.Perm.coe_pow, ← iterate_image]
    exact iterate_colors σ u c heq (by simpa using hS) t
  · simpa using hproper

/-- For the actual Johnson graph in Erdős 835, no point orbit of a
color-equivariant permutation has a prime factor exceeding k+1. -/
theorem johnson_orbit_prime_le {k p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (σ : Equiv.Perm (Fin (2 * k))) (u : Fin (k + 1) → Fin (k + 1))
    (c : (SimpleGraph.johnson (2 * k) k).Coloring (Fin (k + 1)))
    (heq : ∀ S : {S : Finset (Fin (2 * k)) // S.card = k},
      c ⟨S.val.image σ, (card_image_of_injective _ σ.injective).trans S.property⟩ = u (c S))
    (v : Fin (2 * k)) (hd : p ∣ minimalPeriod (σ : Fin (2 * k) → Fin (2 * k)) v) :
    p ≤ k + 1 := by
  by_cases hkp : k < p
  · let d (S : Finset (Fin (2 * k))) : Fin (k + 1) := if h : S.card = k then c ⟨S, h⟩ else 0
    have hper : IsPeriodicPt (σ : Fin (2 * k) → Fin (2 * k)) (orderOf σ) v := by
      change (σ : Fin (2 * k) → Fin (2 * k))^[orderOf σ] v = v
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    apply prime_divisor_bound hk hp hkp σ u v (hper.minimalPeriod_pos (orderOf_pos σ)) hd d
    · intro S hS
      simpa [d, hS, card_image_of_injective _ σ.injective] using heq ⟨S, hS⟩
    · intro S T hS hT hST
      simp only [d, dif_pos hS, dif_pos hT]
      exact c.valid (show (SimpleGraph.johnson (2 * k) k).Adj ⟨S, hS⟩ ⟨T, hT⟩ from hST)
  · omega

/-- Every prime divisor of a finite permutation's order occurs in a point orbit. -/
theorem point_orbit_prime {β : Type*} [Fintype β] {p : ℕ} (hp : p.Prime)
    (σ : Equiv.Perm β) (hd : p ∣ orderOf σ) :
    ∃ v : β, p ∣ minimalPeriod (σ : β → β) v := by
  let f (v : β) := minimalPeriod (σ : β → β) v
  let P := ∏ v : β, f v
  have hP : σ ^ P = 1 := by
    ext v
    change ((σ ^ P : Equiv.Perm β) : β → β) v = v
    rw [Equiv.Perm.coe_pow]
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_prod_of_mem f (mem_univ v))
  have hprod : p ∣ ∏ v : β, f v := dvd_trans hd (orderOf_dvd_of_pow_eq_one hP)
  obtain ⟨v, _, hv⟩ := (hp.prime.dvd_finsetProd_iff f).mp hprod
  exact ⟨v, hv⟩

/-- Group-level obstruction. Any subgroup of point permutations preserving a
proper (k+1)-coloring up to relabeling has group order with all prime factors ≤ k+1. -/
theorem symmetry_group_prime_le {k p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (G : Subgroup (Equiv.Perm (Fin (2 * k))))
    (c : (SimpleGraph.johnson (2 * k) k).Coloring (Fin (k + 1)))
    (heq : ∀ σ : G, ∃ u : Fin (k + 1) → Fin (k + 1),
      ∀ S : {S : Finset (Fin (2 * k)) // S.card = k},
        c ⟨S.val.image (σ.val : Fin (2 * k) → Fin (2 * k)),
          (card_image_of_injective _ σ.val.injective).trans S.property⟩ = u (c S))
    (hd : p ∣ Nat.card G) : p ≤ k + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p hd
  have horder : orderOf σ.val = p := (Subgroup.orderOf_coe σ).trans hσ
  obtain ⟨v, hv⟩ := point_orbit_prime hp σ.val (by rw [horder])
  obtain ⟨u, hu⟩ := heq σ
  exact johnson_orbit_prime_le hk hp σ.val u c hu v hv

end JohnsonCyclicSymmetry
