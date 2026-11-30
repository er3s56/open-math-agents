import Mathlib
import FormalConjectures.ErdosProblems.«968»

/-!
# Isolated prime centers and increasing triples in Erdős 968

The two adjacent comparisons of normalized primes use the same integer radius.
On a finite block, a fifth-order Bonferroni bound counts the isolated centers.
-/

namespace PrimeGapIsolation

open Finset

noncomputable abbrev primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n

noncomputable def ratio (n : ℕ) : ℝ := (primeAt n : ℝ) / ((n + 1 : ℕ) : ℝ)

theorem ratio_eq_u (n : ℕ) : ratio n = Erdos968.u n := by
  simp only [ratio, Erdos968.u, primeAt, Nat.cast_add, Nat.cast_one]

noncomputable def radius (n : ℕ) : ℕ := primeAt (n + 1) / (n + 2)

noncomputable def neighbours (n : ℕ) : Finset ℕ :=
  ((Icc (primeAt (n + 1) - radius n) (primeAt (n + 1) + radius n)).filter Nat.Prime).erase
    (primeAt (n + 1))

private theorem ratio_step (a b k : ℕ) (hk : 0 < k) (hab : a ≤ b) :
    ((a : ℝ) / k < (b : ℝ) / ((k + 1 : ℕ) : ℝ) ↔ b / (k + 1) < b - a) ∧
    ((a : ℝ) / k < (b : ℝ) / ((k + 1 : ℕ) : ℝ) ↔ a / k < b - a) := by
  have cross : (a : ℝ) / k < (b : ℝ) / ((k + 1 : ℕ) : ℝ) ↔ a * (k + 1) < b * k := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hk) (by positivity)]
    exact_mod_cast Iff.rfl
  rw [cross, Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1), Nat.div_lt_iff_lt_mul hk]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [Nat.add_sub_cancel_left]
  constructor <;> constructor <;> intro h <;> nlinarith only [h]

theorem increasing_iff_gaps (n : ℕ) :
    (ratio n < ratio (n + 1) ∧ ratio (n + 1) < ratio (n + 2)) ↔
      radius n < primeAt (n + 1) - primeAt n ∧ radius n < primeAt (n + 2) - primeAt (n + 1) := by
  have hm : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact and_congr
    (ratio_step _ _ (n + 1) (by omega) (hm (Nat.lt_succ_self n)).le).1
    (ratio_step _ _ (n + 2) (by omega) (hm (Nat.lt_succ_self (n + 1))).le).2

theorem neighbours_empty_iff_gaps (n : ℕ) :
    neighbours n = ∅ ↔
      radius n < primeAt (n + 1) - primeAt n ∧ radius n < primeAt (n + 2) - primeAt (n + 1) := by
  have hm : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hl : primeAt n < primeAt (n + 1) := hm (Nat.lt_succ_self n)
  have hr : primeAt (n + 1) < primeAt (n + 2) := hm (Nat.lt_succ_self (n + 1))
  have mem (q : ℕ) : q ∈ neighbours n ↔
      q ≠ primeAt (n + 1) ∧
        (primeAt (n + 1) - radius n ≤ q ∧ q ≤ primeAt (n + 1) + radius n) ∧ q.Prime := by
    simp only [neighbours, mem_erase, mem_filter, mem_Icc]
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    constructor
    · by_contra! small
      exact h _ ((mem _).mpr ⟨hl.ne, ⟨by omega, by omega⟩, Nat.prime_nth_prime n⟩)
    · by_contra! small
      exact h _ ((mem _).mpr ⟨hr.ne', ⟨by omega, by omega⟩, Nat.prime_nth_prime (n + 2)⟩)
  · rintro ⟨hleft, hright⟩ q hq
    obtain ⟨hne, ⟨lo, hi⟩, hp⟩ := (mem q).mp hq
    let i := Nat.count Nat.Prime q
    have hq' : primeAt i = q := Nat.nth_count hp
    by_cases h : i ≤ n
    · have bound := hm.monotone h
      omega
    · have hmid : i ≠ n + 1 := fun he => hne (he ▸ hq'.symm)
      have bound := hm.monotone (show n + 2 ≤ i by omega)
      omega

theorem increasing_iff_isolated (n : ℕ) :
    (ratio n < ratio (n + 1) ∧ ratio (n + 1) < ratio (n + 2)) ↔ neighbours n = ∅ :=
  (increasing_iff_gaps n).trans (neighbours_empty_iff_gaps n).symm

def evenTerms (m : ℕ) : ℕ := m.choose 2 + m.choose 4

def oddTerms (m : ℕ) : ℕ := m.choose 1 + m.choose 3 + m.choose 5

theorem fifth_order_identity (m : ℕ) :
    1 + evenTerms m + (if m = 0 then 0 else (m - 1).choose 5) =
      (if m = 0 then 1 else 0) + oddTerms m := by
  cases m with
  | zero => decide
  | succ t =>
    simp only [Nat.succ_ne_zero, if_false, zero_add, Nat.succ_sub_one, evenTerms, oddTerms,
      Nat.choose_succ_succ, Nat.choose_zero_right]
    change 1 + ((t.choose 1 + t.choose 2) + (t.choose 3 + t.choose 4)) + t.choose 5 =
      (1 + t.choose 1) + (t.choose 2 + t.choose 3) + (t.choose 4 + t.choose 5)
    omega

theorem block_bound {α : Type*} (s : Finset α) (m : α → ℕ) :
    s.card + ∑ x ∈ s, evenTerms (m x) ≤
      (s.filter (fun x => m x = 0)).card + ∑ x ∈ s, oddTerms (m x) := by
  have h (x : α) : 1 + evenTerms (m x) ≤ (if m x = 0 then 1 else 0) + oddTerms (m x) := by
    have := fifth_order_identity (m x)
    omega
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_filter] using
    sum_le_sum (fun x (_ : x ∈ s) => h x)

noncomputable def triples (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter (fun n => ratio n < ratio (n + 1) ∧ ratio (n + 1) < ratio (n + 2))

theorem triples_bound (s : Finset ℕ) :
    s.card + ∑ n ∈ s, evenTerms (neighbours n).card ≤
      (triples s).card + ∑ n ∈ s, oddTerms (neighbours n).card := by
  classical
  have e : triples s = s.filter (fun n => (neighbours n).card = 0) := by
    ext n
    simp only [triples, mem_filter, increasing_iff_isolated, card_eq_zero]
  rw [e]
  exact block_bound s (fun n => (neighbours n).card)

/-- Any unbounded sequence of blocks with a positive fifth-order lower bound suffices. -/
theorem infinite_of_moments
    (h : ∀ k : ℕ, ∃ N > k,
      (∑ n ∈ Ico N (2 * N), oddTerms (neighbours n).card) <
        N + ∑ n ∈ Ico N (2 * N), evenTerms (neighbours n).card) :
    {n : ℕ | Erdos968.u n < Erdos968.u (n + 1) ∧ Erdos968.u (n + 1) < Erdos968.u (n + 2)}.Infinite := by
  classical
  simp only [← ratio_eq_u]
  rw [Set.infinite_iff_exists_gt]
  intro k
  obtain ⟨N, hk, hm⟩ := h k
  have hb := triples_bound (Ico N (2 * N))
  rw [Nat.card_Ico, show 2 * N - N = N by omega] at hb
  have hc : 0 < (triples (Ico N (2 * N))).card := by omega
  obtain ⟨n, hn⟩ := card_pos.mp hc
  obtain ⟨hi, hu⟩ := mem_filter.mp hn
  exact ⟨n, hu, hk.trans_le (mem_Ico.mp hi).1⟩

/-- Sufficient separate upper and lower bounds for a block with at least N/30 triples. -/
theorem dyadic_criterion (N : ℕ)
    (he : 159 * N ≤ 60 * ∑ n ∈ Ico N (2 * N), evenTerms (neighbours n).card)
    (ho : 60 * (∑ n ∈ Ico N (2 * N), oddTerms (neighbours n).card) ≤ 217 * N) :
    N ≤ 30 * (triples (Ico N (2 * N))).card := by
  have h := triples_bound (Ico N (2 * N))
  rw [Nat.card_Ico, show 2 * N - N = N by omega] at h
  omega

end PrimeGapIsolation
