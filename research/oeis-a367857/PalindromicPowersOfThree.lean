import Mathlib

/-! # Gaps between exponents giving binary palindromic powers of three -/

namespace PalindromicPowersOfThree

def Window (B x : ℕ) : Prop := ∃ k : ℕ, B * 2 ^ k ≤ x ∧ x < (B + 1) * 2 ^ k

def leadingBlock (x : ℕ) : ℕ := 4 + 2 * (x / 2 % 2)

private theorem reverse_prefix {x B : ℕ} {low tail : List ℕ}
    (hd : Nat.digits 2 x = low ++ tail) (hp : (Nat.digits 2 x).Palindrome)
    (hB : Nat.ofDigits 2 low.reverse = B) : Window B x := by
  have rev : Nat.digits 2 x = tail.reverse ++ low.reverse := by
    calc
      Nat.digits 2 x = (Nat.digits 2 x).reverse := hp.reverse_eq.symm
      _ = _ := by rw [hd, List.reverse_append]
  have bound : Nat.ofDigits 2 tail.reverse < 2 ^ tail.reverse.length := by
    apply Nat.ofDigits_lt_base_pow_length (by decide)
    intro d h
    apply Nat.digits_lt_base (b := 2) (m := x) (by decide)
    rw [rev]
    exact List.mem_append_left _ h
  have hx := congrArg (Nat.ofDigits 2) rev
  rw [Nat.ofDigits_digits, Nat.ofDigits_append, hB, Nat.mul_comm _ B] at hx
  refine ⟨tail.reverse.length, by omega, ?_⟩
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- For a palindrome ending in 001 or 011 (most significant bit first),
the first three bits are respectively 100 or 110. -/
theorem leading_window {x : ℕ} (hx : 4 ≤ x) (hr : x % 8 = 1 ∨ x % 8 = 3)
    (hp : (Nat.digits 2 x).Palindrome) : Window (leadingBlock x) x := by
  have bits : Nat.digits 2 x =
      [x % 2, x / 2 % 2, x / 4 % 2] ++ Nat.digits 2 (x / 8) := by
    rw [Nat.digits_eq_cons_digits_div (n := x) (by decide) (by omega),
      Nat.digits_eq_cons_digits_div (n := x / 2) (by decide) (by omega),
      Nat.digits_eq_cons_digits_div (n := x / 2 / 2) (by decide) (by omega)]
    simp only [Nat.div_div_eq_div_mul, List.cons_append, List.nil_append]
  have hb : x % 2 = 1 ∧ x / 4 % 2 = 0 := by rcases hr with h | h <;> omega
  rw [hb.1, hb.2] at bits
  apply reverse_prefix bits hp
  simp [List.reverse_cons, Nat.ofDigits, leadingBlock]
  omega

private theorem incompatible_windows {B x y t : ℕ} (hy : 0 < y)
    (lo : (B + 1) * 2 ^ t ≤ B * y) (hi : (B + 1) * y ≤ 2 * B * 2 ^ t)
    (hx : Window B x) : ¬ Window B (x * y) := by
  obtain ⟨i, left, right⟩ := hx
  have lower : (B + 1) * 2 ^ (i + t) ≤ x * y := calc
    (B + 1) * 2 ^ (i + t) = ((B + 1) * 2 ^ t) * 2 ^ i := by rw [pow_add]; ring
    _ ≤ (B * y) * 2 ^ i := Nat.mul_le_mul_right _ lo
    _ = (B * 2 ^ i) * y := by ring
    _ ≤ x * y := Nat.mul_le_mul_right _ left
  have upper : x * y < B * 2 ^ (i + t + 1) := calc
    x * y < ((B + 1) * 2 ^ i) * y := Nat.mul_lt_mul_of_pos_right right hy
    _ = ((B + 1) * y) * 2 ^ i := by ring
    _ ≤ (2 * B * 2 ^ t) * 2 ^ i := Nat.mul_le_mul_right _ hi
    _ = B * 2 ^ (i + t + 1) := by rw [pow_succ, pow_add]; ring
  rintro ⟨j, low, high⟩
  by_cases h : j ≤ i + t
  · exact (not_lt_of_ge lower) (high.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)))
  · have h' : i + t + 1 ≤ j := by omega
    exact (not_lt_of_ge low) (upper.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h')))

theorem three_mod_eight (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- Any even shift whose normalized multiplier lies between 5/4 and 8/5
separates two possible palindrome exponents. -/
theorem separated {n d t : ℕ} (hn : 2 ≤ n) (hd : Even d)
    (lo : 5 * 2 ^ t ≤ 4 * 3 ^ d) (hi : 5 * 3 ^ d ≤ 8 * 2 ^ t) :
    (Nat.digits 2 (3 ^ n)).Palindrome → ¬ (Nat.digits 2 (3 ^ (n + d))).Palindrome := by
  intro p q
  have modD : 3 ^ d % 8 = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [show d = 2 * k by omega, pow_mul]
    simpa only [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 8)] using
      (show (3 ^ 2 : ℕ) ≡ 1 [MOD 8] by decide).pow k
  have modSame : 3 ^ (n + d) % 8 = 3 ^ n % 8 := by
    rw [pow_add, Nat.mul_mod, modD, Nat.mul_one, Nat.mod_mod]
  have same : leadingBlock (3 ^ (n + d)) = leadingBlock (3 ^ n) := by
    unfold leadingBlock
    omega
  have size (m : ℕ) (hm : 2 ≤ m) : 4 ≤ 3 ^ m :=
    (by decide : 4 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) hm)
  have h₁ := leading_window (size n hn) (three_mod_eight n) p
  have h₂ := leading_window (size (n + d) (by omega)) (three_mod_eight (n + d)) q
  rw [same, pow_add] at h₂
  have choices : leadingBlock (3 ^ n) = 4 ∨ leadingBlock (3 ^ n) = 6 := by
    unfold leadingBlock
    omega
  rcases choices with h | h <;> rw [h] at h₁ h₂ <;>
    exact incompatible_windows (by positivity) (t := t) (by omega) (by omega) h₁ h₂

theorem four_apart (n : ℕ) :
    (Nat.digits 2 (3 ^ n)).Palindrome → ¬ (Nat.digits 2 (3 ^ (n + 4))).Palindrome := by
  by_cases hn : 2 ≤ n
  · exact separated (t := 6) hn (by decide) (by decide) (by decide)
  · interval_cases n <;> decide

theorem six_apart (n : ℕ) :
    (Nat.digits 2 (3 ^ n)).Palindrome → ¬ (Nat.digits 2 (3 ^ (n + 6))).Palindrome := by
  by_cases hn : 2 ≤ n
  · exact separated (t := 9) hn (by decide) (by decide) (by decide)
  · interval_cases n <;> decide

def palAt (n : ℕ) : Bool := decide ((Nat.digits 2 (3 ^ n)).Palindrome)

private theorem five_slots : ∀ a b c d e : Bool,
    (a = true → c = false) → (a = true → d = false) →
    (b = true → d = false) → (b = true → e = false) →
    (c = true → e = false) →
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat ≤ 2 := by decide

private theorem five_evenly_spaced (n : ℕ) :
    (palAt n).toNat + (palAt (n + 2)).toNat + (palAt (n + 4)).toNat +
      (palAt (n + 6)).toNat + (palAt (n + 8)).toNat ≤ 2 := by
  have four (m : ℕ) : palAt m = true → palAt (m + 4) = false := by
    simpa only [palAt, decide_eq_true_eq, decide_eq_false_iff_not] using four_apart m
  have six (m : ℕ) : palAt m = true → palAt (m + 6) = false := by
    simpa only [palAt, decide_eq_true_eq, decide_eq_false_iff_not] using six_apart m
  exact five_slots _ _ _ _ _ (four n) (six n) (four (n + 2)) (six (n + 2)) (four (n + 4))

/-- The first ten exponents attain this upper bound. -/
theorem at_most_four_in_ten (n : ℕ) :
    (∑ i ∈ Finset.range 10, (palAt (n + i)).toNat) ≤ 4 := by
  have he := five_evenly_spaced n
  have ho := five_evenly_spaced (n + 1)
  norm_num [Finset.sum_range_succ, Nat.add_assoc] at ho ⊢
  omega

theorem sharp : (∑ i ∈ Finset.range 10, (palAt i).toNat) = 4 := by decide

private theorem low_digits_value (x k : ℕ) (hk : k ≤ (Nat.digits 2 x).length) :
    Nat.ofDigits 2 ((Nat.digits 2 x).take k) = x % 2 ^ k := by
  let l := Nat.digits 2 x
  have len : (l.take k).length = k := List.length_take.trans (Nat.min_eq_left hk)
  have small : Nat.ofDigits 2 (l.take k) < 2 ^ k := by
    calc
      _ < 2 ^ (l.take k).length := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2)
        (fun d hd => Nat.digits_lt_base (by decide : 1 < 2) (List.mem_of_mem_take hd))
      _ = _ := by rw [len]
  have h := congrArg (Nat.ofDigits 2) (List.take_append_drop k l)
  rw [Nat.ofDigits_append, len] at h
  change _ = Nat.ofDigits 2 (Nat.digits 2 x) at h
  rw [Nat.ofDigits_digits] at h
  simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] using
    congrArg (fun z : ℕ => z % 2 ^ k) h

/-- Palindromes with the same low q+1 bits have the same leading q+1-bit integer. -/
theorem common_window {x y q : ℕ} (xs : 2 ^ q ≤ x) (ys : 2 ^ q ≤ y) (odd : x % 2 = 1)
    (same : x % 2 ^ (q + 1) = y % 2 ^ (q + 1))
    (px : (Nat.digits 2 x).Palindrome) (py : (Nat.digits 2 y).Palindrome) :
    ∃ B ≥ 2 ^ q, Window B x ∧ Window B y := by
  have xl := (Nat.lt_digits_length_iff (by decide : 1 < 2) x).mpr xs
  have yl := (Nat.lt_digits_length_iff (by decide : 1 < 2) y).mpr ys
  let L := (Nat.digits 2 x).take (q + 1)
  let R := (Nat.digits 2 y).take (q + 1)
  have len : L.length = q + 1 := List.length_take.trans (Nat.min_eq_left xl)
  have len' : R.length = q + 1 := List.length_take.trans (Nat.min_eq_left yl)
  have eql : L = R := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2) (len.trans len'.symm)
    (fun d hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd))
    (fun d hd => Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd))
    ((low_digits_value x _ xl).trans (same.trans (low_digits_value y _ yl).symm))
  let v := (Nat.digits 2 (x / 2)).take q
  have first : L = 1 :: v := by
    simp only [L, Nat.digits_eq_cons_digits_div (n := x) (by decide : 1 < 2) (by omega),
      odd, List.take_succ_cons, v]
  have lv : v.length = q := by rw [first, List.length_cons] at len; omega
  refine ⟨Nat.ofDigits 2 L.reverse, ?_, ?_, ?_⟩
  · rw [first, List.reverse_cons, Nat.ofDigits_append, List.length_reverse, lv]
    simp [Nat.ofDigits]
  · exact reverse_prefix (List.take_append_drop (q + 1) (Nat.digits 2 x)).symm px rfl
  · apply reverse_prefix (List.take_append_drop (q + 1) (Nat.digits 2 y)).symm py
    change Nat.ofDigits 2 R.reverse = Nat.ofDigits 2 L.reverse
    rw [eql]

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8000 in
private theorem multiplier_bounds {j B : ℕ} (hj : 0 < j) (limit : j ≤ 511) (hB : 1024 ≤ B) :
    (B + 1) * 2 ^ (1623 * j) ≤ B * 3 ^ (1024 * j) ∧
      (B + 1) * 3 ^ (1024 * j) ≤ 2 * B * 2 ^ (1623 * j) := by
  let u : ℚ := 3 ^ 1024
  let v : ℚ := 2 ^ 1623
  let r := u / v
  have lo : (1025 : ℚ) / 1024 ≤ r := by norm_num [r, u, v]
  have hi : r ≤ (801 : ℚ) / 800 := by norm_num [r, u, v]
  have p : (1025 : ℚ) / 1024 ≤ r ^ j := lo.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ ((by norm_num : (1 : ℚ) ≤ 1025 / 1024).trans lo) hj)
  have q : r ^ j ≤ (2048 : ℚ) / 1025 := calc
    r ^ j ≤ ((801 : ℚ) / 800) ^ j :=
      pow_le_pow_left₀ ((by norm_num : (0 : ℚ) ≤ 1025 / 1024).trans lo) hi _
    _ ≤ ((801 : ℚ) / 800) ^ 511 := pow_le_pow_right₀ (by norm_num) limit
    _ ≤ (2048 : ℚ) / 1025 := by norm_num
  have b : (1024 : ℚ) ≤ B := by exact_mod_cast hB
  have left : (B : ℚ) + 1 ≤ B * r ^ j := calc
    _ ≤ B * ((1025 : ℚ) / 1024) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)
  have right : ((B : ℚ) + 1) * r ^ j ≤ 2 * B := calc
    _ ≤ ((B : ℚ) + 1) * ((2048 : ℚ) / 1025) := mul_le_mul_of_nonneg_left q (by positivity)
    _ ≤ _ := by linarith
  have pos : 0 < v ^ j := by dsimp [v]; positivity
  rw [show r ^ j = u ^ j / v ^ j from div_pow .., ← mul_div_assoc, le_div_iff₀ pos] at left
  rw [show r ^ j = u ^ j / v ^ j from div_pow .., ← mul_div_assoc, div_le_iff₀ pos] at right
  dsimp only [u, v] at left right
  rw [pow_mul, pow_mul]
  exact ⟨by exact_mod_cast left, by exact_mod_cast right⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 8000 in
theorem separated_1024 {n j : ℕ} (hn : 7 ≤ n) (hj : 0 < j) (limit : j ≤ 511) :
    (Nat.digits 2 (3 ^ n)).Palindrome → ¬ (Nat.digits 2 (3 ^ (n + 1024 * j))).Palindrome := by
  intro first last
  have modPow : 3 ^ (1024 * j) % 2 ^ 11 = 1 := by
    rw [pow_mul]
    simpa only [Nat.ModEq, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 11)] using
      (show (3 ^ 1024 : ℕ) ≡ 1 [MOD 2 ^ 11] by decide).pow j
  have modEq : 3 ^ n % 2 ^ 11 = 3 ^ (n + 1024 * j) % 2 ^ 11 := by
    rw [pow_add, Nat.mul_mod, modPow, Nat.mul_one, Nat.mod_mod]
  have size (m : ℕ) (hm : 7 ≤ m) : 2 ^ 10 ≤ 3 ^ m :=
    (by decide : 2 ^ 10 ≤ 3 ^ 7).trans (Nat.pow_le_pow_right (by decide) hm)
  have odd : 3 ^ n % 2 = 1 := by rcases three_mod_eight n with h | h <;> omega
  obtain ⟨B, hB, w, z⟩ := common_window (size n hn) (size _ (by omega)) odd modEq first last
  obtain ⟨lo, hi⟩ := multiplier_bounds hj limit hB
  rw [pow_add] at z
  exact incompatible_windows (by positivity) lo hi w z

/-- In every block of 524288 consecutive exponents starting at 7 or later,
at most 1024 powers can be binary palindromes. -/
theorem long_block_bound (N : ℕ) (hN : 7 ≤ N) :
    ((Finset.Ico N (N + 524288)).filter (fun n => (Nat.digits 2 (3 ^ n)).Palindrome)).card ≤ 1024 := by
  let S := (Finset.Ico N (N + 524288)).filter (fun n => (Nat.digits 2 (3 ^ n)).Palindrome)
  have noPair {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (lt : a < b) (e : a % 1024 = b % 1024) : False := by
    obtain ⟨ia, pa⟩ := Finset.mem_filter.mp ha
    obtain ⟨ib, pb⟩ := Finset.mem_filter.mp hb
    obtain ⟨la, ua⟩ := Finset.mem_Ico.mp ia
    obtain ⟨lb, ub⟩ := Finset.mem_Ico.mp ib
    let j := b / 1024 - a / 1024
    have diff : b = a + 1024 * j := by dsimp [j]; omega
    have lower : 0 < j := by omega
    have upper : j ≤ 511 := by omega
    exact separated_1024 (hN.trans la) lower upper pa (diff ▸ pb)
  change S.card ≤ 1024
  rw [← Finset.card_range 1024]
  apply Finset.card_le_card_of_injOn (fun n => n % 1024)
  · intro n _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro a ha b hb h
    rcases lt_trichotomy a b with lt | eq | gt
    · exact (noPair ha hb lt h).elim
    · exact eq
    · exact (noPair hb ha gt h.symm).elim

end PalindromicPowersOfThree
