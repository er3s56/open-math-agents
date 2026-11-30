import OMAReductions.R_OeisA262813_conjecture_2_R1_H2_R1
import Mathlib

/-!
# A262813 and the discriminant −8 representation formula

For each positive n, the number of signed integer solutions of x² + 2y² = n
is twice the sum of the discriminant −8 character over the divisors of n.
The odd norm 8r+1 has no vertical-axis point. Correcting its horizontal
axis and the omitted triangular index zero gives the required identity.
-/

-- Credit: @er3s56

namespace OMA.A262813Norm

namespace DiscriminantEightDivisors

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- The signed divisor weight used in the A262813 reduction. -/
def weight (d : ℕ) : ℤ :=
  if d % 8 = 1 ∨ d % 8 = 3 then 1 else if d % 8 = 5 ∨ d % 8 = 7 then -1 else 0

theorem weight_eq_char (d : ℕ) : weight d = ZMod.χ₈' (d : ZMod 8) := by
  rw [ZMod.χ₈'_nat_eq_if_mod_eight, weight]
  split_ifs <;> omega

def character : ArithmeticFunction ℤ := ⟨weight, by decide⟩

theorem multiplicative : character.IsMultiplicative := by
  constructor
  · decide
  · intro a b _
    change weight (a * b) = weight a * weight b
    simp only [weight_eq_char, Nat.cast_mul, map_mul]

/-- The prime `2` contributes `1`. A prime in class `1` or `3` contributes `e+1`.
At primes in class `5` or `7`, odd exponents give `0` and even exponents give `1`. -/
def localFactor (p e : ℕ) : ℤ :=
  if p % 8 = 1 ∨ p % 8 = 3 then (e : ℤ) + 1
  else if (p % 8 = 5 ∨ p % 8 = 7) ∧ Odd e then 0 else 1

theorem prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (character * ζ) (p ^ e) = localFactor p e := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  change (∑ i ∈ range (e + 1), weight (p ^ i)) = _
  have hpow (i : ℕ) : weight (p ^ i) = (weight p) ^ i := by
    rw [weight_eq_char (p ^ i), weight_eq_char p, Nat.cast_pow, map_pow]
  simp only [hpow]
  by_cases hs : p % 8 = 1 ∨ p % 8 = 3
  · simp [weight, localFactor, hs]
  by_cases hi : p % 8 = 5 ∨ p % 8 = 7
  · have hev : Even (e + 1) ↔ Odd e := by
      rw [Nat.even_iff, Nat.odd_iff]
      omega
    simp [weight, localFactor, hs, hi, neg_one_geom_sum, hev]
  · simp [weight, localFactor, hs, hi, sum_range_succ']


end DiscriminantEightDivisors

/-
# The representation criterion for x² + 2y²

The four lemmas in PrimeRepresentation are from the accepted Apache-2.0
contribution to open-math-agents, proofs/oeis-a141170.lean, PR #30755.
They give a representation of a split prime by Thue's lemma.
-/

namespace DiscriminantEightRepresentations

namespace PrimeRepresentation

variable {p : ℕ} [hp : Fact p.Prime]

lemma thue (t : ℤ) : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 < p ∧ b ^ 2 < p ∧ (p : ℤ) ∣ a - t * b := by
  have hne : NeZero p := ⟨hp.out.ne_zero⟩
  set s := Nat.sqrt p with hs
  have hs2 : s * s < p := by
    have h1 : s * s ≤ p := Nat.sqrt_le p
    rcases Nat.lt_or_ge (s * s) p with h | h
    · exact h
    · exfalso
      have he : p = s * s := le_antisymm h h1
      have hd : s ∣ p := ⟨s, he⟩
      rcases (Nat.dvd_prime hp.out).mp hd with h1' | h1'
      · rw [h1'] at he
        exact hp.out.one_lt.ne' (by omega)
      · rw [h1'] at he
        have := hp.out.two_le
        nlinarith
  let f : Fin (s + 1) × Fin (s + 1) → ZMod p :=
    fun x => (((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ) : ℤ)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ), ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hxy
    have h1 : (x.1 : ℕ) = (y.1 : ℕ) := by omega
    have h2 : (x.2 : ℕ) = (y.2 : ℕ) := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have h1 : (x.1 : ℕ) ≤ s := Nat.lt_succ_iff.mp x.1.isLt
    have h2 : (y.1 : ℕ) ≤ s := Nat.lt_succ_iff.mp y.1.isLt
    have h3 : (((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ)) ^ 2 ≤ (s : ℤ) * s := by
      have ha : -(s : ℤ) ≤ ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) := by omega
      have hb : ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) ≤ (s : ℤ) := by omega
      nlinarith
    have h4 : (s : ℤ) * s < p := by exact_mod_cast hs2
    omega
  · have h1 : (x.2 : ℕ) ≤ s := Nat.lt_succ_iff.mp x.2.isLt
    have h2 : (y.2 : ℕ) ≤ s := Nat.lt_succ_iff.mp y.2.isLt
    have h3 : (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ)) ^ 2 ≤ (s : ℤ) * s := by
      have ha : -(s : ℤ) ≤ ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ) := by omega
      have hb : ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ) ≤ (s : ℤ) := by omega
      nlinarith
    have h4 : (s : ℤ) * s < p := by exact_mod_cast hs2
    omega
  · have h1 : ((((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ) : ℤ) : ZMod p)
        = ((((y.1 : ℕ) : ℤ) - t * ((y.2 : ℕ) : ℤ) : ℤ) : ZMod p) := hf
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h2 : ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) - t * (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ))
        = -(((y.1 : ℕ) : ℤ) - t * ((y.2 : ℕ) : ℤ) - (((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ))) := by
      ring
    rw [h2]
    exact (dvd_neg).mpr h1

lemma thue_form (k : ℤ) (h : ∃ t : ZMod p, t ^ 2 = ((-k : ℤ) : ZMod p)) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 < p ∧ b ^ 2 < p ∧ (p : ℤ) ∣ a ^ 2 + k * b ^ 2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨tz, rfl⟩ := ZMod.intCast_surjective t
  have h1 : (p : ℤ) ∣ tz ^ 2 + k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at ht ⊢
    rw [ht]
    ring
  obtain ⟨a, b, hne, ha, hb, hd⟩ := thue (p := p) tz
  refine ⟨a, b, hne, ha, hb, ?_⟩
  have e : a ^ 2 + k * b ^ 2 = (a - tz * b) * (a + tz * b) + b ^ 2 * (tz ^ 2 + k) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right hd _) (Dvd.dvd.mul_left h1 _)

lemma even_of_sq (a : ℤ) (h : a ^ 2 % 2 = 0) : ∃ c, a = 2 * c := by
  have h2 : a % 2 = 0 := by
    by_contra hc
    have h1 : a % 2 = 1 := by omega
    have : a ^ 2 % 2 = 1 := by simp [pow_two, Int.mul_emod, h1]
    omega
  exact ⟨a / 2, by omega⟩

lemma rep2 (h : ∃ t : ZMod p, t ^ 2 = ((-2 : ℤ) : ZMod p)) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, hne, ha, hb, k, hk⟩ := thue_form (p := p) 2 (by simpa using h)
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases hne with h0 | h0
    · have := sq_nonneg b; have := pow_pos (abs_pos.mpr h0) 2; rw [sq_abs] at this; linarith
    · have := sq_nonneg a; have := pow_pos (abs_pos.mpr h0) 2; rw [sq_abs] at this; linarith
  have hk1 : 0 < k := by nlinarith
  have hk3 : k < 3 := by nlinarith
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · exact ⟨a, b, by linarith⟩
  · obtain ⟨c, rfl⟩ := even_of_sq a (by omega)
    exact ⟨b, c, by nlinarith⟩

end PrimeRepresentation

theorem split_prime {p : ℕ} (hp : p.Prime) (hs : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mpr hs
  apply PrimeRepresentation.rep2
  exact ⟨r, by simpa [pow_two] using hr.symm⟩


end DiscriminantEightRepresentations

/-
# Signed representations by x²+2y²

Multiplication by a prime representative and its conjugate covers the
integer points whose norm is a multiple of the prime. Their intersection
consists of points with both coordinates divisible by that prime.
-/

namespace DiscriminantEightSignedFibers

open Set

def norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + 2 * z.2 ^ 2

def points (n : ℕ) : Set (ℤ × ℤ) := {z | norm z = (n : ℤ)}

noncomputable def count (n : ℕ) : ℕ := (points n).ncard

theorem finite_points (n : ℕ) : (points n).Finite := by
  let I : Set ℤ := Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  have hI : I.Finite := finite_Icc _ _
  apply (hI.prod hI).subset
  rintro ⟨x, y⟩ h
  change x ^ 2 + 2 * y ^ 2 = (n : ℤ) at h
  change (-((n : ℤ) + 1) ≤ x ∧ x ≤ (n : ℤ) + 1) ∧ (-((n : ℤ) + 1) ≤ y ∧ y ≤ (n : ℤ) + 1)
  constructor <;> constructor <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x + 1), sq_nonneg (x - 1),
      sq_nonneg (y + 1), sq_nonneg (y - 1)]

def mulVec (a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (a * z.1 - 2 * b * z.2, b * z.1 + a * z.2)

def scale (p : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (p * z.1, p * z.2)

theorem norm_mul (a b : ℤ) (z : ℤ × ℤ) :
    norm (mulVec a b z) = (a ^ 2 + 2 * b ^ 2) * norm z := by
  simp only [norm, mulVec]
  ring

theorem norm_scale (p : ℤ) (z : ℤ × ℤ) : norm (scale p z) = p ^ 2 * norm z := by
  simp only [norm, scale]
  ring

theorem conjugate_mul (a b : ℤ) (z : ℤ × ℤ) :
    mulVec a (-b) (mulVec a b z) = scale (a ^ 2 + 2 * b ^ 2) z := by
  ext <;> simp only [mulVec, scale] <;> ring

theorem scale_injective {p : ℤ} (hp : p ≠ 0) : Function.Injective (scale p) := by
  rintro ⟨u, v⟩ ⟨x, y⟩ h
  exact Prod.ext (mul_left_cancel₀ hp (congrArg Prod.fst h)) (mul_left_cancel₀ hp (congrArg Prod.snd h))

theorem mul_injective {a b : ℤ} (h : a ^ 2 + 2 * b ^ 2 ≠ 0) : Function.Injective (mulVec a b) := by
  intro x y hxy
  apply scale_injective h
  simpa only [conjugate_mul] using congrArg (mulVec a (-b)) hxy

theorem maps_norm {p m : ℕ} {a b : ℤ} (hn : (p : ℤ) = a ^ 2 + 2 * b ^ 2) :
    mulVec a b '' points m ⊆ points (p * m) := by
  rintro z ⟨w, hw, rfl⟩
  change norm w = (m : ℤ) at hw
  change norm (mulVec a b w) = ((p * m : ℕ) : ℤ)
  rw [norm_mul, ← hn, hw, Nat.cast_mul]

/-- Divisibility of the slope determinant is sufficient for exact division
in the lattice generated by (a,b) and (−2b,a). -/
theorem image_of_slope {p m : ℕ} {a b x y : ℤ} (hp : Prime (p : ℤ))
    (hn : (p : ℤ) = a ^ 2 + 2 * b ^ 2) (ha : ¬ (p : ℤ) ∣ a)
    (hz : (x, y) ∈ points (p * m)) (hs : (p : ℤ) ∣ a * y - b * x) :
    (x, y) ∈ mulVec a b '' points m := by
  have hdiv : (p : ℤ) ∣ a * (a * x + 2 * b * y) := by
    have he : a * (a * x + 2 * b * y) = (p : ℤ) * x + (2 * b) * (a * y - b * x) := by
      rw [hn]; ring
    rw [he]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hs _)
  obtain ⟨X, hX⟩ := (hp.dvd_mul.mp hdiv).resolve_left ha
  obtain ⟨Y, hY⟩ := hs
  have hleft : mulVec a b (X, Y) = (x, y) := by
    apply Prod.ext
    · apply mul_left_cancel₀ hp.ne_zero
      change (p : ℤ) * (a * X - 2 * b * Y) = (p : ℤ) * x
      calc
        _ = a * ((p : ℤ) * X) - 2 * b * ((p : ℤ) * Y) := by ring
        _ = _ := by rw [← hX, ← hY, hn]; ring
    · apply mul_left_cancel₀ hp.ne_zero
      change (p : ℤ) * (b * X + a * Y) = (p : ℤ) * y
      calc
        _ = b * ((p : ℤ) * X) + a * ((p : ℤ) * Y) := by ring
        _ = _ := by rw [← hX, ← hY, hn]; ring
  refine ⟨(X, Y), ?_, hleft⟩
  change norm (X, Y) = (m : ℤ)
  apply mul_left_cancel₀ hp.ne_zero
  calc
    (p : ℤ) * norm (X, Y) = norm (mulVec a b (X, Y)) := by rw [norm_mul, ← hn]
    _ = (p : ℤ) * m := by rw [hleft]; exact_mod_cast (show norm (x, y) = ((p * m : ℕ) : ℤ) from hz)

theorem slope_of_image {p m : ℕ} {a b x y : ℤ} (hn : (p : ℤ) = a ^ 2 + 2 * b ^ 2)
    (h : (x, y) ∈ mulVec a b '' points m) : (p : ℤ) ∣ a * y - b * x := by
  obtain ⟨⟨u, v⟩, _, huv⟩ := h
  have hx : a * u - 2 * b * v = x := congrArg Prod.fst huv
  have hy : b * u + a * v = y := congrArg Prod.snd huv
  exact ⟨v, by rw [← hx, ← hy, hn]; ring⟩

theorem split_union {p m : ℕ} {a b : ℤ} (hp : Prime (p : ℤ))
    (hn : (p : ℤ) = a ^ 2 + 2 * b ^ 2) (ha : ¬ (p : ℤ) ∣ a) :
    points (p * m) = mulVec a b '' points m ∪ mulVec a (-b) '' points m := by
  have hc : (p : ℤ) = a ^ 2 + 2 * (-b) ^ 2 := by simpa using hn
  apply Subset.antisymm _ (union_subset (maps_norm hn) (maps_norm hc))
  rintro ⟨x, y⟩ hz
  have he : x ^ 2 + 2 * y ^ 2 = (p : ℤ) * m := by
    exact_mod_cast (show x ^ 2 + 2 * y ^ 2 = ((p * m : ℕ) : ℤ) from hz)
  have hprod : (p : ℤ) ∣ (a * y - b * x) * (a * y + b * x) := by
    refine ⟨y ^ 2 - b ^ 2 * m, ?_⟩
    calc
      _ = (a ^ 2 + 2 * b ^ 2) * y ^ 2 - b ^ 2 * (x ^ 2 + 2 * y ^ 2) := by ring
      _ = _ := by rw [← hn, he]; ring
  rcases hp.dvd_mul.mp hprod with hs | hs
  · exact Or.inl (image_of_slope hp hn ha hz hs)
  · exact Or.inr (image_of_slope hp hc ha hz (by simpa using hs))

def multiples (p m : ℕ) : Set (ℤ × ℤ) :=
  {z | z ∈ points m ∧ (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2}

theorem split_inter {p m : ℕ} {a b : ℤ} (hp : Prime (p : ℤ))
    (hn : (p : ℤ) = a ^ 2 + 2 * b ^ 2) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b)
    (h2 : ¬ (p : ℤ) ∣ 2) :
    (mulVec a b '' points m) ∩ (mulVec a (-b) '' points m) = multiples p (p * m) := by
  have hc : (p : ℤ) = a ^ 2 + 2 * (-b) ^ 2 := by simpa using hn
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hL, hR⟩
    have hl := slope_of_image hn hL
    have hr : (p : ℤ) ∣ a * y + b * x := by simpa using slope_of_image hc hR
    have hx : (p : ℤ) ∣ 2 * (b * x) := by
      rw [show 2 * (b * x) = (a * y + b * x) - (a * y - b * x) by ring]
      exact dvd_sub hr hl
    have hy : (p : ℤ) ∣ 2 * (a * y) := by
      rw [show 2 * (a * y) = (a * y - b * x) + (a * y + b * x) by ring]
      exact dvd_add hl hr
    exact ⟨maps_norm hn hL, (hp.dvd_mul.mp ((hp.dvd_mul.mp hx).resolve_left h2)).resolve_left hb,
      (hp.dvd_mul.mp ((hp.dvd_mul.mp hy).resolve_left h2)).resolve_left ha⟩
  · rintro ⟨hz, hx, hy⟩
    exact ⟨image_of_slope hp hn ha hz (dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)),
      image_of_slope hp hc ha hz (dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _))⟩

theorem scale_mem_iff {p m : ℕ} (hp : p ≠ 0) (z : ℤ × ℤ) :
    scale (p : ℤ) z ∈ points (p * m) ↔ (p : ℤ) * norm z = (m : ℤ) := by
  change norm (scale (p : ℤ) z) = ((p * m : ℕ) : ℤ) ↔ _
  rw [norm_scale, pow_two, mul_assoc, Nat.cast_mul]
  exact mul_right_inj' (by exact_mod_cast hp)

theorem multiples_scaled {p m : ℕ} (hp : p ≠ 0) :
    multiples p (p * (p * m)) = scale (p : ℤ) '' points m := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hz, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have hcoord : scale (p : ℤ) (u, v) = (x, y) := Prod.ext hu.symm hv.symm
    rw [← hcoord, scale_mem_iff hp] at hz
    rw [Nat.cast_mul] at hz
    exact ⟨(u, v), mul_left_cancel₀ hpz hz, hcoord⟩
  · rintro ⟨⟨u, v⟩, hz, heq⟩
    rw [← heq]
    refine ⟨(scale_mem_iff hp _).mpr ?_, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
    rw [show norm (u, v) = (m : ℤ) from hz, Nat.cast_mul]

theorem multiples_empty {p m : ℕ} (hp : p ≠ 0) (hd : ¬ p ∣ m) :
    multiples p (p * m) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ ⟨hz, ⟨u, hu⟩, ⟨v, hv⟩⟩
  have hcoord : scale (p : ℤ) (u, v) = (x, y) := Prod.ext hu.symm hv.symm
  have hm := (scale_mem_iff hp (u, v)).mp (hcoord ▸ hz)
  exact hd (Int.natCast_dvd_natCast.mp ⟨norm (u, v), hm.symm⟩)

theorem multiples_count {p m : ℕ} (hp : 0 < p) :
    (multiples p (p * m)).ncard = if p ∣ m then count (m / p) else 0 := by
  by_cases hd : p ∣ m
  · rw [if_pos hd]
    obtain ⟨k, rfl⟩ := hd
    rw [multiples_scaled hp.ne', ncard_image_of_injective _ (scale_injective (by exact_mod_cast hp.ne'))]
    simp [count, hp]
  · simp [hd, multiples_empty hp.ne' hd]

/-- Inclusion-exclusion of the two conjugate lattices, including their
common p-multiples exactly once. -/
theorem split_count {p m : ℕ} {a b : ℤ} (hp : p.Prime)
    (hn : (p : ℤ) = a ^ 2 + 2 * b ^ 2) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b)
    (h2 : ¬ (p : ℤ) ∣ 2) :
    count (p * m) + (if p ∣ m then count (m / p) else 0) = 2 * count m := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hne : a ^ 2 + 2 * b ^ 2 ≠ 0 := hn ▸ hpi.ne_zero
  have hnc : a ^ 2 + 2 * (-b) ^ 2 ≠ 0 := by simpa using hne
  have hh := ncard_union_add_ncard_inter (mulVec a b '' points m) (mulVec a (-b) '' points m)
    ((finite_points m).image _) ((finite_points m).image _)
  rw [← split_union hpi hn ha, split_inter hpi hn ha hb h2, multiples_count hp.pos,
    ncard_image_of_injective _ (mul_injective hne), ncard_image_of_injective _ (mul_injective hnc)] at hh
  simpa only [count, two_mul] using hh

/-- The coordinates of a representative of an odd prime are both units modulo p. -/
theorem prime_coordinates {p : ℕ} {a b : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : (p : ℤ) = a ^ 2 + 2 * b ^ 2) :
    (¬ (p : ℤ) ∣ 2) ∧ (¬ (p : ℤ) ∣ a) ∧ (¬ (p : ℤ) ∣ b) := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp hd)
    have := hp.two_le
    omega
  have both (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) : False := by
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    have he : (p : ℤ) * 1 = (p : ℤ) * ((p : ℤ) * (u ^ 2 + 2 * v ^ 2)) := by
      calc
        _ = a ^ 2 + 2 * b ^ 2 := by simpa using hn
        _ = _ := by rw [hu, hv]; ring
    have h1 : (p : ℤ) ∣ 1 := ⟨_, mul_left_cancel₀ hpi.ne_zero he⟩
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1))
  have ha : ¬ (p : ℤ) ∣ a := by
    intro h
    have hh : (p : ℤ) ∣ 2 * b ^ 2 := by
      rw [show 2 * b ^ 2 = (p : ℤ) - a ^ 2 by rw [hn]; ring]
      exact dvd_sub (dvd_refl _) (by simpa [pow_two] using dvd_mul_of_dvd_left h a)
    exact both h (hpi.dvd_of_dvd_pow ((hpi.dvd_mul.mp hh).resolve_left h2))
  refine ⟨h2, ha, ?_⟩
  intro hb
  apply ha
  apply hpi.dvd_of_dvd_pow (n := 2)
  rw [show a ^ 2 = (p : ℤ) - 2 * b ^ 2 by rw [hn]; ring]
  exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right (by simpa [pow_two] using dvd_mul_of_dvd_left hb b) 2)

theorem split_recurrence {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hrep : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2) (m : ℕ) :
    count (p * m) + (if p ∣ m then count (m / p) else 0) = 2 * count m := by
  obtain ⟨a, b, hn⟩ := hrep
  obtain ⟨h2, ha, hb⟩ := prime_coordinates hp hp2 hn
  exact split_count hp hn ha hb h2

/-- At an inert prime every point has both coordinates divisible by p. -/
theorem inert_points {p m : ℕ} (hp : p.Prime) (hc : p % 8 = 5 ∨ p % 8 = 7) :
    points (p * m) = multiples p (p * m) := by
  let : Fact p.Prime := ⟨hp⟩
  apply Subset.antisymm _ (fun _ hz => hz.1)
  rintro ⟨x, y⟩ hz
  have hd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
    refine ⟨m, ?_⟩
    exact_mod_cast (show x ^ 2 + 2 * y ^ 2 = ((p * m : ℕ) : ℤ) from hz)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at he
  have hy : (y : ZMod p) = 0 := by
    by_contra hny
    have hh : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hny]
      linear_combination -he
    have h := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp hh
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using he
  exact ⟨hz, (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

theorem inert_recurrence {p : ℕ} (hp : p.Prime) (hc : p % 8 = 5 ∨ p % 8 = 7) (m : ℕ) :
    count (p * m) = if p ∣ m then count (m / p) else 0 := by
  rw [count, inert_points hp hc, multiples_count hp.pos]

theorem count_one : count 1 = 2 := by
  have hs : points 1 = {((1 : ℤ), (0 : ℤ)), (-1, 0)} := by
    ext ⟨x, y⟩
    constructor
    · intro h
      change x ^ 2 + 2 * y ^ 2 = 1 at h
      have hy : y = 0 := by
        by_contra hn
        have hpos := pow_pos (abs_pos.mpr hn) 2
        rw [sq_abs] at hpos
        nlinarith [sq_nonneg x]
      have hfactor : (x - 1) * (x + 1) = 0 := by rw [hy] at h; nlinarith
      rcases mul_eq_zero.mp hfactor with hx | hx
      · simp [show x = 1 by omega, hy]
      · simp [show x = -1 by omega, hy]
    · rintro (h | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        norm_num [points, norm]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (x, y) = (-1, 0) from h)
        norm_num [points, norm]
  rw [count, hs]
  simp

/-- Multiplication by √−2 bijects the points of norm m with those of norm 2m. -/
theorem ramified_recurrence (m : ℕ) : count (2 * m) = count m := by
  have heq : points (2 * m) = mulVec 0 1 '' points m := by
    apply Subset.antisymm _ (maps_norm (p := 2) (by norm_num))
    rintro ⟨x, y⟩ h
    have he : x ^ 2 + 2 * y ^ 2 = 2 * (m : ℤ) := by
      exact_mod_cast (show x ^ 2 + 2 * y ^ 2 = ((2 * m : ℕ) : ℤ) from h)
    have hd : (2 : ℤ) ∣ x ^ 2 := ⟨(m : ℤ) - y ^ 2, by linarith⟩
    have hpi : Prime (2 : ℤ) := by norm_num
    obtain ⟨t, rfl⟩ := hpi.dvd_of_dvd_pow hd
    refine ⟨(y, -t), ?_, ?_⟩
    · change y ^ 2 + 2 * (-t) ^ 2 = (m : ℤ)
      nlinarith only [he]
    · ext <;> simp [mulVec]
  have hi : Function.Injective (mulVec 0 1) := mul_injective (by norm_num)
  simpa only [count, heq] using ncard_image_of_injective (points m) hi

theorem split_power {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hrep : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2) (hd : ¬ p ∣ m) (e : ℕ) :
    count (p ^ e * m) = (e + 1) * count m := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [hd] using split_recurrence hp hp2 hrep m
  | more e h0 h1 =>
    have h := split_recurrence hp hp2 hrep (p ^ (e + 1) * m)
    have hprod : p * (p ^ (e + 1) * m) = p ^ (e + 2) * m := by ring
    have hp' : p ^ (e + 1) * m = p * (p ^ e * m) := by ring
    have hd' : p ∣ p ^ (e + 1) * m := ⟨_, hp'⟩
    rw [hprod, if_pos hd', show p ^ (e + 1) * m / p = p ^ e * m by rw [hp']; simp [hp.pos],
      h0, h1] at h
    nlinarith only [h]

theorem inert_power {p m : ℕ} (hp : p.Prime) (hc : p % 8 = 5 ∨ p % 8 = 7)
    (hd : ¬ p ∣ m) (e : ℕ) : count (p ^ e * m) = if Even e then count m else 0 := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [hd] using inert_recurrence hp hc m
  | more e h0 _ =>
    have h := inert_recurrence hp hc (p ^ (e + 1) * m)
    have hprod : p * (p ^ (e + 1) * m) = p ^ (e + 2) * m := by ring
    have hp' : p ^ (e + 1) * m = p * (p ^ e * m) := by ring
    have hd' : p ∣ p ^ (e + 1) * m := ⟨_, hp'⟩
    rw [hprod, if_pos hd', show p ^ (e + 1) * m / p = p ^ e * m by rw [hp']; simp [hp.pos], h0] at h
    have hv : Even (e + 2) ↔ Even e := by rw [Nat.even_iff, Nat.even_iff]; omega
    simpa only [hv] using h

theorem ramified_power (m e : ℕ) : count (2 ^ e * m) = count m := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 ^ (e + 1) * m = 2 * (2 ^ e * m) by ring, ramified_recurrence, ih]

end DiscriminantEightSignedFibers

/-
# Nonnegative norm coordinates for the triangular-square count

For m = 8r+1, a solution to a²+2b²=m has odd a and even b. Writing
a=2z+1 and b=2y identifies those solutions with the shifted form in
Sun's triangular-square count. The missing z=0 row contributes once
exactly when r is a square.
-/

namespace DiscriminantEightNormCounts

open Finset

def normCount (m : ℕ) : ℕ :=
  (((range (m + 1)) ×ˢ (range (m + 1))).filter
    (fun u : ℕ × ℕ => u.1 ^ 2 + 2 * u.2 ^ 2 = m)).card

theorem coordinates_mod_two {a b r : ℕ} (h : a ^ 2 + 2 * b ^ 2 = 8 * r + 1) :
    a % 2 = 1 ∧ b % 2 = 0 := by
  have table : ∀ x y : Fin 8, ((x : ℕ) ^ 2 + 2 * (y : ℕ) ^ 2) % 8 = 1 →
      (x : ℕ) % 2 = 1 ∧ (y : ℕ) % 2 = 0 := by decide
  have hc := ((Nat.mod_modEq a 8).pow 2).add
    ((Nat.ModEq.refl 2).mul ((Nat.mod_modEq b 8).pow 2))
  rw [h] at hc
  have hc' : ((a % 8) ^ 2 + 2 * (b % 8) ^ 2) % 8 = 1 := by
    change ((a % 8) ^ 2 + 2 * (b % 8) ^ 2) % 8 = (8 * r + 1) % 8 at hc
    omega
  have result := table ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩ hc'
  dsimp at result
  omega

private theorem coordinate_bounds {r y z : ℕ}
    (h : (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1) : y ≤ r ∧ z ≤ r := by
  constructor <;> nlinarith [Nat.le_mul_self z, Nat.le_mul_self y]

theorem lift_count (r N : ℕ) (hrN : r ≤ N) :
    normCount (8 * r + 1) =
      ∑ y ∈ range (N + 1), ∑ z ∈ range (N + 1),
        if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0 := by
  let T := ((range (N + 1)) ×ˢ (range (N + 1))).filter
    (fun u : ℕ × ℕ => (2 * u.2 + 1) ^ 2 + 8 * u.1 ^ 2 = 8 * r + 1)
  have hc : T.card = normCount (8 * r + 1) := by
    unfold normCount
    apply card_bij (fun w _ => (2 * w.2 + 1, 2 * w.1))
    · rintro ⟨y, z⟩ h
      obtain ⟨_, he⟩ := mem_filter.mp h
      change (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 at he
      obtain ⟨hy,hz⟩ := coordinate_bounds he
      simp only [mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, by nlinarith only [he]⟩
    · rintro ⟨y, z⟩ _ ⟨Y, Z⟩ _ he
      have hh := Prod.mk.inj he
      change 2 * z + 1 = 2 * Z + 1 ∧ 2 * y = 2 * Y at hh
      congr 1 <;> omega
    · rintro ⟨a, b⟩ h
      obtain ⟨_,he⟩ := mem_filter.mp h
      change a ^ 2 + 2 * b ^ 2 = 8 * r + 1 at he
      obtain ⟨ha,hb⟩ := coordinates_mod_two he
      let z := a / 2
      let y := b / 2
      have aa : 2 * z + 1 = a := by dsimp [z]; omega
      have bb : 2 * y = b := by dsimp [y]; omega
      have ht : (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 := by
        rw [← aa, ← bb] at he
        nlinarith only [he]
      obtain ⟨hy,hz⟩ := coordinate_bounds ht
      refine ⟨(y,z), ?_, Prod.ext aa bb⟩
      simp only [T, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, ht⟩
  rw [← hc]
  simp only [T, card_filter, sum_product]

private theorem square_count (r N : ℕ) (hrN : r ≤ N) :
    (∑ y ∈ range (N + 1), if y ^ 2 = r then 1 else 0) =
      (if r.sqrt ^ 2 = r then 1 else 0 : ℕ) := by
  have hroot (y : ℕ) (hy : y ^ 2 = r) : y = r.sqrt := by
    rw [← hy, Nat.sqrt_eq']
  by_cases h : r.sqrt ^ 2 = r
  · have hiff (y : ℕ) : y ^ 2 = r ↔ y = r.sqrt := ⟨hroot y, fun e => e ▸ h⟩
    have hs : r.sqrt < N + 1 := by have := Nat.sqrt_le_self r; omega
    simp [hiff, hs, h]
  · have hn (y : ℕ) : y ^ 2 ≠ r := by
      intro hy
      exact h (hroot y hy ▸ hy)
    simp [hn]

/-- Restore the triangular index zero to recover all nonnegative norm pairs. -/
theorem axis_correction (r N : ℕ) (hrN : r ≤ N) :
    normCount (8 * r + 1) =
      (∑ y ∈ range (N + 1), ∑ z ∈ Ico 1 (N + 1),
        if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0) +
      (if r.sqrt ^ 2 = r then 1 else 0 : ℕ) := by
  have split (y : ℕ) :
      (∑ z ∈ range (N + 1), if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0) =
      (∑ z ∈ Ico 1 (N + 1), if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0) +
      (if y ^ 2 = r then 1 else 0 : ℕ) := by
    have he : range (N + 1) = insert 0 (Ico 1 (N + 1)) := by ext k; simp; omega
    rw [he, sum_insert (by simp)]
    have hi : (2 * 0 + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 ↔ y ^ 2 = r := by
      constructor <;> intro h <;> omega
    simp only [hi]
    exact Nat.add_comm _ _
  rw [lift_count r N hrN]
  simp_rw [split]
  rw [sum_add_distrib, square_count r N hrN]

/-- Removing the positive-index cutoff gives the classical nonnegative norm-count identity. -/
theorem corrected_count_iff (r N : ℕ) (hrN : r ≤ N) (D : ℤ) :
    let sq : ℕ → ℤ := fun k => if k.sqrt ^ 2 = k then 1 else 0
    (2 * ((∑ y ∈ range (N + 1), ∑ z ∈ Ico 1 (N + 1),
      if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0 : ℕ) : ℤ) =
        D + sq (8 * r + 1) - 2 * sq r) ↔
      2 * (normCount (8 * r + 1) : ℤ) = D + sq (8 * r + 1) := by
  dsimp only
  rw [axis_correction r N hrN, Nat.cast_add]
  by_cases hs : r.sqrt ^ 2 = r <;> simp only [hs, if_true, if_false, Nat.cast_one, Nat.cast_zero] <;> omega

end DiscriminantEightNormCounts

/-
# The discriminant −8 divisor formula and the positive triangular index

The prime-power recurrences for integer norm representations agree with the
Euler factors of the quadratic-character divisor sum. In the progression
8r+1, the first coordinate is nonzero. Removing coordinate signs leaves
one correction for the possible axis point.
-/

namespace DiscriminantEightFormula

open DiscriminantEightSignedFibers DiscriminantEightDivisors
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

theorem signed_character (n : ℕ) (hn : n ≠ 0) :
    (count n : ℤ) = 2 * (character * ζ) n := by
  have hf : (character * ζ).IsMultiplicative := multiplicative.mul isMultiplicative_zeta.natCast
  revert hn
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one =>
    intro _
    rw [count_one, hf.map_one]
    norm_num
  | prime_pow_mul a p e hp hpa he ih =>
    intro _
    have ha : a ≠ 0 := by rintro rfl; exact hpa (dvd_zero _)
    have hcop : (p ^ e).Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left _
    rw [hf.map_mul_of_coprime hcop, prime_power hp e]
    rcases hp.eq_two_or_odd with rfl | ho
    · rw [ramified_power, ih ha]
      simp [localFactor]
    · have hp2 : p ≠ 2 := by omega
      by_cases hs : p % 8 = 1 ∨ p % 8 = 3
      · rw [split_power hp hp2 (DiscriminantEightRepresentations.split_prime hp hs) hpa,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, ih ha]
        simp only [localFactor, if_pos hs]
        ring
      · have hi : p % 8 = 5 ∨ p % 8 = 7 := by omega
        rw [inert_power hp hi hpa]
        by_cases hv : Even e
        · have hno := Nat.not_odd_iff_even.mpr hv
          simp [hv, localFactor, hs, hi, hno, ih ha]
        · have hodd := Nat.not_even_iff_odd.mp hv
          simp [hv, localFactor, hs, hi, hodd]

/-- The number of ordered signed integer pairs representing any positive n
is twice its sum of the quadratic character modulo eight over all divisors. -/
theorem signed_divisor (n : ℕ) (hn : n ≠ 0) :
    (count n : ℤ) = 2 * ∑ d ∈ n.divisors, weight d := by
  rw [signed_character n hn, coe_mul_zeta_apply]
  rfl

def rightHalf (m : ℕ) : Set (ℤ × ℤ) := {z | z ∈ points m ∧ 0 < z.1}

def quadrant (m : ℕ) : Set (ℤ × ℤ) := {z | z ∈ rightHalf m ∧ 0 ≤ z.2}

def axis (m : ℕ) : Set (ℤ × ℤ) := {z | z ∈ rightHalf m ∧ z.2 = 0}

def flipX (z : ℤ × ℤ) : ℤ × ℤ := (-z.1, z.2)

def flipY (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

@[simp] theorem flipX_twice (z : ℤ × ℤ) : flipX (flipX z) = z := by simp [flipX]

@[simp] theorem flipY_twice (z : ℤ × ℤ) : flipY (flipY z) = z := by simp [flipY]

theorem flipX_injective : Function.Injective flipX :=
  (show Function.LeftInverse flipX flipX from flipX_twice).injective

theorem flipY_injective : Function.Injective flipY :=
  (show Function.LeftInverse flipY flipY from flipY_twice).injective

@[simp] theorem flipX_mem {z : ℤ × ℤ} {m : ℕ} : flipX z ∈ points m ↔ z ∈ points m := by
  simp [points, DiscriminantEightSignedFibers.norm, flipX]

@[simp] theorem flipY_mem {z : ℤ × ℤ} {m : ℕ} : flipY z ∈ points m ↔ z ∈ points m := by
  simp [points, DiscriminantEightSignedFibers.norm, flipY]

theorem x_ne_zero {z : ℤ × ℤ} {m : ℕ} (hm : Odd m) (hz : z ∈ points m) : z.1 ≠ 0 := by
  intro hx
  have h : z.1 ^ 2 + 2 * z.2 ^ 2 = (m : ℤ) := hz
  have hd : (2 : ℤ) ∣ (m : ℤ) := ⟨z.2 ^ 2, by rw [← h, hx]; ring⟩
  have hdn := Int.natCast_dvd_natCast.mp hd
  have hodd := Nat.odd_iff.mp hm
  omega

theorem right_half_count {m : ℕ} (hm : Odd m) :
    count m = 2 * (rightHalf m).ncard := by
  have hu : rightHalf m ∪ flipX '' rightHalf m = points m := by
    ext z
    constructor
    · rintro (h | ⟨w, hw, rfl⟩)
      · exact h.1
      · exact flipX_mem.mpr hw.1
    · intro hz
      by_cases hx : 0 < z.1
      · exact Or.inl ⟨hz, hx⟩
      · have h0 := x_ne_zero hm hz
        exact Or.inr ⟨flipX z, ⟨flipX_mem.mpr hz, by change 0 < -z.1; omega⟩, flipX_twice _⟩
  have hd : Disjoint (rightHalf m) (flipX '' rightHalf m) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨_, hz⟩ ⟨w, ⟨_, hw⟩, rfl⟩
    change 0 < -w.1 at hz
    omega
  have hf : (rightHalf m).Finite := (finite_points m).subset (fun _ h => h.1)
  rw [count, ← hu, Set.ncard_union_eq hd hf (hf.image flipX), Set.ncard_image_of_injective _ flipX_injective,
    two_mul]

theorem quadrant_count (m : ℕ) :
    (rightHalf m).ncard + (axis m).ncard = 2 * (quadrant m).ncard := by
  have hu : quadrant m ∪ flipY '' quadrant m = rightHalf m := by
    ext z
    constructor
    · rintro (h | ⟨w, hw, rfl⟩)
      · exact h.1
      · exact ⟨flipY_mem.mpr hw.1.1, hw.1.2⟩
    · intro h
      by_cases hy : 0 ≤ z.2
      · exact Or.inl ⟨h, hy⟩
      · exact Or.inr ⟨flipY z, ⟨⟨flipY_mem.mpr h.1, h.2⟩, by change 0 ≤ -z.2; omega⟩, flipY_twice _⟩
  have hi : quadrant m ∩ flipY '' quadrant m = axis m := by
    ext z
    constructor
    · rintro ⟨⟨hr, hz⟩, w, ⟨_, hw⟩, rfl⟩
      change 0 ≤ -w.2 at hz
      exact ⟨hr, by change -w.2 = 0; omega⟩
    · rintro ⟨hr, hy⟩
      have hq : z ∈ quadrant m := ⟨hr, by omega⟩
      exact ⟨hq, z, hq, by cases z; simp_all [flipY]⟩
  have hf : (quadrant m).Finite := (finite_points m).subset (fun _ h => h.1.1)
  have hh := Set.ncard_union_add_ncard_inter (quadrant m) (flipY '' quadrant m) hf (hf.image _)
  rw [hu, hi, Set.ncard_image_of_injective _ flipY_injective] at hh
  simpa only [two_mul] using hh

/-- The positive part of the horizontal axis contributes one point precisely
when m is a nonzero square. -/
theorem axis_count (m : ℕ) (hm : 0 < m) : (axis m).ncard = if m.sqrt ^ 2 = m then 1 else 0 := by
  have only_point {z : ℤ × ℤ} (h : z ∈ axis m) : m.sqrt ^ 2 = m ∧ z = ((m.sqrt : ℤ), 0) := by
    obtain ⟨⟨hz, hx⟩, hy⟩ := h
    have he : z.1 ^ 2 + 2 * z.2 ^ 2 = (m : ℤ) := hz
    have hcast : (z.1.toNat : ℤ) = z.1 := Int.toNat_of_nonneg hx.le
    have hnat : z.1.toNat ^ 2 = m := by
      have hint : (z.1.toNat : ℤ) ^ 2 = (m : ℤ) := by simpa [hcast, hy] using he
      exact_mod_cast hint
    have hroot : z.1.toNat = m.sqrt := by rw [← hnat, Nat.sqrt_eq']
    exact ⟨hroot ▸ hnat, Prod.ext (hcast.symm.trans (congrArg (fun k : ℕ => (k : ℤ)) hroot)) hy⟩
  by_cases hs : m.sqrt ^ 2 = m
  · have hx : 0 < m.sqrt := Nat.pos_of_ne_zero (by intro hz; rw [hz] at hs; norm_num at hs; omega)
    have hpoint : (((m.sqrt : ℤ), 0) : ℤ × ℤ) ∈ axis m := by
      refine ⟨⟨?_, by change (0 : ℤ) < m.sqrt; exact_mod_cast hx⟩, rfl⟩
      change (m.sqrt : ℤ) ^ 2 + 2 * 0 ^ 2 = (m : ℤ)
      exact_mod_cast (by simpa using hs : m.sqrt ^ 2 + 2 * 0 ^ 2 = m)
    have hset : axis m = {((m.sqrt : ℤ), (0 : ℤ))} := by
      ext z
      exact ⟨fun h => (only_point h).2, fun h => (show z = _ from h) ▸ hpoint⟩
    simp [hset, hs]
  · have hset : axis m = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hs (only_point h).1)
    simp [hset, hs]

theorem quadrant_eq_nat {m : ℕ} (hm : Odd m) :
    (quadrant m).ncard = DiscriminantEightNormCounts.normCount m := by
  let F := (((range (m + 1)) ×ˢ (range (m + 1))).filter
    (fun w : ℕ × ℕ => w.1 ^ 2 + 2 * w.2 ^ 2 = m))
  let g (w : ℕ × ℕ) : ℤ × ℤ := ((w.1 : ℤ), (w.2 : ℤ))
  have hg : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨u, v⟩ h
    have h1 : (a : ℤ) = u := congrArg Prod.fst h
    have h2 : (b : ℤ) = v := congrArg Prod.snd h
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  have heq : quadrant m = g '' (F : Set (ℕ × ℕ)) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨hz, hx⟩, hy⟩
      change 0 < x at hx
      change 0 ≤ y at hy
      have hxi : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
      have hyi : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy
      have he : x.toNat ^ 2 + 2 * y.toNat ^ 2 = m := by
        have hh : (x.toNat : ℤ) ^ 2 + 2 * (y.toNat : ℤ) ^ 2 = (m : ℤ) := by
          rw [hxi, hyi]
          exact hz
        exact_mod_cast hh
      have hbx : x.toNat ≤ m := by nlinarith [Nat.le_mul_self x.toNat]
      have hby : y.toNat ≤ m := by nlinarith [Nat.le_mul_self y.toNat]
      refine ⟨(x.toNat, y.toNat), ?_, Prod.ext hxi hyi⟩
      change (x.toNat, y.toNat) ∈ F
      simpa only [F, mem_filter, mem_product, mem_range] using
        And.intro (And.intro (by omega : x.toNat < m + 1) (by omega : y.toNat < m + 1)) he
    · rintro ⟨⟨a, b⟩, hw, hpair⟩
      rw [← hpair]
      have hnat : a ^ 2 + 2 * b ^ 2 = m := (mem_filter.mp (show (a, b) ∈ F from hw)).2
      have hz : g (a, b) ∈ points m := by
        change (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = (m : ℤ)
        exact_mod_cast hnat
      have hxa := x_ne_zero hm hz
      change (a : ℤ) ≠ 0 at hxa
      exact ⟨⟨hz, by change 0 < (a : ℤ); omega⟩, by change 0 ≤ (b : ℤ); positivity⟩
  rw [heq, Set.ncard_image_of_injective _ hg, Set.ncard_coe_finset]
  rfl

/-- The exact nonnegative count for any positive odd integer. -/
theorem nonneg_divisor {m : ℕ} (hm : Odd m) :
    2 * (DiscriminantEightNormCounts.normCount m : ℤ) =
      (∑ d ∈ m.divisors, weight d) + (if m.sqrt ^ 2 = m then 1 else 0) := by
  have hp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hr := right_half_count hm
  have hq := quadrant_count m
  rw [axis_count m hp, quadrant_eq_nat hm] at hq
  have hd := signed_divisor m hp.ne'
  have hr' : (count m : ℤ) = 2 * ((rightHalf m).ncard : ℤ) := by exact_mod_cast hr
  by_cases hs : m.sqrt ^ 2 = m
  · simp only [hs, if_true] at hq ⊢
    have hq' : ((rightHalf m).ncard : ℤ) + 1 =
        2 * (DiscriminantEightNormCounts.normCount m : ℤ) := by exact_mod_cast hq
    linarith
  · simp only [hs, if_false, add_zero] at hq ⊢
    have hq' : ((rightHalf m).ncard : ℤ) =
        2 * (DiscriminantEightNormCounts.normCount m : ℤ) := by exact_mod_cast hq
    linarith

/-- The full triangular-square identity at a positive triangular index.
This is the first hypothesis of the A262813 reduction, with the character
spelled out in that file. -/
theorem triangular_identity (r N : ℕ) (hr : r ≤ N) :
    (2 : ℤ) * ((∑ y ∈ range (N + 1), ∑ z ∈ Ico 1 (N + 1),
      if (2 * z + 1) ^ 2 + 8 * y ^ 2 = 8 * r + 1 then 1 else 0 : ℕ) : ℤ) =
      (∑ d ∈ (8 * r + 1).divisors, weight d) +
        (if (8 * r + 1).sqrt ^ 2 = 8 * r + 1 then 1 else 0) -
        2 * (if r.sqrt ^ 2 = r then 1 else 0) := by
  apply (DiscriminantEightNormCounts.corrected_count_iff r N hr _).mpr
  exact nonneg_divisor (m := 8 * r + 1) ⟨4 * r, by omega⟩

end DiscriminantEightFormula

end OMA.A262813Norm

theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R1_H2_R1.H1 := by
  intro r N hr
  exact OMA.A262813Norm.DiscriminantEightFormula.triangular_identity r N hr
