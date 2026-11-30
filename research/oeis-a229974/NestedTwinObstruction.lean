import Mathlib

/-!
# A factorial obstruction to fixed pairs in A229974

If a,b are small positive coordinates and n is a multiple of (4B³+1)!,
then both endpoints 2ab(n-a-b) ± 1 have explicit proper divisors.
-/

namespace NestedTwinObstruction

def modulus (B : ℕ) : ℕ := (4 * B ^ 3 + 1).factorial

private theorem complementary_composites {A s z : ℕ} (hA : 2 ≤ A) (hs : 2 ≤ s)
    (gap : s + 2 ≤ z) (dplus : A * s + 1 ∣ s + z) (dminus : A * s - 1 ∣ s + z) :
    ¬ (A * z - 1).Prime ∧ ¬ (A * z + 1).Prime := by
  have base : 4 ≤ A * s := (by decide : 4 ≤ 2 * 2).trans (Nat.mul_le_mul hA hs)
  have spread := Nat.mul_le_mul_left A gap
  rw [Nat.mul_add] at spread
  have bad (D w : ℕ) (hD : 1 < D) (hw : D < w) (hd : D ∣ s + z)
      (eq : w + D = A * (s + z)) : ¬ w.Prime := by
    intro hp
    have all : D ∣ w + D := eq ▸ dvd_mul_of_dvd_right hd A
    have dw : D ∣ w := (Nat.dvd_add_left (dvd_refl D)).mp all
    rcases (Nat.dvd_prime hp).mp dw with h | h <;> omega
  constructor
  · apply bad (A * s + 1) _ (by omega) (by omega) dplus
    rw [Nat.mul_add]
    omega
  · apply bad (A * s - 1) _ (by omega) (by omega) dminus
    rw [Nat.mul_add]
    omega

/-- At all sufficiently large multiples of the same factorial, every bounded positive
pair simultaneously makes both final endpoints composite. -/
theorem both_composite {B a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (aB : a ≤ B) (bB : b ≤ B)
    (large : 4 * B + 2 ≤ a + b + z) (divides : modulus B ∣ a + b + z) :
    ¬ (2 * a * b * z - 1).Prime ∧ ¬ (2 * a * b * z + 1).Prime := by
  have bound : 2 * a * b * (a + b) ≤ 4 * B ^ 3 := calc
    _ = 2 * (a * b) * (a + b) := by ring
    _ ≤ 2 * (B * B) * (2 * B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul aB bB)) (by omega)
    _ = _ := by ring
  have hA : 2 ≤ 2 * a * b :=
    (by decide : 2 ≤ 2 * 1 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
  have min : 4 ≤ 2 * a * b * (a + b) :=
    (by decide : 4 ≤ 2 * 2).trans (Nat.mul_le_mul hA (by omega))
  apply complementary_composites (s := a + b) hA (by omega) (by omega)
  · exact (Nat.dvd_factorial (by omega) (by omega : 2 * a * b * (a + b) + 1 ≤ 4 * B ^ 3 + 1)).trans divides
  · exact (Nat.dvd_factorial (by omega) (by omega : 2 * a * b * (a + b) - 1 ≤ 4 * B ^ 3 + 1)).trans divides

def TwoLarge (B x y z : ℕ) : Prop :=
  (B < x ∨ B < y) ∧ (B < x ∨ B < z) ∧ (B < y ∨ B < z)

/-- Already one prime endpoint forces at least two of the three coordinates above B. -/
theorem two_large {B x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (large : 4 * B + 2 ≤ x + y + z) (divides : modulus B ∣ x + y + z)
    (prime : (2 * x * y * z - 1).Prime ∨ (2 * x * y * z + 1).Prime) :
    TwoLarge B x y z := by
  have pair {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (sum : a + b + c = x + y + z)
      (prod : 2 * a * b * c = 2 * x * y * z) : B < a ∨ B < b := by
    by_contra! small
    obtain ⟨lm, lp⟩ := both_composite ha hb small.1 small.2 (sum ▸ large) (sum ▸ divides)
    rw [prod] at lm lp
    exact prime.elim lm lp
  exact ⟨pair hx hy rfl rfl, pair hx hz (c := y) (by omega) (by ring),
    pair hy hz (c := x) (by omega) (by ring)⟩

/-- The obstructed inputs include an arithmetic progression past every threshold. -/
theorem unbounded_obstruction (B K : ℕ) :
    ∃ n > K, 810 < n ∧ ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x + y + z = n →
      ((2 * x * y * z - 1).Prime ∨ (2 * x * y * z + 1).Prime) → TwoLarge B x y z := by
  let t := K + 4 * B + 812
  let n := modulus B * t
  have one : 1 ≤ modulus B := Nat.factorial_pos _
  have big : t ≤ n := le_mul_of_one_le_left (Nat.zero_le t) one
  have dn : modulus B ∣ n := dvd_mul_right _ _
  refine ⟨n, by dsimp [t] at big; omega, by dsimp [t] at big; omega, ?_⟩
  intro x y z hx hy hz sum prime
  apply two_large hx hy hz _ (sum ▸ dn) prime
  dsimp [t] at big
  omega

private theorem coprime_flanks {m a : ℕ} (hd : m ∣ a) (ha : 0 < a) :
    m.Coprime (a - 1) ∧ m.Coprime (a + 1) := by
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp pm pw
    have h : p ∣ a - (a - 1) := Nat.dvd_sub (pm.trans hd) pw
    rw [show a - (a - 1) = 1 by omega] at h
    exact hp.not_dvd_one h
  · apply Nat.coprime_of_dvd
    intro p hp pm pw
    have h : p ∣ (a + 1) - a := Nat.dvd_sub pw (pm.trans hd)
    rw [show (a + 1) - a = 1 by omega] at h
    exact hp.not_dvd_one h

/-- Any fixed local sieve is passed for every large input. The first pair is 5,7 and
all four remaining endpoints are simultaneously coprime to the chosen modulus. -/
theorem local_admissibility (m n : ℕ) (hm : 0 < m) (hn : m + 3 < n) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧
      m.Coprime (2 * x * y - 1) ∧ m.Coprime (2 * x * y + 1) ∧
      m.Coprime (2 * x * y * z - 1) ∧ m.Coprime (2 * x * y * z + 1) := by
  let z := n - 3 - m
  have hz : 0 < z := by dsimp [z]; omega
  have mid : m ∣ 2 * 3 * m := dvd_mul_left _ _
  have last : m ∣ 2 * 3 * m * z := dvd_mul_of_dvd_left mid z
  obtain ⟨a, b⟩ := coprime_flanks mid (by positivity)
  obtain ⟨c, d⟩ := coprime_flanks last (by positivity)
  exact ⟨3, m, z, by decide, hm, hz, by dsimp [z]; omega, by decide, by decide, a, b, c, d⟩

def Witness (n x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
    (2 * x - 1).Prime ∧ (2 * x + 1).Prime ∧
    (2 * x * y - 1).Prime ∧ (2 * x * y + 1).Prime ∧
    (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime

/-- Under Sun's small-first-coordinate conjecture, the two later factors must
simultaneously exceed any prescribed bound in some genuine representation. -/
theorem large_later_factors
    (cover : ∀ n : ℕ, 810 < n → ∃ x y z : ℕ, (x = 2 ∨ x = 3 ∨ x = 6) ∧ Witness n x y z)
    (B K : ℕ) : ∃ n x y z : ℕ, K < n ∧ Witness n x y z ∧ B < y ∧ B < z := by
  obtain ⟨n, hn, h810, obstruct⟩ := unbounded_obstruction (max B 6) K
  obtain ⟨x, y, z, small, witness⟩ := cover n h810
  have data := witness
  obtain ⟨hx, hy, hz, sum, _, _, _, _, last, _⟩ := data
  have h := obstruct x y z hx hy hz sum (Or.inl last)
  unfold TwoLarge at h
  have xb : x ≤ max B 6 := (show x ≤ 6 by omega).trans (le_max_right ..)
  have b := le_max_left B 6
  exact ⟨n, x, y, z, hn, witness, by omega, by omega⟩

set_option maxRecDepth 8000 in
theorem witness_94558 : Witness 94558 3 92960 1595 := by
  norm_num [Witness]

end NestedTwinObstruction
