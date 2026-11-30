import FormalConjectures.OEIS.«262813»
import Mathlib

/-!
# Simultaneous failure of finitely many square-triangular shifts

For any finite set of offsets there is an arithmetic progression of cube
bases X for which X³+10 avoids every listed offset plus a square and a
triangular number. Each X³+10 still has two explicit positive-index
representations, since 10 = 0²+T₄ = 2²+T₃.
-/

namespace CubeShiftObstruction

open Finset

theorem inert_coordinates {p x y : ℕ} (hp : p.Prime) (hi : p % 8 = 5 ∨ p % 8 = 7)
    (hd : p ∣ x ^ 2 + 2 * y ^ 2) : p ∣ x ∧ p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (x ^ 2 + 2 * y ^ 2) p).mpr hd
  push_cast at hz
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hne]
      linear_combination -hz
    have hcls := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp hs
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using hz
  exact ⟨(ZMod.natCast_eq_zero_iff x p).mp hx, (ZMod.natCast_eq_zero_iff y p).mp hy⟩

/-- A norm cannot be congruent to 7p modulo p² for an inert prime p > 7. -/
theorem forbidden_norm {p u v : ℕ} (hp : p.Prime) (h7 : p % 8 = 7) (hgt : 7 < p) :
    ¬ u ^ 2 + 2 * v ^ 2 ≡ 7 * p [MOD p ^ 2] := by
  intro hn
  have h1 : u ^ 2 + 2 * v ^ 2 ≡ 7 * p [MOD p] :=
    hn.of_dvd (by rw [pow_two]; exact dvd_mul_right _ _)
  have hd : p ∣ u ^ 2 + 2 * v ^ 2 := Nat.modEq_zero_iff_dvd.mp
    (h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p 7)))
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_coordinates hp (Or.inr h7) hd
  have h2 : p ^ 2 ∣ u ^ 2 + 2 * v ^ 2 := ⟨a ^ 2 + 2 * b ^ 2, by rw [ha, hb]; ring⟩
  have hbad := Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
  rw [pow_two, Nat.mul_comm 7 p, Nat.mul_dvd_mul_iff_left hp.pos] at hbad
  have hle := Nat.le_of_dvd (by decide : 0 < 7) hbad
  omega

/-- Cubing is surjective on units modulo p² for any prime p congruent to 2 modulo 3. -/
theorem cube_root {p C : ℕ} (hp : p.Prime) (hc : p % 3 = 2) (hu : ¬ p ∣ C) :
    ∃ x : ℕ, x ^ 3 ≡ C [MOD p ^ 2] := by
  let t := Nat.totient (p ^ 2)
  have hq : t % 3 = 2 := by
    have hphi : t = p * (p - 1) := by
      dsimp [t]
      rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
      simp
    rw [hphi, Nat.mul_mod, hc, show (p - 1) % 3 = 1 by omega]
  have hu' : C.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hu).symm.pow_right 2
  have he : C ^ t ≡ 1 [MOD p ^ 2] := Nat.ModEq.pow_totient hu'
  refine ⟨C ^ ((t + 1) / 3), ?_⟩
  rw [← pow_mul, show (t + 1) / 3 * 3 = t + 1 by omega, pow_succ C t]
  simpa only [one_mul] using he.mul_right C

/-- A single offset gives a prime-square congruence on the cube base. -/
theorem block_offset (s p : ℕ) (hp : p.Prime) (hclass : p ≡ 23 [MOD 24])
    (hlarge : 8 * s + 100 < p) :
    ∃ b : ℕ, ∀ X : ℕ, X ≡ b [MOD p ^ 2] → ∀ y z : ℕ,
      s + y ^ 2 + Nat.triangular z ≠ X ^ 3 + 10 := by
  have hmod : p % 24 = 23 := hclass
  have h7 : p % 8 = 7 := by omega
  have h3 : p % 3 = 2 := by omega
  let A := (7 * p - 1) / 8
  let C := s + A - 10
  have ha : 8 * A + 1 = 7 * p := by dsimp [A]; omega
  have hC : C + 10 = s + A := by dsimp [C]; omega
  have he : 8 * C + 81 = 8 * s + 7 * p := by omega
  have hu : ¬ p ∣ C := by
    intro hd
    have h8 : (8 * C) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd 8)
    have hleft : (8 * C + 81) % p = 81 := by
      rw [Nat.add_mod, h8, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hright : (8 * s + 7 * p) % p = 8 * s := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 8 * s < p)]
    rw [he, hright] at hleft
    omega
  obtain ⟨b, hb⟩ := cube_root hp h3 hu
  refine ⟨b, ?_⟩
  intro X hX y z hsum
  have hXC : X ^ 3 ≡ C [MOD p ^ 2] := (hX.pow 3).trans hb
  have hh := hXC.add_right 10
  rw [hC, ← hsum, Nat.add_assoc] at hh
  have hr := Nat.ModEq.add_left_cancel' s hh
  have hnorm := (hr.mul_left 8).add_right 1
  rw [ha] at hnorm
  have ht : Nat.triangular z * 2 = z * (z + 1) := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)
  have hval : (2 * z + 1) ^ 2 + 2 * (2 * y) ^ 2 = 8 * (y ^ 2 + Nat.triangular z) + 1 := by
    nlinarith only [ht]
  exact forbidden_norm hp h7 (by omega) (hval ▸ hnorm)

/-- A single nonempty residue class of cube bases excludes every offset in a finite set. -/
theorem progression (S : Finset ℕ) :
    ∃ a q : ℕ, 0 < q ∧ ∀ X : ℕ, X ≡ a [MOD q] → ∀ s ∈ S, ∀ y z : ℕ,
      s + y ^ 2 + Nat.triangular z ≠ X ^ 3 + 10 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 1, by decide, by simp⟩
  | @insert s S hs ih =>
    obtain ⟨a, q, hq, hS⟩ := ih
    obtain ⟨p, hgt, hp, hc⟩ := Nat.forall_exists_prime_gt_and_modEq
      (q + 8 * s + 100) (q := 24) (a := 23) (by decide) (by decide)
    obtain ⟨b, hb⟩ := block_offset s p hp hc (by omega)
    have hnd : ¬ p ∣ q := fun h => by have := Nat.le_of_dvd hq h; omega
    have co : q.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2
    let w := Nat.chineseRemainder co a b
    refine ⟨w.val, q * p ^ 2, Nat.mul_pos hq (pow_pos hp.pos 2), ?_⟩
    intro X hX v hv y z
    rcases mem_insert.mp hv with rfl | hvS
    · exact hb X ((hX.of_dvd (dvd_mul_left _ _)).trans w.property.2) y z
    · exact hS X ((hX.of_dvd (dvd_mul_right _ _)).trans w.property.1) v hvS y z

/-- The smallest usable cube index is unbounded even among n = X³+10,
where (X,0,4) and (X,2,3) already give two different representations. -/
theorem unbounded_first_cube (B L : ℕ) :
    ∃ X > L, X ^ 3 + 0 ^ 2 + Nat.triangular 4 = X ^ 3 + 10 ∧
      X ^ 3 + 2 ^ 2 + Nat.triangular 3 = X ^ 3 + 10 ∧
      ∀ x ≤ B, ∀ y z : ℕ, x ^ 3 + y ^ 2 + Nat.triangular z ≠ X ^ 3 + 10 := by
  obtain ⟨a, q, hq, hall⟩ := progression ((range (B + 1)).image (fun x => x ^ 3))
  let X := a + (L + 1) * q
  have hlarge : L < X := by
    have hmul : (L + 1) ≤ (L + 1) * q := Nat.le_mul_of_pos_right _ hq
    dsimp [X]
    omega
  have hmod : X ≡ a [MOD q] := by simp [X, Nat.ModEq, Nat.add_mod]
  refine ⟨X, hlarge, by norm_num [Nat.triangular], by norm_num [Nat.triangular], ?_⟩
  intro x hx y z
  exact hall X hmod _ (mem_image.mpr ⟨x, mem_range.mpr (by omega), rfl⟩) y z

set_option maxHeartbeats 800000 in
/-- The least cube base in a real example is exactly 17. The seventeen
smaller bases have prime divisors of odd valuation in the transformed norm. -/
theorem least_cube_example :
    17 ^ 3 + 2048725 ^ 2 + Nat.triangular 2172454 = 6557053407823 ∧
    ∀ x < 17, ∀ y z : ℕ, x ^ 3 + y ^ 2 + Nat.triangular z ≠ 6557053407823 := by
  refine ⟨by decide, ?_⟩
  let ps : List ℕ := [5, 13, 223, 13, 2389, 5, 71, 37, 229, 13, 5, 277, 23, 109, 13, 5, 13]
  have cert : ∀ i : Fin 17, let p := ps[i.val]?.getD 0
      let m := 8 * (6557053407823 - i.val ^ 3) + 1
      p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ m ∧ ¬ p ^ 2 ∣ m := by
    intro i
    fin_cases i <;> norm_num [ps, Nat.dvd_iff_mod_eq_zero]
  intro x hx y z heq
  obtain ⟨hp, hi, hd, hnd⟩ := cert ⟨x, hx⟩
  let p := ps[x]?.getD 0
  have hr : y ^ 2 + Nat.triangular z = 6557053407823 - x ^ 3 := by omega
  have ht : Nat.triangular z * 2 = z * (z + 1) := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)
  have hn : (2 * z + 1) ^ 2 + 2 * (2 * y) ^ 2 = 8 * (6557053407823 - x ^ 3) + 1 := by
    rw [← hr]
    nlinarith only [ht]
  have hm : p ∣ (2 * z + 1) ^ 2 + 2 * (2 * y) ^ 2 := hn ▸ hd
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inert_coordinates hp hi hm
  apply hnd
  rw [← hn]
  exact ⟨a ^ 2 + 2 * b ^ 2, by rw [ha, hb]; ring⟩

end CubeShiftObstruction
