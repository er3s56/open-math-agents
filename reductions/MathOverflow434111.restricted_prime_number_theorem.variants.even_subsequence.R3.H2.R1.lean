import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3

/-! # Removing composite prime powers from the weighted prefix-prime count

Theorem 2 of Javier Cilleruelo and Florian Luca, On the sum of the first n primes,
Quarterly Journal of Mathematics 59 (2008), 475–486, DOI 10.1093/qmath/ham055,
implies H1 by the checked estimate below. Its bound applies to all square prefix sums. H2 is a coarse
growth estimate that also follows from the elementary Chebyshev lower bound
for the prime-counting function. Every exponent at least three contributes to
an error of size at most four times m raised to 17/18.
-/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3_H2_R1

open MathOverflow434111 Filter Asymptotics
open scoped Classical ArithmeticFunction Topology

/-- Only square prefixes need a separate estimate. Cilleruelo--Luca's
Theorem 2 implies this weaker asymptotic by `doubled_square_rate` below. -/
def H1 : Prop :=
  (fun m : ℕ ↦ (((Finset.Icc 1 (2*m)).filter (fun i ↦ IsSquare (S i))).card : ℝ))
    =o[atTop] (fun m ↦ (m:ℝ)/Real.log m)

/-- Subcubic growth suffices to count all remaining proper prime powers. -/
def H2 : Prop := ∀ᶠ m : ℕ in atTop, (S (2*m) : ℝ) ≤ (m : ℝ)^(8/3 : ℝ)

theorem prefix_strict : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [S, Finset.sum_range_succ]
  exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime n).pos

lemma prefix_two_ge {k : ℕ} (h : 1 ≤ k) : 2 ≤ S (2*k) := by
  have h₀ : S 1 = 2 := by simp [S, Nat.nth_prime_zero_eq_two]
  calc
    2 = S 1 := h₀.symm
    _ ≤ S (2*k) := prefix_strict.monotone (by omega)

lemma count_composite_powers (m B E : ℕ)
    (hb : ∀ p : ℕ, p^3 ≤ S (2*m) → p ≤ B)
    (he : ∀ e : ℕ, 2^e ≤ S (2*m) → e ≤ E) :
    ((Finset.Icc 1 m).filter (fun k ↦ ¬(S (2*k)).Prime ∧ IsPrimePow (S (2*k)) ∧
      ¬ IsSquare (S (2*k)))).card ≤ (B + 1)*(E + 1) := by
  classical
  let I := (Finset.Icc 1 m).filter (fun k ↦ ¬(S (2*k)).Prime ∧ IsPrimePow (S (2*k)) ∧
    ¬ IsSquare (S (2*k)))
  let pairs := (Finset.range (B+1)) ×ˢ (Finset.range (E+1))
  let val := fun pr : ℕ × ℕ ↦ pr.1^pr.2
  have hinj : Function.Injective (fun k ↦ S (2*k)) := fun i j hij ↦ by
    have h := prefix_strict.injective hij
    omega
  have hsubset : I.image (fun k ↦ S (2*k)) ⊆ pairs.image val := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hkm, hnp, hpower, hnsq⟩ := Finset.mem_filter.mp hk
    obtain ⟨p, e, hp, hep, hpe⟩ := (isPrimePow_nat_iff _).mp hpower
    have hhigh : 3 ≤ e := by
      by_contra! hlow
      rcases (show e = 1 ∨ e = 2 by omega) with rfl | rfl
      · have hval : p = S (2*k) := by simpa using hpe
        exact hnp (hval ▸ hp)
      · exact hnsq ⟨p, by simpa [pow_two] using hpe.symm⟩
    have hl : p^e ≤ S (2*m) := by
      rw [hpe]
      exact prefix_strict.monotone (by have h := (Finset.mem_Icc.mp hkm).2; omega)
    have hbase := hb p ((Nat.pow_le_pow_right hp.pos hhigh).trans hl)
    have hexp := he e ((Nat.pow_le_pow_left hp.two_le e).trans hl)
    apply Finset.mem_image.mpr
    exact ⟨(p,e), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, hpe⟩
  change I.card ≤ _
  calc
    _ = (I.image (fun k ↦ S (2*k))).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (pairs.image val).card := Finset.card_le_card hsubset
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs]

lemma square_count_le (m : ℕ) :
    ((Finset.Icc 1 m).filter (fun k ↦ IsSquare (S (2*k)))).card ≤
      ((Finset.Icc 1 (2*m)).filter (fun i ↦ IsSquare (S i))).card := by
  classical
  let sq := (Finset.Icc 1 m).filter (fun k ↦ IsSquare (S (2*k)))
  have hi : Function.Injective (fun k : ℕ ↦ 2*k) := fun i j h ↦ by
    change 2*i = 2*j at h
    omega
  change sq.card ≤ _
  rw [← Finset.card_image_of_injective sq hi]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hk, hsq⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk₁, hkm⟩ := Finset.mem_Icc.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsq⟩

/-- All nonprime weight is charged to a square prefix or to a pair consisting
of a base and an exponent at least three. -/
theorem finite_weight_bound (m B E : ℕ)
    (hb : ∀ p : ℕ, p^3 ≤ S (2*m) → p ≤ B)
    (he : ∀ e : ℕ, 2^e ≤ S (2*m) → e ≤ E) :
    (∑ k ∈ Finset.Icc 1 m,
      if (S (2*k)).Prime then 0 else Λ (S (2*k)) / Real.log (S (2*k))) ≤
    (((Finset.Icc 1 (2*m)).filter (fun i ↦ IsSquare (S i))).card : ℝ) +
      (B+1 : ℕ)*(E+1 : ℕ) := by
  classical
  let I := Finset.Icc 1 m
  let Q := fun k ↦ IsSquare (S (2*k))
  let A := fun k ↦ ¬(S (2*k)).Prime ∧ IsPrimePow (S (2*k)) ∧ ¬ Q k
  have hw (k : ℕ) (hk : k ∈ I) :
      (if (S (2*k)).Prime then 0 else Λ (S (2*k)) / Real.log (S (2*k))) ≤
        (if Q k then (1:ℝ) else 0) + (if A k then 1 else 0) := by
    have ht := prefix_two_ge (Finset.mem_Icc.mp hk).1
    have hl : 0 < Real.log (S (2*k)) := Real.log_pos (by exact_mod_cast (show 1 < S (2*k) by omega))
    have hle : Λ (S (2*k)) / Real.log (S (2*k)) ≤ 1 :=
      (div_le_one hl).mpr ArithmeticFunction.vonMangoldt_le_log
    by_cases hp : (S (2*k)).Prime <;> by_cases hq : Q k <;> by_cases hpow : IsPrimePow (S (2*k)) <;>
      simp [A, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr, *] at *
  calc
    _ ≤ ∑ k ∈ I, ((if Q k then 1 else 0 : ℝ) + (if A k then 1 else 0)) := Finset.sum_le_sum hw
    _ = ((I.filter Q).card : ℝ) + ((I.filter A).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
    _ ≤ _ := by
      have h₁ := square_count_le m
      have h₂ := count_composite_powers m B E hb he
      change (((Finset.Icc 1 m).filter (fun k ↦ IsSquare (S (2*k)))).card : ℝ) + _ ≤ _
      exact add_le_add (by exact_mod_cast h₁) (by exact_mod_cast h₂)

lemma log_nat_small (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, Real.log m ≤ c * (m : ℝ)^r := by
  have h := ((isLittleO_log_rpow_atTop hr).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound hc
  filter_upwards [h] with m hm
  simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg m),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) r)] using hm

lemma higher_power_envelope (hS : ∀ᶠ m : ℕ in atTop, (S (2*m) : ℝ) ≤ (m : ℝ)^(8/3 : ℝ)) :
    ∀ᶠ m : ℕ in atTop,
      (∑ k ∈ Finset.Icc 1 m, if (S (2*k)).Prime then 0 else
        Λ (S (2*k)) / Real.log (S (2*k))) ≤
      (((Finset.Icc 1 (2*m)).filter (fun i ↦ IsSquare (S i))).card : ℝ) +
        4*(m : ℝ)^(17/18 : ℝ) := by
  classical
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hS, eventually_ge_atTop 2,
    log_nat_small (1/18) (3/8 * Real.log 2) (by norm_num) (by positivity)] with m hsize hm hsmall
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ : (0:ℝ) < m := by linarith
  let B := ⌊(m : ℝ)^(8/9 : ℝ)⌋₊
  let E := ⌊(m : ℝ)^(1/18 : ℝ)⌋₊
  have hb (p : ℕ) (h : p^3 ≤ S (2*m)) : p ≤ B := by
    apply Nat.le_floor
    have h₁ : (p : ℝ)^3 ≤ (S (2*m) : ℝ) := by exact_mod_cast h
    calc
      (p : ℝ) = ((p : ℝ)^(3:ℕ))^(1/3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ ((m : ℝ)^(8/3 : ℝ))^(1/3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (h₁.trans hsize) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hm₀.le]; norm_num
  have he (e : ℕ) (h : 2^e ≤ S (2*m)) : e ≤ E := by
    apply Nat.le_floor
    have h₁ : (2:ℝ)^e ≤ (S (2*m) : ℝ) := by exact_mod_cast h
    have h₂ := Real.log_le_log (by positivity) (h₁.trans hsize)
    rw [Real.log_pow, Real.log_rpow hm₀] at h₂
    have h₃ : (e : ℝ) * Real.log 2 ≤ (m : ℝ)^(1/18 : ℝ) * Real.log 2 := by nlinarith
    exact le_of_mul_le_mul_right h₃ hl₂
  have bsmall : (B+1 : ℕ) ≤ 2*(m : ℝ)^(8/9 : ℝ) := by
    push_cast
    have hh := Real.one_le_rpow hm₁ (show 0 ≤ (8/9:ℝ) by norm_num)
    have hf : (B:ℝ) ≤ (m:ℝ)^(8/9:ℝ) := Nat.floor_le (by positivity)
    linarith
  have esmall : (E+1 : ℕ) ≤ 2*(m : ℝ)^(1/18 : ℝ) := by
    push_cast
    have hh := Real.one_le_rpow hm₁ (show 0 ≤ (1/18:ℝ) by norm_num)
    have hf : (E:ℝ) ≤ (m:ℝ)^(1/18:ℝ) := Nat.floor_le (by positivity)
    linarith
  apply (finite_weight_bound m B E hb he).trans
  apply add_le_add_right
  calc
    _ ≤ (2*(m : ℝ)^(8/9 : ℝ))*(2*(m : ℝ)^(1/18 : ℝ)) :=
      mul_le_mul bsmall esmall (by positivity) (by positivity)
    _ = _ := by
      rw [show (17/18:ℝ) = 8/9 + 1/18 by norm_num, Real.rpow_add hm₀]
      ring

lemma smaller_than_prime_scale :
    (fun m : ℕ ↦ (m : ℝ)^(17/18 : ℝ)) =o[atTop] (fun m ↦ (m : ℝ) / Real.log m) := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [eventually_ge_atTop 2, log_nat_small (1/18) c (by norm_num) hc] with m hm h
  have hm₁ : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hp : (0:ℝ) < m := by linarith
  have hl := Real.log_pos hm₁
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _),
    abs_of_nonneg (div_nonneg hp.le hl.le)]
  rw [← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ ≤ (m : ℝ)^(17/18:ℝ) * (c * (m:ℝ)^(1/18:ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = c*((m:ℝ)^(17/18:ℝ) * (m:ℝ)^(1/18:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem correction_from_squares_and_growth
    (hSq : (fun m : ℕ ↦ (((Finset.Icc 1 (2*m)).filter (fun i ↦ IsSquare (S i))).card : ℝ))
      =o[atTop] (fun m ↦ (m : ℝ) / Real.log m))
    (hS : ∀ᶠ m : ℕ in atTop, (S (2*m) : ℝ) ≤ (m : ℝ)^(8/3 : ℝ)) :
    (fun m : ℕ ↦ ∑ k ∈ Finset.Icc 1 m,
      if (S (2*k)).Prime then 0 else Λ (S (2*k)) / Real.log (S (2*k))) =o[atTop]
      (fun m ↦ (m : ℝ) / Real.log m) := by
  have he := higher_power_envelope hS
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [he, hSq.bound (show 0 < c/2 by positivity),
    smaller_than_prime_scale.bound (show 0 < c/8 by positivity)] with m hm h₁ h₂
  have hnon : 0 ≤ ∑ k ∈ Finset.Icc 1 m,
      if (S (2*k)).Prime then 0 else Λ (S (2*k)) / Real.log (S (2*k)) := by
    apply Finset.sum_nonneg
    intro k hk
    split_ifs
    · rfl
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg _)
  simp only [Real.norm_eq_abs] at h₁ h₂ ⊢
  rw [abs_of_nonneg hnon]
  rw [abs_of_nonneg (show 0 ≤ (((Finset.Icc 1 (2*m)).filter (fun i ↦ IsSquare (S i))).card : ℝ)
    by positivity)] at h₁
  rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] at h₂
  linarith


lemma square_exponential_decay (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-(c*t^(3/5:ℝ)/(Real.log t)^(1/5:ℝ))) ≤ (t^2)⁻¹ := by
  filter_upwards [eventually_ge_atTop (3:ℝ),
    (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/5 by norm_num)).bound
      (show 0 < c/2 by linarith)] with t ht hlog
  have hp : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  simp only [Real.norm_eq_abs, abs_of_pos hl, abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hlog
  have h₁ : (Real.log t)^(1/5:ℝ) ≤ t^(1/5:ℝ) :=
    Real.rpow_le_rpow hl.le (Real.log_le_self hp.le) (by norm_num)
  have h₂ : (2*Real.log t)*(Real.log t)^(1/5:ℝ) ≤ c*t^(3/5:ℝ) := by
    calc
      _ ≤ (c*t^(2/5:ℝ))*t^(1/5:ℝ) :=
        mul_le_mul (by linarith) h₁ (by positivity) (by positivity)
      _ = c*(t^(2/5:ℝ)*t^(1/5:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have hh : 2*Real.log t ≤ c*t^(3/5:ℝ)/(Real.log t)^(1/5:ℝ) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hl _)).mpr h₂
  calc
    _ ≤ Real.exp (-(2*Real.log t)) := Real.exp_le_exp.mpr (neg_le_neg hh)
    _ = (t^2)⁻¹ := by
      rw [Real.exp_neg]
      congr 1
      calc
        _ = Real.exp (Real.log (t^2)) := by rw [Real.log_pow]; norm_num
        _ = _ := Real.exp_log (by positivity)

lemma doubled_square_rate
    (hCL : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (((Finset.Icc 1 n).filter (fun i ↦ IsSquare (S i))).card : ℝ) ≤
        (n:ℝ) * Real.exp (-(c * (Real.log n)^(3/5:ℝ) / (Real.log (Real.log n))^(1/5:ℝ)))) :
    (fun m : ℕ ↦ (((Finset.Icc 1 (2*m)).filter (fun i ↦ IsSquare (S i))).card : ℝ))
      =o[atTop] (fun m ↦ (m:ℝ)/Real.log m) := by
  obtain ⟨c, hc, hb⟩ := hCL
  have hd : Tendsto (fun m : ℕ ↦ 2*m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with m hm
    change b ≤ 2*m
    omega
  have hlog : Tendsto (fun m : ℕ ↦ Real.log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hd hb, (hlog.comp hd) (square_exponential_decay c hc),
    hlog.eventually_ge_atTop (2/ε), eventually_ge_atTop 2] with m hcount hdec heps hm
  have hm₁ : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hp : (0:ℝ) < m := by linarith
  have hl : 0 < Real.log m := Real.log_pos hm₁
  change _ ≤ ((2*m:ℕ):ℝ)*_ at hcount
  change Real.exp _ ≤ ((Real.log ((2*m:ℕ):ℝ))^2)⁻¹ at hdec
  simp only [Function.comp_apply] at hdec
  push_cast at hcount hdec
  have hmon : Real.log m ≤ Real.log (2*(m:ℝ)) := Real.log_le_log hp (by linarith)
  have hinv : ((Real.log (2*(m:ℝ)))^2)⁻¹ ≤ ((Real.log m)^2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    nlinarith [sq_nonneg (Real.log (2*(m:ℝ))-Real.log m), mul_nonneg (sub_nonneg.mpr hmon) hl.le]
  have hc₁ : (2:ℝ) ≤ ε*Real.log m := by
    change 2/ε ≤ Real.log m at heps
    have he := (div_le_iff₀ hε).mp heps
    linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤
    (((Finset.Icc 1 (2*m)).filter (fun i ↦ IsSquare (S i))).card : ℝ) by positivity),
    abs_of_nonneg (div_nonneg hp.le hl.le)]
  calc
    _ ≤ 2*(m:ℝ)*((Real.log m)^2)⁻¹ := hcount.trans
      (mul_le_mul_of_nonneg_left (hdec.trans hinv) (by positivity))
    _ ≤ ε*((m:ℝ)/Real.log m) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hl)]
      calc
        (2:ℝ)*m ≤ (ε*Real.log m)*m := mul_le_mul_of_nonneg_right hc₁ hp.le
        _ = ε*((m:ℝ)/Real.log m)*(Real.log m)^2 := by field_simp

theorem main : H1 → H2 →
    OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3.H2 := by
  intro hsq hgrowth
  exact correction_from_squares_and_growth hsq hgrowth

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3_H2_R1
