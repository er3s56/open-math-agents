import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1
import Mathlib

namespace SolymosiDeZeeuw.PrimePower
open Set Polynomial

def squareAt (a : ℚ × ℚ) (t : ℚ) : Prop :=
  ∃ y : ℚ, y^2 = (t-a.1)^2+a.2

def integralPair (a : ℤ × ℤ) : ℚ × ℚ := (a.1,a.2)

noncomputable def denominatorPolynomial (a b : ℤ × ℤ) (k l : ℤ) : ℚ[X] :=
  monomial 2 ((l*a.2-k*b.2:ℤ):ℚ) +
  monomial 1 ((2*k*l*(a.1-b.1):ℤ):ℚ) + monomial 0 ((k*l*(l-k):ℤ):ℚ)

theorem denominatorPolynomial_ne_zero {a b : ℤ × ℤ} (hab : a ≠ b) {k l : ℤ}
    (hk : k ≠ 0) (hl : l ≠ 0) : denominatorPolynomial a b k l ≠ 0 := by
  intro h
  have van (i : ℕ) := congrArg (fun f : ℚ[X] => f.coeff i) h
  have v0 := van 0
  have v1 := van 1
  have v2 := van 2
  simp only [denominatorPolynomial,coeff_add,coeff_monomial,coeff_zero] at v0 v1 v2
  norm_num only [add_zero,zero_add] at v0 v1 v2
  simp only [if_true,if_false,zero_add,add_zero] at v0 v1 v2
  have h0 : k*l*(l-k) = 0 := by exact_mod_cast v0
  have h1 : 2*k*l*(a.1-b.1)=0 := by exact_mod_cast v1
  have h2 : l*a.2-k*b.2=0 := by exact_mod_cast v2
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hk hl))
  subst l
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero (by decide) hk) hk))
  apply hab (Prod.ext ha _)
  exact mul_left_cancel₀ hk (sub_eq_zero.mp h2)

def abscissaFrom (a : ℤ × ℤ) (k : ℤ) (d : ℚ) : ℚ :=
  a.1 + ((a.2:ℚ)*d^2-(k:ℚ)^2)/(2*(k:ℚ)*d)

end SolymosiDeZeeuw.PrimePower

/-
# Varying sets of prime divisors in rational distance equations

For a reduced abscissa n/d, split each difference of squares as u v = B d².
For each prime dividing d the corresponding primary part of d² divides
either 2u or 2v. Orient each split at a common prime. Two identical patterns
force both cross products, after multiplication by 2, to be divisible by d².
Their quotients multiply to a fixed integer. A nonzero polynomial of degree
at most two then gives a finite list independent of d and of its primes.
-/

namespace SolymosiDeZeeuw.PrimeSupport

open SolymosiDeZeeuw.PrimePower
open Set Polynomial

structure Split (t : ℚ) (a : ℤ × ℤ) where
  u : ℤ
  v : ℤ
  prod : u * v = a.2 * (t.den : ℤ)^2
  diff : v - u = 2 * (t.num - a.1 * t.den)

variable {t : ℚ} {a b : ℤ × ℤ}

private theorem split_of_square (h : squareAt (integralPair a) t) :
    Nonempty (Split t a) := by
  obtain ⟨y,hy⟩ := h
  change y^2 = (t - (a.1 : ℚ))^2 + a.2 at hy
  let x := t.num - a.1 * t.den
  have sq : IsSquare ((x^2 + a.2*(t.den : ℤ)^2 : ℤ) : ℚ) := by
    refine ⟨(t.den : ℚ)*y,?_⟩
    dsimp [x]
    push_cast
    rw [← t.den_mul_eq_num]
    linear_combination -((t.den:ℚ)^2)*hy
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp sq
  exact ⟨⟨z-x,z+x,by nlinarith only [hz],by dsimp [x]; ring⟩⟩

private def primary (t : ℚ) (p : ℕ) : ℤ :=
  ((p ^ (t.den^2).factorization p : ℕ) : ℤ)

private theorem primary_side (s : Split t a) {p : ℕ} (hp : p.Prime) :
    primary t p ∣ 2*s.u ∨ primary t p ∣ 2*s.v := by
  let e := (t.den^2).factorization p
  let D := p^e
  have hD : D ∣ t.den^2 := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 t.den_nz)).mpr le_rfl
  have hd : (D : ℤ) ∣ (t.den : ℤ)^2 := by exact_mod_cast hD
  have hu : (D : ℤ) ∣ s.u*s.v := by rw [s.prod]; exact dvd_mul_of_dvd_right hd _
  have cop : IsCoprime (t.num - a.1*t.den) (D : ℤ) := by
    have h : IsCoprime (t.num - a.1*t.den) (t.den : ℤ) := by
      obtain ⟨u,v,eq⟩ := t.isCoprime_num_den
      exact ⟨u,v+u*a.1,by linear_combination eq⟩
    exact (h.pow_right (n := 2)).of_isCoprime_of_dvd_right hd
  have step (x y : ℤ) (prod : (D : ℤ) ∣ x*y)
      (diff : y-x = 2*(t.num-a.1*t.den) ∨ x-y = 2*(t.num-a.1*t.den))
      (cmp : Int.gcd x D ∣ Int.gcd y D) : (D : ℤ) ∣ 2*y := by
    let g : ℤ := Int.gcd x D
    have gx : g ∣ x := Int.gcd_dvd_left _ _
    have gy : g ∣ y := (Int.natCast_dvd_natCast.mpr cmp).trans (Int.gcd_dvd_left _ _)
    have gd : g ∣ (D : ℤ) := Int.gcd_dvd_right _ _
    have gx2 : g ∣ 2*(t.num-a.1*t.den) :=
      diff.elim (fun h => h ▸ dvd_sub gy gx) (fun h => h ▸ dvd_sub gx gy)
    have two : g ∣ 2 := (cop.of_isCoprime_of_dvd_right gd).symm.dvd_of_dvd_mul_right gx2
    have gyD : (D : ℤ) ∣ g*y := by
      dsimp [g]
      rw [Int.gcd_eq_gcd_ab, add_mul, mul_right_comm x]
      exact dvd_add (dvd_mul_of_dvd_left prod _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    exact gyD.trans (mul_dvd_mul_right two y)
  have part (x : ℤ) : ∃ i, i ≤ e ∧ Int.gcd x D = p^i :=
    (Nat.dvd_prime_pow hp).mp (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right x (D : ℤ)))
  obtain ⟨i,_,hi⟩ := part s.u
  obtain ⟨j,_,hj⟩ := part s.v
  rcases le_total i j with h | h
  · exact Or.inr (step _ _ hu (Or.inl s.diff) (by rw [hi,hj]; exact pow_dvd_pow p h))
  · exact Or.inl (step s.v s.u (by rw [mul_comm]; exact hu) (Or.inr s.diff)
      (by rw [hi,hj]; exact pow_dvd_pow p h))

private theorem covered_product (s : Split t a) (r : Split t b)
    (same : ∀ p ∈ t.den.primeFactors, primary t p ∣ 2*r.u ∨ primary t p ∣ 2*s.v) :
    (t.den : ℤ)^2 ∣ 2*r.u*s.v := by
  rw [← Nat.cast_pow, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases zero : k = 0
  · simp [zero]
  have hpd : p ∣ t.den^2 := (dvd_pow_self p zero).trans hk
  have mem : p ∈ t.den.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow hpd,t.den_nz⟩
  have sub : ((p^k : ℕ) : ℤ) ∣ primary t p :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow p
      ((hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 t.den_nz)).mp hk))
  apply Int.natCast_dvd.mp
  apply sub.trans
  rcases same p mem with left | right
  · exact dvd_mul_of_dvd_left left _
  · rw [mul_right_comm]
    exact dvd_mul_of_dvd_left right _

private theorem proportional (s : Split t a) (r : Split t b)
    (same : ∀ p ∈ t.den.primeFactors, primary t p ∣ 2*s.u ↔ primary t p ∣ 2*r.u) :
    ∃ k : ℤ, (2*a.2)*r.u = k*s.u := by
  obtain ⟨k,hk⟩ := covered_product s r (fun p hp =>
    (primary_side s (Nat.mem_primeFactors.mp hp).1).imp (same p hp).mp id)
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (t.den:ℤ) ≠ 0 by exact_mod_cast t.den_nz))
  calc
    _ = 2*r.u*(s.u*s.v) := by rw [s.prod]; ring
    _ = (2*r.u*s.v)*s.u := by ring
    _ = _ := by rw [hk]; ring

private theorem u_ne_zero (s : Split t a) (ha : a.2 ≠ 0) : s.u ≠ 0 := by
  have dn : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
  exact left_ne_zero_of_mul (s.prod.symm ▸ mul_ne_zero ha (pow_ne_zero 2 dn) :
    s.u*s.v ≠ 0)

/-- Matching patterns force the ratio of the two first factors to be
determined by a signed divisor of a fixed integer. -/
theorem finite_ratio (s : Split t a) (r : Split t b) (hb : b.2 ≠ 0)
    (same : ∀ p ∈ t.den.primeFactors, primary t p ∣ 2*s.u ↔ primary t p ∣ 2*r.u) :
    ∃ k : ℤ, k ∣ (2*a.2)*(2*b.2) ∧ (2*a.2)*r.u = k*s.u := by
  obtain ⟨k,hk⟩ := proportional s r same
  obtain ⟨l,hl⟩ := proportional r s (fun p hp => (same p hp).symm)
  refine ⟨k,⟨l,?_⟩,hk⟩
  apply mul_right_cancel₀ (u_ne_zero r hb)
  calc
    _ = 2*b.2*(2*a.2*r.u) := by ring
    _ = k*(2*b.2*s.u) := by rw [hk]; ring
    _ = _ := by rw [hl]; ring

private theorem rescaled_equation (s : Split t a) {k : ℤ} {z : ℚ}
    (eq : (s.u : ℚ)*z = (k : ℚ)*t.den) :
    (k:ℚ)*(2*(t-(a.1:ℚ))*z+k) = (a.2:ℚ)*z^2 := by
  have prod : (s.u:ℚ)*(2*((t.num:ℚ) - a.1*t.den)+s.u) = (a.2:ℚ)*(t.den:ℚ)^2 := by
    have h : s.u*(2*(t.num-a.1*t.den)+s.u) = a.2*(t.den:ℤ)^2 := by
      rw [← s.diff, sub_add_cancel, s.prod]
    exact_mod_cast h
  rw [← t.den_mul_eq_num] at prod
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (t.den:ℚ) ≠ 0 by exact_mod_cast t.den_nz))
  calc
    _ = (s.u:ℚ)*z*(2*((t.den:ℚ)*t-a.1*t.den)*z + s.u*z) := by rw [eq]; ring
    _ = _ := by linear_combination z^2*prod

private theorem candidate (s : Split t a) (r : Split t b) (ha : a.2 ≠ 0)
    {k : ℤ} (rel : (2*a.2)*r.u = k*s.u) :
    ∃ z : ℚ, (denominatorPolynomial a b (2*a.2) k).IsRoot z ∧
      t = abscissaFrom a (2*a.2) z := by
  let K := 2*a.2
  let z : ℚ := (K:ℚ)*t.den/s.u
  have su : (s.u:ℚ) ≠ 0 := by exact_mod_cast u_ne_zero s ha
  have kn : (K:ℚ) ≠ 0 := by exact_mod_cast (mul_ne_zero (by decide : (2:ℤ) ≠ 0) ha)
  have dn : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have zn : z ≠ 0 := div_ne_zero (mul_ne_zero kn dn) su
  have fz : (s.u:ℚ)*z = (K:ℚ)*t.den := by dsimp only [z]; field_simp
  have gz : (r.u:ℚ)*z = (k:ℚ)*t.den := by
    have h : (K:ℚ)*r.u = (k:ℚ)*s.u := by exact_mod_cast rel
    dsimp only [z]
    field_simp
    linear_combination h
  have A := rescaled_equation s fz
  have B := rescaled_equation r gz
  refine ⟨z,?_,?_⟩
  · change (denominatorPolynomial a b K k).eval z = 0
    simp only [denominatorPolynomial, eval_add, eval_monomial, pow_one, pow_zero, mul_one]
    push_cast
    linear_combination -(k:ℚ)*A+(K:ℚ)*B
  · change t = abscissaFrom a K z
    dsimp only [abscissaFrom]
    field_simp
    linarith only [A]

private def matching (a b : ℤ × ℤ) : Set ℚ :=
  {t | ∃ s : Split t a, ∃ r : Split t b,
    ∀ p ∈ t.den.primeFactors, primary t p ∣ 2*s.u ↔ primary t p ∣ 2*r.u}

private theorem finite_matching (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hab : a ≠ b) :
    (matching a b).Finite := by
  let N := (2*a.2)*(2*b.2)
  have nn : N ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) ha) (mul_ne_zero (by decide) hb)
  have divisors : {k : ℤ | k ∣ N}.Finite := by
    change Finite {k : ℤ // k ∣ N}
    let _ : Fintype {k : ℤ // k ∣ N} := UniqueFactorizationMonoid.fintypeSubtypeDvd N nn
    infer_instance
  let roots (k : ℤ) := (abscissaFrom a (2*a.2)) ''
    {z : ℚ | (denominatorPolynomial a b (2*a.2) k).IsRoot z}
  have finite : (⋃ k ∈ {k : ℤ | k ∣ N}, roots k).Finite := by
    apply divisors.biUnion
    intro k hk
    have kn : k ≠ 0 := by rintro rfl; simp [nn] at hk
    exact ((denominatorPolynomial a b (2*a.2) k).finite_setOfPred_isRoot
      (denominatorPolynomial_ne_zero hab (mul_ne_zero (by decide) ha) kn)).image _
  apply finite.subset
  rintro t ⟨s,r,same⟩
  obtain ⟨k,hk,rel⟩ := finite_ratio s r hb same
  obtain ⟨z,hz,ht⟩ := candidate s r ha rel
  exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk,z,hz,ht.symm⟩⟩

private theorem oriented (h : squareAt (integralPair a) t) (p : ℕ) :
    ∃ s : Split t a, p ∈ t.den.primeFactors → primary t p ∣ 2*s.u := by
  obtain ⟨s⟩ := split_of_square h
  by_cases hp : p ∈ t.den.primeFactors
  · rcases primary_side s (Nat.mem_primeFactors.mp hp).1 with hu | hv
    · exact ⟨s,fun _ => hu⟩
    · refine ⟨⟨-s.v,-s.u,by rw [neg_mul_neg,mul_comm,s.prod],by linarith only [s.diff]⟩,?_⟩
      intro _
      simpa only [mul_neg,dvd_neg] using hv
  · exact ⟨s,fun inside => (hp inside).elim⟩

/- At the real place choose the smaller of two factors from the second
equation. The mixed product is then O(d²), even when t is unbounded. -/
private theorem small_side (h : squareAt (integralPair b) t) :
    ∃ r : Split t b, |r.u| ≤ |r.v| := by
  obtain ⟨r⟩ := split_of_square h
  rcases le_total |r.u| |r.v| with left | right
  · exact ⟨r,left⟩
  · exact ⟨⟨-r.v,-r.u,by rw [neg_mul_neg,mul_comm,r.prod],by linarith only [r.diff]⟩,
      by simpa only [abs_neg] using right⟩

private def limit (a b : ℤ × ℤ) : ℤ := |a.2| + 7*|b.2| + 2*(b.1-a.1)^2

private theorem mixed_bound (s : Split t a) (r : Split t b) (small : |r.u| ≤ |r.v|) :
    |2*r.u*s.v| ≤ limit a b * (t.den:ℤ)^2 := by
  have pa : |s.u| * |s.v| = |a.2| * (t.den:ℤ)^2 := by
    rw [← abs_mul, s.prod, abs_mul, abs_of_nonneg (sq_nonneg (t.den:ℤ))]
  have pb : |r.u| * |r.v| = |b.2| * (t.den:ℤ)^2 := by
    rw [← abs_mul, r.prod, abs_mul, abs_of_nonneg (sq_nonneg (t.den:ℤ))]
  have rb : |r.u|^2 ≤ |b.2| * (t.den:ℤ)^2 := by
    rw [← pb, sq]
    exact mul_le_mul_of_nonneg_left small (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)]
  unfold limit
  have pos : 0 ≤ |b.2| * (t.den:ℤ)^2 := by positivity
  have cp : 0 ≤ (b.1-a.1)^2*(t.den:ℤ)^2 := by positivity
  rcases le_total |s.v| |s.u| with left | right
  · have sv : |s.v|^2 ≤ |a.2| * (t.den:ℤ)^2 := by
      rw [← pa, sq]
      exact mul_le_mul_of_nonneg_right left (abs_nonneg _)
    nlinarith only [sv,rb,pos,cp,sq_nonneg (|r.u|-|s.v|)]
  · have su : |s.u|^2 ≤ |a.2| * (t.den:ℤ)^2 := by
      rw [← pa, sq]
      exact mul_le_mul_of_nonneg_left right (abs_nonneg _)
    have diff : s.v = s.u + (r.v-r.u) + 2*((b.1-a.1)*(t.den:ℤ)) := by
      linear_combination s.diff-r.diff
    have tri : |s.v| ≤ |s.u| + (|r.v|+|r.u|) + 2*|(b.1-a.1)*(t.den:ℤ)| := by
      rw [diff]
      apply (abs_add_le _ _).trans
      rw [abs_mul (2:ℤ),abs_of_pos (by decide : (0:ℤ)<2)]
      exact add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))) le_rfl
    have tr := mul_le_mul_of_nonneg_left tri (abs_nonneg r.u)
    have extra := sq_abs ((b.1-a.1)*(t.den:ℤ))
    nlinarith only [su,rb,pb,tr,extra,sq_nonneg (|r.u|-|s.u|),
      sq_nonneg (|r.u|-|(b.1-a.1)*(t.den:ℤ)|)]

private def uniformSide (a b : ℤ × ℤ) : Set ℚ :=
  {t | (∃ s : Split t a, (t.den:ℤ)^2 ∣ 2*s.v) ∧ squareAt (integralPair b) t}

private def mixed (a b : ℤ × ℤ) : Set ℚ :=
  {t | ∃ s : Split t a, ∃ r : Split t b, |r.u| ≤ |r.v| ∧ (t.den:ℤ)^2 ∣ 2*r.u*s.v}

private theorem finite_mixed (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hab : a ≠ b) :
    (mixed a b).Finite := by
  let ks := Set.Icc (-(limit a b)) (limit a b) \ {0}
  let roots (k : ℤ) := (abscissaFrom a (2*a.2)) ''
    {z : ℚ | (denominatorPolynomial a b (2*a.2) k).IsRoot z}
  have finite : (⋃ k ∈ ks, roots k).Finite := by
    have fk : ks.Finite := (Set.finite_Icc _ _).sdiff
    apply fk.biUnion
    intro k hk
    exact ((denominatorPolynomial a b (2*a.2) k).finite_setOfPred_isRoot
      (denominatorPolynomial_ne_zero hab (mul_ne_zero (by decide) ha) hk.2)).image _
  apply finite.subset
  rintro t ⟨s,r,small,dv⟩
  obtain ⟨k,hk⟩ := dv
  have pos : 0 < (t.den:ℤ)^2 := pow_pos (by exact_mod_cast t.den_pos) _
  have bound : |k| ≤ limit a b := by
    have h := mixed_bound s r small
    rw [hk,abs_mul,abs_of_pos pos,mul_comm _ |k|] at h
    exact le_of_mul_le_mul_right h pos
  have rel : (2*a.2)*r.u = k*s.u := by
    apply mul_left_cancel₀ pos.ne'
    calc
      _ = 2*r.u*(s.u*s.v) := by rw [s.prod]; ring
      _ = (2*r.u*s.v)*s.u := by ring
      _ = _ := by rw [hk]; ring
  have kn : k ≠ 0 := by
    intro zero
    exact mul_ne_zero (mul_ne_zero (by decide : (2:ℤ) ≠ 0) ha) (u_ne_zero r hb)
      (by simpa only [zero, zero_mul] using rel)
  obtain ⟨z,hz,ht⟩ := candidate s r ha rel
  exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨⟨abs_le.mp bound,kn⟩,z,hz,ht.symm⟩⟩

private theorem finite_uniformSide (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hab : a ≠ b) :
    (uniformSide a b).Finite := by
  apply (finite_mixed ha hb hab).subset
  rintro t ⟨⟨s,dv⟩,h⟩
  obtain ⟨r,small⟩ := small_side h
  refine ⟨s,r,small,?_⟩
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left dv _

private theorem all_primary (s : Split t a)
    (h : ∀ p ∈ t.den.primeFactors, primary t p ∣ 2*s.u) :
    (t.den:ℤ)^2 ∣ 2*s.u := by
  rw [← Nat.cast_pow, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases zero : k = 0
  · simp [zero]
  have hpd : p ∣ t.den^2 := (dvd_pow_self p zero).trans hk
  have mem := Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow hpd,t.den_nz⟩
  have sub : ((p^k : ℕ) : ℤ) ∣ primary t p :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow p
      ((hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 t.den_nz)).mp hk))
  exact Int.natCast_dvd.mp (sub.trans (h p mem))

/-- With at most n+1 primes, orientation leaves at most 2^n patterns.
The uniform pattern already gives a finite set when there is a second
equation. Otherwise two equations must have the same pattern. -/
theorem finite_integral_family {ι : Type} [Fintype ι] (A : ι → ℤ × ℤ)
    (nonzero : ∀ i, (A i).2 ≠ 0) (distinct : Function.Injective A)
    (n : ℕ) (many : max 1 (2^n-1) < Fintype.card ι) :
    {t : ℚ | t.den.primeFactors.card ≤ n+1 ∧ ∀ i, squareAt (integralPair (A i)) t}.Finite := by
  classical
  have finite : (⋃ i : ι, ⋃ j : {j : ι // i ≠ j},
      matching (A i) (A j.val) ∪ uniformSide (A i) (A j.val)).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      (finite_matching (nonzero i) (nonzero j.val) (fun eq => j.property (distinct eq))).union
        (finite_uniformSide (nonzero i) (nonzero j.val) (fun eq => j.property (distinct eq)))
  apply finite.subset
  rintro t ⟨small,points⟩
  let S := t.den.primeFactors
  obtain ⟨p,card⟩ : ∃ p : ℕ, (S.erase p).card ≤ n := by
    by_cases h : S.Nonempty
    · obtain ⟨p,hp⟩ := h
      refine ⟨p,?_⟩
      rw [Finset.card_erase_of_mem hp]
      change S.card ≤ n+1 at small
      omega
    · exact ⟨0,by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
  choose F first using fun i => oriented (points i) p
  let code : ι → Set ↥(S.erase p) := fun i => {q | primary t q.val ∣ 2*(F i).u}
  have few : Fintype.card (Set ↥(S.erase p)) ≤ Fintype.card ι := by
    rw [Fintype.card_set,Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) card).trans (by omega)
  by_cases inj : Function.Injective code
  · have surj := ((Fintype.bijective_iff_injective_and_card code).mpr
      ⟨inj,le_antisymm (Fintype.card_le_of_injective code inj) few⟩).2
    obtain ⟨i,hi⟩ := surj Set.univ
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j,ne⟩ := exists_ne i
    have full : (t.den:ℤ)^2 ∣ 2*(F i).u := by
      apply all_primary (F i)
      intro q hq
      by_cases same : q = p
      · subst q
        exact first i hq
      · exact (Set.ext_iff.mp hi ⟨q,Finset.mem_erase.mpr ⟨same,hq⟩⟩).mpr (Set.mem_univ _)
    let s : Split t (A i) := ⟨-(F i).v,-(F i).u,by rw [neg_mul_neg,mul_comm,(F i).prod],
      by linarith only [(F i).diff]⟩
    have dv : (t.den:ℤ)^2 ∣ 2*s.v := by simpa only [s,mul_neg,dvd_neg] using full
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⟨j,ne.symm⟩, Or.inr ⟨⟨s,dv⟩,points j⟩⟩⟩
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,j,eq,ne⟩ := inj
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨⟨j,ne⟩,Or.inl ⟨F i,F j,?_⟩⟩⟩
    intro q hq
    by_cases same : q = p
    · subst q
      exact iff_of_true (first i hq) (first j hq)
    · exact Set.ext_iff.mp eq ⟨q,Finset.mem_erase.mpr ⟨same,hq⟩⟩

private def dilate (m : ℕ) (a : ℚ × ℚ) : ℚ × ℚ := ((m:ℚ)*a.1,(m:ℚ)^2*a.2)

private theorem dilate_inj {m : ℕ} (hm : 0 < m) : Function.Injective (dilate m) := by
  have mn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  intro a b eq
  exact Prod.ext (mul_left_cancel₀ mn (congrArg Prod.fst eq))
    (mul_left_cancel₀ (pow_ne_zero 2 mn) (congrArg Prod.snd eq))

private theorem dilate_square {a : ℚ × ℚ} (m : ℕ) (h : squareAt a t) :
    squareAt (dilate m a) ((m:ℚ)*t) := by
  obtain ⟨y,hy⟩ := h
  refine ⟨(m:ℚ)*y,?_⟩
  dsimp only [dilate]
  linear_combination (m:ℚ)^2*hy

variable {ι : Type} [Fintype ι]

private theorem integral_family (A : ι → ℚ × ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ Z : ι → ℤ × ℤ, ∀ i, integralPair (Z i) = dilate m (A i) := by
  classical
  let N := ∑ i, ((A i).1.den + (A i).2.den)
  let m := N.factorial
  have clear (q : ℚ) (hq : q.den ≤ N) : ∃ z : ℤ, (z:ℚ) = (m:ℚ)*q := by
    obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hq
    refine ⟨(k:ℤ)*q.num,?_⟩
    dsimp only [m]
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← q.den_mul_eq_num]
    ring
  have one (i : ι) : ∃ z : ℤ × ℤ, integralPair z = dilate m (A i) := by
    have h : (A i).1.den + (A i).2.den ≤ N :=
      Finset.single_le_sum (f := fun j => (A j).1.den + (A j).2.den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    obtain ⟨u,hu⟩ := clear (A i).1 (by omega)
    obtain ⟨v,hv⟩ := clear (A i).2 (by omega)
    refine ⟨(u,(m:ℤ)*v),Prod.ext hu ?_⟩
    change (((m:ℤ)*v:ℤ):ℚ) = (m:ℚ)^2 * (A i).2
    push_cast
    rw [hv]
    ring
  choose Z hZ using one
  exact ⟨m,Nat.factorial_pos _,Z,hZ⟩

/-- The primes and all their exponents can vary with the point. -/
theorem finite_family (A : ι → ℚ × ℚ) (nonzero : ∀ i, (A i).2 ≠ 0)
    (distinct : Function.Injective A) (n : ℕ) (many : max 1 (2^n-1) < Fintype.card ι) :
    {t : ℚ | t.den.primeFactors.card ≤ n+1 ∧ ∀ i, squareAt (A i) t}.Finite := by
  obtain ⟨m,hm,Z,hZ⟩ := integral_family A
  have mn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have nz (i : ι) : (Z i).2 ≠ 0 := by
    have eq : ((Z i).2:ℚ) = (m:ℚ)^2*(A i).2 := congrArg Prod.snd (hZ i)
    intro zero
    exact mul_ne_zero (pow_ne_zero 2 mn) (nonzero i) (by simpa [zero] using eq.symm)
  have inj : Function.Injective Z := by
    intro i j eq
    apply distinct
    apply dilate_inj hm
    rw [← hZ i,← hZ j,eq]
  have mulInj : Function.Injective (fun t : ℚ => (m:ℚ)*t) := fun _ _ => mul_left_cancel₀ mn
  apply ((finite_integral_family Z nz inj n many).preimage mulInj.injOn).subset
  rintro t ⟨small,points⟩
  have dv : ((m:ℚ)*t).den ∣ t.den := by simpa using Rat.mul_den_dvd (m:ℚ) t
  refine ⟨le_trans (Finset.card_le_card (Nat.primeFactors_mono dv t.den_nz)) small,?_⟩
  intro i
  rw [hZ i]
  exact dilate_square m (points i)

/-- After absorbing a positive multiplier at most B, at most n+1 different
primes divide the reduced denominator. -/
def sparse (n B : ℕ) (t : ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ((m:ℚ)*t).den.primeFactors.card ≤ n+1

theorem finite_sparse_family (A : ι → ℚ × ℚ) (nonzero : ∀ i, (A i).2 ≠ 0)
    (distinct : Function.Injective A) (n : ℕ) (many : max 1 (2^n-1) < Fintype.card ι) (B : ℕ) :
    {t : ℚ | sparse n B t ∧ ∀ i, squareAt (A i) t}.Finite := by
  let T (m : ℕ) := {t : ℚ | ((m:ℚ)*t).den.primeFactors.card ≤ n+1 ∧ ∀ i, squareAt (A i) t}
  have finite : (⋃ m ∈ Set.Icc 1 B, T m).Finite := by
    apply (Set.finite_Icc 1 B).biUnion
    intro m hm
    have pos : 0 < m := hm.1
    have mn : (m:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have mulInj : Function.Injective (fun t : ℚ => (m:ℚ)*t) := fun _ _ => mul_left_cancel₀ mn
    have f := finite_family (fun i => dilate m (A i))
      (fun i => mul_ne_zero (pow_ne_zero 2 mn) (nonzero i)) ((dilate_inj pos).comp distinct) n many
    apply (f.preimage mulInj.injOn).subset
    rintro t ⟨small,h⟩
    exact ⟨small,fun i => dilate_square m (h i)⟩
  apply finite.subset
  rintro t ⟨⟨m,hm,hB,small⟩,points⟩
  exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨⟨hm,hB⟩,small,points⟩⟩

end SolymosiDeZeeuw.PrimeSupport

/- Root towers of functions on a hypothetical infinite sequence of rational points. -/

namespace SolymosiDeZeeuw.Auxiliary

open Set Polynomial
noncomputable section

abbrev V (I : Type) := I → ℚ
variable {I : Type}

def Rigid (A : Subalgebra ℚ (V I)) : Prop :=
  ∀ f ∈ A, f ≠ 0 → {i | f i = 0}.Finite

def NoSq (A : Subalgebra ℚ (V I)) (d : V I) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x^2 = d*y^2 → y = 0

variable {A : Subalgebra ℚ (V I)} {b z : V I}

def extend (A : Subalgebra ℚ (V I)) (z : V I) (hz : z^2 ∈ A) : Subalgebra ℚ (V I) where
  carrier := {f | ∃ u ∈ A, ∃ v ∈ A, f = u + v*z}
  add_mem' := by
    rintro _ _ ⟨u,hu,v,hv,rfl⟩ ⟨w,hw,r,hr,rfl⟩
    exact ⟨_,A.add_mem hu hw,_,A.add_mem hv hr,by ring⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,v,hv,rfl⟩ ⟨w,hw,r,hr,rfl⟩
    exact ⟨_,A.add_mem (A.mul_mem hu hw) (A.mul_mem (A.mul_mem hv hr) hz),
      _,A.add_mem (A.mul_mem hu hr) (A.mul_mem hv hw),by ring⟩
  zero_mem' := ⟨0,A.zero_mem,0,A.zero_mem,by ring⟩
  one_mem' := ⟨1,A.one_mem,0,A.zero_mem,by ring⟩
  algebraMap_mem' r := ⟨_,A.algebraMap_mem r,0,A.zero_mem,by ring⟩

theorem lower_le (hz : z^2 ∈ A) : A ≤ extend A z hz :=
  fun f hf => ⟨f,hf,0,A.zero_mem,by ring⟩

theorem pair_zero (ns : NoSq A (z^2)) {u v : V I} (hu : u ∈ A) (hv : v ∈ A)
    (eq : u + v*z = 0) : u = 0 ∧ v = 0 := by
  have h := ns u hu v hv (by rw [eq_neg_of_add_eq_zero_left eq]; ring)
  exact ⟨by simpa [h] using eq,h⟩

private theorem sq_zero_fun {x : V I} (h : x^2 = 0) : x = 0 := by
  funext i
  have hi := congrFun h i
  simp at hi
  exact hi

theorem extend_rigid (rig : Rigid A) (hz : z^2 ∈ A) (ns : NoSq A (z^2)) :
    Rigid (extend A z hz) := by
  rintro _ ⟨u,hu,v,hv,rfl⟩ ne
  have nz : u^2 - z^2*v^2 ≠ 0 := by
    intro h
    have zero := ns u hu v hv (sub_eq_zero.mp h)
    have uz := sq_zero_fun (show u^2 = 0 by simpa [zero] using sub_eq_zero.mp h)
    exact ne (by rw [zero,uz]; ring)
  apply (rig _ (A.sub_mem (A.pow_mem hu 2) (A.mul_mem hz (A.pow_mem hv 2))) nz).subset
  intro i h
  change (u+v*z) i = 0 at h
  change (u^2 - z^2*v^2) i = 0
  rw [show u^2-z^2*v^2=(u+v*z)*(u-v*z) by ring,Pi.mul_apply,h,zero_mul]

theorem rigid_product [Infinite I] (rig : Rigid A) {u v : V I}
    (hu : u ∈ A) (hv : v ∈ A) (h : u*v = 0) : u = 0 ∨ v = 0 := by
  by_contra! bad
  apply Set.infinite_univ (α:=I)
  apply ((rig _ hu bad.1).union (rig _ hv bad.2)).subset
  intro i _
  exact mul_eq_zero.mp (congrFun h i : u i * v i = 0)

theorem extend_noSq [Infinite I] (rig : Rigid A) (hz : z^2 ∈ A) (ns : NoSq A (z^2))
    (hb : b ∈ A) (nb : NoSq A b) (nab : NoSq A (z^2*b)) :
    NoSq (extend A z hz) b := by
  rintro _ ⟨u,hu,v,hv,rfl⟩ _ ⟨w,hw,r,hr,rfl⟩ h
  let p := u*w-v*r*z^2
  let q := v*w-u*r
  let d := w^2-z^2*r^2
  have hp : p ∈ A := A.sub_mem (A.mul_mem hu hw) (A.mul_mem (A.mul_mem hv hr) hz)
  have hq : q ∈ A := A.sub_mem (A.mul_mem hv hw) (A.mul_mem hu hr)
  have hd : d ∈ A := A.sub_mem (A.pow_mem hw 2) (A.mul_mem hz (A.pow_mem hr 2))
  have prod : (p^2 + z^2*q^2-b*d^2) + (2*p*q)*z = 0 := by
    dsimp only [p,q,d]
    linear_combination (w-r*z)^2 * h
  have hc := pair_zero ns
    (A.sub_mem (A.add_mem (A.pow_mem hp 2) (A.mul_mem hz (A.pow_mem hq 2)))
      (A.mul_mem hb (A.pow_mem hd 2)))
    (A.mul_mem (A.mul_mem (show (2:V I) ∈ A by simp) hp) hq) prod
  have pq : p*q = 0 := by
    funext i
    have hi := congrFun hc.2 i
    change 2 * p i * q i = 0 at hi
    change p i * q i = 0
    linarith only [hi]
  have dz : d = 0 := by
    rcases rigid_product rig hp hq pq with zp | zq
    · apply nab (z^2*q) (A.mul_mem hz hq) d hd
      have e := hc.1
      rw [zp] at e
      linear_combination z^2 * e
    · apply nb p hp d hd
      have e := hc.1
      rw [zq] at e
      linear_combination e
  have eq : w^2 = z^2*r^2 := sub_eq_zero.mp dz
  have rz := ns w hw r hr eq
  have wz := sq_zero_fun (show w^2=0 by simpa [rz] using eq)
  rw [rz,wz]
  ring

def ev (T : V I) : ℚ[X] →ₐ[ℚ] V I := aeval T

theorem ev_apply (T : V I) (p : ℚ[X]) (i : I) : ev T p i = p.eval (T i) := by
  have e := aeval_algHom_apply (R:=ℚ) (Pi.evalAlgHom ℚ (fun _ : I => ℚ) i) T p
  change aeval (R:=ℚ) (T i) p = ev T p i at e
  rw [← e,aeval_def]
  simp

theorem ev_zeros {T : V I} (inj : Function.Injective T) {p : ℚ[X]} (hp : p ≠ 0) :
    {i | ev T p i = 0}.Finite := by
  simp only [ev_apply]
  exact (finite_setOfPred_isRoot hp).preimage inj.injOn

theorem ev_inj [Infinite I] {T : V I} (inj : Function.Injective T) :
    Function.Injective (ev T) := by
  intro p q h
  by_contra bad
  apply Set.infinite_univ (α:=I)
  apply (ev_zeros inj (sub_ne_zero.mpr bad)).subset
  intro i _
  simp [map_sub,h]

theorem ev_rigid {T : V I} (inj : Function.Injective T) : Rigid (ev T).range := by
  rintro _ ⟨p,rfl⟩ nz
  exact ev_zeros inj (fun h => nz (by rw [h,map_zero]))

variable {a b c : ℤ × ℤ}

private noncomputable def dxPoly (a : ℤ × ℤ) : ℚ[X] := X - C (a.1:ℚ)

def radiusPoly (a : ℤ × ℤ) : ℚ[X] := (dxPoly a)^2 + C (a.2:ℚ)

private theorem radius_monic (a : ℤ × ℤ) : (radiusPoly a).Monic := by
  unfold radiusPoly dxPoly
  apply ((monic_X_sub_C (a.1:ℚ)).pow 2).add_of_left
  rw [degree_pow,degree_X_sub_C]
  exact degree_C_le.trans_lt (by norm_num)

private theorem radius_degree (a : ℤ × ℤ) : (radiusPoly a).natDegree = 2 := by
  unfold radiusPoly dxPoly
  have deg : ((X - C (a.1:ℚ))^2).natDegree = 2 := by rw [natDegree_pow,natDegree_X_sub_C]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, deg]; decide),deg]

private theorem radius_prime (ha : 0 < a.2) : Prime (radiusPoly a) := by
  apply Irreducible.prime
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [radius_degree]; decide
  intro x hx
  simp only [IsRoot.def,radiusPoly,dxPoly,eval_add,eval_pow,eval_sub,eval_X,eval_C] at hx
  exact (add_pos_of_nonneg_of_pos (sq_nonneg (x-(a.1:ℚ)))
    (by exact_mod_cast ha : 0 < (a.2:ℚ))).ne' hx

private theorem radius_not_dvd (ne : a ≠ b) : ¬ radiusPoly a ∣ radiusPoly b := by
  intro dvd
  have eq := eq_of_monic_of_dvd_of_natDegree_le (radius_monic a) (radius_monic b) dvd
    (by rw [radius_degree,radius_degree])
  have h (z : ℚ) := congrArg (Polynomial.eval z) eq
  simp only [radiusPoly,dxPoly,eval_add,eval_pow,eval_sub,eval_X,eval_C] at h
  have e : (a.1:ℚ) = b.1 := by linarith only [h 0,h 1]
  have f : (a.2:ℚ) = b.2 := by
    have hz := h 0
    rw [e] at hz
    linarith only [hz]
  exact ne (Prod.ext (by exact_mod_cast e) (by exact_mod_cast f))

private theorem parity_descent {q x y : ℚ[X]} (ha : 0 < a.2) (hq : ¬ radiusPoly a ∣ q)
    (h : x^2 = radiusPoly a*q*y^2) : y = 0 := by
  by_contra nz
  have pr := radius_prime ha
  obtain ⟨r,hr⟩ := pr.dvd_of_dvd_pow (n:=2) (show radiusPoly a ∣ x^2 by
    rw [h,mul_assoc]; exact dvd_mul_right _ _)
  have ee : q*y^2 = radiusPoly a*r^2 := by
    apply mul_left_cancel₀ pr.ne_zero
    rw [← mul_assoc,← h,hr]
    ring
  have dy : radiusPoly a ∣ y :=
    pr.dvd_of_dvd_pow ((pr.dvd_or_dvd (show radiusPoly a ∣ q*y^2 from ⟨_,ee⟩)).resolve_left hq)
  obtain ⟨s,hs⟩ := dy
  have hs0 : s ≠ 0 := by intro z; exact nz (by rw [hs,z,mul_zero])
  have h' : r^2 = radiusPoly a*q*s^2 := by
    apply mul_left_cancel₀ pr.ne_zero
    rw [← ee,hs]
    ring
  exact hs0 (parity_descent ha hq h')
termination_by y.natDegree
decreasing_by rw [hs,natDegree_mul pr.ne_zero hs0,radius_degree]; omega

theorem ev_noSq [Infinite I] {T : V I} (inj : Function.Injective T)
    (ha : 0 < a.2) {q : ℚ[X]} (hq : ¬ radiusPoly a ∣ q) :
    NoSq (ev T).range (ev T (radiusPoly a) * ev T q) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  have eq : x^2 = radiusPoly a*q*y^2 := ev_inj inj (by simp only [map_pow,map_mul]; exact h)
  rw [parity_descent ha hq eq,map_zero]

theorem ev_single [Infinite I] {T : V I} (inj : Function.Injective T)
    (ha : 0 < a.2) : NoSq (ev T).range (ev T (radiusPoly a)) := by
  simpa using ev_noSq inj ha (radius_prime ha).not_dvd_one

theorem ev_pair [Infinite I] {T : V I} (inj : Function.Injective T)
    (ha : 0 < a.2) (hab : a ≠ b) :
    NoSq (ev T).range (ev T (radiusPoly a)*ev T (radiusPoly b)) :=
  ev_noSq inj ha (radius_not_dvd hab)

theorem ev_triple [Infinite I] {T : V I} (inj : Function.Injective T)
    (ha : 0 < a.2) (hab : a ≠ b) (hac : a ≠ c) :
    NoSq (ev T).range (ev T (radiusPoly a)*(ev T (radiusPoly b)*ev T (radiusPoly c))) := by
  rw [← map_mul]
  exact ev_noSq inj ha (fun h => ((radius_prime ha).dvd_or_dvd h).elim
    (radius_not_dvd hab) (radius_not_dvd hac))

theorem ev_radius (T : V I) (a : ℤ × ℤ) (i : I) :
    ev T (radiusPoly a) i = (T i - (a.1:ℚ))^2 + (a.2:ℚ) := by
  simp [ev_apply,radiusPoly,dxPoly]

end
end SolymosiDeZeeuw.Auxiliary

/- Local integrality and a finite-image principle. -/
namespace SolymosiDeZeeuw.Auxiliary

open Set
noncomputable section

def Regular (p : ℕ) (x : ℚ) : Prop := ¬ p ∣ x.den

variable {p : ℕ} {x y : ℚ}

theorem reg_int (hp : p.Prime) (a : ℤ) : Regular p (a:ℚ) := by
  simpa [Regular] using hp.not_dvd_one

theorem reg_nat (hp : p.Prime) (a : ℕ) : Regular p (a:ℚ) := by
  simpa [Regular] using hp.not_dvd_one

theorem Regular.neg (h : Regular p x) : Regular p (-x) := by simpa [Regular] using h

theorem Regular.add (h : Regular p x) (h' : Regular p y) (hp : p.Prime) : Regular p (x+y) :=
  fun d => (hp.dvd_mul.mp (d.trans (Rat.add_den_dvd _ _))).elim h h'

theorem Regular.mul (h : Regular p x) (h' : Regular p y) (hp : p.Prime) : Regular p (x*y) :=
  fun d => (hp.dvd_mul.mp (d.trans (Rat.mul_den_dvd _ _))).elim h h'

theorem reg_scale (hp : p.Prime) {m n : ℕ} (hmn : m ∣ n)
    (hx : Regular p ((m:ℚ)*y)) : Regular p ((n:ℚ)*y) := by
  obtain ⟨w,rfl⟩ := hmn
  rw [Nat.cast_mul,mul_comm (m:ℚ),mul_assoc]
  exact (reg_nat hp _).mul hx hp

theorem reg_factor (hp : p.Prime) {b : ℤ} (h : x*y = (b:ℚ)) :
    Regular p x ∨ Regular p y := by
  by_contra bad
  have dx : p ∣ x.den := Classical.byContradiction fun h => bad (.inl h)
  have dy : p ∣ y.den := Classical.byContradiction fun h => bad (.inr h)
  have eq : x.num*y.num = b*x.den*y.den := by
    have e : (x.num:ℚ)*y.num = (b:ℚ)*x.den*y.den := by
      rw [← Rat.mul_den_eq_num,← Rat.mul_den_eq_num,← h]
      ring
    exact_mod_cast e
  have dvd : p ∣ x.num.natAbs*y.num.natAbs := by
    rw [← Int.natAbs_mul,eq,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_of_dvd_right dy _
  rcases hp.dvd_mul.mp dvd with d | d
  · exact hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd d dx : p ∣ 1)
  · exact hp.not_dvd_one (y.reduced.gcd_eq_one ▸ Nat.dvd_gcd d dy : p ∣ 1)

def gap (s : Bool) (t r : ℚ) (a : ℤ × ℤ) : ℚ :=
  (if s then r else -r) - (t-(a.1:ℚ))

variable {a : ℤ × ℤ} {t r : ℚ}

theorem gap_prod (h : r^2 = (t-(a.1:ℚ))^2+(a.2:ℚ)) :
    gap true t r a * gap false t r a = ((-a.2:ℤ):ℚ) := by
  simp only [gap,↓reduceIte,Bool.false_eq_true,Int.cast_neg]
  linear_combination -h

theorem gap_prime (h : r^2 = (t-(a.1:ℚ))^2+(a.2:ℚ)) (hp : p.Prime) :
    ∃ s, Regular p (gap s t r a) := by
  exact (reg_factor hp (gap_prod h)).elim (fun z => ⟨true,z⟩) (fun z => ⟨false,z⟩)

theorem gap_any (h : r^2 = (t-(a.1:ℚ))^2+(a.2:ℚ)) (hp : p.Prime) (ht : Regular p t)
    (s : Bool) : Regular p (gap s t r a) := by
  have v := ht.add (reg_int hp a.1).neg hp
  have w := (v.add v hp).neg
  obtain ⟨e,he⟩ := gap_prime h hp
  by_cases same : e = s
  · exact same ▸ he
  have eq : gap s t r a = -gap e t r a + -((t + -(a.1:ℚ)) + (t + -(a.1:ℚ))) := by
    cases e <;> cases s <;> simp [gap] at same ⊢ <;> ring
  rw [eq]
  exact he.neg.add w hp

theorem gap_real (h : r^2 = (t-(a.1:ℚ))^2+(a.2:ℚ)) :
    ∃ s, |gap s t r a| ≤ |(a.2:ℚ)| + 1 := by
  by_contra! bad
  have e := congrArg abs (gap_prod h)
  rw [abs_mul,Int.cast_neg,abs_neg] at e
  have big : 1 < |gap true t r a| := by linarith [bad true,abs_nonneg (a.2:ℚ)]
  have ge := mul_le_mul_of_nonneg_right big.le (abs_nonneg (gap false t r a))
  linarith [bad false]


variable {I : Type} {R : I → Prop} {P : I → ℕ → Prop} {f g : I → ℚ}

def Controlled (R : I → Prop) (P : I → ℕ → Prop) (f : I → ℚ) : Prop :=
  ∃ (d : ℕ) (c : ℚ), 0 < d ∧ 0 ≤ c ∧ (∀ i, R i → |f i| ≤ c) ∧
    ∀ i p, p.Prime → P i p → Regular p ((d:ℚ)*f i)

theorem Controlled.add (hf : Controlled R P f) (hg : Controlled R P g) : Controlled R P (f+g) := by
  obtain ⟨d,c,hd,hc,hf,h⟩ := hf
  obtain ⟨e,b,he,hb,hg,k⟩ := hg
  refine ⟨d*e,c+b,mul_pos hd he,add_nonneg hc hb,fun i hi =>
    (abs_add_le _ _).trans (add_le_add (hf i hi) (hg i hi)),?_⟩
  intro i p hp hi
  rw [Pi.add_apply,mul_add]
  exact (reg_scale hp (dvd_mul_right d e) (h i p hp hi)).add
    (reg_scale hp (dvd_mul_left e d) (k i p hp hi)) hp

theorem Controlled.mul (hf : Controlled R P f) (hg : Controlled R P g) : Controlled R P (f*g) := by
  obtain ⟨d,c,hd,hc,hf,h⟩ := hf
  obtain ⟨e,b,he,hb,hg,k⟩ := hg
  refine ⟨d*e,c*b,mul_pos hd he,mul_nonneg hc hb,?_,?_⟩
  · intro i hi
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hf i hi) (hg i hi) (abs_nonneg _) hc
  intro i p hp hi
  rw [Pi.mul_apply,Nat.cast_mul,mul_mul_mul_comm]
  exact (h i p hp hi).mul (k i p hp hi) hp

theorem controlled_adjoin {S : Set (I → ℚ)}
    (gen : ∀ g ∈ S, Controlled R P g) (hf : f ∈ Algebra.adjoin ℚ S) :
    Controlled R P f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact gen x hx
  | algebraMap q =>
    refine ⟨q.den,|q|,q.den_pos,abs_nonneg _,fun _ _ => le_rfl,?_⟩
    intro i p hp _
    change Regular p ((q.den:ℚ)*q)
    rw [Rat.den_mul_eq_num]
    exact reg_int hp _
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

theorem controlled_generator {c : ℚ} (hc : 0 ≤ c) (h : ∀ i, R i → |f i| ≤ c)
    (k : ∀ i p, p.Prime → P i p → Regular p (f i)) : Controlled R P f := by
  exact ⟨1,c,one_pos,hc,h,by simpa using k⟩

theorem integer_of_reg {x : ℚ} (h : ∀ p : ℕ, p.Prime → Regular p x) : (x.num:ℚ) = x := by
  have d : x.den = 1 := by
    by_contra ne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
    exact h p hp hd
  simpa [d] using x.num_div_den

theorem finite_uniform {S : Set I} {d : ℕ} {c : ℚ} (hd : 0 < d)
    (bound : ∀ i ∈ S, |f i| ≤ c)
    (intg : ∀ i ∈ S, ∀ p : ℕ, p.Prime → Regular p ((d:ℚ)*f i))
    (fib : ∀ r : ℚ, {i | f i = r}.Finite) : S.Finite := by
  let N := ⌈(d:ℚ)*c⌉
  have dn : (0:ℚ) < d := by exact_mod_cast hd
  apply ((Set.finite_Icc (-N) N).biUnion (fun z _ => fib ((z:ℚ)/d))).subset
  intro i hi
  let v := (d:ℚ)*f i
  have eq : (v.num:ℚ) = v := integer_of_reg (intg i hi)
  have le : |(v.num:ℚ)| ≤ (N:ℚ) := by
    rw [eq]
    change |(d:ℚ)*f i| ≤ _
    rw [abs_mul,abs_of_pos dn]
    exact (mul_le_mul_of_nonneg_left (bound i hi) dn.le).trans (Int.le_ceil _)
  have mem : v.num ∈ Set.Icc (-N) N := by
    have ge := abs_le.mp le
    exact ⟨by exact_mod_cast ge.1,by exact_mod_cast ge.2⟩
  refine Set.mem_iUnion.mpr ⟨v.num,Set.mem_iUnion.mpr ⟨mem,?_⟩⟩
  exact (eq_div_iff dn.ne').mpr ((mul_comm _ _).trans eq.symm)

theorem finite_covered {J : Type} [Fintype J] (R : J → I → Prop) (P : J → I → ℕ → Prop)
    (ctrl : ∀ j, Controlled (R j) (P j) f) (fib : ∀ r : ℚ, {i | f i = r}.Finite) :
    {i | (∃ j, R j i) ∧ ∀ p : ℕ, p.Prime → ∃ j, P j i p}.Finite := by
  classical
  unfold Controlled at ctrl
  choose d c hd hc h k using ctrl
  apply finite_uniform (f:=f) (d:=∏ j, d j) (c:=∑ j, c j)
    (Finset.prod_pos (fun j _ => hd j)) _ _ fib
  · rintro i ⟨⟨j,hj⟩,_⟩
    exact (h j i hj).trans (Finset.single_le_sum (f:=c) (fun l _ => hc l) (Finset.mem_univ j))
  · rintro i ⟨_,hi⟩ p hp
    obtain ⟨j,hj⟩ := hi p hp
    exact reg_scale hp (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) (k j i p hp hj)

end
end SolymosiDeZeeuw.Auxiliary

/- Polynomials of filtered degree six in three quadratic roots. -/
namespace SolymosiDeZeeuw.Auxiliary

open Set Polynomial Module
noncomputable section

variable {I : Type} {T : V I} {B : Subalgebra ℚ (V I)}
abbrev Co (n : ℕ) := Fin n → ℚ

def polyL (T : V I) (n : ℕ) : Co n →ₗ[ℚ] V I where
  toFun u := ∑ i, u i • T^i.val
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r u := by simp [Finset.smul_sum,smul_smul]

theorem polyL_succ (T : V I) {n : ℕ} (u : Co (n+1)) :
    polyL T (n+1) u = algebraMap ℚ (V I) (u 0) + T*polyL T n (fun i => u i.succ) := by
  change (∑ i, u i • T^i.val) = _ + T * (∑ i : Fin n, u i.succ • T^i.val)
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ',Algebra.smul_def,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem polyL_mem (T : V I) {n : ℕ} (u : Co n) :
    polyL T n u ∈ (ev T).range := by
  refine ⟨∑ i, C (u i)*X^i.val,?_⟩
  simp [ev,polyL,Algebra.smul_def]

theorem polyL_inj [Infinite I] (inj : Function.Injective T) (n : ℕ) :
    Function.Injective (polyL T n) := by
  intro u v h
  have eq : (∑ i, C (u i)*X^i.val : ℚ[X]) = ∑ i, C (v i)*X^i.val := by
    apply ev_inj inj
    simpa [ev,polyL,Algebra.smul_def] using h
  funext i
  have coeff (w : Co n) : (∑ j, C (w j)*X^j.val : ℚ[X]).coeff i.val = w i := by
    rw [finsetSum_coeff,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact (coeff_C_mul_X_pow _ _ _).trans (if_neg (fun he => hji (Fin.ext he.symm)))
    · simp
  exact (coeff u).symm.trans ((congrArg (fun p : ℚ[X] => p.coeff i.val) eq).trans (coeff v))

/-- Degree in T, with coefficients in the algebra of locally bounded functions. -/
def Weight (B : Subalgebra ℚ (V I)) (T : V I) : ℕ → V I → Prop
  | 0, f => f ∈ B
  | n+1, f => ∃ a ∈ B, ∃ g, Weight B T n g ∧ f = a + T*g

variable {n : ℕ} {f g y : V I}

theorem weight_add (hf : Weight B T n f) (hg : Weight B T n g) : Weight B T n (f+g) := by
  induction n generalizing f g with
  | zero => exact B.add_mem hf hg
  | succ n ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := hf
    obtain ⟨b,hb,v,hv,rfl⟩ := hg
    exact ⟨_,B.add_mem ha hb,_,ih hu hv,by ring⟩

theorem weight_mul (hg : g ∈ B) (hf : Weight B T n f) : Weight B T n (f*g) := by
  induction n generalizing f with
  | zero => exact B.mul_mem hf hg
  | succ n ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := hf
    exact ⟨_,B.mul_mem ha hg,_,ih hu,by ring⟩

theorem weight_more (hf : Weight B T n f) : Weight B T (n+1) f := by
  induction n generalizing f with
  | zero => exact ⟨f,hf,0,B.zero_mem,by ring⟩
  | succ n ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := hf
    exact ⟨a,ha,u,ih hu,rfl⟩

theorem weight_poly (u : Co (n+1)) : Weight B T n (polyL T (n+1) u) := by
  induction n with
  | zero =>
    rw [polyL_succ]
    simp [polyL,Weight]
  | succ n ih => exact ⟨_,B.algebraMap_mem _,_,ih _,polyL_succ T u⟩

def SimpleRoot (B : Subalgebra ℚ (V I)) (T y : V I) : Prop :=
  y - T ∈ B ∨ y + T ∈ B

theorem weight_root (hy : SimpleRoot B T y) (hf : Weight B T n f) :
    Weight B T (n+1) (f*y) := by
  rcases hy with h | h
  · rw [show f*y = f*(y-T) + (0+T*f) by ring]
    exact weight_add (weight_more (weight_mul h hf)) ⟨_,B.zero_mem,_,hf,rfl⟩
  · rw [show f*y = f*(y+T) + (0+T*(f*(-1))) by ring]
    exact weight_add (weight_more (weight_mul h hf)) ⟨_,B.zero_mem,_,
      weight_mul (B.neg_mem B.one_mem) hf,rfl⟩

def Peel (B : Subalgebra ℚ (V I)) (T : V I) : Prop :=
  ∀ x ∈ B, ∃ c : ℚ, T*x - algebraMap ℚ (V I) c*T ∈ B

theorem normalized (peel : Peel B T) (hf : Weight B T n f) :
    ∃ u : Co n, f - T*polyL T n u ∈ B := by
  induction n generalizing f with
  | zero => exact ⟨0,by rw [map_zero,mul_zero,sub_zero]; exact hf⟩
  | succ n ih =>
    obtain ⟨a,ha,g,hg,rfl⟩ := hf
    obtain ⟨u,hu⟩ := ih hg
    obtain ⟨c,hc⟩ := peel _ hu
    refine ⟨Fin.cons c u,?_⟩
    rw [polyL_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    convert B.add_mem ha hc using 1
    ring


variable {E F : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
  {A : Subalgebra ℚ (V I)} {good : Subalgebra ℚ (V I) → Prop}

structure Block (E : Type) [AddCommGroup E] [Module ℚ E] (A : Subalgebra ℚ (V I))
    (T : V I) (good : Subalgebra ℚ (V I) → Prop) (n : ℕ) where
  L : E →ₗ[ℚ] V I
  inj : Function.Injective L
  mem : ∀ u, L u ∈ A
  wt : ∀ B, good B → ∀ u, Weight B T n (L u)

def polyBlock [Infinite I] (inj : Function.Injective T) (good : Subalgebra ℚ (V I) → Prop)
    (n : ℕ) : Block (Co (n+1)) (ev T).range T good n :=
  ⟨polyL T _,polyL_inj inj _,polyL_mem T,fun _ _ => weight_poly⟩

def pairL (y : V I) (P : E →ₗ[ℚ] V I) (Q : F →ₗ[ℚ] V I) : E × F →ₗ[ℚ] V I where
  toFun u := P u.1 + Q u.2*y
  map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
  map_smul' r u := by simp [smul_add]

def joinBlock (hy : y^2 ∈ A) (ns : NoSq A (y^2))
    (root : ∀ B, good B → SimpleRoot B T y)
    (P : Block E A T good (n+1)) (Q : Block F A T good n) :
    Block (E × F) (extend A y hy) T good (n+1) where
  L := pairL y P.L Q.L
  inj := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ h
    have hh := pair_zero ns (P.mem u) (Q.mem v) h
    exact Prod.ext (P.inj (hh.1.trans (map_zero _).symm)) (Q.inj (hh.2.trans (map_zero _).symm))
  mem u := ⟨_,P.mem u.1,_,Q.mem u.2,rfl⟩
  wt B hb u := weight_add (P.wt B hb u.1) (weight_root (root B hb) (Q.wt B hb u.2))

/-- The quotient by a bounded algebra sees only the n positive powers of T. -/
theorem bound_rank [FiniteDimensional ℚ E] (P : Block E A T good n)
    (hB : good B) (peel : Peel B T) :
    finrank ℚ (LinearMap.range (B.toSubmodule.mkQ.comp P.L)) ≤ n := by
  let M : Co n →ₗ[ℚ] V I := (LinearMap.mulLeft ℚ T).comp (polyL T n)
  let R := B.toSubmodule.mkQ.comp M
  have sub : LinearMap.range (B.toSubmodule.mkQ.comp P.L) ≤ LinearMap.range R := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := normalized peel (P.wt B hB u)
    refine ⟨v,Eq.symm (sub_eq_zero.mp ?_)⟩
    change B.toSubmodule.mkQ (P.L u) - B.toSubmodule.mkQ (T*polyL T n v) = 0
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hv
  exact (Submodule.finrank_mono sub).trans (R.finrank_range_le.trans (by simp [Co]))

abbrev Signs := Bool × Bool × Bool

private theorem small_kernel [FiniteDimensional ℚ E] {J : Type} [Fintype J]
    {G : J → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module ℚ (G i)]
    [∀ i, FiniteDimensional ℚ (G i)] (card : Fintype.card J < 8)
    (cut : ∀ i, finrank ℚ (G i) ≤ 6) (dim : finrank ℚ E = 44)
    (M : E →ₗ[ℚ] (∀ i, G i) × ℚ) : ∃ u, M u = 0 ∧ u ≠ 0 := by
  have sum : finrank ℚ (∀ i, G i) ≤ Fintype.card J * 6 := by
    rw [finrank_pi_fintype]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cut i)).trans (by simp)
  have small : finrank ℚ ((∀ i, G i) × ℚ) < finrank ℚ E := by
    rw [finrank_prod,dim,finrank_self]
    omega
  obtain ⟨u,hu,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) small)
  exact ⟨u,hu,nz⟩

theorem auxiliary [FiniteDimensional ℚ E] [Nonempty I] (P : Block E A T good 6)
    (dim : finrank ℚ E = 44) (rig : Rigid A) (missing : Signs)
    (U : Signs → Subalgebra ℚ (V I)) (ok : ∀ s, good (U s)) (peel : ∀ s, Peel (U s) T) :
    ∃ f : V I, (∀ s, s ≠ missing → f ∈ U s) ∧ ∀ c : ℚ, {i | f i = c}.Finite := by
  classical
  let J : Type := {s : Signs // s ≠ missing}
  let R := fun s : J => (U s.val).toSubmodule.mkQ.comp P.L
  let D := ∀ s : J, LinearMap.range (R s)
  let i₀ := Classical.arbitrary I
  let M : E →ₗ[ℚ] D × ℚ := (LinearMap.pi (fun s : J => (R s).rangeRestrict)).prod
    ((LinearMap.proj i₀).comp P.L)
  have card : Fintype.card J < 8 := by
    have h := Fintype.card_subtype_lt (p:=fun s => s ≠ missing) (x:=missing) (by simp)
    exact lt_of_lt_of_eq h (by decide)
  obtain ⟨u,eq,nz⟩ := small_kernel (G:=fun s : J => LinearMap.range (R s))
    card (fun s => bound_rank P (ok s.val) (peel s.val)) dim M
  have zero : P.L u i₀ = 0 := congrArg Prod.snd eq
  refine ⟨P.L u,?_,?_⟩
  · intro s hs
    have h : R ⟨s,hs⟩ u = 0 :=
      congrArg Subtype.val (congrFun (congrArg Prod.fst eq) (⟨s,hs⟩ : J))
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  · intro c
    have ne : P.L u - algebraMap ℚ (V I) c ≠ 0 := by
      intro h
      have hc : P.L u = algebraMap ℚ (V I) c := sub_eq_zero.mp h
      have cc : c = 0 := (congrFun hc i₀).symm.trans zero
      exact nz (P.inj (by rw [hc,cc,map_zero,map_zero]))
    apply (rig _ (A.sub_mem (P.mem u) (A.algebraMap_mem c)) ne).subset
    intro i hi
    exact sub_eq_zero.mpr (show P.L u i = c from hi)

end
end SolymosiDeZeeuw.Auxiliary

/- A missing sign yields a nonconstant auxiliary function with finite image. -/
namespace SolymosiDeZeeuw.Auxiliary

open Set Module
noncomputable section

variable {I : Type} {T y z w : V I} {a b c : ℤ × ℤ}

theorem three_root_block [Infinite I] (inj : Function.Injective T)
    (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ey : y^2 = ev T (radiusPoly a)) (ez : z^2 = ev T (radiusPoly b))
    (ew : w^2 = ev T (radiusPoly c))
    (U : Signs → Subalgebra ℚ (V I)) (peel : ∀ s, Peel (U s) T)
    (roots : ∀ s, SimpleRoot (U s) T y ∧ SimpleRoot (U s) T z ∧ SimpleRoot (U s) T w)
    (missing : Signs) :
    ∃ f : V I, (∀ s, s ≠ missing → f ∈ U s) ∧ ∀ d : ℚ, {i | f i = d}.Finite := by
  let A := (ev T).range
  have h1 : y^2 ∈ A := ⟨_,ey.symm⟩
  have h2 : z^2 ∈ A := ⟨_,ez.symm⟩
  have h3 : w^2 ∈ A := ⟨_,ew.symm⟩
  have r := ev_rigid inj
  have n1 : NoSq A (y^2) := by rw [ey]; exact ev_single inj ha
  have n2 : NoSq A (z^2) := by rw [ez]; exact ev_single inj hb
  have n3 : NoSq A (w^2) := by rw [ew]; exact ev_single inj hc
  have n12 : NoSq A (y^2*z^2) := by rw [ey,ez]; exact ev_pair inj ha hab
  have n13 : NoSq A (y^2*w^2) := by rw [ey,ew]; exact ev_pair inj ha hac
  have n23 : NoSq A (z^2*w^2) := by rw [ez,ew]; exact ev_pair inj hb hbc
  have n123 : NoSq A (y^2*(z^2*w^2)) := by rw [ey,ez,ew]; exact ev_triple inj ha hab hac
  have r1 := extend_rigid r h1 n1
  have nz := extend_noSq r h1 n1 h2 n2 n12
  have nw := extend_noSq r h1 n1 h3 n3 n13
  have nzw := extend_noSq r h1 n1 (A.mul_mem h2 h3) n23 n123
  have hz := lower_le h1 h2
  have hw := lower_le h1 h3
  have nw' := extend_noSq r1 hz nz hw nw nzw
  have r2 := extend_rigid r1 hz nz
  have r3 := extend_rigid r2 (lower_le hz hw) nw'
  let good := fun B => SimpleRoot B T y ∧ SimpleRoot B T z ∧ SimpleRoot B T w
  let P := polyBlock inj good
  let Q := fun n : ℕ => joinBlock h1 n1 (good:=good) (fun _ h => h.1) (P (n+1)) (P n)
  let R := fun n : ℕ => joinBlock hz nz (good:=good) (fun _ h => h.2.1) (Q (n+1)) (Q n)
  let L := joinBlock (lower_le hz hw) nw' (good:=good) (fun _ h => h.2.2) (R 4) (R 3)
  exact auxiliary L (by simp [Co,finrank_prod]) r3 missing U roots peel

def gapV (T y : V I) (a : ℤ × ℤ) (s : Bool) : V I := fun i => gap s (T i) (y i) a

theorem gap_simple {B : Subalgebra ℚ (V I)} {s : Bool} (h : gapV T y a s ∈ B) :
    SimpleRoot B T y := by
  have d := B.sub_mem h (B.algebraMap_mem (a.1:ℚ))
  cases s
  · right
    convert B.neg_mem d using 1
    funext i
    change y i + T i = -(gap false (T i) (y i) a - (a.1:ℚ))
    simp [gap]; ring
  · left
    convert d using 1
    funext i
    change y i - T i = gap true (T i) (y i) a - (a.1:ℚ)
    simp [gap]; ring

theorem gap_mul {B : Subalgebra ℚ (V I)} {s : Bool} (h : gapV T y a s ∈ B)
    (eq : y^2 = ev T (radiusPoly a)) : T * gapV T y a s ∈ B := by
  have m := B.add_mem
    (B.mul_mem (B.algebraMap_mem ((1:ℚ)/2)) (B.sub_mem (B.algebraMap_mem (a.2:ℚ)) (B.pow_mem h 2)))
    (B.mul_mem (B.algebraMap_mem (a.1:ℚ)) h)
  convert m using 1
  funext i
  have e : (y i)^2 = (T i-(a.1:ℚ))^2+(a.2:ℚ) := (congrFun eq i).trans (ev_radius _ _ _)
  change T i * gap s (T i) (y i) a = 1/2 * ((a.2:ℚ) - (gap s (T i) (y i) a)^2)
    + (a.1:ℚ)*gap s (T i) (y i) a
  cases s <;> simp only [gap,Bool.false_eq_true,↓reduceIte] <;> linear_combination e/2

theorem peel_adjoin {S : Set (V I)} (gen : ∀ x ∈ S, T*x ∈ Algebra.adjoin ℚ S) :
    Peel (Algebra.adjoin ℚ S) T := by
  let B := Algebra.adjoin ℚ S
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0,by simpa using gen x hx⟩
  | algebraMap r => exact ⟨r,by rw [mul_comm,sub_self]; exact B.zero_mem⟩
  | add x y _ _ ih ik =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := ik
    refine ⟨r+s,?_⟩
    rw [map_add]
    convert B.add_mem hr hs using 1
    ring
  | mul x y _ hy ih ik =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := ik
    refine ⟨r*s,?_⟩
    rw [map_mul]
    convert B.add_mem (B.mul_mem hr hy) (B.mul_mem (B.algebraMap_mem r) hs) using 1
    ring

/-- One archimedean place and at most six denominator primes leave a sign unused. -/
theorem missing_sign {t : ℚ} (small : t.den.primeFactors.card ≤ 6)
    (R : Signs → Prop) (P : Signs → ℕ → Prop) (real : ∃ s, R s)
    (prime : ∀ p : ℕ, p.Prime → ∃ s, P s p)
    (other : ∀ p : ℕ, p.Prime → Regular p t → ∀ s, P s p) :
    ∃ m : Signs, (∃ s : {s : Signs // s ≠ m}, R s.val) ∧
      ∀ p : ℕ, p.Prime → ∃ s : {s : Signs // s ≠ m}, P s.val p := by
  classical
  obtain ⟨r,hr⟩ := real
  have all : ∀ p : ℕ, ∃ s, p.Prime → P s p := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨s,hs⟩ := prime p hp
      exact ⟨s,fun _ => hs⟩
    · exact ⟨r,fun h => (hp h).elim⟩
  choose q hq using all
  let K := insert r (t.den.primeFactors.image q)
  have card : K.card < Fintype.card Signs := by
    have le := (Finset.card_insert_le r (t.den.primeFactors.image q)).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans small) 1)
    exact lt_of_le_of_lt le (by decide)
  have miss : ∃ m, m ∉ K := by
    by_contra! full
    have allK : Finset.univ ⊆ K := fun s _ => full s
    exact card.not_ge (by simpa using Finset.card_le_card allK)
  obtain ⟨m,hm⟩ := miss
  have ne : r ≠ m := fun eq => hm (eq ▸ (show r ∈ K from Finset.mem_insert_self _ _))
  refine ⟨m,⟨⟨r,ne⟩,hr⟩,?_⟩
  intro p hp
  by_cases d : p ∣ t.den
  · have mem := Nat.mem_primeFactors.mpr ⟨hp,d,t.den_nz⟩
    have h : q p ∈ K := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ mem)
    exact ⟨⟨q p,fun eq => hm (eq ▸ h)⟩,hq p hp⟩
  · exact ⟨⟨r,ne⟩,other p hp d r⟩

theorem finite_six_system [Infinite I] (inj : Function.Injective T)
    (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ey : y^2 = ev T (radiusPoly a)) (ez : z^2 = ev T (radiusPoly b))
    (ew : w^2 = ev T (radiusPoly c)) :
    {i | (T i).den.primeFactors.card ≤ 6}.Finite := by
  classical
  let Y := gapV T y a
  let Z := gapV T z b
  let W := gapV T w c
  let S := fun s : Signs => ({Y s.1,Z s.2.1,W s.2.2} : Set (V I))
  let U := fun s => Algebra.adjoin ℚ (S s)
  let R := fun (s : Signs) (i : I) =>
    |Y s.1 i| ≤ |(a.2:ℚ)|+1 ∧ |Z s.2.1 i| ≤ |(b.2:ℚ)|+1 ∧ |W s.2.2 i| ≤ |(c.2:ℚ)|+1
  let P := fun (s : Signs) (i : I) (p : ℕ) =>
    Regular p (Y s.1 i) ∧ Regular p (Z s.2.1 i) ∧ Regular p (W s.2.2 i)
  have my (s : Signs) : Y s.1 ∈ U s := Algebra.subset_adjoin (by simp [S])
  have mz (s : Signs) : Z s.2.1 ∈ U s := Algebra.subset_adjoin (by simp [S])
  have mw (s : Signs) : W s.2.2 ∈ U s := Algebra.subset_adjoin (by simp [S])
  have peel (s : Signs) : Peel (U s) T := by
    apply peel_adjoin
    intro u hu
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact gap_mul (my s) ey
    · exact gap_mul (mz s) ez
    · exact gap_mul (mw s) ew
  have roots (s : Signs) : SimpleRoot (U s) T y ∧ SimpleRoot (U s) T z ∧ SimpleRoot (U s) T w :=
    ⟨gap_simple (my s),gap_simple (mz s),gap_simple (mw s)⟩
  let J := fun m : Signs => {s : Signs // s ≠ m}
  let C := fun m : Signs => {i | (∃ s : J m, R s.val i) ∧
    ∀ p : ℕ, p.Prime → ∃ s : J m, P s.val i p}
  have fin (m : Signs) : (C m).Finite := by
    obtain ⟨f,mem,fib⟩ := three_root_block inj ha hb hc hab hac hbc ey ez ew U peel roots m
    refine finite_covered (J:=J m) (fun s => R s.val) (fun s => P s.val) ?_ fib
    intro s
    apply controlled_adjoin _ (mem s.val s.property)
    intro g hg
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact controlled_generator (add_nonneg (abs_nonneg _) zero_le_one)
        (fun _ h => h.1) (fun _ _ _ h => h.1)
    · exact controlled_generator (add_nonneg (abs_nonneg _) zero_le_one)
        (fun _ h => h.2.1) (fun _ _ _ h => h.2.1)
    · exact controlled_generator (add_nonneg (abs_nonneg _) zero_le_one)
        (fun _ h => h.2.2) (fun _ _ _ h => h.2.2)
  apply (Set.finite_iUnion fin).subset
  intro i hi
  have yr : (y i)^2 = (T i-(a.1:ℚ))^2+(a.2:ℚ) := (congrFun ey i).trans (ev_radius _ _ _)
  have zr : (z i)^2 = (T i-(b.1:ℚ))^2+(b.2:ℚ) := (congrFun ez i).trans (ev_radius _ _ _)
  have wr : (w i)^2 = (T i-(c.1:ℚ))^2+(c.2:ℚ) := (congrFun ew i).trans (ev_radius _ _ _)
  apply Set.mem_iUnion.mpr
  apply missing_sign (t:=T i) hi (fun s => R s i) (fun s => P s i)
  · obtain ⟨u,hu⟩ := gap_real yr
    obtain ⟨v,hv⟩ := gap_real zr
    obtain ⟨r,hr⟩ := gap_real wr
    exact ⟨⟨u,v,r⟩,hu,hv,hr⟩
  · intro p hp
    obtain ⟨u,hu⟩ := gap_prime yr hp
    obtain ⟨v,hv⟩ := gap_prime zr hp
    obtain ⟨r,hr⟩ := gap_prime wr hp
    exact ⟨⟨u,v,r⟩,hu,hv,hr⟩
  · intro p hp reg s
    exact ⟨gap_any yr hp reg _,gap_any zr hp reg _,gap_any wr hp reg _⟩

end
end SolymosiDeZeeuw.Auxiliary

namespace SolymosiDeZeeuw.PrimeSupport
open SolymosiDeZeeuw.Auxiliary SolymosiDeZeeuw.PrimePower

/-- Three positive, distinct integral distance quadratics suffice for a
denominator supported on any six primes. Neither their values nor their
exponents are fixed. -/
theorem finite_integral_six (a b c : ℤ × ℤ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {t : ℚ | t.den.primeFactors.card ≤ 6 ∧ squareAt (integralPair a) t ∧
        squareAt (integralPair b) t ∧ squareAt (integralPair c) t}.Finite := by
  classical
  let S := {t : ℚ | t.den.primeFactors.card ≤ 6 ∧ squareAt (integralPair a) t ∧
    squareAt (integralPair b) t ∧ squareAt (integralPair c) t}
  change S.Finite
  by_contra inf
  have : Infinite S := (show S.Infinite from inf).to_subtype
  let T : V S := Subtype.val
  have choose_root (d : ℤ × ℤ) (h : ∀ i : S, squareAt (integralPair d) (T i)) :
      ∃ y : V S, y^2 = ev T (radiusPoly d) := by
    unfold squareAt at h
    choose y hy using h
    exact ⟨y,funext fun i => (hy i).trans (ev_radius T d i).symm⟩
  obtain ⟨y,ey⟩ := choose_root a (fun i => i.property.2.1)
  obtain ⟨z,ez⟩ := choose_root b (fun i => i.property.2.2.1)
  obtain ⟨w,ew⟩ := choose_root c (fun i => i.property.2.2.2)
  have fin := finite_six_system (T:=T) Subtype.val_injective ha hb hc hab hac hbc ey ez ew
  exact Set.infinite_univ (α:=↥S) (fin.subset (fun i _ => i.property.1))

private theorem rational_six (a b c : ℚ × ℚ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {t : ℚ | t.den.primeFactors.card ≤ 6 ∧ squareAt a t ∧ squareAt b t ∧ squareAt c t}.Finite := by
  let A : Fin 3 → ℚ × ℚ := ![a,b,c]
  have pos : ∀ i, 0 < (A i).2 := by intro i; fin_cases i <;> simp [A,ha,hb,hc]
  have inj : Function.Injective A := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [A,hab,hac,hbc,hab.symm,hac.symm,hbc.symm] at h ⊢
  obtain ⟨m,hm,Z,hZ⟩ := integral_family A
  have mn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have zp (i : Fin 3) : 0 < (Z i).2 := by
    have e : ((Z i).2:ℚ) = (m:ℚ)^2*(A i).2 := congrArg Prod.snd (hZ i)
    exact_mod_cast (e.symm ▸ mul_pos (sq_pos_of_ne_zero mn) (pos i) : 0 < ((Z i).2:ℚ))
  have zi : Function.Injective Z := by
    intro i j eq
    apply inj
    apply dilate_inj hm
    rw [← hZ i,← hZ j,eq]
  have f := finite_integral_six (Z 0) (Z 1) (Z 2) (zp _) (zp _) (zp _)
    (zi.ne (by decide)) (zi.ne (by decide)) (zi.ne (by decide))
  have mi : Function.Injective (fun t : ℚ => (m:ℚ)*t) := fun _ _ => mul_left_cancel₀ mn
  apply (f.preimage mi.injOn).subset
  rintro t ⟨small,x,y,z⟩
  have dv : ((m:ℚ)*t).den ∣ t.den := by simpa using Rat.mul_den_dvd (m:ℚ) t
  refine ⟨le_trans (Finset.card_le_card (Nat.primeFactors_mono dv t.den_nz)) small,?_⟩
  rw [hZ,hZ,hZ]
  exact ⟨dilate_square m x,dilate_square m y,dilate_square m z⟩

/-- Three fixed distance quadratics suffice for six varying primes.
The positive integer multiplier may be chosen separately at each point,
provided it is bounded uniformly. -/
theorem finite_six_prime_triple (a b c : ℚ × ℚ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (B : ℕ) :
    {t : ℚ | sparse 5 B t ∧ squareAt a t ∧ squareAt b t ∧ squareAt c t}.Finite := by
  let T (m : ℕ) := {t : ℚ | ((m:ℚ)*t).den.primeFactors.card ≤ 6 ∧
    squareAt a t ∧ squareAt b t ∧ squareAt c t}
  have finite : (⋃ m ∈ Set.Icc 1 B, T m).Finite := by
    apply (Set.finite_Icc _ _).biUnion
    intro m hm
    have pos : 0 < m := hm.1
    have mn : (m:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have mi : Function.Injective (fun t : ℚ => (m:ℚ)*t) := fun _ _ => mul_left_cancel₀ mn
    have di := dilate_inj pos
    have f := rational_six (dilate m a) (dilate m b) (dilate m c)
      (mul_pos (sq_pos_of_ne_zero mn) ha) (mul_pos (sq_pos_of_ne_zero mn) hb)
      (mul_pos (sq_pos_of_ne_zero mn) hc) (di.ne hab) (di.ne hac) (di.ne hbc)
    apply (f.preimage mi.injOn).subset
    rintro t ⟨small,x,y,z⟩
    exact ⟨small,dilate_square m x,dilate_square m y,dilate_square m z⟩
  apply finite.subset
  rintro t ⟨⟨m,hm,hB,small⟩,points⟩
  exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨⟨hm,hB⟩,small,points⟩⟩

end SolymosiDeZeeuw.PrimeSupport

namespace SolymosiDeZeeuw.Chart
open SolymosiDeZeeuw.PrimePower

private def value (s : ℚ) (a : ℚ × ℚ) : ℚ := (s-a.1)^2 + a.2

private def transformed (s : ℚ) (a : ℚ × ℚ) : ℚ × ℚ :=
  ((a.1-s)/value s a, a.2/(value s a)^2)

variable {a b c : ℚ × ℚ} {s t : ℚ}

private theorem positive (s : ℚ) (ha : 0 < a.2) : 0 < value s a :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) ha

private theorem transformed_pos (s : ℚ) (ha : 0 < a.2) : 0 < (transformed s a).2 :=
  div_pos ha (sq_pos_of_pos (positive s ha))

private theorem norm_identity (s : ℚ) (ha : 0 < a.2) :
    (transformed s a).1^2 + (transformed s a).2 = (value s a)⁻¹ := by
  have nz := (positive s ha).ne'
  simp only [transformed]
  field_simp
  unfold value
  ring

private theorem transformed_ne (s : ℚ) (ha : 0 < a.2) (hb : 0 < b.2) (ne : a ≠ b) :
    transformed s a ≠ transformed s b := by
  intro eq
  have val : value s a = value s b := by
    apply inv_injective
    rw [← norm_identity s ha,← norm_identity s hb,eq]
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  simp only [transformed,val] at x y
  have nz := (positive s hb).ne'
  exact ne (Prod.ext (sub_left_inj.mp ((div_left_inj' nz).mp x))
    ((div_left_inj' (pow_ne_zero 2 nz)).mp y))

private theorem transport_square (ha : 0 < a.2) (hs : squareAt a s) (ht : squareAt a t)
    (ne : t ≠ s) : squareAt (transformed s a) (t-s)⁻¹ := by
  obtain ⟨v,hv⟩ := hs
  obtain ⟨y,hy⟩ := ht
  have nz := (positive s ha).ne'
  have diff := sub_ne_zero.mpr ne
  refine ⟨y/((t-s)*v),?_⟩
  change v^2 = value s a at hv
  rw [div_pow,mul_pow,hv,hy]
  simp only [transformed]
  field_simp
  unfold value
  ring

open SolymosiDeZeeuw.PrimeSupport SolymosiDeZeeuw.PrimePower

private theorem finite_count (n B : ℕ) :
    ∀ A : Fin ((if 2 ≤ n ∧ n ≤ 5 then 2 else max 1 (2^n-1))+1) → ℚ × ℚ,
      Function.Injective A → (∀ i, 0 < (A i).2) →
      {t : ℚ | sparse n B t ∧ ∀ i, squareAt (A i) t}.Finite := by
  by_cases h : 2 ≤ n ∧ n ≤ 5
  · rw [if_pos h]
    intro A inj pos
    apply (finite_six_prime_triple (A 0) (A 1) (A 2)
      (pos 0) (pos 1) (pos 2) (inj.ne (by decide)) (inj.ne (by decide))
      (inj.ne (by decide)) B).subset
    rintro t ⟨⟨m,hm,hB,small⟩,points⟩
    exact ⟨⟨m,hm,hB,small.trans (Nat.succ_le_succ h.2)⟩,points 0,points 1,points 2⟩
  · rw [if_neg h]
    intro A inj pos
    exact finite_sparse_family A (fun i => (pos i).ne') inj n
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _) B

end SolymosiDeZeeuw.Chart

open SolymosiDeZeeuw.Chart SolymosiDeZeeuw.PrimePower SolymosiDeZeeuw.PrimeSupport

-- Credit: @er3s56.
theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1.H3 := by
  intro n B A inj pos U base
  let good (s : ℚ) := {t : ℚ | sparse n B (t-s)⁻¹ ∧ ∀ i, squareAt (A i) t}
  have fin : (⋃ s ∈ (U : Set ℚ), good s).Finite := by
    apply U.finite_toSet.biUnion
    intro s hs
    have ti : Function.Injective (fun i => transformed s (A i)) :=
      fun i j => by
        intro eq
        by_contra ne
        exact transformed_ne s (pos i) (pos j) (inj.ne ne) eq
    have f := finite_count n B (fun i => transformed s (A i)) ti
      (fun i => transformed_pos s (pos i))
    have mi : Function.Injective (fun t : ℚ => (t-s)⁻¹) :=
      fun _ _ h => sub_left_inj.mp (inv_injective h)
    apply ((f.preimage mi.injOn).insert s).subset
    rintro t ⟨small,points⟩
    by_cases eq : t = s
    · exact Or.inl eq
    exact Or.inr ⟨small,fun i => transport_square (pos i) (base s hs i) (points i) eq⟩
  apply ((finite_count n B A inj pos).union fin).subset
  rintro t ⟨small | ⟨s,hs,small⟩,points⟩
  · exact Or.inl ⟨small,points⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,small,points⟩⟩)
