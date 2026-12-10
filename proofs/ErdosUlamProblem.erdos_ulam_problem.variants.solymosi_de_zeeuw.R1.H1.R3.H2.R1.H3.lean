import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1
import Mathlib

/-!
# Prime-power denominators in simultaneous rational distance equations

The prime and its exponent both vary. Casting the two factors of a difference
of squares as divisors of a prime power forces one factor to divide a fixed
integer. For two different quadratics this gives a finite list of nonzero
polynomials of degree at most two satisfied by the denominator.
-/

namespace SolymosiDeZeeuw.PrimePower

open Polynomial Set

/-- The denominator 1 is included by taking exponent zero. -/
def singlePrime (d : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ d = p^e

private theorem comparable {d a b : ℕ} (hd : singlePrime d) (ha : a ∣ d) (hb : b ∣ d) :
    a ∣ b ∨ b ∣ a := by
  obtain ⟨p,e,hp,rfl⟩ := hd
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  rcases le_total i j with h | h
  · exact Or.inl (pow_dvd_pow p h)
  · exact Or.inr (pow_dvd_pow p h)

private theorem singlePrime_of_dvd {d m : ℕ} (h : m ∣ d) (hd : singlePrime d) :
    singlePrime m := by
  obtain ⟨p,e,hp,rfl⟩ := hd
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp h
  exact ⟨p,j,hp,hj⟩

private theorem divides_fixed {u v : ℤ} {D : ℕ} (hh : u ∣ v*(D : ℤ)) :
    u ∣ v*(Int.gcd u D : ℤ) := by
  rw [Int.gcd_eq_gcd_ab, mul_add]
  apply dvd_add
  · exact dvd_mul_of_dvd_right (dvd_mul_right u _) _
  · rw [← mul_assoc]
    exact dvd_mul_of_dvd_left hh _

private theorem fixed_factor {X Y B : ℤ} {d : ℕ} (hd : singlePrime d)
    (hcop : IsCoprime X (d : ℤ)) (h : Y^2=X^2+B*(d:ℤ)^2) :
    ∃ k : ℤ, k ∣ 2*B ∧ k*(2*X+k)=B*(d:ℤ)^2 := by
  let D := d^2
  have hD : singlePrime D := by
    obtain ⟨p,e,hp,he⟩ := hd
    exact ⟨p,e*2,hp,by simp [D,he,pow_mul]⟩
  let f := Y-X
  let g := Y+X
  have prod : f*g = B*(D:ℤ) := by dsimp [f,g,D]; nlinarith only [h]
  have cop : IsCoprime X (D:ℤ) := by simpa [D] using hcop.pow_right (n := 2)
  have bound (a b : ℤ) (hab : (Int.gcd a D) ∣ (Int.gcd b D))
      (ab : a*b=B*(D:ℤ)) (diff : b-a=2*X ∨ a-b=2*X) : a ∣ 2*B := by
    let G : ℤ := Int.gcd a D
    have ga : G ∣ a := Int.gcd_dvd_left _ _
    have gb : G ∣ b := (show (Int.gcd a D : ℤ) ∣ (Int.gcd b D : ℤ) by exact_mod_cast hab).trans
      (Int.gcd_dvd_left _ _)
    have gd : G ∣ (D:ℤ) := Int.gcd_dvd_right _ _
    have gx : G ∣ 2*X := diff.elim (fun hg => hg ▸ dvd_sub gb ga) (fun hg => hg ▸ dvd_sub ga gb)
    have gtwo : G ∣ 2 := (cop.of_isCoprime_of_dvd_right gd).symm.dvd_of_dvd_mul_right gx
    have adv := divides_fixed (show a ∣ B*(D:ℤ) from ⟨b,ab.symm⟩)
    exact adv.trans (by simpa only [mul_comm B] using mul_dvd_mul_left B gtwo)
  have hf : Int.gcd f D ∣ D := by exact_mod_cast Int.gcd_dvd_right f (D:ℤ)
  have hg : Int.gcd g D ∣ D := by exact_mod_cast Int.gcd_dvd_right g (D:ℤ)
  have diff : g-f=2*X := by dsimp [f,g]; ring
  rcases comparable hD hf hg with hfg | hgf
  · refine ⟨f,bound f g hfg prod (Or.inl diff),?_⟩
    dsimp [f]
    nlinarith only [h]
  · refine ⟨-g, neg_dvd.mpr (bound g f hgf ((mul_comm g f).trans prod) (Or.inr diff)),?_⟩
    dsimp [g]
    nlinarith only [h]

def squareAt (a : ℚ × ℚ) (t : ℚ) : Prop :=
  ∃ y : ℚ, y^2 = (t-a.1)^2+a.2

def integralPair (a : ℤ × ℤ) : ℚ × ℚ := (a.1,a.2)

private theorem factor_of_point (a : ℤ × ℤ) {t : ℚ} (ht : singlePrime t.den)
    (hy : squareAt (integralPair a) t) :
    ∃ k : ℤ, k ∣ 2*a.2 ∧ k*(2*(t.num-a.1*t.den)+k)=a.2*(t.den:ℤ)^2 := by
  obtain ⟨y,hy⟩ := hy
  change y^2 = (t-(a.1:ℚ))^2 + a.2 at hy
  let xc := t.num-a.1*t.den
  have hcop : IsCoprime xc (t.den : ℤ) := by
    obtain ⟨u,v,h⟩ := t.isCoprime_num_den
    refine ⟨u,v+u*a.1,?_⟩
    dsimp [xc]
    linear_combination h
  have sq : IsSquare ((xc^2+a.2*(t.den:ℤ)^2 : ℤ):ℚ) := by
    refine ⟨(t.den:ℚ)*y,?_⟩
    dsimp [xc]
    push_cast
    rw [← t.den_mul_eq_num]
    linear_combination -((t.den:ℚ)^2)*hy
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp sq
  exact fixed_factor ht hcop (by simpa only [pow_two] using hz.symm)

/-- After a signed divisor k and l have been chosen, every denominator is
a root of this polynomial. Its coefficients are integers. -/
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

private theorem finite_divisors (z : ℤ) (hz : z ≠ 0) : {k : ℤ | k ∣ z}.Finite := by
  change Finite {k : ℤ // k ∣ z}
  let _ : Fintype {k : ℤ // k ∣ z} := UniqueFactorizationMonoid.fintypeSubtypeDvd z hz
  infer_instance

theorem integral_pair_candidates (a b : ℤ × ℤ) {t : ℚ} (ha : a.2 ≠ 0)
    (hs : singlePrime t.den) (h1 : squareAt (integralPair a) t) (h2 : squareAt (integralPair b) t) :
    ∃ k : ℤ, k ∣ 2*a.2 ∧ ∃ l : ℤ, l ∣ 2*b.2 ∧
      (denominatorPolynomial a b k l).IsRoot (t.den:ℚ) ∧ t = abscissaFrom a k t.den := by
  obtain ⟨k,hk,hke⟩ := factor_of_point a hs h1
  obtain ⟨l,hl,hle⟩ := factor_of_point b hs h2
  have kn : k ≠ 0 := by rintro rfl; simp [ha] at hk
  refine ⟨k,hk,l,hl,?_,?_⟩
  · have eqn : (l*a.2-k*b.2)*(t.den:ℤ)^2 + (2*k*l*(a.1-b.1))*(t.den:ℤ) + k*l*(l-k)=0 := by
      linear_combination -l*hke+k*hle
    simpa only [IsRoot,denominatorPolynomial, eval_add,eval_monomial,pow_one,pow_zero,mul_one] using
      (show (((l*a.2-k*b.2:ℤ):ℚ)*(t.den:ℚ)^2 + ((2*k*l*(a.1-b.1):ℤ):ℚ)*(t.den:ℚ)
        + ((k*l*(l-k):ℤ):ℚ))=0 by exact_mod_cast eqn)
  · have he : (k:ℚ)*(2*((t.num:ℚ)-a.1*t.den)+k)=(a.2:ℚ)*(t.den:ℚ)^2 := by exact_mod_cast hke
    rw [← t.den_mul_eq_num] at he
    dsimp [abscissaFrom]
    field_simp [show (k:ℚ)≠0 by exact_mod_cast kn, show (t.den:ℚ)≠0 by exact_mod_cast t.den_nz]
    linarith only [he]

/-- Finiteness is uniform over the choice of prime and over the exponent. -/
theorem finite_integral_pair (a b : ℤ × ℤ) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hab : a ≠ b) :
    {t : ℚ | singlePrime t.den ∧ squareAt (integralPair a) t ∧ squareAt (integralPair b) t}.Finite := by
  let roots (k l : ℤ) := (abscissaFrom a k) '' {d : ℚ | (denominatorPolynomial a b k l).IsRoot d}
  have fa := finite_divisors (2*a.2) (mul_ne_zero (by decide) ha)
  have fb := finite_divisors (2*b.2) (mul_ne_zero (by decide) hb)
  have fin : (⋃ k ∈ {k : ℤ | k ∣ 2*a.2}, ⋃ l ∈ {l : ℤ | l ∣ 2*b.2}, roots k l).Finite := by
    apply fa.biUnion
    intro k hk
    apply fb.biUnion
    intro l hl
    have kn : k ≠ 0 := by rintro rfl; simp [ha] at hk
    have ln : l ≠ 0 := by rintro rfl; simp [hb] at hl
    exact ((denominatorPolynomial a b k l).finite_setOfPred_isRoot (denominatorPolynomial_ne_zero hab kn ln)).image _
  apply fin.subset
  rintro t ⟨hp,hta,htb⟩
  obtain ⟨k,hk,l,hl,hr,he⟩ := integral_pair_candidates a b ha hp hta htb
  exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk,Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr
    ⟨hl,⟨(t.den:ℚ),hr,he.symm⟩⟩⟩⟩⟩

private def scale (m : ℚ) (a : ℚ × ℚ) : ℚ × ℚ := (m*a.1,m^2*a.2)

private theorem integral_model (a b : ℚ × ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ A B : ℤ × ℤ, integralPair A = scale m a ∧ integralPair B = scale m b := by
  let N := a.1.den+a.2.den+b.1.den+b.2.den
  let m := N.factorial
  have clear (q : ℚ) (hq : q.den ≤ N) : ∃ z : ℤ, (z : ℚ) = (m:ℚ)*q := by
    obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hq
    refine ⟨(k:ℤ)*q.num,?_⟩
    dsimp only [m]
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← q.den_mul_eq_num]
    ring
  have make (h : ℚ × ℚ) (h1 : h.1.den ≤ N) (h2 : h.2.den ≤ N) :
      ∃ A : ℤ × ℤ, integralPair A = scale m h := by
    obtain ⟨u,hu⟩ := clear h.1 h1
    obtain ⟨v,hv⟩ := clear h.2 h2
    refine ⟨(u,(m:ℤ)*v),Prod.ext hu ?_⟩
    change (((m:ℤ)*v:ℤ):ℚ) = (m:ℚ)^2*h.2
    push_cast
    rw [hv]
    ring
  obtain ⟨A,hA⟩ := make a (by dsimp [N]; omega) (by dsimp [N]; omega)
  obtain ⟨B,hB⟩ := make b (by dsimp [N]; omega) (by dsimp [N]; omega)
  exact ⟨m,Nat.factorial_pos _,A,B,hA,hB⟩

private theorem scale_square {a : ℚ × ℚ} {t : ℚ} (m : ℕ) (h : squareAt a t) :
    squareAt (scale m a) ((m:ℚ)*t) := by
  obtain ⟨y,hy⟩ := h
  refine ⟨(m:ℚ)*y,?_⟩
  dsimp [scale]
  linear_combination (m:ℚ)^2*hy

/-- The fraction may use any prime power as its denominator, including one.
The shifts and the two nonzero constant terms may be arbitrary rationals. -/
theorem finite_prime_power_abscissae (a b : ℚ × ℚ)
    (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hab : a ≠ b) :
    {t : ℚ | singlePrime t.den ∧ squareAt a t ∧ squareAt b t}.Finite := by
  obtain ⟨m,hm,A,B,hA,hB⟩ := integral_model a b
  have mn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have sndA : (A.2:ℚ) = (m:ℚ)^2 * a.2 := congrArg Prod.snd hA
  have sndB : (B.2:ℚ) = (m:ℚ)^2 * b.2 := congrArg Prod.snd hB
  have An : A.2 ≠ 0 := fun h => (mul_ne_zero (pow_ne_zero 2 mn) ha) (by simpa [h] using sndA.symm)
  have Bn : B.2 ≠ 0 := fun h => (mul_ne_zero (pow_ne_zero 2 mn) hb) (by simpa [h] using sndB.symm)
  have AB : A ≠ B := by
    rintro rfl
    have e := hA.symm.trans hB
    exact hab (Prod.ext (mul_left_cancel₀ mn (congrArg Prod.fst e))
      (mul_left_cancel₀ (pow_ne_zero 2 mn) (congrArg Prod.snd e)))
  have fin := finite_integral_pair A B An Bn AB
  have inj : Function.Injective (fun t : ℚ => (m:ℚ)*t) := fun _ _ => mul_left_cancel₀ mn
  apply (fin.preimage inj.injOn).subset
  rintro t ⟨ht,h1,h2⟩
  have dv : ((m:ℚ)*t).den ∣ t.den := by simpa using Rat.mul_den_dvd (m:ℚ) t
  exact ⟨singlePrime_of_dvd dv ht,hA ▸ scale_square m h1,hB ▸ scale_square m h2⟩

/-- All but one prime power can be absorbed by a positive integer at most B. -/
def boundedCofactor (B d : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ ∃ p e : ℕ, p.Prime ∧ d ∣ m*p^e

private theorem den_dvd_of_integral_multiple {x : ℚ} {n : ℕ} {z : ℤ}
    (h : (z:ℚ)=(n:ℚ)*x) : x.den ∣ n := by
  have eqn : z*(x.den:ℤ)=(n:ℤ)*x.num := by
    exact_mod_cast (show (z:ℚ)*(x.den:ℚ)=(n:ℚ)*(x.num:ℚ) by rw [h,← x.den_mul_eq_num]; ring)
  have hd : (x.den:ℤ) ∣ (n:ℤ)*x.num := ⟨z,eqn.symm.trans (mul_comm _ _)⟩
  exact_mod_cast x.isCoprime_num_den.symm.dvd_of_dvd_mul_right hd

private theorem finite_fixed_cofactor (a b : ℚ × ℚ) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0)
    (hab : a ≠ b) (m : ℕ) (hm : 0 < m) :
    {t : ℚ | (∃ p e : ℕ, p.Prime ∧ t.den ∣ m*p^e) ∧ squareAt a t ∧ squareAt b t}.Finite := by
  have mn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have inj : Function.Injective (fun t : ℚ => (m:ℚ)*t) := fun _ _ => mul_left_cancel₀ mn
  have scaled_ne : scale m a ≠ scale m b := fun h => hab
    (Prod.ext (mul_left_cancel₀ mn (congrArg Prod.fst h))
      (mul_left_cancel₀ (pow_ne_zero 2 mn) (congrArg Prod.snd h)))
  have fin := finite_prime_power_abscissae (scale m a) (scale m b)
    (mul_ne_zero (pow_ne_zero 2 mn) ha) (mul_ne_zero (pow_ne_zero 2 mn) hb) scaled_ne
  apply (fin.preimage inj.injOn).subset
  rintro t ⟨⟨p,e,hp,v,hv⟩,h1,h2⟩
  have integer : (((v:ℤ)*t.num:ℤ):ℚ) = ((p^e:ℕ):ℚ)*((m:ℚ)*t) := by
    have rel : (m:ℚ)*(p:ℚ)^e = (t.den:ℚ)*v := by exact_mod_cast hv
    push_cast
    rw [← t.den_mul_eq_num]
    linear_combination -t*rel
  have power : singlePrime (p^e) := ⟨p,e,hp,rfl⟩
  exact ⟨singlePrime_of_dvd (den_dvd_of_integral_multiple integer) power, scale_square m h1, scale_square m h2⟩

/-- Uniform in the prime and its exponent, even with a bounded extra factor. -/
theorem finite_bounded_cofactor_abscissae (a b : ℚ × ℚ) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0)
    (hab : a ≠ b) (B : ℕ) :
    {t : ℚ | boundedCofactor B t.den ∧ squareAt a t ∧ squareAt b t}.Finite := by
  let s (m : ℕ) := {t : ℚ | (∃ p e : ℕ, p.Prime ∧ t.den ∣ m*p^e) ∧ squareAt a t ∧ squareAt b t}
  have f : (⋃ m ∈ Set.Icc 1 B, s m).Finite :=
    (Set.finite_Icc 1 B).biUnion (fun m hm => finite_fixed_cofactor a b ha hb hab m hm.1)
  apply f.subset
  rintro t ⟨⟨m,hm,hB,hp⟩,h1,h2⟩
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨⟨hm,hB⟩,hp,h1,h2⟩⟩

end SolymosiDeZeeuw.PrimePower

/-!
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

private theorem cross_product (s : Split t a) (r : Split t b)
    (same : ∀ p ∈ t.den.primeFactors, primary t p ∣ 2*s.u ↔ primary t p ∣ 2*r.u) :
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
  rcases primary_side s hp with left | right
  · exact dvd_mul_of_dvd_left ((same p mem).mp left) _
  · rw [mul_right_comm]
    exact dvd_mul_of_dvd_left right _

private theorem proportional (s : Split t a) (r : Split t b)
    (same : ∀ p ∈ t.den.primeFactors, primary t p ∣ 2*s.u ↔ primary t p ∣ 2*r.u) :
    ∃ k : ℤ, (2*a.2)*r.u = k*s.u := by
  obtain ⟨k,hk⟩ := cross_product s r same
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

private theorem finite_uniformSide (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hab : a ≠ b) :
    (uniformSide a b).Finite := by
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
  rintro t ⟨⟨s,dv⟩,h⟩
  obtain ⟨r,small⟩ := small_side h
  obtain ⟨k,hk⟩ : (t.den:ℤ)^2 ∣ 2*r.u*s.v := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left dv _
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

/-- With two varying primes and a bounded cofactor, just two square
conditions suffice. The two primes need not be specified in advance. -/
theorem finite_two_prime_pair (a b : ℚ × ℚ)
    (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hab : a ≠ b) (B : ℕ) :
    {t : ℚ | sparse 1 B t ∧ squareAt a t ∧ squareAt b t}.Finite := by
  let A : Fin 2 → ℚ × ℚ := ![a,b]
  have nz : ∀ i, (A i).2 ≠ 0 := by intro i; fin_cases i <;> simp [A,ha,hb]
  have inj : Function.Injective A := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [A,hab,hab.symm] at h ⊢
  apply (finite_sparse_family A nz inj 1 (by decide) B).subset
  rintro t ⟨small,h1,h2⟩
  refine ⟨small,?_⟩
  intro i
  fin_cases i
  · exact h1
  · exact h2

/-- Three distinct distance quadratics suffice for two varying primes. -/
theorem finite_two_prime_triple (a b c : ℚ × ℚ)
    (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hc : c.2 ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (B : ℕ) :
    {t : ℚ | sparse 1 B t ∧ squareAt a t ∧ squareAt b t ∧ squareAt c t}.Finite := by
  let A : Fin 3 → ℚ × ℚ := ![a,b,c]
  have nz : ∀ i, (A i).2 ≠ 0 := by intro i; fin_cases i <;> simp [A,ha,hb,hc]
  have inj : Function.Injective A := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [A,hab,hac,hbc,hab.symm,hac.symm,hbc.symm] at h ⊢
  apply (finite_sparse_family A nz inj 1 (by decide) B).subset
  rintro t ⟨small,h1,h2,h3⟩
  refine ⟨small,?_⟩
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

end SolymosiDeZeeuw.PrimeSupport

-- Credit: @er3s56.
theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1.H3 := by
  intro n B A inj pos
  exact SolymosiDeZeeuw.PrimeSupport.finite_sparse_family A (fun i => (pos i).ne') inj n
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _) B
