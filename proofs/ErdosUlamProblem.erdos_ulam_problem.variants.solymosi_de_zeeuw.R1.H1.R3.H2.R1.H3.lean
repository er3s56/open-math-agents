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

-- Credit: @er3s56.
theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1.H3 := by
  intro a b ha hb hab B
  exact SolymosiDeZeeuw.PrimePower.finite_bounded_cofactor_abscissae a b ha.ne' hb.ne' hab B
