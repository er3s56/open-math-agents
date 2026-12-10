import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1
import Mathlib

/- Root towers of functions on a hypothetical infinite sequence of rational points. -/

namespace SolymosiDeZeeuw.Family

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

theorem radius_prime (ha : 0 < a.2) : Prime (radiusPoly a) := by
  apply Irreducible.prime
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [radius_degree]; decide
  intro x hx
  simp only [IsRoot.def,radiusPoly,dxPoly,eval_add,eval_pow,eval_sub,eval_X,eval_C] at hx
  exact (add_pos_of_nonneg_of_pos (sq_nonneg (x-(a.1:ℚ)))
    (by exact_mod_cast ha : 0 < (a.2:ℚ))).ne' hx

theorem radius_not_dvd (ne : a ≠ b) : ¬ radiusPoly a ∣ radiusPoly b := by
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

theorem ev_radius (T : V I) (a : ℤ × ℤ) (i : I) :
    ev T (radiusPoly a) i = (T i - (a.1:ℚ))^2 + (a.2:ℚ) := by
  simp [ev_apply,radiusPoly,dxPoly]

end
end SolymosiDeZeeuw.Family

/- Local integrality and a finite-image principle. -/
namespace SolymosiDeZeeuw.Family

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
end SolymosiDeZeeuw.Family

/- Polynomials of filtered degree six in three quadratic roots. -/
namespace SolymosiDeZeeuw.Family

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


end
end SolymosiDeZeeuw.Family

namespace SolymosiDeZeeuw.Family

open Set Module
noncomputable section

variable {I : Type} {T y z w : V I} {a b c : ℤ × ℤ}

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


end
end SolymosiDeZeeuw.Family

/- A quadratic tower indexed by an arbitrary finite set of distance conditions. -/
namespace SolymosiDeZeeuw.Family

open Set Module Polynomial
noncomputable section

variable {I ι : Type} {T : V I} {Z : ι → ℤ × ℤ} {Y : ι → V I}
  {A : Subalgebra ℚ (V I)} {good : Subalgebra ℚ (V I) → Prop}

theorem product_noSq [Infinite I] (inj : Function.Injective T) (distinct : Function.Injective Z)
    (pos : ∀ i, 0 < (Z i).2) (S : Finset ι) (hs : S.Nonempty) :
    NoSq (ev T).range (ev T (∏ i ∈ S, radiusPoly (Z i))) := by
  classical
  obtain ⟨i,hi⟩ := hs
  rw [← Finset.mul_prod_erase S (fun j => radiusPoly (Z j)) hi,map_mul]
  apply ev_noSq inj (pos i)
  intro dvd
  obtain ⟨j,hj,h⟩ := ((radius_prime (pos i)).dvd_finsetProd_iff _).mp dvd
  exact radius_not_dvd (distinct.ne (Finset.mem_erase.mp hj).1.symm) h

/-- An injective space of dimension d in filtered degree n. -/
inductive HasBlock (A : Subalgebra ℚ (V I)) (T : V I)
    (good : Subalgebra ℚ (V I) → Prop) (n d : ℕ) : Prop where
  | mk {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
      (P : Block E A T good n) (dim : finrank ℚ E = d)

theorem double_block {y : V I} {n d : ℕ} (hy : y^2 ∈ A) (ns : NoSq A (y^2))
    (root : ∀ B, good B → SimpleRoot B T y) (h : HasBlock A T good n d) :
    HasBlock (extend A y hy) T good (n+1) (d*2) := by
  obtain ⟨P,dim⟩ := h
  let Q : Block _ A T good (n+1) :=
    ⟨P.L,P.inj,P.mem,fun B hb u => weight_more (P.wt B hb u)⟩
  exact .mk (joinBlock hy ns root Q P) (by rw [finrank_prod,dim]; omega)

/-- Adjoining a root doubles the trial space. Any nonempty product of the
remaining quadratics is still nonsquare over the enlarged algebra. -/
theorem family_tower [Infinite I] (inj : Function.Injective T) (distinct : Function.Injective Z)
    (pos : ∀ i, 0 < (Z i).2) (eq : ∀ i, (Y i)^2 = ev T (radiusPoly (Z i)))
    (roots : ∀ B, good B → ∀ i, SimpleRoot B T (Y i)) (k : ℕ) (S : Finset ι) :
    ∃ A : Subalgebra ℚ (V I), Rigid A ∧ (ev T).range ≤ A ∧
      (∀ U : Finset ι, U.Nonempty → Disjoint U S →
        NoSq A (ev T (∏ i ∈ U, radiusPoly (Z i)))) ∧
      HasBlock A T good (k+S.card) ((k+1)*2^S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,ev_rigid inj,le_rfl,fun U hu _ => product_noSq inj distinct pos U hu,?_⟩
    simp only [Finset.card_empty,add_zero,pow_zero,mul_one]
    exact .mk (polyBlock inj good k) (by simp [Co])
  | @insert i S hi ih =>
    obtain ⟨A,rig,sub,free,trial⟩ := ih
    have hy : (Y i)^2 ∈ A := sub ⟨_,(eq i).symm⟩
    have ns : NoSq A ((Y i)^2) := by
      have h := free {i} (Finset.singleton_nonempty _) (by simpa using hi)
      simpa only [eq,Finset.prod_singleton] using h
    refine ⟨_,extend_rigid rig hy ns,sub.trans (lower_le hy),?_,?_⟩
    · intro U hu hd
      obtain ⟨out,dis⟩ := Finset.disjoint_insert_right.mp hd
      apply extend_noSq rig hy ns (sub ⟨_,rfl⟩) (free U hu dis)
      have un := free (insert i U) (Finset.insert_nonempty _ _)
        (Finset.disjoint_insert_left.mpr ⟨hi,dis⟩)
      rw [Finset.prod_insert out,map_mul,← eq i] at un
      exact un
    · rw [Finset.card_insert_of_notMem hi,pow_succ,← mul_assoc,← add_assoc]
      exact double_block hy ns (fun B hb => roots B hb i) trial

variable {E : Type} [AddCommGroup E] [Module ℚ E]

private theorem small_kernel [FiniteDimensional ℚ E] {J : Type} [Fintype J]
    {G : J → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module ℚ (G i)]
    [∀ i, FiniteDimensional ℚ (G i)] {n : ℕ}
    (cut : ∀ i, finrank ℚ (G i) ≤ n) (dim : Fintype.card J * n + 1 < finrank ℚ E)
    (M : E →ₗ[ℚ] (∀ i, G i) × ℚ) : ∃ u, M u = 0 ∧ u ≠ 0 := by
  have sum : finrank ℚ (∀ i, G i) ≤ Fintype.card J * n := by
    rw [finrank_pi_fintype]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cut i)).trans (by simp)
  have small : finrank ℚ ((∀ i, G i) × ℚ) < finrank ℚ E := by
    rw [finrank_prod,finrank_self]
    omega
  obtain ⟨u,hu,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) small)
  exact ⟨u,hu,nz⟩

theorem auxiliary [Nonempty I] {Signs : Type} [Fintype Signs] {n d : ℕ}
    (trial : HasBlock A T good n d) (dim : ∀ j : ℕ, j < Fintype.card Signs → j*n+1 < d)
    (rig : Rigid A) (missing : Signs)
    (U : Signs → Subalgebra ℚ (V I)) (ok : ∀ s, good (U s)) (peel : ∀ s, Peel (U s) T) :
    ∃ f : V I, (∀ s, s ≠ missing → f ∈ U s) ∧ ∀ c : ℚ, {i | f i = c}.Finite := by
  classical
  obtain ⟨P,hd⟩ := trial
  let J : Type := {s : Signs // s ≠ missing}
  let R := fun s : J => (U s.val).toSubmodule.mkQ.comp P.L
  let D := ∀ s : J, LinearMap.range (R s)
  let i₀ := Classical.arbitrary I
  let M : _ →ₗ[ℚ] D × ℚ := (LinearMap.pi (fun s : J => (R s).rangeRestrict)).prod
    ((LinearMap.proj i₀).comp P.L)
  have card : Fintype.card J < Fintype.card Signs := by
    have h := Fintype.card_subtype_lt (p:=fun s => s ≠ missing) (x:=missing) (by simp)
    exact h
  obtain ⟨u,eq,nz⟩ := small_kernel (G:=fun s : J => LinearMap.range (R s))
    (fun s => bound_rank P (ok s.val) (peel s.val)) (hd.symm ▸ dim _ card) M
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


/-- An oversized degree is enough: no optimal basis count is needed. -/
theorem family_auxiliary [Infinite I] [Fintype ι]
    (inj : Function.Injective T) (distinct : Function.Injective Z)
    (pos : ∀ i, 0 < (Z i).2) (eq : ∀ i, (Y i)^2 = ev T (radiusPoly (Z i)))
    (U : (ι → Bool) → Subalgebra ℚ (V I)) (peel : ∀ s, Peel (U s) T)
    (roots : ∀ s i, SimpleRoot (U s) T (Y i)) (missing : ι → Bool) :
    ∃ f : V I, (∀ s, s ≠ missing → f ∈ U s) ∧ ∀ d : ℚ, {i | f i = d}.Finite := by
  classical
  let m := Fintype.card ι
  let N := 2^m
  let k := N*m+1
  let ok := fun B => ∀ i, SimpleRoot B T (Y i)
  obtain ⟨A,rig,_,_,block⟩ := family_tower inj distinct pos eq (good:=ok)
    (fun _ h => h) k Finset.univ
  rw [Finset.card_univ] at block
  refine auxiliary block ?_ rig missing U roots peel
  intro j hj
  rw [Fintype.card_fun,Fintype.card_bool] at hj
  change j < N at hj
  change j*(k+m)+1 < (k+1)*N
  have h := Nat.mul_le_mul_right (k+m) (Nat.succ_le_of_lt hj)
  have hn : 0 < N := by unfold N; positivity
  have hk : k = N*m+1 := rfl
  nlinarith only [h,hn,hk]

end
end SolymosiDeZeeuw.Family

/- Local conditions for an arbitrary number of square roots. -/
namespace SolymosiDeZeeuw.Family

open Set
noncomputable section

/-- A bounded abscissa consumes no sign pattern at infinity. -/
def admissible (r : ℕ) (H t : ℚ) : Prop :=
  t.den.primeFactors.card + 1 < 2^r ∨
    (t.den.primeFactors.card < 2^r ∧ |t| ≤ H)

def gapBound (H : ℚ) (a : ℤ × ℤ) := |(a.2:ℚ)| + 1 + 2*(|H|+|(a.1:ℚ)|)

theorem gapBound_nonneg (H : ℚ) (a : ℤ × ℤ) : 0 ≤ gapBound H a := by
  unfold gapBound
  positivity

theorem gap_exists {t y H : ℚ} {a : ℤ × ℤ} (eq : y^2 = (t-(a.1:ℚ))^2+(a.2:ℚ)) :
    ∃ s, |gap s t y a| ≤ gapBound H a := by
  obtain ⟨s,hs⟩ := gap_real eq
  exact ⟨s,hs.trans (le_add_of_nonneg_right (by positivity))⟩

theorem gap_bounded {t y H : ℚ} {a : ℤ × ℤ} (eq : y^2 = (t-(a.1:ℚ))^2+(a.2:ℚ))
    (ht : |t| ≤ H) (s : Bool) : |gap s t y a| ≤ gapBound H a := by
  obtain ⟨u,hu⟩ := gap_real eq
  have h₁ := abs_le.mp hu
  have h₂ := abs_le.mp (ht.trans (le_abs_self H))
  have h₃ := abs_le.mp (le_refl |(a.1:ℚ)|)
  unfold gapBound
  rw [abs_le]
  cases s <;> cases u <;> simp only [gap,Bool.false_eq_true,↓reduceIte] at h₁ ⊢ <;>
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

variable {ι I : Type} [Fintype ι] [Nonempty ι]

theorem omit_pattern {t H : ℚ} (small : admissible (Fintype.card ι) H t)
    (R : (ι → Bool) → Prop) (P : (ι → Bool) → ℕ → Prop) (real : ∃ s, R s)
    (bounded : |t| ≤ H → ∀ s, R s) (prime : ∀ p : ℕ, p.Prime → ∃ s, P s p)
    (other : ∀ p : ℕ, p.Prime → Regular p t → ∀ s, P s p) :
    ∃ m : ι → Bool, (∃ s : {s : ι → Bool // s ≠ m}, R s.val) ∧
      ∀ p : ℕ, p.Prime → ∃ s : {s : ι → Bool // s ≠ m}, P s.val p := by
  classical
  obtain ⟨r,hr⟩ := real
  have all : ∀ p : ℕ, ∃ s, p.Prime → P s p := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨s,hs⟩ := prime p hp
      exact ⟨s,fun _ => hs⟩
    · exact ⟨r,fun h => (hp h).elim⟩
  choose q hq using all
  let D := t.den.primeFactors.image q
  let K := if |t| ≤ H then D else insert r D
  have le : D.card ≤ t.den.primeFactors.card := Finset.card_image_le
  have card : K.card < Fintype.card (ι → Bool) := by
    rw [Fintype.card_fun,Fintype.card_bool]
    dsimp only [K]
    split
    · unfold admissible at small
      omega
    · rename_i ht
      exact (Finset.card_insert_le r D).trans_lt ((Nat.succ_le_succ le).trans_lt
        (small.resolve_right (fun h => ht h.2)))
  obtain ⟨m,_,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show K.card < (Finset.univ : Finset (ι → Bool)).card by simpa only [Finset.card_univ] using card)
  have avoid : ∃ s : {s : ι → Bool // s ≠ m}, R s.val := by
    by_cases ht : |t| ≤ H
    · have ne : (fun j => !(m j)) ≠ m := by
        intro h
        have e := congrFun h (Classical.arbitrary ι)
        simp at e
      exact ⟨⟨_,ne⟩,bounded ht _⟩
    · have mem : r ∈ K := by simp [K,ht]
      exact ⟨⟨r,fun e => hm (e ▸ mem)⟩,hr⟩
  refine ⟨m,avoid,?_⟩
  intro p hp
  by_cases d : p ∣ t.den
  · have mem := Nat.mem_primeFactors.mpr ⟨hp,d,t.den_nz⟩
    have h : q p ∈ D := Finset.mem_image_of_mem _ mem
    have h' : q p ∈ K := by unfold K; split <;> simp [h]
    exact ⟨⟨q p,fun e => hm (e ▸ h')⟩,hq p hp⟩
  · obtain ⟨s,_⟩ := avoid
    exact ⟨s,other p hp d s.val⟩

/-- The dimension argument and all local constraints, before clearing coefficients. -/
theorem finite_system [Infinite I] {T : V I} {Z : ι → ℤ × ℤ} {Y : ι → V I}
    (inj : Function.Injective T) (distinct : Function.Injective Z)
    (pos : ∀ j, 0 < (Z j).2) (eq : ∀ j, (Y j)^2 = ev T (radiusPoly (Z j))) (H : ℚ) :
    {i | admissible (Fintype.card ι) H (T i)}.Finite := by
  classical
  let G := fun (s : ι → Bool) (j : ι) => gapV T (Y j) (Z j) (s j)
  let U := fun s => Algebra.adjoin ℚ (Set.range (G s))
  let R := fun s (i : I) => ∀ j, |G s j i| ≤ gapBound H (Z j)
  let P := fun s (i : I) (p : ℕ) => ∀ j, Regular p (G s j i)
  have mem (s : ι → Bool) (j : ι) : G s j ∈ U s := Algebra.subset_adjoin ⟨j,rfl⟩
  have peel (s : ι → Bool) : Peel (U s) T := by
    apply peel_adjoin
    rintro _ ⟨j,rfl⟩
    exact gap_mul (mem s j) (eq j)
  have roots (s : ι → Bool) (j : ι) : SimpleRoot (U s) T (Y j) := gap_simple (mem s j)
  let J := fun m : ι → Bool => {s : ι → Bool // s ≠ m}
  let C := fun m : ι → Bool => {i | (∃ s : J m, R s.val i) ∧
    ∀ p : ℕ, p.Prime → ∃ s : J m, P s.val i p}
  have fin (m : ι → Bool) : (C m).Finite := by
    obtain ⟨f,hu,fib⟩ := family_auxiliary inj distinct pos eq U peel roots m
    refine finite_covered (J:=J m) (fun s => R s.val) (fun s => P s.val) ?_ fib
    intro s
    apply controlled_adjoin _ (hu s.val s.property)
    rintro _ ⟨j,rfl⟩
    exact controlled_generator (gapBound_nonneg H (Z j)) (fun _ h => h j) (fun _ _ _ h => h j)
  apply (Set.finite_iUnion fin).subset
  intro i hi
  have rel (j : ι) : (Y j i)^2 = (T i-((Z j).1:ℚ))^2+((Z j).2:ℚ) :=
    (congrFun (eq j) i).trans (ev_radius _ _ _)
  apply Set.mem_iUnion.mpr
  apply omit_pattern (ι:=ι) (t:=T i) (H:=H) hi (fun s => R s i) (fun s => P s i)
  · exact Classical.axiomOfChoice fun j => gap_exists (H:=H) (rel j)
  · exact fun ht s j => gap_bounded (rel j) ht (s j)
  · exact fun p hp => Classical.axiomOfChoice fun j => gap_prime (rel j) hp
  · exact fun p hp reg s j => gap_any (rel j) hp reg (s j)

def integralSquare (a : ℤ × ℤ) (t : ℚ) := ∃ y : ℚ, y^2 = (t-(a.1:ℚ))^2+(a.2:ℚ)

theorem finite_integral (Z : ι → ℤ × ℤ) (distinct : Function.Injective Z)
    (pos : ∀ j, 0 < (Z j).2) (H : ℚ) :
    {t : ℚ | admissible (Fintype.card ι) H t ∧ ∀ j, integralSquare (Z j) t}.Finite := by
  classical
  let S := {t : ℚ | admissible (Fintype.card ι) H t ∧ ∀ j, integralSquare (Z j) t}
  change S.Finite
  by_contra inf
  have : Infinite S := (show S.Infinite from inf).to_subtype
  let T : V S := Subtype.val
  have pick (j : ι) (i : S) : ∃ y : ℚ, y^2 = (T i-((Z j).1:ℚ))^2+((Z j).2:ℚ) :=
    i.property.2 j
  choose Y hy using pick
  have eq (j) : (Y j)^2 = ev T (radiusPoly (Z j)) :=
    funext fun i => (hy j i).trans (ev_radius T (Z j) i).symm
  have fin := finite_system (T:=T) Subtype.val_injective distinct pos eq H
  exact Set.infinite_univ (α:=↥S) (fin.subset (fun i _ => i.property.1))

end
end SolymosiDeZeeuw.Family

/- Rational coefficients, uniformly bounded integer multipliers and changes of coordinate. -/
namespace SolymosiDeZeeuw.Family
open Set

def squareAt (a : ℚ × ℚ) (t : ℚ) := ∃ y : ℚ, y^2 = (t-a.1)^2+a.2
private def integralPair (a : ℤ × ℤ) : ℚ × ℚ := (a.1,a.2)

variable {t : ℚ}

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

variable [Nonempty ι]

theorem finite_rational (A : ι → ℚ × ℚ) (distinct : Function.Injective A)
    (pos : ∀ i, 0 < (A i).2) (H : ℚ) :
    {t : ℚ | admissible (Fintype.card ι) H t ∧ ∀ i, squareAt (A i) t}.Finite := by
  obtain ⟨m,hm,Z,hZ⟩ := integral_family A
  have mn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have zp (i : ι) : 0 < (Z i).2 := by
    have e : ((Z i).2:ℚ) = (m:ℚ)^2*(A i).2 := congrArg Prod.snd (hZ i)
    exact_mod_cast (e.symm ▸ mul_pos (sq_pos_of_ne_zero mn) (pos i) : 0 < ((Z i).2:ℚ))
  have zi : Function.Injective Z := by
    intro i j eq
    apply distinct
    apply dilate_inj hm
    rw [← hZ i,← hZ j,eq]
  have f := finite_integral Z zi zp (|(m:ℚ)| * H)
  have mi : Function.Injective (fun t : ℚ => (m:ℚ)*t) := fun _ _ => mul_left_cancel₀ mn
  apply (f.preimage mi.injOn).subset
  rintro t ⟨small,points⟩
  have dv : ((m:ℚ)*t).den ∣ t.den := by simpa using Rat.mul_den_dvd (m:ℚ) t
  have le := Finset.card_le_card (Nat.primeFactors_mono dv t.den_nz)
  refine ⟨?_,?_⟩
  · rcases small with h | ⟨h,ht⟩
    · exact Or.inl (lt_of_le_of_lt (Nat.succ_le_succ le) h)
    · exact Or.inr ⟨le.trans_lt h,by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)⟩
  · intro i
    change squareAt (integralPair (Z i)) ((m:ℚ)*t)
    rw [hZ]
    exact dilate_square _ (points i)

def scaled (r B : ℕ) (H t : ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ B ∧ admissible r H ((m:ℚ)*t)

theorem finite_scaled (A : ι → ℚ × ℚ) (distinct : Function.Injective A)
    (pos : ∀ i, 0 < (A i).2) (B : ℕ) (H : ℚ) :
    {t : ℚ | scaled (Fintype.card ι) B H t ∧ ∀ i, squareAt (A i) t}.Finite := by
  let T (m : ℕ) := {t : ℚ | admissible (Fintype.card ι) H ((m:ℚ)*t) ∧ ∀ i, squareAt (A i) t}
  have finite : (⋃ m ∈ Set.Icc 1 B, T m).Finite := by
    apply (Set.finite_Icc _ _).biUnion
    intro m hm
    have mp : 0 < m := hm.1
    have mn : (m:ℚ) ≠ 0 := by exact_mod_cast mp.ne'
    have mi : Function.Injective (fun t : ℚ => (m:ℚ)*t) := fun _ _ => mul_left_cancel₀ mn
    have f := finite_rational (fun i => dilate m (A i)) ((dilate_inj mp).comp distinct)
      (fun i => mul_pos (sq_pos_of_ne_zero mn) (pos i)) H
    apply (f.preimage mi.injOn).subset
    rintro t ⟨small,h⟩
    exact ⟨small,fun i => dilate_square m (h i)⟩
  apply finite.subset
  rintro t ⟨⟨m,hm,hB,small⟩,points⟩
  exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨⟨hm,hB⟩,small,points⟩⟩

private def value (s : ℚ) (a : ℚ × ℚ) : ℚ := (s-a.1)^2 + a.2

private def transformed (s : ℚ) (a : ℚ × ℚ) : ℚ × ℚ :=
  ((a.1-s)/value s a, a.2/(value s a)^2)

variable {a b : ℚ × ℚ} {s : ℚ}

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

/-- Allow any one of finitely many coordinates to meet the support and size bound. -/
def charts (r B : ℕ) (H : ℚ) (U : Finset ℚ) (t : ℚ) : Prop :=
  scaled r B H t ∨ ∃ s ∈ U, scaled r B H (t-s)⁻¹

/-- For r distinct positive distance quadratics one may allow up to 2^r−2
varying denominator primes, or 2^r−1 on a bounded interval. The same tests
apply after inversion at any of finitely many common square points. -/
theorem finite_charts (A : ι → ℚ × ℚ) (inj : Function.Injective A)
    (pos : ∀ i, 0 < (A i).2) (B : ℕ) (H : ℚ) (U : Finset ℚ)
    (base : ∀ s ∈ U, ∀ i, squareAt (A i) s) :
    {t : ℚ | charts (Fintype.card ι) B H U t ∧ ∀ i, squareAt (A i) t}.Finite := by
  let good (s : ℚ) := {t : ℚ | scaled (Fintype.card ι) B H (t-s)⁻¹ ∧ ∀ i, squareAt (A i) t}
  have fin : (⋃ s ∈ (U : Set ℚ), good s).Finite := by
    apply U.finite_toSet.biUnion
    intro s hs
    have ti : Function.Injective (fun i => transformed s (A i)) :=
      fun i j => by
        intro eq
        by_contra ne
        exact transformed_ne s (pos i) (pos j) (inj.ne ne) eq
    have f := finite_scaled (fun i => transformed s (A i)) ti
      (fun i => transformed_pos s (pos i)) B H
    have mi : Function.Injective (fun t : ℚ => (t-s)⁻¹) :=
      fun _ _ h => sub_left_inj.mp (inv_injective h)
    apply ((f.preimage mi.injOn).insert s).subset
    rintro t ⟨small,points⟩
    by_cases eq : t = s
    · exact Or.inl eq
    exact Or.inr ⟨small,fun i => transport_square (pos i) (base s hs i) (points i) eq⟩
  apply ((finite_scaled A inj pos B H).union fin).subset
  rintro t ⟨small | ⟨s,hs,small⟩,points⟩
  · exact Or.inl ⟨small,points⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,small,points⟩⟩)

/-- A direct corollary for bounded rational abscissae. -/
theorem finite_bounded (A : ι → ℚ × ℚ) (inj : Function.Injective A)
    (pos : ∀ i, 0 < (A i).2) (H : ℚ) :
    {t : ℚ | |t| ≤ H ∧ t.den.primeFactors.card < 2^Fintype.card ι ∧
      ∀ i, squareAt (A i) t}.Finite := by
  apply (finite_rational A inj pos H).subset
  exact fun _ h => ⟨Or.inr ⟨h.2.1,h.1⟩,h.2.2⟩

theorem finite_unbounded (A : ι → ℚ × ℚ) (inj : Function.Injective A)
    (pos : ∀ i, 0 < (A i).2) :
    {t : ℚ | t.den.primeFactors.card + 1 < 2^Fintype.card ι ∧
      ∀ i, squareAt (A i) t}.Finite := by
  apply (finite_rational A inj pos 0).subset
  exact fun _ h => ⟨Or.inl h.1,h.2⟩

end SolymosiDeZeeuw.Family

-- Credit: @er3s56.
theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R3_H2_R1.H3 := by
  intro n B H A inj pos U base
  have f := SolymosiDeZeeuw.Family.finite_charts A inj pos B H U base
  rw [Fintype.card_fin] at f
  exact f
