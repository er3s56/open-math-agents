import FormalConjectures.OEIS.«38552»

/-! # From maximal imaginary quadratic discriminants to maximal radicands

The mod-24 conjecture for maximal squarefree radicands and the catalogue comparison
of the largest odd and even absolute discriminants imply the discriminant-maximality
conjecture. The proof works directly with the pinned number field definitions.

The ramification and integral-coordinate lemmas for the prime two are adapted
from the merged reduction reductions/OeisA38552.mod_24_of_isA038552.R1.lean
at commit 8dd61ff2f9db594fab2f88716f637824ea06d46d in lefttosolve2/open-math-agents.
-/

open NumberField Polynomial OeisA38552

namespace QuadraticRadicands

private lemma quad_irreducible {k : ℕ} (hk : 0 < k) : Irreducible ((X ^ 2 + C (k : ℚ))) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · change (X ^ 2 + C (k : ℚ)).natDegree ∈ _
    rw [Polynomial.natDegree_X_pow_add_C]
    decide
  · intro r hr
    have hp : 0 < (k : ℚ) := by exact_mod_cast hk
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hr
    nlinarith [sq_nonneg r]

private lemma quad_rank (k : ℕ) :
    Module.finrank ℚ (AdjoinRoot ((X ^ 2 + C (k : ℚ)))) = 2 := by
  rw [(AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add_C (k : ℚ)
    (by norm_num : 2 ≠ 0))).finrank]
  exact Polynomial.natDegree_X_pow_add_C

/-- Removing a positive square factor preserves every class number. -/
theorem hasClassNumber_square_mul {s k n : ℕ} (hs : 0 < s) (hk : 0 < k) :
    HasClassNumber (s ^ 2 * k) n ↔ HasClassNumber k n := by
  let quadPoly (m : ℕ) : ℚ[X] := X ^ 2 + C (m : ℚ)
  have h₁ := quad_irreducible (Nat.mul_pos (pow_pos hs 2) hk)
  have h₂ := quad_irreducible hk
  let : Fact (Irreducible (quadPoly (s ^ 2 * k))) := ⟨h₁⟩
  let : Fact (Irreducible (quadPoly k)) := ⟨h₂⟩
  let K := AdjoinRoot (quadPoly k)
  let root : K := AdjoinRoot.root (quadPoly k)
  have hroot : root ^ 2 + (k : K) = 0 := by
    have h := AdjoinRoot.eval₂_root (quadPoly k)
    change eval₂ (AdjoinRoot.of (quadPoly k)) (AdjoinRoot.root (quadPoly k)) (X ^ 2 + C (k : ℚ)) = 0 at h
    rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_natCast] at h
    exact h
  let f : AdjoinRoot (quadPoly (s ^ 2 * k)) →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) ((s : K) * root) (by
      change eval₂ _ _ (X ^ 2 + C ((s ^ 2 * k : ℕ) : ℚ)) = 0
      rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_natCast, Nat.cast_mul, Nat.cast_pow, mul_pow]
      linear_combination (s : K)^2 * hroot)
  have e := AlgEquiv.ofBijective f ⟨f.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) ((quad_rank _).trans (quad_rank _).symm)).mp f.injective⟩
  have heq : classNumber (AdjoinRoot (quadPoly (s ^ 2 * k))) = classNumber K :=
    Fintype.card_congr (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv)).toEquiv
  constructor
  · rintro ⟨_,h⟩
    exact ⟨h₂, heq.symm.trans h⟩
  · rintro ⟨_,h⟩
    exact ⟨h₁, heq.trans h⟩

lemma neg_discriminant_class_iff {k n : ℕ} (hk : 0 < k) :
    classNumberOfDiscriminant (-(k : ℤ)) = n ↔ HasClassNumber k n := by
  have hi := quad_irreducible hk
  let classOf (f : ℚ[X]) : ℕ :=
    haveI := Classical.dec (Irreducible f)
    if h : Irreducible f then
      haveI := Fact.mk h
      classNumber (AdjoinRoot f)
    else 0
  have hp : X ^ 2 - C ((-(k : ℤ) : ℤ) : ℚ) = (X ^ 2 + C (k : ℚ)) := by simp
  change classOf (X ^ 2 - C ((-(k : ℤ) : ℤ) : ℚ)) = n ↔ _
  rw [hp]
  dsimp only [classOf]
  rw [dif_pos hi]
  exact ⟨fun h ↦ ⟨hi,h⟩, fun ⟨_,h⟩ ↦ h⟩

theorem field_discriminant_mem {k n : ℕ} (hk : Squarefree k) (hc : HasClassNumber k n) :
    k ≤ ((if k % 4 = 3 then k else 4 * k) : ℕ) ∧ IsFundamentalDiscr (-(((if k % 4 = 3 then k else 4 * k) : ℕ) : ℤ)) ∧
      classNumberOfDiscriminant (-(((if k % 4 = 3 then k else 4 * k) : ℕ) : ℤ)) = n := by
  have hpos := Nat.pos_of_ne_zero hk.ne_zero
  have hsf : Squarefree (-(k : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hk)
  have hfund := isFundamentalDiscr_quadFundDisc hsf (by omega)
  have hmod : (-(k : ℤ)) % 4 = 1 ↔ k % 4 = 3 := by omega
  by_cases h : k % 4 = 3
  · rw [if_pos h]
    exact ⟨le_rfl, by simpa [quadFundDisc, hmod.mpr h] using hfund,
      (neg_discriminant_class_iff hpos).mpr hc⟩
  · rw [if_neg h]
    have hs := (hasClassNumber_square_mul (n := n) (s := 2) (by decide) hpos).mpr hc
    refine ⟨by omega, ?_, (neg_discriminant_class_iff (by omega)).mpr (by simpa using hs)⟩
    simpa [quadFundDisc, mt hmod.mp h, Nat.cast_mul] using hfund

/-- Every negative fundamental discriminant of a class in the catalogue comes from a
squarefree radicand of that same class number. -/
theorem radicand_of_discriminant {d n : ℕ} (hf : IsFundamentalDiscr (-(d : ℤ)))
    (hc : classNumberOfDiscriminant (-(d : ℤ)) = n) :
    ∃ k : ℕ, Squarefree k ∧ HasClassNumber k n ∧ ((if k % 4 = 3 then k else 4 * k) : ℕ) = d := by
  rcases isFundamentalDiscr_iff.mp hf with ⟨m,he,hm,hs⟩ | ⟨_,hm,hs⟩
  · let k := d / 4
    have hd : 4 * k = d := by dsimp [k]; omega
    have he' : m = -(k : ℤ) := by dsimp [k]; omega
    subst m
    have hk : Squarefree k := by simpa using Int.squarefree_natAbs.mpr hs
    have hpos := Nat.pos_of_ne_zero hk.ne_zero
    have hmod : k % 4 ≠ 3 := by omega
    have hfield := (neg_discriminant_class_iff (k := d) (by omega)).mp hc
    have hscaled : HasClassNumber (2 ^ 2 * k) n := by
      simpa only [show (2 : ℕ) ^ 2 = 4 by decide, hd] using hfield
    exact ⟨k,hk,(hasClassNumber_square_mul (by decide) hpos).mp hscaled, by simp [hmod,hd]⟩
  · have hs' : Squarefree d := by simpa using Int.squarefree_natAbs.mpr hs
    have hmod : d % 4 = 3 := by omega
    exact ⟨d,hs',(neg_discriminant_class_iff (Nat.pos_of_ne_zero hs'.ne_zero)).mp hc,
      by simp [hmod]⟩

/-- For a maximal radicand, the discriminant-maximality conjecture is equivalent
to the residue condition modulo four and a fourfold bound on competing radicands. -/
theorem discriminant_maximal_iff {n k : ℕ} (hk : IsA038552 n k) :
    IsLargestNegFundDiscrForClassNumber (n := n) k ↔ k % 4 = 3 ∧
      ∀ m : ℕ, Squarefree m → HasClassNumber m n → m % 4 ≠ 3 → 4 * m ≤ k := by
  obtain ⟨hkbound,hkf,hkc⟩ := field_discriminant_mem hk.1.1 hk.1.2
  constructor
  · intro h
    have hself : ((if k % 4 = 3 then k else 4 * k) : ℕ) ≤ k := h.2 ⟨hkf,hkc⟩
    have hmod : k % 4 = 3 := by
      by_contra hne
      rw [if_neg hne] at hself
      have := hk.1.1.ne_zero
      omega
    refine ⟨hmod, ?_⟩
    intro m hsm hcn hm
    obtain ⟨_,hf,hc⟩ := field_discriminant_mem hsm hcn
    have hl : ((if m % 4 = 3 then m else 4 * m) : ℕ) ≤ k := h.2 ⟨hf,hc⟩
    simpa [hm] using hl
  · rintro ⟨hmod,hfour⟩
    rw [if_pos hmod] at hkf hkc
    refine ⟨⟨hkf,hkc⟩, ?_⟩
    rintro d ⟨hf,hc⟩
    obtain ⟨m,hsm,hcn,rfl⟩ := radicand_of_discriminant hf hc
    by_cases hm : m % 4 = 3
    · rw [if_pos hm]
      exact le_of_not_gt (fun hlt ↦ (not_le_of_gt hlt) (hk.2 ⟨hsm,hcn⟩ hlt.le))
    · simpa [hm] using hfour m hsm hcn hm

end QuadraticRadicands

open NumberField Polynomial OeisA38552
open scoped nonZeroDivisors

namespace RamifiedTwo

private theorem integral_coordinate {k : ℕ} (hk : Squarefree k) {u : ℚ} {z : ℤ}
    (h : k * (u * u) = (z : ℚ)) : ∃ t : ℤ, (t : ℚ) = u := by
  have hk0 : k ≠ 0 := hk.ne_zero
  have hdiv : Rat.divInt z (k : ℤ) = u * u := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff (by exact_mod_cast hk0)]
    linarith only [h]
  have hd := Rat.den_dvd z (k : ℤ)
  rw [hdiv, Rat.mul_self_den] at hd
  have hunit := hk u.den (Int.natCast_dvd_natCast.mp hd)
  exact ⟨u.num, (Rat.den_eq_one_iff _).mp (Nat.isUnit_iff.mp hunit)⟩

private theorem even_integral_coordinates {k : ℕ} (hs : Squarefree k) (hk : k % 4 ≠ 3)
    (liftSq : ∀ {u : ℚ} {w : ℤ}, k * (u * u) = (w : ℚ) → ∃ v : ℤ, (v : ℚ) = u)
    (z : QuadraticAlgebra ℚ (-(k : ℚ)) 0) (hz : IsIntegral ℤ z) :
    ∃ a b : ℤ, (a : ℚ) = z.re ∧ (b : ℚ) = z.im := by
  let B := QuadraticAlgebra ℚ (-(k : ℚ)) 0
  have hstar : IsIntegral ℤ (star z) := hz.map (starRingEnd B).toIntAlgHom
  have intVal {q : ℚ} (hq : IsIntegral ℤ (algebraMap ℚ B q)) : ∃ t : ℤ, (t : ℚ) = q :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ B)).mp hq)
  obtain ⟨t, ht⟩ := intVal (QuadraticAlgebra.algebraMap_trace_eq_add_star z ▸ hz.add hstar)
  obtain ⟨m, hm⟩ := intVal (QuadraticAlgebra.algebraMap_norm_eq_mul_star z ▸ hz.mul hstar)
  simp only [QuadraticAlgebra.trace_def, zero_mul, add_zero] at ht
  rw [QuadraticAlgebra.norm_def] at hm
  obtain ⟨v, hv⟩ := liftSq (u := 2 * z.im) (w := 4*m - t^2) (by
    push_cast
    rw [hm, ht]
    ring)
  have hd : t ^ 2 + (k : ℤ) * v ^ 2 = 4 * m := by
    have h : (t : ℚ)^2 + (k : ℚ)*(v : ℚ)^2 = 4*(m : ℚ) := by
      rw [ht, hm, hv]
      ring
    exact_mod_cast h
  have hnot4 : ¬4 ∣ k := by
    intro h
    have := hs 2 h
    norm_num at this
  have sqMod (v : ℤ) : v ^ 2 % 4 = v % 2 := by
    obtain ⟨j, hj⟩ | h := Int.even_or_odd v
    · subst v
      rw [show (j+j)^2 = 4*j^2 by ring, Int.mul_emod_right, show j+j=2*j by ring,
        Int.mul_emod_right]
    · rw [Int.sq_mod_four_eq_one_of_odd h, Int.odd_iff.mp h]
  have hres : ((t % 2) + ((k : ℤ) % 4) * (v % 2)) % 4 = 0 := by
    calc
      _ = (t ^ 2 + (k : ℤ)*v^2) % 4 := by
        rw [Int.add_emod (t^2), Int.mul_emod (k : ℤ), ← sqMod v, ← sqMod t]
        omega
      _ = 0 := by rw [hd, Int.mul_emod_right]
  have hv2 : v % 2 = 0 := by
    have hk0 : k % 4 ≠ 0 := fun h => hnot4 (Nat.dvd_of_mod_eq_zero h)
    have htCases := Int.emod_two_eq_zero_or_one t
    have hvCases := Int.emod_two_eq_zero_or_one v
    have hkCases : (k : ℤ) % 4 = 1 ∨ (k : ℤ) % 4 = 2 := by omega
    rcases hkCases with h | h <;> rw [h] at hres <;> omega
  have ht2 : t % 2 = 0 := by rw [hv2, mul_zero, add_zero] at hres; omega
  obtain ⟨a, ha⟩ := (Int.dvd_iff_emod_eq_zero.mpr ht2 : (2 : ℤ) ∣ t)
  obtain ⟨b, hb⟩ := (Int.dvd_iff_emod_eq_zero.mpr hv2 : (2 : ℤ) ∣ v)
  have haQ : (t : ℚ) = 2 * (a : ℚ) := by exact_mod_cast ha
  have hbQ : (v : ℚ) = 2 * (b : ℚ) := by exact_mod_cast hb
  exact ⟨a,b, by linarith, by linarith⟩

private theorem integral_order_model {k : ℕ} {a b : ℤ} {aq bq : ℚ}
    (ha : (a : ℚ) = aq) (hb : (b : ℚ) = bq)
    [Fact (Irreducible (X ^ 2 + C (k : ℚ)))]
    [Fact (∀ r : ℚ, r ^ 2 ≠ aq + bq * r)]
    (root : QuadraticAlgebra ℚ aq bq)
    (heval : (X ^ 2 + C (k : ℚ)).eval₂ (algebraMap ℚ _) root = 0)
    (coords : ∀ z : QuadraticAlgebra ℚ aq bq, IsIntegral ℤ z →
      ∃ x y : ℤ, (x : ℚ) = z.re ∧ (y : ℚ) = z.im) :
    Nonempty (𝓞 (AdjoinRoot (X ^ 2 + C (k : ℚ))) ≃ₐ[ℤ] QuadraticAlgebra ℤ a b) := by
  let A := QuadraticAlgebra ℤ a b
  let B := QuadraticAlgebra ℚ aq bq
  let F := AdjoinRoot (X ^ 2 + C (k : ℚ))
  let f : F →ₐ[ℚ] B := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ B) root heval
  have dim : Module.finrank ℚ F = Module.finrank ℚ B := by
    have hf : X ^ 2 + C (k : ℚ) ≠ 0 := (Fact.out : Irreducible _).ne_zero
    exact ((AdjoinRoot.powerBasis hf).finrank.trans (AdjoinRoot.powerBasis_dim hf)).trans
      (natDegree_X_pow_add_C.trans (QuadraticAlgebra.finrank_eq_two _ _).symm)
  let e := AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).mp f.injective⟩
  let castCoeffs : A →+* B :=
    { toFun := fun w => ⟨(w.re : ℚ), (w.im : ℚ)⟩
      map_zero' := by apply QuadraticAlgebra.ext <;> exact Int.cast_zero
      map_one' := QuadraticAlgebra.ext Int.cast_one Int.cast_zero
      map_add' := by intro u v; apply QuadraticAlgebra.ext <;> simp [A, B]
      map_mul' := by intro u v; apply QuadraticAlgebra.ext <;> simp [A, B, ha, hb] }
  let inc := castCoeffs.toIntAlgHom
  have inc_re (w : A) : (inc w).re = (w.re : ℚ) := rfl
  have inc_im (w : A) : (inc w).im = (w.im : ℚ) := rfl
  let j : A →ₐ[ℤ] 𝓞 B := inc.codRestrict (integralClosure ℤ B)
    (fun a => (Algebra.IsIntegral.isIntegral (R := ℤ) a).map inc)
  have jbij : Function.Bijective j := by
    constructor
    · intro x y h
      have hh : inc x = inc y := congrArg Subtype.val h
      ext
      · exact_mod_cast (by simpa only [inc_re] using congrArg QuadraticAlgebra.re hh : (x.re : ℚ) = y.re)
      · exact_mod_cast (by simpa only [inc_im] using congrArg QuadraticAlgebra.im hh : (x.im : ℚ) = y.im)
    · intro z
      obtain ⟨a, b, ha, hb⟩ := coords z z.property
      refine ⟨⟨a,b⟩, Subtype.ext ?_⟩
      change inc ⟨a,b⟩ = z.val
      exact QuadraticAlgebra.ext (by simpa only [inc_re] using ha) (by simpa only [inc_im] using hb)
  exact ⟨(RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv.trans
    (AlgEquiv.ofBijective j jbij).symm⟩

private theorem even_order_model {k : ℕ} (hk : 0 < k)
    [Fact (Irreducible (X ^ 2 + C (k : ℚ)))]
    (coords : ∀ z : QuadraticAlgebra ℚ (-(k : ℚ)) 0, IsIntegral ℤ z →
      ∃ x y : ℤ, (x : ℚ) = z.re ∧ (y : ℚ) = z.im) :
    Nonempty (𝓞 (AdjoinRoot (X ^ 2 + C (k : ℚ))) ≃ₐ[ℤ] QuadraticAlgebra ℤ (-(k : ℤ)) 0) := by
  have hneg : ∀ r : ℚ, r^2 ≠ -(k : ℚ) + 0*r := by
    intro r hr
    simp only [zero_mul, add_zero] at hr
    have : (0 : ℚ) < k := by exact_mod_cast hk
    nlinarith [sq_nonneg r]
  let _ := Fact.mk hneg
  apply integral_order_model (k := k) (aq := -(k : ℚ)) (bq := 0) (by norm_cast) Int.cast_zero (root := ⟨0,1⟩)
  · rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, pow_two]
    apply QuadraticAlgebra.ext
    · change 0 * 0 + -(k : ℚ) * 1 * 1 + k = 0
      ring
    · change (0 : ℚ)*1 + 1*0 + ((0 : ℤ) : ℚ)*1*1 + 0 = 0
      norm_num
  · exact coords

private theorem ramified_bound {K : Type*} [Field K] [NumberField K]
    {d p n : ℕ} {a b : ℤ} (hp : p.Prime) (hd : (d : ℤ) = -(b^2 + 4*a))
    (r : ZMod p) (ha : (a : ZMod p) = -r^2) (hb : (b : ZMod p) = 2*r)
    (hn : classNumber K = n) (hodd : Odd n)
    (e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ a b) : d ≤ 4*p := by
  classical
  let f : 𝓞 K →+* ZMod p := (QuadraticAlgebra.lift (a := a) (b := b)
    ⟨r, by simp only [zsmul_eq_mul, mul_one, ha, hb]; ring⟩).toRingHom.comp e.toRingEquiv.toRingHom
  have fv (z : 𝓞 K) : f z = ((e z).re : ZMod p) + ((e z).im : ZMod p) * r := by
    change (e z).re • (1 : ZMod p) + (e z).im • r = _
    simp [zsmul_eq_mul]
  let I := RingHom.ker f
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(t : 𝓞 K), map_intCast f t⟩
  have normI : I.absNorm = p := (Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective surj).toEquiv).trans (Nat.card_zmod p)
  let P := Ideal.span {(p : 𝓞 K)}
  have det (w : QuadraticAlgebra ℤ a b) : Algebra.norm ℤ w = w.norm :=
    QuadraticAlgebra.det_toLinearMap_eq_norm _
  have normP : P.absNorm = p^2 := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.norm_eq_of_algEquiv e, map_natCast, det,
      QuadraticAlgebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast]
  have sq_le : I ^ 2 ≤ P := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun z hz w hw => Ideal.mem_span_singleton.mpr ?_
    change f z = 0 at hz
    change f w = 0 at hw
    rw [fv, add_eq_zero_iff_eq_neg] at hz hw
    have hdiv : (algebraMap ℤ _ (p : ℤ)) ∣ (e (z * w)) := by
      rw [QuadraticAlgebra.algebraMap_dvd_iff, map_mul]
      constructor
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        simp only [QuadraticAlgebra.re_mul, Int.cast_add, Int.cast_mul, hz, hw, ha]
        ring
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        simp only [QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul, hz, hw, hb]
        ring
    obtain ⟨v, hv⟩ := hdiv
    refine ⟨e.symm v, e.injective ?_⟩
    rw [map_mul e (p : 𝓞 K), map_natCast, e.apply_symm_apply]
    exact hv
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr sq_le
  have eqP : I ^ 2 = P := by
    have hj := congrArg Ideal.absNorm hJ
    rw [map_pow, normI, map_mul, normP] at hj
    have hj1 : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      (by simpa using hj.symm : p^2 * J.absNorm = p^2 * 1)
    simpa [Ideal.absNorm_eq_one_iff.mp hj1] using hJ
  have prin2 : (I ^ 2).IsPrincipal := eqP ▸ inferInstanceAs P.IsPrincipal
  have cp : Nat.Coprime 2 (Fintype.card (ClassGroup (𝓞 K))) := by
    change Nat.Coprime 2 (classNumber K)
    rw [hn, Nat.prime_two.coprime_iff_not_dvd]
    exact (Nat.not_even_iff_odd.mpr hodd) ∘ even_iff_two_dvd.mpr
  have prin := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime cp prin2
  obtain ⟨z, hz⟩ := prin.principal
  change I = Ideal.span {z} at hz
  have hN : (e z).norm.natAbs = p := by
    rw [← det, Algebra.norm_eq_of_algEquiv e, ← Ideal.absNorm_span_singleton, ← hz, normI]
  rw [QuadraticAlgebra.norm_def] at hN
  have hy : (e z).im ≠ 0 := by
    intro h
    apply (Nat.prime_iff.mp hp).not_isSquare
    exact ⟨(e z).re.natAbs, by simpa [h, Int.natAbs_mul] using hN.symm⟩
  have hsq : 1 ≤ (e z).im ^ 2 := by have := sq_pos_of_ne_zero hy; omega
  have hab := congrArg (fun j : ℕ => (j : ℤ)) hN
  rw [Int.natCast_natAbs] at hab
  have hle := le_abs_self ((e z).re * (e z).re + b * (e z).re * (e z).im -
      a * (e z).im * (e z).im)
  have hident : (2 * (e z).re + b * (e z).im)^2 + (d : ℤ)*(e z).im^2 =
      4 * ((e z).re * (e z).re + b * (e z).re * (e z).im - a * (e z).im * (e z).im) := by
    linear_combination (e z).im ^ 2 * hd
  have hbound : (d : ℤ) ≤ 4*(p : ℤ) := calc
    (d : ℤ) ≤ d*(e z).im^2 := le_mul_of_one_le_right (by positivity) hsq
    _ ≤ (2 * (e z).re + b*(e z).im)^2 + d*(e z).im^2 :=
      le_add_of_nonneg_left (sq_nonneg _)
    _ = _ := hident
    _ ≤ 4*(p : ℤ) := mul_le_mul_of_nonneg_left (hle.trans_eq hab) (by decide)
  exact_mod_cast hbound

theorem small_of_odd_class {k n : ℕ} (hs : Squarefree k) (hclass : HasClassNumber k n)
    (hk : k % 4 ≠ 3) (ho : Odd n) : k ≤ 2 := by
  obtain ⟨hirr, hnum⟩ := hclass
  let _ := Fact.mk hirr
  obtain ⟨e⟩ := even_order_model (Nat.pos_of_ne_zero hs.ne_zero)
    (even_integral_coordinates hs hk (integral_coordinate hs))
  let r := (k : ZMod 2)
  have ha : ((-(k : ℤ) : ℤ) : ZMod 2) = -r^2 := by
    push_cast
    have sq (u : ZMod 2) : u ^ 2 = u := by revert u; decide
    rw [sq]
  have hb : ((0 : ℤ) : ZMod 2) = 2*r := by simp [show (2 : ZMod 2) = 0 by decide]
  have small := ramified_bound (a := -(k : ℤ)) (b := 0) (d := 4*k) Nat.prime_two
    (by push_cast; ring) r ha hb hnum ho e
  omega

end RamifiedTwo

open NumberField OeisA38552 QuadraticRadicands

namespace OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1

/-- A maximal radicand is an odd fundamental discriminant in absolute value;
for odd class numbers the two tiny ramified fields cannot be maximal. -/
def H1 : Prop :=
  ∀ {n k : ℕ}, IsA038552 n k → k % 4 = 3 ∧ (Odd n → 8 ≤ k)

/-- The separate catalogue conjecture comparing the largest odd and even
absolute fundamental discriminants for even class numbers. -/
def H2 : Prop :=
  ∀ {n dOdd dEven : ℕ}, Even n →
    IsGreatest {d : ℕ | Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n} dOdd →
    IsGreatest {d : ℕ | Even d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n} dEven → dEven < dOdd

theorem second_iff_even_odd_conjecture :
    H2 ↔ (type_of% @OeisA38552.largestEven_lt_largestOdd_negFundDisc) := Iff.rfl

theorem first_of_mod24 (h : type_of% @OeisA38552.mod_24_of_isA038552) : H1 := by
  intro n k hk
  have hres := h hk
  exact ⟨by omega, fun _ ↦ by omega⟩

private theorem le_max_radicand {n k m : ℕ} (hk : IsA038552 n k)
    (hm : Squarefree m) (hc : HasClassNumber m n) : m ≤ k :=
  le_of_not_gt (fun hlt ↦ (not_le_of_gt hlt) (hk.2 ⟨hm,hc⟩ hlt.le))

private theorem upper_discriminant {n k d : ℕ} (hk : IsA038552 n k)
    (hf : IsFundamentalDiscr (-(d : ℤ))) (hc : classNumberOfDiscriminant (-(d : ℤ)) = n) :
    d ≤ 4 * k := by
  obtain ⟨m,hm,hcn,hEq⟩ := radicand_of_discriminant hf hc
  have hle := le_max_radicand hk hm hcn
  by_cases h : m % 4 = 3 <;> simp [h] at hEq <;> omega

private theorem odd_greatest {n k : ℕ} (hk : IsA038552 n k) (hmod : k % 4 = 3) :
    IsGreatest {d : ℕ | Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
      classNumberOfDiscriminant (-(d : ℤ)) = n} k := by
  obtain ⟨_,hf,hc⟩ := field_discriminant_mem hk.1.1 hk.1.2
  rw [if_pos hmod] at hf hc
  refine ⟨⟨⟨k / 2,by omega⟩,hf,hc⟩, ?_⟩
  rintro d ⟨ho,hfd,hcd⟩
  obtain ⟨m,hsm,hcm,heq⟩ := radicand_of_discriminant hfd hcd
  have hle := le_max_radicand hk hsm hcm
  by_cases h : m % 4 = 3
  · rw [if_pos h] at heq
    omega
  · rw [if_neg h] at heq
    obtain ⟨t,ht⟩ := ho
    omega

theorem main : H1 → H2 → type_of% @OeisA38552.isA038552_eq_largestNegFundDisc := by
  classical
  intro h₁ h₂ n k hk
  obtain ⟨hm,hsz⟩ := h₁ hk
  apply (discriminant_maximal_iff hk).2
  refine ⟨hm, ?_⟩
  intro m hs hc he
  by_cases hn : Even n
  · let E : Set ℕ := {d | Even d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧
        classNumberOfDiscriminant (-(d : ℤ)) = n}
    let F := (Finset.range (4*k+1)).filter (fun d ↦ d ∈ E)
    have memF {d : ℕ} (hd : d ∈ E) : d ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have hb := upper_discriminant hk hd.2.1 hd.2.2
        omega),hd⟩
    obtain ⟨_,hf,hd⟩ := field_discriminant_mem hs hc
    rw [if_neg he] at hf hd
    have hx : 4 * m ∈ E := ⟨⟨2*m,by omega⟩,hf,hd⟩
    have hF : F.Nonempty := ⟨4*m, memF hx⟩
    have hgreat : IsGreatest E (F.max' hF) :=
      ⟨(Finset.mem_filter.mp (F.max'_mem hF)).2, fun d hd ↦ Finset.le_max' F d (memF hd)⟩
    exact (hgreat.2 hx).trans (h₂ hn (odd_greatest hk hm) hgreat).le
  · have hodd := Nat.not_even_iff_odd.mp hn
    have hsmall := RamifiedTwo.small_of_odd_class hs hc he hodd
    have h₈ := hsz hodd
    omega

end OMA.R_OeisA38552_isA038552_eq_largestNegFundDisc_R1
