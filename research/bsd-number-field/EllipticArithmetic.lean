import Mathlib

/-!
# Multiplicativity of the arithmetic L-function of an elliptic curve

Each local Euler factor is supported on powers of a single rational prime. We use the
finite-field cardinality theorem before taking Mathlib's formal Euler product.
-/

namespace EllipticArithmetic

/-- A normalized power series at the cardinality of a residue field defines a multiplicative
arithmetic function. Mathlib sets the natural cardinality of an infinite field to zero. -/
theorem residueFactor_multiplicative (F : Type*) [Field F] (f : PowerSeries ℤ)
    (h : f.constantCoeff = 1) :
    (ArithmeticFunction.ofPowerSeries (Nat.card F) f).IsMultiplicative := by
  classical
  rcases finite_or_infinite F with hF | hF
  · let _ := hF
    let _ := Fintype.ofFinite F
    apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ _ _ h
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card F
  · let _ := hF
    have hone : ArithmeticFunction.ofPowerSeries (Nat.card F) f = 1 := by
      simp [ArithmeticFunction.ofPowerSeries, h, Nat.card_eq_zero_of_infinite]
    rw [hone]
    exact ArithmeticFunction.isMultiplicative_one

/-- Local Euler factors are multiplicative in every reduction type. -/
theorem localEulerFactor_multiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  apply residueFactor_multiplicative (IsLocalRing.ResidueField R)
  simp [WeierstrassCurve.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]

/-- The integral Dirichlet coefficients of every Weierstrass curve over a number field
are multiplicative at coprime indices. -/
theorem lfunction_multiplicative {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction.IsMultiplicative := by
  unfold WeierstrassCurve.LFunction
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro p
  apply localEulerFactor_multiplicative

theorem coprime_coefficients {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K)
    {m n : ℕ} (h : m.Coprime n) : W.LFunction (m*n) = W.LFunction m * W.LFunction n :=
  (lfunction_multiplicative W).map_mul_of_coprime h

end EllipticArithmetic

#print axioms EllipticArithmetic.residueFactor_multiplicative
#print axioms EllipticArithmetic.localEulerFactor_multiplicative
#print axioms EllipticArithmetic.lfunction_multiplicative
#print axioms EllipticArithmetic.coprime_coefficients

/-!
# Coefficient bounds for reciprocal quadratic Euler factors

We factor the local quadratic denominator over the complex numbers. Its inverse is the
product of two geometric series, whose degree-`k` coefficient has exactly `k + 1` terms.
-/

namespace EllipticEulerBound

open scoped BigOperators ComplexConjugate

private noncomputable def geometric (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale a (PowerSeries.mk 1)

private theorem coeff_geometric (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (geometric a) = a ^ k := by
  simp [geometric, PowerSeries.coeff_rescale]

private theorem geometric_denominator (a : ℂ) :
    geometric a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  simpa [geometric] using h

/-- Both inverse roots may reach the bounding radius, including a double root. -/
theorem quadratic_coeff_bound (u v : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (F : PowerSeries ℂ)
    (hF : F * ((1 - PowerSeries.C u * PowerSeries.X) *
      (1 - PowerSeries.C v * PowerSeries.X)) = 1) (k : ℕ) :
    ‖PowerSeries.coeff k F‖ ≤ (k + 1 : ℝ) * r ^ k := by
  have inverse : ((1 - PowerSeries.C u * PowerSeries.X) *
        (1 - PowerSeries.C v * PowerSeries.X)) * (geometric u * geometric v) = 1 := by
    calc _ = (geometric u * (1 - PowerSeries.C u * PowerSeries.X)) *
             (geometric v * (1 - PowerSeries.C v * PowerSeries.X)) := by ring
         _ = _ := by rw [geometric_denominator, geometric_denominator, one_mul]
  have repr : F = geometric u * geometric v := by
    calc F = F * (((1 - PowerSeries.C u * PowerSeries.X) *
        (1 - PowerSeries.C v * PowerSeries.X)) * (geometric u * geometric v)) := by simp [inverse]
         _ = geometric u * geometric v := by rw [←mul_assoc, hF, one_mul]
  rw [repr, PowerSeries.coeff_mul]
  calc
    _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        ‖PowerSeries.coeff p.1 (geometric u) * PowerSeries.coeff p.2 (geometric v)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal k, r ^ k := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' : p.1 + p.2 = k := by simpa using hp
      rw [coeff_geometric, coeff_geometric, norm_mul, norm_pow, norm_pow, ← hp', pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _)
        (pow_le_pow_left₀ (norm_nonneg _) hv _) (by positivity) (by positivity)
    _ = _ := by simp

/-- Hasse's trace inequality puts both reciprocal roots exactly on the circle of radius
`√q`. The conclusion includes the repeated-root boundary. -/
theorem roots_of_trace_bound (a q : ℝ) (ha : a ^ 2 ≤ 4*q) :
    ∃ u v : ℂ, u + v = (a : ℂ) ∧ u * v = (q : ℂ) ∧
      ‖u‖ = Real.sqrt q ∧ ‖v‖ = Real.sqrt q := by
  let u : ℂ := ⟨a / 2, Real.sqrt (4*q - a^2) / 2⟩
  have hs := Real.sq_sqrt (sub_nonneg.mpr ha)
  have hn : Complex.normSq u = q := by
    rw [Complex.normSq_apply]
    dsimp [u]
    nlinarith
  refine ⟨u, conj u, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [u]
  · rw [Complex.mul_conj, hn]
  · rw [Complex.norm_def, hn]
  · rw [Complex.norm_conj, Complex.norm_def, hn]

private noncomputable def complexPolynomial (P : Polynomial ℤ) : PowerSeries ℂ :=
  PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ)

private theorem reciprocal_polynomial_bound (P : Polynomial ℤ) (hP : P.coeff 0 = 1)
    (u v : ℂ) {r : ℝ} (hr : 0 ≤ r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (hf : complexPolynomial P = (1 - PowerSeries.C u * PowerSeries.X) *
      (1 - PowerSeries.C v * PowerSeries.X)) (k : ℕ) :
    ‖((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ)‖ ≤
      (k + 1 : ℝ) * r ^ k := by
  have h0 : PowerSeries.constantCoeff (P : PowerSeries ℤ) = ↑(1 : ℤˣ) := by
    simpa [Polynomial.constantCoeff_coe] using hP
  have hi := congrArg (PowerSeries.map (Int.castRingHom ℂ))
    (PowerSeries.invOfUnit_mul (P : PowerSeries ℤ) 1 h0)
  simp only [map_mul, map_one] at hi
  change _ * complexPolynomial P = 1 at hi
  rw [hf] at hi
  simpa only [PowerSeries.coeff_map, Int.coe_castRingHom] using
    quadratic_coeff_bound u v hr hu hv _ hi k

/-- At good reduction the Hasse trace inequality alone implies every reciprocal coefficient
bound. -/
theorem good_coeff_bound (a : ℤ) (q : ℕ) (ha : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ)) (k : ℕ) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X +
      Polynomial.C (q : ℤ) * Polynomial.X ^ 2
    ‖((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ)‖ ≤
      (k + 1 : ℝ) * (Real.sqrt q) ^ k := by
  dsimp only
  obtain ⟨u,v,hs,hp,hu,hv⟩ := roots_of_trace_bound (a : ℝ) (q : ℝ) ha
  push_cast at hs hp
  apply reciprocal_polynomial_bound _ _ u v (Real.sqrt_nonneg _) hu.le hv.le _ k
  · simp
  · simp only [complexPolynomial, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_one,
      map_add, map_sub, map_mul, map_one, map_pow, PowerSeries.map_X, PowerSeries.map_C,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [← hs, ← hp, map_add, map_mul]
    ring

/-- At split, nonsplit or additive reduction the denominator is linear or constant. -/
theorem bad_coeff_bound (a : ℤ) (ha : |a| ≤ 1) (q : ℕ) (hq : 1 ≤ q) (k : ℕ) :
    let P : Polynomial ℤ := 1 - Polynomial.C a * Polynomial.X
    ‖((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ)‖ ≤
      (k + 1 : ℝ) * (Real.sqrt q) ^ k := by
  dsimp only
  have hr : 1 ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hu : ‖(a : ℂ)‖ ≤ Real.sqrt q := by
    have hi : |(a : ℝ)| ≤ 1 := by exact_mod_cast ha
    simpa using hi.trans hr
  apply reciprocal_polynomial_bound _ _ (a : ℂ) 0 (Real.sqrt_nonneg _) hu (by simp) _ k
  · simp
  · simp only [complexPolynomial, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_one, map_sub, map_mul, map_one, PowerSeries.map_X,
      PowerSeries.map_C, Int.coe_castRingHom]
    simp

/-- For Mathlib's actual local power series all coefficient bounds follow from the Hasse
point-count inequality in the good reduction case. The other three reduction types are
handled unconditionally when the residue field has positive natural cardinality. -/
theorem localPowerSeries_coeff_bound (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : 1 ≤ Nat.card (IsLocalRing.ResidueField R))
    (htrace : (W.minimal R).HasGoodReduction R →
      let q := Nat.card (IsLocalRing.ResidueField R)
      let a : ℤ := (q : ℤ) + 1 - (Nat.card (((W.minimal R).reduction R).toAffine.Point) : ℤ)
      (a : ℝ) ^ 2 ≤ 4 * (q : ℝ)) (k : ℕ) :
    ‖((PowerSeries.coeff k (W.localPowerSeries R) : ℤ) : ℂ)‖ ≤
      (k + 1 : ℝ) * (Real.sqrt (Nat.card (IsLocalRing.ResidueField R))) ^ k := by
  classical
  let q := Nat.card (IsLocalRing.ResidueField R)
  let a : ℤ := (q : ℤ) + 1 - (Nat.card (((W.minimal R).reduction R).toAffine.Point) : ℤ)
  unfold WeierstrassCurve.localPowerSeries
  by_cases hg : (W.minimal R).HasGoodReduction R
  · simpa only [WeierstrassCurve.localPolynomial, if_pos hg, a, q] using
      good_coeff_bound a q (htrace hg) k
  · by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
    · simpa [WeierstrassCurve.localPolynomial, hg, hs, q] using
        bad_coeff_bound 1 (by norm_num) q hq k
    · by_cases hm : (W.minimal R).HasMultiplicativeReduction R
      · simpa [WeierstrassCurve.localPolynomial, hg, hs, hm, q] using
          bad_coeff_bound (-1) (by norm_num) q hq k
      · simpa [WeierstrassCurve.localPolynomial, hg, hs, hm, q] using
          bad_coeff_bound 0 (by norm_num) q hq k

end EllipticEulerBound

#print axioms EllipticEulerBound.quadratic_coeff_bound
#print axioms EllipticEulerBound.roots_of_trace_bound

#print axioms EllipticEulerBound.good_coeff_bound
#print axioms EllipticEulerBound.bad_coeff_bound

#print axioms EllipticEulerBound.localPowerSeries_coeff_bound
