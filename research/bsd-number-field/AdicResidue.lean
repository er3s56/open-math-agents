import Mathlib

/-!
# Residue field of a completed number field

Reduction from the global integer ring induces an isomorphism onto the residue field
of the local integers. Density gives an integral representative in the global fraction
field. Writing that representative as a fraction with denominator outside the prime
ideal supplies its residue in the original quotient.
-/

namespace AdicResidue

open IsDedekindDomain NumberField IsLocalRing Filter Topology
open scoped WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

private theorem close_fraction (y : v.adicCompletion K) :
    ∃ x : K, Valued.v (algebraMap K (v.adicCompletion K) x - y) < 1 := by
  let U := {z : v.adicCompletion K | Valued.v (z-y) < 1}
  have hU : U ∈ 𝓝 y := by
    rw [Valued.mem_nhds]
    refine ⟨1, ?_⟩
    intro z hz
    change Valued.v.restrict (z-y) < 1 at hz
    change Valued.v (z-y) < 1
    simpa only [Valuation.restrict_lt_iff_lt_embedding, map_one] using hz
  obtain ⟨_, hz, x, rfl⟩ := (mem_closure_iff_nhds.mp (v.denseRange_algebraMap K y)) U hU
  exact ⟨x,hz⟩

private noncomputable def reduceInteger :
    R →+* ResidueField (v.adicCompletionIntegers K) :=
  (residue (v.adicCompletionIntegers K)).comp (algebraMap R (v.adicCompletionIntegers K))

private theorem maximalIdeal_iff (x : v.adicCompletionIntegers K) :
    x ∈ maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v x.1 < 1 := by
  exact Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v

private theorem reduceInteger_zero (a : R) :
    reduceInteger K v a = 0 ↔ a ∈ v.asIdeal := by
  change residue _ (algebraMap R (v.adicCompletionIntegers K) a) = 0 ↔ _
  rw [residue_eq_zero_iff, maximalIdeal_iff K v]
  change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a)) < 1 ↔ _
  rw [show Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K a)) =
    v.valuation K (algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _]
  exact v.valuation_lt_one_iff_mem a

private noncomputable def residueMap : (R ⧸ v.asIdeal) →+* ResidueField (v.adicCompletionIntegers K) :=
  Ideal.Quotient.lift _ (reduceInteger K v) (fun a ha => (reduceInteger_zero K v a).mpr ha)

/-- The canonical homomorphism from the original residue ring to the completed residue
field is surjective. -/
private theorem residueMap_surjective : Function.Surjective (residueMap K v) := by
  classical
  let _ := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  intro z
  obtain ⟨y, rfl⟩ := residue_surjective z
  obtain ⟨x, hx⟩ := close_fraction K v (y : v.adicCompletion K)
  have hy : Valued.v (y : v.adicCompletion K) ≤ 1 := y.property
  have hx' : Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1 := by
    calc
      _ = Valued.v ((algebraMap K (v.adicCompletion K) x - (y : v.adicCompletion K)) + y) := by
        rw [sub_add_cancel]
      _ ≤ _ := Valued.v.map_add _ _
      _ ≤ 1 := max_le hx.le hy
  have hvx : v.valuation K x ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' x]
    exact hx'
  let x' : v.adicCompletionIntegers K := ⟨algebraMap K (v.adicCompletion K) x, hx'⟩
  have same : residue _ x' = residue _ y := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, maximalIdeal_iff K v]
    exact hx
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer x hvx
  have hlocal : x' * algebraMap R (v.adicCompletionIntegers K) (d : R) =
        algebraMap R (v.adicCompletionIntegers K) n := by
    apply Subtype.ext
    change (algebraMap K (v.adicCompletion K) x) *
        (algebraMap K (v.adicCompletion K) (algebraMap R K (d : R))) =
        algebraMap K (v.adicCompletion K) (algebraMap R K n)
    rw [← map_mul, hnd]
  have hmul := congrArg (residue (v.adicCompletionIntegers K)) hlocal
  rw [map_mul, same] at hmul
  change residue _ y * reduceInteger K v (d : R) = reduceInteger K v n at hmul
  have hdn : reduceInteger K v (d : R) ≠ 0 :=
    fun h => d.property ((reduceInteger_zero K v d).mp h)
  refine ⟨Ideal.Quotient.mk v.asIdeal n / Ideal.Quotient.mk v.asIdeal (d : R), ?_⟩
  rw [map_div₀]
  change reduceInteger K v n / reduceInteger K v (d : R) = residue _ y
  exact (div_eq_iff hdn).mpr hmul.symm

/-- Completion at a nonzero prime of a Dedekind domain preserves its residue field. -/
noncomputable def residueEquiv : (R ⧸ v.asIdeal) ≃+* ResidueField (v.adicCompletionIntegers K) := by
  classical
  let _ := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  exact RingEquiv.ofBijective (residueMap K v) ⟨(residueMap K v).injective,
    residueMap_surjective K v⟩

/-- The cardinality used in the completed local Euler polynomial is the absolute ideal norm. -/
theorem numberField_residue_card (F : Type*) [Field F] [NumberField F]
    (p : HeightOneSpectrum (𝓞 F)) :
    Nat.card (ResidueField (p.adicCompletionIntegers F)) = p.asIdeal.absNorm := by
  exact Nat.card_congr (residueEquiv F p).symm.toEquiv

end AdicResidue

#print axioms AdicResidue.residueEquiv
#print axioms AdicResidue.numberField_residue_card
