import Mathlib

/-!
# The complex ℓ¹ transport category of a discrete group action

For a left G-action on X, morphisms x ⟶ y have absolutely summable coefficients
on group elements sending x to y. Composition is convolution. Equivariant maps
act isometrically on these morphism spaces. This is a coefficient construction
for the transport-groupoid approach to the Bost assembly map.

The convolution algebra in namespace BostGroupL1 is by NicholasWierenga,
Left to Solve notes 631920, 631942, and 631954 on wp-bost-conjecture.
The transport construction below it is independent of any assembly conjecture.
See Lück and Reich, "The Baum–Connes and the Farrell–Jones conjectures
in K- and L-theory", Conjecture 104 and the transport groupoid construction.
-/

open scoped ENNReal

namespace BostGroupL1

noncomputable abbrev GroupL1 (G : Type*) := lp (fun _ : G => ℂ) 1

variable {G : Type*}

theorem summable_norm (x : GroupL1 G) : Summable fun s => ‖x s‖ := by
  simpa using x.2.summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

theorem norm_eq_tsum (x : GroupL1 G) : ‖x‖ = ∑' s, ‖x s‖ := by
  simpa using lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) x

noncomputable def dirac (s : G) : GroupL1 G := by
  classical
  exact lp.single 1 s (1 : ℂ)

theorem dirac_at_self (s : G) : dirac s s = 1 := by
  classical
  simp [dirac]

theorem dirac_at_ne (s t : G) (h : t ≠ s) : dirac s t = 0 := by
  classical
  simp [dirac, Pi.single_eq_of_ne h]

variable [Group G]

noncomputable def leftTranslate (s : G) (x : GroupL1 G) : GroupL1 G :=
  ⟨fun t => x (s⁻¹ * t), by
    apply memℓp_gen
    simpa [Function.comp_def] using (Equiv.mulLeft s⁻¹).summable_iff.mpr (summable_norm x)⟩

theorem norm_leftTranslate (s : G) (x : GroupL1 G) : ‖leftTranslate s x‖ = ‖x‖ := by
  rw [norm_eq_tsum, norm_eq_tsum]
  exact (Equiv.mulLeft s⁻¹).tsum_eq (fun t => ‖x t‖)

theorem summable_norm_terms (x y : GroupL1 G) :
    Summable fun s => ‖x s • leftTranslate s y‖ := by
  simpa only [norm_smul, norm_leftTranslate] using (summable_norm x).mul_right ‖y‖

noncomputable def convolution (x y : GroupL1 G) : GroupL1 G :=
  ∑' s, x s • leftTranslate s y

theorem convolution_apply (x y : GroupL1 G) (t : G) :
    convolution x y t = ∑' s, x s * y (s⁻¹ * t) := by
  exact (lp.evalCLM ℂ (fun _ : G => ℂ) 1 t).map_tsum (summable_norm_terms x y).of_norm

theorem norm_convolution_le (x y : GroupL1 G) :
    ‖convolution x y‖ ≤ ‖x‖ * ‖y‖ := by
  calc
    ‖convolution x y‖ ≤ ∑' s, ‖x s • leftTranslate s y‖ :=
      norm_tsum_le_tsum_norm (summable_norm_terms x y)
    _ = (∑' s, ‖x s‖) * ‖y‖ := by
      simp only [norm_smul, norm_leftTranslate]
      exact (summable_norm x).tsum_mul_right ‖y‖
    _ = ‖x‖ * ‖y‖ := by rw [← norm_eq_tsum]

theorem summable_terms_at (x y : GroupL1 G) (t : G) :
    Summable fun s => x s * y (s⁻¹ * t) := by
  exact ((lp.evalCLM ℂ (fun _ : G => ℂ) 1 t).summable
    (summable_norm_terms x y).of_norm)

noncomputable abbrev deltaOne : GroupL1 G := dirac 1

theorem deltaOne_convolution (x : GroupL1 G) : convolution deltaOne x = x := by
  classical
  ext t
  rw [convolution_apply, tsum_eq_single (1 : G)]
  · simp [deltaOne, dirac_at_self]
  · intro s hs
    rw [deltaOne, dirac_at_ne _ _ hs, zero_mul]

theorem convolution_deltaOne (x : GroupL1 G) : convolution x deltaOne = x := by
  classical
  ext t
  rw [convolution_apply, tsum_eq_single t]
  · simp [deltaOne, dirac_at_self]
  · intro s hs
    have hs' : s⁻¹ * t ≠ 1 := fun e => hs <| by
      simpa using (congrArg (s * ·) e).symm
    rw [deltaOne, dirac_at_ne _ _ hs', mul_zero]

theorem add_convolution (x y z : GroupL1 G) :
    convolution (x + y) z = convolution x z + convolution y z := by
  ext t
  rw [convolution_apply]
  change (∑' s, (x s + y s) * z (s⁻¹ * t)) = (convolution x z) t + (convolution y z) t
  simp only [convolution_apply, add_mul]
  exact (summable_terms_at x z t).tsum_add (summable_terms_at y z t)

theorem convolution_add (x y z : GroupL1 G) :
    convolution x (y + z) = convolution x y + convolution x z := by
  ext t
  rw [convolution_apply]
  change (∑' s, x s * (y (s⁻¹ * t) + z (s⁻¹ * t))) =
    (convolution x y) t + (convolution x z) t
  simp only [convolution_apply, mul_add]
  exact (summable_terms_at x y t).tsum_add (summable_terms_at x z t)

theorem convolution_assoc (x y z : GroupL1 G) :
    convolution (convolution x y) z = convolution x (convolution y z) := by
  ext t
  let f (p : G × G) := x p.1 * y p.2 * z ((p.1 * p.2)⁻¹ * t)
  let g (p : G × G) := x p.1 * y (p.1⁻¹ * p.2) * z (p.2⁻¹ * t)
  let e : G × G ≃ G × G := Equiv.prodCongrRight fun s => Equiv.mulLeft s
  have he : g ∘ e = f := by
    funext p
    simp [f, g, e, Equiv.prodCongrRight]
  have hf : Summable f := by
    apply Summable.of_norm
    refine (((summable_norm x).mul_norm (summable_norm y)).mul_right ‖z‖).of_nonneg_of_le
      (fun p => norm_nonneg _) (fun p => ?_)
    rw [show f p = x p.1 * y p.2 * z ((p.1 * p.2)⁻¹ * t) from rfl, norm_mul]
    gcongr
    exact lp.norm_apply_le_norm one_ne_zero z _
  have hg : Summable g := e.summable_iff.mp (he.symm ▸ hf)
  have hswap : (∑' p : G × G, g (p.2, p.1)) = ∑' p, g p :=
    (Equiv.prodComm G G).tsum_eq g
  calc
    convolution (convolution x y) z t = ∑' w, ∑' s, g (s, w) := by
      simp only [convolution_apply]
      refine tsum_congr fun w => ?_
      exact (tsum_mul_right (a := z (w⁻¹ * t))).symm
    _ = ∑' p : G × G, g (p.2, p.1) := hg.prod_symm.tsum_prod.symm
    _ = ∑' p, g p := hswap
    _ = ∑' p, f p := by
      rw [← he]
      exact (e.tsum_eq g).symm
    _ = ∑' s, ∑' r, f (s, r) := hf.tsum_prod
    _ = convolution x (convolution y z) t := by
      simp only [convolution_apply]
      refine tsum_congr fun s => ?_
      simp only [f, mul_inv_rev, mul_assoc]
      exact tsum_mul_left

theorem smul_convolution (c : ℂ) (x y : GroupL1 G) :
    convolution (c • x) y = c • convolution x y := by
  ext t
  change convolution (c • x) y t = c * convolution x y t
  simp only [convolution_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

theorem convolution_smul (c : ℂ) (x y : GroupL1 G) :
    convolution x (c • y) = c • convolution x y := by
  ext t
  change convolution x (c • y) t = c * convolution x y t
  simp only [convolution_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact tsum_mul_left

noncomputable abbrev convolutionRing : Ring (GroupL1 G) where
  __ := (inferInstance : AddCommGroup (GroupL1 G))
  mul := convolution
  one := deltaOne
  mul_assoc := convolution_assoc
  one_mul := deltaOne_convolution
  mul_one := convolution_deltaOne
  left_distrib := convolution_add
  right_distrib := add_convolution
  zero_mul x := by
    ext t
    change convolution 0 x t = 0
    simp [convolution_apply]
  mul_zero x := by
    ext t
    change convolution x 0 t = 0
    simp [convolution_apply]

noncomputable scoped instance instNormedRing : NormedRing (GroupL1 G) where
  __ := convolutionRing
  __ := (inferInstance : MetricSpace (GroupL1 G))
  __ := (inferInstance : Norm (GroupL1 G))
  dist_eq := NormedAddCommGroup.dist_eq
  norm_mul_le := norm_convolution_le

noncomputable scoped instance instNormedAlgebra : NormedAlgebra ℂ (GroupL1 G) where
  __ := Algebra.ofModule (R := ℂ) (A := GroupL1 G) smul_convolution convolution_smul
  norm_smul_le := norm_smul_le

scoped instance instNormOneClass : NormOneClass (GroupL1 G) where
  norm_one := by
    classical
    change ‖deltaOne (G := G)‖ = 1
    simp [deltaOne, dirac, lp.norm_single]

theorem dirac_convolution (s r : G) :
    convolution (dirac s) (dirac r) = dirac (s * r) := by
  classical
  ext t
  rw [convolution_apply, tsum_eq_single s, dirac_at_self, one_mul]
  · by_cases ht : t = s * r
    · subst t
      simp [dirac_at_self]
    · have ht' : s⁻¹ * t ≠ r := fun h => ht <| by
        simpa using congrArg (s * ·) h
      rw [dirac_at_ne _ _ ht, dirac_at_ne _ _ ht']
  · intro w hw
    rw [dirac_at_ne _ _ hw, zero_mul]

end BostGroupL1

namespace BostTransport

open BostGroupL1 CategoryTheory
open scoped BostGroupL1

universe u v w z
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]

/-- The closed subspace of functions supported on elements transporting x to y. -/
def homSpace (G : Type u) [Group G] {X : Type v} [MulAction G X] (x y : X) :
    Submodule ℂ (GroupL1 G) where
  carrier := {a | ∀ t : G, t • x ≠ y → a t = 0}
  zero_mem' := by intro t _; rfl
  add_mem' := by
    intro f g hf hg t ht
    change f t + g t = 0
    rw [hf t ht, hg t ht, add_zero]
  smul_mem' := by
    intro c f hf t ht
    change c * f t = 0
    rw [hf t ht, mul_zero]

theorem homSpace_isClosed (x y : X) : IsClosed ((homSpace G x y : Submodule ℂ _) : Set (GroupL1 G)) := by
  change IsClosed {f : GroupL1 G | ∀ t : G, t • x ≠ y → f t = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (lp.evalCLM ℂ (fun _ : G => ℂ) 1 t).continuous continuous_const

noncomputable def diracArrow {x y : X} (t : G) (h : t • x = y) : homSpace G x y :=
  ⟨dirac t, fun s hs => dirac_at_ne t s (fun e => hs (e ▸ h))⟩

noncomputable def compose {x y z : X} (f : homSpace G x y) (g : homSpace G y z) :
    homSpace G x z := by
  refine ⟨g.val * f.val, ?_⟩
  intro t ht
  change convolution g.val f.val t = 0
  rw [convolution_apply]
  trans ∑' _ : G, (0 : ℂ)
  swap
  · simp
  apply tsum_congr
  intro s
  by_cases hs : s • y = z
  · have hbad : (s⁻¹ * t) • x ≠ y := by
      intro he
      apply ht
      calc
        t • x = s • ((s⁻¹ * t) • x) := by simp [mul_smul]
        _ = z := (congrArg (fun v : X => s • v) he).trans hs
    rw [f.property _ hbad, mul_zero]
  · rw [g.property _ hs, zero_mul]

/-- Objects of the linearized transport category are points of the G-set. -/
structure Obj (G : Type u) (X : Type v) where
  point : X

noncomputable instance : Category (Obj G X) where
  Hom x y := homSpace G x.point y.point
  id x := diracArrow (1 : G) (one_smul G x.point)
  comp f g := compose f g
  id_comp f := Subtype.ext (mul_one f.val)
  comp_id f := Subtype.ext (one_mul f.val)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm

noncomputable instance : Preadditive (Obj G X) where
  homGroup x y := inferInstanceAs (AddCommGroup (homSpace G x.point y.point))
  add_comp _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)

noncomputable instance : Linear ℂ (Obj G X) where
  homModule x y := inferInstanceAs (Module ℂ (homSpace G x.point y.point))
  smul_comp _ _ _ c f g := Subtype.ext (convolution_smul c g.val f.val)
  comp_smul _ _ _ f c g := Subtype.ext (smul_convolution c g.val f.val)

noncomputable instance homNormedGroup (x y : Obj G X) : NormedAddCommGroup (x ⟶ y) :=
  inferInstanceAs (NormedAddCommGroup (homSpace G x.point y.point))

noncomputable instance homNormedSpace (x y : Obj G X) : NormedSpace ℂ (x ⟶ y) :=
  inferInstanceAs (NormedSpace ℂ (homSpace G x.point y.point))

instance homComplete (x y : Obj G X) : CompleteSpace (x ⟶ y) :=
  (homSpace_isClosed x.point y.point).isComplete.completeSpace_coe

theorem norm_comp {x y z : Obj G X} (f : x ⟶ y) (g : y ⟶ z) :
    ‖f ≫ g‖ ≤ ‖g‖ * ‖f‖ :=
  norm_convolution_le g.val f.val

/-- A transporter induces an isomorphism represented by its Dirac function. -/
noncomputable def isoOfTransporter (x y : Obj G X) (t : G) (ht : t • x.point = y.point) : x ≅ y where
  hom := diracArrow t ht
  inv := diracArrow t⁻¹ (by rw [← ht, inv_smul_smul])
  hom_inv_id := by
    apply Subtype.ext
    change convolution (dirac t⁻¹) (dirac t) = dirac 1
    rw [dirac_convolution, inv_mul_cancel]
  inv_hom_id := by
    apply Subtype.ext
    change convolution (dirac t) (dirac t⁻¹) = dirac 1
    rw [dirac_convolution, mul_inv_cancel]

variable {Y : Type w} [MulAction G Y] {Z : Type z} [MulAction G Z]

/-- An equivariant map preserves each arrow label and its coefficient. -/
noncomputable def map (φ : X → Y) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    Obj G X ⥤ Obj G Y where
  obj x := ⟨φ x.point⟩
  map {x _} f := ⟨f.val, fun g h => f.property g fun e =>
    h ((hφ g x.point).symm.trans (congrArg φ e))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem map_id : map (G := G) (id : X → X) (fun _ _ => rfl) = 𝟭 (Obj G X) := rfl

theorem map_comp (φ : X → Y) (ψ : Y → Z)
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (hψ : ∀ (g : G) (y : Y), ψ (g • y) = g • ψ y) :
    map (ψ ∘ φ) (fun g x => (congrArg ψ (hφ g x)).trans (hψ g (φ x))) =
      map φ hφ ⋙ map ψ hψ := rfl

theorem norm_map (φ : X → Y) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    {x y : Obj G X} (f : x ⟶ y) :
    ‖(map φ hφ).map f‖ = ‖f‖ := rfl

/-- The labels of arrows between two fixed objects. -/
abbrev Transporter (G : Type u) [Group G] {X : Type v} [MulAction G X] (x y : X) :=
  {t : G // t • x = y}

noncomputable def restrictCoeffs {x y : X} (f : homSpace G x y) : GroupL1 (Transporter G x y) :=
  ⟨fun t => f.val t.val, by
    apply memℓp_gen
    simpa [Function.comp_def] using (summable_norm f.val).subtype (fun t : G => t • x = y)⟩

private noncomputable def extendFn {x y : X} (f : GroupL1 (Transporter G x y)) (t : G) : ℂ := by
  classical
  exact if h : t • x = y then f ⟨t, h⟩ else 0

noncomputable def extendCoeffs {x y : X} (f : GroupL1 (Transporter G x y)) : homSpace G x y := by
  classical
  let s : Set G := {t | t • x = y}
  have hsub : Summable ((fun t : G => ‖extendFn f t‖) ∘ (Subtype.val : s → G)) := by
    change Summable (fun t : Transporter G x y => ‖extendFn f t.val‖)
    have he (t : Transporter G x y) : extendFn f t.val = f t := by simp [extendFn, t.property]
    simpa only [he] using summable_norm f
  have hsum : Summable (fun t : G => ‖extendFn f t‖) := by
    convert (summable_subtype_iff_indicator.mp hsub) using 1
    funext t
    by_cases h : t • x = y
    · exact (Set.indicator_of_mem (show t ∈ s from h) (fun a : G => ‖extendFn f a‖)).symm
    · rw [Set.indicator_of_notMem (show t ∉ s from h)]
      simp [extendFn, h]
  refine ⟨⟨extendFn f, ?_⟩, ?_⟩
  · apply memℓp_gen
    simpa using hsum
  · intro t ht
    change extendFn f t = 0
    simp [extendFn, ht]

/-- The closed subspace has exactly the ℓ¹ norm on the transporter itself. -/
noncomputable def transporterEquiv (x y : X) :
    homSpace G x y ≃ₗᵢ[ℂ] GroupL1 (Transporter G x y) where
  toFun := restrictCoeffs
  invFun := extendCoeffs
  left_inv f := by
    apply Subtype.ext
    apply lp.ext
    funext t
    change extendFn (restrictCoeffs f) t = f.val t
    by_cases h : t • x = y
    · simp [extendFn, h, restrictCoeffs]
    · simp [extendFn, h, f.property t h]
  right_inv f := by
    apply lp.ext
    funext t
    change extendFn f t.val = f t
    simp [extendFn, t.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    change ‖restrictCoeffs f‖ = ‖f.val‖
    rw [norm_eq_tsum, norm_eq_tsum]
    change (∑' t : {t : G // t • x = y}, ‖f.val t.val‖) = ∑' t : G, ‖f.val t‖
    apply tsum_subtype_eq_of_support_subset (s := {t : G | t • x = y}) (f := fun t : G => ‖f.val t‖)
    intro t ht
    by_contra h
    exact ht (by simp [f.property t h])

/-- Restriction to the stabilizer carries categorical composition to convolution in its
own group algebra, in the order dictated by a left action. -/
theorem restrict_comp (x : Obj G X) (f g : x ⟶ x) :
    (restrictCoeffs (f ≫ g) : GroupL1 (MulAction.stabilizer G x.point)) =
      convolution (G := MulAction.stabilizer G x.point) (restrictCoeffs g) (restrictCoeffs f) := by
  refine lp.ext (funext fun (t : MulAction.stabilizer G x.point) => ?_)
  calc
    convolution g.val f.val t.val = ∑' s : G, g.val s * f.val (s⁻¹ * t.val) :=
      convolution_apply g.val f.val t.val
    _ = ∑' s : MulAction.stabilizer G x.point, g.val s.val * f.val (s.val⁻¹ * t.val) := by
      symm
      apply tsum_subtype_eq_of_support_subset (s := (MulAction.stabilizer G x.point : Set G))
        (f := fun s : G => g.val s * f.val (s⁻¹ * t.val))
      intro s hs
      by_contra h
      have hz : g.val s = 0 := g.property s (show s • x.point ≠ x.point from h)
      exact hs ((congrArg (fun c : ℂ => c * f.val (s⁻¹ * t.val)) hz).trans (zero_mul _))
    _ = _ := (convolution_apply (G := MulAction.stabilizer G x.point)
      (restrictCoeffs g) (restrictCoeffs f) t).symm

theorem restrict_id (x : Obj G X) :
    restrictCoeffs (𝟙 x) = (1 : GroupL1 (MulAction.stabilizer G x.point)) := by
  refine lp.ext (funext fun (t : MulAction.stabilizer G x.point) => ?_)
  change dirac (1 : G) t.val = dirac (1 : MulAction.stabilizer G x.point) t
  by_cases h : t = 1
  · subst t
    exact (dirac_at_self (1 : G)).trans (dirac_at_self (1 : MulAction.stabilizer G x.point)).symm
  · rw [dirac_at_ne _ _ (show t.val ≠ 1 from fun e => h (Subtype.ext e)), dirac_at_ne _ _ h]

/-- Isometric identification of the endomorphism space at a point with its stabilizer algebra. -/
noncomputable def stabilizerIsometry (x : Obj G X) :
    (x ⟶ x) ≃ₗᵢ[ℂ] GroupL1 (MulAction.stabilizer G x.point) :=
  transporterEquiv x.point x.point

/-- The same restriction respects the units and the algebra product, with the
endomorphism-ring convention f * g = g ≫ f. -/
noncomputable def stabilizerAlgebra (x : Obj G X) :
    End x ≃ₐ[ℂ] GroupL1 (MulAction.stabilizer G x.point) :=
  AlgEquiv.ofLinearEquiv (stabilizerIsometry x).toLinearEquiv (restrict_id x)
    (fun f g => restrict_comp x g f)

theorem norm_stabilizerAlgebra (x : Obj G X) (f : End x) :
    ‖stabilizerAlgebra x f‖ = ‖f.val‖ :=
  (stabilizerIsometry x).norm_map f

/-- The one-object stabilizer algebra maps fully faithfully into the transport category. -/
noncomputable def fromStabilizer (x : Obj G X) :
    SingleObj (GroupL1 (MulAction.stabilizer G x.point)) ⥤ Obj G X where
  obj _ := x
  map f := (stabilizerAlgebra x).symm f
  map_id _ := (stabilizerAlgebra x).symm.map_one
  map_comp f g := (stabilizerAlgebra x).symm.map_mul g f

instance fromStabilizerFaithful (x : Obj G X) : (fromStabilizer x).Faithful where
  map_injective h := (stabilizerAlgebra x).symm.injective h

instance fromStabilizerFull (x : Obj G X) : (fromStabilizer x).Full where
  map_surjective := (stabilizerAlgebra x).symm.surjective

instance fromStabilizerEssSurj [MulAction.IsPretransitive G X] (x : Obj G X) :
    (fromStabilizer x).EssSurj where
  mem_essImage y := by
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G x.point y.point
    exact ⟨SingleObj.star _, ⟨isoOfTransporter x y t ht⟩⟩

/-- On a transitive G-set, the whole category is equivalent to the one-object
category of the ℓ¹ algebra of the stabilizer at any chosen basepoint. -/
noncomputable def orbitEquivalence [MulAction.IsPretransitive G X] (x : Obj G X) :
    SingleObj (GroupL1 (MulAction.stabilizer G x.point)) ≌ Obj G X := by
  letI : (fromStabilizer x).IsEquivalence := {}
  exact (fromStabilizer x).asEquivalence

/-- On a fixed point this is the full complex group algebra completed in the ℓ¹ norm. -/
noncomputable def fixedPointAlgebra (x : Obj G X) (hx : ∀ t : G, t • x.point = x.point) :
    End x ≃ₐ[ℂ] GroupL1 G := by
  let e : End x ≃ₗ[ℂ] GroupL1 G :=
    { toFun := fun f => f.val
      invFun := fun a => ⟨a, fun t h => (h (hx t)).elim⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact AlgEquiv.ofLinearEquiv e rfl (fun _ _ => rfl)

variable (φ : X → Y) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)

noncomputable def mapEndAlgebra (x : Obj G X) : End x →ₐ[ℂ] End ((map φ hφ).obj x) where
  toFun := (map φ hφ).map
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The map on isotropy algebras associated to an equivariant map of G-sets. -/
noncomputable def stabilizerMap (x : Obj G X) :
    GroupL1 (MulAction.stabilizer G x.point) →ₐ[ℂ] GroupL1 (MulAction.stabilizer G (φ x.point)) :=
  (stabilizerAlgebra ((map φ hφ).obj x)).toAlgHom.comp
    ((mapEndAlgebra φ hφ x).comp (stabilizerAlgebra x).symm.toAlgHom)

theorem stabilizerMap_at_mem (x : Obj G X) (a : GroupL1 (MulAction.stabilizer G x.point))
    (t : MulAction.stabilizer G (φ x.point)) (ht : t.val • x.point = x.point) :
    stabilizerMap φ hφ x a t = a ⟨t.val, ht⟩ := by
  change extendFn (x := x.point) (y := x.point) a t.val = _
  simp only [extendFn, dif_pos ht]
  rfl

theorem stabilizerMap_at_notMem (x : Obj G X) (a : GroupL1 (MulAction.stabilizer G x.point))
    (t : MulAction.stabilizer G (φ x.point)) (ht : t.val • x.point ≠ x.point) :
    stabilizerMap φ hφ x a t = 0 := by
  change extendFn (x := x.point) (y := x.point) a t.val = _
  simp [extendFn, ht]

theorem norm_stabilizerMap (x : Obj G X) (a : GroupL1 (MulAction.stabilizer G x.point)) :
    ‖stabilizerMap φ hφ x a‖ = ‖a‖ := by
  calc
    _ = ‖((stabilizerAlgebra x).symm a).val‖ :=
      norm_stabilizerAlgebra ((map φ hφ).obj x) (mapEndAlgebra φ hφ x ((stabilizerAlgebra x).symm a))
    _ = ‖a‖ := (stabilizerIsometry x).symm.norm_map a

end BostTransport
