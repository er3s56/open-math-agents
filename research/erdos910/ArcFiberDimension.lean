import FormalConjectures.ErdosProblems.«910»
import Mathlib

/-!
# The dimension of a countable union of thin compact sets

In the Left to Solve discussion of Erdős 910(ii), sturdy4days and ordinarybob
proposed using a countable family of arcs. At all but countably many radii
per arc, the spherical section is compact and totally disconnected.
Separating closed sets across these sections gives the small inductive
dimension bound needed for the countable union in ordinarybob's PR #144115.

The proof permits fewer than continuum many extra points. It yields at
least 2^continuum nontrivial connected subsets whenever countably many
embedded arcs through a common point are dense in a metric space of
intrinsic dimension greater than one. In particular the arcwise-connected
case in Euclidean space does not require a Borel assumption.
-/

namespace ArcFiberDimension

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

structure NeighborhoodPair (X : Type*) [TopologicalSpace X] where
  left : Set X
  right : Set X
  leftOpen : IsOpen left
  rightOpen : IsOpen right
  apart : Disjoint (closure left) (closure right)

theorem separate_closed {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (hd : Disjoint A B) :
    ∃ s : NeighborhoodPair X, A ⊆ s.left ∧ B ⊆ s.right := by
  obtain ⟨U, V, hoU, hoV, hAU, hBV, hUV⟩ := normal_separation ha hb hd
  obtain ⟨L, hoL, hAL, hLU⟩ := normal_exists_closure_subset ha hoU hAU
  obtain ⟨R, hoR, hBR, hRV⟩ := normal_exists_closure_subset hb hoV hBV
  exact ⟨⟨L, R, hoL, hoR, hUV.mono hLU hRV⟩, hAL, hBR⟩

variable [T2Space X]

/-- Enlarge the two neighborhoods to cover one more compact piece. -/
theorem enlarge (s : NeighborhoodPair X) (F : Set X) (hc : IsCompact F)
    (ht : TotallyDisconnectedSpace F) :
    ∃ t : NeighborhoodPair X, closure s.left ⊆ t.left ∧ closure s.right ⊆ t.right ∧
      F ⊆ t.left ∪ t.right := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp hc
  let : TotallyDisconnectedSpace F := ht
  let A := closure s.left
  let B := closure s.right
  have hAB : Disjoint A B := s.apart
  have hZ : IsClosed ((Subtype.val : F → X) ⁻¹' A) := isClosed_closure.preimage continuous_subtype_val
  have hU : IsOpen (((Subtype.val : F → X) ⁻¹' B)ᶜ) :=
    (isClosed_closure.preimage continuous_subtype_val).isOpen_compl
  obtain ⟨C, hC, hAC, hCB⟩ := exists_clopen_of_closed_subset_open hZ hU
    (fun x hx hy => disjoint_left.mp hAB hx hy)
  let K := (Subtype.val : F → X) '' C
  let L := (Subtype.val : F → X) '' Cᶜ
  have hK : IsClosed K := (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hL : IsClosed L := (hC.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hdis : Disjoint (A ∪ K) (B ∪ L) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | ⟨u, hu, rfl⟩
    · rcases hy with hy | ⟨v, hv, rfl⟩
      · exact disjoint_left.mp hAB hx hy
      · exact hv (hAC hx)
    · rcases hy with hy | ⟨v, hv, hvu⟩
      · exact hCB hu hy
      · have heq : v = u := Subtype.ext hvu
        exact hv (heq ▸ hu)
  obtain ⟨t, hleft, hright⟩ := separate_closed (isClosed_closure.union hK)
    (isClosed_closure.union hL) hdis
  refine ⟨t, fun _ h => hleft (Or.inl h), fun _ h => hright (Or.inl h), ?_⟩
  intro x hx
  let u : F := ⟨x, hx⟩
  by_cases hu : u ∈ C
  · exact Or.inl (hleft (Or.inr ⟨u, hu, rfl⟩))
  · exact Or.inr (hright (Or.inr ⟨u, hu, rfl⟩))

/-- A countable cover by compact totally disconnected subspaces gives
clopen separation of any two disjoint closed sets. -/
theorem clopen_separator (F : ℕ → Set X) (hc : ∀ n, IsCompact (F n))
    (ht : ∀ n, TotallyDisconnectedSpace (F n)) (cover : ∀ x, ∃ n, x ∈ F n)
    {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  classical
  obtain ⟨start, hA, hB⟩ := separate_closed ha hb hd
  choose step leftStep rightStep coverStep using
    fun n (s : NeighborhoodPair X) => enlarge s (F n) (hc n) (ht n)
  let seq (n : ℕ) : NeighborhoodPair X := Nat.rec (motive := fun _ => NeighborhoodPair X) start step n
  have lm : Monotone (fun n => (seq n).left) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (leftStep n (seq n))
  have rm : Monotone (fun n => (seq n).right) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (rightStep n (seq n))
  let U := ⋃ n, (seq n).left
  let V := ⋃ n, (seq n).right
  have hU : IsOpen U := isOpen_iUnion fun n => (seq n).leftOpen
  have hV : IsOpen V := isOpen_iUnion fun n => (seq n).rightOpen
  have huv : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (seq (max i j)).apart
      (subset_closure (lm (le_max_left i j) hi)) (subset_closure (rm (le_max_right i j) hj))
  have hcUV (x : X) : x ∈ U ∨ x ∈ V := by
    obtain ⟨n, hn⟩ := cover x
    rcases coverStep n (seq n) hn with hl | hr
    · exact Or.inl (mem_iUnion.mpr ⟨n + 1, hl⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨n + 1, hr⟩)
  have heq : Uᶜ = V := by
    ext x
    exact ⟨fun h => (hcUV x).resolve_left h, fun h h' => disjoint_left.mp huv h' h⟩
  refine ⟨U, ⟨isOpen_compl_iff.mp (heq ▸ hV), hU⟩, ?_, ?_⟩
  · exact fun x hx => mem_iUnion.mpr ⟨0, hA hx⟩
  · exact huv.mono_right fun x hx => mem_iUnion.mpr ⟨0, hB hx⟩

/-- A countable union of compact zero-dimensional pieces in a normal
Hausdorff space has small inductive dimension at most zero. -/
theorem dimension_zero (F : ℕ → Set X) (hc : ∀ n, IsCompact (F n))
    (ht : ∀ n, TotallyDisconnectedSpace (F n)) (cover : ∀ x, ∃ n, x ∈ F n) :
    HasSmallInductiveDimensionLT X 1 := by
  apply hasSmallInductiveDimensionLT_one_iff.mpr
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen)
  intro x O hx hO
  obtain ⟨U, hu, hxU, hUO⟩ := clopen_separator F hc ht cover
    (isClosed_singleton (x := x)) hO.isClosed_compl
    (disjoint_left.mpr fun y h1 h2 => h2 (mem_singleton_iff.mp h1 ▸ hx))
  exact ⟨U, hu, hxU (mem_singleton x), fun y hy => by
    by_contra h
    exact disjoint_left.mp hUO hy h⟩

/-- Any subset of the real line with empty interior is totally disconnected. -/
theorem real_thin {E : Set ℝ} (he : ¬ (interior E).Nonempty) : IsTotallyDisconnected E := by
  intro S hS hc x hx y hy
  have noLT {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) : ¬ u < v := by
    intro huv
    have hs : Ioo u v ⊆ interior E :=
      interior_maximal (Ioo_subset_Icc_self.trans ((hc.Icc_subset hu hv).trans hS)) isOpen_Ioo
    exact he ((nonempty_Ioo.mpr huv).mono hs)
  exact le_antisymm (le_of_not_gt (noLT hy hx)) (le_of_not_gt (noLT hx hy))

abbrev Interval := Set.Icc (0 : ℝ) 1

def parameterFiber {Y : Type*} (f : Interval → Y) (g : Y → ℝ) (r : ℝ) : Set ℝ :=
  (Subtype.val : Interval → ℝ) '' ((g ∘ f) ⁻¹' {r})

def exceptional {Y : Type*} (f : Interval → Y) (g : Y → ℝ) : Set ℝ :=
  {r | (interior (parameterFiber f g r)).Nonempty}

theorem exceptional_countable {Y : Type*} (f : Interval → Y) (g : Y → ℝ) :
    (exceptional f g).Countable := by
  have hd : (exceptional f g).PairwiseDisjoint (parameterFiber f g) := by
    intro r _ s _ hrs
    apply disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have he : v = u := Subtype.ext hvu
    change g (f u) = r at hu
    change g (f v) = s at hv
    exact hrs (hu.symm.trans (he ▸ hv))
  exact hd.countable_of_nonempty_interior fun _ hr => hr

/-- At every nonexceptional radius, the part of an embedded arc in the
level set is compact and totally disconnected. -/
theorem arc_section {Y : Type*} [TopologicalSpace Y] (f : Interval → Y)
    (hf : Topology.IsEmbedding f) (g : Y → ℝ) (hg : Continuous g)
    {r : ℝ} (hr : r ∉ exceptional f g) :
    IsCompact (range f ∩ g ⁻¹' {r}) ∧ IsTotallyDisconnected (range f ∩ g ⁻¹' {r}) := by
  let T : Set Interval := (g ∘ f) ⁻¹' {r}
  have hT : IsClosed T := isClosed_singleton.preimage (hg.comp hf.continuous)
  have hd : IsTotallyDisconnected T :=
    Topology.IsEmbedding.subtypeVal.isTotallyDisconnected (real_thin hr)
  have he : range f ∩ g ⁻¹' {r} = f '' T := by
    ext x
    constructor
    · rintro ⟨⟨u, rfl⟩, hu⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, rfl⟩, hu⟩
  rw [he]
  exact ⟨hT.isCompact.image hf.continuous, hf.isTotallyDisconnected_image.mpr hd⟩

open Cardinal
open scoped Cardinal

/-- Subcontinuum many extra points and the exceptional radii of countably
many arcs together still miss a radius in every open interval. -/
theorem good_radius {Y : Type} (f : ℕ → Interval → Y) (g : Y → ℝ)
    (E : Set Y) (hE : Cardinal.mk E < 𝔠) {d : ℝ} (hd : 0 < d) :
    ∃ r ∈ Ioo 0 d, r ∉ g '' E ∧ ∀ n, r ∉ exceptional (f n) g := by
  classical
  let C := ⋃ n, exceptional (f n) g
  have hc : C.Countable := countable_iUnion fun n => exceptional_countable (f n) g
  have hsmall : Cardinal.mk (g '' E ∪ C : Set ℝ) < 𝔠 := (mk_union_le _ _).trans_lt
    (add_lt_of_lt aleph0_lt_continuum.le (mk_image_le.trans_lt hE)
      ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum))
  have hn : ¬ Ioo 0 d ⊆ g '' E ∪ C := by
    intro hs
    have h := (mk_le_mk_of_subset hs).trans_lt hsmall
    rw [mk_Ioo_real hd] at h
    exact lt_irrefl _ h
  obtain ⟨r, hr, hnot⟩ := not_subset.mp hn
  exact ⟨r, hr, fun h => hnot (Or.inl h),
    fun n h => hnot (Or.inr (mem_iUnion.mpr ⟨n, h⟩))⟩

/-- A metric space covered by countably many arcs and fewer than continuum
additional points has small inductive dimension at most one. -/
theorem dimension_one {Y : Type} [MetricSpace Y] (f : ℕ → Interval → Y)
    (hf : ∀ n, Continuous (f n))
    (htype : ∀ n, Topology.IsEmbedding (f n) ∨ ∃ y, ∀ t, f n t = y)
    (E : Set Y) (hE : Cardinal.mk E < 𝔠)
    (cover : ∀ y, y ∈ E ∨ ∃ n, y ∈ range (f n)) : HasSmallInductiveDimensionLE Y 1 := by
  classical
  let basis : Set (Set Y) := {U | IsOpen U ∧ HasSmallInductiveDimensionLT (frontier U) 1}
  apply HasSmallInductiveDimensionLT.succ 1 basis _ (fun _ h => h.2)
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.1)
  intro x O hx hO
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hO x hx
  let g : Y → ℝ := fun y => dist y x
  have hg : Continuous g := continuous_id.dist continuous_const
  obtain ⟨r, hr, hmiss, hgood⟩ := good_radius f g E hE hd
  let F := frontier (Metric.ball x r)
  let P (n : ℕ) : Set F := (Subtype.val : F → Y) ⁻¹' range (f n)
  have heq (u : F) : g u = r := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere u.2)
  have hzero : HasSmallInductiveDimensionLT F 1 := by
    apply dimension_zero P
    · intro n
      exact isClosed_frontier.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_range (hf n))
    · intro n
      apply totallyDisconnectedSpace_subtype_iff.mpr
      apply Topology.IsEmbedding.subtypeVal.isTotallyDisconnected
      have hpart : IsTotallyDisconnected (range (f n) ∩ g ⁻¹' {r}) := by
        rcases htype n with hinj | ⟨a, ha⟩
        · exact (arc_section (f n) hinj g hg (hgood n)).2
        · intro T hT _ u hu v hv
          obtain ⟨t, ht⟩ := (hT hu).1
          obtain ⟨w, hw⟩ := (hT hv).1
          exact ht.symm.trans ((ha t).trans ((ha w).symm.trans hw))
      intro T hT hconn
      apply hpart T _ hconn
      rintro y hy
      obtain ⟨u, hu, rfl⟩ := hT hy
      exact ⟨hu, heq u⟩
    · intro u
      rcases cover u with hu | ⟨n, hn⟩
      · exact (hmiss ⟨u, hu, heq u⟩).elim
      · exact ⟨n, hn⟩
  exact ⟨Metric.ball x r, ⟨Metric.isOpen_ball, hzero⟩, Metric.mem_ball_self hr.1,
    (Metric.ball_subset_ball hr.2.le).trans hball⟩

/-- The exact countable-sum dimension estimate from ordinarybob's reduction
of Erdős 910(ii), allowing the constant arcs specified in that reduction. -/
theorem arc_union_bound (n : ℕ) (arcs : ℕ → C(unitInterval, EuclideanSpace ℝ (Fin n)))
    (points : ℕ → EuclideanSpace ℝ (Fin n))
    (htype : ∀ i, Function.Injective (arcs i) ∨ ∃ p, ∀ t, arcs i t = p) :
    smallInductiveDimension ((⋃ i, range (arcs i)) ∪ range points : Set (EuclideanSpace ℝ (Fin n))) ≤ 1 := by
  let X : Set (EuclideanSpace ℝ (Fin n)) := (⋃ i, range (arcs i)) ∪ range points
  let f (i : ℕ) (t : Interval) : X := ⟨arcs i t, Or.inl (mem_iUnion.mpr ⟨i, t, rfl⟩)⟩
  let v (i : ℕ) : X := ⟨points i, Or.inr ⟨i, rfl⟩⟩
  have hf (i : ℕ) : Continuous (f i) := (arcs i).continuous.subtype_mk _
  have ht (i : ℕ) : Topology.IsEmbedding (f i) ∨ ∃ y, ∀ t, f i t = y := by
    rcases htype i with hinj | ⟨p, hp⟩
    · exact Or.inl ((hf i).isClosedEmbedding (fun a b h => hinj (congrArg Subtype.val h))).isEmbedding
    · exact Or.inr ⟨f i 0, fun t => Subtype.ext ((hp t).trans (hp 0).symm)⟩
  have hv : Cardinal.mk (range v) < 𝔠 :=
    (le_aleph0_iff_set_countable.mpr (countable_range v)).trans_lt aleph0_lt_continuum
  have cov (y : X) : y ∈ range v ∨ ∃ i, y ∈ range (f i) := by
    rcases y.2 with hy | ⟨i, hi⟩
    · obtain ⟨i, t, ht⟩ := mem_iUnion.mp hy
      exact Or.inr ⟨i, t, Subtype.ext ht⟩
    · exact Or.inl ⟨i, Subtype.ext hi⟩
  let : HasSmallInductiveDimensionLE X 1 := dimension_one f hf ht (range v) hv cov
  exact smallInductiveDimension_le X 1

/-- Every subset of the complement of a dense connected core can be adjoined
independently. The resulting nontrivial connected sets remember that subset. -/
theorem subsets_of_dense_core {Y : Type} [TopologicalSpace Y] (C : Set Y)
    (hc : IsConnected C) (hnt : C.Nontrivial) (hd : Dense C)
    (hbig : 𝔠 ≤ Cardinal.mk (Cᶜ : Set Y)) :
    2 ^ 𝔠 ≤ Cardinal.mk {S : Set Y // IsConnected S ∧ S.Nontrivial} := by
  let P (s : Set (Cᶜ : Set Y)) := C ∪ Subtype.val '' s
  have hCP (s : Set (Cᶜ : Set Y)) : C ⊆ P s := subset_union_left
  let Φ (s : Set (Cᶜ : Set Y)) : {S : Set Y // IsConnected S ∧ S.Nontrivial} :=
    ⟨P s, hc.subset_closure (hCP s) (fun x _ => hd x), hnt.mono (hCP s)⟩
  have recover_mem (s : Set (Cᶜ : Set Y)) (x : (Cᶜ : Set Y)) : ↑x ∈ P s ↔ x ∈ s := by
    have hx : x.val ∉ C := x.property
    simp only [P, mem_union, Subtype.val_injective.mem_set_image, hx, false_or]
  have hΦ : Function.Injective Φ := by
    intro s t heq
    have he : P s = P t := congrArg Subtype.val heq
    ext x
    exact (recover_mem s x).symm.trans ((Set.ext_iff.mp he x.val).trans (recover_mem t x))
  calc
    2 ^ 𝔠 ≤ 2 ^ Cardinal.mk (Cᶜ : Set Y) := power_le_power_left (by norm_num) hbig
    _ = Cardinal.mk (Set (Cᶜ : Set Y)) := mk_set.symm
    _ ≤ _ := mk_le_of_injective hΦ

/-- Even when the whole space is not arcwise-connected, a dense union of
countably many arcs through one point suffices for the cardinality bound. -/
theorem dense_arcs_cardinality {Y : Type} [MetricSpace Y] (o : Y) (f : ℕ → Interval → Y)
    (hf : ∀ n, Topology.IsEmbedding (f n)) (ho : ∀ n, o ∈ range (f n))
    (denseC : Dense (⋃ n, range (f n))) (hdim : 1 < smallInductiveDimension Y) :
    2 ^ 𝔠 ≤ Cardinal.mk {S : Set Y // IsConnected S ∧ S.Nontrivial} := by
  classical
  let C := ⋃ n, range (f n)
  have hoC : o ∈ C := mem_iUnion.mpr ⟨0, ho 0⟩
  have hconn : IsConnected C := ⟨⟨o, hoC⟩,
    isPreconnected_iUnion ⟨o, mem_iInter.mpr ho⟩
      (fun n => (isConnected_range (hf n).continuous).isPreconnected)⟩
  let a : Interval := ⟨0, by norm_num⟩
  let b : Interval := ⟨1, by norm_num⟩
  have hab : a ≠ b := fun h => by have he := congrArg Subtype.val h; norm_num [a, b] at he
  have hnt : C.Nontrivial :=
    ⟨f 0 a, mem_iUnion.mpr ⟨0, ⟨a, rfl⟩⟩, f 0 b, mem_iUnion.mpr ⟨0, ⟨b, rfl⟩⟩,
      fun h => hab ((hf 0).injective h)⟩
  apply subsets_of_dense_core C hconn hnt denseC
  by_contra! hlt
  have cov (y : Y) : y ∈ Cᶜ ∨ ∃ n, y ∈ range (f n) := by
    by_cases hy : y ∈ C
    · exact Or.inr (mem_iUnion.mp hy)
    · exact Or.inl hy
  let : HasSmallInductiveDimensionLE Y 1 :=
    dimension_one f (fun n => (hf n).continuous) (fun n => Or.inl (hf n)) Cᶜ hlt cov
  exact (not_lt_of_ge (smallInductiveDimension_le Y 1)) hdim

/-- In every separable metric space of intrinsic dimension greater than one
where embedded arcs join a common point to every other point, there are at
least 2^continuum nontrivial connected subsets. -/
theorem arcwise_cardinality {Y : Type} [MetricSpace Y] [SeparableSpace Y]
    (o q : Y) (hqo : q ≠ o)
    (arcs : ∀ y : Y, y ≠ o → ∃ f : Interval → Y,
      Topology.IsEmbedding f ∧ o ∈ range f ∧ y ∈ range f)
    (hdim : 1 < smallInductiveDimension Y) :
    2 ^ 𝔠 ≤ Cardinal.mk {S : Set Y // IsConnected S ∧ S.Nontrivial} := by
  classical
  let : Nonempty Y := ⟨o⟩
  obtain ⟨u, hu⟩ := exists_dense_seq Y
  have allArcs (y : Y) : ∃ f : Interval → Y, Topology.IsEmbedding f ∧ o ∈ range f ∧ y ∈ range f := by
    by_cases he : y = o
    · obtain ⟨f, hf, ho, _⟩ := arcs q hqo
      exact ⟨f, hf, ho, he ▸ ho⟩
    · exact arcs y he
  choose f hf ho hpoints using fun n => allArcs (u n)
  exact dense_arcs_cardinality o f hf ho (hu.mono (by
    rintro y ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨n, hpoints n⟩)) hdim

/-- Connected subsets of any subspace inject into the ambient collection
used in the exact Erdős statement. -/
theorem ambient_subsets {Y : Type} [TopologicalSpace Y] (X A : Set Y) (hAX : A ⊆ X) :
    Cardinal.mk {S : Set A // IsConnected S ∧ S.Nontrivial} ≤
    Cardinal.mk {S : Set Y | S ⊆ X ∧ IsConnected S ∧ S.Nontrivial} := by
  let Φ (s : {S : Set A // IsConnected S ∧ S.Nontrivial}) :
      {S : Set Y | S ⊆ X ∧ IsConnected S ∧ S.Nontrivial} := ⟨Subtype.val '' s.val, by
    refine ⟨?_, s.property.1.image _ continuous_subtype_val.continuousOn, ?_⟩
    · rintro y ⟨a, _, rfl⟩
      exact hAX a.property
    · obtain ⟨a, ha, b, hb, hab⟩ := s.property.2
      exact ⟨a.val, ⟨a, ha, rfl⟩, b.val, ⟨b, hb, rfl⟩, fun he => hab (Subtype.ext he)⟩⟩
  apply mk_le_of_injective (f := Φ)
  intro s t h
  apply Subtype.ext
  ext x
  have he : Subtype.val '' s.val = Subtype.val '' t.val := congrArg Subtype.val h
  simpa only [Subtype.val_injective.mem_set_image] using Set.ext_iff.mp he x.val

end ArcFiberDimension
