import Mathlib

/-!
# Maximizing the number of pairs who share a working day

Source: https://mathoverflow.net/questions/397650
Credit: @er3s56

The finite question counts edges in a simple undirected graph. We count a pair once by
ordering its endpoints. The continuum question uses product measure and ranges over the
`k` given measurable sets (the post writes `n` at this one occurrence).

A person's attendance pattern is the set of days they work. The formulas below determine
both maxima from the parameters and characterize the schedules attaining them.
-/

namespace OMA.S_mo_397650

open MeasureTheory
open scoped BigOperators

universe u

abbrev Pattern (k : ℕ) := Finset (Fin k)

/-- Actual edges of the graph, with one representative for each unordered pair. -/
def edges {n k : ℕ} (A : Fin k → Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ ∃ i, p.1 ∈ A i ∧ p.2 ∈ A i)).card

def countPattern {n k : ℕ} (A : Fin k → Finset (Fin n)) (s : Pattern k) : ℕ :=
  (Finset.univ.filter (fun a : Fin n => (Finset.univ.filter (fun i => a ∈ A i)) = s)).card

/-- Count ordered pairs of intersecting patterns, remove the diagonal, and forget order. -/
def countScore {k : ℕ} (c : Pattern k → ℕ) : ℕ :=
  ((∑ s : Pattern k, c s * ∑ t : Pattern k, if Disjoint s t then 0 else c t) -
    ∑ s : Pattern k, if s = ∅ then 0 else c s) / 2

/-- A finite enumeration of integer attendance counts, depending only on `n, k, m`. -/
def finiteAnswer (n k m : ℕ) : ℕ :=
  Finset.univ.sup (fun c : Pattern k → Fin (n + 1) =>
    if (∑ s : Pattern k, (c s : ℕ)) = n ∧
      (∀ i : Fin k, (∑ s : Pattern k, if i ∈ s then (c s : ℕ) else 0) = m)
    then countScore (fun s => (c s : ℕ)) else 0)

def graphScores (n k m : ℕ) : Set ℕ :=
  {e | ∃ A : Fin k → Finset (Fin n), (∀ i, (A i).card = m) ∧ edges A = e}

/-- Every positive measurable set admits a measurable subset of strictly intermediate measure. -/
def atomless {X : Type u} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → 0 < μ s →
    ∃ t : Set X, t ⊆ s ∧ MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s

def measurableSchedule {X : Type u} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (d : ℝ) (A : Fin k → Set X) : Prop :=
  ∀ i, MeasurableSet (A i) ∧ μ (A i) = ENNReal.ofReal d

noncomputable def coveredMeasure {X : Type u} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (A : Fin k → Set X) : ℝ :=
  ((μ.prod μ) (⋃ i, (A i) ×ˢ (A i))).toReal

noncomputable def massPattern {X : Type u} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (A : Fin k → Set X) (s : Pattern k) : ℝ :=
  (μ {a | ∀ i, a ∈ A i ↔ i ∈ s}).toReal

/-- The product-measure score of an attendance distribution is `overlap x x`. -/
def overlap {k : ℕ} (x y : Pattern k → ℝ) : ℝ :=
  ∑ s : Pattern k, x s * ∑ t : Pattern k, if Disjoint s t then 0 else y t

def dayMass {k : ℕ} (x : Pattern k → ℝ) (i : Fin k) : ℝ :=
  ∑ s : Pattern k, if i ∈ s then x s else 0

/-- Linear equations for the stationary points on the affine space for a given support. -/
def stationary {k : ℕ} (d : ℝ) (C : Finset (Pattern k)) (x : Pattern k → ℝ) : Prop :=
  (∀ s, s ∉ C → x s = 0) ∧ (∑ s, x s) = 1 ∧ (∀ i, dayMass x i = d) ∧
  ∀ v : Pattern k → ℝ,
    (∀ s, s ∉ C → v s = 0) → (∑ s, v s) = 0 → (∀ i, dayMass v i = 0) → overlap x v = 0

/-- Solve one linear system. A unique nonnegative solution contributes its score. -/
noncomputable def supportValue {k : ℕ} (d : ℝ) (C : Finset (Pattern k)) : ℝ := by
  classical
  exact if h : ∃! x, stationary d C x then
    let x := Classical.choose h.exists
    if ∀ s, 0 ≤ x s then overlap x x else 0
  else 0

/-- The list of systems is finite. At a maximizer with the fewest positive cells the
stationary equations have a unique solution: any null direction would reach a smaller face
at the same score. This gives a value from `k, d` alone. -/
noncomputable def continuousAnswer (k : ℕ) (d : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (supportValue (k := k) d)

def measureScores {X : Type u} [MeasurableSpace X] (μ : Measure X) (k : ℕ) (d : ℝ) :
    Set ℝ :=
  {z | ∃ A : Fin k → Set X, measurableSchedule μ d A ∧ coveredMeasure μ A = z}

/-- The two optimization problems, including the value and the maximizing configurations. -/
theorem main :
    (∀ n k m : ℕ, 2 < n → 1 < k → m < n → n < k * m →
      IsGreatest (graphScores n k m) (finiteAnswer n k m) ∧
      ∀ A : Fin k → Finset (Fin n), (∀ i, (A i).card = m) →
        (IsGreatest (graphScores n k m) (edges A) ↔
          countScore (countPattern A) = finiteAnswer n k m)) ∧
    (∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
      atomless μ → ∀ (k : ℕ) (d : ℝ), 1 < k → 0 < d → d < 1 → 1 < (k : ℝ) * d →
      IsGreatest (measureScores μ k d) (continuousAnswer k d) ∧
      ∀ A : Fin k → Set X, measurableSchedule μ d A →
        (IsGreatest (measureScores μ k d) (coveredMeasure μ A) ↔
          overlap (massPattern μ A) (massPattern μ A) = continuousAnswer k d)) := by
  sorry

end OMA.S_mo_397650
