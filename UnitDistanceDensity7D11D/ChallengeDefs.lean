module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Public Definitions for Unit-Distance Density and Measurable Colorings in `ℝ^d`

This module contains the exact public definitions shared with `Challenge.lean`:
`Space`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`,
`unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`,
and `measurableChromaticNumber`.
-/

@[expose] public section

set_option autoImplicit false

namespace UnitDistanceDensity7D11D

open MeasureTheory Filter

/-- `d`-dimensional Euclidean space `ℝ^d` equipped with the `L²` norm. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The closed centered cube `[-L / 2, L / 2]^d` of side length `L` in `ℝ^d`. -/
def centeredCube (d : ℕ) (L : ℝ) : Set (Space d) :=
  {x : Space d | ∀ i : Fin d, |x i| ≤ L / 2}

/-- A subset `A ⊆ ℝ^d` avoids unit distances if no two points of `A` lie at Euclidean
distance `1`. -/
def IsUnitDistanceAvoiding {d : ℕ} (A : Set (Space d)) : Prop :=
  ∀ ⦃x : Space d⦄, x ∈ A → ∀ ⦃y : Space d⦄, y ∈ A → dist x y ≠ 1

/-- Normalized volume fraction of `A` inside the centered cube `[-L / 2, L / 2]^d`. -/
noncomputable def cubeDensityAt {d : ℕ} (A : Set (Space d)) (L : ℝ) : ℝ :=
  (volume (A ∩ centeredCube d L)).toReal / L ^ d

/-- Centered-cube upper density `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]^d) / L^d`. -/
noncomputable def upperCubeDensity {d : ℕ} (A : Set (Space d)) : ℝ :=
  Filter.limsup (cubeDensityAt A) Filter.atTop

/-- The set of centered-cube upper densities of all Lebesgue-measurable unit-distance-avoiding
subsets of `ℝ^d`. -/
def unitDistanceDensitySet (d : ℕ) : Set ℝ :=
  {r : ℝ | ∃ A : Set (Space d),
    NullMeasurableSet A volume ∧ IsUnitDistanceAvoiding A ∧ r = upperCubeDensity A}

/-- The supreme centered-cube upper density `m₁(ℝ^d)` over all Lebesgue-measurable
unit-distance-avoiding sets `A ⊆ ℝ^d`. -/
noncomputable def unitDistanceSupremeDensity (d : ℕ) : ℝ :=
  sSup (unitDistanceDensitySet d)

/-- A proper Lebesgue-measurable `k`-coloring of the unit-distance graph of `ℝ^d`: every color
fiber `c ⁻¹' {i}` is Lebesgue-measurable (`NullMeasurableSet · volume`) and no monochromatic
pair lies at Euclidean distance `1`. -/
def IsMeasurableUnitDistanceColoring {d : ℕ} (k : ℕ) (c : Space d → Fin k) : Prop :=
  (∀ i : Fin k, NullMeasurableSet (c ⁻¹' {i}) volume) ∧
    (∀ ⦃x y : Space d⦄, dist x y = 1 → c x ≠ c y)

/-- The measurable chromatic number `χ_m(ℝ^d)` of `d`-dimensional Euclidean space, defined as
`sInf {k : ℕ | ∃ c : Space d → Fin k, IsMeasurableUnitDistanceColoring k c}`. -/
noncomputable def measurableChromaticNumber (d : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ c : Space d → Fin k, IsMeasurableUnitDistanceColoring k c}

end UnitDistanceDensity7D11D
