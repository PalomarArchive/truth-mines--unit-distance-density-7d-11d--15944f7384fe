module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Challenge: Upper Density of Unit-Distance-Avoiding Sets and Measurable Chromatic Numbers in `ℝ⁷` and `ℝ¹¹`

This file specifies the public definitions and 9 target theorems for the standalone Lean 4
formalization of unconditional **measurable** unit-distance upper density bounds and **measurable**
chromatic number lower bounds in dimensions `7` and `11`.

Let `m₁(ℝ^d)` (`unitDistanceSupremeDensity d`) denote the supremum of centered-cube upper
densities `d̄(A) = limsup_{L → ∞} vol(A ∩ [-L/2, L/2]^d) / L^d` over all Lebesgue-measurable
(`NullMeasurableSet A volume`) subsets `A ⊆ ℝ^d` avoiding Euclidean distance `1`, and let
`χ_m(ℝ^d)` (`measurableChromaticNumber d`) denote the minimum cardinality of a proper
Lebesgue-measurable unit-distance coloring of `ℝ^d`.

## Headline Results

* **Dimension `7`**:
  * `upperCubeDensity_dim7_le_1833_div_200000` and `unitDistanceSupremeDensity_dim7_le_1833_div_200000`:
    `m₁(ℝ⁷) ≤ 1833 / 200000 = 0.009165 < 1 / 109`, strictly improving Crocker (2026,
    `0.0093374777402`) and Davies (2026, `0.010261216`).
  * `not_exists_measurableUnitDistanceColoring_dim7_of_lt_110` and `measurableChromaticNumber_dim7_ge_110`:
    `χ_m(ℝ⁷) ≥ 110`, improving Crocker (`≥ 108`) by `+2` colors and Davies (`≥ 98`) by `+12` colors.
* **Dimension `11`**:
  * `upperCubeDensity_dim11_le_3333_div_5000000` and `unitDistanceSupremeDensity_dim11_le_3333_div_5000000`:
    `m₁(ℝ¹¹) ≤ 3333 / 5000000 = 0.0006666 < 1 / 1500`, strictly improving Crocker (2026,
    `0.000670498338`) and Davies (2026, `0.00072303784`).
  * `not_exists_measurableUnitDistanceColoring_dim11_of_lt_1501` and `measurableChromaticNumber_dim11_ge_1501`:
    `χ_m(ℝ¹¹) ≥ 1501`, improving Crocker (`≥ 1492`) by `+9` colors and Davies (`≥ 1384`) by `+117`
    colors.
* **Definition Non-Vacuity**:
  * `exists_measurableUnitDistanceColoring`: for every `d : ℕ`, there exists a finite proper
    Lebesgue-measurable unit-distance coloring of `ℝ^d`, confirming that the `sInf` defining
    `measurableChromaticNumber d` is taken over a nonempty set.

## Trust Boundary Disclosure (Measurable vs. Ordinary Chromatic Number)

Every theorem in this package is proved unconditionally in Lean 4 for **Lebesgue-measurable**
unit-distance-avoiding sets and **Lebesgue-measurable** colorings (`m₁(ℝ^d)` and `χ_m(ℝ^d)`).
Transferring these measurable chromatic number bounds `χ_m(ℝ⁷) ≥ 110` and `χ_m(ℝ¹¹) ≥ 1501` to the
ordinary (unrestricted, possibly non-measurable) chromatic number `χ(ℝ^d)` relies externally on
James Davies's theorem `χ(ℝ^d) = χ_m(ℝ^d)` for `d ≥ 5` (`arXiv:2610.12301`), which is **not**
formalized in this repository. No theorem in `Challenge.lean` or `Solution.lean` claims a bound on
ordinary `χ(ℝ^d)`.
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

/-- For every dimension `d : ℕ`, there exists a finite proper Lebesgue-measurable unit-distance
coloring of `ℝ^d` (ensuring the `sInf` defining `measurableChromaticNumber d` is nonempty). -/
theorem exists_measurableUnitDistanceColoring (d : ℕ) :
    ∃ k : ℕ, ∃ c : Space d → Fin k, IsMeasurableUnitDistanceColoring k c := by
  sorry

/-- **Pointwise Measurable Upper Density Bound in `ℝ⁷`**:
Every Lebesgue-measurable subset `A ⊆ ℝ⁷` avoiding Euclidean distance `1` has centered-cube upper
density at most `1833 / 200000 = 0.009165`. -/
theorem upperCubeDensity_dim7_le_1833_div_200000 {A : Set (Space 7)}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (1833 : ℝ) / 200000 := by
  sorry

/-- **Main Supreme Measurable Upper Density Bound in `ℝ⁷` (`m₁(ℝ⁷) ≤ 1833 / 200000 = 0.009165`)**. -/
theorem unitDistanceSupremeDensity_dim7_le_1833_div_200000 :
    unitDistanceSupremeDensity 7 ≤ (1833 : ℝ) / 200000 := by
  sorry

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ⁷` Avoids Unit Distance for `k < 110`**. -/
theorem not_exists_measurableUnitDistanceColoring_dim7_of_lt_110 {k : ℕ} (hk : k < 110) :
    ¬ ∃ c : Space 7 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  sorry

/-- **Main Measurable Chromatic Number Lower Bound in `ℝ⁷` (`χ_m(ℝ⁷) ≥ 110`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ⁷` requires at least `110` colors.
Transfer to ordinary `χ(ℝ⁷)` relies externally on Davies (`arXiv:2610.12301`) and is not proved
here. -/
theorem measurableChromaticNumber_dim7_ge_110 :
    110 ≤ measurableChromaticNumber 7 := by
  sorry

/-- **Pointwise Measurable Upper Density Bound in `ℝ¹¹`**:
Every Lebesgue-measurable subset `A ⊆ ℝ¹¹` avoiding Euclidean distance `1` has centered-cube upper
density at most `3333 / 5000000 = 0.0006666`. -/
theorem upperCubeDensity_dim11_le_3333_div_5000000 {A : Set (Space 11)}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (3333 : ℝ) / 5000000 := by
  sorry

/-- **Main Supreme Measurable Upper Density Bound in `ℝ¹¹` (`m₁(ℝ¹¹) ≤ 3333 / 5000000 = 0.0006666`)**. -/
theorem unitDistanceSupremeDensity_dim11_le_3333_div_5000000 :
    unitDistanceSupremeDensity 11 ≤ (3333 : ℝ) / 5000000 := by
  sorry

/-- **No Lebesgue-Measurable `k`-Coloring of `ℝ¹¹` Avoids Unit Distance for `k < 1501`**. -/
theorem not_exists_measurableUnitDistanceColoring_dim11_of_lt_1501 {k : ℕ} (hk : k < 1501) :
    ¬ ∃ c : Space 11 → Fin k, IsMeasurableUnitDistanceColoring k c := by
  sorry

/-- **Main Measurable Chromatic Number Lower Bound in `ℝ¹¹` (`χ_m(ℝ¹¹) ≥ 1501`)**:
Every Lebesgue-measurable unit-distance-avoiding coloring of `ℝ¹¹` requires at least `1501` colors.
Transfer to ordinary `χ(ℝ¹¹)` relies externally on Davies (`arXiv:2610.12301`) and is not proved
here. -/
theorem measurableChromaticNumber_dim11_ge_1501 :
    1501 ≤ measurableChromaticNumber 11 := by
  sorry

end UnitDistanceDensity7D11D
