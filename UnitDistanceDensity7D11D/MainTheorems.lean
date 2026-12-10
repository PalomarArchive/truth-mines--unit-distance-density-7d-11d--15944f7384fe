module

public import UnitDistanceDensity7D11D.ChallengeDefs
public import UnitDistanceDensity7D11D.Core.EuclideanPeriodization
public import UnitDistanceDensity7D11D.Dim7.MainBound
public import UnitDistanceDensity7D11D.Dim11.MainBound

/-!
# Main Exported Theorems for `UnitDistanceDensity7D11D`

Exports the 9 headline theorems matching `Challenge.lean` directly inside the
`UnitDistanceDensity7D11D` namespace, proved unconditionally by the shared spectral-dual core
and the pure-kernel fixed-point certificates in dimensions `7` and `11`.
-/

@[expose] public section

set_option autoImplicit false

namespace UnitDistanceDensity7D11D

open MeasureTheory

theorem exists_measurableUnitDistanceColoring (d : ℕ) :
    ∃ k : ℕ, ∃ c : Space d → Fin k, IsMeasurableUnitDistanceColoring k c :=
  Core.EuclideanPeriodization.exists_measurableUnitDistanceColoring d

theorem upperCubeDensity_dim7_le_1833_div_200000 {A : Set (Space 7)}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (1833 : ℝ) / 200000 :=
  Dim7.upperCubeDensity_le_1833_div_200000 hA_meas hA_avoid

theorem unitDistanceSupremeDensity_dim7_le_1833_div_200000 :
    unitDistanceSupremeDensity 7 ≤ (1833 : ℝ) / 200000 :=
  Dim7.unitDistanceSupremeDensity_le_1833_div_200000

theorem not_exists_measurableUnitDistanceColoring_dim7_of_lt_110 {k : ℕ} (hk : k < 110) :
    ¬ ∃ c : Space 7 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  Dim7.not_exists_measurableUnitDistanceColoring_of_lt_110 hk

theorem measurableChromaticNumber_dim7_ge_110 :
    110 ≤ measurableChromaticNumber 7 :=
  Dim7.measurableChromaticNumber_ge_110

theorem upperCubeDensity_dim11_le_3333_div_5000000 {A : Set (Space 11)}
    (hA_meas : NullMeasurableSet A volume) (hA_avoid : IsUnitDistanceAvoiding A) :
    upperCubeDensity A ≤ (3333 : ℝ) / 5000000 :=
  Dim11.upperCubeDensity_le_3333_div_5000000 hA_meas hA_avoid

theorem unitDistanceSupremeDensity_dim11_le_3333_div_5000000 :
    unitDistanceSupremeDensity 11 ≤ (3333 : ℝ) / 5000000 :=
  Dim11.unitDistanceSupremeDensity_le_3333_div_5000000

theorem not_exists_measurableUnitDistanceColoring_dim11_of_lt_1501 {k : ℕ} (hk : k < 1501) :
    ¬ ∃ c : Space 11 → Fin k, IsMeasurableUnitDistanceColoring k c :=
  Dim11.not_exists_measurableUnitDistanceColoring_of_lt_1501 hk

theorem measurableChromaticNumber_dim11_ge_1501 :
    1501 ≤ measurableChromaticNumber 11 :=
  Dim11.measurableChromaticNumber_ge_1501

end UnitDistanceDensity7D11D
