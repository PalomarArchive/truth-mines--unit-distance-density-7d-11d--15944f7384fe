module

public import UnitDistanceDensity7D11D.Dim7.Defs

/-!
# Compact Distance-Gap Thickening and Periodic Torus Embedding in `ℝ⁷`

This module instantiates the dimension-generic periodization layer from
`UnitDistanceDensity7D11D.Core.EuclideanPeriodization` at dimension `d = 7`.
-/

@[expose] public section

set_option autoImplicit false

namespace UnitDistanceDensity7D11D.Dim7

noncomputable section

open scoped UnitDistanceDensity7D11D.Core.EuclideanPeriodization
open MeasureTheory Set Topology

/-- Quotient projection `ℝ⁷ → (ℝ / ℤ)⁷` from `Space7` to `UnitAddTorus (Fin 7)`. -/
abbrev torusProj (x : Space7) : UnitAddTorus (Fin 7) :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.torusProj x

@[simp]
theorem torusProj_apply (x : Space7) (i : Fin 7) :
    torusProj x i = ((x i : ℝ) : UnitAddCircle) := rfl

@[simp]
theorem torusProj_zero : torusProj 0 = 0 :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.torusProj_zero 7

theorem torusProj_add (x y : Space7) : torusProj (x + y) = torusProj x + torusProj y :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.torusProj_add x y

theorem torusProj_sub (x y : Space7) : torusProj (x - y) = torusProj x - torusProj y :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.torusProj_sub x y

theorem continuous_torusProj : Continuous torusProj :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.continuous_torusProj 7

theorem exists_thickened_unit_distance_gap {K : Set Space7}
    (hK_comp : IsCompact K) (hK_avoid : IsUnitDistanceAvoiding K) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ ⦃x : Space7⦄, x ∈ K → ∀ ⦃y : Space7⦄, y ∈ K →
        dist x y ∉ Set.Ioo (1 - η) (1 + η) :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.exists_thickened_unit_distance_gap hK_comp hK_avoid

abbrev scaledTorusSet (L : ℝ) (K : Set Space7) : Set (UnitAddTorus (Fin 7)) :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.scaledTorusSet L K

theorem isCompact_scaledTorusSet (L : ℝ) {K : Set Space7} (hK : IsCompact K) :
    IsCompact (scaledTorusSet L K) :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.isCompact_scaledTorusSet L hK

theorem measurableSet_scaledTorusSet (L : ℝ) {K : Set Space7} (hK : IsCompact K) :
    MeasurableSet (scaledTorusSet L K) :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.measurableSet_scaledTorusSet L hK

theorem mem_scaledTorusSet_iff_on_Ioc {L : ℝ} (hL : 0 < L) {K : Set Space7}
    (hK_cube : K ⊆ centeredCube L) {y : Fin 7 → ℝ}
    (hy : ∀ i : Fin 7, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    ((fun i : Fin 7 => (y i : UnitAddCircle)) ∈ scaledTorusSet L K) ↔
      WithLp.toLp 2 ((L + 2) • y) ∈ K :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.mem_scaledTorusSet_iff_on_Ioc hL hK_cube hy

theorem integral_indicator_scaledTorusSet {L : ℝ} (hL : 0 < L) {K : Set Space7}
    (hK_comp : IsCompact K) (hK_cube : K ⊆ centeredCube L) :
    (∫ u : UnitAddTorus (Fin 7), (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) u) =
      (volume K).toReal / (L + 2) ^ 7 :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.integral_indicator_scaledTorusSet hL hK_comp hK_cube

theorem abs_coord_le_norm (h : Space7) (i : Fin 7) : |h i| ≤ ‖h‖ :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.abs_coord_le_norm h i

theorem scaledTorusSet_disjoint_shift {L η : ℝ} (hL : 0 < L) (hη : η < 1 / 2)
    {K : Set Space7} (hK_cube : K ⊆ centeredCube L)
    (hK_gap : ∀ ⦃x : Space7⦄, x ∈ K → ∀ ⦃y : Space7⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {h : Space7} (hh : ‖h‖ ∈ Set.Ioo (1 - η) (1 + η))
    {u : UnitAddTorus (Fin 7)} (hu : u ∈ scaledTorusSet L K) :
    u + torusProj ((L + 2)⁻¹ • h) ∉ scaledTorusSet L K :=
  UnitDistanceDensity7D11D.Core.EuclideanPeriodization.scaledTorusSet_disjoint_shift
    hL hη hK_cube hK_gap hh hu

end

end UnitDistanceDensity7D11D.Dim7
