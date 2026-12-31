/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionLocalRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.PropertiesOfSchemes.Dimension

/-!
# The dimension of an algebraic space and its local rings

## Main results

* `AlgebraicGeometry.Space.dimension_eq_iSup_localRingDimension`: the dimension of an algebraic
  space is the supremum of the dimensions of its local rings.

## References

* [Stacks Project, Tag 0BAN](https://stacks.math.columbia.edu/tag/0BAN)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

/-- The dimension of an algebraic space is the supremum of the dimensions of its local rings. -/
@[stacks 0BAN "the dimension of the space is the supremum over its local rings"]
theorem dimension_eq_iSup_localRingDimension (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    dimension B S hS F hF =
      ⨆ x : points B S hS F, (localRingDimension B S hS x : WithBot ℕ∞) := by
  obtain ⟨U, a, hsurj, ha⟩ := hF.exists_atlas
  have hsurjPoints : Function.Surjective (pointsMap B S hS (yoneda.obj U) a) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).mp hsurj
  have key (φ : points B S hS F → WithBot ℕ∞)
      (ψ : (BigFppfOver.toScheme B S hS).obj U → WithBot ℕ∞)
      (hcompat : ∀ y : points B S hS (yoneda.obj U), ψ (pointsToScheme B S hS U y) =
        φ (pointsMap B S hS (yoneda.obj U) a y)) :
      (⨆ x : points B S hS F, φ x) =
        ⨆ u : (BigFppfOver.toScheme B S hS).obj U, ψ u :=
    (hsurjPoints.iSup_congr _ fun _ ↦ rfl).symm.trans
      ((surjective_pointsToScheme B S hS U).iSup_congr _ hcompat)
  have hdim : dimension B S hS F hF =
      topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) := by
    rw [dimension, key (dimensionAtPoint B S hS F hF)
      (topologicalKrullDimAt ((BigFppfOver.toScheme B S hS).obj U))
      fun y ↦ Quot.inductionOn y fun q ↦
        (dimensionAtPoint_eq_of_etale_chart B S hS F hF _ U a ha q rfl).symm]
    exact
      (topologicalKrullDim_eq_iSup_topologicalKrullDimAt
        ((BigFppfOver.toScheme B S hS).obj U)).symm
  have hlocal : (⨆ x : points B S hS F, (localRingDimension B S hS x : WithBot ℕ∞)) =
      topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) := by
    rw [key (fun x ↦ (localRingDimension B S hS x : WithBot ℕ∞))
      (fun u ↦ ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u))
      fun y ↦ (localRingDimension_eq_of_chartPoint B S hS hF U a ha _ _
        (chartPoint_pointsToScheme B S hS U a y)).symm]
    exact (topologicalKrullDim_eq_iSup_krullDimOfRing_stalk _).symm
  rw [hdim, hlocal]

end AlgebraicGeometry.Space
