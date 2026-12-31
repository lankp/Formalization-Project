/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/UniformBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardBounds
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.DirectSums
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.SeparatedCover
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomological dimension of derived pushforward

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y` quasi-compact.
There is an integer `N` such that `Rf_*` maps objects with quasi-coherent cohomology in degrees
`≤ b` to objects with cohomology in degrees `≤ b + N`.

## Main results

* `DCAG.Duality.exists_isLE_derivedPushforward_obj`

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

attribute [local instance 2000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes with `Y`
quasi-compact. There is an integer `N` such that, for `E` with quasi-coherent cohomology in degrees
`≤ b`, `Rf_*E` has cohomology only in degrees `≤ b + N`. -/
@[stacks 08D5 "part (2)"]
theorem exists_isLE_derivedPushforward_obj [QuasiCompact f] [QuasiSeparated f]
    [CompactSpace Y] :
    ∃ N : ℤ, ∀ E : DerivedCategory X.Modules,
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent) →
      ∀ b : ℤ, E.IsLE b → ((derivedPushforward f).obj E).IsLE (b + N) :=
  let ⟨N, hN⟩ := AlgebraicGeometry.exists_isLE_derivedPushforward_obj f
  ⟨N, hN⟩

end DCAG.Duality

end
