/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SetTheory.HeightCoheight
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizedExt
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CanonicalModuleDepth
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.Tags.Attribute
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunction
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DimensionFunctionScheme
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexIso
import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# The stalks of a dualizing complex

The stalk of a dualizing complex of a locally Noetherian scheme at a point is a dualizing complex of
the local ring.

## Main results

* `DCAG.Duality.IsDualizingComplex.stalk`: the statement above.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A87, 0A7G.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.DerivedCategoryComparisons

attribute [local instance] HasDerivedCategory.standard

universe w u

namespace DCAG.Duality

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), stalks: the stalk of a dualizing complex at
a point is a dualizing complex of the local ring.

Source statement: "The stalk of a dualizing complex at a point is a dualizing complex of the local
ring."

Over an affine open neighbourhood the complex comes from a dualizing
complex of the ring of sections, its stalk is the localization of the latter (AxiomMath's
`DCAG.Duality.nonempty_derivedStalkOfComplex_iso_extendScalars`), and a localization of a
dualizing complex is dualizing ([Stacks, Tag 0A7G]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, stalks)"]
theorem IsDualizingComplex.stalk {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K)
    (x : X) : Dualizing.IsDualizingComplex ((modulesStalkFunctor x).mapDerivedCategory.obj K) := by
  obtain ⟨-, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨ω, hω, e⟩ := hK U hU
  let g := affineGermRingHom hU x hx
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := g.toAlgebra
  have := isLocalization_affineGermRingHom hU x hx
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} g) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr
        (IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl))
  let e₀ := DerivedCategory.Q.objObjPreimageIso K
  obtain ⟨d⟩ := nonempty_derivedStalkOfComplex_iso_extendScalars _ ⟨e₀⟩ hU x hx ω e
  exact (Dualizing.isDualizingComplex_extendScalars_of_isLocalization
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl ω hω).of_iso
    (d.symm ≪≫ ((modulesStalkFunctor x).mapDerivedCategoryFactors.app _).symm ≪≫
      (modulesStalkFunctor x).mapDerivedCategory.mapIso e₀)

end DCAG.Duality
