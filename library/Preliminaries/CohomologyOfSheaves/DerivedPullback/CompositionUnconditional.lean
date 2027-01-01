/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/CompositionUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Composition
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional

/-!
# The composition isomorphism of derived pullbacks

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. The canonical comparison
`Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*` is an isomorphism, since the K-flat complexes are resolving classes for
the three pullbacks.

## Main definitions

* `DCAG.DerivedPullback.Composition.derivedPullbackCompComparisonCanonical`: the comparison
  `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*`.
* `DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical`: the resulting isomorphism.

## Main results

* `DCAG.DerivedPullback.Composition.isKFlat_pullback`: degreewise pullback preserves K-flat
  complexes.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction

namespace DCAG.DerivedPullback.Composition

universe w₁ w₂ w₃ u

noncomputable section

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Degreewise pullback along `g` carries K-flat complexes on `Z` to K-flat complexes on `Y`. See
[Stacks, Tag 06YC]. -/
theorem isKFlat_pullback (K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ))
    (hK : DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Z K) :
    DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y
      (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) :=
  DCAG.SheafOfModules.KFlatPullback.kFlat_pullback g K.as hK

section

variable [HasDerivedCategory.{w₁} (ModuleSheaves X)] [HasDerivedCategory.{w₂} (ModuleSheaves Y)]
  [HasDerivedCategory.{w₃} (ModuleSheaves Z)]

/-- The canonical comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*`. It is reducible since it only abbreviates
`derivedPullbackCompComparison` at the chosen derived pullbacks. -/
abbrev derivedPullbackCompComparisonCanonical :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g ⋙
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ⟶
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f ≫ g) :=
  derivedPullbackCompComparison f g
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f ≫ g))
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison g)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison (f ≫ g))

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` for morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of ringed
spaces. See [Stacks, Tag 0D5S]. -/
@[stacks 0D5S]
def derivedPullbackCompIsoCanonical :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g ⋙
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f ≫ g) :=
  derivedPullbackCompIso f g (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback (f ≫ g))
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison g)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison (f ≫ g))
    (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Z)
      (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y)
    (DCAG.Cohomology.KFlatDerivedPullback.hasResolutions_isKFlat Z)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackInvertsQuasiIso_isKFlat (f ≫ g))
    (isKFlat_pullback g)
    (DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_isKFlat g)
    (DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_isKFlat f)

/-- The underlying map of `derivedPullbackCompIsoCanonical` is the canonical comparison. -/
@[simp]
theorem derivedPullbackCompIsoCanonical_hom :
    (derivedPullbackCompIsoCanonical f g).hom = derivedPullbackCompComparisonCanonical f g :=
  rfl

end

end

end DCAG.DerivedPullback.Composition

end
