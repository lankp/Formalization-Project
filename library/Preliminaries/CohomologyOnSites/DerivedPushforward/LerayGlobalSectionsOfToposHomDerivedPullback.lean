/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/LerayGlobalSectionsOfToposHomDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackStructureSheaf
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackTopos
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSectionsGeneral
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit

/-!
# The Leray comparison for global sections along a morphism of ringed topoi

For a morphism `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` of ringed topoi in the sense of Stacks 01D3,
with objects in any universe, the derived global sections of `Rf_*K` are the derived global
sections of `K`: `RΓ(D, Rf_*K) ≅ RΓ(C, K)` for unbounded `K`, as for a morphism of ringed sites
in `LerayForUnboundedGlobalSectionsGeneral.lean`.

## References

* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open DCAG.Cohomology.SiteModules
open CochainComplex.HomComplex

universe u c

/-! ### The chain for a morphism of ringed topoi -/

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

open DCAG.Cohomology.DerivedPushforward
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)

attribute [local instance 10000] HasDerivedCategory.standard

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X Y : RingedTopos.{u, c, u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  [IsGrothendieckAbelian.{u}
    (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)))]
  (f : RingedToposHom X Y)

omit [IsGrothendieckAbelian.{u}
    (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)))] in
/-- **The comparison `Lf^* ⟶ f^*` is invertible at `O_D[0]`** along a morphism of ringed topoi:
`O_D[0]` is K-flat with flat terms (Stacks 06YY). -/
theorem isIso_derivedPullbackComparison_app_single_unit :
    IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient
        (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O)))
        (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor
          (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O))) 0).obj
          (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O)))))) :=
  isIso_derivedPullbackComparison_app f (IsKFlat (Y := Y)) (hasResolutions_isKFlat (Y := Y))
    (pullbackInvertsQuasiIso_isKFlat f) _
    ⟨DCAG.SheafOfModules.isKFlat_single_unit Y.O, isFlat_single_unit_X⟩

end DCAG.Cohomology.DerivedPullbackOfToposHom

namespace DCAG.Cohomology.LerayUnbounded

/-! ### Global sections along a morphism of ringed topoi -/

section ToposHom

open DCAG.Cohomology.DerivedPushforward DCAG.Cohomology.DerivedPullbackOfToposHom

attribute [local instance 10000] HasDerivedCategory.standard

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

end ToposHom

end DCAG.Cohomology.LerayUnbounded

end
