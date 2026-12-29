/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleToposPushforwardSingleUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleUnitTransport

/-!
# The map `(f_*M)[0] ⟶ Rf_*(M[0])` in the spelling of the small étale ringed topoi

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `φ` the morphism of small étale ringed
topoi of `f`. The total right derived direct image `Rφ_*` of the ringed topoi comes with its unit
`φ_* ⟶ Rφ_*` on homotopy categories. Read at complexes in degree `0`, the unit is the canonical
map `(φ_*M)[0] ⟶ Rφ_*(M[0])`, `DCAG.DerivedFunctor.singleUnit`. This file records that map
for the modules of the ringed topos `AlgebraicGeometry.Space.smallEtaleRingedTopos X`, the
spelling in which the generic derived direct image of ringed topoi is stated. It compares the
map with the canonical map `AlgebraicGeometry.Space.modulePushforwardSingleToDerived` of the
site spelling, and deduces that the map is invertible for an affine `f` and a quasi-coherent `M`
(Stacks 073H).

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleToposPushforwardSingleUnit`: the map
  `(φ_*M)[0] ⟶ Rφ_*(M[0])`, natural in `M`.

## Main results

All in the namespace `AlgebraicGeometry.Space`:

* `modulePushforwardSingleToDerived_eq_comp_smallEtaleToposPushforwardSingleUnit`,
  `smallEtaleToposPushforwardSingleUnit_eq_comp_modulePushforwardSingleToDerived`: the comparison
  with the site spelling, as natural transformations.

## Implementation notes

The modules of the small étale ringed site and those of the small étale ringed topos are the
same category in two spellings. The two direct images of modules are equal, but not
definitionally (`AlgebraicGeometry.Space.pushforwardModules_eq_modulePushforward`). The
comparison is therefore stated between natural transformations. A component is obtained
from it by `NatTrans.congr_app`, at an object shared by both sides. Comparing components of
differently spelled terms directly is much more expensive for the kernel.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy)

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] HasDerivedCategory.standard SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- The canonical map `(f_*M)[0] ⟶ RF(M[0])` of a right derived functor `RF` of the direct image
of modules, with unit `α`, is `DCAG.DerivedFunctor.singleUnit` of the direct image. -/
theorem modulePushforwardSingleToRightDerived_eq_singleUnit (f : X ⟶ Y)
    (RF : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF) :
    modulePushforwardSingleToRightDerived B S hS f RF α =
      DCAG.DerivedFunctor.singleUnit (modulePushforward B S hS f) RF α := by
  ext M
  simp [modulePushforwardSingleToRightDerived, DCAG.DerivedFunctor.singleUnit]

/-- **The canonical map `(φ_*M)[0] ⟶ Rφ_*(M[0])`** for the morphism `φ` of small étale ringed
topoi of `f`: the unit of the total right derived direct image `Rφ_*`, read at the complexes in
degree `0` (`DCAG.DerivedFunctor.singleUnit`). -/
def smallEtaleToposPushforwardSingleUnit (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).pushforwardModules ⋙ DerivedCategory.singleFunctor _ 0 ⟶
      DerivedCategory.singleFunctor _ 0 ⋙
        derivedPushforward (X := smallEtaleRingedTopos B S hS X)
          (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f) :=
  DCAG.DerivedFunctor.singleUnit _ _
    ((pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS f)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS X).O)) (ComplexShape.up ℤ)))

/-- `AlgebraicGeometry.Space.smallEtaleToposPushforwardSingleUnit` is the identification
`φ_* ⋙ [0] ≅ f_* ⋙ [0]` followed by the canonical map
`AlgebraicGeometry.Space.modulePushforwardSingleToDerived` of the site spelling. -/
theorem smallEtaleToposPushforwardSingleUnit_eq_comp_modulePushforwardSingleToDerived
    (f : X ⟶ Y) :
    smallEtaleToposPushforwardSingleUnit B S hS f =
      (Functor.isoWhiskerRight (eqToIso (pushforwardModules_eq_modulePushforward B S hS f))
          (DerivedCategory.singleFunctor _ 0)).hom ≫ modulePushforwardSingleToDerived B S hS f :=
  (DCAG.DerivedFunctor.singleUnit_eq_comp_eqToHom (modulePushforward B S hS f)
      (smallEtaleRingedToposHom B S hS f).pushforwardModules
      (hw₂ := additive_smallEtaleRingedToposHom_pushforwardModules B S hS f)
      (pushforwardModules_eq_modulePushforward B S hS f) _ _ _).trans
    (congrArg (_ ≫ ·) (modulePushforwardSingleToRightDerived_eq_singleUnit B S hS f _ _).symm)

end AlgebraicGeometry.Space
