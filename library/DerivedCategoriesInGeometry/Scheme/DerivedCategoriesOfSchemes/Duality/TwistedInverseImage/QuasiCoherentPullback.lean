/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/QuasiCoherentPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Exactness
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.QuasiCoherentAdjoint
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasquePushforwardVanishing
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import Preliminaries.DerivedCategories.RightAdjointCoproducts
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.Descent.QuasiCoherent.Effective

/-!
# Derived inverse and direct image on complexes with quasi-coherent cohomology

Let `f : X ⟶ Y` be a morphism of schemes. If `Lf^*` and `Rf_*` preserve quasi-coherent cohomology,
then the adjunction `Lf^* ⊣ Rf_*` restricts to `D_QCoh(𝒪_Y)` and `D_QCoh(𝒪_X)`.

## Main definitions

* `DCAG.Duality.derivedPullback`, `DCAG.Duality.derivedAdjunction`: the functor `Lf^*` and the
  adjunction.
* `DCAG.Duality.quasiCoherentDerivedPullback`, `DCAG.Duality.quasiCoherentDerivedAdjunction`: their
  restrictions.

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

-- The locally small derived categories of sheaves of modules and of `𝒪_X`-modules.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-! ### Derived pullback of sheaves of modules on schemes -/

/-- The functor `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)`. -/
abbrev derivedPullback : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom

/-- The adjunction `Lf^* ⊣ Rf_*`. -/
def derivedAdjunction : derivedPullback f ⊣ derivedPushforward f :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f.toLRSHom.toShHom

/-! ### The restriction of `Lf^*` to quasi-coherent cohomology -/

variable (hpull : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPullback f).obj K.obj)).IsQuasicoherent)

/-- The functor `Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)`, if `Lf^*` preserves quasi-coherent cohomology.
-/
abbrev quasiCoherentDerivedPullback :
    quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPullback f) hpull

/-- The restriction of `Lf^*` commutes with the inclusions. -/
abbrev quasiCoherentDerivedPullbackCompιIso :
    quasiCoherentDerivedPullback f hpull ⋙
        (DerivedCategoryB.derivedCategoryB (A := X.Modules)
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
      (DerivedCategoryB.derivedCategoryB (A := Y.Modules)
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).ι ⋙ derivedPullback f :=
  (DerivedCategoryB.derivedCategoryB (A := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).liftCompιIso _ hpull

/-! ### The restricted adjunction -/

variable (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)

/-- The adjunction `Lf^* ⊣ Rf_*` between `D_QCoh(𝒪_Y)` and `D_QCoh(𝒪_X)`. -/
def quasiCoherentDerivedAdjunction :
    quasiCoherentDerivedPullback f hpull ⊣ quasiCoherentDerivedPushforward f hpush :=
  Adjunction.restrictFullyFaithful (derivedAdjunction f)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (quasiCoherentDerivedPullbackCompιIso f hpull).symm
    (DerivedPushforward.quasiCoherentDerivedPushforwardCompιIso f hpush).symm

/-- The restriction of `Lf^*` commutes with shifts. -/
@[instance_reducible]
def commShiftQuasiCoherentDerivedPullback :
    (quasiCoherentDerivedPullback f hpull).CommShift ℤ :=
  (quasiCoherentDerivedAdjunction f hpull hpush).leftAdjointCommShift ℤ

end DCAG.Duality

end
