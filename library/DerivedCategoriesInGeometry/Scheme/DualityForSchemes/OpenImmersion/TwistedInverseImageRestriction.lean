/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/TwistedInverseImageRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChange

/-!
# Restriction of the twisted inverse image to opens

Let `f : X ⟶ Y` be a morphism of schemes, `j : V ⟶ Y` an open immersion and `f' : U ⟶ V`,
`j' : U ⟶ X` the base changes. For the twisted inverse images `a` of `f` and `a'` of `f'`, this file
constructs `(j')^* ∘ a ⟶ a' ∘ j^*` [Stacks, Tag 0A9L], where `j^*` is restriction on the
quasi-coherent derived categories.

## Main definitions

* `DCAG.Duality.OpenImmersion.quasiCoherentDerivedRestrict`: `j^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_V)`.
* `DCAG.Duality.OpenImmersion.quasiCoherentDerivedRestrictAdjunction`: the adjunction `j^* ⊣ Rj_*`.
* `DCAG.Duality.OpenImmersion.twistedInverseImageRestrictionMap`: the transformation of
  [Stacks, Tag 0A9L].

## References

* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
-/

-- The locally small model of `D(𝒪_X)`, not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w u

namespace DCAG.Duality.OpenImmersion

section Restriction

variable {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} V.Modules] [HasDerivedCategory.{w} Y.Modules]
  (hres : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((derivedRestrict j).obj K.obj)).IsQuasicoherent)
  (hpush : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((DCAG.Duality.derivedPushforward j).obj K.obj)).IsQuasicoherent)

/-- Restriction `j^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_V)` along an open immersion that preserves
quasi-coherence of the cohomology sheaves. -/
abbrev quasiCoherentDerivedRestrict :
    quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory V :=
  liftDerivedRestrict j _ _ hres

/-- The adjunction `j^* ⊣ Rj_*` on the quasi-coherent derived categories. -/
abbrev quasiCoherentDerivedRestrictAdjunction :
    quasiCoherentDerivedRestrict j hres ⊣ DCAG.Duality.quasiCoherentDerivedPushforward j hpush :=
  liftDerivedRestrictPushforwardAdjunction j _ _ hres hpush

end Restriction

section BaseChange

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j'] [IsOpenImmersion j]
  (hpushj' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DCAG.Duality.derivedPushforward j').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((DCAG.Duality.derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((DCAG.Duality.derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushj : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((DCAG.Duality.derivedPushforward j).obj K.obj)).IsQuasicoherent)
  (hresj : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((derivedRestrict j).obj K.obj)).IsQuasicoherent)
  (hresj' : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor U.Modules i).obj
      ((derivedRestrict j').obj K.obj)).IsQuasicoherent)
  [(DCAG.Duality.quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
  [(DCAG.Duality.quasiCoherentDerivedPushforward f' hpushf').IsLeftAdjoint]

/-- The transformation `(j')^* ∘ a ⟶ a' ∘ j^*` of [Stacks, Tag 0A9L], for the twisted inverse images
`a` of `f` and `a'` of `f'`: the unit of `j^* ⊣ Rj_*`, the inverse of `ξ : Rj'_* ∘ a' ⟶ a ∘ Rj_*`,
and the counit of `(j')^* ⊣ Rj'_*`. -/
def twistedInverseImageRestrictionMap (sq : IsPullback j' f' f j)
    [IsIso (DCAG.Duality.twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf
      hpushf' hpushj sq)] :
    DCAG.Duality.twistedInverseImage f hpushf ⋙ quasiCoherentDerivedRestrict j' hresj' ⟶
      quasiCoherentDerivedRestrict j hresj ⋙ DCAG.Duality.twistedInverseImage f' hpushf' :=
  let a := DCAG.Duality.twistedInverseImage f hpushf
  let a' := DCAG.Duality.twistedInverseImage f' hpushf'
  let L := quasiCoherentDerivedRestrict j hresj
  let L' := quasiCoherentDerivedRestrict j' hresj'
  let R := DCAG.Duality.quasiCoherentDerivedPushforward j hpushj
  let R' := DCAG.Duality.quasiCoherentDerivedPushforward j' hpushj'
  let adjj := quasiCoherentDerivedRestrictAdjunction j hresj hpushj
  let adjj' := quasiCoherentDerivedRestrictAdjunction j' hresj' hpushj'
  let ξ := DCAG.Duality.twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf
    hpushf' hpushj sq
  Functor.whiskerRight (a.leftUnitor.inv ≫ Functor.whiskerRight adjj.unit a) L' ≫
    Functor.whiskerRight ((Functor.associator L R a).hom ≫
      Functor.whiskerLeft L (inv ξ) ≫ (Functor.associator L a' R').inv) L' ≫
    (Functor.associator (L ⋙ a') R' L').hom ≫
      Functor.whiskerLeft (L ⋙ a') adjj'.counit ≫ (L ⋙ a').rightUnitor.hom

end BaseChange

end DCAG.Duality.OpenImmersion

end
