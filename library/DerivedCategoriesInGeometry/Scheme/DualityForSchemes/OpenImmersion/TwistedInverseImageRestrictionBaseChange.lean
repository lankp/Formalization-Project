/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/TwistedInverseImageRestrictionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.UnboundedDerivedPushforward
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.AffineComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestrictionConjugate
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestrictionSupport
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion

/-!
# Base change of the twisted inverse image to an open

Let `f : X ⟶ Y` be a morphism of schemes, `j : V ⟶ Y` an open immersion and `f' : U ⟶ V`,
`j' : U ⟶ X` the base changes. For the twisted inverse images `a` of `f` and `a'` of `f'`, the
transformation `ξ : Rj'_* ∘ a' ⟶ a ∘ Rj_*` is invertible [Stacks, Tag 0A9K], because
`Rf_* ⋙ j^* ⟶ (j')^* ⋙ Rf'_*` is [Stacks, Tag 08FE].

## Main definitions

* `DCAG.Duality.OpenImmersion.derivedPushforwardRestrictSquareIso`: `Rf_* ⋙ j^* ≅ (j')^* ⋙ Rf'_*` on
  the derived categories.
* `DCAG.Duality.OpenImmersion.quasiCoherentDerivedPushforwardRestrictSquareIso`: the same on the
  quasi-coherent derived categories.

## Main results

* `DCAG.Duality.OpenImmersion.isIso_quasiCoherentDerivedRestrictBaseChangeSquare`: the canonical
  comparison `Rf_* ⋙ j^* ⟶ (j')^* ⋙ Rf'_*` is invertible.
* `DCAG.Duality.OpenImmersion.isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion`:
  `ξ` is invertible.

## References

* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 0A9K](https://stacks.math.columbia.edu/tag/0A9K)
-/

-- The locally small models of `D(𝒪_X)`, for sheaves on a site and for schemes.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.Duality.OpenImmersion

section RightDerived

variable {V Y : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j]

/-- Pullback and restriction along an open immersion agree on homotopy categories. -/
def restrictPullbackMapHomotopyIso :
    (Scheme.Modules.pullback j).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (restrictFunctor j).mapHomotopyCategory (ComplexShape.up ℤ) where
  hom := (restrictFunctorIsoPullback j).inv.mapHomotopyCategory (ComplexShape.up ℤ)
  inv := (restrictFunctorIsoPullback j).hom.mapHomotopyCategory (ComplexShape.up ℤ)
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp]
    simp
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp]
    simp

/-- The comparison `Qh ⋙ j^* ≅ K(j^*) ⋙ Qh`, with pullback of modules on the right. -/
def derivedRestrictFactorsQh :
    DerivedCategory.Qh ⋙ derivedRestrict j ≅
      (Scheme.Modules.pullback j).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh :=
  (restrictFunctor j).mapDerivedCategoryFactorsh ≪≫
    (Functor.isoWhiskerRight (restrictPullbackMapHomotopyIso j) DerivedCategory.Qh).symm

/-- Restriction along an open immersion is a right derived functor of pullback on homotopy
categories. -/
instance derivedRestrict_isRightDerivedFunctor :
    (derivedRestrict j).IsRightDerivedFunctor (derivedRestrictFactorsQh j).inv
      (HomotopyCategory.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ (derivedRestrictFactorsQh j)

end RightDerived

section Square

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j'] [IsOpenImmersion j]

/-- For a cartesian square with `j` an open immersion, `Rf_* ⋙ j^* ≅ (j')^* ⋙ Rf'_*`
[Stacks, Tag 08FE]. -/
def derivedPushforwardRestrictSquareIso (sq : IsPullback j' f' f j) :
    DCAG.Duality.derivedPushforward f ⋙ derivedRestrict j ≅
      derivedRestrict j' ⋙ DCAG.Duality.derivedPushforward f' :=
  @DCAG.Cohomology.derivedPushforwardRestrictIso.{u} _ _ _ _
    f.toLRSHom.toShHom j'.toLRSHom.toShHom j.toLRSHom.toShHom f'.toLRSHom.toShHom
    inferInstance inferInstance
    (AlgebraicGeometry.isPullback_toShHom_of_isOpenImmersion j' f' f j sq)
    _ _ _ _
    (DCAG.Duality.derivedPushforward f) (DCAG.Duality.derivedPushforward f')
    (derivedRestrict j') (derivedRestrict j)
    (AlgebraicGeometry.RingedSpace.derivedPushforwardUnit f.toLRSHom.toShHom)
    (AlgebraicGeometry.RingedSpace.derivedPushforwardUnit f'.toLRSHom.toShHom)
    (derivedRestrictFactorsQh j').inv (derivedRestrictFactorsQh j).inv
    (AlgebraicGeometry.RingedSpace.derivedPushforward_isRightDerivedFunctor f.toLRSHom.toShHom)
    (AlgebraicGeometry.RingedSpace.derivedPushforward_isRightDerivedFunctor f'.toLRSHom.toShHom)
    (derivedRestrict_isRightDerivedFunctor j') (derivedRestrict_isRightDerivedFunctor j)

variable
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((DCAG.Duality.derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((DCAG.Duality.derivedPushforward f').obj K.obj)).IsQuasicoherent)

/-- For a cartesian square with `j` an open immersion, `Rf_* ⋙ j^* ≅ (j')^* ⋙ Rf'_*` on the
quasi-coherent derived categories. -/
def quasiCoherentDerivedPushforwardRestrictSquareIso (sq : IsPullback j' f' f j) :
    DCAG.Duality.quasiCoherentDerivedPushforward f hpushf ⋙
        quasiCoherentDerivedRestrict j
          (fun K i ↦ derivedCategoryB_derivedRestrict j K.obj K.property i) ≅
      quasiCoherentDerivedRestrict j'
          (fun K i ↦ derivedCategoryB_derivedRestrict j' K.obj K.property i) ⋙
        DCAG.Duality.quasiCoherentDerivedPushforward f' hpushf' :=
  NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _
      ((derivedPushforwardRestrictSquareIso j' f' f j sq).app K.obj))
    (fun e ↦ ObjectProperty.hom_ext _
      ((derivedPushforwardRestrictSquareIso j' f' f j sq).hom.naturality e.hom))

end Square

section Abstract

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
  {H : C ⥤ C'} {I : C' ⥤ C} {J : D ⥤ D'} {W : D' ⥤ D}

/-- A 2-square `β` of right adjoints is invertible if its mate across `h : H ⊣ I` and `jj : J ⊣ W`
is, provided that the counits of `h` and `jj` are invertible and the square commutes up to some
isomorphism. -/
private theorem isIso_twoSquare_of_isIso_mateEquiv (a : L ⊣ R) (b : L' ⊣ R') (h : H ⊣ I)
    (jj : J ⊣ W) [IsIso h.counit] [IsIso jj.counit] (e : R ⋙ H ≅ J ⋙ R')
    (β : TwoSquare R J H R') [IsIso (mateEquiv jj h β)] :
    IsIso β := by
  have hβ : mateEquiv a b ((mateEquiv a b).symm β) = β := Equiv.apply_symm_apply _ _
  have hiter := iterated_mateEquiv_conjugateEquiv a b h jj ((mateEquiv a b).symm β)
  rw [hβ] at hiter
  have : IsIso (conjugateEquiv (a.comp jj) (h.comp b) ((mateEquiv a b).symm β)) := by
    rw [← hiter]
    infer_instance
  have : IsIso ((mateEquiv a b).symm β) :=
    conjugateEquiv_of_iso (a.comp jj) (h.comp b) _
  have happ : ∀ A, IsIso ((mateEquiv a b ((mateEquiv a b).symm β)).app A) := fun A ↦
    CategoryTheory.isIso_mateEquiv_app_of_isIso_counit a b h jj _ e A
  rw [hβ] at happ
  have : ∀ A, IsIso (β.app A) := happ
  exact NatIso.isIso_of_isIso_app _

end Abstract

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

/-- The counit of `j^* ⊣ Rj_*` on the quasi-coherent derived categories is invertible. -/
private theorem isIso_counit_quasiCoherentDerivedRestrictAdjunction {V Y : Scheme.{u}}
    (j : V ⟶ Y) [IsOpenImmersion j]
    (hpushj : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((DCAG.Duality.derivedPushforward j).obj K.obj)).IsQuasicoherent) :
    IsIso (quasiCoherentDerivedRestrictAdjunction j
      (fun K i ↦ derivedCategoryB_derivedRestrict j K.obj K.property i) hpushj).counit :=
  NatIso.isIso_of_isIso_app _

/-- The canonical comparison `(Rf_* K)|_V ⟶ Rf'_* (K|_U)` on the quasi-coherent derived categories
is invertible. -/
@[stacks 08FE "for the canonical comparison on quasi-coherent derived categories"]
theorem isIso_quasiCoherentDerivedRestrictBaseChangeSquare (sq : IsPullback j' f' f j) :
    IsIso (quasiCoherentDerivedRestrictBaseChangeSquare j' f' f j hpushj' hpushf hpushf' hpushj
      (fun K i ↦ derivedCategoryB_derivedRestrict j K.obj K.property i)
      (fun K i ↦ derivedCategoryB_derivedRestrict j' K.obj K.property i) sq.w) := by
  have := isIso_counit_quasiCoherentDerivedRestrictAdjunction j hpushj
  have := isIso_counit_quasiCoherentDerivedRestrictAdjunction j' hpushj'
  have : IsIso (mateEquiv
      (quasiCoherentDerivedRestrictAdjunction j'
        (fun K i ↦ derivedCategoryB_derivedRestrict j' K.obj K.property i) hpushj')
      (quasiCoherentDerivedRestrictAdjunction j
        (fun K i ↦ derivedCategoryB_derivedRestrict j K.obj K.property i) hpushj)
      (TwoSquare.mk _ _ _ _ (quasiCoherentDerivedRestrictBaseChangeSquare j' f' f j hpushj'
        hpushf hpushf' hpushj
        (fun K i ↦ derivedCategoryB_derivedRestrict j K.obj K.property i)
        (fun K i ↦ derivedCategoryB_derivedRestrict j' K.obj K.property i) sq.w))) := by
    rw [mateEquiv_quasiCoherentDerivedRestrictBaseChangeSquare]
    infer_instance
  exact isIso_twoSquare_of_isIso_mateEquiv
    (DCAG.Duality.quasiCoherentDerivedAdjunction f
      (DCAG.Duality.isQuasicoherent_homology_derivedPullback' f) hpushf)
    (DCAG.Duality.quasiCoherentDerivedAdjunction f'
      (DCAG.Duality.isQuasicoherent_homology_derivedPullback' f') hpushf')
    (quasiCoherentDerivedRestrictAdjunction j
      (fun K i ↦ derivedCategoryB_derivedRestrict j K.obj K.property i) hpushj)
    (quasiCoherentDerivedRestrictAdjunction j'
      (fun K i ↦ derivedCategoryB_derivedRestrict j' K.obj K.property i) hpushj')
    (quasiCoherentDerivedPushforwardRestrictSquareIso j' f' f j hpushf hpushf' sq) _

/-- For a cartesian square with `j` an open immersion, the transformation
`ξ : Rj'_* ∘ a' ⟶ a ∘ Rj_*` is invertible. -/
@[stacks 0A9K "for an open immersion as base change morphism"]
theorem isIso_twistedInverseImagePushforwardBaseChange_of_isOpenImmersion
    [(DCAG.Duality.quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
    [(DCAG.Duality.quasiCoherentDerivedPushforward f' hpushf').IsLeftAdjoint]
    (sq : IsPullback j' f' f j) :
    IsIso (DCAG.Duality.twistedInverseImagePushforwardBaseChange j' f' f j hpushj' hpushf
      hpushf' hpushj sq) :=
  have := isIso_quasiCoherentDerivedRestrictBaseChangeSquare j' f' f j hpushj' hpushf hpushf'
    hpushj sq
  (isIso_twistedInverseImagePushforwardBaseChange_iff_restrict j' f' f j hpushj' hpushf hpushf'
    hpushj (fun K i ↦ derivedCategoryB_derivedRestrict j K.obj K.property i)
    (fun K i ↦ derivedCategoryB_derivedRestrict j' K.obj K.property i) sq).2 this

end BaseChange

end DCAG.Duality.OpenImmersion

end
