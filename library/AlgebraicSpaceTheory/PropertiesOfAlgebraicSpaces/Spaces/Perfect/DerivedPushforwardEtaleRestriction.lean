/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPushforwardEtaleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange
public import Preliminaries.ModulesOnSites.Sites.Cohomology.Localization.DerivedDirectImageAndRestriction
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# The restriction of a derived direct image along an étale morphism

Let `X' = X ×_Y Y'` with `g : Y' ⟶ Y` étale, `f : X ⟶ Y`, and `i : X' ⟶ X` and `f' : X' ⟶ Y'` the
projections. Then `(Rf_* E)|_{Y'} ≅ Rf'_*(E|_{X'})` for every object `E` of `D(𝒪_X)`.

## Main definitions

* `AlgebraicGeometry.Space.derivedModulePushforwardEtaleRestrictIso`: this isomorphism, as one of
  functors `D(𝒪_X) ⥤ D(𝒪_{Y'})`.
* `AlgebraicGeometry.Space.etaleModulePushforwardRestrictHomotopyIso`: the corresponding isomorphism
  on homotopy categories.

## Main results

* `AlgebraicGeometry.Space.isKInjective_etaleModulePullback`: the restriction of modules along an
  étale morphism preserves K-injective complexes.
* `AlgebraicGeometry.Space.isIso_etaleModulePullback_derivedUnit`: the unit of a right derived
  functor of the restriction is an isomorphism.

## Implementation notes

The derived functors are arbitrary, given with their units. The extension by zero is an arbitrary
exact left adjoint of the restriction.

## References

* [Stacks Project, Tag 08GE](https://stacks.math.columbia.edu/tag/08GE)
* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- The restriction of modules along an étale morphism of algebraic spaces preserves K-injective
complexes. -/
theorem isKInjective_etaleModulePullback
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    {fShriek : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2}
    (adj : fShriek ⊣ etaleModulePullback.{u, u} B S hS f hf)
    [fShriek.Additive] [PreservesFiniteLimits fShriek] [PreservesFiniteColimits fShriek]
    (I : CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ) (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      (((etaleModulePullback.{u, u} B S hS f hf).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  have := hI
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact
    (etaleModulePullback.{u, u} B S hS f hf) fShriek adj I

/-- The unit of a right derived functor of the restriction along an étale morphism is an
isomorphism. -/
theorem isIso_etaleModulePullback_derivedUnit
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y.1 Y.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X.1 X.2)]
    (Rf : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (α : (etaleModulePullback.{u, u} B S hS f hf).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))] :
    IsIso α :=
  DCAG.Cohomology.Localization.isIso_of_isRightDerivedFunctor_of_exact
    (etaleModulePullback.{u, u} B S hS f hf) Rf α

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} {i : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
  {g : Y' ⟶ Y}

/-- For a fibre product `X' = X ×_Y Y'` with `g : Y' ⟶ Y` étale, the isomorphism
`(f_* I)|_{Y'} ≅ f'_*(I|_{X'})` of functors on homotopy categories. -/
def etaleModulePushforwardRestrictHomotopyIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (etaleModulePullback.{u, u} B S hS g hg).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (etaleModulePullback.{u, u} B S hS i
            (isEtale_of_isPullback B S hS f' i g f sq.flip hg)).mapHomotopyCategory
          (ComplexShape.up ℤ) ⋙
        (modulePushforward B S hS f').mapHomotopyCategory (ComplexShape.up ℤ) :=
  let e : (modulePushforward B S hS f ⋙
        etaleModulePullback.{u, u} B S hS g hg).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (etaleModulePullback.{u, u} B S hS i
            (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⋙
          modulePushforward B S hS f').mapHomotopyCategory (ComplexShape.up ℤ) :=
    { hom := (modulePushforwardEtaleBaseChangeIso B S hS i f' f g sq hg).inv.mapHomotopyCategory
        (ComplexShape.up ℤ)
      inv := (modulePushforwardEtaleBaseChangeIso B S hS i f' f g sq hg).hom.mapHomotopyCategory
        (ComplexShape.up ℤ)
      hom_inv_id := by rw [← NatTrans.mapHomotopyCategory_comp]; simp
      inv_hom_id := by rw [← NatTrans.mapHomotopyCategory_comp]; simp }
  (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (modulePushforward B S hS f ⋙ etaleModulePullback.{u, u} B S hS g hg))
      (ComplexShape.up ℤ)) ≪≫ e ≪≫
    (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (etaleModulePullback.{u, u} B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⋙
        modulePushforward B S hS f')) (ComplexShape.up ℤ)).symm

/-- For `f : X ⟶ Y` and an étale morphism `g : Y' ⟶ Y`, a right derived functor of `f_*` followed by
one of the restriction to `Y'` is a right derived functor of the composite. -/
theorem isRightDerivedFunctor_modulePushforward_comp_etaleModulePullback (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hg : IsEtale B S hS g.hom)
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y.1 Y.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y'.1 Y'.2)]
    (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (Rg : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y'.1 Y'.2))
    (αf : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    (αg : (etaleModulePullback.{u, u} B S hS g hg).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rg)
    [Rf.IsRightDerivedFunctor αf
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    [Rg.IsRightDerivedFunctor αg
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))] :
    (Rf ⋙ Rg).IsRightDerivedFunctor
      (Functor.whiskerLeft
          ((modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ)) αg ≫
        Functor.whiskerRight αf Rg)
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) := by
  have : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X.1 X.2) :=
    isGrothendieckAbelian_modules B S hS X.1 X.2
  have := isIso_etaleModulePullback_derivedUnit B S hS g hg Rg αg
  exact DCAG.Cohomology.Localization.isRightDerivedFunctor_comp_of_kInjectives
    (modulePushforward B S hS f) (etaleModulePullback.{u, u} B S hS g hg) Rf Rg αf αg
    (fun I hI ↦ isIso_app_of_isKInjective_modulePushforward B S hS f DerivedCategory.Qh Rf αf I hI)
    (fun _ _ ↦ inferInstance)

/-- For an étale morphism `i : X' ⟶ X` and `f' : X' ⟶ Y'`, a right derived functor of the
restriction to `X'` followed by one of `f'_*` is a right derived functor of the composite. -/
theorem isRightDerivedFunctor_etaleModulePullback_comp_modulePushforward (i : X' ⟶ X)
    (hi : IsEtale B S hS i.hom) (f' : X' ⟶ Y')
    {iShriek : Modules.{u, u} B S hS X'.1 X'.2 ⥤ Modules.{u, u} B S hS X.1 X.2}
    (adji : iShriek ⊣ etaleModulePullback.{u, u} B S hS i hi)
    [iShriek.Additive] [PreservesFiniteLimits iShriek] [PreservesFiniteColimits iShriek]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X'.1 X'.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y'.1 Y'.2)]
    (Ri : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X'.1 X'.2))
    (Rf' : DerivedCategory (Modules.{u, u} B S hS X'.1 X'.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y'.1 Y'.2))
    (αi : (etaleModulePullback.{u, u} B S hS i hi).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Ri)
    (αf' : (modulePushforward B S hS f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf')
    [Ri.IsRightDerivedFunctor αi
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    [Rf'.IsRightDerivedFunctor αf'
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X'.1 X'.2) (ComplexShape.up ℤ))] :
    (Ri ⋙ Rf').IsRightDerivedFunctor
      (Functor.whiskerLeft
          ((etaleModulePullback.{u, u} B S hS i hi).mapHomotopyCategory (ComplexShape.up ℤ)) αf' ≫
        Functor.whiskerRight αi Rf')
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)) := by
  have : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X.1 X.2) :=
    isGrothendieckAbelian_modules B S hS X.1 X.2
  have := isIso_etaleModulePullback_derivedUnit B S hS i hi Ri αi
  exact DCAG.Cohomology.Localization.isRightDerivedFunctor_comp_of_kInjectives
    (etaleModulePullback.{u, u} B S hS i hi) (modulePushforward B S hS f') Ri Rf' αi αf'
    (fun _ _ ↦ inferInstance)
    (fun I hI ↦ isIso_app_of_isKInjective_modulePushforward B S hS f' DerivedCategory.Qh Rf' αf'
      (((etaleModulePullback.{u, u} B S hS i hi).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      (isKInjective_etaleModulePullback B S hS i hi adji I hI))

/-- For `f : X ⟶ Y`, an étale morphism `g : Y' ⟶ Y` and `X' = X ×_Y Y'` with the projections
`i : X' ⟶ X` and `f' : X' ⟶ Y'`, the isomorphism `(Rf_* E)|_{Y'} ≅ Rf'_*(E|_{X'})`, natural in the
object `E` of `D(𝒪_X)`. -/
@[stacks 08GE]
def derivedModulePushforwardEtaleRestrictIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom)
    {iShriek : Modules.{u, u} B S hS X'.1 X'.2 ⥤ Modules.{u, u} B S hS X.1 X.2}
    (adji : iShriek ⊣ etaleModulePullback.{u, u} B S hS i
      (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
    [iShriek.Additive] [PreservesFiniteLimits iShriek] [PreservesFiniteColimits iShriek]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y.1 Y.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X'.1 X'.2)]
    [HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS Y'.1 Y'.2)]
    (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (Rf' : DerivedCategory (Modules.{u, u} B S hS X'.1 X'.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y'.1 Y'.2))
    (Ri : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X'.1 X'.2))
    (Rg : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y'.1 Y'.2))
    (αf : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    (αf' : (modulePushforward B S hS f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf')
    (αi : (etaleModulePullback.{u, u} B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Ri)
    (αg : (etaleModulePullback.{u, u} B S hS g hg).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rg)
    [Rf.IsRightDerivedFunctor αf
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    [Rf'.IsRightDerivedFunctor αf'
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X'.1 X'.2) (ComplexShape.up ℤ))]
    [Ri.IsRightDerivedFunctor αi
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    [Rg.IsRightDerivedFunctor αg
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))] :
    Rf ⋙ Rg ≅ Ri ⋙ Rf' := by
  have hi : IsEtale B S hS i.hom := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  have := isRightDerivedFunctor_modulePushforward_comp_etaleModulePullback B S hS f g hg Rf Rg αf αg
  have := isRightDerivedFunctor_etaleModulePullback_comp_modulePushforward B S hS i hi f' adji
    Ri Rf' αi αf'
  exact Functor.rightDerivedNatIso (Rf ⋙ Rg) (Ri ⋙ Rf')
    (Functor.whiskerLeft
        ((modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ)) αg ≫
      Functor.whiskerRight αf Rg)
    (Functor.whiskerLeft
        ((etaleModulePullback.{u, u} B S hS i hi).mapHomotopyCategory
          (ComplexShape.up ℤ)) αf' ≫
      Functor.whiskerRight αi Rf')
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight
      (etaleModulePushforwardRestrictHomotopyIso B S hS sq hg) DerivedCategory.Qh)

end Square

end AlgebraicGeometry.Space
