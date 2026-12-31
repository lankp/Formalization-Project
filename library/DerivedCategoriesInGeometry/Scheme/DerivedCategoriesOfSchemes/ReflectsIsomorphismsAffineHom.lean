/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/ReflectsIsomorphismsAffineHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Derived direct image along an affine morphism detects vanishing

Let `f : X ⟶ S` be an affine morphism of schemes. For an object `E` of `D(𝒪_X)` with quasi-coherent
cohomology `H^i(Rf_*E) = f_*H^i(E)`, and `f_*` is conservative on quasi-coherent modules. Hence
`H^i(Rf_*E) = 0` if and only if `H^i(E) = 0`. So `Rf_*` reflects isomorphisms of objects with
quasi-coherent cohomology ([Stacks, Tag 08I8]).

## Main results

* `AlgebraicGeometry.isZero_homology_modulePushforward_iff_of_isAffineHom` — the vanishing
  criterion with no derived category in the statement: for `s : K ⟶ I` a quasi-isomorphism
  into a K-injective complex, with `K` having quasi-coherent cohomology, `(f_*I)` has vanishing
  cohomology in degree `i` exactly when `K` does.
* `AlgebraicGeometry.AnyModel.isZero_homologyFunctor_derivedPushforward_iff_of_isAffineHom` — the
  same criterion at arbitrary chosen models of the two derived categories.

## References

* [Stacks, Tag 08I8](https://stacks.math.columbia.edu/tag/08I8)
* [Stacks, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction

universe w u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-! ### The vanishing criterion with no derived category in the statement -/

section Standard

/-- The cohomology of an object of the derived category isomorphic to `Q K` is that of `K`. -/
private def homologyFunctorObjIsoHomology {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (K : CochainComplex C ℤ) {E : DerivedCategory C}
    (e : DerivedCategory.Q.obj K ≅ E) (n : ℤ) :
    (DerivedCategory.homologyFunctor C n).obj E ≅ K.homology n :=
  ((DerivedCategory.homologyFunctor C n).mapIso e).symm ≪≫
    (DerivedCategory.homologyFunctorFactors C n).app K

attribute [local instance 10000] HasDerivedCategory.standard

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
  (derivedPushforward derivedPushforwardUnit
    isIso_derivedPushforwardUnit_app_of_isKInjective) in
/-- Let `f : X ⟶ Y` be an affine morphism of schemes, `K` a complex of `𝒪_X`-modules with
quasi-coherent cohomology sheaves and `K ⟶ I` a quasi-isomorphism to a K-injective complex. Then the
cohomology of `f_*I` vanishes in a degree if and only if that of `K` does. -/
public theorem isZero_homology_modulePushforward_iff_of_isAffineHom [IsAffineHom f]
    {K I : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ}
    (hqc : ∀ n : ℤ, (K.homology n).IsQuasicoherent) (s : K ⟶ I) (hI : I.IsKInjective)
    (hs : QuasiIso s) (i : ℤ) :
    IsZero ((((modulePushforward f.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I).homology i) ↔ IsZero (K.homology i) := by
  set E := DerivedCategory.Qh.obj ((HomotopyCategory.quotient
    (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (ComplexShape.up ℤ)).obj K) with hE
  let eH := homologyFunctorObjIsoHomology K
    ((DerivedCategory.quotientCompQhIso
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))).app K).symm
  have hcoh : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj E).IsQuasicoherent :=
    fun n ↦ (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
      (eH n).symm (hqc n)
  have _ := (DCAG.SmallDerivedCategory.isIso_Qh_map_quotient_map_iff s).2 hs
  have _ := isIso_derivedPushforwardUnit_app_of_isKInjective f.toLRSHom.toShHom I hI
  let objIso : (derivedPushforward f.toLRSHom.toShHom).obj E ≅
      DerivedCategory.Q.obj (((modulePushforward f.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
    (derivedPushforward f.toLRSHom.toShHom).mapIso (asIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) ≪≫
      (asIso ((derivedPushforwardUnit f.toLRSHom.toShHom).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
      (DCAG.SmallDerivedCategory.mapHomotopyCategoryCompQhFactors
        (modulePushforward f.toLRSHom.toShHom)).app I
  let eT := homologyFunctorObjIsoHomology _ objIso.symm i
  exact (Iso.isZero_iff eT).symm.trans
    ((DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isZero_homology_derivedPushforward_iff
      f E hcoh i).trans (Iso.isZero_iff (eH i)))

end Standard

/-! ### The vanishing criterion in the derived category -/

namespace AnyModel

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} Y.ringCatSheaf)]

/-- The derived direct image along an affine morphism detects vanishing of cohomology, at an
arbitrary chosen model of the derived categories: for `E` with quasi-coherent cohomology,
`H^i(Rf_*E) = 0` exactly when `H^i(E) = 0`. -/
public theorem isZero_homologyFunctor_derivedPushforward_iff_of_isAffineHom [IsAffineHom f]
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u} Y.ringCatSheaf) i).obj
        ((derivedPushforward.{w} f).obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) i).obj E) := by
  set K := DerivedCategory.Q.objPreimage E with hK
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let eE : DerivedCategory.Qh.obj ((HomotopyCategory.quotient
      (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)).obj K) ≅ E :=
    (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} X.ringCatSheaf)).app K ≪≫ eQ
  let eH := homologyFunctorObjIsoHomology K eQ
  have hKcoh : ∀ n : ℤ, (K.homology n).IsQuasicoherent := fun n ↦
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (eH n) (hcoh n)
  obtain ⟨I, s, hI, hs⟩ := exists_quasiIso_isKInjective_ringCatSheaf X K
  let eT := homologyFunctorObjIsoHomology _
    ((derivedPushforwardObjIso.{w} f s hI hs).symm ≪≫ (derivedPushforward.{w} f).mapIso eE) i
  exact (Iso.isZero_iff eT).trans
    ((isZero_homology_modulePushforward_iff_of_isAffineHom f hKcoh s hI hs i).trans
      (Iso.isZero_iff (eH i)).symm)

end AnyModel

end AlgebraicGeometry
