/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/ReflectsIsomorphismsAffineHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# Derived pushforward along an affine morphism reflects isomorphisms

Let `f : X ⟶ S` be an affine morphism of schemes, with `S` an arbitrary scheme. Then
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_S)` reflects isomorphisms: a map `α : E ⟶ F` of complexes of
`𝒪_X`-modules with quasi-coherent cohomology is invertible in `D_QCoh(𝒪_X)` as soon as `Rf_*α` is
invertible.

The route is the one the source indicates, with the reduction to the affine case replaced by the
t-exactness statement that reduction is used to prove. Direct image along an affine morphism
detects vanishing of cohomology on complexes with quasi-coherent cohomology,
`DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isZero_homology_derivedPushforward_iff`:
`H^i(Rf_*E) = 0` exactly when `H^i(E) = 0`, because `H^i(Rf_*E) = f_*H^i(E)` and `f_*` is
conservative on quasi-coherent modules. So `Rf_*` carries a nonzero object of `D_QCoh(𝒪_X)` to a
nonzero object, and the passage from conservativity to reflection of isomorphisms is the usual
triangulated one: complete `α` to a distinguished triangle whose third object `Z` again has
quasi-coherent cohomology, `Rf_*` is exact so it carries that triangle to a distinguished one,
invertibility of `Rf_*α` makes `Rf_*Z` vanish, conservativity makes `Z` vanish, and a
distinguished triangle with vanishing third object has invertible first map.

## Main results

* `AlgebraicGeometry.isZero_homology_modulePushforward_iff_of_isAffineHom` — the vanishing
  criterion with **no derived category in the statement**: for `s : K ⟶ I` a quasi-isomorphism
  into a K-injective complex, with `K` having quasi-coherent cohomology, `(f_*I)` has vanishing
  cohomology in degree `i` exactly when `K` does.
* `AlgebraicGeometry.AnyModel.isZero_homologyFunctor_derivedPushforward_iff_of_isAffineHom`,
  `AlgebraicGeometry.AnyModel.isZero_derivedPushforward_obj_iff_of_isAffineHom` — the same
  criterion, and the resulting conservativity of `Rf_*` on `D_QCoh(𝒪_X)`, at an arbitrary chosen
  model of the two derived categories.

## Implementation notes

**Why the detour through a statement with no derived category in it.** The t-exactness input is
available only at `CategoryTheory.HasDerivedCategory.standard` and in the module spelling
`SheafOfModules (structureSheafRing X.toRingedSpace)`, whereas
`AlgebraicGeometry.derivedQuasicoherentPushforward` — the functor the tag is about — is read at
the locally small model and in the spelling `SheafOfModules X.ringCatSheaf`. `HasDerivedCategory`
carries the localized category as data, so a statement proved at one model says nothing about
another. The crossing is made exactly as in
`Scheme/DerivedCategoriesOfSchemes/AffinePushforwardAnyModel.lean`: the
criterion is first re-expressed as a statement about a complex and a K-injective resolution of it,
in which no derived category occurs, and then read back at an arbitrary `[HasDerivedCategory.{w}]`
through `AlgebraicGeometry.AnyModel.derivedPushforwardObjIso`.

**Exactness of `Rf_*` at an arbitrary model** is
`DCAG.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor` applied to the right derived
functor `AlgebraicGeometry.AnyModel.derivedPushforward`, whose only input is the existence of
K-injective resolutions of complexes of `𝒪_X`-modules; the shift-commutation datum is the
canonical one attached to the unit, which is also the instance Mathlib registers on a
`CategoryTheory.Functor.totalRightDerived`.

**That the third object of the triangle stays in `D_QCoh`** is the triangulated subcategory
statement `DerivedCategoryB.derivedCategoryB_isTriangulated` fed with
`DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre`, which mentions no
model and so may be read at the model in force.

**The hypotheses.** The source says "let `f : X ⟶ S` be an affine morphism of schemes", and
`[IsAffineHom f]` is that hypothesis; nothing else is assumed, in particular neither `X` nor `S`
is required to be affine, quasi-compact or quasi-separated. The quasi-coherence hypotheses on `E`
and `F` are the assertion that they are objects of `D_QCoh(𝒪_X)`, which is where the source's
`α : E ⟶ F` lives; in the packaged form
`AlgebraicGeometry.reflectsIsomorphisms_derivedQuasicoherentPushforward` they are the
subcategory-membership fields of the objects and so do not appear.

## References

* [Stacks Project, Tag 08I8](https://stacks.math.columbia.edu/tag/08I8)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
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
/-- **The vanishing criterion of [Stacks, Tag 08I8] with no derived category in the statement.**
Let `f : X ⟶ Y` be an affine morphism of schemes, let `K` be a complex of `𝒪_X`-modules whose
cohomology sheaves are quasi-coherent, and let `s : K ⟶ I` be a quasi-isomorphism into a
K-injective complex, so that `f_*I` computes `Rf_*K`. Then `f_*I` has vanishing cohomology in a
degree exactly when `K` does.

This is
`DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isZero_homology_derivedPushforward_iff` read
at the object represented by `K`; separating the statement from the derived category is what lets
it be used at a model other than `CategoryTheory.HasDerivedCategory.standard`. -/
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
    fun n => (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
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

/-! ### Conservativity and exactness at an arbitrary model -/

namespace AnyModel

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} Y.ringCatSheaf)]

/-- **The derived direct image along an affine morphism detects vanishing of cohomology, at an
arbitrary chosen model of the derived categories**: for `E` with quasi-coherent cohomology,
`H^i(Rf_*E) = 0` exactly when `H^i(E) = 0`.

Every object of the derived category is represented by a complex `K`, and
`AlgebraicGeometry.AnyModel.derivedPushforwardObjIso` identifies `Rf_*E` with the object
represented by `f_*I` for a K-injective resolution `K ⟶ I`; the criterion for that complex is the
model-free `AlgebraicGeometry.isZero_homology_modulePushforward_iff_of_isAffineHom`. -/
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
  have hKcoh : ∀ n : ℤ, (K.homology n).IsQuasicoherent := fun n =>
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (eH n) (hcoh n)
  obtain ⟨I, s, hI, hs⟩ := exists_quasiIso_isKInjective_ringCatSheaf X K
  let eT := homologyFunctorObjIsoHomology _
    ((derivedPushforwardObjIso.{w} f s hI hs).symm ≪≫ (derivedPushforward.{w} f).mapIso eE) i
  exact (Iso.isZero_iff eT).trans
    ((isZero_homology_modulePushforward_iff_of_isAffineHom f hKcoh s hI hs i).trans
      (Iso.isZero_iff (eH i)).symm)

end AnyModel

end AlgebraicGeometry

end
