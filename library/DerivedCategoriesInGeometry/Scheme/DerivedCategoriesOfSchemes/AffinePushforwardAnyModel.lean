/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffinePushforwardAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import Preliminaries.DerivedCategories.QuasiCoherent.Coherator.AffinePushforwardLeray

/-!
# The derived direct image along an affine morphism, for every derived category

Let `f : X ⟶ Y` be an affine morphism of schemes. The derived direct image `Rf_*` preserves
quasi-coherent cohomology [Stacks, Tag 08D5], and `f_* K ⟶ Rf_* K` is an isomorphism for a complex
`K` of quasi-coherent modules [Stacks, Tag 0G9N]. Both are stated for complexes and K-injective
resolutions first, and then for every choice of the derived categories.

## Main definitions

* `AlgebraicGeometry.pushforwardSheafOfModules`: the direct image
  `SheafOfModules X.ringCatSheaf ⥤ SheafOfModules Y.ringCatSheaf`.
* `AlgebraicGeometry.AnyModel.derivedPushforward`,
  `AlgebraicGeometry.AnyModel.derivedPushforwardUnit`: the derived direct image and its comparison
  map.
* `AlgebraicGeometry.AnyModel.derivedPushforwardObjIso`: `Rf_* K` is the direct image of a
  K-injective resolution of `K`.

## Main results

* `AlgebraicGeometry.quasiIso_modulePushforward_map_of_isAffineHom`: `f_*` preserves a
  quasi-isomorphism from a complex of quasi-coherent modules to a K-injective complex.
* `AlgebraicGeometry.isQuasicoherent_homology_modulePushforward_of_isAffineHom`: `f_* I` has
  quasi-coherent cohomology if `I` is a K-injective complex that has.
* `AlgebraicGeometry.AnyModel.isIso_derivedPushforwardUnit_app_of_isAffineHom` and
  `AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom`:
  the same for the derived direct image.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
  (derivedPushforward derivedPushforwardUnit pushforwardToDerivedCategory
    exists_quasiIso_isKInjective isIso_derivedPushforwardUnit_app_of_isKInjective)

universe w u

namespace DCAG.SmallDerivedCategory

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]

/-- The functor `K(A) ⥤ D(B)` induced by `F`, on the class of a complex, is `F` applied termwise
followed by `DerivedCategory.Q`. -/
def mapHomotopyCategoryCompQhFactors :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso B)

/-- The functor `K(A) ⥤ D(B)` induced by `F` inverts the class of a map `φ` of complexes if and only
if `F(φ)` is a quasi-isomorphism. -/
theorem isIso_mapHomotopyCategoryCompQh_map_quotient_map_iff {K L : CochainComplex A ℤ}
    (φ : K ⟶ L) :
    IsIso ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ)) ↔
      QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  rw [← Functor.comp_map, NatIso.isIso_map_iff (mapHomotopyCategoryCompQhFactors F)]
  exact DerivedCategory.isIso_Q_map_iff_quasiIso (C := B) _

/-- The class of a map of complexes is invertible in the derived category if and only if the map is
a quasi-isomorphism. -/
theorem isIso_Qh_map_quotient_map_iff [HasDerivedCategory A] {K L : CochainComplex A ℤ}
    (φ : K ⟶ L) :
    IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map φ)) ↔ QuasiIso φ :=
  (DerivedCategory.isIso_Qh_map_iff _).trans
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).trans
      (HomologicalComplex.mem_quasiIso_iff _))

end

end DCAG.SmallDerivedCategory

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Every complex of `𝒪_X`-modules has a quasi-isomorphism to a K-injective complex. -/
theorem exists_quasiIso_isKInjective_ringCatSheaf (X : Scheme.{u})
    (K : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) :
    ∃ (I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) (s : K ⟶ I),
      I.IsKInjective ∧ QuasiIso s :=
  exists_quasiIso_isKInjective X.toRingedSpace K

/-- The direct image of `𝒪_X`-modules as a functor on `SheafOfModules X.ringCatSheaf`, the category
that contains the quasi-coherent modules. -/
def pushforwardSheafOfModules :
    SheafOfModules.{u} X.ringCatSheaf ⥤ SheafOfModules.{u} Y.ringCatSheaf :=
  modulePushforward f.toLRSHom.toShHom

/-- The direct image functor is additive. -/
instance pushforwardSheafOfModules_additive : (pushforwardSheafOfModules f).Additive :=
  inferInstanceAs ((modulePushforward f.toLRSHom.toShHom).Additive)

/-! ### Complexes and K-injective resolutions -/

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- A property closed under isomorphisms holds for `H^n(K)` if and only if it holds for `H^n(E)`, if
`E` is isomorphic to `K` in the derived category. -/
private theorem prop_homology_iff_prop_homologyFunctor_obj {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    {K : CochainComplex A ℤ} {E : DerivedCategory A} (e : E ≅ DerivedCategory.Q.obj K) (n : ℤ) :
    P (K.homology n) ↔ P ((DerivedCategory.homologyFunctor A n).obj E) :=
  ⟨P.prop_of_iso (((DerivedCategory.homologyFunctor A n).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors A n).app K).symm),
    P.prop_of_iso ((DerivedCategory.homologyFunctor A n).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors A n).app K)⟩

/-- Let `f` be an affine morphism of schemes, `K` a complex of quasi-coherent `𝒪_X`-modules and
`s : K ⟶ I` a quasi-isomorphism to a K-injective complex. Then `f_* s` is a quasi-isomorphism. -/
theorem quasiIso_modulePushforward_map_of_isAffineHom [IsAffineHom f]
    {K I : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ}
    (hqc : ∀ n : ℤ, (K.X n).IsQuasicoherent) (s : K ⟶ I) (hI : I.IsKInjective) (hs : QuasiIso s) :
    QuasiIso (((modulePushforward f.toLRSHom.toShHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).map s) :=
  (DCAG.SmallDerivedCategory.isIso_mapHomotopyCategoryCompQh_map_quotient_map_iff
    (modulePushforward f.toLRSHom.toShHom) s).1
    ((DCAG.SmallDerivedCategory.isIso_rightDerivedUnit_app_quotient_iff
      (exists_quasiIso_isKInjective X.toRingedSpace)
      (pushforwardToDerivedCategory f.toLRSHom.toShHom)
      (derivedPushforward f.toLRSHom.toShHom) (derivedPushforwardUnit f.toLRSHom.toShHom)
      s hI hs).1 (isIso_derivedPushforwardUnit_app_of_isAffineHom f K hqc))

/-- Let `f` be an affine morphism of schemes, `K` a complex of `𝒪_X`-modules with quasi-coherent
cohomology and `s : K ⟶ I` a quasi-isomorphism to a K-injective complex. Then the cohomology sheaves
of `f_* I` are quasi-coherent. -/
theorem isQuasicoherent_homology_modulePushforward_of_isAffineHom [IsAffineHom f]
    {K I : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ}
    (hqc : ∀ n : ℤ, (K.homology n).IsQuasicoherent) (s : K ⟶ I) (hI : I.IsKInjective)
    (hs : QuasiIso s) (i : ℤ) :
    ((((modulePushforward f.toLRSHom.toShHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).homology i).IsQuasicoherent := by
  let E := DerivedCategory.Qh.obj ((HomotopyCategory.quotient
    (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (ComplexShape.up ℤ)).obj K)
  have hcoh : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj E).IsQuasicoherent :=
    fun n ↦ (prop_homology_iff_prop_homologyFunctor_obj
      (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace))
      ((DerivedCategory.quotientCompQhIso _).app K) n).1 (hqc n)
  have := (DCAG.SmallDerivedCategory.isIso_Qh_map_quotient_map_iff s).2 hs
  have := isIso_derivedPushforwardUnit_app_of_isKInjective f.toLRSHom.toShHom I hI
  let objIso : (derivedPushforward f.toLRSHom.toShHom).obj E ≅
      DerivedCategory.Q.obj (((modulePushforward f.toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
    (derivedPushforward f.toLRSHom.toShHom).mapIso (asIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) ≪≫
      (asIso ((derivedPushforwardUnit f.toLRSHom.toShHom).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
      (DCAG.SmallDerivedCategory.mapHomotopyCategoryCompQhFactors
        (modulePushforward f.toLRSHom.toShHom)).app I
  exact (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace)).prop_of_iso
    ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).mapIso objIso ≪≫
      (DerivedCategory.homologyFunctorFactors
        (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).app _)
    (isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom f E hcoh i)

end Standard

/-! ### The derived direct image -/

namespace AnyModel

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} Y.ringCatSheaf)]

/-- The direct image of complexes of `𝒪_X`-modules as a functor to the derived category of the
target. It is reducible, for instance search. -/
abbrev pushforwardToDerivedCategory :
    HomotopyCategory (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{u} Y.ringCatSheaf) :=
  (pushforwardSheafOfModules f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The direct image has a pointwise right derived functor. -/
instance pushforward_hasPointwiseRightDerivedFunctor :
    (pushforwardToDerivedCategory.{w} f).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, w, w, u + 1, u + 1, u + 1}
      (pushforwardToDerivedCategory.{w} f) (exists_quasiIso_isKInjective_ringCatSheaf X)).1

/-- The direct image has a right derived functor. -/
instance pushforward_hasRightDerivedFunctor :
    (pushforwardToDerivedCategory.{w} f).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :=
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- The derived direct image `Rf_*` for a choice of the two derived categories. It is reducible, for
instance search. -/
abbrev derivedPushforward :
    DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.{u} Y.ringCatSheaf) :=
  (pushforwardToDerivedCategory.{w} f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The canonical map `f_* ⟶ Rf_*`. -/
abbrev derivedPushforwardUnit :
    pushforwardToDerivedCategory.{w} f ⟶ DerivedCategory.Qh ⋙ derivedPushforward.{w} f :=
  (pushforwardToDerivedCategory.{w} f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The canonical map `f_* I ⟶ Rf_* I` is an isomorphism for a K-injective complex `I`. -/
theorem isIso_derivedPushforwardUnit_app_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) (hI : I.IsKInjective) :
    IsIso ((derivedPushforwardUnit.{w} f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf)
        (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, w, w, u + 1, u + 1, u + 1}
      (pushforwardToDerivedCategory.{w} f) (exists_quasiIso_isKInjective_ringCatSheaf X)).2
    DerivedCategory.Qh (derivedPushforward.{w} f) (derivedPushforwardUnit.{w} f) I hI

/-- If `s : K ⟶ I` is a quasi-isomorphism to a K-injective complex, then `Rf_* K` is represented by
`f_* I`. -/
def derivedPushforwardObjIso
    {K I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ} (s : K ⟶ I)
    (hI : I.IsKInjective) (hs : QuasiIso s) :
    (derivedPushforward.{w} f).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf)
          (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj (((pushforwardSheafOfModules f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  have := (DCAG.SmallDerivedCategory.isIso_Qh_map_quotient_map_iff s).2 hs
  have := isIso_derivedPushforwardUnit_app_of_isKInjective.{w} f I hI
  (derivedPushforward.{w} f).mapIso (asIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) ≪≫
    (asIso ((derivedPushforwardUnit.{w} f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
    (DCAG.SmallDerivedCategory.mapHomotopyCategoryCompQhFactors
      (pushforwardSheafOfModules f)).app I

/-- Let `f` be an affine morphism of schemes and `K` a complex of quasi-coherent `𝒪_X`-modules. Then
the canonical map `f_* K ⟶ Rf_* K` is an isomorphism. -/
theorem isIso_derivedPushforwardUnit_app_of_isAffineHom [IsAffineHom f]
    (K : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ)
    (hqc : ∀ n : ℤ, (K.X n).IsQuasicoherent) :
    IsIso ((derivedPushforwardUnit.{w} f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf)
        (ComplexShape.up ℤ)).obj K)) := by
  obtain ⟨I, s, hI, hs⟩ := exists_quasiIso_isKInjective_ringCatSheaf X K
  exact (DCAG.SmallDerivedCategory.isIso_rightDerivedUnit_app_quotient_iff
    (exists_quasiIso_isKInjective_ringCatSheaf X)
    (pushforwardToDerivedCategory.{w} f) (derivedPushforward.{w} f)
    (derivedPushforwardUnit.{w} f) s hI hs).2
    ((DCAG.SmallDerivedCategory.isIso_mapHomotopyCategoryCompQh_map_quotient_map_iff
      (pushforwardSheafOfModules f) s).2
      (quasiIso_modulePushforward_map_of_isAffineHom f hqc s hI hs))

/-- Let `f` be an affine morphism of schemes. If `E` has quasi-coherent cohomology sheaves, then so
has `Rf_* E`. -/
theorem isQuasicoherent_homologyFunctor_derivedPushforward_of_isAffineHom [IsAffineHom f]
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u} Y.ringCatSheaf) i).obj
      ((derivedPushforward.{w} f).obj E)).IsQuasicoherent := by
  let K := DerivedCategory.Q.objPreimage E
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have hKcoh : ∀ n : ℤ, (K.homology n).IsQuasicoherent := fun n ↦
    (prop_homology_iff_prop_homologyFunctor_obj (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      eQ.symm n).2 (hcoh n)
  obtain ⟨I, s, hI, hs⟩ := exists_quasiIso_isKInjective_ringCatSheaf X K
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctorFactors
          (SheafOfModules.{u} Y.ringCatSheaf) i).app _).symm ≪≫
      (DerivedCategory.homologyFunctor (SheafOfModules.{u} Y.ringCatSheaf) i).mapIso
        ((derivedPushforwardObjIso.{w} f s hI hs).symm ≪≫
          (derivedPushforward.{w} f).mapIso
            ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} X.ringCatSheaf)).app K ≪≫ eQ)))
    (isQuasicoherent_homology_modulePushforward_of_isAffineHom f hKcoh s hI hs i)

end AnyModel

end AlgebraicGeometry

end
