/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDualityBundlePerfectAnyModuleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundlePerfect
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.Devissage.DerivedHomCoproductsLargeUniverse
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# Derived Hom out of a perfect algebra for modules in a larger universe

Let `f : R ⟶ A` be a homomorphism of commutative rings such that `A` is a perfect `R`-module, and
let the complex `L` represent `RHom_R(A, R)` in `D(A)`. Then `RHom_R(A, -)` is `K ↦ K ⊗ L`, for
modules in any universe that contains the rings.

## Main definitions

* `CochainComplex.DerivedTensor.canonicalDerivedTensorUniverseIso`: the functor `K ↦ K ⊗ L` does not
  depend on its universe parameter.
* `DCAG.DerivedRingEquivIso.derivedTensorRingEquivIsoG`,
  `DCAG.DerivedRingEquivIso.derivedTensorBundleRingEquivIsoOfFactorIso`: derived tensor products
  commute with ring isomorphisms.

## Main results

* `Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect_anyModuleUniverse`: the
  isomorphism of `RHom_R(A, -)` with `K ↦ K ⊗ L`.

## References

* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex CochainComplex.DerivedTensor
open Dualizing

attribute [local instance 10000] HasDerivedCategory.standard

universe u v

namespace CochainComplex.DerivedTensor

/-- The functors `K ↦ K ⊗ N` given by two universe parameters with the same universe of modules are
isomorphic. -/
def canonicalDerivedTensorUniverseIso
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (N : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    (canonicalDerivedTensorChangeOfRings.{u, u, v} f N).F ≅
      (canonicalDerivedTensorChangeOfRings.{u, u, max v u} f N).F := by
  let Tsmall := canonicalDerivedTensorChangeOfRings.{u, u, v} f N
  let Tlarge := canonicalDerivedTensorChangeOfRings.{u, u, max v u} f N
  let W := HomologicalComplex.quasiIso (ModuleCat.{max v u} R) (ComplexShape.up ℤ)
  letI : MonoidalCategoryStruct (ModuleCat.{max v u} A) :=
    ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
  letI : MonoidalCategory (ModuleCat.{max v u} A) :=
    ModuleCat.liftedModuleMonoidal.{u, max v u}
  let eDirect : Tsmall.directTensor ≅ Tlarge.directTensor :=
    Tsmall.directTensorComparison ≪≫ Tlarge.directTensorComparison.symm
  exact Functor.leftDerivedNatIso Tsmall.F Tlarge.F Tsmall.alphaF Tlarge.alphaF
    (HomologicalComplex.quasiIso (ModuleCat.{max v u} R) (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight eDirect DerivedCategory.Q)

end CochainComplex.DerivedTensor

namespace DCAG.DerivedRingEquivIso

section Tensor

variable {C : Type u} [CommRing C] {C' : Type (max v u)} [CommRing C']

/-- Derived extension of scalars along a ring isomorphism is the equivalence of derived categories
given by the isomorphism. -/
def derivedExtensionRingEquivFunctorIso (eC : C' ≃+* C)
    {N' : CochainComplex (ModuleCat.{max v u} C') ℤ}
    (S : DerivedTensorChangeOfRings.{u, max v u, 0} eC.symm.toRingHom N') :
    S.B ≅ (CategoryTheory.Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)).functor :=
  letI α : DerivedCategory.Q ⋙ S.B ⟶
      (ModuleCat.extendScalars.{u, max v u, max v u} eC.symm.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := S.alphaB
  have : S.B.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} C) (ComplexShape.up ℤ)) :=
    S.isLeftDerivedB
  (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, max v u, 0}
    eC.symm.toRingHom S.B α).leftAdjointUniq
      (CategoryTheory.Equivalence.mapDerivedCategory
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)).toAdjunction

/-- The tensor product with a complex commutes with the equivalence of categories given by a ring
isomorphism. -/
def directTensorRingEquivIso (eC : C' ≃+* C) {N : CochainComplex (ModuleCat.{max v u} C) ℤ}
    {N' : CochainComplex (ModuleCat.{max v u} C') ℤ}
    (eN : (CochainComplex.restrictScalarsLarge.{0, u, max v u} eC.symm.toRingHom).obj N' ≅ N)
    (S : DerivedTensorChangeOfRings.{u, max v u, 0} eC.symm.toRingHom N') :
    S.directTensor ⋙ DerivedCategory.Q ≅
      (CochainComplex.tensorRightLarge.{u, max v u} N ⋙ DerivedCategory.Q) ⋙
        (CategoryTheory.Equivalence.mapDerivedCategory
          (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)).functor :=
  letI : MonoidalCategoryStruct (ModuleCat.{max v u} C) :=
    ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
  letI : MonoidalCategory (ModuleCat.{max v u} C) := ModuleCat.liftedModuleMonoidal.{u, max v u}
  letI E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC
  letI ec := E.mapHomologicalComplex (ComplexShape.up ℤ)
  letI tR := (curriedTensor (ModuleCat.{max v u} C)).map₂CochainComplex.flip
  letI e : S.directTensor ≅ CochainComplex.tensorRightLarge.{u, max v u} N ⋙ ec.functor :=
    (Functor.rightUnitor S.directTensor).symm ≪≫
      Functor.isoWhiskerLeft S.directTensor ec.counitIso.symm ≪≫
      (Functor.associator S.directTensor ec.inverse ec.functor).symm ≪≫
      Functor.isoWhiskerRight (S.directTensorUnderlying ≪≫ tR.mapIso eN) ec.functor
  Functor.isoWhiskerRight e DerivedCategory.Q ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (CochainComplex.tensorRightLarge.{u, max v u} N)
      E.functor.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm

/-- The derived tensor product with a complex commutes with the equivalence of derived categories
given by a ring isomorphism. -/
def derivedTensorRingEquivIsoG (eC : C' ≃+* C)
    (N : CochainComplex (ModuleCat.{max v u} C) ℤ)
    (N' : CochainComplex (ModuleCat.{max v u} C') ℤ)
    (eN : (CochainComplex.restrictScalarsLarge.{0, u, max v u} eC.symm.toRingHom).obj N' ≅ N)
    (G : DerivedCategory (ModuleCat.{max v u} C) ⥤ DerivedCategory (ModuleCat.{max v u} C))
    (alphaG : DerivedCategory.Q ⋙ G ⟶
      CochainComplex.tensorRightLarge.{u, max v u} N ⋙ DerivedCategory.Q)
    [G.IsLeftDerivedFunctor alphaG
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} C) (ComplexShape.up ℤ))]
    (G' : DerivedCategory (ModuleCat.{max v u} C') ⥤ DerivedCategory (ModuleCat.{max v u} C'))
    (alphaG' : DerivedCategory.Q ⋙ G' ⟶
      CochainComplex.tensorRightLarge.{max v u, max v u} N' ⋙ DerivedCategory.Q)
    [G'.IsLeftDerivedFunctor alphaG'
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} C') (ComplexShape.up ℤ))] :
    letI EC := Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)
    EC.functor ⋙ G' ≅ G ⋙ EC.functor := by
  let EC := Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)
  let S := canonicalDerivedTensorChangeOfRings.{u, max v u, 0} eC.symm.toRingHom N'
  let eG' : S.G ≅ G' := Functor.leftDerivedNatIso S.G G' S.alphaG alphaG'
    (HomologicalComplex.quasiIso (ModuleCat.{max v u} C') (ComplexShape.up ℤ)) (Iso.refl _)
  have : EC.functor.IsRightAdjoint := EC.symm.toAdjunction.isRightAdjoint
  let beta : DerivedCategory.Q ⋙ (G ⋙ EC.functor) ⟶
      (CochainComplex.tensorRightLarge.{u, max v u} N ⋙ DerivedCategory.Q) ⋙ EC.functor :=
    (Functor.associator DerivedCategory.Q G EC.functor).inv ≫ Functor.whiskerRight alphaG EC.functor
  let eF : S.F ≅ G ⋙ EC.functor := Functor.leftDerivedNatIso S.F (G ⋙ EC.functor) S.alphaF beta
    (HomologicalComplex.quasiIso (ModuleCat.{max v u} C) (ComplexShape.up ℤ))
    (directTensorRingEquivIso.{u, v} eC eN S)
  exact Functor.isoWhiskerRight (derivedExtensionRingEquivFunctorIso.{u, v} eC S).symm G' ≪≫
    Functor.isoWhiskerLeft S.B eG'.symm ≪≫ S.changeOfRings.symm ≪≫ eF

end Tensor

section Bundle

variable {B C : Type u} [CommRing B] [CommRing C]
  {B' C' : Type (max v u)} [CommRing B'] [CommRing C']

/-- Derived extension of scalars commutes with the equivalences of derived categories given by
isomorphisms of the source and the target. -/
def derivedExtensionBundleRingEquivIso (eB : B' ≃+* B) (eC : C' ≃+* C) (f : B →+* C)
    {N : CochainComplex (ModuleCat.{max v u} C) ℤ} {N' : CochainComplex (ModuleCat.{max v u} C') ℤ}
    (T : DerivedTensorChangeOfRings.{u, u, max v u} f N)
    (T' : DerivedTensorChangeOfRings.{max v u, max v u, max v u}
      (eC.symm.toRingHom.comp (f.comp eB.toRingHom)) N') :
    (CategoryTheory.Equivalence.mapDerivedCategory
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eB)).functor ⋙
          T'.B ≅
      T.B ⋙ (CategoryTheory.Equivalence.mapDerivedCategory
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)).functor :=
  letI α : DerivedCategory.Q ⋙ T.B ⟶
      (ModuleCat.extendScalars.{u, u, max v u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q := T.alphaB
  letI α' : DerivedCategory.Q ⋙ T'.B ⟶ (ModuleCat.extendScalars.{max v u, max v u, max v u}
      (eC.symm.toRingHom.comp (f.comp eB.toRingHom))).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q := T'.alphaB
  have : T.B.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} B) (ComplexShape.up ℤ)) := T.isLeftDerivedB
  have : T'.B.IsLeftDerivedFunctor α'
      (HomologicalComplex.quasiIso (ModuleCat.{max v u} B') (ComplexShape.up ℤ)) :=
    T'.isLeftDerivedB
  derivedExtensionRingEquivIso.{u, max v u} eB eC f T.B α T'.B α'

/-- The functor `K ↦ K ⊗ N` for a ring homomorphism commutes with the equivalences of derived
categories given by isomorphisms of its source and its target. -/
def derivedTensorBundleRingEquivIsoOfFactorIso (eB : B' ≃+* B) (eC : C' ≃+* C) (f : B →+* C)
    (N : CochainComplex (ModuleCat.{max v u} C) ℤ)
    (N' : CochainComplex (ModuleCat.{max v u} C') ℤ)
    (eN : (CochainComplex.restrictScalarsLarge.{0, u, max v u} eC.symm.toRingHom).obj N' ≅ N)
    (T : DerivedTensorChangeOfRings.{u, u, max v u} f N)
    (T' : DerivedTensorChangeOfRings.{max v u, max v u, max v u}
      (eC.symm.toRingHom.comp (f.comp eB.toRingHom)) N') :
    letI EB := Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eB)
    letI EC := Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)
    EB.functor ⋙ T'.F ≅ T.F ⋙ EC.functor := by
  let EB := Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eB)
  let EC := Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eC)
  let hG : EC.functor ⋙ T'.G ≅ T.G ⋙ EC.functor :=
    derivedTensorRingEquivIsoG.{u, max v u} eC N N' eN T.G T.alphaG T'.G T'.alphaG
  exact Functor.isoWhiskerLeft EB.functor T'.changeOfRings ≪≫
    (Functor.associator EB.functor T'.B T'.G).symm ≪≫
    Functor.isoWhiskerRight (derivedExtensionBundleRingEquivIso.{u, v} eB eC f T T') T'.G ≪≫
    Functor.associator T.B EC.functor T'.G ≪≫
    Functor.isoWhiskerLeft T.B hG ≪≫
    (Functor.associator T.B T.G EC.functor).symm ≪≫
    Functor.isoWhiskerRight T.changeOfRings.symm EC.functor

end Bundle

end DCAG.DerivedRingEquivIso

namespace Dualizing

variable {R A : Type u} [CommRing R] [CommRing A]

/-- If `A` is a perfect `R`-module, then `ULift A` is a perfect `ULift R`-module. -/
theorem isPerfectModule_ulift_ringEquiv (f : R →+* A)
    (hperf : letI := f.toAlgebra
      DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := R) A) :
    letI eR : ULift.{max v u} R ≃+* R := ULift.ringEquiv
    letI eA : ULift.{max v u} A ≃+* A := ULift.ringEquiv
    letI f' : ULift.{max v u} R →+* ULift.{max v u} A :=
      eA.symm.toRingHom.comp (f.comp eR.toRingHom)
    letI := f'.toAlgebra
    DCAG.Perfect.IsPerfectModule.{max v u, max v u, max v u + 1}
      (R := ULift.{max v u} R) (ULift.{max v u} A) := by
  let := f.toAlgebra
  let eR : ULift.{max v u} R ≃+* R := ULift.ringEquiv
  exact DCAG.Perfect.isPerfect_of_iso
    (((ModuleCat.restrictScalars.{max v u} eR.toRingHom).mapDerivedCategorySingleFunctor
      0).app (ModuleCat.of R (ULift.{max v u} A))).symm
    (DCAG.Perfect.isPerfect_restrictScalars_ringEquiv.{u, max v u, max v u} eR
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
        (ModuleCat.of R (ULift.{max v u} A)))
      (DCAG.Perfect.isPerfectModule_ulift.{u, max v u, u + 1, max v u + 1, u} A hperf))

/-- Functors are isomorphic if their composites with an equivalence are. -/
private def cancelPostcompEquivalence {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    {X Y : 𝒞 ⥤ 𝒟} (E : 𝒟 ≌ ℰ) (e : X ⋙ E.functor ≅ Y ⋙ E.functor) : X ≅ Y :=
  (Functor.rightUnitor X).symm ≪≫ Functor.isoWhiskerLeft X E.unitIso ≪≫
    (Functor.associator X E.functor E.inverse).symm ≪≫
    Functor.isoWhiskerRight e E.inverse ≪≫
    Functor.associator Y E.functor E.inverse ≪≫
    Functor.isoWhiskerLeft Y E.unitIso.symm ≪≫ Functor.rightUnitor Y

/-- If `L` represents `RHom_R(A, R)`, then `L` as a complex of `ULift A`-modules represents `RHom`
from `ULift A` to `ULift R` over `ULift R`. -/
private theorem nonempty_iso_derivedHom_ulift (f : R →+* A)
    (L : CochainComplex (ModuleCat.{max v u} A) ℤ)
    (hL : Nonempty (DerivedCategory.Q.obj L ≅
      (Dualizing.derivedHom.{u, v} f).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
          (ModuleCat.of R (ULift.{max v u} R)))))
    (eA : ULift.{max v u} A ≃+* A) :
    letI eR : ULift.{max v u} R ≃+* R := ULift.ringEquiv
    Nonempty (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u}
          eA).mapHomologicalComplex (ComplexShape.up ℤ)).functor.obj L) ≅
      (Dualizing.derivedHom.{max v u, max v u}
        (eA.symm.toRingHom.comp (f.comp eR.toRingHom))).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{max v u} (ULift.{max v u} R)) 0).obj
            (ModuleCat.of (ULift.{max v u} R) (ULift.{max v u} R)))) := by
  let eR : ULift.{max v u} R ≃+* R := ULift.ringEquiv
  let eH := DCAG.DerivedRingEquivIso.derivedHomRingEquivIso.{u, max v u} eR eA f
  let s := ((ModuleCat.restrictScalars.{max v u} eR.toRingHom).mapDerivedCategorySingleFunctor
    0).app (ModuleCat.of R (ULift.{max v u} R))
  exact hL.map fun e ↦ ((ModuleCat.restrictScalars.{max v u}
      eA.toRingHom).mapDerivedCategoryFactors.app L).symm ≪≫
    (CategoryTheory.Equivalence.mapDerivedCategory
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u}
        eA)).functor.mapIso e ≪≫ (eH.app _).symm ≪≫
    (Dualizing.derivedHom.{max v u, max v u}
      (eA.symm.toRingHom.comp (f.comp eR.toRingHom))).mapIso s

/-- Let `f : R ⟶ A` make `A` a perfect `R`-module and let `L` represent `RHom_R(A, R)` in `D(A)`.
Then `RHom_R(A, -)` is `K ↦ K ⊗ L`, for modules in any universe that contains the rings. -/
@[stacks 0BZE "for modules in any universe"]
theorem nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect_anyModuleUniverse (f : R →+* A)
    (hperf : letI := f.toAlgebra
      DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := R) A)
    (L : CochainComplex (ModuleCat.{max v u} A) ℤ)
    (hL : Nonempty (DerivedCategory.Q.obj L ≅
      (Dualizing.derivedHom.{u, v} f).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
          (ModuleCat.of R (ULift.{max v u} R))))) :
    Nonempty (Dualizing.derivedHom.{u, v} f ≅
      (canonicalDerivedTensorChangeOfRings.{u, u, max v u} f L).F) := by
  let eR : ULift.{max v u} R ≃+* R := ULift.ringEquiv
  let eA : ULift.{max v u} A ≃+* A := ULift.ringEquiv
  let f' : ULift.{max v u} R →+* ULift.{max v u} A :=
    eA.symm.toRingHom.comp (f.comp eR.toRingHom)
  let ER := Equivalence.mapDerivedCategory
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eR)
  let eqA := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max v u, u, max v u} eA
  let EA := Equivalence.mapDerivedCategory eqA
  let ecA := eqA.mapHomologicalComplex (ComplexShape.up ℤ)
  let L' := ecA.functor.obj L
  let eH := DCAG.DerivedRingEquivIso.derivedHomRingEquivIso.{u, max v u} eR eA f
  obtain ⟨e'⟩ := Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect.{max v u}
    f' (isPerfectModule_ulift_ringEquiv.{u, v} f hperf) L'
      (nonempty_iso_derivedHom_ulift.{u, v} f L hL eA)
  exact ⟨cancelPostcompEquivalence EA (eH.symm ≪≫ Functor.isoWhiskerLeft ER.functor e' ≪≫
    DCAG.DerivedRingEquivIso.derivedTensorBundleRingEquivIsoOfFactorIso.{u, max v u}
      eR eA f L L' (ecA.unitIso.app L).symm
      (canonicalDerivedTensorChangeOfRings.{u, u, max v u} f L)
      (canonicalDerivedTensorChangeOfRings.{max v u, max v u, max v u} f' L'))⟩

end Dualizing

end
