/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/DerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundlePerfectAnyModuleUniverse
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Bounded
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.IteratedDerivedChangeOfRings
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
import Preliminaries.MoreOnAlgebra.Projective.Invertible

/-!
# The algebraic upper shriek as a derived tensor product

Let `f : R → A` be a perfect ring homomorphism.  Then `f^!(K) = K ⊗_R^L f^!(R)`, naturally in `K` in
`D(R)` ([Stacks, Tag 0BZU]).  Here `f^!` is the upper shriek functor of a polynomial presentation of
`f` with polynomial algebra `P`, and `f` is perfect if `A` is a perfect `P`-module.

## Main definitions

* `Dualizing.derivedTensorProductOver`: the functor `- ⊗_R^L L : D(R) ⥤ D(A)` for `L` in `D(A)`.

## Main results

In the namespace `Dualizing`:

* `derivedTensorRepresentative_congr`: `- ⊗_R^L N` depends only on the class of `N` in `D(A)`.
* `PolynomialPresentation.nonempty_derivedHom_iso_canonicalDerivedTensor_presentation`:
  `RHom_P(A, K) = K ⊗_P^L RHom_P(A, P)`.
* `PolynomialPresentation.upperShriekFunctor_iso_derivedTensorProduct`: the formula for `f^!`.

## Implementation notes

The derived tensor product with an object of `D(A)` is formed with a complex that represents it.
Two such complexes are related by a fraction of quasi-isomorphisms, so the isomorphisms are stated
to exist.

## References

* [Stacks Project, Tag 0BZU](https://stacks.math.columbia.edu/tag/0BZU)
* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
-/

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CochainComplex.DerivedTensor
open scoped TensorProduct ChangeOfRings

attribute [local instance 10000] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- The tensor product with a complex `N` on the right, followed by a shift, is the tensor product
with the shift of `N`. -/
private def trightCochainShiftIso
    (C : Type*) [Category* C] [Preadditive C] [MonoidalCategory C]
    [CategoryTheory.MonoidalPreadditive C] [Limits.HasColimits C] (N : CochainComplex C ℤ) (n : ℤ) :
    CochainComplex.trightCochain N ⋙ shiftFunctor (CochainComplex C ℤ) n ≅
      CochainComplex.trightCochain ((shiftFunctor (CochainComplex C ℤ) n).obj N) := by
  let T := (curriedTensor C).map₂CochainComplex
  letI : T.CommShift₂Int := inferInstance
  exact Iso.symm <| NatIso.ofComponents (fun K ↦ ((T.obj K).commShiftIso n).app N) (by
    intro K L f
    let : NatTrans.CommShift (T.map f) ℤ := inferInstance
    simpa [T, CochainComplex.trightCochain] using (NatTrans.shift_app_comm (T.map f) n N).symm)

/-- The tensor product over `R` with a complex `N` of `A`-modules, followed by a shift, is the
tensor product with the shift of `N`. -/
private def derivedTensorDirectShiftIso
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (N N' : CochainComplex (ModuleCat.{max v u} A) ℤ) (n : ℤ)
    (hN' : N' = (shiftFunctor (CochainComplex (ModuleCat.{max v u} A) ℤ) n).obj N) :
    (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N).directTensor ⋙
        shiftFunctor (CochainComplex (ModuleCat.{max v u} A) ℤ) n ≅
      (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N').directTensor := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N
  let T' := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N'
  let Sc := shiftFunctor (CochainComplex (ModuleCat.{max v u} A) ℤ) n
  letI : MonoidalCategoryStruct (ModuleCat.{max v u} A) :=
    ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
  letI : MonoidalCategory (ModuleCat.{max v u} A) :=
    ModuleCat.liftedModuleMonoidal.{u, max v u}
  let eShift : CochainComplex.trightCochain N ⋙ Sc ≅ CochainComplex.trightCochain N' := by
    rw [hN']
    exact trightCochainShiftIso (ModuleCat.{max v u} A) N n
  let eAssociator :=
    (Functor.associator (CochainComplex.extendScalarsLarge f) (CochainComplex.trightCochain N)
      Sc).symm
  let e₁ := Functor.isoWhiskerRight T.directTensorComparison Sc
  let e₂ := Functor.isoWhiskerLeft (CochainComplex.extendScalarsLarge f) eShift
  let e₃ := T'.directTensorComparison.symm
  exact (e₁ ≪≫ eAssociator) ≪≫ (e₂ ≪≫ e₃)

/-- The derived tensor product over `R` with a complex `N` of `A`-modules, followed by a shift, is
the derived tensor product with the shift of `N`. -/
private def derivedTensorPostcomposeShiftIso
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (N N' : CochainComplex (ModuleCat.{max v u} A) ℤ) (n : ℤ)
    (hN' : N' = (shiftFunctor (CochainComplex (ModuleCat.{max v u} A) ℤ) n).obj N) :
    (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N).F ⋙
        shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) n ≅
      (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N').F := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N
  let T' := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N'
  let Q_R := DerivedCategory.Q (C := ModuleCat.{max v u} R)
  let Q_A := DerivedCategory.Q (C := ModuleCat.{max v u} A)
  let W := HomologicalComplex.quasiIso (ModuleCat.{max v u} R) (ComplexShape.up ℤ)
  let Sd := shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) n
  let Sc := shiftFunctor (CochainComplex (ModuleCat.{max v u} A) ℤ) n
  let eDirect : T.directTensor ⋙ Sc ≅ T'.directTensor :=
    derivedTensorDirectShiftIso f N N' n hN'
  let eQ : (T.directTensor ⋙ Q_A) ⋙ Sd ≅ (T.directTensor ⋙ Sc) ⋙ Q_A :=
    Functor.associator T.directTensor Q_A Sd ≪≫
      Functor.isoWhiskerLeft T.directTensor (Functor.commShiftIso Q_A n).symm ≪≫
      (Functor.associator T.directTensor Sc Q_A).symm
  let eAll : (T.directTensor ⋙ Q_A) ⋙ Sd ≅ T'.directTensor ⋙ Q_A :=
    eQ ≪≫ Functor.isoWhiskerRight eDirect Q_A
  let α₁ : Q_R ⋙ (T.F ⋙ Sd) ⟶ (T.directTensor ⋙ Q_A) ⋙ Sd :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight T.alphaF Sd
  let α : Q_R ⋙ (T.F ⋙ Sd) ⟶ T'.directTensor ⋙ Q_A := α₁ ≫ eAll.hom
  have hPost : (T.F ⋙ Sd).IsRightKanExtension α₁ := by
    rw [Functor.isRightKanExtension_postcompose₂_iff T.F T.alphaF Sd]
    exact T.isLeftDerivedF.isRightKanExtension
  have hKan : (T.F ⋙ Sd).IsRightKanExtension α :=
    (Functor.isRightKanExtension_iff_of_iso₂ α₁ α eAll (Iso.refl _) (by simp [α])).mp hPost
  letI : T'.F.IsLeftDerivedFunctor T'.alphaF W := T'.isLeftDerivedF
  letI : (T.F ⋙ Sd).IsLeftDerivedFunctor α W :=
    (Functor.isLeftDerivedFunctor_iff_isRightKanExtension (T.F ⋙ Sd) α W).2 hKan
  exact (Functor.leftDerivedNatIso T'.F (T.F ⋙ Sd) T'.alphaF α W (Iso.refl _)).symm

/-- Extension of scalars along `R → A` is `A ⊗_R M`. -/
def extendScalarsTensorIsoUnit
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (M : ModuleCat.{max v u} R) :
    (ModuleCat.extendScalars.{u, u, max v u} (algebraMap R A)).obj M ≅
      ModuleCat.of A (A ⊗[R] M) := by
  change (letI := (algebraMap R A).toAlgebra
    ModuleCat.of A (TensorProduct R A M)) ≅ _
  rw [toAlgebra_algebraMap]

/-- Extension of scalars takes `R` in degree zero to `A` in degree zero. -/
def extendScalarsComplexUnitIso
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) :
    (CochainComplex.extendScalarsLarge f).obj
        (HomologicalComplex.tensorUnit (ModuleCat.{max v u} R) (ComplexShape.up ℤ)) ≅
      HomologicalComplex.tensorUnit (ModuleCat.{max v u} A) (ComplexShape.up ℤ) := by
  let F := ModuleCat.extendScalars.{u, u, max v u} f
  letI : F.Additive := ModuleCat.additive_extendScalars f
  letI : Algebra R A := f.toAlgebra
  let U_R := MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} R)
  let U_A := MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} A)
  let eTensor : F.obj U_R ≅ ModuleCat.of A (A ⊗[R] ULift.{v, u} R) := by
    change (ModuleCat.extendScalars.{u, u, max v u} (algebraMap R A)).obj U_R ≅ _
    exact extendScalarsTensorIsoUnit U_R
  let eModule : ModuleCat.of A (A ⊗[R] ULift.{v, u} R) ≅ U_A :=
    LinearEquiv.toModuleIso
      (((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A)
        (ULift.moduleEquiv : ULift.{v, u} R ≃ₗ[R] R)).trans
        (TensorProduct.AlgebraTensorModule.rid R A A)).trans
        (ULift.moduleEquiv : ULift.{v, u} A ≃ₗ[A] A).symm)
  exact (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app U_R ≪≫
    (CochainComplex.singleFunctor (ModuleCat.{max v u} A) 0).mapIso (eTensor ≪≫ eModule)

/-- `R ⊗_R^L N = N` for a complex `N` of `A`-modules. -/
def derivedTensorUnitEvaluationIso
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (N : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f N).F.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
          (MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} R))) ≅
      (DerivedCategory.Q (C := ModuleCat.{max v u} A)).obj N := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f N
  let U_R := HomologicalComplex.tensorUnit (ModuleCat.{max v u} R) (ComplexShape.up ℤ)
  let U_A := HomologicalComplex.tensorUnit (ModuleCat.{max v u} A) (ComplexShape.up ℤ)
  let R₀ := (DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
    (MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} R))
  let Q_R := DerivedCategory.Q (C := ModuleCat.{max v u} R)
  let Q_A := DerivedCategory.Q (C := ModuleCat.{max v u} A)
  let hR₀ : R₀ ≅ Q_R.obj U_R := by
    change ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
        (MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} R))) ≅ _
    exact (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{max v u} R) 0).app _
  have hU : CochainComplex.KFlat U_R := by
    intro M hM
    exact HomologicalComplex.Acyclic.of_iso (HomologicalComplex.rightUnitor M).symm hM
  have hα : IsIso (T.alphaF.app U_R) := T.isIso_alphaF U_R hU
  let eDirect := T.directTensorComparison.app U_R
  let eTensor : (CochainComplex.trightCochain N).obj U_A ≅ N := HomologicalComplex.leftUnitor N
  let e : T.directTensor.obj U_R ≅ N :=
    T.directTensorComparison.app U_R ≪≫
      (CochainComplex.trightCochain N).mapIso (extendScalarsComplexUnitIso f) ≪≫
        HomologicalComplex.leftUnitor N
  exact asIso (T.F.map hR₀.hom) ≪≫ asIso (T.alphaF.app U_R) ≪≫ Q_A.mapIso e

/-- For a flat homomorphism `f : R → S`, the functor `- ⊗_R^L S` is extension of scalars applied to
each term. -/
private def canonicalTensorUnitIsoMapDerivedCategory
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Flat) :
    letI : MonoidalCategoryStruct (ModuleCat.{max v u} S) :=
      ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
    letI : MonoidalCategory (ModuleCat.{max v u} S) :=
      ModuleCat.liftedModuleMonoidal.{u, max v u}
    letI : Limits.PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, max v u} f) :=
      ModuleCat.extendScalars_preservesFiniteLimits_of_flat' f hf
    letI : Limits.PreservesFiniteColimits (ModuleCat.extendScalars.{u, u, max v u} f) :=
      inferInstance
    (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f
      (HomologicalComplex.tensorUnit (ModuleCat.{max v u} S) (ComplexShape.up ℤ))).F ≅
    (ModuleCat.extendScalars.{u, u, max v u} f).mapDerivedCategory := by
  letI : MonoidalCategoryStruct (ModuleCat.{max v u} S) :=
    ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
  letI : MonoidalCategory (ModuleCat.{max v u} S) :=
    ModuleCat.liftedModuleMonoidal.{u, max v u}
  let F := ModuleCat.extendScalars.{u, u, max v u} f
  let N := HomologicalComplex.tensorUnit (ModuleCat.{max v u} S) (ComplexShape.up ℤ)
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N
  let eTensor : CochainComplex.tensorRightLarge.{u, max v u} N ≅
      𝟭 (CochainComplex (ModuleCat.{max v u} S) ℤ) :=
    CochainComplex.trightCochainTensorUnitIso (ModuleCat.{max v u} S)
  let eDirect : T.directTensor ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) := by
    simpa [T, N, F, CochainComplex.extendScalarsLarge] using
      (T.directTensorComparison ≪≫
        Functor.isoWhiskerLeft (CochainComplex.extendScalarsLarge f) eTensor ≪≫
        Functor.rightUnitor (CochainComplex.extendScalarsLarge f))
  let W := HomologicalComplex.quasiIso (ModuleCat.{max v u} R) (ComplexShape.up ℤ)
  letI : Limits.PreservesFiniteLimits F :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat' f hf
  letI : Limits.PreservesFiniteColimits F := inferInstance
  letI : F.Additive := inferInstance
  have hmap : F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactors.hom W :=
    Functor.isLeftDerivedFunctor_of_inverts W _ F.mapDerivedCategoryFactors
  exact Functor.leftDerivedNatIso T.F F.mapDerivedCategory T.alphaF
    F.mapDerivedCategoryFactors.hom W (Functor.isoWhiskerRight eDirect DerivedCategory.Q)

/-- Two complexes that are isomorphic in the derived category receive quasi-isomorphisms from one
complex. -/
lemma exists_common_source_for_iso
    {A : Type u} [CommRing A]
    (L N : CochainComplex (ModuleCat.{max v u} A) ℤ)
    (e : (DerivedCategory.Qh (C := ModuleCat.{max v u} A)).obj
        ((HomotopyCategory.quotient (ModuleCat.{max v u} A) (ComplexShape.up ℤ)).obj L) ≅
      (DerivedCategory.Qh (C := ModuleCat.{max v u} A)).obj
        ((HomotopyCategory.quotient (ModuleCat.{max v u} A) (ComplexShape.up ℤ)).obj N)) :
    ∃ (K : CochainComplex (ModuleCat.{max v u} A) ℤ) (a : K ⟶ L) (b : K ⟶ N),
      QuasiIso a ∧ QuasiIso b := by
  let Q := HomotopyCategory.quotient (ModuleCat.{max v u} A) (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso (ModuleCat.{max v u} A) (ComplexShape.up ℤ)
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction
    (DerivedCategory.Qh (C := ModuleCat.{max v u} A)) W e.hom
  have : IsIso (φ.map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W)) := by
    rw [← hφ]
    infer_instance
  have : IsIso (DerivedCategory.Qh.map φ.s) :=
    Localization.inverts DerivedCategory.Qh W φ.s φ.hs
  have : IsIso (DerivedCategory.Qh.map φ.f) := by
    rw [← φ.map_s_comp_map DerivedCategory.Qh (Localization.inverts DerivedCategory.Qh W)]
    infer_instance
  have hf : W φ.f := (DerivedCategory.isIso_Qh_map_iff φ.f).1 inferInstance
  obtain ⟨s, hs⟩ := Q.map_surjective φ.s
  obtain ⟨g, hg⟩ := Q.map_surjective φ.f
  refine ⟨φ.X'.as, s, g, ?_, ?_⟩
  · exact (HomologicalComplex.mem_quasiIso_iff s).2
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff s).1 (hs ▸ φ.hs))
  · exact (HomologicalComplex.mem_quasiIso_iff g).2
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff g).1 (hg ▸ hf))

/-- **The functor `- ⊗_R^L N` depends, up to isomorphism, only on the class of the complex `N` in
`D(A)`.** -/
theorem derivedTensorRepresentative_congr
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (L N : CochainComplex (ModuleCat.{max v u} A) ℤ)
    (e : (DerivedCategory.Qh (C := ModuleCat.{max v u} A)).obj
        ((HomotopyCategory.quotient (ModuleCat.{max v u} A) (ComplexShape.up ℤ)).obj L) ≅
      (DerivedCategory.Qh (C := ModuleCat.{max v u} A)).obj
        ((HomotopyCategory.quotient (ModuleCat.{max v u} A) (ComplexShape.up ℤ)).obj N)) :
    Nonempty ((CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f L).F ≅
      (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f N).F) := by
  obtain ⟨K, a, b, ha, hb⟩ := exists_common_source_for_iso L N e
  let T₀ := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f K
  let TL := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f L
  let TN := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f N
  let : MonoidalCategoryStruct (ModuleCat.{max v u} A) :=
    ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
  let : MonoidalCategory (ModuleCat.{max v u} A) :=
    ModuleCat.liftedModuleMonoidal.{u, max v u}
  obtain ⟨tL, -, htL⟩ :=
    CochainComplex.DerivedTensor.exists_derivedTensorNatTrans_isIso_of_quasiIso.{u, u, v}
      f a T₀.F TL.F T₀.directCounit TL.directCounit
  obtain ⟨tN, -, htN⟩ :=
    CochainComplex.DerivedTensor.exists_derivedTensorNatTrans_isIso_of_quasiIso.{u, u, v}
      f b T₀.F TN.F T₀.directCounit TN.directCounit
  have : IsIso tL := htL ha
  have : IsIso tN := htN hb
  exact ⟨(asIso tL).symm ≪≫ asIso tN⟩

/-- Isomorphic objects of `D(A)` have isomorphic derived tensor products over `R`. -/
private theorem derivedTensorProductOver_congr
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (L N : DerivedCategory (ModuleCat.{max v u} A)) (e : L ≅ N) :
    Nonempty ((CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f
        ((DerivedCategory.Qh (C := ModuleCat.{max v u} A)).objPreimage L).as).F ≅
      (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f
        ((DerivedCategory.Qh (C := ModuleCat.{max v u} A)).objPreimage N).as).F) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{max v u} A) (ComplexShape.up ℤ)
  let Qh := DerivedCategory.Qh (C := ModuleCat.{max v u} A)
  let Lc := (Qh.objPreimage L).as
  let Nc := (Qh.objPreimage N).as
  let eL : Qh.obj (Q.obj Lc) ≅ L := Qh.objObjPreimageIso L
  let eN : Qh.obj (Q.obj Nc) ≅ N := Qh.objObjPreimageIso N
  exact derivedTensorRepresentative_congr f Lc Nc (eL ≪≫ e ≪≫ eN.symm)

/-- **The derived tensor product `- ⊗_R^L L : D(R) ⥤ D(A)`** with an object `L` of `D(A)`. -/
def derivedTensorProductOver
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (L : DerivedCategory (ModuleCat.{max v u} A)) :
    DerivedCategory (ModuleCat.{max v u} R) ⥤
      DerivedCategory (ModuleCat.{max v u} A) :=
  (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f
    ((DerivedCategory.Qh (C := ModuleCat.{max v u} A)).objPreimage L).as).F

/-- `- ⊗_R^L L` does not depend on the universe parameter of its construction. -/
private def derivedTensorProductOverUniverseIso
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (L : DerivedCategory (ModuleCat.{max v u} A)) :
    derivedTensorProductOver.{u, v} f L ≅ derivedTensorProductOver.{u, max v u} f L := by
  let Lc := ((DerivedCategory.Qh (C := ModuleCat.{max v u} A)).objPreimage L).as
  change (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, v} f Lc).F ≅
    (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, max v u} f Lc).F
  exact CochainComplex.DerivedTensor.canonicalDerivedTensorUniverseIso.{u, v} f Lc

/-- The derived tensor product with a complex is that with its class in `D(A)`. -/
private theorem nonempty_canonicalDerivedTensor_iso_derivedTensorProductOver
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (N : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    Nonempty ((CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f N).F ≅
      derivedTensorProductOver f ((DerivedCategory.Q (C := ModuleCat.{max v u} A)).obj N)) := by
  let Q := HomotopyCategory.quotient (ModuleCat.{max v u} A) (ComplexShape.up ℤ)
  let Qh := DerivedCategory.Qh (C := ModuleCat.{max v u} A)
  let L := (DerivedCategory.Q (C := ModuleCat.{max v u} A)).obj N
  let Nc := (Qh.objPreimage L).as
  let eL : Qh.obj (Q.obj N) ≅ Qh.obj (Q.obj Nc) :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{max v u} A)).app N ≪≫
      (Qh.objObjPreimageIso L).symm
  exact derivedTensorRepresentative_congr f N Nc eL

/-- A functor `F : D(R) ⥤ D(A)` that is the derived tensor product with a complex is the derived
tensor product with `F(R)`. -/
private theorem nonempty_iso_derivedTensorProductOver_unit
    {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (F : DerivedCategory (ModuleCat.{max v u} R) ⥤ DerivedCategory (ModuleCat.{max v u} A))
    (C : CochainComplex (ModuleCat.{max v u} A) ℤ)
    (e : F ≅
      (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, max v u} f C).F) :
    letI : MonoidalCategoryStruct (ModuleCat.{max v u} R) :=
      ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
    letI : MonoidalCategory (ModuleCat.{max v u} R) :=
      ModuleCat.liftedModuleMonoidal.{u, max v u}
    let R₀ := (DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} R))
    Nonempty (F ≅ derivedTensorProductOver.{u, v} f (F.obj R₀)) := by
  let : MonoidalCategoryStruct (ModuleCat.{max v u} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
  let : MonoidalCategory (ModuleCat.{max v u} R) :=
    ModuleCat.liftedModuleMonoidal.{u, max v u}
  let R₀ := (DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
    (MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} R))
  obtain ⟨eRepresentative⟩ :=
    nonempty_canonicalDerivedTensor_iso_derivedTensorProductOver.{u, max v u} f C
  obtain ⟨eFactor⟩ := derivedTensorProductOver_congr.{u, max v u}
    f ((DerivedCategory.Q (C := ModuleCat.{max v u} A)).obj C) (F.obj R₀)
    (e.app R₀ ≪≫ derivedTensorUnitEvaluationIso.{u, max v u} f C).symm
  have eLarge : F ≅ derivedTensorProductOver.{u, max v u} f (F.obj R₀) :=
    e ≪≫ eRepresentative ≪≫ eFactor
  exact ⟨eLarge ≪≫ (derivedTensorProductOverUniverseIso.{u, v} f (F.obj R₀)).symm⟩

namespace PolynomialPresentation

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

/-- **`RHom_P(A, K) = K ⊗_P^L RHom_P(A, P)`** if `A` is perfect over the polynomial algebra `P` of a
presentation.  See also [Stacks, Tag 0BZE]. -/
theorem nonempty_derivedHom_iso_canonicalDerivedTensor_presentation
    (p : PolynomialPresentation f)
    (hp : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := p.Poly) A) :
    letI : MonoidalCategoryStruct (ModuleCat.{max v u} p.Poly) :=
      ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
    letI : MonoidalCategory (ModuleCat.{max v u} p.Poly) :=
      ModuleCat.liftedModuleMonoidal.{u, max v u}
    let P₀ := (DerivedCategory.singleFunctor (ModuleCat.{max v u} p.Poly) 0).obj
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} p.Poly))
    let L := (DerivedCategory.Qh (C := ModuleCat.{max v u} A)).objPreimage
      ((Dualizing.derivedHom.{u, v} p.toRingHom).obj P₀)
    Nonempty (Dualizing.derivedHom.{u, v} p.toRingHom ≅
      (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, max v u}
        p.toRingHom L.as).F) := by
  let : MonoidalCategoryStruct (ModuleCat.{max v u} p.Poly) :=
    ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
  let : MonoidalCategory (ModuleCat.{max v u} p.Poly) :=
    ModuleCat.liftedModuleMonoidal.{u, max v u}
  let : Algebra p.Poly A := p.toRingHom.toAlgebra
  refine Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect_anyModuleUniverse
    p.toRingHom hp _ ⟨?_⟩
  exact (DerivedCategory.quotientCompQhIso (ModuleCat.{max v u} A)).symm.app _ ≪≫
    DerivedCategory.Qh.objObjPreimageIso _

/-- If `A` is perfect over the polynomial algebra of a presentation of `f : R → A`, then `f^!` is
the derived tensor product over `R` with a complex of `A`-modules. -/
private theorem exists_iso_canonicalDerivedTensor (p : PolynomialPresentation f)
    (hp : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := p.Poly) A) :
    ∃ C : CochainComplex (ModuleCat.{max v u} A) ℤ, Nonempty (p.upperShriekFunctor.{u, v} ≅
      (canonicalDerivedTensorChangeOfRings.{u, u, max v u} f C).F) := by
  let P := p.Poly
  let g : P →+* A := p.toRingHom
  let f₀ : R →+* P := MvPolynomial.C
  let n : ℤ := p.variableCount
  let := ModuleCat.liftedModuleMonoidalStruct.{u, max v u} (R := P)
  let := ModuleCat.liftedModuleMonoidal.{u, max v u} (R := P)
  let P₀ := (DerivedCategory.singleFunctor (ModuleCat.{max v u} P) 0).obj
    (MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} P))
  let LP := (DerivedCategory.Qh (C := ModuleCat.{max v u} A)).objPreimage
    ((Dualizing.derivedHom.{u, v} g).obj P₀)
  have hcompose : g.comp f₀ = f := p.commutes
  obtain ⟨eHom⟩ := p.nonempty_derivedHom_iso_canonicalDerivedTensor_presentation.{u, v} hp
  let K := (shiftFunctor (CochainComplex (ModuleCat.{max v u} A) ℤ) n).obj LP.as
  let Tg := canonicalDerivedTensorChangeOfRings.{u, u, max v u} g LP.as
  let TgShift := canonicalDerivedTensorChangeOfRings.{u, u, max v u} g K
  let E := p.derivedExtension.{u, v}
  let Sd := shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) n
  have eShift : p.upperShriekFunctor.{u, v} ≅ E ⋙ TgShift.F :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft E eHom) Sd ≪≫
      Functor.associator E Tg.F Sd ≪≫
      Functor.isoWhiskerLeft E (derivedTensorPostcomposeShiftIso.{u, max v u} g LP.as K n rfl)
  obtain ⟨C, e⟩ : Σ' C : CochainComplex (ModuleCat.{max v u} A) ℤ, p.upperShriekFunctor.{u, v} ≅
      (CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings.{u, u, max v u}
        (g.comp f₀) C).F :=
    ⟨_, eShift ≪≫ Functor.isoWhiskerRight
      (canonicalTensorUnitIsoMapDerivedCategory.{u, max v u} f₀ p.flat_C).symm TgShift.F ≪≫
      IteratedChangeOfRings.doubleBaseChangeIso.{u, u, u, v} f₀ g _ K⟩
  rw [hcompose] at e
  exact ⟨C, ⟨e⟩⟩

/-- **The formula `f^!(K) = K ⊗_R^L f^!(R)`**, naturally in `K` in `D(R)`, for the upper shriek
functor of a polynomial presentation of `f : R → A`, if `A` is perfect over the polynomial algebra.
-/
@[stacks 0BZU]
theorem upperShriekFunctor_iso_derivedTensorProduct
    (p : PolynomialPresentation f)
    (hp : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule (R := p.Poly) A) :
    letI : MonoidalCategoryStruct (ModuleCat.{max v u} R) :=
      ModuleCat.liftedModuleMonoidalStruct.{u, max v u}
    letI : MonoidalCategory (ModuleCat.{max v u} R) :=
      ModuleCat.liftedModuleMonoidal.{u, max v u}
    let R₀ := (DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{max v u} R))
    Nonempty (p.upperShriekFunctor.{u, v} ≅
      derivedTensorProductOver.{u, v} f (p.upperShriekFunctor.{u, v}.obj R₀)) := by
  obtain ⟨C, ⟨e⟩⟩ := p.exists_iso_canonicalDerivedTensor.{u, v} hp
  exact nonempty_iso_derivedTensorProductOver_unit.{u, v} f _ C e

end PolynomialPresentation

end Dualizing

end
