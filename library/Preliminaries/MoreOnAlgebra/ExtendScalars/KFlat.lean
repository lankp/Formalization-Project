/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedChangeOfRings.lean
StacksFrontier/Homology/Tor/DerivedExtensionScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Module.ULift
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.MoreOnAlgebra.Tor.KFlatDerivedFunctor
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Extension of scalars and K-flat complexes

Let `f : R →+* A` be a homomorphism of commutative rings.  K-flat complexes compute the left derived
functor of extension of scalars along `f`.  The universes of the two rings and of the modules are
independent.

## Main results

* `CochainComplex.DerivedTensor.KFlatDerived.tensorLeftMapComplexIso`: the tensor product with a
  module, degree by degree, is the tensor product with the complex of this module in degree `0`.
* `CochainComplex.DerivedTensor.KFlatDerived.quasiIso_extendScalars_map_of_kFlat`: extension of
  scalars preserves quasi-isomorphisms between K-flat complexes.
* `CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat`: every left derived
  functor of extension of scalars agrees with it on K-flat complexes.
* `CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_extension_postcomp`: its composite
  with any functor is a left derived functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory HomologicalComplex

namespace CochainComplex.DerivedTensor.KFlatDerived

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

section Single

universe v u

variable {R : Type u} [CommRing R] (N : ModuleCat.{max u v} R)
  (K : CochainComplex (ModuleCat.{max u v} R) ℤ)

/-- In degree `n`, the tensor product of the complex `N` in degree `0` with `K` is `N ⊗ K.X n`. -/
lemma isIso_ιTensorObj_single (n : ℤ) :
    IsIso (ιTensorObj ((CochainComplex.singleFunctor _ 0).obj N) K 0 n n (zero_add n)) := by
  refine ⟨mapBifunctorDesc fun p q h ↦ if hp : p = 0 then eqToHom ?_ else 0, ?_, ?_⟩
  · obtain rfl := hp
    obtain rfl : q = n := (zero_add q).symm.trans h
    rfl
  · exact (ι_mapBifunctorDesc _ _ _ _).trans (by simp)
  · refine mapBifunctor.hom_ext fun p q h ↦ ?_
    by_cases hp : p = 0
    · obtain rfl := hp
      obtain rfl : q = n := (zero_add q).symm.trans h
      rw [ι_mapBifunctorDesc_assoc]
      simp
    · exact ((tensorRight (K.X q)).map_isZero
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 N p hp)).eq_of_src _ _

/-- The differential of the tensor product of the complex `N` in degree `0` with `K` is that of `K`,
tensored with `N`. -/
private lemma ιTensorObj_single_d (i : ℤ) :
    ιTensorObj ((CochainComplex.singleFunctor _ 0).obj N) K 0 i i (zero_add i) ≫
        ((CochainComplex.tleftCochain ((CochainComplex.singleFunctor _ 0).obj N)).obj K).d i (i + 1)
          =
      (tensorLeft N).map (K.d i (i + 1)) ≫
        ιTensorObj ((CochainComplex.singleFunctor _ 0).obj N) K 0 (i + 1) (i + 1) (zero_add _) := by
  have h₁ : (ComplexShape.up ℤ).Rel 0 1 := zero_add 1
  have h₂ : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  refine (Preadditive.comp_add _ _ _ _ _ _).trans ?_
  refine (congrArg₂ (· + ·) (mapBifunctor.ι_D₁ ..) (mapBifunctor.ι_D₂ ..)).trans ?_
  rw [mapBifunctor.d₁_eq _ _ _ _ h₁ i (i + 1) (add_comm 1 i),
    mapBifunctor.d₂_eq _ _ _ _ 0 h₂ (i + 1) (zero_add _),
    CochainComplex.singleFunctor_obj_d N 0 0 1]
  simp only [curriedTensor_obj_obj, ComplexShape.ε₁_def, Functor.map_zero, Limits.zero_app,
    Limits.zero_comp, smul_zero, ComplexShape.ε₂_def, ComplexShape.ε_zero, curriedTensor_obj_map,
    one_smul]
  exact zero_add _

/-- The tensor product with a module, degree by degree, is the tensor product with the complex of
this module in degree `0`. -/
def tensorLeftMapComplexIso : (tensorLeft N).mapHomologicalComplex (.up ℤ) ≅
    CochainComplex.tleftCochain ((CochainComplex.singleFunctor _ 0).obj N) :=
  NatIso.ofComponents (fun K ↦ Hom.isoOfComponents (fun n ↦
      @asIso _ _ _ _ _ (isIso_ιTensorObj_single N K n)) (by
    rintro i _ rfl
    exact ιTensorObj_single_d N K i)) fun {K L} f ↦ by
      ext n : 1
      refine Eq.trans ?_ (ι_mapBifunctorMap (𝟙 ((CochainComplex.singleFunctor _ 0).obj N)) f
        (curriedTensor (ModuleCat.{max u v} R)) (.up ℤ) 0 n n (zero_add n)).symm
      exact ((congrArg (· ≫ _) (id_whiskerRight N _)).trans (Category.id_comp _)).symm

end Single

universe uR uA v wR wA

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- Restriction of scalars after extension of scalars is the tensor product with `A`, here a module
of the larger universe. -/
private def extensionUnderlyingIso :
    ModuleCat.extendScalars.{uR, uA, max v uR uA} f ⋙ ModuleCat.restrictScalars f ≅
      letI := ModuleCat.liftedModuleMonoidal.{uR, max v uA} (R := R)
      tensorLeft ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{max v uR} A))) :=
  letI := f.toAlgebra
  letI := ModuleCat.liftedModuleMonoidal.{uR, max v uA} (R := R)
  NatIso.ofComponents (fun M ↦ (TensorProduct.congr (ULift.moduleEquiv : ULift.{max v uR} A ≃ₗ[R] A)
    (LinearEquiv.refl R M)).symm.toModuleIso) fun _ ↦ by
      ext : 1
      exact TensorProduct.ext' fun _ _ ↦ rfl

/-- Extension of scalars preserves quasi-isomorphisms between K-flat complexes. -/
@[ega "III 6.10.3" "(ii), special case"]
theorem quasiIso_extendScalars_map_of_kFlat
    {K L : CochainComplex (ModuleCat.{max v uR uA} R) ℤ} (s : K ⟶ L)
    [QuasiIso s] (hK : CochainComplex.KFlat.{uR, max v uA} K)
    (hL : CochainComplex.KFlat.{uR, max v uA} L) :
    QuasiIso ((extendScalarsLarge f).map s) := by
  let := ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA} (R := R)
  let := ModuleCat.liftedModuleMonoidal.{uR, max v uA} (R := R)
  have := ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA} (R := R)
  let N := (ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{max v uR} A))
  let e : extendScalarsLarge f ⋙ restrictScalarsLarge f ≅
      CochainComplex.tleftCochain ((CochainComplex.singleFunctor _ 0).obj N) :=
    Functor.mapHomologicalComplexCompIso (extensionUnderlyingIso f) (.up ℤ) ≪≫
      tensorLeftMapComplexIso.{max v uA, uR} N
  have h := quasiIso_tleftCochain_map.{uR, max v uA} s hK hL
    ((CochainComplex.singleFunctor _ 0).obj N)
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars f)]
  rw [← HomologicalComplex.mem_quasiIso_iff] at h ⊢
  exact ((HomologicalComplex.quasiIso _ _).arrow_mk_iso_iff
    ((Functor.mapArrowFunctor _ _).mapIso e |>.app (Arrow.mk s))).2 h

variable [HasDerivedCategory.{wA} (ModuleCat.{max v uR uA} A)]

/-- Extension of scalars on the homotopy category, with values in the derived category.  An
abbreviation, so that the instances for `Qh` apply. -/
abbrev extensionHomotopy :=
  (ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh

/-- `extensionHomotopy` on complexes. -/
def extensionHomotopyFactors :
    HomotopyCategory.quotient _ _ ⋙ extensionHomotopy f ≅
      extendScalarsLarge f ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight ((ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomotopyCategoryFactors
      (.up ℤ)) DerivedCategory.Qh ≪≫ Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (extendScalarsLarge f) (DerivedCategory.quotientCompQhIso _)

/-- `extensionHomotopy` inverts the quasi-isomorphisms between K-flat complexes. -/
lemma isIso_extensionHomotopy_map
    {X Y : HomotopyCategory (ModuleCat.{max v uR uA} R) (.up ℤ)} (s : X ⟶ Y)
    (hs : HomotopyCategory.quasiIso _ (.up ℤ) s)
    (hX : CochainComplex.KFlat.{uR, max v uA} X.as)
    (hY : CochainComplex.KFlat.{uR, max v uA} Y.as) :
    IsIso ((extensionHomotopy f).map s) := by
  obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective s
  have : QuasiIso s := (HomotopyCategory.quotient_map_mem_quasiIso_iff s).1 hs
  have := quasiIso_extendScalars_map_of_kFlat f s hX hY
  exact (NatIso.isIso_map_iff (extensionHomotopyFactors f) s).2
    (inferInstanceAs (IsIso (DerivedCategory.Q.map ((extendScalarsLarge f).map s))))

variable [HasDerivedCategory.{wR} (ModuleCat.{max v uR uA} R)]
  (F : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤ DerivedCategory (ModuleCat.{max v uR uA} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶ extendScalarsLarge f ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (.up ℤ))]

/-- The comparison of a left derived functor of extension of scalars is invertible on K-flat
complexes. -/
theorem isIso_extensionCounit_app_of_kFlat (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max v uA} K) : IsIso (comparison.app K) :=
  isIso_app_of_kFlat.{max v uA, uR} _ (extensionHomotopy f) (extensionHomotopyFactors f)
    (isIso_extensionHomotopy_map f) F comparison K hK

/-- The composite of a left derived functor of extension of scalars with any functor is a left
derived functor. -/
theorem isLeftDerivedFunctor_extension_postcomp {E : Type*} [Category* E]
    (H : DerivedCategory (ModuleCat.{max v uR uA} A) ⥤ E) :
    (F ⋙ H).IsLeftDerivedFunctor
      ((Functor.associator DerivedCategory.Q F H).inv ≫ whiskerRight comparison H)
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (.up ℤ)) :=
  isLeftDerivedFunctor_postcomp_of_isIso_on_kFlat.{max v uA, uR} _ (extensionHomotopy f)
    (extensionHomotopyFactors f) F comparison (isIso_extensionCounit_app_of_kFlat f F comparison) H

end CochainComplex.DerivedTensor.KFlatDerived

end
