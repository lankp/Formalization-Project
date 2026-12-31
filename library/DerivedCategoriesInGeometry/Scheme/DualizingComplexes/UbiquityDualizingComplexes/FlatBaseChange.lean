/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UbiquityDualizingComplexes/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Normalized
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.SingleComplexHomology
public import Preliminaries.MoreOnAlgebra.Dualizing.OverField
public import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.FaithfullyFlatDescent
import Preliminaries.DerivedCategories.DerivedCategory.QuasiIsoFromDerivedIso

/-!
# Flat base change of a normalized dualizing complex

Let `A → B` be a flat local homomorphism of Noetherian local rings with `m_A B = m_B`. If `K` is a
normalized dualizing complex of `A`, then `K ⊗_A B` is a normalized dualizing complex of `B`.

## Main results

* `Dualizing.isNormalizedDualizingComplex_extendScalars_of_flat`

## Implementation notes

The base change is the functor on derived categories induced by the exact functor
`ModuleCat.extendScalars`. Its modules are in the maximum of two universes. Finite injective
dimension is read from the vanishing of `Ext` from the residue field ([Stacks, Tag 0AVJ]).

## References

* [Stacks Project, Tag 0AWD](https://stacks.math.columbia.edu/tag/0AWD)
* [Stacks Project, Tag 0DWC](https://stacks.math.columbia.edu/tag/0DWC)
* [Stacks Project, Tag 0AVJ](https://stacks.math.columbia.edu/tag/0AVJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Dualizing

noncomputable section

/-- Extension of scalars to a flat algebra preserves finite limits. -/
local instance extendScalars_preservesFiniteLimits_of_flat
    {A : Type u} {B : Type w} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] :
    Limits.PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, w, v} (algebraMap A B)) :=
  DCAG.PseudoCoherence.preservesFiniteLimits_extendScalars_of_flat _
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- Extension of scalars preserves finite colimits. -/
local instance extendScalars_preservesFiniteColimits
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B] :
    Limits.PreservesFiniteColimits
      (ModuleCat.extendScalars.{u, w, v} (algebraMap A B)) :=
  DCAG.PseudoCoherence.preservesFiniteColimits_extendScalars _

/-- The extension of scalars of a finite module is finite. -/
private theorem finite_extendScalars
    {A : Type u} {B : Type w} [CommRing A] [CommRing B]
    (f : A →+* B) (M : ModuleCat.{v} A) (hM : Module.Finite A M) :
    Module.Finite B ((ModuleCat.extendScalars.{u, w, v} f).obj M) := by
  have : Module.Finite A M := hM
  let : Algebra A B := f.toAlgebra
  exact Module.Finite.base_change A B M

/-- If the cohomology modules of `K` are finite, then so are those of its flat base change. -/
private theorem finiteCohomology_extendScalars
    {A : Type u} {B : Type w} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B]
    (K : DerivedCategory (ModuleCat.{v} A))
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)) :
    ∀ i : ℤ, Module.Finite B
      ((DerivedCategory.homologyFunctor (ModuleCat.{max w v} B) i).obj
        ((ModuleCat.extendScalars.{u, w, v} (algebraMap A B)).mapDerivedCategory.obj K)) := by
  let F := ModuleCat.extendScalars.{u, w, v} (algebraMap A B)
  intro i
  let e := (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso F i).app K
  have : Module.Finite B ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i ⋙ F).obj K) :=
    finite_extendScalars (algebraMap A B) _ (hK i)
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- The functor on derived categories induced by an exact functor maps `D^{≥ a}` to `D^{≥ a}`. -/
private theorem isGE_mapDerivedCategory_obj {R : Type u} {S : Type*} [CommRing R] [CommRing S]
    (F : ModuleCat.{v} R ⥤ ModuleCat.{w} S) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    (K : DerivedCategory (ModuleCat.{v} R)) (a : ℤ) (h : K.IsGE a) :
    (F.mapDerivedCategory.obj K).IsGE a := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact (F.map_isZero (DerivedCategory.isZero_of_isGE K a i hi)).of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso F i).app K)

/-- If the cohomology modules of `K` are finite, then so are those of `K` in a larger universe. -/
private theorem finiteCohomology_ulift {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{v} A))
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)) :
    ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max (max u v) w} A) i).obj
        ((ModuleCat.uliftFunctor.{max u w, v} A).mapDerivedCategory.obj K)) := by
  intro i
  let U := ModuleCat.uliftFunctor.{max u w, v} A
  let e := (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso U i).app K
  have := hK i
  have : Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i ⋙ U).obj K) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := A)).symm
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- An object of finite injective dimension is bounded. -/
private theorem exists_tStructure_bounds_of_finiteInjectiveDimension
    {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat.{v} R))
    (hK : DCAG.InjectiveDimension.HasFiniteInjectiveDimension K) :
    ∃ a b : ℤ, K.IsGE a ∧ K.IsLE b := by
  obtain ⟨a, b, ⟨J, hJGE, hJLE, _, ⟨e⟩⟩⟩ := hK
  exact ⟨a, b,
    DerivedCategory.TStructure.t.isGE_of_iso e.symm a,
    DerivedCategory.TStructure.t.isLE_of_iso e.symm b⟩

/-- A dualizing complex of a Noetherian ring is pseudo-coherent, in every larger universe. -/
private theorem pseudoCoherent_ulift_of_dualizing
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A))
    (hK : IsDualizingComplex K) :
    DCAG.PseudoCoherence.IsPseudoCoherent
      (((ModuleCat.uliftFunctor.{max u w, v} A).mapDerivedCategory).obj K) := by
  let U := ModuleCat.uliftFunctor.{max u w, v} A
  let F := U.mapDerivedCategory
  obtain ⟨_, b, _, hLE⟩ :=
    exists_tStructure_bounds_of_finiteInjectiveDimension K hK.finiteInjectiveDimension
  have hLE' : F.obj K |>.IsLE b := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    let e := (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso U i).app K
    have hz := U.map_isZero ((DerivedCategory.isLE_iff K b).mp hLE i hi)
    exact hz.of_iso e
  have hfinite := finiteCohomology_ulift.{u, v, w} K hK.finiteCohomology
  exact (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
      (F.obj K) 0 (ULift.{max (max u v) w} A)).2.1.mpr
    ⟨⟨b, fun i hi ↦ DerivedCategory.isZero_of_isLE (F.obj K) b i hi⟩, hfinite⟩

/-- For a flat algebra `B`, a pseudo-coherent `X` and a bounded below `M`, the morphism
`RHom_A(X, M) ⊗_A B ⟶ RHom_B(X ⊗_A B, M ⊗_A B)` is an isomorphism. -/
private theorem derivedHomBaseChange_isIso_of_flat_pseudoCoherent
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B]
    (X M : DerivedCategory (ModuleCat.{max u v w} A))
    (hX : DCAG.PseudoCoherence.IsPseudoCoherent X)
    (hM : ∃ b : ℤ, M.IsGE b) :
    let E := ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)
    let F := E.mapDerivedCategory
    let α := E.mapDerivedCategoryFactors.hom
    let W := HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ)
    letI : F.IsLeftDerivedFunctor α W :=
      Functor.isLeftDerivedFunctor_of_inverts W F E.mapDerivedCategoryFactors
    IsIso (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, w, max u v w} (algebraMap A
      B) F α X M) := by
  let E := ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)
  let F := E.mapDerivedCategory
  let α := E.mapDerivedCategoryFactors.hom
  let W := HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ)
  have : F.IsLeftDerivedFunctor α W :=
    Functor.isLeftDerivedFunctor_of_inverts W F E.mapDerivedCategoryFactors
  apply DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange.{u, w, max u v w}
  exact Or.inr (Or.inr (Or.inl ⟨
    RingHom.flat_algebraMap_iff.mpr inferInstance, hX, hM⟩))

/-- For a flat algebra `B`, a pseudo-coherent `X` and a bounded below `M`,
`Hom(X ⊗_A B, M ⊗_A B) = 0` if and only if `H⁰(RHom_A(X, M)) ⊗_A B = 0`. -/
private theorem subsingleton_mapDerivedHom_iff_isZero_extendScalars
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B]
    (X M : DerivedCategory (ModuleCat.{max u v w} A))
    (hX : DCAG.PseudoCoherence.IsPseudoCoherent X)
    (hM : ∃ b : ℤ, M.IsGE b) :
    Subsingleton
      ((ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapDerivedCategory.obj X ⟶
        (ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapDerivedCategory.obj M) ↔
    IsZero ((ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} A) 0).obj
        ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v w} A).obj
          (Opposite.op X, M)))) := by
  let E := ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)
  let F := E.mapDerivedCategory
  let α := E.mapDerivedCategoryFactors.hom
  let W := HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ)
  have : F.IsLeftDerivedFunctor α W :=
    Functor.isLeftDerivedFunctor_of_inverts W F E.mapDerivedCategoryFactors
  let HA := (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v w} A).obj
    (Opposite.op X, M)
  let φ := DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, w, max u v w}
    (algebraMap A B) F α X M
  have : IsIso φ := derivedHomBaseChange_isIso_of_flat_pseudoCoherent.{u, v, w} X M hX hM
  let e := (asIso ((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) 0).map φ)).symm ≪≫
    (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso E 0).app HA
  rw [subsingleton_hom_iff_isZero_homology_derivedInternalHom.{w, max u v w} (F.obj X) (F.obj M)]
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- For a flat algebra `B`, a pseudo-coherent `X` and a bounded below `M`, if `Hom(X, M) = 0`, then
`Hom(X ⊗_A B, M ⊗_A B) = 0`. -/
private theorem subsingleton_mapDerivedHom_of_flat_pseudoCoherent
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B]
    (X M : DerivedCategory (ModuleCat.{max u v w} A))
    (hX : DCAG.PseudoCoherence.IsPseudoCoherent X)
    (hM : ∃ b : ℤ, M.IsGE b)
    (hXM : Subsingleton (X ⟶ M)) :
    Subsingleton
      ((ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapDerivedCategory.obj X ⟶
        (ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapDerivedCategory.obj M) :=
  (subsingleton_mapDerivedHom_iff_isZero_extendScalars.{u, v, w} X M hX hM).2
    (Functor.map_isZero _
      ((subsingleton_hom_iff_isZero_homology_derivedInternalHom.{u, max u v w} X M).mp hXM))

/-- For a flat algebra `B`, a pseudo-coherent `X` with `X ⊗_A B ≅ Y` and a bounded below `K`, if
`Hom(X, K⟦i⟧) = 0`, then `Hom(Y, (K ⊗_A B)⟦i⟧) = 0`. -/
private theorem subsingleton_hom_shift_of_flat_pseudoCoherent
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B]
    (X K : DerivedCategory (ModuleCat.{max u v w} A)) (a i : ℤ) (hK : K.IsGE a)
    (hX : DCAG.PseudoCoherence.IsPseudoCoherent X)
    {Y : DerivedCategory (ModuleCat.{max u v w} B)}
    (eX : (ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapDerivedCategory.obj X
      ≅ Y)
    (h : Subsingleton (X ⟶ K⟦i⟧)) :
    Subsingleton (Y ⟶ ((ModuleCat.extendScalars.{u, w, max u v w}
      (algebraMap A B)).mapDerivedCategory.obj K)⟦i⟧) := by
  let F := (ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapDerivedCategory
  have hMi : (K⟦i⟧).IsGE (a - i) :=
    DerivedCategory.TStructure.t.isGE_shift K a i (a - i) (by lia)
  have h0 : Subsingleton (F.obj X ⟶ F.obj (K⟦i⟧)) :=
    subsingleton_mapDerivedHom_of_flat_pseudoCoherent.{u, v, w} X (K⟦i⟧) hX ⟨a - i, hMi⟩ h
  have : Subsingleton (F.obj X ⟶ (shiftFunctor _ i ⋙ F).obj K) := h0
  exact Equiv.subsingleton (Linear.homCongr B eX ((F.commShiftIso i).app K)).symm.toEquiv

/-- If `I B = J`, then `B ⊗_A A/I ≅ B/J`. -/
private def quotientExtendScalarsIso
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) (J : Ideal B) (hEq : I.map (algebraMap A B) = J) :
    (ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).obj
      (ModuleCat.of A (Shrink.{max u v w} (A ⧸ I))) ≅
        ModuleCat.of B (Shrink.{max u v w} (B ⧸ J)) := by
  let B_A := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  letI : IsScalarTower A B B_A :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eB : B_A ≃ₗ[B] B := LinearEquiv.refl B B
  apply LinearEquiv.toModuleIso
  change TensorProduct A B_A (Shrink.{max u v w} (A ⧸ I)) ≃ₗ[B] Shrink.{max u v w} (B ⧸ J)
  exact ((TensorProduct.AlgebraTensorModule.congr eB
      (Shrink.linearEquiv.{max u v w, u, u} A (A ⧸ I))).trans
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.toLinearEquiv).trans
      ((Ideal.quotientEquivAlgOfEq B hEq).toLinearEquiv.trans
        (Shrink.linearEquiv.{max u v w, w, w} B (B ⧸ J)).symm)

/-- Extension of scalars commutes with the change of universe of a module. -/
private def extendScalarsULiftLinearEquiv
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    (M : ModuleCat.{v} A) :
    ((ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).obj
      ((ModuleCat.uliftFunctor.{max u w, v} A).obj M)) ≃ₗ[B]
      ((ModuleCat.uliftFunctor.{u, max w v} B).obj
        ((ModuleCat.extendScalars.{u, w, v} (algebraMap A B)).obj M)) := by
  let B_A := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  letI : IsScalarTower A B B_A :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  change TensorProduct A B_A (ULift.{max u w} M) ≃ₗ[B]
    ULift.{u} (TensorProduct A B_A M)
  exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B_A)
    (ULift.moduleEquiv (R := A))).trans (ULift.moduleEquiv (R := B)).symm

/-- Extension of scalars commutes with the change of universe of a complex. -/
private def extendScalarsULiftComplexIso
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    (P : CochainComplex (ModuleCat.{v} A) ℤ) :
    ((ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        (((ModuleCat.uliftFunctor.{max u w, v} A).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≅
    ((ModuleCat.uliftFunctor.{u, max w v} B).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars.{u, w, v} (algebraMap A B)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (extendScalarsULiftLinearEquiv (B := B) (P.X i)).toModuleIso)

/-- Flat extension of scalars commutes with the change of universe in the derived category. -/
private def extendScalarsULiftDerivedIso
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (K : DerivedCategory (ModuleCat.{v} A)) :
    (ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapDerivedCategory.obj
      ((ModuleCat.uliftFunctor.{max u w, v} A).mapDerivedCategory.obj K) ≅
    (ModuleCat.uliftFunctor.{u, max w v} B).mapDerivedCategory.obj
      ((ModuleCat.extendScalars.{u, w, v} (algebraMap A B)).mapDerivedCategory.obj K) := by
  let U := ModuleCat.uliftFunctor.{max u w, v} A
  let V := ModuleCat.uliftFunctor.{u, max w v} B
  let F := ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)
  let E := ModuleCat.extendScalars.{u, w, v} (algebraMap A B)
  let P := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  exact F.mapDerivedCategory.mapIso (U.mapDerivedCategory.mapIso e.symm) ≪≫
    F.mapDerivedCategory.mapIso (U.mapDerivedCategoryFactors.app P) ≪≫
    F.mapDerivedCategoryFactors.app ((U.mapHomologicalComplex (.up ℤ)).obj P) ≪≫
    DerivedCategory.Q.mapIso (extendScalarsULiftComplexIso (B := B) P) ≪≫
    (V.mapDerivedCategoryFactors.app ((E.mapHomologicalComplex (.up ℤ)).obj P)).symm ≪≫
    V.mapDerivedCategory.mapIso (E.mapDerivedCategoryFactors.app P).symm ≪≫
    V.mapDerivedCategory.mapIso (E.mapDerivedCategory.mapIso e)

/-- In the common universe, a dualizing complex `K` is bounded below, and its derived endomorphism
complex is `A`. -/
private theorem nonempty_derivedEnd_ulift_iso {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    let KU := (ModuleCat.uliftFunctor.{max u w, v} A).mapDerivedCategory.obj K
    (∃ a, KU.IsGE a) ∧
      Nonempty ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{u, max u v w} A).obj
        (Opposite.op KU, KU) ≅ DerivedCategory.Q.obj
          (((ModuleCat.uliftFunctor.{w, max u v} A).mapHomologicalComplex (.up ℤ)).obj
            ((CochainComplex.singleFunctor (ModuleCat.{max u v} A) 0).obj
              (ModuleCat.of A (ULift.{v} A))))) := by
  have : Small.{v} A := small_base_from_dualizing K hK
  let U := ModuleCat.uliftFunctor.{max u w, v} A
  obtain ⟨a, b, I, hGE, hLE, hIinj, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
  let Iu : CochainComplex (ModuleCat.{max u v w} A) ℤ := (U.mapHomologicalComplex (.up ℤ)).obj I
  let eK : U.mapDerivedCategory.obj K ≅ DerivedCategory.Q.obj Iu :=
    U.mapDerivedCategory.mapIso eI ≪≫ U.mapDerivedCategoryFactors.app I
  have hIuGE : Iu.IsStrictlyGE a :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff (K := I) U a).2 hGE
  have hIuInj : ∀ i, Injective (Iu.X i) := fun i ↦ U.injective_obj_of_injective (hIinj i)
  have : QuasiIso (sourceHomothetyAtCommonUniverse.{u, v, w} I) :=
    sourceHomothetyAtCommonUniverse_quasiIso I
      (hK.homothetyQuasiIso I ⟨eI.symm⟩ hIinj ⟨a, b, hGE, hLE⟩)
  exact ⟨⟨a, DerivedCategory.TStructure.t.isGE_of_iso eK.symm a⟩,
    ⟨Functor.mapIso _ (eK.symm.op.prod eK) ≪≫
      derivedInternalHomModelIso.{u, max v w} Iu a hIuGE hIuInj ≪≫
        (asIso (DerivedCategory.Q.map (sourceHomothetyAtCommonUniverse.{u, v, w} I))).symm⟩⟩

/-- For a flat algebra `B` and a dualizing complex `K` over `A`, the derived endomorphism complex of
`K ⊗_A B` is the module `A ⊗_A B`, in the common universe. -/
private theorem nonempty_derivedEnd_extendScalars_iso
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    let F := ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)
    let L := F.mapDerivedCategory.obj
      ((ModuleCat.uliftFunctor.{max u w, v} A).mapDerivedCategory.obj K)
    Nonempty ((DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{w, max u v w} B).obj
      (Opposite.op L, L) ≅ DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor (ModuleCat.{max u v w} B) 0).obj
          (F.obj ((ModuleCat.uliftFunctor.{w, max u v} A).obj
            (ModuleCat.of A (ULift.{v} A)))))) := by
  intro F L
  obtain ⟨hGE, ⟨eSource⟩⟩ := nonempty_derivedEnd_ulift_iso.{u, v, w} K hK
  have : Small.{v} A := small_base_from_dualizing K hK
  let α := F.mapDerivedCategoryFactors.hom
  let W := HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (.up ℤ)
  have : F.mapDerivedCategory.IsLeftDerivedFunctor α W :=
    Functor.isLeftDerivedFunctor_of_inverts W F.mapDerivedCategory F.mapDerivedCategoryFactors
  have := derivedHomBaseChange_isIso_of_flat_pseudoCoherent.{u, v, w} (B := B) _ _
    (pseudoCoherent_ulift_of_dualizing.{u, v, w} K hK) hGE
  let U₂ := ModuleCat.uliftFunctor.{w, max u v} A
  exact ⟨(asIso (DCAG.DerivedHom.ExtensionOfScalars.derivedHomBaseChange.{u, w, max u v w}
      (algebraMap A B) F.mapDerivedCategory α _ _)).symm ≪≫
    F.mapDerivedCategory.mapIso eSource ≪≫ F.mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso ((F.mapHomologicalComplex (.up ℤ)).mapIso
        ((Functor.mapCochainComplexSingleFunctor U₂ 0).app _) ≪≫
      (Functor.mapCochainComplexSingleFunctor F 0).app _)⟩

/-- A module is zero if it is zero in a larger universe. -/
private theorem isZero_of_isZero_uliftFunctor {B : Type w} [CommRing B] {M : ModuleCat.{v} B}
    (h : IsZero ((ModuleCat.uliftFunctor.{u, v} B).obj M)) : IsZero M := by
  have : Subsingleton (ULift.{u} M) := ModuleCat.isZero_iff_subsingleton.mp h
  exact ModuleCat.isZero_iff_subsingleton.mpr (Equiv.ulift.{u}.symm.subsingleton)

/-- A bounded below complex `J` of injective modules whose derived endomorphism complex is `B`, in a
larger universe, has a homothety that is a quasi-isomorphism. -/
private theorem quasiIso_homothety_of_derivedEnd_iso {B : Type w} [CommRing B]
    (J : CochainComplex (ModuleCat.{max w v} B) ℤ) (c : ℤ) [J.IsStrictlyGE c]
    [∀ i, Injective (J.X i)] {X : DerivedCategory (ModuleCat.{max u v w} B)}
    (eJ : DerivedCategory.Q.obj (((ModuleCat.uliftFunctor.{u, max w v} B).mapHomologicalComplex
      (.up ℤ)).obj J) ≅ X)
    {M : ModuleCat.{max u v w} B} (eM : M ≃ₗ[B] B)
    (e : (DCAG.DerivedHom.ScalarTransportedInternalHom.hom.{w, max u v w} B).obj
      (Opposite.op X, X) ≅ DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor (ModuleCat.{max u v w} B) 0).obj M)) :
    QuasiIso (homothety J) := by
  let V := ModuleCat.uliftFunctor.{u, max w v} B
  let Ju : CochainComplex (ModuleCat.{max u v w} B) ℤ := (V.mapHomologicalComplex (.up ℤ)).obj J
  have hJuGE : Ju.IsStrictlyGE c :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff (K := J) V c).2 inferInstance
  have hJuInj : ∀ i, Injective (Ju.X i) := fun i ↦ V.injective_obj_of_injective inferInstance
  let H := DerivedCategory.homologyFunctorFactors (ModuleCat.{max u v w} B)
  let eHom (n : ℤ) := (((CochainComplex.HomComplexR B J J).sc n).mapHomologyIso V).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} B) (.up ℤ) n).mapIso
      (homComplexULiftIso.{w, max w v, u} J J) ≪≫ ((H n).app _).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) n).mapIso
      ((derivedInternalHomModelIso.{w, max u v} Ju c hJuGE hJuInj).symm ≪≫
        Functor.mapIso _ (eJ.symm.op.prod eJ) ≪≫ e) ≪≫ (H n).app _
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J c
  exact quasiIso_homothety_of_rankOne J ((ULift.moduleEquiv (R := B)).symm.trans
    ((eHom 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M).toLinearEquiv.trans eM))
    fun n hn ↦ isZero_of_isZero_uliftFunctor.{u}
      ((HomologicalComplex.isZero_single_obj_homology (.up ℤ) 0 M n hn).of_iso (eHom n))

/-- Let `K` be a dualizing complex of a Noetherian ring `A` and `B` a flat `A`-algebra. Then
`B ⟶ RHom_B(K ⊗_A B, K ⊗_A B)` is an isomorphism. -/
private theorem homothetyQuasiIso_extendScalars_of_flat
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K) :
    IsDerivedHomothetyQuasiIso
      ((ModuleCat.extendScalars.{u, w, v} (algebraMap A B)).mapDerivedCategory.obj K) := by
  intro J hJ hJinj ⟨c, _, hJGE, _⟩
  obtain ⟨e⟩ := nonempty_derivedEnd_extendScalars_iso.{u, v, w} (B := B) K hK
  exact quasiIso_homothety_of_derivedEnd_iso.{u, v, w} J c
    (((ModuleCat.uliftFunctor.{u, max w v} B).mapDerivedCategoryFactors.app J).symm ≪≫
      (ModuleCat.uliftFunctor.{u, max w v} B).mapDerivedCategory.mapIso hJ.some ≪≫
      (extendScalarsULiftDerivedIso K).symm) localizedBaseModuleEquiv.{u, v, w} e

/-- For a faithfully flat algebra `B`, a pseudo-coherent `X` and a bounded below `M`, if
`Hom(X, M) ≠ 0`, then `Hom(X ⊗_A B, M ⊗_A B) ≠ 0`. -/
private theorem not_subsingleton_mapDerivedHom_of_faithfullyFlat
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B]
    (X M : DerivedCategory (ModuleCat.{max u v w} A))
    (hX : DCAG.PseudoCoherence.IsPseudoCoherent X)
    (hM : ∃ b : ℤ, M.IsGE b)
    (hXM : ¬ Subsingleton (X ⟶ M)) :
    ¬ Subsingleton
      ((ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)).mapDerivedCategory.obj X ⟶
        (ModuleCat.extendScalars.{u, w, max u v w}
          (algebraMap A B)).mapDerivedCategory.obj M) := by
  intro hSub
  exact hXM ((subsingleton_hom_iff_isZero_homology_derivedInternalHom.{u, max u v w} X M).mpr
    (DCAG.PseudoCoherence.isZero_of_isZero_extendScalars _
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) _
      ((subsingleton_mapDerivedHom_iff_isZero_extendScalars.{u, v, w} X M hX hM).1 hSub)))

/-- The residue field `κ` as an `R`-module is the restriction of scalars of `κ`, both in degree
zero. -/
private theorem nonempty_single_residue_iso_restrictScalars
    (R : Type u) [CommRing R] [IsLocalRing R] :
    Nonempty ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
        (ModuleCat.of R (Shrink.{max v u} (R ⧸ IsLocalRing.maximalIdeal R))) ≅
      (ModuleCat.restrictScalars.{max v u} (IsLocalRing.residue R)).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor
          (ModuleCat.{max v u} (IsLocalRing.ResidueField R)) 0).obj
            ((ModuleCat.uliftFunctor.{v} (IsLocalRing.ResidueField R)).obj
              (ModuleCat.of (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R))))) := by
  let k := IsLocalRing.ResidueField R
  let G := ModuleCat.restrictScalars.{max v u} (IsLocalRing.residue R)
  let sMod := (ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k)
  let e : Shrink.{max v u} k ≃ₗ[R] ULift.{v} k :=
    (Shrink.linearEquiv R k).trans ULift.moduleEquiv.symm
  exact ⟨(DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).mapIso e.toModuleIso ≪≫
    ((G.mapDerivedCategorySingleFunctor 0).app sMod).symm⟩

/-- If `RHom(κ, K)` is `κ` in degree zero, then `Extⁱ(κ, K) = 0` for all large `i`. -/
private theorem residueExtVanish_of_normalization
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (K : DerivedCategory (ModuleCat.{max v u} R))
    (hNorm : Nonempty
      ((derivedHom.{u, v} (IsLocalRing.residue R)).obj K ≅
        (DerivedCategory.singleFunctor
          (ModuleCat.{max v u} (IsLocalRing.ResidueField R)) 0).obj
            ((ModuleCat.uliftFunctor.{v} (IsLocalRing.ResidueField R)).obj
              (ModuleCat.of (IsLocalRing.ResidueField R)
                (IsLocalRing.ResidueField R))))) :
    ∃ b : ℤ, ∀ i : ℤ, b < i → Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
        (ModuleCat.of R (Shrink.{max v u}
          (R ⧸ IsLocalRing.maximalIdeal R)))) K i) := by
  obtain ⟨eNorm⟩ := hNorm
  let k := IsLocalRing.ResidueField R
  let H := derivedHom.{u, v} (IsLocalRing.residue R)
  let sMod := (ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k)
  let S := (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj sMod
  obtain ⟨eQ⟩ := nonempty_single_residue_iso_restrictScalars.{u, v} R
  obtain ⟨adj⟩ := restrictScalarsDerived_adj_derivedHom.{u, v} (IsLocalRing.residue R)
  let : H.CommShift ℤ := adj.rightAdjointCommShift ℤ
  refine ⟨0, fun i hi ↦ ?_⟩
  let heShift : H.obj (K⟦i⟧) ≅ S⟦i⟧ :=
    (H.commShiftIso i).app K ≪≫ (shiftFunctor _ i).mapIso eNorm
  have : Subsingleton (S ⟶ S⟦i⟧) :=
    subsingleton_of_forall_eq 0 (residueSingle_shift_hom_eq_zero.{u, v} k i (by lia))
  exact Equiv.subsingleton
    (((Iso.homCongr eQ (Iso.refl (K⟦i⟧))).trans (adj.homEquiv S (K⟦i⟧))).trans
      (Iso.homCongr (Iso.refl S) heShift))

/-- If `RHom(κ, K)` is `κ` in degree zero, then `Hom(κ, K) ≠ 0`. -/
private theorem residueHom_nontrivial_of_normalization
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (K : DerivedCategory (ModuleCat.{max v u} R))
    (hNorm : Nonempty
      ((derivedHom.{u, v} (IsLocalRing.residue R)).obj K ≅
        (DerivedCategory.singleFunctor
          (ModuleCat.{max v u} (IsLocalRing.ResidueField R)) 0).obj
            ((ModuleCat.uliftFunctor.{v} (IsLocalRing.ResidueField R)).obj
              (ModuleCat.of (IsLocalRing.ResidueField R)
                (IsLocalRing.ResidueField R))))) :
    ¬ Subsingleton
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
        (ModuleCat.of R (Shrink.{max v u}
          (R ⧸ IsLocalRing.maximalIdeal R))) ⟶ K) := by
  obtain ⟨eNorm⟩ := hNorm
  let k := IsLocalRing.ResidueField R
  let G := ModuleCat.restrictScalars.{max v u} (IsLocalRing.residue R)
  let sMod := (ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k)
  let S := (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj sMod
  obtain ⟨eK₀⟩ := nonempty_single_residue_iso_restrictScalars.{u, v} R
  obtain ⟨adj⟩ := restrictScalarsDerived_adj_derivedHom.{u, v} (IsLocalRing.residue R)
  let t : G.mapDerivedCategory.obj S ⟶ K := (adj.homEquiv S K).symm eNorm.inv
  have ht : t ≠ 0 := by
    have hS : (𝟙 S : S ⟶ S) ≠ 0 := residueSingle_id_ne_zero.{u, v} k
    have heNorm : eNorm.inv ≠ 0 := by
      intro h
      exact hS (by simpa [h] using eNorm.inv_hom_id.symm)
    intro h
    exact heNorm ((adj.homEquiv S K).symm.injective (by simpa [t] using h))
  have ht₀ : eK₀.hom ≫ t ≠ 0 :=
    fun h ↦ ht ((Preadditive.IsIso.comp_left_eq_zero _ _).mp h)
  intro hSub
  exact ht₀ (hSub.elim _ _)

/-- Over a Noetherian local ring, a bounded below object with finite cohomology modules and
`Extⁱ(κ, K) = 0` for all large `i` has finite injective dimension ([Stacks, Tag 0AVJ]). -/
private theorem hasFiniteInjectiveDimension_of_residueExtVanish
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (K : DerivedCategory (ModuleCat.{max v u} R))
    (hGE : ∃ a : ℤ, K.IsGE a)
    (hfinite : ∀ i : ℤ, Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj K))
    (hExt : ∃ b : ℤ, ∀ i : ℤ, b < i →
      Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
          (ModuleCat.of R (Shrink.{max v u}
            (R ⧸ IsLocalRing.maximalIdeal R)))) K i)) :
    DCAG.InjectiveDimension.HasFiniteInjectiveDimension K := by
  obtain ⟨a, ha⟩ := hGE
  exact (DCAG.InjectiveDimension.hasFiniteInjectiveDimension_iff_residueField_ext_vanishing
    (ObjectProperty.FullSubcategory.mk K ⟨a, ha⟩) hfinite).2 hExt

/-- A dualizing complex `K` of a Noetherian local ring with `Hom(κ, K) ≠ 0` is normalized. -/
private theorem isNormalizedDualizingComplex_of_residueHom_nontrivial
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (K : DerivedCategory (ModuleCat.{max v u} R))
    (hDual : IsDualizingComplex K)
    (hHom : ¬ Subsingleton
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
        (ModuleCat.of R (Shrink.{max v u}
          (R ⧸ IsLocalRing.maximalIdeal R))) ⟶ K)) :
    IsNormalizedDualizingComplex.{u, v} K := by
  obtain ⟨n, ⟨eShift⟩⟩ := derivedHom_localResidueField_iso_shift.{u, v} K hDual
  let k := IsLocalRing.ResidueField R
  let G := ModuleCat.restrictScalars.{max v u} (IsLocalRing.residue R)
  let sMod := (ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k)
  let S := (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj sMod
  obtain ⟨eK₀⟩ := nonempty_single_residue_iso_restrictScalars.{u, v} R
  obtain ⟨adj⟩ := restrictScalarsDerived_adj_derivedHom.{u, v} (IsLocalRing.residue R)
  have hn : n = 0 := by
    by_contra hn
    have : Subsingleton (S ⟶ S⟦n⟧) :=
      subsingleton_of_forall_eq 0 (residueSingle_shift_hom_eq_zero.{u, v} k n hn)
    exact hHom (Equiv.subsingleton
      (((Iso.homCongr eK₀ (Iso.refl K)).trans (adj.homEquiv S K)).trans
        (Iso.homCongr (Iso.refl S) eShift)))
  subst n
  exact ⟨hDual, ⟨eShift ≪≫ (shiftZero ℤ _)⟩⟩

/-- Let `A → B` be a flat local homomorphism of Noetherian local rings with `m_A B = m_B`. If `K` is
a normalized dualizing complex of `A`, then `K ⊗_A B` is a normalized dualizing complex of `B`. -/
@[stacks 0AWD]
public theorem isNormalizedDualizingComplex_extendScalars_of_flat
    {A : Type u} {B : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A B) =
      IsLocalRing.maximalIdeal B)
    (K : DerivedCategory (ModuleCat.{max u v w} A))
    (hK : IsNormalizedDualizingComplex.{u, max v w} K) :
    IsNormalizedDualizingComplex.{w, max u v}
      ((ModuleCat.extendScalars.{u, w, max u v w}
        (algebraMap A B)).mapDerivedCategory.obj K) := by
  let F := ModuleCat.extendScalars.{u, w, max u v w} (algebraMap A B)
  let QA := ModuleCat.of A (Shrink.{max u v w} (A ⧸ IsLocalRing.maximalIdeal A))
  let QB := ModuleCat.of B (Shrink.{max u v w} (B ⧸ IsLocalRing.maximalIdeal B))
  let XA := (DerivedCategory.singleFunctor (ModuleCat.{max u v w} A) 0).obj QA
  let XB := (DerivedCategory.singleFunctor (ModuleCat.{max u v w} B) 0).obj QB
  have hXApc : DCAG.PseudoCoherence.IsPseudoCoherent XA := pseudoCoherent_single_of_finite QA
  let eX : F.mapDerivedCategory.obj XA ≅ XB :=
    (F.mapDerivedCategorySingleFunctor 0).app QA ≪≫
      (DerivedCategory.singleFunctor (ModuleCat.{max u v w} B) 0).mapIso
        (quotientExtendScalarsIso.{u, v, w} _ _ hmax)
  obtain ⟨a, b, hGE, hLE⟩ := exists_tStructure_bounds_of_finiteInjectiveDimension K
    hK.1.finiteInjectiveDimension
  have hGE' := isGE_mapDerivedCategory_obj F K a hGE
  have hfinite := finiteCohomology_extendScalars (B := B) K hK.1.finiteCohomology
  obtain ⟨c, hc⟩ := residueExtVanish_of_normalization.{u, max v w} K hK.2
  have hExtB : ∃ e : ℤ, ∀ i : ℤ, e < i →
      Subsingleton (DerivedCategory.Ext XB (F.mapDerivedCategory.obj K) i) := ⟨c, fun i hi ↦
    subsingleton_hom_shift_of_flat_pseudoCoherent.{u, v, w} XA K a i hGE hXApc eX (hc i hi)⟩
  have hDual : IsDualizingComplex (F.mapDerivedCategory.obj K) :=
    ⟨hasFiniteInjectiveDimension_of_residueExtVanish.{w, max u v} _ ⟨a, hGE'⟩ hfinite hExtB,
      hfinite, homothetyQuasiIso_extendScalars_of_flat K hK.1⟩
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hNT : ¬ Subsingleton (XB ⟶ F.mapDerivedCategory.obj K) := fun _ ↦
    not_subsingleton_mapDerivedHom_of_faithfullyFlat.{u, v, w} (B := B) XA K hXApc
      ⟨a, hGE⟩ (residueHom_nontrivial_of_normalization.{u, max v w} K hK.2)
      (Equiv.subsingleton (Iso.homCongr eX (Iso.refl _)))
  exact isNormalizedDualizingComplex_of_residueHom_nontrivial.{w, max u v} _ hDual hNT

end

end Dualizing
