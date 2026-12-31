/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.RegularRingHom
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.Tags.Attribute
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransportModels
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizing
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChange
import Preliminaries.CommutativeAlgebra.Length.RegularLocalHom
import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
import Preliminaries.MoreOnAlgebra.BaseChange
import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomFinite
import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.HomothetyOverRing
import Preliminaries.MoreOnAlgebra.Dualizing.FiniteMapDualizing
import Preliminaries.MoreOnAlgebra.Dualizing.Gluing
import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion
import Preliminaries.MoreOnAlgebra.Dualizing.RelativeHomothetySelfExt
import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Basic
import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
import Preliminaries.MoreOnAlgebra.GRing.Henselization
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomModuleBaseChange
import Preliminaries.MoreOnAlgebra.Tor.DerivedFibre
import Preliminaries.Tags.StacksAttribute
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# Dualizing complexes under regular local homomorphisms

Let $A \to B$ be a flat local homomorphism of Noetherian local rings whose closed fibre
$F = B/\mathfrak{m}_AB$ is Gorenstein, and let $\omega$ be a dualizing complex of `A`.  Then
$\omega' = \omega \otimes^{\mathbf{L}}_A B$ is a dualizing complex of `B`.  The closed fibre is
regular, and hence Gorenstein, if the homomorphism is regular.

## Main definitions

* `Dualizing.homShiftDerivedExtensionScalarsEquiv`: flat base change of
  $\operatorname{Ext}^i(K,M)$ for a pseudo-coherent `K` and a bounded below `M`.

## Main results

* `Dualizing.IsDualizingComplex.isDerivedHomothetyQuasiIso_derivedExtensionScalars`: the homothety
  condition is preserved by flat base change.
* `Dualizing.IsDualizingComplex.derivedExtensionScalars_of_isGorensteinLocalRing`: the case of a
  Gorenstein closed fibre.
* `Dualizing.IsDualizingComplex.derivedExtensionScalars_of_isRegularRingHom`: the case of a regular
  homomorphism.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.33 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A6A, 0A70, 0A7B, 0A7I, 0AVJ, 0AWX and
  0BJI.
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing
open CochainComplex.DerivedExtensionScalars DCAG.DerivedHom.HomModuleBaseChange
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

variable {A B : Type u} [CommRing A] [CommRing B]

/-! ### Flat base change of Ext groups -/

/-- Derived extension of scalars along a flat homomorphism preserves the finiteness of the
cohomology modules. -/
theorem finite_homology_derivedExtensionScalars_of_flat {f : A →+* B} (hf : f.Flat)
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ)
    [Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)] :
    Module.Finite B ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj
      ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj K)) := by
  algebraize [f]
  have : Module.Finite B ((ModuleCat.extendScalars.{u, u, u} f).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) :=
    Module.Finite.base_change A B _
  exact Module.Finite.equiv
    (derivedExtensionScalarsHomologyIso.{u, u, u} f hf K i).symm.toLinearEquiv

/-- **Flat base change of Ext groups.**  For a flat `A`-algebra `B`, a pseudo-coherent complex `K`
and a bounded below complex `M` of `A`-modules, $\operatorname{Ext}^i_B(K \otimes^{\mathbf{L}}_A B,
M \otimes^{\mathbf{L}}_A B) \cong B \otimes_A \operatorname{Ext}^i_A(K,M)$.  By AxiomMath's
`DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange` ([Stacks, Tag 0A6A], case (3)). -/
noncomputable def homShiftDerivedExtensionScalarsEquiv [Algebra A B] [Module.Flat A B]
    (K M : DerivedCategory (ModuleCat.{u} A))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K) (hM : ∃ b : ℤ, M.IsGE b) (i : ℤ) :
    ((derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)).functor.obj K ⟶
      ((derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)).functor.obj M)⟦i⟧) ≃ₗ[B]
      B ⊗[A] (K ⟶ M⟦i⟧) := by
  let D := derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)
  have hM' : ∃ b : ℤ, (M⟦i⟧).IsGE b := by
    obtain ⟨b, hb⟩ := hM
    exact ⟨b - i, DerivedCategory.TStructure.t.isGE_shift M b i (b - i) (by lia)⟩
  have hf : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  let α : DerivedCategory.Q ⋙ D.functor ⟶ (ModuleCat.extendScalars.{u, u, u}
      (algebraMap A B)).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q := D.comparison
  have : D.functor.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) := D.isLeftDerived
  let _ := D.commShift
  exact (homCongrLinearEquiv B (Iso.refl _) ((D.functor.commShiftIso i).app M).symm).trans
    (homBaseChangeLinearEquiv inferInstance D.functor α K (M⟦i⟧)
      (DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange.{u, u, u} _ _ _ _ _
        (Or.inr (Or.inr (Or.inl ⟨hf, hK, hM'⟩)))))

variable [IsNoetherianRing A] {ω : DerivedCategory (ModuleCat.{u} A)}

/-- A dualizing complex is bounded below. -/
theorem IsDualizingComplex.exists_isGE (hω : IsDualizingComplex ω) : ∃ b : ℤ, ω.IsGE b := by
  obtain ⟨a, b, I, hI, -, -, ⟨e⟩⟩ := hω.finiteInjectiveDimension
  exact ⟨a, DerivedCategory.TStructure.t.isGE_of_iso e.symm a⟩

/-- For a dualizing complex $\omega$ of `A` and a flat `A`-algebra `B`, the canonical map
$B \to \mathbf{R}\operatorname{Hom}_B(\omega',\omega')$ with
$\omega' = \omega \otimes^{\mathbf{L}}_A B$ is an isomorphism. -/
theorem IsDualizingComplex.isDerivedHomothetyQuasiIso_derivedExtensionScalars [Algebra A B]
    [Module.Flat A B] (hω : IsDualizingComplex ω) : IsDerivedHomothetyQuasiIso
      ((derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)).functor.obj ω) := by
  have hK := isPseudoCoherent_of_isDualizingComplex ω hω
  have : IsIso (relativeHomothety A ω) :=
    isIso_derivedHomothety_overRing_of_isDualizingComplex.{u, 0} A ω hω
  let D := derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)
  let e₀ : End (D.functor.obj ω) ≃ₗ[B] B :=
    End.linearEquiv.trans <| (((homCongrLinearEquiv B (Iso.refl _)
      ((shiftFunctorZero _ ℤ).app (D.functor.obj ω)).symm).trans
      (homShiftDerivedExtensionScalarsEquiv ω ω hK hω.exists_isGE 0)).trans
      (LinearEquiv.baseChange A B _ _
        ((homCongrLinearEquiv A (Iso.refl ω) ((shiftFunctorZero _ ℤ).app ω)).trans
          (LinearEquiv.ofBijective (LinearMap.toSpanSingleton A (ω ⟶ ω) (𝟙 ω))
            (bijective_smul_id_of_isIso_relativeHomothety A ω)).symm))).trans
      (TensorProduct.AlgebraTensorModule.rid A B B)
  refine isDerivedHomothetyQuasiIso_of_end.{u, u} e₀ fun n hn ↦ ?_
  have := subsingleton_shift_of_isIso_relativeHomothety A ω n hn
  exact (homShiftDerivedExtensionScalarsEquiv ω ω hK hω.exists_isGE n).injective.subsingleton

/-! ### Derived homomorphisms from the closed fibre -/

/-- The cohomology of $\mathbf{R}\operatorname{Hom}(B,K)$ consists of the groups
$\operatorname{Ext}^i_A(B,K)$ ([Stacks, Tag 0A71]). -/
private noncomputable def homologyDerivedHomEquivExt {R S : Type u} [CommRing R] [CommRing S]
    (q : R →+* S) (K : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    ((ModuleCat.restrictScalars q).obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
      ((derivedHom.{u, u, u} q).obj K))) ≃ₗ[R]
      DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        ((ModuleCat.restrictScalars q).obj (ModuleCat.of S (ULift.{u} S)))) K i :=
  (derivedCoextendScalarsHomologyLinearEquivExt.{u, u} q (derivedHom.{u, u, u} q)
    ((coextendScalarsToDerivedCategory.{u, u} q).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (.up ℤ)))).linearEquiv K i

/-- The groups $\operatorname{Ext}^i_A(k,\omega)$ for the residue field `k` and a dualizing complex
$\omega$ vanish except in one degree, where the group is `k`.  By AxiomMath's
`Dualizing.derivedHom_localResidueField_iso_shift` ([Stacks, Tag 0A7I]). -/
private theorem IsDualizingComplex.exists_ext_residueField [IsLocalRing A]
    (hω : IsDualizingComplex ω) :
    let k := (ModuleCat.restrictScalars (residue A)).obj
      (ModuleCat.of (ResidueField A) (ULift.{u} (ResidueField A)))
    let X := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj k
    ∃ d : ℤ, Nonempty (DerivedCategory.Ext X ω d ≃ₗ[A] k) ∧
      ∀ i : ℤ, i ≠ d → Subsingleton (DerivedCategory.Ext X ω i) := by
  let k := ModuleCat.of (ResidueField A) (ULift.{u} (ResidueField A))
  let S := (DerivedCategory.singleFunctor (ModuleCat.{u} (ResidueField A)) 0).obj k
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (ResidueField A))
  let F := ModuleCat.restrictScalars.{u} (residue A)
  let c := homologyDerivedHomEquivExt (residue A) ω
  obtain ⟨n, ⟨e⟩⟩ := derivedHom_localResidueField_iso_shift.{u, u} ω hω
  let eH (i j : ℤ) (h : n + i = j) :
      (H i).obj ((derivedHom.{u, u, u} (residue A)).obj ω) ≅ (H j).obj S :=
    (H i).mapIso e ≪≫ ((H 0).shiftIso n i j h).app S
  refine ⟨-n, ⟨(c (-n)).symm.trans (F.mapIso (eH (-n) 0 (add_neg_cancel n) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app k)).toLinearEquiv⟩, fun i hi ↦ ?_⟩
  have hz : IsZero ((H (n + i)).obj S) := by
    rcases lt_or_gt_of_ne (show n + i ≠ 0 by lia) with h | h
    · exact S.isZero_of_isGE 0 _ h
    · exact S.isZero_of_isLE 0 _ h
  exact (c i).toEquiv.subsingleton_congr.1
    (ModuleCat.isZero_iff_subsingleton.1 (F.map_isZero (hz.of_iso (eH i _ rfl))))

/-- If the groups $\operatorname{Ext}^i_R(R/I,K)$ vanish for $i \neq d$ and the group for $i = d$ is
$R/I$, then $\mathbf{R}\operatorname{Hom}(R/I,K) \cong (R/I)[-d]$ in the derived category of
$R/I$. -/
private theorem nonempty_derivedHom_iso_single {R : Type u} [CommRing R] (I : Ideal R)
    (K : DerivedCategory (ModuleCat.{u} R)) (d : ℤ)
    (e : DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
        (ModuleCat.of (R ⧸ I) (ULift.{u} (R ⧸ I))))) K d ≃ₗ[R] R ⧸ I)
    (h : ∀ i : ℤ, i ≠ d → Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
          (ModuleCat.of (R ⧸ I) (ULift.{u} (R ⧸ I))))) K i)) :
    Nonempty ((derivedHom.{u, u, u} (Ideal.Quotient.mk I)).obj K ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (R ⧸ I)) d).obj
        (ModuleCat.of (R ⧸ I) (ULift.{u} (R ⧸ I)))) := by
  let D := (derivedHom.{u, u, u} (Ideal.Quotient.mk I)).obj K
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (R ⧸ I))
  let c := homologyDerivedHomEquivExt (Ideal.Quotient.mk I) K
  have hz (i : ℤ) (hi : i ≠ d) : IsZero ((H i).obj D) := by
    have := h i hi
    exact ModuleCat.isZero_iff_subsingleton.2 (c i).injective.subsingleton
  have hGE : D.IsGE d := (DerivedCategory.isGE_iff D d).2 fun i hi ↦ hz i (by lia)
  have hLE : D.IsLE d := (DerivedCategory.isLE_iff D d).2 fun i hi ↦ hz i (by lia)
  let f := ((c d).trans e).trans ULift.moduleEquiv.symm
  let f' : (H d).obj D ≃ₗ[R ⧸ I] ULift.{u} (R ⧸ I) :=
    { f.toAddEquiv with
      map_smul' a m := by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact f.map_smul r m }
  obtain ⟨W, ⟨eW⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE D d
  let eWH : (H d).obj D ≅ W := (H d).mapIso eW ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ d).app W
  exact ⟨eW ≪≫ (DerivedCategory.singleFunctor _ d).mapIso (eWH.symm ≪≫ f'.toModuleIso)⟩

/-- The base change of the residue field `k` of `A` to an `A`-algebra `B` is
$B/\mathfrak{m}_AB$. -/
private noncomputable def extendScalarsResidueFieldEquiv (A B : Type u) [CommRing A] [CommRing B]
    [IsLocalRing A] [Algebra A B] :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj
        ((ModuleCat.restrictScalars (residue A)).obj
          (ModuleCat.of (ResidueField A) (ULift.{u} (ResidueField A)))) ≃ₗ[B]
      B ⧸ (maximalIdeal A).map (algebraMap A B) :=
  (extendScalarsObjTensorEquiv _).trans <|
    (LinearEquiv.baseChange A B _ _
      (ULift.moduleEquiv : ((ModuleCat.restrictScalars (residue A)).obj
        (ModuleCat.of (ResidueField A) (ULift.{u} (ResidueField A)))) ≃ₗ[A] ResidueField A)).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal A)).symm.toLinearEquiv

/-- Let $\omega$ be a dualizing complex of the local ring `A`, `B` a flat `A`-algebra,
$F = B/\mathfrak{m}_AB$ and $\omega' = \omega \otimes^{\mathbf{L}}_A B$.  Then
$\mathbf{R}\operatorname{Hom}(F,\omega') \cong F[-d]$ in the derived category of `F`, for an
integer `d`. -/
theorem IsDualizingComplex.exists_derivedHom_closedFiber_iso_single [IsLocalRing A] [Algebra A B]
    [Module.Flat A B] (hω : IsDualizingComplex ω) :
    let I := (maximalIdeal A).map (algebraMap A B)
    ∃ d : ℤ, Nonempty ((derivedHom.{u, u, u} (Ideal.Quotient.mk I)).obj
        ((derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)).functor.obj ω) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (B ⧸ I)) d).obj
        (ModuleCat.of (B ⧸ I) (ULift.{u} (B ⧸ I)))) := by
  intro I
  let k := (ModuleCat.restrictScalars (residue A)).obj
    (ModuleCat.of (ResidueField A) (ULift.{u} (ResidueField A)))
  have hk : DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj k) := by
    let e : ResidueField A ≃ₗ[A] k := ULift.moduleEquiv.symm
    have : Module.Finite A k := .of_surjective
      (e.toLinearMap ∘ₗ Algebra.linearMap A (ResidueField A)) (e.surjective.comp residue_surjective)
    exact isPseudoCoherent_singleFunctor_obj k
  let e₁ := extendScalarsResidueFieldEquiv A B
  let eF : ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
      (ModuleCat.of (B ⧸ I) (ULift.{u} (B ⧸ I)))) ≅
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)).obj k :=
    ((ULift.moduleEquiv : ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
      (ModuleCat.of (B ⧸ I) (ULift.{u} (B ⧸ I)))) ≃ₗ[B] B ⧸ I).trans e₁.symm).toModuleIso
  let eX := (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).mapIso eF ≪≫
    (totalDerivedExtensionScalarsSingleIsoOfFlat (algebraMap A B)
      (RingHom.flat_algebraMap_iff.2 inferInstance) k).symm
  let c (i : ℤ) := (precompLinearEquiv B eX ((shiftFunctor _ i).obj
      ((derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)).functor.obj ω))).symm.trans
    (homShiftDerivedExtensionScalarsEquiv _ ω hk hω.exists_isGE i)
  obtain ⟨d, ⟨e⟩, hd⟩ := hω.exists_ext_residueField
  refine ⟨d, nonempty_derivedHom_iso_single I _ d ((c d).trans ((LinearEquiv.baseChange A B _ _
    e).trans ((extendScalarsObjTensorEquiv k).symm.trans e₁))) fun i hi ↦ ?_⟩
  have := hd i hi
  have : Subsingleton (B ⊗[A] (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj k) ⟶
    (shiftFunctor _ i).obj ω)) := inferInstance
  exact (c i).injective.subsingleton

/-! ### Finite injective dimension -/

/-- $\operatorname{Ext}^i_R(X,Y) \cong \operatorname{Ext}^i_S(X,\mathbf{R}\operatorname{Hom}(S,Y))$
for a homomorphism $R \to S$ and a complex `X` of `S`-modules ([Stacks, Tag 0A70]). -/
private noncomputable def extRestrictScalarsEquiv {R S : Type u} [CommRing R] [CommRing S]
    (q : R →+* S) (X : DerivedCategory (ModuleCat.{u} S)) (Y : DerivedCategory (ModuleCat.{u} R))
    (i : ℤ) : (((ModuleCat.restrictScalars.{u} q).mapDerivedCategory.obj X) ⟶ Y⟦i⟧) ≃
      (X ⟶ ((derivedHom.{u, u, u} q).obj Y)⟦i⟧) := by
  let adj := (restrictScalarsDerived_adj_derivedHom.{u, u, u} q).some
  letI := adj.rightAdjointCommShift ℤ
  exact (adj.homEquiv X (Y⟦i⟧)).trans
    (Iso.homCongr (Iso.refl X) (((derivedHom.{u, u, u} q).commShiftIso i).app Y))

/-- Let `R` be a local ring, `I` an ideal with $R/I$ Gorenstein and `K` a complex with
$\mathbf{R}\operatorname{Hom}(R/I,K) \cong (R/I)[-d]$.  Then $\operatorname{Ext}^i_R(k,K)$ vanishes
for the residue field `k` and all large `i`. -/
private theorem exists_subsingleton_ext_residueField {R : Type u} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≤ maximalIdeal R) [IsNoetherianRing (R ⧸ I)] [IsLocalRing (R ⧸ I)]
    (hR : IsGorensteinLocalRing (R ⧸ I)) {K : DerivedCategory (ModuleCat.{u} R)} {d : ℤ}
    (e : (derivedHom.{u, u, u} (Ideal.Quotient.mk I)).obj K ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (R ⧸ I)) d).obj
        (ModuleCat.of (R ⧸ I) (ULift.{u} (R ⧸ I)))) :
    ∃ b : ℤ, ∀ i : ℤ, b < i → Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R)))) K i) := by
  obtain ⟨m, n, hmn⟩ := hR.finiteInjectiveDimension
  let q := Ideal.Quotient.mk I
  let M := (ModuleCat.restrictScalars (Ideal.Quotient.factor hI)).obj
    (ModuleCat.of (R ⧸ maximalIdeal R) (ULift.{u} (R ⧸ maximalIdeal R)))
  let U := ModuleCat.of (R ⧸ I) (R ⧸ I)
  let S (j : ℤ) := DerivedCategory.singleFunctor (ModuleCat.{u} (R ⧸ I)) j
  let eM : ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R)) ≅ (ModuleCat.restrictScalars q).obj M :=
    ((Shrink.linearEquiv R (R ⧸ maximalIdeal R)).trans (ULift.moduleEquiv.symm :
      (R ⧸ maximalIdeal R) ≃ₗ[R] (ModuleCat.restrictScalars q).obj M)).toModuleIso
  refine ⟨n + d, fun i hi ↦ ?_⟩
  have h0 : Subsingleton ((S 0).obj M ⟶ ((S 0).obj U)⟦i - d⟧) :=
    (DCAG.InjectiveDimension.hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing
      _ m n).1.1 hmn M (i - d) (Or.inr (by lia))
  let eU : ((S 0).obj U)⟦i - d⟧ ≅ ((derivedHom.{u, u, u} q).obj K)⟦i⟧ :=
    (shiftFunctorAdd' _ (-d) i (i - d) (by lia)).app _ ≪≫ (shiftFunctor _ i).mapIso
      (((DerivedCategory.singleFunctors (ModuleCat.{u} (R ⧸ I))).shiftIso
        (-d) d 0 (by lia)).app U ≪≫ (S d).mapIso ULift.moduleEquiv.symm.toModuleIso ≪≫ e.symm)
  have h1 := (Iso.homCongr (Iso.refl ((S 0).obj M)) eU).subsingleton_congr.1 h0
  have h2 := (extRestrictScalarsEquiv q _ K i).subsingleton_congr.2 h1
  exact (Iso.homCongr (((ModuleCat.restrictScalars q).mapDerivedCategorySingleFunctor 0).app M ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso eM.symm)
      (Iso.refl _)).subsingleton_congr.1 h2

variable [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]

/-- Let $A \to B$ be a flat local homomorphism of Noetherian local rings whose closed fibre
$B/\mathfrak{m}_AB$ is Gorenstein.  If $\omega$ is a dualizing complex of `A`, then
$\omega \otimes^{\mathbf{L}}_A B$ is a dualizing complex of `B`. -/
theorem IsDualizingComplex.derivedExtensionScalars_of_isGorensteinLocalRing [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    [IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))]
    (hω : IsDualizingComplex ω)
    (hB : IsGorensteinLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) : IsDualizingComplex
      ((derivedExtensionScalarsGeneral.{u, u, u} (algebraMap A B)).functor.obj ω) := by
  have hf : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  have hfin (i : ℤ) := by
    have := hω.finiteCohomology i
    exact finite_homology_derivedExtensionScalars_of_flat hf ω i
  obtain ⟨a, ha⟩ := hω.exists_isGE
  obtain ⟨d, ⟨e⟩⟩ := hω.exists_derivedHom_closedFiber_iso_single (B := B)
  exact ⟨(DCAG.InjectiveDimension.hasFiniteInjectiveDimension_iff_residueField_ext_vanishing
    (ObjectProperty.FullSubcategory.mk _
      ⟨a, isGE_totalDerivedExtensionScalars_obj_of_flat _ hf ω a ha⟩) hfin).2
      (exists_subsingleton_ext_residueField
        (Ideal.map_le_iff_le_comap.2 (maximalIdeal_comap (algebraMap A B)).ge) hB e), hfin,
    hω.isDerivedHomothetyQuasiIso_derivedExtensionScalars⟩

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- The closed fibre of a regular local homomorphism is a regular local ring. -/
theorem isRegularLocalRing_closedFiber_of_isRegularRingHom {f : A →+* B} [IsLocalHom f]
    (hf : RingHom.IsRegular f) : IsRegularLocalRing (B ⧸ (maximalIdeal A).map f) := by
  algebraize [f]
  have : Algebra.IsGeometricallyRegular (maximalIdeal A).ResidueField ((maximalIdeal A).Fiber B) :=
    (hf.2 (maximalIdeal A)).2
  have : IsRegularRing ((maximalIdeal A).Fiber B) := isRegularRing_of_isGeometricallyRegular this
  have : IsRegularRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    .of_ringEquiv (maximalIdeal A).quotientMapRingEquivFiber.symm
  have : Nontrivial (B ⧸ (maximalIdeal A).map (algebraMap A B)) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top
      (Ideal.map_le_iff_le_comap.2 (maximalIdeal_comap (algebraMap A B)).ge))
  have : IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact .of_isRegularRing_of_isLocalRing _

/-- **Lemma 9.33 (1)** (`lem:regular-klt-base-change`): the base change of a dualizing complex along
a regular local homomorphism is a dualizing complex.

Source statement: "Let $(S,\mathfrak{m},k)$ be an excellent local $\mathbb{Q}$-algebra with a
dualizing complex $\omega^\bullet_S$. [...] Let $S \to S^\prime$ be a regular local homomorphism to
an excellent Noetherian local ring.  Then $\omega^\bullet_S \otimes^{\mathbf{L}}_S S^\prime$ is a
dualizing complex for $S^\prime$."

It holds for all Noetherian local rings: neither the excellence of the two rings nor the assumption
that they contain $\mathbb{Q}$ is used. -/
@[paper Lan26m "lem:regular-klt-base-change"]
theorem IsDualizingComplex.derivedExtensionScalars_of_isRegularRingHom {f : A →+* B} [IsLocalHom f]
    (hf : RingHom.IsRegular f) (hω : IsDualizingComplex ω) :
    IsDualizingComplex ((derivedExtensionScalarsGeneral.{u, u, u} f).functor.obj ω) := by
  algebraize [f]
  have := isRegularLocalRing_closedFiber_of_isRegularRingHom hf
  have : Module.Flat A B := hf.1
  exact hω.derivedExtensionScalars_of_isGorensteinLocalRing
    (IsRegularLocalRing.isGorensteinLocalRing _)

end Dualizing
