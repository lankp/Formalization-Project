/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaQCohCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSums
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceModulesAbelian

/-!
# The projection morphism at direct sums

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes, and let `E` have
quasi-coherent cohomology. If `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for each member
of a family of objects with quasi-coherent cohomology, then it is one for their direct sum.

## Main results

* `DCAG.Cohomology.ProjectionFormulaQCohCoproducts.preservesColimitsOfShape_derivedTensor_obj`: the
  derived tensor product preserves direct sums.
* `DCAG.Cohomology.ProjectionFormulaQCohCoproducts.isIso_projectionFormulaMap_sigma`: the statement.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedProjectionFormula

universe u

namespace DCAG.Cohomology.ProjectionFormulaQCohCoproducts

/-! ### Natural transformations at direct sums -/

section Abstract

variable {C D : Type*} [Category C] [Category D]

/-- Let `τ : F ⟶ G` be a natural transformation of functors that preserve the direct sum of a
family. If `τ` is an isomorphism at each member, then it is one at the direct sum. -/
theorem isIso_of_isIso_app_of_isIso_sigmaComparison (F G : C ⥤ D)
    (τ : ∀ c : C, F.obj c ⟶ G.obj c)
    (hτ : ∀ {c c' : C} (g : c ⟶ c'), F.map g ≫ τ c' = τ c ≫ G.map g)
    {I : Type*} (Z : I → C) [HasCoproduct Z]
    [HasCoproduct fun i ↦ F.obj (Z i)] [HasCoproduct fun i ↦ G.obj (Z i)]
    (hF : IsIso (sigmaComparison F Z)) (hG : IsIso (sigmaComparison G Z))
    (h : ∀ i, IsIso (τ (Z i))) :
    IsIso (τ (∐ Z)) := by
  have hmap : IsIso (Limits.Sigma.map fun i ↦ τ (Z i)) := by
    refine ⟨Limits.Sigma.map fun i ↦ inv (τ (Z i)), ?_, ?_⟩ <;>
      exact Limits.Sigma.hom_ext _ _ fun i ↦ by simp
  have hsq : sigmaComparison F Z ≫ τ (∐ Z) =
      (Limits.Sigma.map fun i ↦ τ (Z i)) ≫ sigmaComparison G Z := by
    refine Limits.Sigma.hom_ext _ _ fun i ↦ ?_
    have hL : Limits.Sigma.ι (fun i ↦ F.obj (Z i)) i ≫ sigmaComparison F Z ≫ τ (∐ Z) =
        τ (Z i) ≫ G.map (Limits.Sigma.ι Z i) := by
      rw [← Category.assoc, ι_comp_sigmaComparison, hτ (Limits.Sigma.ι Z i)]
    have hR : Limits.Sigma.ι (fun i ↦ F.obj (Z i)) i ≫
        (Limits.Sigma.map fun i ↦ τ (Z i)) ≫ sigmaComparison G Z =
          τ (Z i) ≫ G.map (Limits.Sigma.ι Z i) := by
      rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, ι_comp_sigmaComparison]
    rw [hL, hR]
  have hgoal : IsIso (sigmaComparison F Z ≫ τ (∐ Z)) := by
    rw [hsq]
    have := hmap
    have := hG
    infer_instance
  have := hF
  exact IsIso.of_isIso_comp_left (sigmaComparison F Z) (τ (∐ Z))

end Abstract

/-! ### Total complexes and direct sums -/

section MapBifunctor

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [Preadditive E] [HasCoproducts.{0} E]
  (F : C ⥤ D ⥤ E) [F.PreservesZeroMorphisms]
  [∀ M, (F.obj M).PreservesZeroMorphisms]
  [∀ (A : CochainComplex C ℤ) (B : CochainComplex D ℤ),
    HomologicalComplex.HasMapBifunctor A B F (ComplexShape.up ℤ)]

/-- The functor `L ↦ Tot(F(A, L))` is the functor of double complexes `F(A, -)` followed by the
total complex. -/
def map₂HomologicalComplexObjIso (A : CochainComplex C ℤ) :
    (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj A ≅
      (F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj A ⋙
        HomologicalComplex₂.totalFunctor E (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {B _} g ↦ by
    have hid : ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
            (ComplexShape.up ℤ)).map (𝟙 A)).app B ≫
          ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
            (ComplexShape.up ℤ)).obj A).map g =
        ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj A).map g := by
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    exact (Category.comp_id _).trans
      ((congrArg (fun φ ↦ HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)) hid).trans
        (Category.id_comp _).symm)

variable {J : Type*} [Category J] [HasColimitsOfShape J D] [HasColimitsOfShape J E]
  [∀ M, PreservesColimitsOfShape J (F.obj M)]

/-- If each functor `F(A i, -)` preserves a colimit, then so does `L ↦ Tot(F(A, L))`. -/
theorem preservesColimit_map₂HomologicalComplex_obj (A : CochainComplex C ℤ)
    (Dg : J ⥤ CochainComplex D ℤ) :
    PreservesColimit Dg
      ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj A) := by
  have h₁ : PreservesColimit Dg
      ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj A) :=
    CochainComplex.KFlat.preservesColimit_mapBifunctorObj Dg A F
  have h₂ : PreservesColimit (Dg ⋙ (F.mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj A)
      (HomologicalComplex₂.totalFunctor E (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)) :=
    CochainComplex.KFlat.preservesColimit_totalFunctor (ComplexShape.up ℤ) _
  have h₃ : PreservesColimit Dg
      ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj A ⋙
        HomologicalComplex₂.totalFunctor E (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)) := comp_preservesColimit _ _
  exact preservesColimit_of_natIso _ (map₂HomologicalComplexObjIso F A).symm

/-- `Tot(F(A, -))` preserves `J`-colimits, the shape-level form of
`preservesColimit_map₂HomologicalComplex_obj`. -/
theorem preservesColimitsOfShape_map₂HomologicalComplex_obj (A : CochainComplex C ℤ) :
    PreservesColimitsOfShape J
      ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj A) :=
  ⟨fun {Dg} ↦ preservesColimit_map₂HomologicalComplex_obj F A Dg⟩

end MapBifunctor

/-! ### The derived tensor product and direct sums -/

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens
attribute [local instance] DCAG.AssociatedSheaf.abelianModulesRingSheaf
attribute [local instance] DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

/-- The functor `L ↦ Tot(A ⊗ L)` on complexes of modules preserves direct sums. -/
theorem preservesColimitsOfShape_tensorComplex_obj (Z : RingedSpace.{u, u}) (I : Type u)
    (A : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf) ℤ) :
    PreservesColimitsOfShape (Discrete I)
      ((DCAG.SheafOfModules.Tensor.tensorComplex Z.sheaf).obj A) := by
  have hcol : HasColimitsOfShape (Discrete I)
      (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf) := inferInstance
  have hcop : HasCoproducts.{0} (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf) :=
    fun _ ↦ inferInstance
  have hF : ∀ M : DCAG.DerivedTensor.RingedSite.Modules Z.sheaf,
      PreservesColimitsOfShape (Discrete I)
        ((DCAG.SheafOfModules.Tensor.sheafTensor Z.sheaf).obj M) := fun M ↦
    (DCAG.SheafOfModules.preservesColimits_sheafTensorObj Z.sheaf M).preservesColimitsOfShape
  exact preservesColimitsOfShape_map₂HomologicalComplex_obj
    (DCAG.SheafOfModules.Tensor.sheafTensor Z.sheaf) A

/-- For a K-flat complex `A₀`, the isomorphism `A₀ ⊗^L Q L ≅ Q Tot(A₀ ⊗ L)`, natural in `L`. -/
private def derivedTensorCompQIso (Z : RingedSpace.{u, u})
    (A₀ : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf) ℤ)
    (hA₀ : CochainComplex.KFlatBifunctor.KFlat
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) A₀) :
    DerivedCategory.Q ⋙
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).obj
          (DerivedCategory.Q.obj A₀) ≅
      (DCAG.SheafOfModules.Tensor.tensorComplex Z.sheaf).obj A₀ ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun L ↦ (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
      Z.sheaf).comparisonLeft A₀ L hA₀) (fun {L L'} g ↦ by
        have h := (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
          Z.sheaf).toTensor_naturality (𝟙 A₀) g
        rw [DerivedCategory.Q.map_id A₀,
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).map_id,
          NatTrans.id_app, Category.id_comp,
          (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
            Z.sheaf).toTensor_eq_comparisonLeft A₀ L hA₀,
          (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
            Z.sheaf).toTensor_eq_comparisonLeft A₀ L' hA₀] at h
        exact h)

/-- Let `Z` be a ringed space and `A` in `D(O_Z)`. The functor `A ⊗^L -` preserves direct sums. -/
theorem preservesColimitsOfShape_derivedTensor_obj (Z : RingedSpace.{u, u}) (I : Type u)
    (A : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf)) :
    PreservesColimitsOfShape (Discrete I)
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).obj A) := by
  obtain ⟨A₀, p, hA₀, hp⟩ := DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso Z.sheaf
    (DerivedCategory.Q.objPreimage A)
  have hpiso := (DerivedCategory.isIso_Q_map_iff_quasiIso
    (C := DCAG.DerivedTensor.RingedSite.Modules Z.sheaf) p).2 hp
  have e : (DerivedCategory.Q.obj A₀ :
      DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf)) ≅ A :=
    @asIso _ _ _ _ (DerivedCategory.Q.map p) hpiso ≪≫ DerivedCategory.Q.objObjPreimageIso A
  refine (preservesColimitsOfShape_iff_of_natIso
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).mapIso e)).1 ?_
  have hQ : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.Q (C := DCAG.DerivedTensor.RingedSite.Modules Z.sheaf)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts _ I
  have hTot : PreservesColimitsOfShape (Discrete I)
      ((DCAG.SheafOfModules.Tensor.tensorComplex Z.sheaf).obj A₀) :=
    preservesColimitsOfShape_tensorComplex_obj Z I A₀
  have hH : PreservesColimitsOfShape (Discrete I)
      ((DCAG.SheafOfModules.Tensor.tensorComplex Z.sheaf).obj A₀ ⋙
        DerivedCategory.Q) := comp_preservesColimitsOfShape _ _
  have hcomp : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.Q ⋙
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).obj
          (DerivedCategory.Q.obj A₀)) :=
    (preservesColimitsOfShape_iff_of_natIso (derivedTensorCompQIso Z A₀ hA₀)).2 hH
  exact CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp DerivedCategory.Q
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf).obj
      (DerivedCategory.Q.obj A₀)) I

/-! ### The source and the target as functors -/

attribute [local implicit_reducible] TopCat.Sheaf structureSheafRing
  CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

/-- The functor `K ↦ Rf_* E ⊗^L K`. It is reducible since it only abbreviates a composite of
functors. -/
abbrev lhsFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) :=
  (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.toRingedSpace.sheaf).obj
    ((derivedPushforward f.toLRSHom.toShHom).obj E)

/-- The functor `K ↦ Rf_*(E ⊗^L Lf^* K)`. It is reducible since it only abbreviates a composite of
functors. -/
abbrev rhsFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) :=
  (derivedPullback f.toLRSHom.toShHom ⋙
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        X.toRingedSpace.sheaf).obj E) ⋙
    derivedPushforward f.toLRSHom.toShHom

/-! ### Quasi-coherent cohomology -/

/-- Let `f` be a morphism of schemes. If `K` has quasi-coherent cohomology, then so does `Lf^* K`.
See [Stacks, Tag 08DW]. -/
theorem isDQCoh_derivedPullback_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hK : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) K) :
    DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace)
      ((derivedPullback f.toLRSHom.toShHom).obj K) :=
  fun i ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel f K hK i

/-- If `E` and `K` have quasi-coherent cohomology, then so does `E ⊗^L K`. See
[Stacks, Tag 08DX]. -/
theorem isDQCoh_derivedTensor_obj (X : Scheme.{u})
    (E K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hE : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace) E)
    (hK : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace) K) :
    DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace)
      (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        X.toRingedSpace.sheaf).obj E).obj K) :=
  fun i ↦ AlgebraicGeometry.TorFormula.isQuasicoherent_homology_derivedTensor X E K hE hK i

/-! ### The source and the target preserve direct sums -/

/-- The functor `K ↦ Rf_* E ⊗^L K` preserves direct sums. -/
theorem isIso_sigmaComparison_lhsFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    {I : Type u}
    (Z : I → DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))) :
    IsIso (sigmaComparison (lhsFunctor f E) Z) := by
  have hp : PreservesColimitsOfShape (Discrete I) (lhsFunctor f E) :=
    preservesColimitsOfShape_derivedTensor_obj Y.toRingedSpace I _
  exact isIso_sigmaComparison_of_preservesColimit _ _ inferInstance

/-- If `E` has quasi-coherent cohomology, then the functor `K ↦ Rf_*(E ⊗^L Lf^* K)` preserves direct
sums of objects with quasi-coherent cohomology. -/
theorem isIso_sigmaComparison_rhsFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hE : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace) E)
    {I : Type u}
    (Z : I → DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hZ : ∀ i, DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) (Z i)) :
    IsIso (sigmaComparison (rhsFunctor f E) Z) := by
  have hpa : PreservesColimitsOfSize.{u, u} (derivedPullback f.toLRSHom.toShHom) :=
    (derivedAdjunction f.toLRSHom.toShHom).leftAdjoint_preservesColimits
  have hpt : PreservesColimitsOfShape (Discrete I)
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        X.toRingedSpace.sheaf).obj E) :=
    preservesColimitsOfShape_derivedTensor_obj X.toRingedSpace I E
  have hcomp : PreservesColimitsOfShape (Discrete I)
      (derivedPullback f.toLRSHom.toShHom ⋙
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
          X.toRingedSpace.sheaf).obj E) := comp_preservesColimitsOfShape _ _
  have hfst : IsIso (sigmaComparison (derivedPullback f.toLRSHom.toShHom ⋙
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        X.toRingedSpace.sheaf).obj E) Z) :=
    isIso_sigmaComparison_of_preservesColimit _ _ inferInstance
  have hqc : ∀ (i : I) (j : ℤ), ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) j).obj
        ((derivedPullback f.toLRSHom.toShHom ⋙
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
            X.toRingedSpace.sheaf).obj E).obj (Z i))).IsQuasicoherent := fun i ↦
    isDQCoh_derivedTensor_obj X E _ hE (isDQCoh_derivedPullback_obj f (Z i) (hZ i))
  have hpush : IsIso (sigmaComparison (derivedPushforward f.toLRSHom.toShHom)
      fun i ↦ (derivedPullback f.toLRSHom.toShHom ⋙
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
          X.toRingedSpace.sheaf).obj E).obj (Z i)) :=
    DCAG.Duality.DerivedPushforward.isIso_sigmaComparison_of_isQuasicoherent f _ hqc
  change IsIso (sigmaComparison ((derivedPullback f.toLRSHom.toShHom ⋙
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        X.toRingedSpace.sheaf).obj E) ⋙ derivedPushforward f.toLRSHom.toShHom) Z)
  rw [sigmaComparison_comp]
  infer_instance

/-! ### The projection morphism at a direct sum -/

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes, and let `E` and the
objects `Z i` have quasi-coherent cohomology. If `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an
isomorphism for each `K = Z i`, then it is one for their direct sum. -/
theorem isIso_projectionFormulaMap_sigma {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hE : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace) E)
    {I : Type u}
    (Z : I → DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    [HasCoproduct Z]
    (hZ : ∀ i, DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) (Z i))
    (h : ∀ i, IsIso (projectionFormulaMap f.toLRSHom.toShHom E (Z i))) :
    IsIso (projectionFormulaMap f.toLRSHom.toShHom E (∐ Z)) :=
  isIso_of_isIso_app_of_isIso_sigmaComparison (lhsFunctor f E) (rhsFunctor f E)
    (fun K ↦ projectionFormulaMap f.toLRSHom.toShHom E K)
    (fun {_ _} g ↦ projectionFormulaMap_natural_right f.toLRSHom.toShHom E g) Z
    (isIso_sigmaComparison_lhsFunctor f E Z)
    (isIso_sigmaComparison_rhsFunctor f E hE Z hZ) h

end DCAG.Cohomology.ProjectionFormulaQCohCoproducts

end
