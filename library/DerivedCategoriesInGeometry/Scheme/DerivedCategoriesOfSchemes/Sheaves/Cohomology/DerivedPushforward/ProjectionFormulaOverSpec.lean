/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaOverSpec.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensorAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.SupportedComplexes.SupportedSectionsDirectSums
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaStrictlyPerfect
public import Preliminaries.CohomologyOnSites.DerivedTensor.Coproducts
public import Preliminaries.MoreOnAlgebra.Devissage.NatTransOnDerivedModulesByShifts
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration

/-!
# The projection formula over `Spec R`

Let `p : V ⟶ Spec R` be a quasi-compact and quasi-separated morphism of schemes.  For `E` in
`D_QCoh(𝒪_V)` and `A` in `D_QCoh(𝒪_{Spec R})`, the map `Rp_* E ⊗ A ⟶ Rp_*(E ⊗ Lp^* A)` is an
isomorphism.  This is the affine case of [Stacks, Tag 08EU].

## Main definitions

* `DCAG.Cohomology.DerivedProjectionFormula.tildeD`: the functor `D(R) ⥤ D(𝒪_{Spec R})` of
  associated sheaves.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.isIso_app_of_devissage`: a morphism of exact functors
  on `D(R)` that preserve direct sums is an isomorphism if it is one at the shifts of `R`.
* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_spec`: the projection
  formula.

## References

* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 09PB](https://stacks.math.columbia.edu/tag/09PB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.ProjectionFormulaPerfect
open DCAG.DerivedTensor.RingedSite

universe w u

namespace DCAG.Cohomology.DerivedProjectionFormula

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Direct sums and exact functors -/

section DirectSums

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  {J : Type*} [Category J]

/-- The composite of two functors that preserve colimits of shape `J` preserves them. -/
theorem preservesColimitsOfShape_comp' (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    (hF : PreservesColimitsOfShape J F) (hG : PreservesColimitsOfShape J G) :
    PreservesColimitsOfShape J (F ⋙ G) :=
  let := hF
  let := hG
  comp_preservesColimitsOfShape F G

/-- If `F ⋙ G` preserves and `G` reflects colimits of shape `J`, then `F` preserves them. -/
theorem preservesColimitsOfShape_of_reflects' (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    (hG : ReflectsColimitsOfShape J G) (hFG : PreservesColimitsOfShape J (F ⋙ G)) :
    PreservesColimitsOfShape J F :=
  let := hG
  let := hFG
  preservesColimitsOfShape_of_reflects_of_preserves F G

end DirectSums

/-- Let `Φ` be an exact functor on `D(A)` and `α : F ⟶ G` a morphism of exact functors such that `Φ
⋙ F` and `Φ ⋙ G` preserve direct sums.  If `α` is an isomorphism at `Φ(A[n])` for all `n`, then it
is one at `Φ(M)` for every `M` in `D(A)`.  See [Stacks, Tag 09PB]. -/
theorem isIso_app_of_devissage
    {C₀ : Type*} [Category* C₀] [Abelian C₀] [HasDerivedCategory.{w} C₀]
    {A : Type u} [Ring A] [Small.{u} A]
    (Φ : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory C₀) (cΦ : Φ.CommShift ℤ)
    (tΦ : letI := cΦ; Φ.IsTriangulated)
    (F G : DerivedCategory C₀ ⥤ DerivedCategory C₀) (cF : F.CommShift ℤ) (cG : G.CommShift ℤ)
    (tF : letI := cF; F.IsTriangulated) (tG : letI := cG; G.IsTriangulated)
    (pF : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) (Φ ⋙ F))
    (pG : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) (Φ ⋙ G))
    (α : F ⟶ G)
    (h : ∀ n : ℤ, IsIso (α.app (Φ.obj
      (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (Shrink.{u} A)))⟦n⟧))))
    (M : DerivedCategory (ModuleCat.{u} A)) : IsIso (α.app (Φ.obj M)) := by
  let := cΦ
  let := tΦ
  let := cF
  let := cG
  let := tF
  let := tG
  let := pF
  let := pG
  let : (Φ ⋙ F).CommShift ℤ := Functor.CommShift.comp _ _
  let : (Φ ⋙ G).CommShift ℤ := Functor.CommShift.comp _ _
  have : (Φ ⋙ F).IsTriangulated := inferInstance
  have : (Φ ⋙ G).IsTriangulated := inferInstance
  exact DCAG.CategoryTheory.ComponentwiseInvertibility.isIso_app_of_shifts_of_regularModule
    (Functor.whiskerLeft Φ α) h M

/-! ### The quasi-coherent subcategory -/

/-- The complexes of `𝒪_W`-modules with quasi-coherent cohomology. -/
abbrev derivedQCoh (W : Scheme.{u}) :=
  DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent W.ringCatSheaf)

/-- `D_QCoh(𝒪_W)` is closed under direct sums ([Stacks, Tag 08DT]). -/
theorem derivedQCoh_isClosedUnderCoproducts (W : Scheme.{u}) (I : Type u) :
    (derivedQCoh W).IsClosedUnderColimitsOfShape (Discrete I) :=
  DCAG.Cohomology.SupportedComplexes.quasicoherentDerivedProperty_isClosedUnderCoproducts W I

/-- The inclusion of `D_QCoh(𝒪_W)` in `D(𝒪_W)` preserves direct sums. -/
theorem preservesColimitsOfShape_discrete_derivedQCoh_ι (W : Scheme.{u}) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (derivedQCoh W).ι := by
  have := derivedQCoh_isClosedUnderCoproducts W I
  infer_instance

/-- The inclusion of `D_QCoh(𝒪_W)` in `D(𝒪_W)` reflects direct sums. -/
theorem reflectsColimitsOfShape_discrete_derivedQCoh_ι (W : Scheme.{u}) (I : Type u) :
    ReflectsColimitsOfShape (Discrete I) (derivedQCoh W).ι := by
  have := derivedQCoh_isClosedUnderCoproducts W I
  infer_instance

/-! ### Associated sheaves -/

variable (R : CommRingCat.{u})

/-- The functor `D(R) ⥤ D(𝒪_{Spec R})` induced by the associated sheaf of a module. -/
abbrev tildeD : DerivedCategory (ModuleCat.{u} R) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing (Spec R).toRingedSpace)) :=
  (tilde.functor R).mapDerivedCategory

/-- The functor `D(R) ⥤ D(𝒪_{Spec R})` of associated sheaves preserves direct sums. -/
theorem preservesColimitsOfShape_discrete_tildeD (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (tildeD R) :=
  preservesColimitsOfShape_comp' (derivedTilde R) (derivedQCoh (Spec R)).ι inferInstance
    (preservesColimitsOfShape_discrete_derivedQCoh_ι (Spec R) I)

/-- The sheaf of the module `R` is the structure sheaf of `Spec R`. -/
def tildeDUnitIso :
    (tildeD R).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of (R : Type u) (Shrink.{u} (R : Type u)))) ≅
      singleUnit (Spec R).toRingedSpace :=
  (tildeD R).mapIso
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso
        (Shrink.linearEquiv (R : Type u) (R : Type u)).toModuleIso) ≪≫
    ((tilde.functor R).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of (R : Type u) (R : Type u)) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso AlgebraicGeometry.tildeSelf

/-- The complex of sheaves of a shift of `R` is this shift of the structure sheaf. -/
def tildeDUnitShiftIso (n : ℤ) :
    (tildeD R).obj (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of (R : Type u) (Shrink.{u} (R : Type u))))⟦n⟧) ≅
      (singleUnit (Spec R).toRingedSpace)⟦n⟧ :=
  (((tilde.functor R).mapDerivedCategory).commShiftIso n).app
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of (R : Type u) (Shrink.{u} (R : Type u)))) ≪≫
    (shiftFunctor _ n).mapIso (tildeDUnitIso R)

/-! ### The projection formula -/

section Main

variable {V : Scheme.{u}} (p : V ⟶ Spec R) [QuasiCompact p] [QuasiSeparated p]
  (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing V.toRingedSpace)))
  (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
    (SheafOfModules.{u} (structureSheafRing V.toRingedSpace)) j).obj E).IsQuasicoherent)

omit [QuasiCompact p] [QuasiSeparated p] in
/-- `Lp^*` preserves direct sums. -/
theorem preservesColimitsOfShape_discrete_derivedPullback (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (derivedPullback p.toLRSHom.toShHom) := by
  have : (derivedPullback p.toLRSHom.toShHom).IsLeftAdjoint :=
    (derivedAdjunction p.toLRSHom.toShHom).isLeftAdjoint
  infer_instance

/-- The functor `A ↦ E ⊗ Lp^* A` from `D_QCoh(𝒪_{Spec R})` to `D_QCoh(𝒪_V)`. -/
def targetLift :
    (derivedQCoh (Spec R)).FullSubcategory ⥤ (derivedQCoh V).FullSubcategory :=
  ObjectProperty.lift _
    ((derivedQCoh (Spec R)).ι ⋙ derivedPullback p.toLRSHom.toShHom ⋙
      (derivedTensorProductFunctor V.toRingedSpace.sheaf).obj E)
    (fun A j ↦ DCAG.Duality.isQuasicoherent_homology_derivedTensor_anyModel V E
      ((derivedPullback p.toLRSHom.toShHom).obj A.obj) hE
      (fun k ↦ DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel p A.obj
        (fun m ↦ A.property m) k) j)

include hE

omit [QuasiCompact p] [QuasiSeparated p] in
/-- The functor `A ↦ E ⊗ Lp^* A` from `D_QCoh(𝒪_{Spec R})` to `D_QCoh(𝒪_V)` preserves direct sums.
-/
theorem preservesColimitsOfShape_discrete_targetLift (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (targetLift R p E hE) :=
  preservesColimitsOfShape_of_reflects' (targetLift R p E hE) (derivedQCoh V).ι
    (reflectsColimitsOfShape_discrete_derivedQCoh_ι V I)
    (preservesColimitsOfShape_comp' (derivedQCoh (Spec R)).ι
      (derivedPullback p.toLRSHom.toShHom ⋙
        (derivedTensorProductFunctor V.toRingedSpace.sheaf).obj E)
      (preservesColimitsOfShape_discrete_derivedQCoh_ι (Spec R) I)
      (preservesColimitsOfShape_comp' (derivedPullback p.toLRSHom.toShHom)
        ((derivedTensorProductFunctor V.toRingedSpace.sheaf).obj E)
        (preservesColimitsOfShape_discrete_derivedPullback R p I)
        (preservesColimitsOfShape_discrete_derivedTensorProductFunctor
          V.toRingedSpace.sheaf I E)))

/-- The functor `M ↦ Rp_*(E ⊗ Lp^* M̃)` on `D(R)` preserves direct sums. -/
theorem preservesColimitsOfShape_discrete_tildeD_comp_projectionFormulaTarget (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (tildeD R ⋙ projectionFormulaTarget p.toLRSHom.toShHom E) :=
  preservesColimitsOfShape_comp' (derivedTilde R)
    (targetLift R p E hE ⋙ (derivedQCoh V).ι ⋙ derivedPushforward p.toLRSHom.toShHom)
    inferInstance
    (preservesColimitsOfShape_comp' (targetLift R p E hE)
      ((derivedQCoh V).ι ⋙ derivedPushforward p.toLRSHom.toShHom)
      (preservesColimitsOfShape_discrete_targetLift R p E hE I)
      (SupportedComplexes.preservesColimitsOfShape_discrete_ι_comp_derivedPushforward
        p I))

omit hE

omit [QuasiCompact p] [QuasiSeparated p] in
/-- The functor `M ↦ Rp_* E ⊗ M̃` on `D(R)` preserves direct sums. -/
theorem preservesColimitsOfShape_discrete_tildeD_comp_projectionFormulaSource (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (tildeD R ⋙ projectionFormulaSource p.toLRSHom.toShHom E) :=
  preservesColimitsOfShape_comp' (tildeD R) (projectionFormulaSource p.toLRSHom.toShHom E)
    (preservesColimitsOfShape_discrete_tildeD R I)
    (preservesColimitsOfShape_discrete_derivedTensorProductFunctor
      (Spec R).toRingedSpace.sheaf I ((derivedPushforward p.toLRSHom.toShHom).obj E))

include hE

/-- For `E` in `D_QCoh(𝒪_V)` and `M` in `D(R)`, the map `Rp_* E ⊗ M̃ ⟶ Rp_*(E ⊗ Lp^* M̃)` is an
isomorphism. -/
theorem isIso_projectionFormulaMap_tildeD_obj (M : DerivedCategory (ModuleCat.{u} R)) :
    IsIso (projectionFormulaMap p.toLRSHom.toShHom E ((tildeD R).obj M)) := by
  refine isIso_app_of_devissage (tildeD R)
    (inferInstance : ((tilde.functor R).mapDerivedCategory).CommShift ℤ)
    (inferInstance : ((tilde.functor R).mapDerivedCategory).IsTriangulated)
    (projectionFormulaSource p.toLRSHom.toShHom E)
    (projectionFormulaTarget p.toLRSHom.toShHom E)
    ((canonicalDerivedTensorProduct (Spec R).toRingedSpace.sheaf).commShift_right _)
    (projectionFormulaTargetCommShift p.toLRSHom.toShHom E)
    ((canonicalDerivedTensorProduct (Spec R).toRingedSpace.sheaf).exact_right _)
    (projectionFormulaTarget_isTriangulated p.toLRSHom.toShHom E)
    (fun I ↦ preservesColimitsOfShape_discrete_tildeD_comp_projectionFormulaSource R p E I)
    (fun I ↦ preservesColimitsOfShape_discrete_tildeD_comp_projectionFormulaTarget R p E hE I)
    (projectionFormulaTransformation p.toLRSHom.toShHom E) (fun n ↦ ?_) M
  exact isIso_projectionFormulaMap_of_iso_right p.toLRSHom.toShHom E
    (tildeDUnitShiftIso R n).symm
    (isIso_projectionFormulaMap_unitShift p.toLRSHom.toShHom E n)

/-- Let `p : V ⟶ Spec R` be quasi-compact and quasi-separated.  For `E` in `D_QCoh(𝒪_V)` and `A` in
`D_QCoh(𝒪_{Spec R})`, the map `Rp_* E ⊗ A ⟶ Rp_*(E ⊗ Lp^* A)` is an isomorphism.  This is a case of
[Stacks, Tag 08EU]. -/
theorem isIso_projectionFormulaMap_of_spec
    (A : DerivedCategory (SheafOfModules.{u} (structureSheafRing (Spec R).toRingedSpace)))
    (hA : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing (Spec R).toRingedSpace)) j).obj
        A).IsQuasicoherent) :
    IsIso (projectionFormulaMap p.toLRSHom.toShHom E A) := by
  obtain ⟨M, ⟨eM⟩⟩ := AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory R A
    (fun j ↦ hA j)
  exact isIso_projectionFormulaMap_of_iso_right p.toLRSHom.toShHom E eM
    (isIso_projectionFormulaMap_tildeD_obj R p E hE M)

end Main

end DCAG.Cohomology.DerivedProjectionFormula

end
