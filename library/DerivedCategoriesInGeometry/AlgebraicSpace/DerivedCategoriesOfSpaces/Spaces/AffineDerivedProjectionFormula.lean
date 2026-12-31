/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensorIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardDirectSums
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapEquivalence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.MoreOnAlgebra.Devissage.CompactGeneratedNatTransLocallySmall

/-!
# The projection formula over an affine algebraic space

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces with `Y` affine.
For `E ∈ D_QCoh(𝒪_X)` and `K ∈ D_QCoh(𝒪_Y)` the projection formula map `Rf_*(E) ⊗^L K ⟶ Rf_*(E ⊗^L
Lf^*K)` is an isomorphism.

## Main results

* `AlgebraicGeometry.Space.isIso_app_of_forall_isIso_app_of_isAffineSpace`: a criterion at the
  shifts of `𝒪_Y`
* `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap_of_iso`: the case `K ≅ 𝒪_Y[q]`, for
  every morphism `f`
* `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap_of_isAffineSpace`

## References

* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_modules_ringUniverse
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- For every morphism `f`, the projection formula map `Rf_*(E) ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` is an
isomorphism if `K` is isomorphic to a shift of `𝒪_Y`. -/
theorem isIso_smallEtaleProjectionFormulaMap_of_iso (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    {K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))} (q : ℤ)
    (e : K ≅ DerivedCategory.Q.obj
      (DCAG.SheafOfModules.singleUnitComplex (smallEtaleRingedTopos B S hS Y).O q)) :
    IsIso (smallEtaleProjectionFormulaMap B S hS f E K) := by
  let L := smallEtaleDerivedModulePullback B S hS f
  have : ((smallEtaleDerivedTensor B S hS Y).flip.obj K).IsEquivalence :=
    (smallEtaleDerivedTensorProduct B S hS Y).isEquivalence_tensor_flip_obj_of_iso q e
  have : ((smallEtaleDerivedTensor B S hS X).flip.obj (L.obj K)).IsEquivalence :=
    (smallEtaleDerivedTensorProduct B S hS X).isEquivalence_tensor_flip_obj_of_iso q
      (L.mapIso e ≪≫ DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackSingleUnitIso
        (smallEtaleRingedToposHom B S hS f) q)
  have := isEquivalence_curry_uncurry_flip_obj (smallEtaleDerivedTensor B S hS Y) K
  have := isEquivalence_curry_uncurry_flip_obj (smallEtaleDerivedTensor B S hS X) (L.obj K)
  exact isIso_adjunctionTensorMap_of_isEquivalence (smallEtaleDerivedModuleAdjunction B S hS f)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (smallEtaleDerivedPullbackTensorIso f).hom E K

/-- The projection formula map `Rf_*(E) ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)`, natural in `K`. -/
def smallEtaleProjectionFormulaNatTrans (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedTensor B S hS Y).obj
        ((derivedPushforward (X := smallEtaleRingedTopos B S hS _)
          (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f)).obj E) ⟶
      smallEtaleDerivedModulePullback B S hS f ⋙ (smallEtaleDerivedTensor B S hS X).obj E ⋙
        derivedPushforward (X := smallEtaleRingedTopos B S hS _)
          (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f) where
  app K := smallEtaleProjectionFormulaMap B S hS f E K
  naturality _ _ k := by
    have h := adjunctionTensorMap_natural (smallEtaleDerivedModuleAdjunction B S hS f)
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
      (smallEtaleDerivedPullbackTensorIso f).hom (𝟙 E) k
    simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h
    exact h

/-- Let `Y` be an affine algebraic space, and let `F` and `G` be triangulated functors on
`D_QCoh(𝒪_Y)` that commute with direct sums.  A natural transformation `F ⟶ G` is an isomorphism if
it is one at all shifts of `𝒪_Y`. -/
private theorem isIso_app_of_forall_isIso_app_unitQuasicoherent_shift
    (hY : IsAffineSpace B S hS Y.1)
    {F G : (QcohDerived B S hS Y).FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) F]
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) G] (τ : F ⟶ G)
    (hτ : ∀ n : ℤ, IsIso (τ.app ((unitQuasicoherent Y.2)⟦n⟧)))
    (K : (QcohDerived B S hS Y).FullSubcategory) : IsIso (τ.app K) := by
  have : HasCoproducts.{u} (QcohDerived B S hS Y).FullSubcategory := fun I ↦ by
    have := isClosedUnderColimitsOfShape_qcohDerived B S hS Y I
    infer_instance
  have : LocallySmall.{u} (QcohDerived B S hS Y).FullSubcategory := inferInstance
  obtain ⟨hc, hg⟩ :=
    isCompactObject_and_isWeakTriangulatedGenerator_unitQuasicoherent (X := Y.1) (hX := Y.2) hY
  have hsingle : ObjectProperty.ofObj (fun _ : PUnit.{u + 1} ↦ unitQuasicoherent Y.2) =
      ObjectProperty.singleton (unitQuasicoherent Y.2) := by
    ext Z
    rw [ObjectProperty.ofObj_iff, ObjectProperty.singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h⟩⟩
  exact DCAG.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
    τ (fun _ : PUnit.{u + 1} ↦ unitQuasicoherent Y.2) (fun _ ↦ hc)
    (fun Z hZ ↦ hg Z (by rwa [← hsingle])) (fun _ n ↦ hτ n) K

/-- The inclusion of `D_QCoh(𝒪_Y)` into `D(𝒪_Y)` commutes with direct sums. -/
private theorem preservesColimitsOfShape_ι_qcohDerived (Y : AlgebraicSpaces B S hS) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (QcohDerived B S hS Y).ι := by
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS Y I
  infer_instance

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces.  If a
functor `G` with values in `D_QCoh(𝒪_X)` commutes with direct sums, then so does `Rf_* ∘ G`. -/
private theorem preservesColimitsOfShape_comp_derivedModulePushforward (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    {C : Type*} [Category* C]
    (G : C ⥤ DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (I : Type u)
    [PreservesColimitsOfShape (Discrete I) G] (hG : ∀ K, QcohDerived B S hS X (G.obj K)) :
    PreservesColimitsOfShape (Discrete I) (G ⋙ derivedModulePushforward B S hS f) := by
  refine ⟨fun {J} ↦ ?_⟩
  suffices ∀ F : I → C, PreservesColimit (Discrete.functor F)
      (G ⋙ derivedModulePushforward B S hS f) from
    preservesColimit_of_iso_diagram _ Discrete.natIsoFunctor.symm
  intro F
  have : PreservesColimit (Discrete.functor (G.obj ∘ F)) (derivedModulePushforward B S hS f) :=
    preservesColimit_derivedModulePushforward B S hS f hfqc hfqs _ fun i ↦ hG (F i)
  have : PreservesColimit (Discrete.functor F ⋙ G) (derivedModulePushforward B S hS f) :=
    preservesColimit_of_iso_diagram _ (Discrete.compNatIsoDiscrete F G).symm
  exact comp_preservesColimit G _

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces.  If an
endofunctor `T` of `D(𝒪_X)` commutes with direct sums and preserves `D_QCoh(𝒪_X)`, then the functor
`K ↦ Rf_*(T(Lf^*K))` on `D_QCoh(𝒪_Y)` commutes with direct sums. -/
private theorem preservesColimitsOfShape_ι_comp_smallEtaleDerivedModulePullback_comp (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (T : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (I : Type u) [PreservesColimitsOfShape (Discrete I) T]
    (hT : ∀ E, QcohDerived B S hS X E → QcohDerived B S hS X (T.obj E)) :
    PreservesColimitsOfShape (Discrete I) ((QcohDerived B S hS Y).ι ⋙
      smallEtaleDerivedModulePullback B S hS f ⋙ T ⋙ derivedModulePushforward B S hS f) := by
  let ι : (QcohDerived B S hS Y).FullSubcategory ⥤
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :=
    (QcohDerived B S hS Y).ι
  let L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ⥤
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
    smallEtaleDerivedModulePullback B S hS f
  have : PreservesColimitsOfShape (Discrete I) ι := preservesColimitsOfShape_ι_qcohDerived Y I
  have : PreservesColimitsOfShape (Discrete I) L :=
    (smallEtaleDerivedModuleAdjunction B S hS f).leftAdjoint_preservesColimits
      |>.preservesColimitsOfShape
  exact preservesColimitsOfShape_comp_derivedModulePushforward f hfqc hfqs (ι ⋙ L ⋙ T) I
    fun K ↦ hT _ (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ f K.obj K.property)

/-- The object `𝒪_Y[n]` of `D_QCoh(𝒪_Y)` is the structure sheaf in degree `-n`. -/
private def unitQuasicoherentShiftIso (Y : AlgebraicSpaces B S hS) (n : ℤ) :
    ((unitQuasicoherent Y.2)⟦n⟧).obj ≅ DerivedCategory.Q.obj
      (DCAG.SheafOfModules.singleUnitComplex (smallEtaleRingedTopos B S hS Y).O (-n)) :=
  ((QcohDerived B S hS Y).ι.commShiftIso n).app _ ≪≫ structureDerivedShiftIso Y n

/-- Let `Y` be an affine algebraic space, and let `F` and `G` be triangulated endofunctors of
`D(𝒪_Y)` such that `F` and the restriction of `G` to `D_QCoh(𝒪_Y)` commute with direct sums.  A
natural transformation `F ⟶ G` is an isomorphism on `D_QCoh(𝒪_Y)` if it is one at the shifts of
`𝒪_Y`. -/
private theorem isIso_app_of_forall_iso_singleUnitComplex (hY : IsAffineSpace B S hS Y.1)
    {F G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) F]
    (hG : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) ((QcohDerived B S hS Y).ι ⋙ G))
    (τ : F ⟶ G) (hτ : ∀ (q : ℤ)
      (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))),
      (K ≅ DerivedCategory.Q.obj
        (DCAG.SheafOfModules.singleUnitComplex (smallEtaleRingedTopos B S hS Y).O q)) →
          IsIso (τ.app K))
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hK : QcohDerived B S hS Y K) : IsIso (τ.app K) := by
  let ι : (QcohDerived B S hS Y).FullSubcategory ⥤
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :=
    (QcohDerived B S hS Y).ι
  let : ι.CommShift ℤ := (inferInstance : (QcohDerived B S hS Y).ι.CommShift ℤ)
  let : ι.IsTriangulated := (inferInstance : (QcohDerived B S hS Y).ι.IsTriangulated)
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) ι :=
    preservesColimitsOfShape_ι_qcohDerived Y I
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) (ι ⋙ G) := hG I
  exact isIso_app_of_forall_isIso_app_unitQuasicoherent_shift hY (F := ι ⋙ F) (G := ι ⋙ G)
    (Functor.whiskerLeft ι τ) (fun n ↦ hτ (-n) _ (unitQuasicoherentShiftIso Y n)) ⟨K, hK⟩

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces with `Y`
affine, and let `T₁` on `D(𝒪_Y)` and `T₂` on `D(𝒪_X)` be triangulated endofunctors that commute with
direct sums, such that `T₂` preserves `D_QCoh(𝒪_X)`.  A natural transformation from `T₁` to
`K ↦ Rf_*(T₂(Lf^*K))` is an isomorphism on `D_QCoh(𝒪_Y)` if it is one at the shifts of `𝒪_Y`. -/
theorem isIso_app_of_forall_isIso_app_of_isAffineSpace (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1)
    {T₁ : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    {T₂ : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
    [T₁.CommShift ℤ] [T₁.IsTriangulated] [T₂.CommShift ℤ] [T₂.IsTriangulated]
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) T₁]
    [∀ I : Type u, PreservesColimitsOfShape (Discrete I) T₂]
    (hT₂ : ∀ E, QcohDerived B S hS X E → QcohDerived B S hS X (T₂.obj E))
    (τ : T₁ ⟶ smallEtaleDerivedModulePullback B S hS f ⋙ T₂ ⋙ derivedModulePushforward B S hS f)
    (hτ : ∀ (q : ℤ)
      (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))),
      (K ≅ DerivedCategory.Q.obj
        (DCAG.SheafOfModules.singleUnitComplex (smallEtaleRingedTopos B S hS Y).O q)) →
          IsIso (τ.app K))
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hK : QcohDerived B S hS Y K) : IsIso (τ.app K) := by
  let R : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :=
    derivedModulePushforward B S hS f
  let : R.CommShift ℤ := derivedModulePushforward_commShift B S hS f
  let : R.IsTriangulated := derivedModulePushforward_isTriangulated B S hS f
  exact isIso_app_of_forall_iso_singleUnitComplex hY
    (G := smallEtaleDerivedModulePullback B S hS f ⋙ T₂ ⋙ R)
    (fun I ↦ preservesColimitsOfShape_ι_comp_smallEtaleDerivedModulePullback_comp f hfqc hfqs T₂ I
      hT₂) τ hτ K hK

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces with `Y`
affine. For `E ∈ D_QCoh(𝒪_X)` and `K ∈ D_QCoh(𝒪_Y)` the projection formula map `Rf_*(E) ⊗^L K ⟶
Rf_*(E ⊗^L Lf^*K)` is an isomorphism. -/
theorem isIso_smallEtaleProjectionFormulaMap_of_isAffineSpace (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hK : QcohDerived B S hS Y K) :
    IsIso (smallEtaleProjectionFormulaMap B S hS f E K) := by
  let TY := smallEtaleDerivedTensorProduct B S hS Y
  let TX := smallEtaleDerivedTensorProduct B S hS X
  let T₁ : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ⥤
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :=
    (smallEtaleDerivedTensor B S hS Y).obj ((derivedModulePushforward B S hS f).obj E)
  let T₂ : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
    (smallEtaleDerivedTensor B S hS X).obj E
  let : T₁.CommShift ℤ := TY.commShift_right _
  let : T₁.IsTriangulated := TY.exact_right _
  let : T₂.CommShift ℤ := TX.commShift_right _
  let : T₂.IsTriangulated := TX.exact_right _
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) T₁ :=
    DCAG.SheafOfModules.DerivedTensorProduct.preservesColimitsOfShape_tensor_obj TY _ I
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) T₂ :=
    DCAG.SheafOfModules.DerivedTensorProduct.preservesColimitsOfShape_tensor_obj TX _ I
  exact isIso_app_of_forall_isIso_app_of_isAffineSpace f hfqc hfqs hY (T₁ := T₁) (T₂ := T₂)
    (fun E' hE' ↦ qcohDerived_smallEtaleDerivedTensor X E E' hE hE')
    (smallEtaleProjectionFormulaNatTrans f E)
    (fun q _ e ↦ isIso_smallEtaleProjectionFormulaMap_of_iso f E q e) K hK

end AlgebraicGeometry.Space
