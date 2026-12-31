/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHomNatural
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MonoidalPull
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaSnd
public import Preliminaries.Categories.FunctorSquares
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded

/-!
# Integral transforms are linear over the base

Let `p : W ⟶ Y₁` and `q : W ⟶ Y₂` be morphisms over an algebraic space `Z`, with structure
morphisms `f₁ : Y₁ ⟶ Z` and `f₂ : Y₂ ⟶ Z`, and let `K ∈ D_qc(W)`.  The functor
`Φ = Rq_*(Lp^*(-) ⊗^L K)` is linear over `D_qc(Z)`: `Lf₂^*E ⊗^L Φ(P) ≅ Φ(Lf₁^*E ⊗^L P)`, naturally
in `E ∈ D_qc(Z)` and `P ∈ D_qc(Y₁)`.

## Main definitions

* `DCAG.IntegralTransform.spanTransformLinearMap`: the map
  `Lf₂^*E ⊗^L Φ(P) ⟶ Φ(Lf₁^*E ⊗^L P)`; `DCAG.IntegralTransform.transformOverLinearMap`: the
  same for the integral transform with a kernel on `Y₁ ×_Z Y₂`.

## Main results

* `DCAG.IntegralTransform.isIso_spanTransformLinearMap`: it is an isomorphism.
* `DCAG.IntegralTransform.spanTransformLinearMap_naturality_left`,
  `DCAG.IntegralTransform.spanTransformLinearMap_naturality_right`: it is natural in `E` and
  in `P`.

## References

* [GL26b, Lemma 4.5]
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped CategoryTheory.Prod

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W Y₁ Y₂ Z : AlgebraicSpaces B S hS}

/-- The projection formula map `A ⊗^L Rq_*M ⟶ Rq_*(Lq^*A ⊗^L M)` (AxiomMath's
`smallEtaleProjectionFormulaMapSnd`, [Stacks, Tag 08IN]). -/
def projectionFormulaMapSnd (q : W ⟶ Y₂) (A : D B S hS Y₂) (M : D B S hS W) :
    tensorObj A ((push q).obj M) ⟶ (push q).obj (tensorObj ((pull q).obj A) M) :=
  smallEtaleProjectionFormulaMapSnd q A M

/-- `projectionFormulaMapSnd` is natural in both variables. -/
theorem projectionFormulaMapSnd_naturality (q : W ⟶ Y₂) {A A' : D B S hS Y₂} (a : A ⟶ A')
    {M M' : D B S hS W} (m : M ⟶ M') :
    (((tensor Y₂).map a).app ((push q).obj M) ≫ ((tensor Y₂).obj A').map ((push q).map m)) ≫
        projectionFormulaMapSnd q A' M' =
      projectionFormulaMapSnd q A M ≫
        (push q).map (((tensor W).map ((pull q).map a)).app M ≫
          ((tensor W).obj ((pull q).obj A')).map m) :=
  CategoryTheory.adjunctionTensorMapSnd_natural
    (smallEtaleDerivedModuleAdjunction B S hS q)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y₂))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS W))
    (smallEtaleDerivedPullbackTensorIso q).hom a m

/-- `projectionFormulaMapSnd` is natural in the object of `D(Y₂)`. -/
theorem projectionFormulaMapSnd_naturality_left (q : W ⟶ Y₂) {A A' : D B S hS Y₂} (a : A ⟶ A')
    (M : D B S hS W) :
    ((tensor Y₂).map a).app ((push q).obj M) ≫ projectionFormulaMapSnd q A' M =
      projectionFormulaMapSnd q A M ≫ (push q).map (((tensor W).map ((pull q).map a)).app M) := by
  have h := projectionFormulaMapSnd_naturality q a (𝟙 M)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- `projectionFormulaMapSnd` is natural in the object of `D(W)`. -/
theorem projectionFormulaMapSnd_naturality_right (q : W ⟶ Y₂) (A : D B S hS Y₂)
    {M M' : D B S hS W} (m : M ⟶ M') :
    ((tensor Y₂).obj A).map ((push q).map m) ≫ projectionFormulaMapSnd q A M' =
      projectionFormulaMapSnd q A M ≫
        (push q).map (((tensor W).obj ((pull q).obj A)).map m) := by
  have h := projectionFormulaMapSnd_naturality q (𝟙 A) m
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

/-- `RelativelyPerfect.pullSquareIso` is natural. -/
theorem pullSquareIso_hom_naturality {p : W ⟶ Y₁} {q : W ⟶ Y₂} {f₁ : Y₁ ⟶ Z} {f₂ : Y₂ ⟶ Z}
    (w : q ≫ f₂ = p ≫ f₁) {E E' : D B S hS Z} (e : E ⟶ E') :
    (pull q).map ((pull f₂).map e) ≫ (RelativelyPerfect.pullSquareIso w E').hom =
      (RelativelyPerfect.pullSquareIso w E).hom ≫ (pull p).map ((pull f₁).map e) := by
  have h : ∀ {g g' : W ⟶ Z} (h : g = g'), (pull g).map e ≫ eqToHom (by rw [h]) =
      eqToHom (by rw [h]) ≫ (pull g').map e := by
    rintro g _ rfl
    simp
  have h₁ := (BaseChange.pullComp B S hS q f₂).inv.naturality e
  have h₂ := (BaseChange.pullComp B S hS p f₁).hom.naturality e
  simp only [Functor.comp_map] at h₁ h₂
  simp only [RelativelyPerfect.pullSquareIso_eq, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Iso.app_hom, eqToIso.hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% (h w), h₂]

section Linear

variable (p : W ⟶ Y₁) (q : W ⟶ Y₂) (K : D B S hS W) {f₁ : Y₁ ⟶ Z} {f₂ : Y₂ ⟶ Z}
  (w : q ≫ f₂ = p ≫ f₁)

/-- `Lq^*Lf₂^*E ⊗^L (Lp^*P ⊗^L K) ≅ Lp^*(Lf₁^*E ⊗^L P) ⊗^L K` for a commutative square
`f₂ ∘ q = f₁ ∘ p`: associativity of `⊗^L` and compatibility of `Lp^*` with `⊗^L`
([Stacks, Tag 07A4]). -/
def pullTensorKernelIso (E : D B S hS Z) (P : D B S hS Y₁) :
    tensorObj ((pull q).obj ((pull f₂).obj E)) (tensorObj ((pull p).obj P) K) ≅
      tensorObj ((pull p).obj (tensorObj ((pull f₁).obj E) P)) K :=
  ((tensorAssoc ((pull p).obj P) K).app ((pull q).obj ((pull f₂).obj E))).symm ≪≫
    ((tensor W).flip.obj K).mapIso
      (((tensor W).flip.obj ((pull p).obj P)).mapIso (RelativelyPerfect.pullSquareIso w E) ≪≫
        ((smallEtaleDerivedPullbackTensorIso p).app ((pull f₁).obj E, P)).symm)

/-- `pullTensorKernelIso` is natural in `E`. -/
theorem pullTensorKernelIso_hom_naturality_left {E E' : D B S hS Z} (e : E ⟶ E')
    (P : D B S hS Y₁) :
    ((tensor W).map ((pull q).map ((pull f₂).map e))).app (tensorObj ((pull p).obj P) K) ≫
        (pullTensorKernelIso p q K w E' P).hom =
      (pullTensorKernelIso p q K w E P).hom ≫
        ((tensor W).map ((pull p).map (((tensor Y₁).map ((pull f₁).map e)).app P))).app K := by
  have h₃ : ((tensor W).map ((pull p).map ((pull f₁).map e))).app ((pull p).obj P) ≫
        (smallEtaleDerivedPullbackTensorIso p).inv.app ((pull f₁).obj E', P) =
      (smallEtaleDerivedPullbackTensorIso p).inv.app ((pull f₁).obj E, P) ≫
        (pull p).map (((tensor Y₁).map ((pull f₁).map e)).app P) :=
    (CommSq.vert_inv (g := (smallEtaleDerivedPullbackTensorIso p).app ((pull f₁).obj E, P))
      (h := (smallEtaleDerivedPullbackTensorIso p).app ((pull f₁).obj E', P))
      ⟨(Mates.pullTensorIso_naturality_left p ((pull f₁).map e) P).symm⟩).w
  refine Functor.comp_map_eq_of_squares ((tensor W).flip.obj K)
    ((tensorAssoc ((pull p).obj P) K).inv.naturality ((pull q).map ((pull f₂).map e))) ?_
  have h₂ := congrArg ((tensor W).flip.obj ((pull p).obj P)).map
    (pullSquareIso_hom_naturality w e)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₂]
  exact congrArg (_ ≫ ·) h₃

/-- `pullTensorKernelIso` is natural in `P`. -/
theorem pullTensorKernelIso_hom_naturality_right (E : D B S hS Z) {P P' : D B S hS Y₁}
    (x : P ⟶ P') :
    ((tensor W).obj ((pull q).obj ((pull f₂).obj E))).map
          (((tensor W).map ((pull p).map x)).app K) ≫ (pullTensorKernelIso p q K w E P').hom =
      (pullTensorKernelIso p q K w E P).hom ≫
        ((tensor W).map ((pull p).map (((tensor Y₁).obj ((pull f₁).obj E)).map x))).app K := by
  have h₃ : ((tensor W).obj ((pull p).obj ((pull f₁).obj E))).map ((pull p).map x) ≫
        (smallEtaleDerivedPullbackTensorIso p).inv.app ((pull f₁).obj E, P') =
      (smallEtaleDerivedPullbackTensorIso p).inv.app ((pull f₁).obj E, P) ≫
        (pull p).map (((tensor Y₁).obj ((pull f₁).obj E)).map x) :=
    (CommSq.vert_inv (g := (smallEtaleDerivedPullbackTensorIso p).app ((pull f₁).obj E, P))
      (h := (smallEtaleDerivedPullbackTensorIso p).app ((pull f₁).obj E, P'))
      ⟨(Mates.pullTensorIso_naturality_right p ((pull f₁).obj E) x).symm⟩).w
  refine Functor.comp_map_eq_of_squares ((tensor W).flip.obj K)
    (tensorAssoc_inv_naturality_middle ((pull p).map x) K _) ?_
  have h₂ := ((tensor W).map (RelativelyPerfect.pullSquareIso w E).hom).naturality ((pull p).map x)
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₃))

/-- **The base-linearity map** `Lf₂^*E ⊗^L Φ(P) ⟶ Φ(Lf₁^*E ⊗^L P)` of
`Φ = Rq_*(Lp^*(-) ⊗^L K)`: the projection formula map for `q` followed by `Rq_*` of
`pullTensorKernelIso`. -/
def spanTransformLinearMap (E : D B S hS Z) (P : D B S hS Y₁) :
    tensorObj ((pull f₂).obj E) ((spanTransform p q K).obj P) ⟶
      (spanTransform p q K).obj (tensorObj ((pull f₁).obj E) P) :=
  projectionFormulaMapSnd q ((pull f₂).obj E) (tensorObj ((pull p).obj P) K) ≫
    (push q).map (pullTensorKernelIso p q K w E P).hom

/-- `spanTransformLinearMap` is natural in `E`. -/
theorem spanTransformLinearMap_naturality_left {E E' : D B S hS Z} (e : E ⟶ E')
    (P : D B S hS Y₁) :
    ((tensor Y₂).map ((pull f₂).map e)).app ((spanTransform p q K).obj P) ≫
        spanTransformLinearMap p q K w E' P =
      spanTransformLinearMap p q K w E P ≫
        (spanTransform p q K).map (((tensor Y₁).map ((pull f₁).map e)).app P) :=
  Functor.comp_map_eq_of_squares (push q) (projectionFormulaMapSnd_naturality_left q _ _)
    (pullTensorKernelIso_hom_naturality_left p q K w e P)

/-- `spanTransformLinearMap` is natural in `P`. -/
theorem spanTransformLinearMap_naturality_right (E : D B S hS Z) {P P' : D B S hS Y₁}
    (x : P ⟶ P') :
    ((tensor Y₂).obj ((pull f₂).obj E)).map ((spanTransform p q K).map x) ≫
        spanTransformLinearMap p q K w E P' =
      spanTransformLinearMap p q K w E P ≫
        (spanTransform p q K).map (((tensor Y₁).obj ((pull f₁).obj E)).map x) :=
  Functor.comp_map_eq_of_squares (push q)
    (projectionFormulaMapSnd_naturality_right q _ (((tensor W).map ((pull p).map x)).app K))
    (pullTensorKernelIso_hom_naturality_right p q K w E x)

/-- **Base-linearity of integral transforms**: `Lf₂^*E ⊗^L Φ(P) ⟶ Φ(Lf₁^*E ⊗^L P)` is an
isomorphism for `q` quasi-compact and quasi-separated, `K ∈ D_qc(W)`, `E ∈ D_qc(Z)` and
`P ∈ D_qc(Y₁)` ([Stacks, Tag 08IN]). -/
theorem isIso_spanTransformLinearMap (hqc : IsQuasiCompact B S hS q.hom)
    (hqs : IsQuasiSeparated B S hS q.hom) (hK : Dqc W K) {E : D B S hS Z} (hE : Dqc Z E)
    {P : D B S hS Y₁} (hP : Dqc Y₁ P) : IsIso (spanTransformLinearMap p q K w E P) := by
  have : IsIso (projectionFormulaMapSnd q ((pull f₂).obj E) (tensorObj ((pull p).obj P) K)) :=
    isIso_smallEtaleProjectionFormulaMapSnd B S hS q hqc hqs _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f₂ E hE) _
      (qcohDerived_smallEtaleDerivedTensor W _ _
        (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS p P hP) hK)
  exact IsIso.comp_isIso' this
    (((push q).mapIso (pullTensorKernelIso p q K w E P)).isIso_hom)

end Linear

section TransformOver

variable (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z) (K : D B S hS (pullback f₁ f₂))

/-- The base-linearity map `Lf₂^*E ⊗^L Φ_K(P) ⟶ Φ_K(Lf₁^*E ⊗^L P)` of the integral transform with
kernel `K ∈ D(Y₁ ×_Z Y₂)`. -/
def transformOverLinearMap (E : D B S hS Z) (P : D B S hS Y₁) :
    tensorObj ((pull f₂).obj E) ((transformOver f₁ f₂ K).obj P) ⟶
      (transformOver f₁ f₂ K).obj (tensorObj ((pull f₁).obj E) P) :=
  spanTransformLinearMap (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) K pullback.condition.symm E P

/-- `transformOverLinearMap` is natural in `E`. -/
theorem transformOverLinearMap_naturality_left {E E' : D B S hS Z} (e : E ⟶ E')
    (P : D B S hS Y₁) :
    ((tensor Y₂).map ((pull f₂).map e)).app ((transformOver f₁ f₂ K).obj P) ≫
        transformOverLinearMap f₁ f₂ K E' P =
      transformOverLinearMap f₁ f₂ K E P ≫
        (transformOver f₁ f₂ K).map (((tensor Y₁).map ((pull f₁).map e)).app P) :=
  spanTransformLinearMap_naturality_left _ _ K pullback.condition.symm e P

/-- `transformOverLinearMap` is natural in `P`. -/
theorem transformOverLinearMap_naturality_right (E : D B S hS Z) {P P' : D B S hS Y₁}
    (x : P ⟶ P') :
    ((tensor Y₂).obj ((pull f₂).obj E)).map ((transformOver f₁ f₂ K).map x) ≫
        transformOverLinearMap f₁ f₂ K E P' =
      transformOverLinearMap f₁ f₂ K E P ≫
        (transformOver f₁ f₂ K).map (((tensor Y₁).obj ((pull f₁).obj E)).map x) :=
  spanTransformLinearMap_naturality_right _ _ K pullback.condition.symm E x

/-- `transformOverLinearMap` is an isomorphism for objects with quasi-coherent cohomology. -/
theorem isIso_transformOverLinearMap (hqc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hqs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom) (hK : Dqc _ K) {E : D B S hS Z}
    (hE : Dqc Z E) {P : D B S hS Y₁} (hP : Dqc Y₁ P) :
    IsIso (transformOverLinearMap f₁ f₂ K E P) :=
  isIso_spanTransformLinearMap _ _ K pullback.condition.symm hqc hqs hK hE hP

end TransformOver

end DCAG.IntegralTransform
