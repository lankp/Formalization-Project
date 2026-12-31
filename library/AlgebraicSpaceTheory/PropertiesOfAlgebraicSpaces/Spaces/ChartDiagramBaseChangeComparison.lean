/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartDiagramBaseChangeComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic

/-!
# The base change comparison for the pullback of modules over a chart diagram

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `M` an `𝒪_Y`-module, and `d` a chart `d.U` of `X`
above a chart `d.V` of `Y`.

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackChartSectionLinear`: the unit `M(d.V) ⟶ (f^* M)(d.U)` as a
  linear map.
* `AlgebraicGeometry.Space.modulePullbackChartBaseChange`: the comparison
  `𝒪_X(d.U) ⊗ M(d.V) ⟶ (f^* M)(d.U)`.
* `AlgebraicGeometry.Space.modulePullbackFreeIso`: the pullback of a free module is free.

## Main results

* `AlgebraicGeometry.Space.modulePullbackChartBaseChange_map`: the comparison is natural in `M`.
* `AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_free`: over affine charts the
  comparison is bijective for a free module.

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS Y.1 Y.2)

/-- The unit `M ⟶ f_* f^* M` as a morphism of modules along `f`: the transpose of the identity of
`f^* M`. -/
noncomputable def modulePullbackChartFMap :
    ModuleFMap B S hS f ((modulePullback B S hS f).obj M) M :=
  modulePullbackHomFMap B S hS f M ((modulePullback B S hS f).obj M) (𝟙 _)

/-- The values of `modulePullbackChartFMap` are the sections `modulePullbackChartSection`. -/
theorem modulePullbackChartFMap_app (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (s : M.val.obj (op d.V)) :
    (modulePullbackChartFMap B S hS f M).app d s =
      modulePullbackChartSection B S hS f M d s :=
  (modulePullbackHomFMap_app B S hS f M ((modulePullback B S hS f).obj M) (𝟙 _) d s).trans
    (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS f M d s)

/-- The map `M(d.V) ⟶ (f^* M)(d.U)` is additive. -/
theorem modulePullbackChartSection_add (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (s t : M.val.obj (op d.V)) :
    modulePullbackChartSection B S hS f M d (s + t) =
      modulePullbackChartSection B S hS f M d s +
        modulePullbackChartSection B S hS f M d t := by
  rw [← modulePullbackChartFMap_app, ← modulePullbackChartFMap_app,
    ← modulePullbackChartFMap_app]
  exact (modulePullbackChartFMap B S hS f M).map_add d s t

/-- The map `M(d.V) ⟶ (f^* M)(d.U)` is semilinear over `𝒪_Y(d.V) ⟶ 𝒪_X(d.U)`. -/
theorem modulePullbackChartSection_smul (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (r : chartRing B S hS Y.1 Y.2 d.V) (s : M.val.obj (op d.V)) :
    modulePullbackChartSection B S hS f M d (r • s) =
      chartDiagramRestrict B S hS f d r • modulePullbackChartSection B S hS f M d s := by
  rw [← modulePullbackChartFMap_app, ← modulePullbackChartFMap_app]
  exact (modulePullbackChartFMap B S hS f M).map_smul d r s

/-- The `𝒪_Y(d.V)`-module structure on `(f^* M)(d.U)` by restriction of scalars. It is not an
instance, since it depends on the chart diagram. -/
@[instance_reducible]
noncomputable def modulePullbackChartSectionModule
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    Module (chartRing B S hS Y.1 Y.2 d.V)
      (((modulePullback B S hS f).obj M).val.obj (op d.U)) :=
  Module.compHom _ (chartDiagramRestrict B S hS f d)

/-- The two scalar actions on `(f^* M)(d.U)` are compatible. -/
theorem modulePullbackChart_isScalarTower (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    letI := chartDiagramAlgebra B S hS f d
    letI := modulePullbackChartSectionModule B S hS f M d
    IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 d.U)
      (((modulePullback B S hS f).obj M).val.obj (op d.U)) :=
  let _ := chartDiagramAlgebra B S hS f d
  let _ := modulePullbackChartSectionModule B S hS f M d
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)

/-- The map `M(d.V) ⟶ (f^* M)(d.U)` as an `𝒪_Y(d.V)`-linear map. -/
noncomputable def modulePullbackChartSectionLinear (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    letI := modulePullbackChartSectionModule B S hS f M d
    M.val.obj (op d.V) →ₗ[chartRing B S hS Y.1 Y.2 d.V]
      ((modulePullback B S hS f).obj M).val.obj (op d.U) :=
  letI := modulePullbackChartSectionModule B S hS f M d
  { toFun := modulePullbackChartSection B S hS f M d
    map_add' := modulePullbackChartSection_add B S hS f M d
    map_smul' := modulePullbackChartSection_smul B S hS f M d }

/-- The comparison `𝒪_X(d.U) ⊗ M(d.V) ⟶ (f^* M)(d.U)`: the `𝒪_X(d.U)`-linear extension of the map
`M(d.V) ⟶ (f^* M)(d.U)`. -/
noncomputable def modulePullbackChartBaseChange (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    letI := chartDiagramAlgebra B S hS f d
    TensorProduct (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 d.U)
        (M.val.obj (op d.V)) →ₗ[chartRing B S hS X.1 X.2 d.U]
      ((modulePullback B S hS f).obj M).val.obj (op d.U) :=
  letI := chartDiagramAlgebra B S hS f d
  letI := modulePullbackChartSectionModule B S hS f M d
  haveI := modulePullbackChart_isScalarTower B S hS f M d
  (modulePullbackChartSectionLinear B S hS f M d).liftBaseChange
    (chartRing B S hS X.1 X.2 d.U)

/-- The comparison carries `a ⊗ s` to `a` times the image of `s`. -/
theorem modulePullbackChartBaseChange_tmul (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (a : chartRing B S hS X.1 X.2 d.U) (s : M.val.obj (op d.V)) :
    letI := chartDiagramAlgebra B S hS f d
    modulePullbackChartBaseChange B S hS f M d
        (TensorProduct.tmul (chartRing B S hS Y.1 Y.2 d.V) a s) =
      a • modulePullbackChartSection B S hS f M d s := rfl

variable {M} {M' : Modules.{u, u} B S hS Y.1 Y.2}

/-- The comparison is natural in the module. -/
theorem modulePullbackChartBaseChange_map (a : M ⟶ M')
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    letI := chartDiagramAlgebra B S hS f d
    ∀ z : TensorProduct (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 d.U)
        (M.val.obj (op d.V)),
      ((modulePullback B S hS f).map a).val.app (op d.U)
          (modulePullbackChartBaseChange B S hS f M d z) =
        modulePullbackChartBaseChange B S hS f M' d
          (LinearMap.lTensor (chartRing B S hS X.1 X.2 d.U) (a.val.app (op d.V)).hom z) := by
  let := chartDiagramAlgebra B S hS f d
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b s =>
    rw [LinearMap.lTensor_tmul, modulePullbackChartBaseChange_tmul,
      modulePullbackChartBaseChange_tmul,
      (((modulePullback B S hS f).map a).val.app (op d.U)).hom.map_smul]
    exact congrArg (fun y ↦ b • y) (modulePullbackChartSection_map B S hS f M a d s)
  | add z w hz hw => simp only [map_add, hz, hw]

variable (M)

/-- The component of an isomorphism of modules at a chart, as a linear equivalence of sections. -/
noncomputable def isoValAppLinearEquiv {Z : AlgebraicSpaces B S hS}
    {N N' : Modules.{u, u} B S hS Z.1 Z.2} (e : N ≅ N') (W : SmallEtale B S hS Z.1) :
    N.val.obj (op W) ≃ₗ[chartRing B S hS Z.1 Z.2 W] N'.val.obj (op W) :=
  LinearEquiv.ofBijective (e.hom.val.app (op W)).hom
    (SheafOfModules.bijective_iso_hom_val_app e (op W))

/-- For the structure sheaf, the map `𝒪_Y(d.V) ⟶ (f^* 𝒪_Y)(d.U)` is the restriction of functions
followed by the isomorphism `𝒪_X ≅ f^* 𝒪_Y`. -/
theorem modulePullbackChartSection_unit (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (x : chartRing B S hS Y.1 Y.2 d.V) :
    modulePullbackChartSection B S hS f
        (unit ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))) d x =
      chartDiagramRestrict B S hS f d x •
        (modulePullbackUnitIso B S hS f).inv.val.app (op d.U)
          (1 : chartRing B S hS X.1 X.2 d.U) := by
  refine Eq.trans ?_ (congrArg (fun y ↦ chartDiagramRestrict B S hS f d x • y)
    (modulePullbackUnitIso_inv_val_app_one B S hS f d).symm)
  exact Eq.trans
    (congrArg (modulePullbackChartSection B S hS f
      (unit ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O))) d) (mul_one x).symm)
    (modulePullbackChartSection_smul B S hS f
      (unit ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) d x
      (1 : chartRing B S hS Y.1 Y.2 d.V))

/-- The pullback of a free module is a free module on the same index set. -/
noncomputable def modulePullbackFreeIso (I : Type u) :
    (free (R := (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)) I) ≅
      (modulePullback B S hS f).obj (SheafOfModules.free I) :=
  haveI := preservesColimitsOfSize_modulePullback B S hS f
  SheafOfModules.mapFreeIso (modulePullback B S hS f) I (modulePullbackUnitIso B S hS f).symm

/-- The isomorphism `modulePullbackFreeIso` carries the `i`-th inclusion of the structure sheaf to
the pullback of the `i`-th inclusion. -/
theorem modulePullbackFreeIso_hom_val_app_ιFree (I : Type u) (i : I)
    (W : ((smallEtaleRingedSite B S hS X.1 X.2).C)ᵒᵖ)
    (x : ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj W) :
    (modulePullbackFreeIso B S hS f I).hom.val.app W
        ((ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS X.1 X.2).O)) i).val.app W x) =
      ((modulePullback B S hS f).map (SheafOfModules.ιFree i)).val.app W
        ((modulePullbackUnitIso B S hS f).inv.val.app W x) :=
  haveI := preservesColimitsOfSize_modulePullback B S hS f
  congrArg (fun m : unit ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O)) ⟶
      (modulePullback B S hS f).obj (SheafOfModules.free I) ↦ m.val.app W x)
    (SheafOfModules.ιFree_mapFreeIso_hom (modulePullback B S hS f) I
      (modulePullbackUnitIso B S hS f).symm i)

/-- The value of `modulePullbackFreeIso` at a multiple of the `i`-th basis section. -/
private theorem modulePullbackFreeIso_hom_val_app_ιFree_eq_smul (I : Type u) (i : I)
    (W : SmallEtale B S hS X.1) (b : chartRing B S hS X.1 X.2 W) :
    (modulePullbackFreeIso B S hS f I).hom.val.app (op W)
        ((ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS X.1 X.2).O)) i).val.app (op W) b) =
      b • ((modulePullback B S hS f).map (SheafOfModules.ιFree i)).val.app (op W)
        ((modulePullbackUnitIso B S hS f).inv.val.app (op W)
          (1 : chartRing B S hS X.1 X.2 W)) := by
  refine (modulePullbackFreeIso_hom_val_app_ιFree B S hS f I i (op W) b).trans ?_
  refine Eq.trans (congrArg (fun y ↦ ((modulePullback B S hS f).map
    (SheafOfModules.ιFree i)).val.app (op W) y) ?_)
    ((((modulePullback B S hS f).map (SheafOfModules.ιFree i)).val.app (op W)).hom.map_smul b _)
  exact (congrArg (fun y ↦ (modulePullbackUnitIso B S hS f).inv.val.app (op W) y)
    (mul_one b).symm).trans
      (((modulePullbackUnitIso B S hS f).inv.val.app (op W)).hom.map_smul b
        (1 : chartRing B S hS X.1 X.2 W))

/-- For a free module, the comparison carries `a ⊗ x eᵢ` to `a x eᵢ`, where `eᵢ` is the `i`-th basis
section. -/
theorem modulePullbackChartBaseChange_ιFree (I : Type u)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) (i : I)
    (a : chartRing B S hS X.1 X.2 d.U) (x : chartRing B S hS Y.1 Y.2 d.V) :
    letI := chartDiagramAlgebra B S hS f d
    modulePullbackChartBaseChange B S hS f
        (free (R := (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O)) I) d
        (TensorProduct.tmul (chartRing B S hS Y.1 Y.2 d.V) a
          ((ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS Y.1 Y.2).O)) i).val.app (op d.V) x)) =
      (modulePullbackFreeIso B S hS f I).hom.val.app (op d.U)
        ((ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS X.1 X.2).O)) i).val.app (op d.U)
          (a * chartDiagramRestrict B S hS f d x)) := by
  let := chartDiagramAlgebra B S hS f d
  rw [modulePullbackChartBaseChange_tmul,
    ← modulePullbackChartSection_map B S hS f
      (unit ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
      (ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)) i) d x,
    modulePullbackChartSection_unit,
    (((modulePullback B S hS f).map
      (ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)) i)).val.app
        (op d.U)).hom.map_smul]
  exact (smul_smul a (chartDiagramRestrict B S hS f d x) _).trans
    (modulePullbackFreeIso_hom_val_app_ιFree_eq_smul B S hS f I i d.U _).symm

/-- Over an affine chart the sections of a free module are the finitely supported families of
functions. -/
private theorem exists_linearEquiv_free_sections (Z : AlgebraicSpaces B S hS) (I : Type u)
    (W : SmallEtale B S hS Z.1)
    (hW : IsAffine ((SmallEtale.toOver B S hS Z.1 ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    ∃ e : (I →₀ chartRing B S hS Z.1 Z.2 W) ≃ₗ[chartRing B S hS Z.1 Z.2 W]
        ((free (R := (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Z.1 Z.2).O)) I).val.obj (op W)),
      ∀ (i : I) (x : chartRing B S hS Z.1 Z.2 W),
        e (Finsupp.single i x) =
          (ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Z.1 Z.2).O)) i).val.app (op W) x :=
  ⟨LinearEquiv.ofBijective
      (DCAG.Sites.freeSectionsMap (R := (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Z.1 Z.2).O)) I (op W)).hom
      (bijective_freeSectionsMap_of_isAffine B S hS Z.1 Z.2 I W hW),
    fun i x ↦ DCAG.Sites.freeSectionsMap_single (R := (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Z.1 Z.2).O)) I (op W) i x⟩

/-- Under identifications of the sections of free modules with finitely supported families, the
comparison is the isomorphism `𝒪_X(d.U) ⊗ 𝒪_Y(d.V)^(I) ≃ 𝒪_X(d.U)^(I)`. -/
private theorem modulePullbackChartBaseChange_free_lTensor (I : Type u) [DecidableEq I]
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (eV : (I →₀ chartRing B S hS Y.1 Y.2 d.V) ≃ₗ[chartRing B S hS Y.1 Y.2 d.V]
      ((free (R := (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Y.1 Y.2).O)) I).val.obj (op d.V)))
    (heV : ∀ i x, eV (Finsupp.single i x) = (ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)) i).val.app (op d.V) x)
    (eU : (I →₀ chartRing B S hS X.1 X.2 d.U) ≃ₗ[chartRing B S hS X.1 X.2 d.U]
      ((free (R := (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O)) I).val.obj (op d.U)))
    (heU : ∀ i x, eU (Finsupp.single i x) = (ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O)) i).val.app (op d.U) x) :
    letI := chartDiagramAlgebra B S hS f d
    ∀ z : TensorProduct (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 d.U)
        (I →₀ chartRing B S hS Y.1 Y.2 d.V),
      modulePullbackChartBaseChange B S hS f
          (free (R := (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O)) I) d
          (LinearEquiv.lTensor (chartRing B S hS X.1 X.2 d.U) eV z) =
        (modulePullbackFreeIso B S hS f I).hom.val.app (op d.U)
          (eU (TensorProduct.finsuppScalarRight (chartRing B S hS Y.1 Y.2 d.V)
            (chartRing B S hS X.1 X.2 d.U) (chartRing B S hS X.1 X.2 d.U) I z)) := by
  let := chartDiagramAlgebra B S hS f d
  intro z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul b w =>
    rw [LinearEquiv.lTensor_tmul]
    induction w using Finsupp.induction_linear with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | single i x =>
      rw [heV, modulePullbackChartBaseChange_ιFree, TensorProduct.finsuppScalarRight_apply_tmul,
        Finsupp.sum_single_index (by rw [zero_smul, Finsupp.single_zero]), heU, Algebra.smul_def,
        chartDiagramAlgebra_algebraMap, mul_comm b (chartDiagramRestrict B S hS f d x)]

/-- Over a diagram of affine étale charts the comparison is bijective for a free module. -/
theorem bijective_modulePullbackChartBaseChange_free (I : Type u)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V)) :
    letI := chartDiagramAlgebra B S hS f d
    Function.Bijective (modulePullbackChartBaseChange B S hS f
      (free (R := (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O)) I) d) := by
  classical
  let := chartDiagramAlgebra B S hS f d
  obtain ⟨eV, heV⟩ := exists_linearEquiv_free_sections B S hS Y I d.V hV
  obtain ⟨eU, heU⟩ := exists_linearEquiv_free_sections B S hS X I d.U hU
  refine (Function.Bijective.of_comp_iff _
    (LinearEquiv.lTensor (chartRing B S hS X.1 X.2 d.U) eV).bijective).1 ?_
  rw [show _ ∘ _ = _ from
    funext (modulePullbackChartBaseChange_free_lTensor B S hS f I d eV heV eU heU)]
  exact (SheafOfModules.bijective_iso_hom_val_app (modulePullbackFreeIso B S hS f I)
    (op d.U)).comp (eU.bijective.comp
      (TensorProduct.finsuppScalarRight (chartRing B S hS Y.1 Y.2 d.V)
        (chartRing B S hS X.1 X.2 d.U) (chartRing B S hS X.1 X.2 d.U) I).bijective)

end AlgebraicGeometry.Space
