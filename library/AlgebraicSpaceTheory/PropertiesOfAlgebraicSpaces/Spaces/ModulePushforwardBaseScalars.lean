/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardBaseScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import SchemeTheory.TopologiesOnSchemes.BaseIdealMultiple

/-!
# The direct image of modules and multiplication by functions of the base

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a base, `F` an `𝒪_X`-module and `a` a
function on the base. The direct image maps multiplication by `a` on `F` to multiplication by `a` on
`f_* F`.

## Main results

* `AlgebraicGeometry.Space.moduleChartProjection_smul`: the projections from the sections of `f_* F`
  to the sections of `F` over charts are semilinear.
* `AlgebraicGeometry.Space.modulePushforward_map_globalSmul_pullbackToGlobalFunctions`: the
  statement for functions on an object of the site.
* `AlgebraicGeometry.Space.modulePushforward_map_globalSmul_baseRingHom`: the statement for
  algebraic spaces over `Spec A`.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

section General

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Let `V` be an étale chart of `Y`. The projection from the sections of `f_* F` over `V` to the
sections of `F` over a chart of `X` above `X ×_Y V` is semilinear for the pullback of functions. -/
theorem moduleChartProjection_smul (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj.obj (op V))
    (x : ((modulePushforward B S hS f).obj F).val.obj (op V)) :
    (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) (r • x) =
      (show (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj
            j.right from chartPullbackRingHom B S hS f V j r) •
        (show F.val.obj j.right from
          (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) x) := by
  have hP : PreservesFiniteProducts (smallEtaleDirectImage B S hS f ⋙
      sectionsFunctor.{u} (SmallEtale.topology B S hS Y.1) (op V)) := inferInstance
  have hQ : PreservesFiniteProducts
      (sectionsFunctor.{u} (SmallEtale.topology B S hS X.1) j.right) := inferInstance
  have hR : (SmallEtale.topology B S hS X.1).HasSheafCompose
      (forget RingCat.{u}) := inferInstance
  have hA : (SmallEtale.topology B S hS X.1).HasSheafCompose
      (forget AddCommGrpCat.{u}) := inferInstance
  refine Eq.trans (@moduleSMulObj_naturality _ _ _ hR hA
    (structureRingSheaf B S hS X) F _ hP _ hQ (moduleChartProjection B S hS f V j)
    (show ((smallEtaleDirectImage B S hS f ⋙
        sectionsFunctor.{u} (SmallEtale.topology B S hS Y.1) (op V)).obj
      (structureSetSheaf B S hS X)) from
      ((structureSharp B S hS f).hom.app (op V)).hom r) x) ?_
  rw [moduleChartProjection_app_structureSharp]
  exact sectionsFunctor_map_moduleSMulHom (structureRingSheaf B S hS X) F j.right
    (chartPullback B S hS f V j r)
    ((moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) x)

/-- The projections from the sections of `f_* F` to the sections of `F` over charts are natural in
`F`. -/
theorem moduleChartProjection_modulePushforward_map (f : X ⟶ Y)
    {F F' : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ F') (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (x : ((modulePushforward B S hS f).obj F).val.obj (op V)) :
    (moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F')
        (((modulePushforward B S hS f).map φ).val.app (op V) x) =
      φ.val.app j.right ((moduleChartProjection B S hS f V j).app (moduleSetSheaf B S hS X F) x) :=
  Functor.natTrans_app_map_apply (moduleChartProjection B S hS f V j)
    ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).map φ) x

/-- For `f : X ⟶ Y`, `h : Y ⟶ T` and a function `x` on `T`, the pullback of `h^* x` to a chart of
`X` is `(f ≫ h)^* x`. -/
theorem chartPullback_pullbackToGlobalFunctions (f : X ⟶ Y) {T : BigFppfOver B S hS}
    (h : Y ⟶ schemeSpace T) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (x : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    chartPullback B S hS f V j ((pullbackToGlobalFunctions B S hS Y T h x).1 (op V)) =
      (pullbackToGlobalFunctions B S hS X T (f ≫ h) x).1 j.right := by
  have hcomm := (chartDiagramOfIndex B S hS f V j).comm
  have hg : chartBaseChangeMap B S hS f V j ≫ yoneda.preimage (V.1.hom ≫ h.hom) =
      yoneda.preimage (j.right.unop.1.hom ≫ (f ≫ h).hom) := by
    refine yoneda.map_injective ?_
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    have hc : j.right.unop.1.hom ≫ f.hom =
        yoneda.map (chartBaseChangeMap B S hS f V j) ≫ V.1.hom := hcomm
    exact ((congrArg (· ≫ h.hom) hc).trans (Category.assoc _ _ _)).symm
  change (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (chartBaseChangeMap B S hS f V j)).op)
      ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        (yoneda.preimage (V.1.hom ≫ h.hom))).op) x) =
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      (yoneda.preimage (j.right.unop.1.hom ≫ (f ≫ h).hom))).op) x
  rw [← hg, Functor.map_comp, op_comp, Functor.map_comp]
  exact (CommRingCat.comp_apply _ _ _).symm

/-- The direct image maps multiplication by a function `s` on `X` to multiplication by a function
`t` on `Y` if `t` pulls back to `s` on charts. -/
private theorem modulePushforward_map_globalSmul_of_chartPullback (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2)
    (s : DCAG.Cohomology.SiteModules.GlobalSectionRing
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
    (t : DCAG.Cohomology.SiteModules.GlobalSectionRing
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
    (h : ∀ (V : SmallEtale B S hS Y.1)
      (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op),
      chartPullback B S hS f V j (t.1 (op V)) = s.1 j.right) :
    (modulePushforward B S hS f).map (DCAG.Cohomology.SiteModules.globalSmul _ s F) =
      DCAG.Cohomology.SiteModules.globalSmul _ t ((modulePushforward B S hS f).obj F) := by
  ext V y
  refine moduleChartProjection_ext B S hS f V.unop (moduleSetSheaf B S hS X F) (fun j ↦ ?_)
  refine (moduleChartProjection_modulePushforward_map B S hS f _ V.unop j y).trans ?_
  refine Eq.trans ?_ (moduleChartProjection_smul B S hS f F V.unop j _ y).symm
  exact congrArg (fun r ↦ HSMul.hSMul
    (α := (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj j.right)
    (β := F.val.obj j.right) (γ := F.val.obj j.right) r
    ((moduleChartProjection B S hS f V.unop j).app (moduleSetSheaf B S hS X F) y))
    (h V.unop j).symm

/-- For `f : X ⟶ Y`, `h : Y ⟶ T` and a function `x` on `T`, the direct image maps multiplication by
`(f ≫ h)^* x` on `F` to multiplication by `h^* x` on `f_* F`. -/
theorem modulePushforward_map_globalSmul_pullbackToGlobalFunctions (f : X ⟶ Y)
    {T : BigFppfOver B S hS} (h : Y ⟶ schemeSpace T) (F : Modules.{u, u} B S hS X.1 X.2)
    (x : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    (modulePushforward B S hS f).map
        (DCAG.Cohomology.SiteModules.globalSmul
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
          (pullbackToGlobalFunctions B S hS X T (f ≫ h) x) F) =
      DCAG.Cohomology.SiteModules.globalSmul
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
        (pullbackToGlobalFunctions B S hS Y T h x) ((modulePushforward B S hS f).obj F) :=
  modulePushforward_map_globalSmul_of_chartPullback B S hS f F _ _
    (fun V j ↦ chartPullback_pullbackToGlobalFunctions B S hS f h V j x)

end General

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u}) (hA : B.Contains (Spec (.of A)))
    {X Y : AlgebraicSpaces B (Spec (.of A)) hA}

/-- For algebraic spaces over `Spec A`, the pullback of the function `a ∈ A` from a chart of `Y` to
a chart of `X` is `a`. -/
theorem chartPullback_baseRingHom (f : X ⟶ Y) (V : SmallEtale B (Spec (.of A)) hA Y.1)
    (j : StructuredArrow (op (chartBaseChange B (Spec (.of A)) hA f V))
      (comparisonFunctor B (Spec (.of A)) hA X).op) (a : A) :
    chartPullback B (Spec (.of A)) hA f V j ((baseRingHom A B hA Y.1 Y.2 a).1 (op V)) =
      (baseRingHom A B hA X.1 X.2 a).1 j.right := by
  have hw := Over.w (chartBaseChangeMap B (Spec (.of A)) hA f V j)
  change (Scheme.Γ.map (B.inclusion.map (chartBaseChangeMap B (Spec (.of A)) hA f V j).left).op)
      (((Scheme.ΓSpecIso (.of A)).inv ≫
        Scheme.Γ.map ((B.inclusion.map
          ((SmallEtale.toOver B (Spec (.of A)) hA Y.1).obj V).hom).op)).hom a) =
    ((Scheme.ΓSpecIso (.of A)).inv ≫ Scheme.Γ.map ((B.inclusion.map
      ((SmallEtale.toOver B (Spec (.of A)) hA X.1).obj j.right.unop).hom).op)).hom a
  rw [← hw, Functor.map_comp, op_comp, Functor.map_comp]
  exact congr($(Category.assoc (Scheme.ΓSpecIso (.of A)).inv _ _).hom a)

/-- For a morphism `f : X ⟶ Y` of algebraic spaces over `Spec A`, the direct image maps
multiplication by `a ∈ A` on `F` to multiplication by `a` on `f_* F`. -/
theorem modulePushforward_map_globalSmul_baseRingHom (f : X ⟶ Y)
    (F : Modules.{u, u} B (Spec (.of A)) hA X.1 X.2) (a : A) :
    (modulePushforward B (Spec (.of A)) hA f).map
        (DCAG.Cohomology.SiteModules.globalSmul
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B (Spec (.of A)) hA X.1 X.2).O))
          (baseRingHom A B hA X.1 X.2 a) F) =
      DCAG.Cohomology.SiteModules.globalSmul
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B (Spec (.of A)) hA Y.1 Y.2).O))
        (baseRingHom A B hA Y.1 Y.2 a) ((modulePushforward B (Spec (.of A)) hA f).obj F) :=
  modulePushforward_map_globalSmul_of_chartPullback B (Spec (.of A)) hA f F _ _
    (fun V j ↦ chartPullback_baseRingHom A B hA f V j a)

end AlgebraicGeometry.Space
