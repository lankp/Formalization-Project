/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBaseChangeComparisonBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramBaseChangeComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams

/-!
# The base change comparison for the pullback of a presented module

Let `g : X ⟶ Y` be a morphism of algebraic spaces, `M` an `𝒪_Y`-module, and `e` an affine étale
chart `e.U` of `X` above an affine étale chart `e.V` of `Y`.

## Main results

* `AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange`: the comparison
  `𝒪_X(e.U) ⊗ M(e.V) ⟶ (g^* M)(e.U)` is bijective if `M` is quasi-coherent and has a presentation
  that is right exact on the sections over `e.V`.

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

variable {X' Y' : AlgebraicSpaces B S hS} (g : X' ⟶ Y') {M : Modules.{u, u} B S hS Y'.1 Y'.2}
  (P : M.Presentation)

/-- The map of the generators of the presentation of `g^* M` is the pullback of that of `M`. -/
private theorem presentationModulePullback_generators_π :
    (modulePullbackFreeIso B S hS g P.generators.I).hom ≫
        (modulePullback B S hS g).map P.generators.π =
      (presentationModulePullback B S hS g P).generators.π :=
  have := preservesColimitsOfSize_modulePullback B S hS g
  (SheafOfModules.Presentation.map_π_eq P (modulePullback B S hS g)
    (modulePullbackUnitIso B S hS g).symm).symm

/-- The map of the relations of the presentation of `g^* M` is the pullback of that of `M`. -/
private theorem presentationModulePullback_relations_π_comp_ι :
    (modulePullbackFreeIso B S hS g P.relations.I).hom ≫
        (modulePullback B S hS g).map (P.relations.π ≫ kernel.ι P.generators.π) =
      ((presentationModulePullback B S hS g P).relations.π ≫
        kernel.ι (presentationModulePullback B S hS g P).generators.π) ≫
          (modulePullbackFreeIso B S hS g P.generators.I).hom := by
  have := preservesColimitsOfSize_modulePullback B S hS g
  have h₁ : (presentationModulePullback B S hS g P).relations.π ≫
        kernel.ι (presentationModulePullback B S hS g P).generators.π =
      P.mapRelations (modulePullback B S hS g) (modulePullbackUnitIso B S hS g).symm :=
    (congrArg (· ≫ kernel.ι (presentationModulePullback B S hS g P).generators.π)
      ((SheafOfModules.freeHomEquiv _).symm_apply_apply _)).trans (kernel.lift_ι _ _ _)
  have h₂ : P.mapRelations (modulePullback B S hS g) (modulePullbackUnitIso B S hS g).symm =
      (modulePullbackFreeIso B S hS g P.relations.I).hom ≫
        (modulePullback B S hS g).map P.relations.π ≫
        (modulePullback B S hS g).map (kernel.ι P.generators.π) ≫
        (modulePullbackFreeIso B S hS g P.generators.I).inv := rfl
  have h₃ : (modulePullbackFreeIso B S hS g P.relations.I).hom ≫
        (modulePullback B S hS g).map P.relations.π ≫
        (modulePullback B S hS g).map (kernel.ι P.generators.π) ≫
        (modulePullbackFreeIso B S hS g P.generators.I).inv =
      ((modulePullbackFreeIso B S hS g P.relations.I).hom ≫
        (modulePullback B S hS g).map (P.relations.π ≫ kernel.ι P.generators.π)) ≫
        (modulePullbackFreeIso B S hS g P.generators.I).inv := by
    simp only [Functor.map_comp, Category.assoc]
  exact ((Iso.eq_comp_inv _).1 (h₁.trans (h₂.trans h₃))).symm

/-- If `g^* M` is quasi-coherent, then the pullback of a presentation of `M` is right exact on the
sections over an affine chart. -/
private theorem surjective_and_exact_modulePullback_map_presentation
    (hq : ((modulePullback B S hS g).obj M).IsQuasicoherentOnSite) (U : SmallEtale B S hS X'.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X'.1 ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Surjective (((modulePullback B S hS g).map P.generators.π).val.app (op U)).hom ∧
      Function.Exact (((modulePullback B S hS g).map
          (P.relations.π ≫ kernel.ι P.generators.π)).val.app (op U)).hom
        (((modulePullback B S hS g).map P.generators.π).val.app (op U)).hom := by
  let P' := presentationModulePullback B S hS g P
  let e (I : Type u) := isoValAppLinearEquiv B S hS (modulePullbackFreeIso B S hS g I) U
  have h₁ : (((modulePullback B S hS g).map (P.relations.π ≫ kernel.ι P.generators.π)).val.app
      (op U)).hom ∘ₗ (e P.relations.I).toLinearMap = (e P.generators.I).toLinearMap ∘ₗ
        ((P'.relations.π ≫ kernel.ι P'.generators.π).val.app (op U)).hom :=
    LinearMap.ext fun y ↦ congrArg (fun m ↦ m.val.app (op U) y)
      (presentationModulePullback_relations_π_comp_ι B S hS g P)
  have h₂ : (((modulePullback B S hS g).map P.generators.π).val.app (op U)).hom ∘ₗ
      (e P.generators.I).toLinearMap = (P'.generators.π.val.app (op U)).hom :=
    LinearMap.ext fun y ↦ congrArg (fun m ↦ m.val.app (op U) y)
      (presentationModulePullback_generators_π B S hS g P)
  refine ⟨fun y ↦ ?_, (Function.Exact.iff_of_ladder_linearEquiv (e₃ := LinearEquiv.refl _ _)
    h₁ h₂).2 (exact_app_of_presentation B S hS X'.1 X'.2 hq P' U hU)⟩
  obtain ⟨x, hx⟩ := surjective_generators_app_of_isAffine B S hS X'.1 X'.2 hq P' U hU y
  exact ⟨e _ x, (LinearMap.congr_fun h₂ x).trans hx⟩

/-- Let `M` be a quasi-coherent module with a presentation that is right exact on the sections over
`e.V`. Then the comparison `𝒪_X(e.U) ⊗ M(e.V) ⟶ (g^* M)(e.U)` is bijective for affine charts `e.U`
and `e.V`. -/
theorem bijective_modulePullbackChartBaseChange
    (M : Modules.{u, u} B S hS Y'.1 Y'.2) (hM : M.IsQuasicoherentOnSite) (P : M.Presentation)
    (e : ChartDiagram B S hS X'.1 Y'.1 g.hom)
    (hU : IsAffine ((SmallEtale.toOver B S hS X'.1 ⋙ BigFppfOver.toScheme B S hS).obj e.U))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y'.1 ⋙ BigFppfOver.toScheme B S hS).obj e.V))
    (hgen : Function.Surjective (P.generators.π.val.app (op e.V)))
    (hex : Function.Exact ((P.relations.π ≫ kernel.ι P.generators.π).val.app (op e.V))
      (P.generators.π.val.app (op e.V))) :
    letI := chartDiagramAlgebra B S hS g e
    Function.Bijective (modulePullbackChartBaseChange B S hS g M e) := by
  let _ := chartDiagramAlgebra B S hS g e
  obtain ⟨hπ, hρ⟩ := surjective_and_exact_modulePullback_map_presentation B S hS g P
    (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS g M hM) e.U hU
  have hfree (I : Type u) := bijective_modulePullbackChartBaseChange_free B S hS g I e hU hV
  exact bijective_baseChange_of_rightExact
    (φU := ((P.relations.π ≫ kernel.ι P.generators.π).val.app (op e.V)).hom)
    (πU := (P.generators.π.val.app (op e.V)).hom) hgen hex hπ hρ
    (modulePullbackChartBaseChange_map B S hS g (P.relations.π ≫ kernel.ι P.generators.π) e)
    (modulePullbackChartBaseChange_map B S hS g P.generators.π e)
    (hfree _).surjective (hfree _)

end AlgebraicGeometry.Space
