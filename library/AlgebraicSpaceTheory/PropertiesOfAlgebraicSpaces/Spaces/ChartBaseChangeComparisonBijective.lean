/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBaseChangeComparisonBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfModulePullback

/-!
# The canonical base-change comparison of a pullback of modules is bijective

Let `g : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site `B`, let
`M` be an `𝒪_Y`-module and let `e` be a commuting square of affine étale scheme charts over `g`
— a chart `e.U` of `X` above a chart `e.V` of `Y`.  There is a canonical `𝒪_X(e.U)`-linear
comparison

`𝒪_X(e.U) ⊗_{𝒪_Y(e.V)} M(e.V) ⟶ (g^*M)(e.U)`,

`AlgebraicGeometry.Space.modulePullbackChartBaseChange`, extending the chart component of the
unit of the Stacks 03D7 adjunction.  This file shows it is **bijective** whenever `M` is
quasi-coherent and carries a global presentation which is right exact on the sections over
`e.V`.

`AlgebraicGeometry.Space.nonempty_linearEquiv_modulePullbackChartBaseChange` already produces, in
exactly this situation, *some* linear equivalence between the two sides, and
`AlgebraicGeometry.Space.isCartesianOnAffineChartDiagrams_of_isQuasicoherentOnSite` removes the
presentation hypothesis from that statement.  Neither says anything about the canonical map, and
an abstract equivalence is useless to a consumer that has to transport a *morphism*: a map
`u : M ⟶ M'` is carried to `g^*u` by the comparison only because the comparison is natural
(`AlgebraicGeometry.Space.modulePullbackChartBaseChange_map`), and naturality is a statement
about the canonical map alone.  That is why this file exists.

## Main results

* `AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange`: **the canonical comparison
  is bijective** at a presented quasi-coherent module over a diagram of affine charts.

## Implementation notes

The proof is the proof of
`AlgebraicGeometry.Space.nonempty_linearEquiv_modulePullbackChartBaseChange` with its last step
changed: instead of `AlgebraicGeometry.Space.nonempty_linearEquiv_baseChange_of_rightExact`,
which *builds* a comparison at the right-hand terms of the two right exact sequences by
descending along a surjection, it ends in
`AlgebraicGeometry.Space.bijective_baseChange_of_rightExact`, which takes a comparison as given
and needs one further square — that the comparison at the generators, followed by the generating
map upstairs, is the generating map downstairs followed by the comparison at `M`.  That square is
again naturality of the comparison in the module, applied to `P.generators.π`, together with
`SheafOfModules.Presentation.map_π_eq`: the generating map of the transported presentation
`AlgebraicGeometry.Space.presentationModulePullback` is the inverse image of the generating map,
read through `AlgebraicGeometry.Space.modulePullbackFreeIso`.

The second result is stated as an `Iff` on the map on sections rather than on the map of modules,
because that is the form the chart-wise criterion
`AlgebraicGeometry.Space.Modules.eq_zero_of_forall_app_isAffine_eq_zero` consumes.  Its forward
direction uses injectivity of the comparison at the *target* module and its backward direction
surjectivity of the comparison at the *source* module, so both halves of bijectivity are needed
and the hypotheses are carried for both modules.

**What is not assembled here.**  The two main results together give the presentation-free
statement a consumer wants — over a diagram of affine charts, and for `F`, `G` merely
quasi-coherent on `Y`, the base change of `u : F ⟶ G` vanishes on the sections over `d.U`
exactly when the extension of scalars of `u(d.V)` does — by applying
`modulePullback_map_val_app_eq_zero_iff` to the morphism of chart spaces (where the presentations
exist, `AlgebraicGeometry.Space.exists_presentation_rightExact_app_idEtaleChart`) and moving the
conclusion back with `val_app_eq_zero_iff_chartSpace`.  Every identification that step needs is
definitional, and each is cheap in isolation: the sections over the identity chart of a chart
space are the sections over the chart, the ring of the identity chart is the ring of the chart,
and `chartDiagramAlgebra` of the chart-space diagram is `chartDiagramAlgebra` of the given one.
What does not go through is the single unification that asks for all of them at once inside
`LinearMap.lTensor`, whose module instances on the tensor product each depend on the algebra:
it exhausts the heartbeat budget, and raising the budget is not permitted here.  So the
assembly is left to a consumer that can take the two statements in the chart-space spelling.

Everything is at `Modules.{u, u}`, the module universe of the structure rings, as the pullback of
Stacks 03LU and its comparison are.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The canonical base-change comparison is bijective at a presented quasi-coherent module
over a diagram of affine charts.**

The two right exact sequences are the sections of `P` over `e.V` and the sections over `e.U` of
its transport `AlgebraicGeometry.Space.presentationModulePullback` along the pullback of modules,
which has the same index types and is right exact there because `e.U` is affine and the pullback
of `M` is quasi-coherent.  The comparisons at the two free modules are bijective by
`AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_free`, and the two squares are
naturality of the comparison in the module applied to the presenting map and to the generating
map. -/
theorem bijective_modulePullbackChartBaseChange
    {X' Y' : AlgebraicSpaces B S hS} (g : X' ⟶ Y') (M : Modules.{u, u} B S hS Y'.1 Y'.2)
    (hM : M.IsQuasicoherentOnSite) (P : M.Presentation)
    (e : ChartDiagram B S hS X'.1 Y'.1 g.hom)
    (hU : IsAffine ((SmallEtale.toOver B S hS X'.1 ⋙ BigFppfOver.toScheme B S hS).obj e.U))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y'.1 ⋙ BigFppfOver.toScheme B S hS).obj e.V))
    (hgen : Function.Surjective (P.generators.π.val.app (op e.V)))
    (hex : Function.Exact ((P.relations.π ≫ kernel.ι P.generators.π).val.app (op e.V))
      (P.generators.π.val.app (op e.V))) :
    letI := chartDiagramAlgebra B S hS g e
    Function.Bijective (modulePullbackChartBaseChange B S hS g M e) := by
  have hpc := preservesColimitsOfSize_modulePullback B S hS g
  let _ := chartDiagramAlgebra B S hS g e
  have hq : ((modulePullback B S hS g).obj M).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS g M hM
  -- the presenting map of the transported presentation, read through the two free comparisons
  have h1 : (presentationModulePullback B S hS g P).relations.π ≫
        kernel.ι (presentationModulePullback B S hS g P).generators.π =
      P.mapRelations (modulePullback B S hS g) (modulePullbackUnitIso B S hS g).symm :=
    Eq.trans (congrArg (fun m ↦ m ≫
        kernel.ι (presentationModulePullback B S hS g P).generators.π)
      ((SheafOfModules.freeHomEquiv _).symm_apply_apply _)) (kernel.lift_ι _ _ _)
  have h2 : P.mapRelations (modulePullback B S hS g) (modulePullbackUnitIso B S hS g).symm =
      (modulePullbackFreeIso B S hS g P.relations.I).hom ≫
        (modulePullback B S hS g).map (P.relations.π ≫ kernel.ι P.generators.π) ≫
        (modulePullbackFreeIso B S hS g P.generators.I).inv := by
    rw [Functor.map_comp]
    rfl
  have hν : ∀ (I : Type u) w, (modulePullbackFreeIso B S hS g I).hom.val.app (op e.U)
      ((modulePullbackFreeIso B S hS g I).inv.val.app (op e.U) w) = w := fun I w ↦
    congrArg (fun m : (modulePullback B S hS g).obj (free I) ⟶
        (modulePullback B S hS g).obj (free I) ↦ m.val.app (op e.U) w)
      (modulePullbackFreeIso B S hS g I).inv_hom_id
  have hφV : ∀ y, ((presentationModulePullback B S hS g P).relations.π ≫
        kernel.ι (presentationModulePullback B S hS g P).generators.π).val.app (op e.U) y =
      (modulePullbackFreeIso B S hS g P.generators.I).inv.val.app (op e.U)
        (((modulePullback B S hS g).map
            (P.relations.π ≫ kernel.ι P.generators.π)).val.app (op e.U)
          ((modulePullbackFreeIso B S hS g P.relations.I).hom.val.app (op e.U) y)) := fun y ↦
    congrArg (fun m ↦ m.val.app (op e.U) y) (h1.trans h2)
  -- the generating map of the transported presentation, read through the free comparison
  have hπI : ∀ w, (presentationModulePullback B S hS g P).generators.π.val.app (op e.U) w =
      ((modulePullback B S hS g).map P.generators.π).val.app (op e.U)
        ((modulePullbackFreeIso B S hS g P.generators.I).hom.val.app (op e.U) w) := fun w ↦
    congrArg (fun m ↦ m.val.app (op e.U) w)
      (SheafOfModules.Presentation.map_π_eq P (modulePullback B S hS g)
        (modulePullbackUnitIso B S hS g).symm)
  -- the two right exact sequences
  have hπU : Function.Surjective (P.generators.π.val.app (op e.V)).hom := hgen
  have hexU : Function.Exact
      ((P.relations.π ≫ kernel.ι P.generators.π).val.app (op e.V)).hom
      (P.generators.π.val.app (op e.V)).hom := hex
  have hπV : Function.Surjective
      ((presentationModulePullback B S hS g P).generators.π.val.app (op e.U)).hom :=
    surjective_generators_app_of_isAffine B S hS X'.1 X'.2 hq
      (presentationModulePullback B S hS g P) e.U hU
  have hexV : Function.Exact
      (((presentationModulePullback B S hS g P).relations.π ≫
        kernel.ι (presentationModulePullback B S hS g P).generators.π).val.app (op e.U)).hom
      ((presentationModulePullback B S hS g P).generators.π.val.app (op e.U)).hom :=
    exact_app_of_presentation B S hS X'.1 X'.2 hq
      (presentationModulePullback B S hS g P) e.U hU
  -- the two comparison maps at the free modules
  have hcG : ∀ I : Type u, Function.Bijective
      ((((modulePullbackFreeIso B S hS g I).inv.val.app (op e.U)).hom) ∘ₗ
        modulePullbackChartBaseChange B S hS g (free I) e) := fun I ↦
    (SheafOfModules.bijective_iso_hom_val_app
        (modulePullbackFreeIso B S hS g I).symm (op e.U)).comp
      (bijective_modulePullbackChartBaseChange_free B S hS g I e hU hV)
  -- the square at the presenting map
  have hsq : ∀ z, (((presentationModulePullback B S hS g P).relations.π ≫
          kernel.ι (presentationModulePullback B S hS g P).generators.π).val.app (op e.U)).hom
        ((((modulePullbackFreeIso B S hS g P.relations.I).inv.val.app (op e.U)).hom ∘ₗ
          modulePullbackChartBaseChange B S hS g (free P.relations.I) e) z) =
      (((modulePullbackFreeIso B S hS g P.generators.I).inv.val.app (op e.U)).hom ∘ₗ
          modulePullbackChartBaseChange B S hS g (free P.generators.I) e)
        (LinearMap.lTensor (chartRing B S hS X'.1 X'.2 e.U)
          ((P.relations.π ≫ kernel.ι P.generators.π).val.app (op e.V)).hom z) := by
    intro z
    refine Eq.trans (hφV _) ?_
    refine congrArg
      (fun w ↦ (modulePullbackFreeIso B S hS g P.generators.I).inv.val.app (op e.U) w) ?_
    refine Eq.trans (congrArg (fun w ↦ ((modulePullback B S hS g).map
      (P.relations.π ≫ kernel.ι P.generators.π)).val.app (op e.U) w) (hν _ _)) ?_
    exact modulePullbackChartBaseChange_map B S hS g
      (P.relations.π ≫ kernel.ι P.generators.π) e z
  -- the square at the generating map
  have hsq' : ∀ z, (((presentationModulePullback B S hS g P).generators.π.val.app
          (op e.U)).hom)
        ((((modulePullbackFreeIso B S hS g P.generators.I).inv.val.app (op e.U)).hom ∘ₗ
          modulePullbackChartBaseChange B S hS g (free P.generators.I) e) z) =
      modulePullbackChartBaseChange B S hS g M e
        (LinearMap.lTensor (chartRing B S hS X'.1 X'.2 e.U)
          (P.generators.π.val.app (op e.V)).hom z) := by
    intro z
    refine Eq.trans (hπI _) ?_
    refine Eq.trans (congrArg
      (fun w ↦ ((modulePullback B S hS g).map P.generators.π).val.app (op e.U) w) (hν _ _)) ?_
    exact modulePullbackChartBaseChange_map B S hS g P.generators.π e z
  exact bijective_baseChange_of_rightExact hπU hexU hπV hexV hsq hsq' (hcG _).surjective (hcG _)

end AlgebraicGeometry.Space

end
