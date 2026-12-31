/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CartesianChartDiagramsOfModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeComparisonBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent

/-!
# The sections of a pullback of quasi-coherent modules over affine charts

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `F` a quasi-coherent `𝒪_Y`-module. Over an
affine étale chart `U` of `X` above an affine étale chart `V` of `Y`, the sections of `f^* F` over
`U` are the base change of the sections of `F` over `V`.

## Main definitions

* `AlgebraicGeometry.Space.chartSpaceIdChartDiagram`: the diagram of identity charts of the
  algebraic spaces of two charts.
* `AlgebraicGeometry.Space.etaleModulePullbackChartSpaceBaseChangeIso`: restriction to charts
  commutes with pullback.

## Main results

* `AlgebraicGeometry.Space.isCartesianOnAffineChartDiagrams_of_isQuasicoherentOnSite`: the statement
  above.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `M` be a quasi-coherent module with a presentation that is right exact on the sections over
the affine chart `e.V`. Then the sections of `g^* M` over the affine chart `e.U` are the base change
of the sections of `M` over `e.V`. -/
theorem nonempty_linearEquiv_modulePullbackChartBaseChange
    {X' Y' : AlgebraicSpaces B S hS} (g : X' ⟶ Y') (M : Modules.{u, u} B S hS Y'.1 Y'.2)
    (hM : M.IsQuasicoherentOnSite) (P : M.Presentation)
    (e : ChartDiagram B S hS X'.1 Y'.1 g.hom)
    (hU : IsAffine ((SmallEtale.toOver B S hS X'.1 ⋙ BigFppfOver.toScheme B S hS).obj e.U))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y'.1 ⋙ BigFppfOver.toScheme B S hS).obj e.V))
    (hgen : Function.Surjective (P.generators.π.val.app (op e.V)))
    (hex : Function.Exact ((P.relations.π ≫ kernel.ι P.generators.π).val.app (op e.V))
      (P.generators.π.val.app (op e.V))) :
    letI := chartDiagramAlgebra B S hS g e
    Nonempty (TensorProduct (chartRing B S hS Y'.1 Y'.2 e.V) (chartRing B S hS X'.1 X'.2 e.U)
        (M.val.obj (op e.V)) ≃ₗ[chartRing B S hS X'.1 X'.2 e.U]
      (((modulePullback B S hS g).obj M).val.obj (op e.U))) :=
  let _ := chartDiagramAlgebra B S hS g e
  ⟨LinearEquiv.ofBijective (modulePullbackChartBaseChange B S hS g M e)
    (bijective_modulePullbackChartBaseChange B S hS g M hM P e hU hV hgen hex)⟩

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The diagram of the identity charts of the algebraic spaces of two charts `d.U` and `d.V`, with
the vertical morphism of `d`. -/
def chartSpaceIdChartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    ChartDiagram B S hS (chartSpace B S hS X d.U).1 (chartSpace B S hS Y d.V).1
      (chartSpaceMapOver B S hS d.g).hom where
  U := idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj d.U)
  V := idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj d.V)
  g := d.g
  comm := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The restriction of `F` to the chart `d.V`, pulled back to the chart `d.U`, is the restriction of
`f^* F` to `d.U`. -/
noncomputable def etaleModulePullbackChartSpaceBaseChangeIso
    (F : Modules.{u, u} B S hS Y.1 Y.2) (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    (modulePullback B S hS (chartSpaceMapOver B S hS d.g)).obj
        ((etaleModulePullback B S hS (chartToSpace B S hS Y d.V)
          (isEtale_chartToSpace B S hS Y d.V)).obj F) ≅
      (etaleModulePullback B S hS (chartToSpace B S hS X d.U)
        (isEtale_chartToSpace B S hS X d.U)).obj ((modulePullback B S hS f).obj F) :=
  (modulePullback B S hS (chartSpaceMapOver B S hS d.g)).mapIso
      ((modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS Y d.V)
        (isEtale_chartToSpace B S hS Y d.V)).app F).symm ≪≫
    (chartModuleRestrictionBaseChangeIso B S hS f d.g d.comm.symm).app F ≪≫
      (modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X d.U)
        (isEtale_chartToSpace B S hS X d.U)).app ((modulePullback B S hS f).obj F)

/-- For a quasi-coherent module `F` on `Y` and every diagram of affine étale charts over `f`, the
sections of `f^* F` over the chart of `X` are the base change of the sections of `F` over the chart
of `Y`. -/
theorem isCartesianOnAffineChartDiagrams_of_isQuasicoherentOnSite
    (F : Modules.{u, u} B S hS Y.1 Y.2) (hF : F.IsQuasicoherentOnSite) :
    IsCartesianOnAffineChartDiagrams B S hS f F := by
  intro d hU hV
  obtain ⟨P, hgen, hrel, hex⟩ :=
    exists_presentation_rightExact_app_idEtaleChart B S hS Y F hF d.V hV
  refine (nonempty_linearEquiv_modulePullbackChartBaseChange B S hS
    (chartSpaceMapOver B S hS d.g)
    ((etaleModulePullback B S hS (chartToSpace B S hS Y d.V)
      (isEtale_chartToSpace B S hS Y d.V)).obj F)
    (isQuasicoherentOnSite_etaleModulePullback B S hS (chartToSpace B S hS Y d.V)
      (isEtale_chartToSpace B S hS Y d.V) F hF)
    P (chartSpaceIdChartDiagram B S hS f d) hU hV hgen hex).elim (fun c ↦ ?_)
  have c' := c.trans (isoValAppLinearEquiv B S hS
    (etaleModulePullbackChartSpaceBaseChangeIso B S hS f F d)
    (chartSpaceIdChartDiagram B S hS f d).U)
  exact ⟨c'⟩

end AlgebraicGeometry.Space
