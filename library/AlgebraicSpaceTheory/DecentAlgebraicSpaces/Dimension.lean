/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import Preliminaries.Topology.Dimension.OpenGeneralizingMap

/-!
# The dimension of a decent algebraic space

The dimension of an algebraic space is defined by its étale charts.  For a decent algebraic space
`X` it is the Krull dimension of `|X|`, at each point and globally.

## Main results

* `AlgebraicGeometry.Space.generalizingMap_pointsMap_of_hasFiniteChartFibers`: generizations lift
  along an étale chart (Stacks 03K2).
* `AlgebraicGeometry.Space.topologicalKrullDimAt_points_eq_dimensionAtPoint_of_isDecentSpace`: the
  equality at a point (Stacks 0A4J, part (1)).
* `AlgebraicGeometry.Space.topologicalKrullDim_points_eq_dimension_of_isDecentSpace`: the global
  equality (Stacks 0A4J, part (2)).

## References

* [Stacks Project, Tag 03K2](https://stacks.math.columbia.edu/tag/03K2)
* [Stacks Project, Tag 03K5](https://stacks.math.columbia.edu/tag/03K5)
* [Stacks Project, Tag 03K6](https://stacks.math.columbia.edu/tag/03K6)
* [Stacks Project, Tag 0A4J](https://stacks.math.columbia.edu/tag/0A4J)
* [Stacks Project, Tag 0AC9](https://stacks.math.columbia.edu/tag/0AC9)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `X` be an algebraic space whose points have finite fibers in the étale charts by affine
schemes.  Then generizations lift along every étale chart by a scheme (Stacks 03K2). -/
theorem generalizingMap_pointsMap_of_hasFiniteChartFibers
    (hfib : HasFiniteChartFibersAtEveryPoint B S hS X) (U : BigFppfOver B S hS)
    (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ) :
    GeneralizingMap (pointsMap B S hS (yoneda.obj U) φ) := by
  intro u y huy
  obtain ⟨u', hu'u, hu'⟩ := exists_specializes_pointsMap_eq_of_isEtale B S hS huy
    (fun V hV ψ hψ ↦ hfib y V hV ψ hψ) U φ hφ u rfl
  exact ⟨u', hu'u, hu'⟩

/-- **Stacks 0A4J**, part (1).  At every point of a decent algebraic space `X` the Krull dimension
of `|X|` is the dimension of `X`. -/
@[stacks 0A4J "part (1)", stacks 0AC9 "conditions (1) and (4) for decent spaces",
  stacks 0DRF "last assertion"]
theorem topologicalKrullDimAt_points_eq_dimensionAtPoint_of_isDecentSpace
    (hX : IsAlgebraicSpace B S hS X) (hdec : IsDecentSpace B S hS X) (x : points B S hS X) :
    topologicalKrullDimAt (points B S hS X) x = dimensionAtPoint B S hS X hX x := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X hX x
  set f := pointsMap B S hS (yoneda.obj U) a with hfdef
  have : T0Space (points B S hS X) := t0Space_points_of_isDecentSpace B S hS hX hdec
  have : QuasiSober (points B S hS X) := quasiSober_points_of_isDecentSpace B S hS hX hdec
  have : QuasiSober (points B S hS (yoneda.obj U)) :=
    (schemePointsHomeomorph B S hS U).isOpenEmbedding.quasiSober
  have hfcont : Continuous f := continuous_pointsMap B S hS a
  have hfopen : IsOpenMap f := isOpenMap_pointsMap_of_presheafEtale B S hS a ha
  have hfnc : ∀ ⦃q r : points B S hS (yoneda.obj U)⦄, q ⤳ r → f q = f r → q = r := by
    intro q r hqr heq
    exact (eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers B S hS hX
      (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec) U a ha r q heq.symm
      hqr).symm
  have hflift : GeneralizingMap f := generalizingMap_pointsMap_of_hasFiniteChartFibers B S hS
    (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec) U a ha
  have hchart := dimensionAtPoint_eq_of_etale_chart B S hS X hX x U a ha p hp
  calc topologicalKrullDimAt (points B S hS X) x
      = topologicalKrullDimAt (points B S hS X) (f (p.class B S hS (yoneda.obj U))) := by
        rw [hp]
    _ = topologicalKrullDimAt (points B S hS (yoneda.obj U))
          (p.class B S hS (yoneda.obj U)) :=
        (Topology.topologicalKrullDimAt_eq_of_isOpenMap_of_generalizingMap f hfcont hfopen
          hflift hfnc (p.class B S hS (yoneda.obj U))).symm
    _ = topologicalKrullDimAt ((BigFppfOver.toScheme B S hS).obj U) (schemePoint B S hS U p) :=
        topologicalKrullDimAt_eq_of_homeomorph (schemePointsHomeomorph B S hS U) _
    _ = dimensionAtPoint B S hS X hX x := hchart.symm

/-- **Stacks 0A4J**, part (2).  The Krull dimension of `|X|` is the dimension of `X`, for a decent
algebraic space `X`. -/
@[stacks 0A4J "part (2)"]
theorem topologicalKrullDim_points_eq_dimension_of_isDecentSpace
    (hX : IsAlgebraicSpace B S hS X) (hdec : IsDecentSpace B S hS X) :
    topologicalKrullDim (points B S hS X) = dimension B S hS X hX := by
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt, dimension]
  exact iSup_congr fun x ↦
    topologicalKrullDimAt_points_eq_dimensionAtPoint_of_isDecentSpace B S hS hX hdec x

end AlgebraicGeometry.Space

end
