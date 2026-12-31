/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CurveFamilyRelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent

/-!
# Étale local conditions at a point of a representable algebraic space

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChartAtPoint_yoneda_map_iff`: a condition on germs that
  is étale local on source and target holds for a morphism of schemes, as a morphism of algebraic
  spaces, at a point if and only if it holds for the germ of the morphism of schemes there.

## References

* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The étale chart of a morphism of schemes given by the morphism itself, with a representative of
the point `x`. -/
private noncomputable def etaleChartAtClassPointOfId {U V : BigFppfOver B S hS} (g : U ⟶ V)
    (x : points B S hS (yoneda.obj U)) :
    EtaleChartAtPoint B S hS (yoneda.map g) x where
  U := U
  V := V
  a := yoneda.map (𝟙 U)
  b := yoneda.map (𝟙 V)
  h := g
  a_etale := presheaf_yoneda_map_id_etale B S hS U
  b_etale := presheaf_yoneda_map_id_etale B S hS V
  comm := by simp
  representative := schemePointRepresentative B S hS U (pointsToScheme B S hS U x)
  point := IsLocalRing.closedPoint _
  maps_to := by
    rw [CategoryTheory.Functor.map_id, pointsMap_id]
    refine Quot.inductionOn x ?_
    intro p
    exact schemePointRepresentative_class B S hS U p

/-- The scheme point of this chart is the one that corresponds to `x`. -/
private theorem etaleChartAtClassPointOfId_sourcePoint {U V : BigFppfOver B S hS} (g : U ⟶ V)
    (x : points B S hS (yoneda.obj U)) :
    (etaleChartAtClassPointOfId B S hS g x).sourcePoint B S hS = pointsToScheme B S hS U x :=
  schemePointRepresentative_point B S hS U (pointsToScheme B S hS U x)

/-- **Étale local conditions at a point of a scheme.**  Let `Q` be a property of morphisms of germs
of schemes that is étale local on the source and on the target, and `g` a morphism of schemes.
Then `Q` holds for `g`, as a morphism of algebraic spaces, at the point `x` if and only if it holds
for the germ of `g` at the corresponding point of the scheme. -/
theorem holdsOnEveryEtaleChartAtPoint_yoneda_map_iff
    (Q : ∀ {X Y : GermOfScheme.{u}}, MorphismOfGerms X Y → Prop)
    (hQ : MorphismOfGerms.IsEtaleLocalOnSourceAndTarget Q)
    {U V : BigFppfOver B S hS} (g : U ⟶ V) (x : points B S hS (yoneda.obj U)) :
    HoldsOnEveryEtaleChartAtPoint B S hS Q (yoneda.map g) x ↔
      Q (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map g)
        (pointsToScheme B S hS U x)) := by
  constructor
  · intro h
    have hc := h (etaleChartAtClassPointOfId B S hS g x)
    rwa [etaleChartAtClassPointOfId_sourcePoint] at hc
  · intro h
    exact (holdsOnEveryEtaleChartAtPoint_iff_some B S hS Q hQ
      (isAlgebraicSpace_yoneda B S hS U) (isAlgebraicSpace_yoneda B S hS V)
      (yoneda.map g) x).2
      ⟨etaleChartAtClassPointOfId B S hS g x, by rwa [etaleChartAtClassPointOfId_sourcePoint]⟩

end AlgebraicGeometry.Space
