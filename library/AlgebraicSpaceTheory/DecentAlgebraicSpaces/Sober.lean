/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/Sober.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Points
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocusDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# The points of a decent algebraic space form a sober space

Let `X` be a decent algebraic space over a scheme. The topological space `|X|` is sober: every
irreducible closed subset has a unique generic point.

## Main results

* `AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace`: `|X|` is a Kolmogorov space
* `AlgebraicGeometry.Space.quasiSober_points_of_isDecentSpace`: every irreducible closed subset of
  `|X|` has a generic point
* `AlgebraicGeometry.Space.isSoberSpace_points_of_isDecentSpace`: `|X|` is sober

## References

* [Stacks Project, Tag 004X](https://stacks.math.columbia.edu/tag/004X)
* [Stacks Project, Tag 03K3](https://stacks.math.columbia.edu/tag/03K3)
* [Stacks Project, Tag 03K6](https://stacks.math.columbia.edu/tag/03K6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-- The closure `T` of a quasi-sober subspace `R` has a generic point if it is irreducible. -/
private theorem exists_isGenericPoint_of_closure_eq {α : Type*} [TopologicalSpace α] (R : Set α)
    [QuasiSober R]
    {T : Set α} (hT : IsIrreducible T) (hRT : closure R = T) : ∃ x, IsGenericPoint x T := by
  have : IrreducibleSpace R :=
    Subtype.irreducibleSpace (isIrreducible_iff_closure.1 (hRT ▸ hT))
  have h := (genericPoint_spec R).image continuous_subtype_val
  rw [Set.image_univ, Subtype.range_coe, hRT] at h
  exact ⟨_, h⟩

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The points of a decent algebraic space over a scheme form a Kolmogorov space. -/
@[stacks 03K3]
theorem t0Space_points_of_isDecentSpace (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) : T0Space (points B S hS X) :=
  t0Space_points_of_hasFiniteChartFibers B S hS hX
    (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec)

/-- Every irreducible closed subset of the space of points of a decent algebraic space has a generic
point. -/
theorem quasiSober_points_of_isDecentSpace (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) : QuasiSober (points B S hS X) := by
  refine ⟨fun {T} hTirr hTcl ↦ ?_⟩
  let Z := reducedClosedSubspace B S hS X hX T hTcl
  obtain ⟨hZ, hι⟩ : IsClosedSubspace B S hS Z :=
    isClosedSubspace_reducedClosedSubspace B S hS X hX T hTcl
  have hιT : Set.range (pointsMap B S hS Z.toFunctor Z.ι) = T :=
    range_pointsMap_ι_reducedClosedSubspace B S hS X hX T hTcl
  have hιimm := isImmersion_of_isClosedImmersion B S hS hι
  have hιcl : Topology.IsClosedEmbedding (pointsMap B S hS Z.toFunctor Z.ι) :=
    ⟨isEmbedding_pointsMap_of_isImmersion B S hS hX _ hιimm, hιT.symm ▸ hTcl⟩
  obtain ⟨G, hG, hGrep, hGdense⟩ :=
    exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace B S hS hZ
      (isDecentSpace_of_relativelyRepresentable B S hS hZ _ hι.rep hdec)
  have : QuasiSober (points B S hS G.toFunctor) :=
    ((pointsHomeomorphOfIso B S hS G.toFunctor.reprW).symm.trans
      (schemePointsHomeomorph B S hS G.toFunctor.reprX)).isOpenEmbedding.quasiSober
  have hemb := isEmbedding_pointsMap_of_isImmersion B S hS hX (G.ι ≫ Z.ι)
    (isImmersion_comp B S hS G.ι _ (isImmersion_of_isOpenImmersion B S hS hG.2) hιimm)
  have : QuasiSober (Set.range (pointsMap B S hS G.toFunctor (G.ι ≫ Z.ι))) :=
    hemb.toHomeomorph.symm.isOpenEmbedding.quasiSober
  refine exists_isGenericPoint_of_closure_eq (Set.range (pointsMap B S hS G.toFunctor (G.ι ≫ Z.ι)))
    hTirr ?_
  rw [pointsMap_comp, Set.range_comp, hιcl.closure_image_eq, hGdense.closure_eq, Set.image_univ,
    hιT]

/-- The points of a decent algebraic space over a scheme form a sober space. -/
@[stacks 03K6]
theorem isSoberSpace_points_of_isDecentSpace (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) : IsSoberSpace (points B S hS X) :=
  isSoberSpace_iff_t0Space_and_quasiSober.mpr
    ⟨t0Space_points_of_isDecentSpace B S hS hX hdec,
      quasiSober_points_of_isDecentSpace B S hS hX hdec⟩

end AlgebraicGeometry.Space

end
