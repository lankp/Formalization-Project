/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/ImmersionLocalRepresentatives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Cover.Sigma
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Descent.LocalOnSourceTopologies.AffineCriteria
public import SchemeTheory.Descent.OpenSubsetFpqc
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.MoreOnFlatness.Flattening.SubterminalFunctors
public import SchemeTheory.MoreOnMorphisms.Descent.SeparatedQuasiFiniteSchemeDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Subfunctors of the base on a covering

Lemmas on schemes over a base `S` whose structure morphism is a monomorphism, and on sheaves
with at most one section over each object [Stacks, Tag 02W5].  They serve to glue immersions that
represent a property on the members of a covering.

## Main results

* `DCAG.Flatness.nonempty_iff_forall_of_subsingleton_sheaf`: a sheaf with at most one section over
  each object has a section over `T` if and only if it has one over each member of a covering of
  `T`.
* `DCAG.Flatness.overBaseChangeProjection_covering`: the base changes of a covering of `S` to a
  scheme over `S` cover it.

## References

* [Stacks Project, Tag 02W5](https://stacks.math.columbia.edu/tag/02W5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness

/-- If the structure morphism of a scheme `W'` over `U'` is a monomorphism, then so is that of `W'`
as a scheme over `S`, as a morphism to `U'` over `S`. -/
theorem mono_structureMap {S U' : Scheme.{u}} (q' : U' ⟶ S) (W' : Over U')
    [Mono W'.hom] : Mono (AlgebraicGeometry.structureMap q' W') :=
  (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono W'.hom))

/-- A sheaf with at most one section over each object has a section over `T` if and only if it has
one over each member of a covering of `T`. -/
theorem nonempty_iff_forall_of_subsingleton_sheaf {C : Type*} [Category C]
    {J : GrothendieckTopology C} (F : Cᵒᵖ ⥤ Type*) (hF : Presieve.IsSheaf J F)
    (hsub : ∀ T, Subsingleton (F.obj (op T))) {T : C} {I' : Type*} (U' : I' → C)
    (f' : ∀ i, U' i ⟶ T) (hf : Sieve.ofArrows U' f' ∈ J T) :
    Nonempty (F.obj (op T)) ↔ ∀ i, Nonempty (F.obj (op (U' i))) := by
  classical
  refine ⟨fun ⟨s⟩ i ↦ ⟨F.map (f' i).op s⟩, fun hs ↦ ?_⟩
  have hc : Presieve.Arrows.Compatible F f' fun i ↦ Classical.choice (hs i) :=
    fun i j V' a b _ ↦ @Subsingleton.elim _ (hsub V') _ _
  have hsheaf := (Presieve.isSheafFor_iff_generate (Presieve.ofArrows U' f')).mpr (hF _ hf)
  obtain ⟨s, _, _⟩ := (Presieve.isSheafFor_arrows_iff (π := f') (P := F)).mp hsheaf _ hc
  exact ⟨s⟩

/-- The projection to `T` of its base change to `U'`, as a morphism over `S`. -/
noncomputable abbrev overBaseChangeProjection {S U' : Scheme.{u}} (q' : U' ⟶ S)
    (T : Over S) : (Over.map q').obj ((Over.pullback q').obj T) ⟶ T :=
  Over.homMk (pullback.fst T.hom q') pullback.condition

/-- The base changes of a covering of `S` to a scheme `T` over `S` cover `T`. -/
theorem overBaseChangeProjection_covering {S : Scheme.{u}} {I' : Type u}
    {U' : I' → Scheme.{u}} (q' : ∀ i, U' i ⟶ S)
    (hq : Presieve.ofArrows U' q' ∈ Scheme.fpqcPrecoverage S) (T : Over S) :
    Sieve.ofArrows (fun i ↦ (Over.map (q' i)).obj ((Over.pullback (q' i)).obj T))
      (fun i ↦ overBaseChangeProjection (q' i) T) ∈ (Scheme.fpqcTopology.over S) T := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck
    (({ I₀ := I', X := U', f := q', mem₀ := hq } :
      Scheme.fpqcPrecoverage.ZeroHypercover S).pullback₁ T.hom).mem₀

end DCAG.Flatness
