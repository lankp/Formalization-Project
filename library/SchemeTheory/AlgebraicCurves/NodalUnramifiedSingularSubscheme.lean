/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/NodalUnramifiedSingularSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.AlgebraicCurves.NodeStalkCharacterization
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt
public import Mathlib.RingTheory.Smooth.Locus
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.StandardSmooth
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberDimension
public import SchemeTheory.Varieties.Defs.Dimension.Formula
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Mathlib.RingTheory.Etale.Kaehler
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import SchemeTheory.MorphismsOfSchemes.Syntomic.LocalCompleteIntersection
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The unramified singular subscheme of a local complete intersection curve

Let `k` be a field and let `X` be a locally algebraic `k`-scheme, equidimensional of dimension
one.  Suppose that `X` is a local complete intersection over `k` and that the closed subscheme
`Z ⊆ X` cut out by the first Fitting ideal of `Ω_{X/k}` is unramified over `k`.  Then at every
closed point `x` of `X` either the structure morphism is smooth, or all three numerical
conditions of Tag 0C4D hold at `x`: the residue field extension at `x` is separable, the local
ring `𝒪_{X,x}` is one-dimensional of depth one, and the first Fitting ideal of `Ω_{X/k}`
generates the maximal ideal of `𝒪_{X,x}`.

Those two hypotheses are condition (2) of Tag 0C4E and the three conditions are condition (5)
of Tag 0C4D, so this is the implication (2) ⟹ (1) of Tag 0C4E up to the one step that turns
condition (5) of Tag 0C4D into the node condition.  That step is not proved *in this file*, but
it is available in the library — `DCAG.Curves.isNode_tfae_of_isClosed` carries a bare
`@[stacks 0C4D]` over an arbitrary field; see the implementation notes.

## Main results

* `DCAG.Curves.relativeDimension_one_of_equidimensional` — over a field, an equidimensional
  scheme of dimension one is a morphism of relative dimension one.

## Implementation notes

The closed subscheme cut out by the first Fitting ideal of `Ω_{X/k}` is
`AlgebraicGeometry.relativeSingularIdeal`, whose subscheme inclusion is
`Scheme.IdealSheafData.subschemeι`, and condition (2) of Tag 0C4E is the conjunction of
`AlgebraicGeometry.IsLocalCompleteIntersectionOverField` for the structure morphism with
unramifiedness of that inclusion followed by the structure morphism.  These are the two halves
of `AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne` of Tag 0C5A, up to the fibre
dimension, which the equidimensionality hypothesis supplies.

Three of the four pieces are read off results in the library.  The point lies in `Z` exactly when
the structure morphism is not smooth there, by Tag 0C3K; the local ring is one-dimensional because
at a closed point of a locally algebraic scheme the dimension of the local ring is the local
dimension of the scheme (Tag 0A21), which equidimensionality makes constant; and the depth is
the dimension because a local complete intersection over a field has complete-intersection
local rings (Tag 01UG) and those are Cohen-Macaulay (Tag 00SB).

The Fitting-ideal condition is the one assertion about `Z` itself.  A scheme unramified over a
field is reduced and discrete, so its local rings are fields; the stalk map of the subscheme
inclusion is surjective with kernel the stalk of the ideal sheaf, so a surjection onto a field
from `𝒪_{X,x}` has kernel the maximal ideal, and that kernel is the stalk of the first Fitting
ideal.  Separability is the residue field half of Tag 02G8 for `Z ⟶ Spec k`, carried to `X`
along the residue field map of the subscheme inclusion, which is an isomorphism because that
inclusion is surjective on stalks.

Separability is stated over `(Spec k).residueField (f x)` rather than over `k`.  That field is
`k`, through the canonical map `k ⟶ Γ(Spec k, ⊤) ⟶ 𝒪_{Spec k, f x} ⟶ κ(f x)`; the spelling is
the one of Tag 02G8 as it is stated in
`AlgebraicGeometry.isSeparable_residueField_of_unramified`, and no identification of that field
with `k` is made here.

What this file leaves to another is the implication (5) ⟹ (1) of Tag 0C4D, and **it is
available**: `DCAG.Curves.isNode_tfae_of_isClosed`
(`StacksFrontier/AlgebraicGeometry/Curves/NodeFittingIdealClosedPoint.lean`) carries a bare
`@[stacks 0C4D]`, i.e. the whole six-clause equivalence at a closed point of a one-dimensional
scheme locally of finite type over an **arbitrary** field, and the separability supplied in the
second disjunct of the theorem below is exactly what lets its cycle
`1 → 2 → 3 → 4 → 5 → 6 → 1` be run; `(... ).out 5 1` is then the step that turns condition (5)
into the node condition.  The two are composed in
`DCAG.NodalEtaleLocalStructure.isNode_asFiber_of_mem_relativeSingular`
(`StacksFrontier/AlgebraicGeometry/Curves/NodalEtaleLocalStructureAssembly.lean`), on which Tag
0CBY's existence statement rests.  Alternatives, if the closed-point hypothesis is inconvenient:
`DCAG.Curves.isNode_of_isNodalAlgebra_stalk`
(`StacksFrontier/AlgebraicGeometry/Curves/NodeNodalAlgebraAscent.lean`,
`@[stacks 0C4D "clause (2) implies clause (1), over an arbitrary base field"]`) and
`DCAG.Curves.isNode_iff_isNodalAlgebra_stalk`
(`StacksFrontier/AlgebraicGeometry/Curves/NodeResidueFieldSeparable.lean`).

This paragraph previously said the implication "is not available" over an arbitrary base field,
pointing at the unproved `h₁₄`/`h₄₅` of `DCAG.Curves.isNode_tfae_of_residual_equivalences`.
That was true of *that* route only.  As written it suggested that Tag 0CBY was blocked on
unproved mathematics when it was assembly of existing results.  What remains genuinely unproved is
the converse (1) ⟹ (2) of Tag 0C4E, which nothing here claims.

## References

* [Stacks Project, Tag 0C4E](https://stacks.math.columbia.edu/tag/0C4E)
* [Stacks Project, Tag 0C4D](https://stacks.math.columbia.edu/tag/0C4D)
* [Stacks Project, Tag 0C3K](https://stacks.math.columbia.edu/tag/0C3K)
* [Stacks Project, Tag 01UG](https://stacks.math.columbia.edu/tag/01UG)
* [Stacks Project, Tag 00SB](https://stacks.math.columbia.edu/tag/00SB)
* [Stacks Project, Tag 02G8](https://stacks.math.columbia.edu/tag/02G8)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry IsLocalRing

universe u

namespace DCAG.Curves

/-! ### Dimension of a locally algebraic curve and of its local rings -/

/-- The preimage of any point under a morphism to the spectrum of a field is the whole space. -/
private theorem preimage_singleton_eq_univ_of_field (k : Type u) [Field k] {Z : Scheme.{u}}
    (g : Z ⟶ AlgebraicGeometry.Spec (.of k)) (s : AlgebraicGeometry.Spec (.of k)) :
    g.base ⁻¹' {s} = (Set.univ : Set Z) := by
  have : Subsingleton (AlgebraicGeometry.Spec (.of k)) := by
    change Subsingleton (PrimeSpectrum k)
    infer_instance
  ext z
  simp [Subsingleton.elim (g.base z) s]

/-- **A scheme over a field, equidimensional of dimension one, is of relative dimension one.**
The unique fibre of the structure morphism is homeomorphic to the scheme itself, so both clauses
of `AlgebraicGeometry.RelativeDimension` transport from the scheme to the fibre. -/
theorem relativeDimension_one_of_equidimensional (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ AlgebraicGeometry.Spec (.of k)) [LocallyOfFiniteType f]
    (hequi : Equidimensional X) (hdim : topologicalKrullDim X = 1) :
    RelativeDimension f 1 := by
  intro s _
  have hpre := preimage_singleton_eq_univ_of_field k f s
  let e : f.fiber s ≃ₜ X :=
    (f.fiberHomeo s).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ X))
  refine ⟨Equidimensional.of_homeomorph e hequi, ?_⟩
  rw [IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph, hdim]
  norm_num

end DCAG.Curves

end
