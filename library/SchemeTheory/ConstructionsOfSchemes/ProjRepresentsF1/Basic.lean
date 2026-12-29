/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjRepresentsF1/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing
public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The functor of invertible degree-one quotients of a graded algebra

Let `S` be a scheme and `A` a commutative, nonnegatively graded, quasi-coherent graded
`𝒪_S`-algebra — Situation 01NN, in the sheaf-level form
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra`. Tag 01O4 asserts that, when
`A` is generated in degree one, the relative homogeneous spectrum of `A` represents the functor
sending a scheme `f : T ⟶ S` over `S` to the set of surjective graded `𝒪_T`-algebra maps
`f^*A ⟶ T(L)` with `L` invertible, taken up to strict isomorphism.

This file writes down that functor and settles its quotient: the relation "strictly isomorphic"
is an equivalence relation, so a point of the functor is a single strict isomorphism class and
not a chain of them.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjRepresentsF1.IsGeneratedInDegreeOne`: the graded algebra is
  generated in degree one over every affine open of the base.

## Implementation notes

**The tensor algebra is taken as a parameter rather than fixed, and the parameter is
satisfiable.** `SheafOfModules.algebras`, in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk`, constructs
`SheafOfModules.TensorExteriorSymmetricAlgebras J F` for an arbitrary sheaf of modules, and
`DCAG.AlgebraicGeometry.ProjRepresentsF1.canonicalTensorAlgebras` instantiates it at the site
of open subsets of a scheme, so the parameter below has a canonical value; the statements are
proved for an arbitrary one, and therefore hold at that value as well.
`TensorAlgebras` packages the choice uniformly over all schemes because `F1Pair` carries `L` as
a field, so the tensor algebra of `L` has to be available as a function of `L`, and because the
pullback clauses of Tag 01O4 compare the tensor algebras of a sheaf and of its pullback, which
live on two different schemes. Nothing below depends on the choice being canonical or on its
behaviour under pullback; the two theorems are proved for an arbitrary `TensorAlgebras`, so they
specialise to the canonical choice as soon as one exists.

**The graded algebra on `T` is indexed by `T.ringCatSheaf`, with no transport.** A sheaf of
graded algebras on the site of opens of `T` over `CategoryTheory.Sheaf.toRingCat` of the
structure sheaf is, by `SheafOfModules.ringSheaf_eq`, one over `T.ringCatSheaf` on the nose, so
`(TA T L).tensor.piece n` is already an object of `T.Modules` and `f_*` applies to it directly.

**`rw` is unusable on these morphisms**: it fails to find
patterns that the error message prints character-for-character identically to the goal, the
mismatch being in the `Category` instance argument. Both proofs below are therefore term-mode,
built from `gradedAlgebraIsoApp` and `CategoryTheory.Iso.comp_inv_eq`; the two `sectionsMap`
clauses go through `congrArg` because `SheafOfModules.sectionsMap_comp` and `sectionsMap_id`
hold by `rfl`, so the composite of the two components can be replaced by the identity inside a
`sectionsMap` with no rewriting at all.

**The quotient is by the generated equivalence relation, as in the source.** `F1` is a `Quot` of
`Relation.EqvGen.setoid`, which is the shape the source's "modulo strict isomorphism" is written
in, and `quot_mk_eq_iff_strictlyEquivalent` is the statement that this is no coarser than strict
isomorphism itself.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)

## Not done here

Nothing is said about the relative homogeneous spectrum: the universal pair, the representing
bijections and the classifying morphism are in
`StacksFrontier.AlgebraicGeometry.ProjRepresentsF1.Representation`, and the construction of the
representation itself is not proved anywhere. No project tag is attached in this directory; the
label `01O4 "represents_f1"` covers four assertions and only three of them are available, so the
covering set is incomplete. See the accompanying report.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.ProjRepresentsF1

universe u

/-! ### The tensor algebras, as a hypothesis -/

variable {S : Scheme.{u}} (A : SheafGradedAlgebra.{u} S)

/-! ### Generation in degree one -/

/-- The graded algebra is generated in degree one: over every affine open of the base, the
degree-one part generates the ring of homogeneous sections as an algebra over the degree-zero
part. -/
public def IsGeneratedInDegreeOne : Prop :=
  ∀ (U : S.Opens), IsAffineOpen U →
    Algebra.adjoin (A.grading U 0) (A.grading U 1 : Set (A.sectionRing U)) = ⊤

/-! ### Pairs: an invertible sheaf and a degree-one-surjective graded map to its tensor
algebra -/

end DCAG.AlgebraicGeometry.ProjRepresentsF1

end
