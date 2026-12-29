/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/LocalAcyclicity/VanishingCyclesFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Henselian
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite

public import SchemeTheory.ProEtaleCohomology.Morphisms.WeaklyEtale.IndEtale
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import SchemeTheory.EtaleCohomology.NeighborhoodsStalksPoints.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Weakly
public import Preliminaries.MoreOnAlgebra.Etale.IndEtaleFibres
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.Unramified.Field
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import Mathlib.RingTheory.Flat.Tensor
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.FormallyUnramified
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.HenselianRetraction
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift

/-!
# The variety of vanishing cycles

Let `f : X ⟶ S` be a morphism of schemes, let `x` be a geometric point of `X` and let `s = f(x)`
be its image in `S`. The morphism `f` induces a unique morphism
`Spec(𝒪^sh_{X,x}) ⟶ Spec(𝒪^sh_{S,s})` of strict henselizations which lies over `f` and carries
the canonical geometric point of its source to the canonical geometric point of its target. For a
geometric point `t` of `Spec(𝒪^sh_{S,s})` the **variety of vanishing cycles** is the fibre

`F_{x,t} = t ×_{Spec(𝒪^sh_{S,s})} Spec(𝒪^sh_{X,x}) = Spec(𝒪^sh_{X,x} ⊗_{𝒪^sh_{S,s}} κ(t))`,

which sits in the commutative diagram `F_{x,t} ⟶ Spec(𝒪^sh_{X,x}) ⟶ X` over
`t ⟶ Spec(𝒪^sh_{S,s}) ⟶ S`.

## Main definitions

* `AlgebraicGeometry.etaleResidueFieldSeparableClosureEquiv` identifies the residue field of the
  étale local ring with the separable closure of the residue field of the ordinary local ring
  inside the residue field of the geometric point.

## Implementation notes

The residue field of the étale local ring is handled through its embedding into the residue field
of the geometric point: that embedding is injective and its range is exactly the separable closure
of the residue field of the ordinary local ring. The induced map on residue fields is therefore
pinned down by the two embeddings, and no choice of separable closure enters. This is also what
lets the characterization of the morphism of strict henselizations use only the two canonical maps
out of the étale local ring rather than a residue datum.

The homomorphism of étale local rings comes from the lifting property of a henselian local ring
along an ind-étale algebra: the étale local ring at `x` is strictly henselian and the étale local
ring at `s` is ind-étale over the ordinary local ring at `s`, which is what that property
consumes. The morphism of strict henselizations is its spectrum.

## References

* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
* [Stacks Project, Tag 0GJM](https://stacks.math.columbia.edu/tag/0GJM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

attribute [local instance] structureSheafStalkToGeometricField_isLocalHom

/-! ### The residue field of an étale local ring -/

section ResidueField

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The residue field of the étale local ring at a geometric point is the separable closure of
the residue field of the ordinary local ring inside the residue field of that point. -/
public def etaleResidueFieldSeparableClosureEquiv :
    ↥(separableClosure
        (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
        s.residueField) ≃+* ResidueField ↥(etaleLocalRing B S hS s) :=
  (geometricHenselizationTower S s).strictHenselizationResidueEquiv.trans
    (ResidueField.mapEquiv (etaleLocalRingEquivStrictHenselization B S hS s))

end ResidueField

end AlgebraicGeometry

end
