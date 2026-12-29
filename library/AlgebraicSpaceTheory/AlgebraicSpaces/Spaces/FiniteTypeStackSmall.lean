/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeStackSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Mathlib.CategoryTheory.ObjectProperty.Comma
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Preliminaries.SetTheory.EssentiallySmall
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import Mathlib.CategoryTheory.ObjectProperty.Small
import Preliminaries.Stacks.Quasicoherent.Descent.Smallness

/-!
# A set-sized stack of finite-type algebraic spaces (Stacks 04UE)

The stack of finite-type algebraic spaces over a scheme `S` of a big fppf site has a
strictly full subcategory whose inclusion is fully faithful and essentially surjective and
whose restricted projection is still a stack over the big fppf site of `S`, with all fibres
set-sized.

## Main definitions and results

* `AlgebraicGeometry.essentiallySmall_bigFppfOver`: the big fppf category over `S` is
  essentially small.

## What is assumed

The source deduces Stacks 04UE from Stacks 04UD, the statement that the projection
`finiteTypeSpacesProjection` is a stack. This library has only conditions (1) and (2) of that
tag — `AlgebraicGeometry.finiteTypeSpacesProjection_isFibered` and
`AlgebraicGeometry.finiteTypeSpacesProjection_isMorSheaf` — because condition (3), effective
descent, rests on Bootstrap, Theorem 04S6, which is not available here; see the
implementation notes of `StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeStack.lean`, which
records the same gap. The assembled `CategoryTheory.Functor.IsStack` therefore does not
exist, and `AlgebraicGeometry.exists_small_finiteTypeSpaces_stack` carries it as an explicit
hypothesis. Nothing else is assumed: the mathematical content of Stacks 04UE is the
unconditional `CategoryTheory.Functor.IsStack.exists_small_fullSubcategory`, and the
essential smallness of the category of finite-type algebraic spaces, which are both proved
here outright.

## Implementation notes

The essential smallness of the category of algebraic spaces over `S` is the one piece of
geometry. A scheme of size below `κ` is the colimit of its affine opens, each of which is the
spectrum of a ring of cardinality at most its size; so the size-bounded schemes lie in the
closure of the spectra of bounded rings under colimits of bounded shape, and the spectra of
bounded rings are essentially small because every such ring is a quotient of one fixed
polynomial ring. The big fppf category over `S` is then essentially small as a slice of an
essentially small category, and the functor category over it is locally small.

An algebraic space over `S` is the coequalizer, in fppf sheaves of sets, of the kernel pair
of any surjective étale atlas — that is Stacks 0262, part (3),
`AlgebraicGeometry.Space.isCoequalizer_of_surjectiveEtale` — and both terms of that kernel
pair are representable. So the algebraic spaces lie in the closure of the essential image of
the sheafified Yoneda embedding under coequalizers, and that closure is essentially small.

Finite-type algebraic spaces are a full subcategory of a comma category of the above, hence
essentially small too, and
`CategoryTheory.Functor.IsStack.exists_small_fullSubcategory` applies.

## References

* [Stacks Project, Tag 04UE](https://stacks.math.columbia.edu/tag/04UE)
* [Stacks Project, Tag 03ZZ](https://stacks.math.columbia.edu/tag/03ZZ)
-/

@[expose] public section

open CategoryTheory Cardinal

namespace AlgebraicGeometry

universe u

/-- The big fppf category over `S` is essentially small, being a slice of the size-bounded
category of schemes. -/
theorem essentiallySmall_bigFppfOver (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : EssentiallySmall.{u} (BigFppfOver B S hS) := by
  let _ : EssentiallySmall.{u} (SchemeBelow B.cutoff) := essentiallySmall_schemeBelow B.cutoff
  exact essentiallySmall_of_fully_faithful
    (Over.post (equivSmallModel.{u} B.Schemes).functor)

end AlgebraicGeometry

end
