/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/Sheafification.lean
StacksFrontier/AlgebraicGeometry/Topologies/BigFppfOverTypeSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence

/-!
# Sheafification of presheaves of sets on the big fppf sites

The big fppf category over a scheme `S` is essentially small, so presheaves with values in the
universe of the sections have a sheafification.

## Main results

* `AlgebraicGeometry.essentiallySmall_bigAffineFppf`: the affine schemes over `S` in the site form
  an essentially small category.
* `AlgebraicGeometry.BigFppfOver.hasSheafify_type`, `AlgebraicGeometry.hasSheafifyBigAffineFppf`:
  the sheafification exists.
* `AlgebraicGeometry.BigFppfOver.wEqualsLocallyBijective_type`: a morphism becomes an isomorphism
  exactly if it is locally bijective.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Presheaves of sets on the big fppf site over `S` have a sheafification. -/
instance BigFppfOver.hasSheafify_type : HasSheafify (BigFppfOver.topology B S hS) (Type u) :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- The sheafification of a morphism of presheaves of sets on the big fppf site over `S` is an
isomorphism exactly if the morphism is locally bijective. -/
instance BigFppfOver.wEqualsLocallyBijective_type :
    (BigFppfOver.topology B S hS).WEqualsLocallyBijective (Type u) :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- The affine schemes over `S` in the big fppf site form an essentially small category. -/
theorem essentiallySmall_bigAffineFppf : EssentiallySmall.{u} (BigAffineFppf B S hS) :=
  essentiallySmall_of_fully_faithful (BigAffineFppf.inclusion B S hS)

/-- Presheaves of sets on the big affine fppf site over `S` have a sheafification. -/
instance hasSheafifyBigAffineFppf : HasSheafify (BigAffineFppf.topology B S hS) (Type u) :=
  have := essentiallySmall_bigAffineFppf B S hS
  hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _

end AlgebraicGeometry
