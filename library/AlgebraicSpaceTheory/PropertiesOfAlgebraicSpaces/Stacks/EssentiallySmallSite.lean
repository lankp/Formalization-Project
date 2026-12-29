/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/EssentiallySmallSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Essential smallness of the sites of a category fibred in groupoids

The fppf site of an algebraic stack, its flat-fppf subsite and its lisse-étale subsite are
all required to be essentially small: that is what makes sheafification available on them, and
hence what makes their topoi, structure sheaves and module categories exist at all.

This file reduces all of those statements to **two** inputs, by pure category theory.

The first reduction is for a category `p : 𝒮 ⥤ 𝒞` fibred in groupoids. Isomorphism classes of
objects of `𝒮` are accounted for by an isomorphism class of the base together with an
isomorphism class in one fibre: if `x` lies over `U'` and `e : U ≅ U'`, then transporting `x`
along `e` — which is possible because every morphism lifting an isomorphism in a category
fibred in groupoids is itself an isomorphism — produces an object over `U` isomorphic to `x`.
So `𝒮` is essentially small as soon as `𝒞` is and every fibre is.

The second reduction is that a full subcategory of an essentially small category is essentially
small, which applies to the flat-fppf and lisse-étale subsites of the fppf site of an algebraic
stack at once: both are full subcategories of the same category, cut out by flatness
respectively smoothness of the associated morphism from a scheme. So only *one* essential
smallness statement about the fppf site is needed, not one per subsite.

The over-category step — an over category of an essentially small category is again essentially
small — is `CategoryTheory.essentiallySmall_over`, which lives in
`SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange`, where it is needed as an
instance for the over categories indexing a cofiltered limit of schemes. It is imported here, so
`CategoryTheory.essentiallySmall_over` remains available to every consumer of this file.

What is left after these reductions is exactly:

* `EssentiallySmall.{u} B.Schemes`, i.e. that the size-bounded category of schemes `Sch_κ`
  underlying a big fppf site has only `u`-many isomorphism classes — Stacks 000J, which is
  `AlgebraicGeometry.essentiallySmall_schemeBelow`, so it is carried below as an instance
  hypothesis rather than reproved; and
* essential smallness of each fibre `𝒳(U)` of an algebraic stack, which is a descent statement
  about its smooth presentation and not formal.

The *slices* of the site need neither: `Over.post p` is fully faithful for a category fibred in
groupoids, because existence and uniqueness of fill-ins say exactly that a morphism into a fixed
object is determined by, and may be prescribed as, a compatible morphism of the base.  So
`Over x` embeds into `Over (p.obj x)` and is essentially small with no hypothesis on the fibres.
That is what makes sheafification, `Ext` and injective resolutions available on the localized
sites of Stacks 0GR0.

## Main results

* `CategoryTheory.essentiallySmall_fullSubcategory`: a full subcategory of an essentially small
  category is essentially small.
* `AlgebraicGeometry.Stack.essentiallySmall_bigFppfOver`,
  `AlgebraicGeometry.Stack.essentiallySmall_obj` and
  `AlgebraicGeometry.Stack.essentiallySmall_fullSubsite`: the three statements in the form the
  fppf, flat-fppf and lisse-étale sites of a category fibred in groupoids over a big fppf site
  need them.
  `CategoryTheory.Functor.IsFiberedInGroupoids.full_overPost` and
  `CategoryTheory.Functor.IsFiberedInGroupoids.essentiallySmall_over`: the slice criterion, which
  needs nothing about the fibres.

## References

* [Stacks Project, Tag 0787](https://stacks.math.columbia.edu/tag/0787)
* [Stacks Project, Tag 0788](https://stacks.math.columbia.edu/tag/0788)
-/

@[expose] public section

namespace CategoryTheory

universe w v₁ v₂ u₁ u₂

section General

variable {C : Type u₁} [Category.{v₁} C]

/-- A full subcategory of an essentially small category is essentially small. -/
theorem essentiallySmall_fullSubcategory (P : ObjectProperty C) [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} P.FullSubcategory :=
  essentiallySmall_of_fully_faithful P.ι

end General

end CategoryTheory

namespace AlgebraicGeometry.Stack

open CategoryTheory

universe u v w

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The big fppf category over a scheme is essentially small as soon as the size-bounded
category of schemes underlying the big fppf site is. -/
theorem essentiallySmall_bigFppfOver [EssentiallySmall.{u} B.Schemes] :
    EssentiallySmall.{u} (BigFppfOver B S hS) :=
  essentiallySmall_over _

end AlgebraicGeometry.Stack

end
