/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Sheaves/FiniteFreeAlgebra/SpecFiniteCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedFinite
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.Categories.FiberedInGroupoids.Split

/-!
# The 1-morphism `Spec` from free rank-`d` structures to degree-`d` finite locally free covers

Let `S` be a scheme of a big fppf site. Over the big fppf site over `S`, the free `d`-dimensional
commutative algebra structures on the global sections of an object, together with their
isomorphisms, form a presheaf in groupoids: it is the presheaf `FA_d` of Stacks 05YN restricted
along the forgetful functor from the site over `S` to the ambient site of schemes. The
Grothendieck construction turns that presheaf into a category fibred in groupoids over the site
over `S`, the *pointwise groupoid fibration* of free rank-`d` structures.

Taking the spectrum of the algebra of a structure sends an object of that fibration — an object
`T` of the site together with a structure `m` on `Γ(T, 𝒪_T)` — to a degree-`d` finite locally
free cover of `T`, namely the base change along `T ⟶ Spec Γ(T, 𝒪_T)` of the spectrum of the
algebra of `m`, and sends a morphism to the cartesian square presenting the source cover as a
base change of the target cover. This is the 1-morphism `Spec` of Stacks 05YQ into the category
`ℋ_d` of degree-`d` finite locally free covers.

## Main results

* `AlgebraicGeometry.FiniteFreeAlgebra.isPullback_of_isPullback_toScheme`: a square of the big
  fppf site over `S` is cartesian as soon as its square of underlying schemes is.

## Implementation notes

The presheaf in groupoids is not rebuilt: it is `AlgebraicGeometry.FiniteFreeAlgebra.presheaf`,
the construction of Stacks 05YN, restricted along `AlgebraicGeometry.BigFppfOver.forget`, and
`AlgebraicGeometry.FiniteFreeAlgebra.ffaSitePresheaf_obj` and
`AlgebraicGeometry.FiniteFreeAlgebra.ffaSitePresheaf_map` record that its groupoids and its
pullback functors are the expected ones on the nose.

All the geometry is imported from
`StacksFrontier/AlgebraicGeometry/Stacks/Sheaves/FiniteFreeAlgebra/RelativeCover.lean`: the cover
itself, its degree, the morphism of covers attached to a morphism of schemes and an isomorphism
onto an extension of scalars, the cartesian square of that morphism and its functoriality. What
is added here is the passage between the site over `S` and schemes. An object of the site is a
scheme together with a proof that its size is below the cutoff, so the cover has to be seen
inside the site, which is `contains_cover`; the cartesian square required of a morphism of `ℋ_d`
is taken in the site, so it has to be reflected from schemes, which is
`isPullback_of_isPullback_toScheme`, an instance of `CategoryTheory.IsPullback.of_map_of_faithful`
for the faithful functor `AlgebraicGeometry.BigFppfOver.toScheme`, which reflects isomorphisms
and therefore reflects the pullbacks it meets.

The two functor laws reduce to `AlgebraicGeometry.FiniteFreeAlgebra.coverMap_id` and
`AlgebraicGeometry.FiniteFreeAlgebra.coverMap_comp` after the extensionality lemma for morphisms
of `ℋ_d` and the faithfulness of `AlgebraicGeometry.BigFppfOver.toScheme`. For the composition
law the fibre component of a composite in the Grothendieck construction carries the coherence
isomorphism of `CategoryTheory.PresheafOfCategories.comp_fiber`; that isomorphism is an identity
here, because the pullback functors of a presheaf of categories compose strictly, and
`AlgebraicGeometry.FiniteFreeAlgebra.comp_fiber` discharges it once and for all.

## References

* [Stacks Project, Tag 05YQ](https://stacks.math.columbia.edu/tag/05YQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat

universe u

namespace AlgebraicGeometry.FiniteFreeAlgebra

variable (𝒞 : BigFppfSite.{u}) (S : Scheme.{u}) (hS : 𝒞.Contains S) (d : ℕ) [NeZero d]

/-! ### The presheaf in groupoids over the big fppf site over `S` -/

variable {𝒞 S hS d}

/-! ### Morphisms of covers over the site -/

/-- **A square of the big fppf site over `S` is cartesian as soon as its square of underlying
schemes is.** The functor to schemes is faithful and reflects isomorphisms, hence reflects the
pullbacks it meets. -/
theorem isPullback_of_isPullback_toScheme {P Q R W : BigFppfOver 𝒞 S hS} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ W} {e : R ⟶ W}
    (h : IsPullback ((BigFppfOver.toScheme 𝒞 S hS).map a) ((BigFppfOver.toScheme 𝒞 S hS).map b)
      ((BigFppfOver.toScheme 𝒞 S hS).map c) ((BigFppfOver.toScheme 𝒞 S hS).map e)) :
    IsPullback a b c e := by
  have _ : ReflectsLimit (cospan c e) (BigFppfOver.toScheme 𝒞 S hS) :=
    reflectsLimit_of_reflectsIsomorphisms _ _
  exact IsPullback.of_map_of_faithful (BigFppfOver.toScheme 𝒞 S hS) h

end AlgebraicGeometry.FiniteFreeAlgebra

end
