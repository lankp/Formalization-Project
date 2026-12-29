/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteCoproduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluing

/-!
# A coproduct of schemes in the big fppf site is a coproduct of representable sheaves

This is the direction opposite to Stacks 02WO. If an object `V` of the big fppf site over `S`
is the coproduct *in schemes* of a family of objects `U i` of that site, then the sheaf
represented by `V` is the coproduct of the sheaves represented by the `U i`. Together with the
0F15 representability of the resulting inclusions this is the geometric input of Stacks 02WQ,
the algebraicity of a coproduct of algebraic spaces.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.sigmaOver` and
  `AlgebraicGeometry.BigFppfOver.sigmaOverInj` are the coproduct of a family of objects of the
  big fppf site over `S` whose underlying schemes have a coproduct satisfying the site's size
  bound, together with its inclusions.

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_isColimit_cofanMk`,
  `AlgebraicGeometry.exists_mem_range_of_isColimit_cofanMk` and
  `AlgebraicGeometry.isEmpty_of_commSq_of_isColimit_cofanMk` read off a colimit cofan of
  schemes that its legs are open immersions, that they are jointly surjective, and that two
  distinct legs have no common point.
* `AlgebraicGeometry.BigFppfSite.contains_sigma_of_lt_cof` (from
  `StacksFrontier.AlgebraicGeometry.Spaces.CoproductCutoff`) and
  `AlgebraicGeometry.BigFppfOver.isColimit_toScheme_sigmaOver` show the hypothesis of
  `AlgebraicGeometry.Space.isColimit_yoneda_of_isColimit_toScheme` is satisfied by every at
  most countable family of objects of the site, so in particular by families of two or more
  genuinely distinct summands.

## Implementation notes

The index type is required to be `Small.{u}`. This is forced from two sides: a coproduct of
`AlgebraicGeometry.Scheme.{u}` indexed outside `Type u` need not exist, while the covering
families of a big fppf site are indexed in `Type (u + 1)`; a `Small.{u}` index type meets both
demands, since `Small.{u}` implies `Small.{u + 1}`. The hypothesis cannot be dropped by
appealing to the given colimit: a cofan of empty schemes with empty vertex is a colimit cofan
for an index type of any size.

The three scheme-level facts are read off the canonical isomorphism between the vertex of the
given cofan and Mathlib's chosen coproduct `∐ X`, whose coproduct inclusions are open
immersions, are jointly surjective by `AlgebraicGeometry.sigmaOpenCover`, and are pairwise
disjoint by `AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne`.

Passing from the scheme-level colimit to the sheaf-level one is
`CategoryTheory.GrothendieckTopology.isColimitCofanMkYoneda`, whose three inputs are the
covering sieve, `AlgebraicGeometry.BigFppfOver.bot_mem_topology_of_isInitial`, and
disjointness transported through the faithful functor to schemes. The covering sieve is
obtained by reindexing the family along `CategoryTheory.PreZeroHypercover.reindex`, which
leaves the generated presieve unchanged, and then by
`AlgebraicGeometry.BigFppfSite.generate_mem_topology`, which does not require the family to be
one of the site's chosen ones.

## References

* [Stacks Project, Tag 02WO](https://stacks.math.columbia.edu/tag/02WO)
* [Stacks Project, Tag 02WQ](https://stacks.math.columbia.edu/tag/02WQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Cardinal

universe v u

namespace AlgebraicGeometry

/-! ### Colimit cofans of schemes -/

section Schemes

variable {I : Type v} [Small.{u} I] {X : I → Scheme.{u}} {Y : Scheme.{u}}
  {f : ∀ i, X i ⟶ Y}

/-- A leg of a colimit cofan of schemes agrees, after the canonical isomorphism of its vertex
with the chosen coproduct, with the corresponding coproduct inclusion. -/
theorem comp_isColimit_cofanMk_iso_hom (hc : IsColimit (Cofan.mk Y f)) (i : I) :
    f i ≫ (hc.coconePointUniqueUpToIso (coproductIsCoproduct X)).hom = Sigma.ι X i := by
  simpa using hc.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct X) ⟨i⟩

/-- Every leg of a colimit cofan of schemes is an open immersion. -/
theorem isOpenImmersion_of_isColimit_cofanMk (hc : IsColimit (Cofan.mk Y f)) (i : I) :
    IsOpenImmersion (f i) := by
  have h : IsOpenImmersion
      (f i ≫ (hc.coconePointUniqueUpToIso (coproductIsCoproduct X)).hom) := by
    rw [comp_isColimit_cofanMk_iso_hom hc i]
    infer_instance
  exact (MorphismProperty.cancel_right_of_respectsIso
    (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) (f i) _).1 h

/-- Two distinct legs of a colimit cofan of schemes have no common point: a scheme mapping to
both of their sources so that the resulting square commutes is empty. -/
theorem isEmpty_of_commSq_of_isColimit_cofanMk (hc : IsColimit (Cofan.mk Y f))
    {i i' : I} (hii' : i ≠ i') {Z : Scheme.{u}} {a : Z ⟶ X i} {b : Z ⟶ X i'}
    (hab : a ≫ f i = b ≫ f i') : IsEmpty Z := by
  refine isEmpty_of_commSq_sigmaι_of_ne (a := a) (b := b) ⟨?_⟩ hii'
  rw [← comp_isColimit_cofanMk_iso_hom hc i, ← comp_isColimit_cofanMk_iso_hom hc i',
    ← Category.assoc, ← Category.assoc, hab]

end Schemes

namespace Space

open AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A leg of a cofan in the big fppf site over `S` whose underlying cofan of schemes is a
colimit is a monomorphism. -/
theorem mono_of_isColimit_toScheme {I : Type v} [Small.{u} I]
    (U : I → BigFppfOver B S hS) (V : BigFppfOver B S hS) (j : ∀ i, U i ⟶ V)
    (hV : IsColimit (Cofan.mk ((toScheme B S hS).obj V)
      (fun i => (toScheme B S hS).map (j i)))) (i : I) : Mono (j i) := by
  apply (Over.forget (B.obj hS)).mono_of_mono_map
  apply B.inclusion.mono_of_mono_map
  have := isOpenImmersion_of_isColimit_cofanMk hV i
  exact _root_.AlgebraicGeometry.IsOpenImmersion.mono ((toScheme B S hS).map (j i))

end Space

end AlgebraicGeometry

end
