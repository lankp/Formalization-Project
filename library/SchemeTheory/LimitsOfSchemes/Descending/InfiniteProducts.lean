/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/Descending/InfiniteProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Infinite products of schemes affine over a base

An arbitrary family of schemes affine over a fixed scheme `S` has a product in the category
`Over S` of schemes over `S`. That product is the inverse limit of the products of the finite
subfamilies, and each projection onto such a finite subproduct is an affine morphism.

Schemes over `S` are the objects of `CategoryTheory.Over S`. The inverse system of finite
subproducts is Mathlib's `CategoryTheory.Limits.ProductsFromFiniteCofiltered.liftToFinsetObj`,
indexed by the opposite of the finite subsets of the index type, and its canonical cone is
`CategoryTheory.Limits.ProductsFromFiniteCofiltered.finiteSubproductsCone`.

## Main results

* `AlgebraicGeometry.isAffineHom_over_finiteProduct`: the structure morphism of a finite product
  of schemes affine over `S` is affine.

## Implementation notes

Mathlib's `CategoryTheory.Limits.ProductsFromFiniteCofiltered.isLimitFiniteSubproductsCone` and
`liftToFinsetLimitCone` prove the same statements as `finiteSubproductsConeIsLimit` and
`hasProduct_of_hasLimit_liftToFinsetObj` under the stronger hypothesis
`HasLimitsOfShape (Finset (Discrete I))ᵒᵖ C`. That hypothesis is unavailable here: in `Over S`
the existence of such inverse limits is what is being established, and only the single limit of
the system of finite subproducts is at hand.

The objects of the system of finite subproducts are products indexed by a `Finset`, so their
projections are stated once and for all as `finiteSubproductπ`. Composing with that named
projection keeps every subsequent rewrite type-correct without having to unfold
`liftToFinsetObj`.

## References

* [Stacks Project, Tag 0CNI](https://stacks.math.columbia.edu/tag/0CNI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.ProductsFromFiniteCofiltered

universe u v w

namespace AlgebraicGeometry

/-- A limit of a finite diagram in `Over S` with affine vertices over an affine `S` has affine
vertex. -/
private lemma affine_of_isLimitOverProduct {S : Scheme.{u}} {J : Type w} [Finite J]
    (F : Discrete J ⥤ Over S) (c : Cone F) (hc : IsLimit c) [IsAffine S]
    (hF : ∀ j, IsAffine (F.obj j).left) : IsAffine c.pt.left := by
  let e := Over.ConstructProducts.conesEquiv S F
  let c' := e.inverse.obj c
  have hc₁ : IsLimit (e.functor.obj c') := IsLimit.ofIsoLimit hc (e.counitIso.app c).symm
  have hc₂ : IsLimit c' := (IsLimit.ofConeEquiv e) hc₁
  have (j : WidePullbackShape J) :
      IsAffine ((Over.ConstructProducts.widePullbackDiagramOfDiagramOver S F).obj j) := by
    cases j with
    | none => exact ‹IsAffine S›
    | some j => simpa [Over.ConstructProducts.widePullbackDiagramOfDiagramOver] using hF ⟨j⟩
  exact Scheme.isAffine_of_isLimit c' hc₂

/-- The structure morphism of the product in `Over S` of a finite family of schemes affine
over `S` is again affine. -/
lemma isAffineHom_over_finiteProduct {S : Scheme.{u}} {J : Type w} [Finite J]
    (F : J → Over S) (hF : ∀ j, IsAffineHom (F j).hom) : IsAffineHom (∏ᶜ F).hom := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨i, y, rfl⟩ := S.affineCover.exists_eq x
  let U : S.Opens := (S.affineCover.f i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange _
  have : IsAffine U := hU
  have hUmem : (S.affineCover.f i).base y ∈ U := ⟨y, rfl⟩
  let F' := Discrete.functor F
  let G := F' ⋙ Over.pullback U.ι
  let c := (Over.pullback U.ι).mapCone (limit.cone F')
  have hc : IsLimit c := isLimitOfPreserves (Over.pullback U.ι) (limit.isLimit F')
  have hG : ∀ j, IsAffine (G.obj j).left := by
    intro j
    have : MorphismProperty.IsStableUnderBaseChangeAlong (P := @IsAffineHom) U.ι :=
      ⟨fun pb hf => MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hf⟩
    have : IsAffineHom (pullback.snd (F j.as).hom U.ι) :=
      MorphismProperty.pullback_snd _ _ (hF j.as)
    exact isAffine_of_isAffineHom (pullback.snd (F j.as).hom U.ι)
  have hpb : IsAffine c.pt.left := affine_of_isLimitOverProduct G c hc hG
  have hpre : IsAffineOpen ((∏ᶜ F).hom ⁻¹ᵁ U) := by
    have : IsAffine (pullback (∏ᶜ F).hom U.ι) := by
      simpa [c, G, F', Over.pullback] using hpb
    exact IsAffine.of_isIso (pullbackRestrictIsoRestrict (∏ᶜ F).hom U).inv
  exact ⟨U, hUmem, hU, hpre⟩

end AlgebraicGeometry

end
