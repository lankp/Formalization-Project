/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/More/FinitePart/Presheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.BaseChange
public import Preliminaries.Tags.StacksAttribute

/-!
# The finite part of a morphism of algebraic spaces

For a morphism `f : X ⟶ Y` of algebraic spaces over `S`, the *finite part* `(X/Y)_fin` of `f`
is the presheaf on the big fppf site of `S` whose sections over a scheme `T` are the pairs
consisting of a morphism `T ⟶ Y` and an open subspace of `T ×_Y X` finite over `T`, with
restriction along `T' ⟶ T` given by base change of that open subspace. It carries a canonical
projection to `Y`, taking a pair to its morphism to `Y`.

## Main definitions

* `AlgebraicGeometry.Space.FinitePartPresheaf`: the data of a presheaf of types together with
  an identification of its sections with the pairs of Stacks 04PC, a projection to `Y`, and
  the base-change description of its restriction maps.
* `AlgebraicGeometry.Space.finiteOpenSubspacePresheaf`: the finite part of `f`.

## Implementation notes

Algebraic spaces over `S` are presheaves of types in the universe `u` of the site, while a
pair of Stacks 04PC presents its open subspace as a subfunctor, which lives one universe
higher. `AlgebraicGeometry.Space.small_finiteOpenSubspace` says the pairs over a fixed scheme
are nevertheless essentially small, so the finite part can be, and is, a presheaf of types in
`u`; the identification of its sections with the pairs is therefore part of the data rather
than a definitional unfolding, and `FinitePartPresheaf` records it.

For the same reason the projection to `Y` is recorded as a morphism of presheaves together
with its component formula, rather than being read off the sections. The formula determines it,
which is `existsUnique_projection`, so this packaging adds no choice.

Separatedness of `f` is not needed anywhere here: it enters only when one asks the finite part
to be an algebraic space.

## References

* [Stacks Project, Tag 04PC](https://stacks.math.columbia.edu/tag/04PC)
* [Stacks Project, Tag 04PD](https://stacks.math.columbia.edu/tag/04PD)
* [Stacks Project, Tag 04PI](https://stacks.math.columbia.edu/tag/04PI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- A presheaf of types whose sections over each scheme of the site are identified with the
pairs of Stacks 04PC, whose restriction maps are base change of those pairs, and which carries
the projection to `Y`. -/
structure FinitePartPresheaf (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) where
  /-- The small-valued contravariant functor of finite open subspaces. -/
  toFunctor : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- Canonical identification of sections over a scheme with finite open pairs. -/
  sections : ∀ T, toFunctor.obj (op T) ≃ FiniteOpenSubspace B S hS f (schemeSpace T)
  /-- The natural projection taking a finite open pair to its map into `Y`. -/
  baseMap : toFunctor ⟶ Y.obj
  /-- The projection agrees with the base map in the pair presentation. -/
  baseMap_spec : ∀ T (p : toFunctor.obj (op T)),
    yonedaEquiv.symm (baseMap.app (op T) p) = (sections T p).toBase.hom
  /-- Restriction along `h` is canonically the base change of the pair. -/
  map_isBaseChange : ∀ {T T'} (h : T' ⟶ T) (p : toFunctor.obj (op T)),
    FiniteOpenSubspace.IsBaseChange B S hS f h (sections T p)
      (sections T' (toFunctor.map h.op p))

/-- The presheaf whose sections over a scheme `T` are the finite open pairs over `T`, with base
change as restriction. The set of pairs is small, and is replaced by a set in `Type u`. -/
noncomputable def finiteOpenSubspaceFunctor (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (BigFppfOver B S hS)ᵒᵖ ⥤ Type u where
  obj T :=
    haveI := small_finiteOpenSubspace B S hS f T.unop
    Shrink.{u} (FiniteOpenSubspace B S hS f (schemeSpace T.unop))
  map {T T'} h :=
    haveI := small_finiteOpenSubspace B S hS f T.unop
    haveI := small_finiteOpenSubspace B S hS f T'.unop
    TypeCat.ofHom fun p ↦
      equivShrink _ (restrictFinitePair B S hS f h.unop ((equivShrink _).symm p))
  map_id T := by
    ext p
    simp [restrictFinitePair_id]
  map_comp {T T' T''} h k := by
    have (T : (BigFppfOver B S hS)ᵒᵖ) := small_finiteOpenSubspace B S hS f T.unop
    ext p
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, unop_comp]
    simpa [Category.comp_apply] using
      (restrictFinitePair_comp B S hS f h.unop k.unop ((equivShrink _).symm p)).symm

/-- The sections of `finiteOpenSubspaceFunctor` over `T` are the finite open pairs over `T`. -/
noncomputable def finiteOpenSubspaceFunctorEquiv (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (T : BigFppfOver B S hS) :
    (finiteOpenSubspaceFunctor B S hS f).obj (op T) ≃
      FiniteOpenSubspace B S hS f (schemeSpace T) :=
  haveI := small_finiteOpenSubspace B S hS f T
  (equivShrink _).symm

/-- Restriction in `finiteOpenSubspaceFunctor` is the base change of pairs. -/
theorem finiteOpenSubspaceFunctorEquiv_map (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) {T T' : BigFppfOver B S hS}
    (h : T' ⟶ T) (p : (finiteOpenSubspaceFunctor B S hS f).obj (op T)) :
    finiteOpenSubspaceFunctorEquiv B S hS f T'
        ((finiteOpenSubspaceFunctor B S hS f).map h.op p) =
      restrictFinitePair B S hS f h (finiteOpenSubspaceFunctorEquiv B S hS f T p) :=
  haveI := small_finiteOpenSubspace B S hS f T'
  Equiv.symm_apply_apply (equivShrink _) _

/-- **Stacks 04PD.** The finite part `(X/Y)_fin` of a morphism `f : X ⟶ Y` of algebraic spaces
over `S`: the presheaf whose sections over a scheme `T` are the pairs consisting of a morphism
`T ⟶ Y` and an open subspace of `T ×_Y X` finite over `T`, with restriction given by base
change. -/
@[stacks 04PD]
noncomputable def finiteOpenSubspacePresheaf (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    FinitePartPresheaf B S hS f where
  toFunctor := finiteOpenSubspaceFunctor B S hS f
  sections := finiteOpenSubspaceFunctorEquiv B S hS f
  baseMap :=
    { app := fun T ↦ TypeCat.ofHom fun p ↦
        yonedaEquiv (finiteOpenSubspaceFunctorEquiv B S hS f T.unop p).toBase.hom
      naturality := fun T T' h ↦ by
        ext p
        exact (congrArg (fun q ↦ yonedaEquiv q.toBase.hom)
          (finiteOpenSubspaceFunctorEquiv_map B S hS f h.unop p)).trans
          ((congrArg yonedaEquiv (restrictFinitePair_isBaseChange B S hS f h.unop _).1).trans
            (yonedaEquiv_naturality' _ h).symm) }
  baseMap_spec _ _ := Equiv.symm_apply_apply yonedaEquiv _
  map_isBaseChange h p := by
    rw [finiteOpenSubspaceFunctorEquiv_map]
    exact restrictFinitePair_isBaseChange B S hS f h _

end AlgebraicGeometry.Space

end
