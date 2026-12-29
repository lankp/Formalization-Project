/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeCech/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# The coefficient presheaf of the relative Čech complex

Let `f : X ⟶ S` be a morphism of schemes.  Tag 01XL computes `R f_* F` for a quasi-coherent
`𝒪_X`-module `F` by the Čech complex of a finite affine open covering, whose degree `p` term is
the direct sum over `(p+1)`-tuples `i₀ … i_p` of `f_{i₀ … i_p *} F|_{U_{i₀ … i_p}}`.  The
coefficient system underlying that complex is defined on all of `Over X`:  an object
`A : Over X` with structure morphism `a = A.hom` is sent to `(a ≫ f)_* a^* F`, and the
intersections `U_{i₀ … i_p}` are the products of the `Over.mk (T.f i)` in `Over X`.

This file constructs that coefficient system, functorially in the quasi-coherent module.

## Implementation notes

The only obstruction to defining the coefficient presheaf is that `pullback` is a pseudofunctor
rather than a functor:  `(u ≫ b)^*` and `b^* u^*`... `u^* b^*` are merely isomorphic, by
`AlgebraicGeometry.Scheme.Modules.pullbackComp`.  Pushforward, on the other hand, *is* strictly
functorial in this Mathlib: `pushforward u ⋙ pushforward b = pushforward (u ≫ b)` holds by
`rfl`, and the components of `pushforwardComp` and `pushforwardId` are definitionally
identities.  Because composition of morphisms of schemes is also strictly associative and
unital, all the transports appearing in the cocycle condition reduce to identities definitionally,
and the two functor axioms come down to Mathlib's coherence lemmas
(see also `relativeCechRestriction_head`, which is one such `rfl`).

The identification of the presheaf's restriction map with the canonical one is *true* by
`rfl`, but the conversion is far too expensive for the kernel's budget when asked in one
step.  It is therefore factored into three cheap layers — `relativeCechPresheaf_obj_map_flip`
discharges the `Functor.flip` layer by the *general* lemma `Functor.flip_obj_map` rather than
by `rfl`, `relativeCechPresheafUncurried_map_app` does the whiskering layer by `rfl`, and the
last layer is a `congrArg` over `relativeMonad_map`, so that the deep unfolding happens under
a congruence instead of inside the enclosing functor's `map`.  The same discipline governs
`relativeCechRestriction_eq`:  each identification of two definitionally equal but
differently *spelled* objects is isolated in a lemma all of whose data are variables, where
the conversion is cheap, and never performed inside the large goal.  Mathlib's coherence lemmas
used are
`AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity`,
`AlgebraicGeometry.Scheme.Modules.pseudofunctor_right_unitality`,
`CategoryTheory.conjugateEquiv_pullbackComp_inv` and
`CategoryTheory.conjugateEquiv_pullbackId_hom`.

## References

* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.RelativeCech

variable {W X Y Z : Scheme.{u}}

/-! ### Strict functoriality of pushforward -/

/-- Pushforward along a composite, with the composite of functors on the left. -/
public theorem pushforward_comp_functor_map (u : Y ⟶ Z) (b : Z ⟶ X) {M N : Y.Modules}
    (g : M ⟶ N) :
    (pushforward u ⋙ pushforward b).map g = (pushforward (u ≫ b)).map g := rfl

/-! ### The coherence identities used for the two functor axioms -/

/-- The unit of `(u ≫ v)^* ⊣ (u ≫ v)_*` compared with the unit of the composite adjunction. -/
public theorem unit_comp_app (u : Y ⟶ Z) (v : Z ⟶ X) (N : X.Modules) :
    ((pullbackPushforwardAdjunction v).comp (pullbackPushforwardAdjunction u)).unit.app N
      = (pullbackPushforwardAdjunction (u ≫ v)).unit.app N ≫
        (pushforward (u ≫ v)).map ((pullbackComp u v).inv.app N) := by
  have h := unit_conjugateEquiv ((pullbackPushforwardAdjunction v).comp
    (pullbackPushforwardAdjunction u)) (pullbackPushforwardAdjunction (u ≫ v))
    (pullbackComp u v).inv N
  rw [conjugateEquiv_pullbackComp_inv] at h
  exact h

/-! ### The restriction maps of the coefficient presheaf

Tag 01XL names the restriction map of the coefficient presheaf explicitly, as the unit of
`u^* ⊣ u_*` followed by the four canonical comparison isomorphisms of a composite.  This
section writes that composite out and identifies it with `relativeUnit`. -/

/-! ### The coefficient presheaf is the canonical one

`relativeCechPresheaf` is a `Functor.flip`, so its restriction maps are the *components* of
the maps of the uncurried functor.  Naming the uncurried functor is what lets the `flip` layer
be discharged by `Functor.flip_obj_map` instead of by an unaffordable `rfl`. -/

end DCAG.AlgebraicGeometry.RelativeCech
