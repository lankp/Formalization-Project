/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/UniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Full

/-!
# The universal property of the relative spectrum

Let `Y` be affine over `S`. For every scheme `X` over `S`, the morphisms `X ⟶ Y` over `S` correspond
to the homomorphisms of algebras `q_* 𝒪_Y ⟶ p_* 𝒪_X`.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.overHomEquivAlgebraHom`: the bijection.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

variable {S : Scheme.{u}}

/-- The morphism of the homomorphism of algebras of `u` is `u`, if the target of `u` is affine over
`S`. -/
theorem overHomOfAlgebraHom_pushforwardAlgebraMap {X Y : Over S} [IsAffineHom Y.hom]
    (u : X ⟶ Y) : overHomOfAlgebraHom (pushforwardAlgebraMap u) = u :=
  eq_of_pushforwardAlgebraMap_eq
    (pushforwardAlgebraMap_overHomOfAlgebraHom (pushforwardAlgebraMap u))

/-- **The universal property of the relative spectrum.** For `Y` affine over `S` and `X` any scheme
over `S`, the morphisms `X ⟶ Y` over `S` correspond to the homomorphisms of algebras `q_* 𝒪_Y ⟶ p_*
𝒪_X`. -/
noncomputable def overHomEquivAlgebraHom (X Y : Over S) [IsAffineHom Y.hom] :
    (X ⟶ Y) ≃ (pushforwardAlgebra Y.hom ⟶ pushforwardAlgebra X.hom) where
  toFun u := pushforwardAlgebraMap u
  invFun ψ := overHomOfAlgebraHom ψ
  left_inv u := overHomOfAlgebraHom_pushforwardAlgebraMap u
  right_inv ψ := pushforwardAlgebraMap_overHomOfAlgebraHom ψ

/-- The bijection sends a morphism to its homomorphism of algebras. -/
@[simp]
theorem overHomEquivAlgebraHom_apply {X Y : Over S} [IsAffineHom Y.hom] (u : X ⟶ Y) :
    overHomEquivAlgebraHom X Y u = pushforwardAlgebraMap u :=
  congrFun (Equiv.coe_fn_mk _ _ _ _) u

end DCAG.AffineAlgebraEquivalence
