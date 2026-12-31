/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.Adjunction

/-!
# The base change of the algebra of a morphism

For a morphism `g : T ⟶ S` and a scheme `X` over `S`, there is a canonical homomorphism of
`𝒪_T`-algebras from the pullback of `p_* 𝒪_X` to the algebra of `X ×_S T`.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.baseChangeProjection`: the projection `X ×_S T ⟶ X` over `S`.
* `DCAG.AffineAlgebraEquivalence.baseChangeAlgebraHom`: the homomorphism of algebras.

## Main results

* `DCAG.AffineAlgebraEquivalence.algebraPullbackMap_comp_baseChangeAlgebraHom`: on the inverse image
  of `p_* 𝒪_X` it is `pushforwardBaseChangeMap`.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

variable {T S : Scheme.{u}} (g : T ⟶ S)

/-- The projection `X ×_S T ⟶ X` as a morphism over `S`. -/
noncomputable def baseChangeProjection (X : Over S) :
    (Over.mk (pullback.snd X.hom g ≫ g) : Over S) ⟶ X :=
  Over.homMk (pullback.fst X.hom g) pullback.condition

/-- The homomorphism of `𝒪_T`-algebras from the pullback of `p_* 𝒪_X` to the algebra of `X ×_S T`.
It is adjoint to the homomorphism of the projection `X ×_S T ⟶ X`. -/
noncomputable def baseChangeAlgebraHom (X : Over S) :
    (algebraPullback g).obj (pushforwardAlgebra X.hom) ⟶
      pushforwardAlgebra ((Over.pullback g).obj X).hom :=
  ((algebraPullbackPushforwardAdjunction g).homEquiv _ _).symm
    (pushforwardAlgebraMap (baseChangeProjection g X))

/-- The map from `g⁻¹(p_* 𝒪_X)` to the pullback of `p_* 𝒪_X`, followed by `baseChangeAlgebraHom`, is
`pushforwardBaseChangeMap`. -/
theorem algebraPullbackMap_comp_baseChangeAlgebraHom (X : Over S) :
    (algebraPullbackMap g).app (pushforwardAlgebra X.hom) ≫
        (baseChangeAlgebraHom g X).right = pushforwardBaseChangeMap g X := by
  refine ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g.base).homEquiv
    (pushforwardAlgebra X.hom).right
    (pushforwardAlgebra ((Over.pullback g).obj X).hom).right).eq_symm_apply.mpr ?_
  refine Eq.trans ?_ (congrArg Under.Hom.right
    (((algebraPullbackPushforwardAdjunction g).homEquiv (pushforwardAlgebra X.hom)
      (pushforwardAlgebra ((Over.pullback g).obj X).hom)).apply_symm_apply _))
  exact (homEquiv_right g (pushforwardAlgebra X.hom)
    (pushforwardAlgebra ((Over.pullback g).obj X).hom) (baseChangeAlgebraHom g X)).symm

end DCAG.AffineAlgebraEquivalence
