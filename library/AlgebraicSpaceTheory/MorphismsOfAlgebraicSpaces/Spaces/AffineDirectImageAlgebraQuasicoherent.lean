/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDirectImageAlgebraQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherentUnconditional
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraFactorization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMorphism

/-!
# The direct image of the structure sheaf along an affine morphism, as a quasi-coherent algebra

For an algebraic space `f : Y ⟶ X` affine over an algebraic space `X`, the direct image
`f_* 𝒪_Y` is a quasi-coherent sheaf of commutative `𝒪_X`-algebras, so the direct-image functor
`f ↦ f_* 𝒪_Y` corestricts to the quasi-coherent algebras.

## Main definitions

* `AlgebraicGeometry.Space.affinePushforwardQuasicoherentAlgebraFunctor` is the contravariant
  direct-image functor `f ↦ f_* 𝒪_Y` from the algebraic spaces affine over `X` to the
  quasi-coherent sheaves of commutative `𝒪_X`-algebras.
* `AlgebraicGeometry.Space.affinePushforwardQuasicoherentAlgebraFunctorObjIso` identifies its value
  on `Y` with the pushed-forward structure sheaf of `Y`.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra_of_isAffineHom`: the direct-image
  algebra `f_* 𝒪_Y` of an algebraic space affine over `X` is quasi-coherent.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an algebraic space `T` over `X` whose structure morphism is affine, the `𝒪_X`-algebra
`T.hom _* 𝒪_{T.left}` is quasi-coherent. -/
theorem isQuasicoherent_pushforwardAlgebra_of_isAffineHom {X : AlgebraicSpaces B S hS}
    (T : Over X) (hT : IsAffineHom B S hS T.hom.hom) :
    (pushforwardAlgebra B S hS T).IsQuasicoherent := by
  have e : (pushforwardAlgebra B S hS T).underlyingModule =
      (modulePushforward B S hS T.hom).obj
        (SheafOfModules.unit (structureRingSheaf B S hS T.left)) :=
    underlyingModule_pushforwardAlgebra B S hS T.hom
  rw [AlgebraSheaf.IsQuasicoherent, e]
  exact isQuasicoherentOnSite_modulePushforward_of_isAffineHom_unconditional B S hS T.hom hT _
    (SheafOfModules.isQuasicoherentOnSite_unit (structureRingSheaf B S hS T.left))

end AlgebraicGeometry.Space

end
