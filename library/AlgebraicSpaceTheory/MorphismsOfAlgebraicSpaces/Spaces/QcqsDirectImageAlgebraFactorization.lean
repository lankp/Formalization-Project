/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QcqsDirectImageAlgebraFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The canonical factorization of a quasi-compact, quasi-separated morphism, with 03M9 supplied

Let `f : Y ⟶ X` be a quasi-compact, quasi-separated morphism of algebraic spaces over a scheme
`S`.  `AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraFactorization`
proves that
`f_* 𝒪_Y` is a quasi-coherent `𝒪_X`-algebra and that `f` factors as
`Y ⟶ \underline{Spec}_X(f_* 𝒪_Y) ⟶ X`, each time taking quasi-coherence of the direct image of a
quasi-coherent module along a quasi-compact quasi-separated morphism, Stacks 03M9, as the
hypothesis `h03M9`.  Stacks 03M9 is proved unconditionally as
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_qcqs`; this file supplies it,
giving the forms suffixed `_unconditional`.

## Main statements

* `AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra`: for a
  quasi-compact, quasi-separated `T ⟶ X` the algebra `T_* 𝒪_T` is quasi-coherent.

## Implementation notes

The constructions still presuppose the anti-equivalence `E` of Stacks 081V and its
base-change compatibility `C`, and `AlgebraicGeometry.Space.AffineAlgebraAntiEquivalence` is
uninhabited by
`AlgebraicGeometry.Space.not_nonempty_affineAlgebraAntiEquivalence_of_hasNonzeroAffineChart`, so
they are vacuous over any algebraic space with one affine chart whose ring of functions is not
zero.  The quasi-coherence statement mentions no `E`.
Stacks 081X itself is delivered unconditionally by
`AlgebraicGeometry.Space.directImageSpec_factorization` of
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageSpecFactorization`.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-! ### Quasi-coherence of the direct-image algebra -/

/-- **The direct image of the structure sheaf along a quasi-compact, quasi-separated morphism of
algebraic spaces is a quasi-coherent algebra**, with nothing assumed, stated for an algebraic
space `T` over `X`.  The module underlying the algebra is the direct image of `𝒪_T`, which is
quasi-coherent by Stacks 03M9
(`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_qcqs`).

This is `AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra_of_modulePushforward` with its
Stacks 03M9
hypothesis supplied, read at an object of `Over X` rather than at `Over.mk f`.  The form at a
morphism `f : Y ⟶ X` is `AlgebraicGeometry.Space.isQuasicoherent_pushforwardAlgebra_of_qcqs` of
`AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PushforwardAlgebraQcqs`. -/
@[ega "IV 21.12.1" "more general"]
theorem isQuasicoherent_pushforwardAlgebra (T : Over X)
    (hfqc : IsQuasiCompact B S hS T.hom.hom) (hfqs : IsQuasiSeparated B S hS T.hom.hom) :
    (pushforwardAlgebra B S hS T).IsQuasicoherent :=
  isQuasicoherent_pushforwardAlgebra_of_modulePushforward B S hS T.hom hfqc hfqs
    fun hqc hqs => isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS T.hom hqc hqs

end AlgebraicGeometry.Space

end
