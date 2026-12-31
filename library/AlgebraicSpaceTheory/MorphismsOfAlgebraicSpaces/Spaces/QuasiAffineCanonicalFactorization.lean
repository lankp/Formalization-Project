/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiAffineCanonicalFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineOpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineOpenImmersionAffineOver
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecUniversalProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageSpecFactorization

/-!
# Quasi-affine morphisms and the relative spectrum of the direct image

## Main results

* `AlgebraicGeometry.Space.isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec`: a quasi-compact,
  quasi-separated morphism is quasi-affine if and only if the canonical morphism to the relative
  spectrum of the direct image of the structure sheaf is an open immersion.

## Implementation notes

The relative spectrum is that of a quasi-coherent algebra whose sections over every étale chart are
fewer than the cutoff of the site; the direct image algebra has this property.

## References

* [Stacks Project, Tag 086S](https://stacks.math.columbia.edu/tag/086S)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : Y ⟶ X` be a quasi-compact morphism of algebraic spaces and let `P` be affine over `X`
with direct image algebra isomorphic to $f_*\mathcal{O}_Y$. Then `f` is quasi-affine if and only if
the canonical morphism from `Y` to `P` is an open immersion. -/
@[stacks 086S "for every algebraic space P affine over X with an identification e of its \
  direct-image algebra with f_* O_Y, i.e. every relative spectrum of f_* O_Y: a quasi-compact f is \
  quasi-affine iff the canonical morphism Y ⟶ P over X of 081X attached to e is an open immersion; \
  quasi-separatedness of f is not needed once P and e are given"]
theorem isQuasiAffineHom_iff_isOpenImmersion_overHomOfPushforwardAlgebraIso
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom)
    (P : AffineOver B S hS X)
    (e : pushforwardAlgebra B S hS P.obj ≅ pushforwardAlgebra B S hS (Over.mk f)) :
    IsQuasiAffineHom B S hS f.hom ↔
      IsOpenImmersion B S hS (overHomOfPushforwardAlgebraIso B S hS e).left.hom :=
  isQuasiAffineHom_iff_isOpenImmersion_affineOver B S hS f hfqc P _ inferInstance

/-- A quasi-compact, quasi-separated morphism `f : Y ⟶ X` of algebraic spaces is quasi-affine if and
only if the canonical morphism from `Y` to the relative spectrum of $f_*\mathcal{O}_Y$ is an open
immersion. -/
@[stacks 086S "corrected (bounded) form: Spec_X(f_* O_Y) is directImageSpec f, the relative \
  spectrum of 081W in its bounded form (the unbounded 081V is refuted by \
  not_nonempty_affineAlgebraAntiEquivalence_of_hasNonzeroAffineChart), whose size condition on \
  f_* O_Y is proved; the morphism is toDirectImageSpec f, the canonical factorization of 081X; \
  hypotheses exactly f quasi-compact and quasi-separated"]
theorem isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    IsQuasiAffineHom B S hS f.hom ↔
      IsOpenImmersion B S hS (toDirectImageSpec B S hS f hfqc hfqs).left.hom :=
  isQuasiAffineHom_iff_isOpenImmersion_overHomOfPushforwardAlgebraIso B S hS f hfqc _ _

end AlgebraicGeometry.Space
