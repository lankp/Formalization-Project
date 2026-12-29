/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlternatingCech/DiagonalComplementQuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdUnderlying
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal

/-!
# Quasi-separatedness of a finite self-product and of the complement of its diagonals

The `n`-fold self-product `U^n = U ×_X ⋯ ×_X U` of an object `U` of the spaces-étale site of an
algebraic space `X` is quasi-separated as soon as `X` and the algebraic space underlying `U`
are, and so is the complement `W_n` of all the diagonals in it, which is an open subspace of
`U^n`.

This is the companion of
`AlgebraicGeometry.Space.SpacesEtale.isQuasiCompactSpace_underlying_selfProd` for the other
finiteness condition, and the two together are what choices (4) and (5) of [Stacks, Tag 072C]
need of the space `W_p` of [Stacks, Tag 0726] before its quotient by the symmetric group can be
charted: "since `X` is quasi-separated the schemes `W_p` are quasi-compact, hence `U_p` is
quasi-compact; since `U` is separated, the schemes `W_p` are separated, hence `U_p` is
separated".

## Main definitions

There are no new definitions.

## Main results

* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_obj` and
  `AlgebraicGeometry.Space.quasiSeparatedSpace_toScheme_obj`: for an object of the site over a
  quasi-separated base, quasi-separatedness of the algebraic space it represents and of its
  underlying scheme agree.
* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_mono`: the source of a monomorphism
  into a quasi-separated algebraic space is quasi-separated.

## Implementation notes

Quasi-separatedness is taken throughout in the absolute form
`AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated` of [Stacks, Tag 03BS] part (3), which is
the form [Stacks, Tag 073B] part (3) is stated in and the form
`AlgebraicGeometry.Space.exists_affine_etale_surjective_cover_hasUniversallyBoundedFibers'`
consumes.

The induction is the one of
`AlgebraicGeometry.Space.SpacesEtale.isQuasiCompactSpace_underlying_selfProd`: the empty
product is a final object of the site, whose underlying algebraic space is `X` itself, and the
step from `n` to `n + 1` reads `U^{n+1}` as the fibre product over `X` of `U` with `U^n`
through `AlgebraicGeometry.Space.SpacesEtale.underlyingSelfProdSuccIso` and applies
[Stacks, Tag 073B] part (3). Unlike the quasi-compact case the inductive step needs no
hypothesis on `X`, since a fibre product of two quasi-separated algebraic spaces is
quasi-separated whatever it is taken over; `X` enters only through the base case.

For the complement of the diagonals no closedness is used: its inclusion into `U^n` is the
inclusion of a subfunctor, hence a monomorphism, hence a quasi-separated morphism, and
[Stacks, Tag 04ZH] part (2) carries quasi-separatedness from the target to the source. This is
in contrast to
`AlgebraicGeometry.Space.SpacesEtale.isQuasiCompactSpace_diagonalComplement`, which does need
the inclusion to be a closed immersion.

## References

* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
* [Stacks Project, Tag 04ZH](https://stacks.math.columbia.edu/tag/04ZH)
* [Stacks Project, Tag 04ZI](https://stacks.math.columbia.edu/tag/04ZI)
* [Stacks Project, Tag 03KY](https://stacks.math.columbia.edu/tag/03KY)
* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
* [Stacks Project, Tag 0726](https://stacks.math.columbia.edu/tag/0726)
* [Stacks Project, Tag 072C](https://stacks.math.columbia.edu/tag/072C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (hZ : B.Contains (⊤_ Scheme.{u}))

/-- **The source of a monomorphism into a quasi-separated algebraic space is
quasi-separated.** A monomorphism of presheaves is a quasi-separated morphism, so this is
[Stacks, Tag 04ZH] part (2). -/
theorem isAbsolutelyQuasiSeparated_of_mono {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G) (hf : Mono f)
    (hG : IsAbsolutelyQuasiSeparated B S hS hZ G) :
    IsAbsolutelyQuasiSeparated B S hS hZ F :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hF hG
    (isQuasiSeparated_of_mono B S hS f hf)

/-- **An object of the site with quasi-separated underlying scheme represents a
quasi-separated algebraic space.** This is the implication `(ι) ⇒ (η)` of [Stacks, Tag 03JX] at
the object itself. -/
theorem isAbsolutelyQuasiSeparated_yoneda_obj (T : BigFppfOver B S hS)
    (hT : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T)) :
    IsAbsolutelyQuasiSeparated B S hS hZ (yoneda.obj T) :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj T) hZ
    ⟨T, hT, ⟨Functor.RepresentableBy.yoneda T⟩⟩

end AlgebraicGeometry.Space

end
