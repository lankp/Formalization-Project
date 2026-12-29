/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentPushforwardRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants

/-!
# The relation of an étale chart in the second step of the proof of Stacks 03M9

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over a
scheme `S` contained in a big fppf site `B`.  The second step of the proof of Stacks 03M9 — the
case of an affine base, which
`MorphismsOfAlgebraicSpaces/Spaces/QuasicoherentPushforwardReduction.lean` reduces the lemma
to — begins by choosing a surjective étale `τ : U ⟶ X` with `U` affine and forming the relation

`R = U ×_X U`.

The source then says: *"since `X ⟶ Y` is quasi-separated the morphism `R ⟶ U ×_Y U` is a
quasi-compact monomorphism, hence `R` is a quasi-compact separated scheme, and both
`a = τ ≫ f : U ⟶ Y` and `b : R ⟶ Y` are quasi-compact quasi-separated morphisms of schemes."*
This file proves the part of that sentence which concerns `R` and `b`.

The comparison `R ⟶ U ×_Y U` is Mathlib's `CategoryTheory.Limits.pullback.mapDesc`, and that it
is a quasi-compact monomorphism is *already* in the tree: it is parts (1) and (4) of
Stacks 03KN, formalized as `AlgebraicGeometry.Space.relativelyRepresentable_mapDesc`,
`AlgebraicGeometry.Space.isSeparated_mapDesc` and
`AlgebraicGeometry.Space.isQuasiCompact_mapDesc` in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/MapDescent.lean`.  What is supplied
here is quasi-compactness of `R` itself and the two separation properties of `b`.

## Main definitions

There are no new definitions.  The comparison morphism is Mathlib's
`CategoryTheory.Limits.pullback.mapDesc` and the morphism `b : R ⟶ Y` is written out as the
composite `pullback.fst τ τ ≫ τ ≫ f`.

## Main results

* `AlgebraicGeometry.Space.isQuasiCompactSpace_selfPullback`: the relation `R = U ×_X U` of a
  chart of a quasi-separated morphism is a quasi-compact algebraic space as soon as `U` is
  quasi-compact and `a = τ ≫ f` is a quasi-compact morphism.

## Implementation notes

**Why the quasi-separated clause of Stacks 03KQ carries algebraicity hypotheses.**  That clause
is `AlgebraicGeometry.Space.isQuasiSeparated_comp`, and it is used below rather than reproved.
The other two clauses of the same lemma, `AlgebraicGeometry.Space.isSeparated_comp` and
`AlgebraicGeometry.Space.isLocallySeparated_comp`, are one-liners, because
`AlgebraicGeometry.Space.IsSeparated` and `AlgebraicGeometry.Space.IsLocallySeparated` are *by
definition* a represented property of the relative diagonal, so Mathlib's multiplicativity of
`CategoryTheory.MorphismProperty.diagonal` applies directly.  Quasi-separatedness is not of that
shape: `AlgebraicGeometry.Space.IsQuasiCompact` is Stacks 03HE, which quantifies over morphisms
from quasi-compact *algebraic spaces* rather than over represented base changes.  The proof
therefore passes through the two readings of quasi-compactness of a relative diagonal,
`AlgebraicGeometry.Space.isQuasiSeparated_iff_diagonalProp_quasiCompact`, whose two halves need
the relative diagonal to be representable — which it is, for a morphism with algebraic source,
and that is where the hypothesis of algebraicity of the source and of the intermediate object
comes from.  It is the same argument the source gives (factoring `Δ_{X/Z}` through `X ×_Y X`),
since multiplicativity of `CategoryTheory.MorphismProperty.diagonal` is proved by exactly that
factorization.  The two applications below supply the witnesses from
`AlgebraicGeometry.isAlgebraicSpace_pullback`.

**Where the geometry of the relation stops.**  The source concludes that `R` is a quasi-compact
*separated scheme*.  Representability of `R` is not restated here: it is
`AlgebraicGeometry.Space.relativelyRepresentable_mapDesc` together with representability of
`U ×_Y U`, which for affine `U` and affine `Y` is an object of the site.  Separatedness of `R`
over `Y` is likewise not restated, because what the proof of Stacks 03M9 goes on to use is not
separatedness of `R` but quasi-separatedness of `b`, which is what
`AlgebraicGeometry.Space.isQuasiSeparated_selfPullback_comp` gives.

**The hypotheses on `a = τ ≫ f`.**  Quasi-compactness and quasi-separatedness of `a` are
carried rather than derived.  That is the honest factoring of the source argument: in the
situation the second step has arranged, `U` and `Y` are affine, so `a` is a morphism of affine
schemes and both properties are automatic, whereas the corresponding properties of `b` are
exactly what needs `R`.  Nothing about `τ` beyond the two properties of `a` is used — in
particular neither étaleness nor surjectivity of `τ` enters any statement below.

**No quasi-coherence appears in this file.**  The module-theoretic half of the second step of
Stacks 03M9 — the exact sequence of Stacks 03M8 and the identification of the restrictions of
`F` along `τ` with modules on the small étale sites of `U` and `R` — is not treated here; see
the implementation notes of
`MorphismsOfAlgebraicSpaces/Spaces/QuasicoherentPushforwardReduction.lean`.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03KQ](https://stacks.math.columbia.edu/tag/03KQ)
* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
* [Stacks Project, Tag 03KK](https://stacks.math.columbia.edu/tag/03KK)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HG](https://stacks.math.columbia.edu/tag/03HG)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The relation `R = U ×_X U` of a chart -/

variable {X Y U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **`R = U ×_X U` is a quasi-compact algebraic space.**  Let `f : X ⟶ Y` be a quasi-separated
morphism of algebraic spaces over `S`, let `τ : U ⟶ X` be a morphism with `U` a quasi-compact
algebraic space, and suppose the composite `a = τ ≫ f : U ⟶ Y` is quasi-compact.  Then the
fibre product of `τ` with itself is quasi-compact.

This is the step *"hence `R` is a quasi-compact … scheme"* of the proof of Stacks 03M9.  The
comparison `R ⟶ U ×_Y U` is quasi-compact by part (4) of Stacks 03KN,
`AlgebraicGeometry.Space.isQuasiCompact_mapDesc`, which is where quasi-separatedness of `f` is
used; `U ×_Y U` is a quasi-compact algebraic space because it is the base change of the
quasi-compact `a` along `a` itself, and is algebraic by Stacks 02X2.  Testing
quasi-compactness of the comparison against the identity of `U ×_Y U` then gives the claim,
the fibre product of a morphism with an identity being its own source. -/
theorem isQuasiCompactSpace_selfPullback (τ : U ⟶ X) (f : X ⟶ Y)
    (hU : IsAlgebraicSpace B S hS U) (hY : IsAlgebraicSpace B S hS Y)
    (hUqc : IsQuasiCompactSpace B S hS U) (hfqs : IsQuasiSeparated B S hS f)
    (haqc : IsQuasiCompact B S hS (τ ≫ f)) :
    IsQuasiCompactSpace B S hS (pullback τ τ) :=
  (isQuasiCompact_mapDesc B S hS τ τ f hfqs _
    (isAlgebraicSpace_pullback B S hS (τ ≫ f) (τ ≫ f) hU hU hY)
    (haqc U hU hUqc (τ ≫ f)) (𝟙 _)).of_iso B S hS
      (IsPullback.of_id_snd (f := pullback.mapDesc τ τ f)).isoPullback.symm

end AlgebraicGeometry.Space

end
