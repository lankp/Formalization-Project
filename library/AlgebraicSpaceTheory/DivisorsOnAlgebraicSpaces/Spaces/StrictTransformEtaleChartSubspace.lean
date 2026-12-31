/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformEtaleChartSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupEtaleLocalization
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformEtaleRestriction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformSpaceEtaleRestriction

/-!
# The strict transform of an étale chart

Let `b : 𝔅' ⟶ 𝔅` be the blowup of `𝔅` in `Z`, `f : X ⟶ 𝔅` a morphism, and

```
U ⟶ X
↓     ↓
𝒱 ⟶ 𝔅
```

a commutative square with étale horizontal arrows.  Let `v' : 𝒱' ⟶ 𝒱` be the blowup of `𝒱` in the
inverse image of `Z`.  Then the strict transform of `U` is `X' ×_X U`, where `X'` is the strict
transform of `X` (Stacks 0863, part (2)).

## Main results

* `AlgebraicGeometry.Space.exists_strictTransformSubfunctor_eq_preimage`: Stacks 0863, part (2), for
  algebraic spaces `U` and `𝒱`.

## References

* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `v'` be the base change of `b` along `v`, and let `can : U ×_V V' ⟶ X ×_A B'` commute with
the projections, where `u ≫ f = w ≫ v`.  Then `U ×_V V'` is the fibre product of `X ×_A B'` and `U`
over `X`. -/
theorem isPullback_canonical_of_comp_eq {Bl X Vv U B' V' W W' : AlgebraicSpaces B S hS}
    {f : X ⟶ Bl} {b : B' ⟶ Bl} {v : Vv ⟶ Bl} {u : U ⟶ X} {w : U ⟶ Vv} {v' : V' ⟶ Vv}
    {m : V' ⟶ B'} {pX : W ⟶ X} {pB' : W ⟶ B'} {qU : W' ⟶ U} {qV' : W' ⟶ V'}
    (sq : IsPullback pX pB' f b) (sq' : IsPullback qU qV' w v') (sqm : IsPullback v' m v b)
    (hcomm : u ≫ f = w ≫ v) (can : W' ⟶ W)
    (hcanS : can ≫ pX = qU ≫ u) (hcanB : can ≫ pB' = qV' ≫ m) :
    IsPullback can qU pX u :=
  .of_right (by rw [hcanB, hcomm]; exact sq'.flip.paste_horiz sqm.flip) hcanS sq.flip

/-- **Stacks 0863, part (2).**  Let `b : 𝔅' ⟶ 𝔅` be the blowup of `𝔅` in `Z`, let `u : U ⟶ X` and
`v : 𝒱 ⟶ 𝔅` be étale with `u ≫ f = w ≫ v`, and let `v' : 𝒱' ⟶ 𝒱` be the blowup of `𝒱` in the inverse
image of `Z`.  Then the strict transform `U'` of `U` is `X' ×_X U`, where `X'` is the strict
transform of `X`: there is an étale morphism `can : U ×_𝒱 𝒱' ⟶ X ×_𝔅 𝔅'` that makes `U ×_𝒱 𝒱'` the
fibre product of `X ×_𝔅 𝔅'` and `U` over `X`, and `U'` is the inverse image of `X'` under `can`. -/
@[stacks 0863 "part (2)"]
theorem exists_strictTransformSubfunctor_eq_preimage
    {Bl X Vv U B' V' : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS Bl.1} {b : B' ⟶ Bl} (hb : IsBlowupAlong B S hS Z b)
    {f : X ⟶ Bl} {v : Vv ⟶ Bl} (hv : IsEtale B S hS v.hom)
    {u : U ⟶ X} (hu : IsEtale B S hS u.hom) {w : U ⟶ Vv} (hcomm : u ≫ f = w ≫ v)
    {v' : V' ⟶ Vv} (hv' : IsBlowupAlong B S hS (preimageClosedSubspace v Z) v') :
    ∃ (m : V' ⟶ B') (can : strictTransformPullback B S hS w v' ⟶
        strictTransformPullback B S hS f b),
      IsPullback v' m v b ∧ IsEtale B S hS can.hom ∧
        can ≫ strictTransformPullbackToSource B S hS f b =
          strictTransformPullbackToSource B S hS w v' ≫ u ∧
        can ≫ strictTransformPullbackToBlowUp B S hS f b =
          strictTransformPullbackToBlowUp B S hS w v' ≫ m ∧
        IsPullback can (strictTransformPullbackToSource B S hS w v')
          (strictTransformPullbackToSource B S hS f b) u ∧
        strictTransformSubfunctor B S hS w v'
            (preimageClosedSubspace v' (preimageClosedSubspace v Z)).1 =
          (strictTransformSubfunctor B S hS f b
            (preimageClosedSubspace b Z).1).preimage can.hom := by
  obtain ⟨m, sqm, -, can, hcanS, hcanB, hcan⟩ :=
    isEtale_baseChange_blowup_of_isEtale hb hv hu hcomm hv'
      (AlgebraicSpaces.isPullback_fiberProduct B S hS f b)
      (AlgebraicSpaces.isPullback_fiberProduct B S hS w v')
  refine ⟨m, can, sqm, hcan, hcanS, hcanB,
    isPullback_canonical_of_comp_eq (AlgebraicSpaces.isPullback_fiberProduct B S hS f b)
      (AlgebraicSpaces.isPullback_fiberProduct B S hS w v') sqm hcomm can hcanS hcanB, ?_⟩
  exact strictTransformSubfunctor_eq_preimage_of_isEffectiveCartierDivisor B S hS f b
    (preimageClosedSubspace b Z) hb.isPullbackDefined w v' _ can hcan
    (exceptionalPreimageSet_eq_preimage_of_comp_eq B S hS f b _ w v' _ m can hcanB
      (range_pointsMap_preimage_exceptional sqm))

end AlgebraicGeometry.Space

end
