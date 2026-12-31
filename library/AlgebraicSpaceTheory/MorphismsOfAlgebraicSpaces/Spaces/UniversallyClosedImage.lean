/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UniversallyClosedImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import Preliminaries.Tags.StacksAttribute

/-!
# Universally closed morphisms and surjections

Let `X ⟶ Y` be a surjective morphism of algebraic spaces over `Z`. If `X` is universally closed over
`Z`, then so is `Y`.

## References

* [Stacks Project, Tag 03GN](https://stacks.math.columbia.edu/tag/03GN)
* [Stacks Project, Tag 03ME](https://stacks.math.columbia.edu/tag/03ME)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 08AJ](https://stacks.math.columbia.edu/tag/08AJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : X ⟶ Y` be surjective on points and let `f ≫ g` be closed on points. Then `g` is closed
on points. -/
theorem isClosedMap_pointsMap_of_surjective_comp
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Function.Surjective (pointsMap B S hS X f))
    (hfg : IsClosedMap (pointsMap B S hS X (f ≫ g))) :
    IsClosedMap (pointsMap B S hS Y g) := by
  intro K hK
  have himg : pointsMap B S hS Y g '' K
      = pointsMap B S hS X (f ≫ g) '' (pointsMap B S hS X f ⁻¹' K) := by
    rw [pointsMap_comp, Set.image_comp, Set.image_preimage_eq K hf]
  rw [himg]
  exact hfg _ (hK.preimage (continuous_pointsMap B S hS f))

/-- Let `X ⟶ Y` be a surjective morphism of algebraic spaces over `Z`. If `X ⟶ Z` is universally
closed, then so is `Y ⟶ Z`. -/
@[stacks 08AJ "first assertion: universal closedness"]
theorem universallyClosed_of_isSurjective {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (p : X ⟶ Z) (q : Y ⟶ Z)
    (hcomm : f ≫ q = p) (hf : IsSurjective B S hS f)
    (hp : UniversallyClosed B S hS p) :
    UniversallyClosed B S hS q := by
  subst hcomm
  intro T hT t
  have hm : Function.Surjective
      (pointsMap B S hS (pullback (pullback.snd t q) f) (pullback.fst (pullback.snd t q) f)) :=
    surjective_pointsMap_of_isPullback B S hS (IsPullback.of_hasPullback _ _).flip hf
  refine isClosedMap_pointsMap_of_surjective_comp B S hS _ (pullback.fst t q) hm ?_
  exact isClosedMap_pointsMap_of_comp_isIso B S hS (pullbackLeftPullbackSndIso t q f).hom
    (pullbackLeftPullbackSndIso_hom_fst t q f) (hp T hT t)

end AlgebraicGeometry.Space

end
