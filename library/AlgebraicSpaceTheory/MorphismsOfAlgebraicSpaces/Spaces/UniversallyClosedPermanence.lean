/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UniversallyClosedPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion

/-!
# Cancellation for universally closed morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isClosed_of_universallyClosed`: universally closed morphisms are closed.
* `AlgebraicGeometry.Space.universallyClosed_of_comp_of_isSeparated`,
  `AlgebraicGeometry.Space.isClosed_range_of_comp_of_isSeparated`: **Stacks 04NX, (1)**, if `f ≫ g`
  is universally closed and `g` is separated, then `f` is universally closed and its image is
  closed.

## References

* [Stacks Project, Tag 04NX](https://stacks.math.columbia.edu/tag/04NX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A universally closed morphism of algebraic spaces is closed. -/
theorem isClosed_of_universallyClosed {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : UniversallyClosed B S hS f) :
    IsClosedMorphism B S hS f :=
  isClosedMap_pointsMap_of_pullback_fst_id B S hS f (hf Y hY (𝟙 Y))

/-- **Stacks 04NX, (1).** If `f ≫ g` is universally closed and `g` is separated, then `f` is
universally closed. -/
@[stacks 04NX "part (1): universal closedness", ega "II 5.4.9" "5.4.3 univ. closed"]
theorem universallyClosed_of_comp_of_isSeparated {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : UniversallyClosed B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    UniversallyClosed B S hS f := by
  intro T hT t
  have hQ : IsAlgebraicSpace B S hS (pullback t f) :=
    isAlgebraicSpace_pullback B S hS t f hT hX hY
  have hP : IsAlgebraicSpace B S hS (pullback (t ≫ g) (f ≫ g)) :=
    isAlgebraicSpace_pullback B S hS (t ≫ g) (f ≫ g) hT hX hZ
  have hmc : IsClosedMorphism B S hS (pullback.mapDesc t f g) :=
    isClosed_of_universallyClosed B S hS hP _
      (universallyClosed_of_isClosedImmersion B S hS hQ hP _
        (isClosedImmersion_mapDesc B S hS t f g hg))
  have hcomp := IsClosedMorphism.comp B S hS (hfg T hT (t ≫ g)) hmc
  have hfactor : pullback.mapDesc t f g ≫ pullback.fst (t ≫ g) (f ≫ g) =
      pullback.fst t f := by
    simp [pullback.mapDesc, pullback.map]
  rwa [hfactor] at hcomp

/-- **Stacks 04NX, (1).** If `f ≫ g` is universally closed and `g` is separated, then the image of
`f` on points is closed. -/
@[stacks 04NX "part (1): closed image"]
theorem isClosed_range_of_comp_of_isSeparated {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : UniversallyClosed B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    _root_.IsClosed (Set.range (pointsMap B S hS X f)) :=
  (isClosed_of_universallyClosed B S hS hY f
    (universallyClosed_of_comp_of_isSeparated B S hS hX hY hZ f g hfg hg)).isClosed_range

end AlgebraicGeometry.Space

end
