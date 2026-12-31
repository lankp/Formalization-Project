/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformExceptionalPreimage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformSpaceEtaleRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPoint

/-!
# The points over the exceptional divisor and composition

## Main results

* `AlgebraicGeometry.Space.exceptionalPreimageSet_comp_eq_preimage`: for morphisms `g : X ⟶ Y` and
  `f : Y ⟶ A`, the points of `X ×_A A'` over `E ⊆ A'` are the inverse image of those of `Y ×_A A'`.

## References

* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)


variable {A X Y A' : AlgebraicSpaces B S hS} (g : X ⟶ Y) (f : Y ⟶ A) (b : A' ⟶ A)

/-- The points of `X ×_A A'` over `E ⊆ A'` are the inverse image under `X ×_A A' ⟶ Y ×_A A'` of the
points of `Y ×_A A'` over `E`. -/
theorem exceptionalPreimageSet_comp_eq_preimage (E : Subfunctor A'.1) :
    exceptionalPreimageSet B S hS (g ≫ f) b E =
      pointsMap B S hS (strictTransformPullback B S hS (g ≫ f) b).1
          (strictTransformPullbackMap B S hS g f b).hom ⁻¹'
        exceptionalPreimageSet B S hS f b E := by
  have hw : (strictTransformPullbackMap B S hS g f b).hom ≫
      (strictTransformPullbackToBlowUp B S hS f b).hom =
      (strictTransformPullbackToBlowUp B S hS (g ≫ f) b).hom :=
    congrArg (fun m : strictTransformPullback B S hS (g ≫ f) b ⟶ A' ↦ m.hom)
      (strictTransformPullbackMap_toBlowUp B S hS g f b)
  rw [exceptionalPreimageSet_eq_preimage, exceptionalPreimageSet_eq_preimage,
    ← Set.preimage_comp, ← pointsMap_comp, hw]

end AlgebraicGeometry.Space

end
