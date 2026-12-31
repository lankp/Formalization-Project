/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperClosedSubset.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ClosedImmersionLocalCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import Preliminaries.Tags.StacksAttribute

/-!
# Closed subsets of an algebraic space proper over a base

A closed subset of a closed subset that is proper over the base is proper over the base.

## References

* [Stacks Project, Tag 0CZC](https://stacks.math.columbia.edu/tag/0CZC)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZE](https://stacks.math.columbia.edu/tag/0CZE)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Monotonicity of the reduced closed subspace -/

section Monotone

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}

/-- A smaller subscheme has a smaller functor of points. -/
theorem subschemePoints_mono (Z₁ Z₂ : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (h : Z₁ ≤ Z₂) : subschemePoints B S hS Z₁ ≤ subschemePoints B S hS Z₂ := by
  intro T x hx
  rw [mem_subschemePoints_iff] at hx ⊢
  exact Subobject.factors_of_le _ h hx

/-- A smaller subscheme of a chart cuts out a smaller subfunctor of `X`. -/
theorem invariantSubspace_mono (φ : yoneda.obj U ⟶ X)
    (Z₁ Z₂ : Subobject ((BigFppfOver.toScheme B S hS).obj U)) (h : Z₁ ≤ Z₂) :
    invariantSubspace B S hS φ Z₁ ≤ invariantSubspace B S hS φ Z₂ := by
  intro T x hx T' g f hf
  exact subschemePoints_mono B S hS Z₁ Z₂ h _ (hx T' g f hf)

/-- A smaller closed set of points of `X` has a smaller reduced induced closed subscheme in a chart.
-/
theorem atlasReducedSubscheme_mono (φ : yoneda.obj U ⟶ X) (T' T : Set (points B S hS X))
    (hT' : _root_.IsClosed T') (hT : _root_.IsClosed T) (hsub : T' ⊆ T) :
    atlasReducedSubscheme B S hS φ T' hT' ≤ atlasReducedSubscheme B S hS φ T hT := by
  have hpt : atlasPointSet B S hS φ T' ⊆ atlasPointSet B S hS φ T := fun _ hx ↦ hsub hx
  have hid : atlasVanishingIdeal B S hS φ T hT ≤ atlasVanishingIdeal B S hS φ T' hT' :=
    Scheme.IdealSheafData.vanishingIdeal_antimono hpt
  exact Subobject.mk_le_mk_of_comm (Scheme.IdealSheafData.inclusion hid)
    (Scheme.IdealSheafData.inclusion_subschemeι hid)

/-- A smaller closed set of points of `X` has a smaller reduced closed subspace. -/
theorem reducedClosedSubspace_mono (hX : IsAlgebraicSpace B S hS X)
    (T' T : Set (points B S hS X)) (hT' : _root_.IsClosed T') (hT : _root_.IsClosed T)
    (hsub : T' ⊆ T) :
    reducedClosedSubspace B S hS X hX T' hT' ≤ reducedClosedSubspace B S hS X hX T hT :=
  invariantSubspace_mono B S hS _ _ _
    (atlasReducedSubscheme_mono B S hS _ T' T hT' hT hsub)

end Monotone

/-! ### Closed subsets proper over the base -/

section ProperOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The inclusion of a closed subspace of `X` into a larger subfunctor of `X` is a closed immersion.
-/
theorem isClosedImmersion_homOfLe' {W Z : Subfunctor X}
    (hW : IsClosedImmersion B S hS W.ι) (hle : W ≤ Z) :
    IsClosedImmersion B S hS (Subfunctor.homOfLe hle) := by
  let P := MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  have : (MorphismProperty.presheaf P).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange P
  have hsq : CommSq (𝟙 W.toFunctor) (Subfunctor.homOfLe hle) W.ι Z.ι := ⟨by simp⟩
  exact (MorphismProperty.presheaf P).of_isPullback
    (IsPullback.of_horiz_isIso_mono hsq) hW

/-- A closed subset of a closed subset that is proper over the base is proper over the base. -/
@[stacks 0CZE]
theorem isProperOver_of_subset (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (T' T : Set (points B S hS X)) (hT' : _root_.IsClosed T') (hT : _root_.IsClosed T)
    (hsub : T' ⊆ T) (hproper : IsProperOver B S hS hX hY f hf T hT) :
    IsProperOver B S hS hX hY f hf T' hT' := by
  have hle := reducedClosedSubspace_mono B S hS hX T' T hT' hT hsub
  have hci : IsClosedImmersion B S hS (Subfunctor.homOfLe hle) :=
    isClosedImmersion_homOfLe' B S hS
      (isClosedImmersion_ι_reducedClosedSubspace B S hS hX T' hT') hle
  have hgp := isProper_of_isClosedImmersion B S hS
    (isAlgebraicSpace_reducedClosedSubspace B S hS X hX T' hT')
    (isAlgebraicSpace_reducedClosedSubspace B S hS X hX T hT) (Subfunctor.homOfLe hle) hci
  have hcomp := isProper_comp' B S hS (Subfunctor.homOfLe hle)
    ((reducedClosedSubspace B S hS X hX T hT).ι ≫ f)
    (isAlgebraicSpace_reducedClosedSubspace B S hS X hX T hT) hY hgp hproper
  change IsProper B S hS _
  simpa only [← Category.assoc, Subfunctor.homOfLe_ι] using hcomp

end ProperOver

end AlgebraicGeometry.Space

end
