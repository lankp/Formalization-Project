/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SeparatedMorphismDiagonalDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedImmersionMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DiagonalLocallyOfFiniteType
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import SchemeTheory.EtaleMorphismsOfSchemes.UniversallyInjectiveUnramified.ClosedImmersion
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Monomorphism

/-!
# Descent of separated morphisms in a limit of algebraic spaces

Let `B = lim B_i` be a directed limit of algebraic spaces with affine transition morphisms, and
`f₀ : X₀ ⟶ Y₀` a morphism of quasi-compact and quasi-separated algebraic spaces over a stage `B₀`.
If the base change of `f₀` to `B` is separated, so is its base change to some `B_i`.

## Main results

* `exists_isSeparated_mapAt_of_siteContainsBaseChangeLimits`, in the namespace
  `AlgebraicGeometry.Space.MorphismDescentSituation`

## References

* [Stacks Project, Tag 0851](https://stacks.math.columbia.edu/tag/0851)
* [Stacks Project, Tag 0850](https://stacks.math.columbia.edu/tag/0850)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `F : Z₁ ×_{Z₀} X₀ ⟶ Z₁ ×_{Z₀} Y₀` be the base change of `f : X₀ ⟶ Y₀` along `t : Z₁ ⟶ Z₀`.
The base change along `t` of the diagonal of `f` is a closed immersion if and only if `F` is
separated. -/
private theorem isClosedImmersion_baseChange_diagonal_iff
    {X₀ Y₀ Z₀ Z₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : X₀ ⟶ Z₀) (b : Y₀ ⟶ Z₀) (t : Z₁ ⟶ Z₀)
    (f : X₀ ⟶ Y₀) (hfb : f ≫ b = a) (F : pullback t a ⟶ pullback t b)
    (hFfst : F ≫ pullback.fst t b = pullback.fst t a)
    (hFsnd : F ≫ pullback.snd t b = pullback.snd t a ≫ f) :
    IsClosedImmersion B S hS (pullback.lift (pullback.fst t a)
        (pullback.snd t a ≫ pullback.diagonal f) (by simp [pullback.condition]) :
      pullback t a ⟶ pullback t (pullback.fst f f ≫ a)) ↔ IsSeparated B S hS F := by
  obtain ⟨e, _, he⟩ :=
    exists_isIso_diagonal_comp_eq_baseChange_diagonal B S hS a b t f hfb F hFfst hFsnd
  rw [← he]
  exact MorphismProperty.cancel_right_of_respectsIso _ _ _

/-- Let the limits of the affine charts of the `B_i` lie in the site.  If the base change of `f₀` to
`B = lim B_i` is separated, so is its base change to some `B_i`. -/
theorem MorphismDescentSituation.exists_isSeparated_mapAt_of_siteContainsBaseChangeLimits
    {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    (D : MorphismDescentSituation B S hS I)
    (hconv : SiteContainsBaseChangeLimits B S hS D.base) (hf : IsSeparated B S hS D.mapLimit) :
    ∃ (i : I) (hi : D.initial ≤ i), IsSeparated B S hS (D.mapAt i hi) := by
  obtain ⟨i, hi, h⟩ := D.diagonal.exists_isClosedImmersion_mapAt_of_siteContainsBaseChangeLimits
    hconv ((isClosedImmersion_baseChange_diagonal_iff D.sourceToBase D.targetToBase _ D.map₀
      D.map₀_over D.mapLimit D.mapLimit_fst D.mapLimit_snd).2 hf)
    (isLocallyOfFiniteType_pullback_diagonal B S hS D.source₀_isAlgebraicSpace D.map₀)
  exact ⟨i, hi, (isClosedImmersion_baseChange_diagonal_iff D.sourceToBase D.targetToBase _ D.map₀
    D.map₀_over (D.mapAt i hi) (D.mapAt_fst i hi) (D.mapAt_snd i hi)).1 h⟩

end AlgebraicGeometry.Space
