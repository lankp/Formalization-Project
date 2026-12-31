/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SigmaMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ProperCoproduct

/-!
# Coproducts and properties local on the target

* `AlgebraicGeometry.IsZariskiLocalAtTarget.sigmaMap`: for a property of morphisms of schemes that
  is Zariski local on the target, the coproduct of a finite family of morphisms with the property
  has the property. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.IsZariskiLocalAtTarget

/-- For a property of morphisms of schemes that is Zariski local on the target, the morphism of
coproducts of a finite family of morphisms with the property has the property. -/
theorem sigmaMap {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P] {ι : Type v}
    [Finite ι] {X Y : ι → Scheme.{u}} (g : ∀ j, X j ⟶ Y j) (hg : ∀ j, P (g j)) :
    P (Limits.Sigma.map g) := by
  refine IsZariskiLocalAtTarget.of_openCover (P := P) (sigmaOpenCover Y) fun j => ?_
  have h : P (pullback.snd (Limits.Sigma.map g) (Sigma.ι Y j)) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso P
        (isPullback_sigmaMap g j).isoPullback.hom,
      (isPullback_sigmaMap g j).isoPullback_hom_snd]
    exact hg j
  exact h

end AlgebraicGeometry.IsZariskiLocalAtTarget

end
