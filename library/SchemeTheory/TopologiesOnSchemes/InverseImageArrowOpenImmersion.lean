/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/InverseImageArrowOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import SchemeTheory.TopologiesOnSchemes.InverseImageArrow

/-!
# Open immersions and the inverse image of the structure sheaf

For a morphism `h : X ⟶ T` of ringed spaces and an open immersion `ι : U ⟶ X`, the morphism `(U, (ι
≫ h)⁻¹𝒪_T) ⟶ (X, h⁻¹𝒪_T)` is an open immersion.

## Main definitions

* `AlgebraicGeometry.RingedSpace.openImmersionLift`: the lift of a morphism of ringed spaces through
  an open immersion.

## Main results

* `AlgebraicGeometry.RingedSpace.isOpenImmersion_inverseImageArrowMap`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The stalk map of a composite of morphisms of ringed spaces. -/
private theorem stalkMap_hom_comp {P Q R : RingedSpace.{u, u}} (f : P ⟶ Q) (g : Q ⟶ R) (x : P) :
    (f ≫ g).hom.stalkMap x = g.hom.stalkMap (f.hom.base x) ≫ f.hom.stalkMap x :=
  PresheafedSpace.stalkMap.comp f.hom g.hom x

/-- A morphism of arrows of ringed spaces that is an open immersion on sources and an isomorphism on
targets gives an open immersion of the ringed spaces `(X, h⁻¹𝒪_T)`. -/
theorem isOpenImmersion_inverseImageArrowMap {a b : Arrow RingedSpace.{u, u}} (w : a ⟶ b)
    [SheafedSpace.IsOpenImmersion w.left] [IsIso w.right] :
    SheafedSpace.IsOpenImmersion (inverseImageArrowMap w) := by
  have hfac := inverseImageArrowMap_comp_projection w
  have : ∀ x, IsIso ((inverseImageArrowMap w).hom.stalkMap x) := by
    intro x
    have h1 : IsIso ((inverseImageProjection a.right a.hom.hom.base ≫ w.right).hom.stalkMap x) := by
      rw [stalkMap_hom_comp]
      have h2 : IsIso w.right.hom := (SheafedSpace.forgetToPresheafedSpace.map_isIso w.right)
      have h3 := isIso_stalkMap_inverseImageProjection a.right a.hom.hom.base x
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (PresheafedSpace.stalkMap.isIso w.right.hom _) h3
    rw [← hfac, stalkMap_hom_comp] at h1
    have := isIso_stalkMap_inverseImageProjection b.right b.hom.hom.base
      ((inverseImageArrowMap w).hom.base x)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ this h1
  exact SheafedSpace.IsOpenImmersion.of_stalk_iso _
    (PresheafedSpace.IsOpenImmersion.base_open (f := w.left.hom))

/-- The lift of `g` through an open immersion `f` whose range contains that of `g`. -/
def openImmersionLift {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Z) [SheafedSpace.IsOpenImmersion f]
    (g : Y ⟶ Z) (H : Set.range g.hom.base ⊆ Set.range f.hom.base) : Y ⟶ X :=
  InducedCategory.homMk (PresheafedSpace.IsOpenImmersion.lift f.hom g.hom H)

/-- The lift `openImmersionLift f g H`, followed by `f`, is `g`. -/
@[reassoc (attr := simp)]
theorem openImmersionLift_fac {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Z)
    [SheafedSpace.IsOpenImmersion f] (g : Y ⟶ Z)
    (H : Set.range g.hom.base ⊆ Set.range f.hom.base) : openImmersionLift f g H ≫ f = g :=
  InducedCategory.hom_ext (PresheafedSpace.IsOpenImmersion.lift_fac f.hom g.hom H)

end AlgebraicGeometry.RingedSpace
