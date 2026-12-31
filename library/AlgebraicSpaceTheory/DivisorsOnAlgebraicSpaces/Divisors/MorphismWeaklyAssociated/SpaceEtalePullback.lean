/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/MorphismWeaklyAssociated/SpaceEtalePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact

/-!
# Semilinear maps out of the stalk of a sheaf of modules

## Main results

* `DCAG.semilinear_of_semilinear_moduleStalkLargeGerm`: an additive map out of the stalk of a sheaf
  of modules that is semilinear on germs is semilinear.
* The stalk of the structure sheaf of an algebraic space at a geometric point is a local ring.

## References

* [Stacks Project, Tag 0CUU](https://stacks.math.columbia.edu/tag/0CUU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m v w t

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-- An element of the stalk of the structure sheaf and an element of the stalk of a sheaf of modules
are germs of sections over one neighbourhood of the point. -/
theorem exists_moduleStalkLargeGerm_representatives
    (F : SheafOfModules.{m} (commRingSheafToRingSheaf O))
    (r : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj) (z : moduleStalkLarge.{m} p O F) :
    ∃ (U : C) (x : p.fiber.obj U) (a : (commRingSheafToRingSheaf O).obj.obj (op U))
      (s : F.val.obj (op U)),
      p.toPresheafFiber U x O.obj a = r ∧ moduleStalkLargeGerm p O F U x s = z := by
  obtain ⟨U₁, x₁, a₀, ha₀⟩ := p.toPresheafFiber_jointly_surjective (P := O.obj) r
  obtain ⟨U₂, x₂, s₀, hs₀⟩ := moduleStalkLargeGerm_jointly_surjective p O F z
  obtain ⟨V, η, g₁, g₂, hg₁, hg₂⟩ := exists_common_neighborhood₂ p
    (fun _ : Unit ↦ U₁) (fun _ : Unit ↦ U₂) (fun _ ↦ x₁) (fun _ ↦ x₂)
  refine ⟨V, η, O.obj.map (g₁ ()).op a₀, (F.val.map (g₂ ()).op).hom s₀, ?_, ?_⟩
  · rwa [p.toPresheafFiber_w_apply, hg₁ ()]
  · rwa [moduleStalkLargeGerm_w, hg₂ ()]

/-- An additive map out of the stalk of a sheaf of modules that is semilinear on germs is
semilinear. -/
theorem semilinear_of_semilinear_moduleStalkLargeGerm
    (F : SheafOfModules.{m} (commRingSheafToRingSheaf O))
    {R' : Type*} [Ring R'] {M' : Type*} [AddCommGroup M'] [Module R' M']
    (e : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj →+* R')
    (φ : moduleStalkLarge.{m} p O F →+ M')
    (h : ∀ (U : C) (x : p.fiber.obj U)
      (a : (commRingSheafToRingSheaf O).obj.obj (op U)) (s : F.val.obj (op U)),
      φ (p.toPresheafFiber U x O.obj a • moduleStalkLargeGerm p O F U x s) =
        e (p.toPresheafFiber U x O.obj a) • φ (moduleStalkLargeGerm p O F U x s))
    (r : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj)
    (z : moduleStalkLarge.{m} p O F) :
    φ (r • z) = e r • φ z := by
  obtain ⟨U, x, a, s, ha, hs⟩ := exists_moduleStalkLargeGerm_representatives p O F r z
  subst ha hs
  exact h U x a s

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The stalk of the structure sheaf of an algebraic space at the point of the small étale site
given by a geometric point is a local ring. -/
instance instIsLocalRingPresheafFiberStructureSheaf (X : AlgebraicSpaces B S hS)
    (xbar : GeometricPoint B S hS X.1) :
    IsLocalRing (((etaleSitePoint B S hS X.1 xbar X.2).presheafFiber
      (A := CommRingCat.{u})).obj (smallEtaleRingedTopos B S hS X).O.obj) :=
  isLocalRing_presheafFiber_structurePresheaf B S hS X.1 xbar X.2

end AlgebraicGeometry.Space

end
