/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCompare/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist

/-!
# The unit of the graded twisting algebra, and its compatibility with the comparison maps

A section of the structure sheaf of `Proj 𝒮` is a section of the twist `𝒪(0)`. This is the unit of
the graded algebra `⨁_n 𝒪(n)`, and the comparison maps `θ` of twists respect it.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistCompare.unitSection`: A section of the structure sheaf as a
  section of the twist `𝒪(0)`.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistUnitMap`: The unit of the graded twisting algebra:
  the structure sheaf included into its own degree-zero twist.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjTwistCompare

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

section one

variable {S : Type u} {ρ : Type w} [CommRing S] [SetLike ρ S] [AddSubgroupClass ρ S]
  (𝒮 : ℕ → ρ) [GradedRing 𝒮]

/-- A section of the structure sheaf as a section of the twist `𝒪(0)`. -/
def unitSection (U : (AlgebraicGeometry.Proj 𝒮).Opens)
    (r : Γ(AlgebraicGeometry.Proj 𝒮, U)) : (twistingSheaf 𝒮 0).val.obj (.op U) := by
  refine ⟨fun x ↦ (r.1 x).val, fun x ↦ ?_⟩
  obtain ⟨V, hxV, iV, k, num, den, hden, hw⟩ := r.2 x
  refine ⟨V, hxV, iV, k, num.1, den.1, ?_, den.2, hden, ?_⟩
  · simp [num.2]
  · intro y
    have hwy : r.1 (iV y) = HomogeneousLocalization.mk ⟨k, num, den, hden y⟩ := hw y
    change (r.1 (iV y)).val = LocalizedModule.mk num.1 ⟨den.1, hden y⟩
    exact congrArg HomogeneousLocalization.val hwy

/-- The unit of the graded twisting algebra on the underlying presheaves of abelian groups. -/
def unitPresheafMap :
    (SheafOfModules.unit (AlgebraicGeometry.Proj 𝒮).ringCatSheaf).val.presheaf ⟶
      (twistingSheaf 𝒮 0).val.presheaf where
  app U := AddCommGrpCat.ofHom
    { toFun := unitSection 𝒮 U.unop
      map_zero' := Subtype.ext (funext fun _ ↦ HomogeneousLocalization.val_zero)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦
        HomogeneousLocalization.val_add _ _) }
  naturality := by
    intro U V f
    ext a
    exact Subtype.ext (funext fun _ ↦ rfl)

/-- The unit of the graded twisting algebra: the structure sheaf included into its own degree-zero
twist. -/
def twistUnitMap :
    SheafOfModules.unit (AlgebraicGeometry.Proj 𝒮).ringCatSheaf ⟶ twistingSheaf 𝒮 0 :=
  ⟨PresheafOfModules.homMk (unitPresheafMap 𝒮) (fun _ _ _ ↦
    Subtype.ext (funext fun _ ↦ HomogeneousLocalization.val_mul _ _))⟩

end one

end DCAG.AlgebraicGeometry.ProjTwistCompare
