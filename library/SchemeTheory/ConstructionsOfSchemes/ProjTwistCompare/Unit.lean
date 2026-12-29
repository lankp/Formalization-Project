/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCompare/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The unit of the graded twisting algebra, and its compatibility with the comparison maps

The degree-zero twist `𝒪_{Proj 𝒮}(0)` is the sheaf associated to the ring with its grading
extended to `ℤ` by zero, so a section of the structure sheaf is a section of it: a homogeneous
fraction `a / s` of equal degrees has numerator homogeneous of the right degree for the
degree-zero twist. That inclusion is the unit of the graded algebra `⨁_n 𝒪(n)`, and the
comparison maps `θ` of `SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist` respect it.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistCompare.unitSection`: a section of the structure sheaf read
  as a section of the degree-zero twist.
* `DCAG.AlgebraicGeometry.ProjTwistCompare.twistUnitMap`: the unit
  `𝒪_{Proj 𝒮} ⟶ 𝒪_{Proj 𝒮}(0)`.

## Implementation notes

The unit is built with `PresheafOfModules.homMk`, as `θ` is: the module structures involved are
not found by instance search if the `app` is written as a `ModuleCat.ofHom` of a structure
literal.

The unit law is stated in the adjoint form, as a morphism into the pushforward of a
restriction, where both sides are concrete families of homogeneous fractions, rather than as an
equality of morphisms out of `𝒪_{U(ψ)}` written with `SheafOfModules.pullbackObjUnitToUnit`.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain

namespace DCAG.AlgebraicGeometry.ProjTwistCompare

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

section one

variable {S : Type u} {ρ : Type w} [CommRing S] [SetLike ρ S] [AddSubgroupClass ρ S]
  (𝒮 : ℕ → ρ) [GradedRing 𝒮]

/-- A section of the structure sheaf, read as a section of the degree-zero twist: its value at
each point is a homogeneous fraction of equal degrees, whose numerator is homogeneous of the
degree the degree-zero twist asks for. -/
public def unitSection (U : (AlgebraicGeometry.Proj 𝒮).Opens)
    (r : Γ(AlgebraicGeometry.Proj 𝒮, U)) : (twistingSheaf 𝒮 0).val.obj (.op U) := by
  refine ⟨fun x => (r.1 x).val, fun x => ?_⟩
  obtain ⟨V, hxV, iV, k, num, den, hden, hw⟩ := r.2 x
  refine ⟨V, hxV, iV, k, num.1, den.1, ?_, den.2, hden, ?_⟩
  · simp [num.2]
  · intro y
    have hwy : r.1 (iV y) = HomogeneousLocalization.mk ⟨k, num, den, hden y⟩ := hw y
    change (r.1 (iV y)).val = LocalizedModule.mk num.1 ⟨den.1, hden y⟩
    rw [hwy]
    rfl

/-- The unit of the graded twisting algebra on the underlying presheaves of abelian groups. -/
public def unitPresheafMap :
    (SheafOfModules.unit (AlgebraicGeometry.Proj 𝒮).ringCatSheaf).val.presheaf ⟶
      (twistingSheaf 𝒮 0).val.presheaf where
  app U := AddCommGrpCat.ofHom
    { toFun := unitSection 𝒮 U.unop
      map_zero' := Subtype.ext (funext fun _ => HomogeneousLocalization.val_zero)
      map_add' := fun _ _ => Subtype.ext (funext fun _ =>
        HomogeneousLocalization.val_add _ _) }
  naturality := by
    intro U V f
    ext a
    exact Subtype.ext (funext fun _ => rfl)

/-- **The unit of the graded twisting algebra**: the structure sheaf included into its own
degree-zero twist. -/
public def twistUnitMap :
    SheafOfModules.unit (AlgebraicGeometry.Proj 𝒮).ringCatSheaf ⟶ twistingSheaf 𝒮 0 :=
  ⟨PresheafOfModules.homMk (unitPresheafMap 𝒮) (fun _ _ _ =>
    Subtype.ext (funext fun _ => HomogeneousLocalization.val_mul _ _))⟩

end one

end DCAG.AlgebraicGeometry.ProjTwistCompare

end
