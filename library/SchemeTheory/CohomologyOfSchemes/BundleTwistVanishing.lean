/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/BundleTwistVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjFlat.Twists
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.AffineChartSections
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.FreeChart
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.InvertibleTwists
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic

/-!
# The affine opens that trivialize a finite locally free module

The affine opens on which a finite locally free module of rank `r` on a scheme is free form a basis
of the topology.

The higher direct images of the twists on a projective bundle are computed by
`ProjectiveBundleCohomology.isZero_rightDerivedPlus_pushforward_twist_of_ne` in
`DCAG.AlgebraicGeometry`.

## References

* [Stacks Project, Tag 01XX](https://stacks.math.columbia.edu/tag/01XX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry DirectSum
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveBundleVanishing

attribute [local instance] HasDerivedCategory.standard

/-! ### Degree-one generators from a local trivialization -/

section Generators

variable {S : Scheme.{u}} (E : S.Modules)

/-- A trivialization of a module over an open restricts to a trivialization over every smaller
open. -/
public def restrictIsoFreeOfLE {I : Type u} {U V : S.Opens} (h : V ≤ U)
    (e : E.restrict U.ι ≅ SheafOfModules.free.{u} I) :
    E.restrict V.ι ≅ SheafOfModules.free.{u} I :=
  ((Scheme.Modules.restrictFunctorCongr
        (show S.homOfLE h ≫ U.ι = V.ι by simp)).app E).symm ≪≫
    ((Scheme.Modules.restrictFunctorComp (S.homOfLE h) U.ι).app E) ≪≫
    (Scheme.Modules.restrictFunctor (S.homOfLE h)).mapIso e ≪≫
    (Scheme.Modules.restrictFreeIso (S.homOfLE h) I).symm

/-- **The affine opens trivializing a finite locally free module of rank `r` form a basis.**
Local freeness gives a trivializing neighbourhood of every point, the affine opens are a basis,
and a trivialization restricts to every smaller open. -/
public theorem isBasis_trivializing {r : ℕ}
    (hfree : Scheme.Modules.IsFiniteLocallyFreeOfRank E r) :
    Opens.IsBasis {V : S.Opens | IsAffineOpen V ∧
      Nonempty (E.restrict V.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin r)))} := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hxU
  obtain ⟨W, hxW, ⟨e⟩⟩ := hfree x
  have hmem : x ∈ U ⊓ W := ⟨hxU, hxW⟩
  obtain ⟨V, hVmem, hxV, hVle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens) hmem
  exact ⟨V, ⟨hVmem, ⟨restrictIsoFreeOfLE E (hVle.trans inf_le_right) e⟩⟩, hxV,
    hVle.trans inf_le_left⟩

end Generators

end DCAG.AlgebraicGeometry.ProjectiveBundleVanishing

end
