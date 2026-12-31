/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/Untwisting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import SchemeTheory.CohomologyOfSchemes.SchemeOpenRestriction.Basic
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic

/-!
# Multiplication by a power of a section on cohomology

## Main results

* `DCAG.Cohomology.Untwisting.nonvanishingOpen_eq_trivialize`: the two definitions of the open set
  `X_s` where a section `s` does not vanish agree.
* `DCAG.Cohomology.Untwisting.isIso_hfunctor_map_sectionPowerAction`: Let `s` be a global section of
  an invertible module `L` and `W` an open subset of `X_s`. Multiplication by `sⁿ` is an isomorphism
  of `H^p(W, F)` with `H^p(W, F ⊗ L^{⊗ n})`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules

universe u

namespace DCAG.Cohomology.Untwisting

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- The module `L` is invertible over the structure sheaf in the form that
`DCAG.NonvanishingTrivialize` uses. -/
local instance isInvertibleSheafObj :
    IsInvertible (SheafedSpace.sheaf X.toRingedSpace).obj
      (_root_.structureSheaf X.toRingedSpace.sheaf).property L := ‹_›

/-- The module `L` is invertible in the sense of `DCAG.SheafOfModules.IsInvertible`. -/
local instance isInvertibleAlgebraicGeometry :
    DCAG.SheafOfModules.IsInvertible
      (SheafedSpace.sheaf X.toRingedSpace).obj
      (_root_.structureSheaf X.toRingedSpace.sheaf).property L := ‹_›

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

/-- The functor `- ⊗ L` is an equivalence, over the structure sheaf in the form that
`DCAG.NonvanishingTrivialize` uses. -/
local instance tensorRightEquivalenceSheafObj :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
      ⟨(SheafedSpace.sheaf X.toRingedSpace).obj,
        Presheaf.isSheaf_of_isSheaf_comp _ ((SheafedSpace.sheaf X.toRingedSpace).obj)
          (forget₂ CommRingCat RingCat)
          ((_root_.structureSheaf X.toRingedSpace.sheaf).property)⟩).flip.obj (L))).IsEquivalence :=
  TensorPower.isEquivalence_tensorRightFunctor (SheafedSpace.sheaf X.toRingedSpace).obj
    (_root_.structureSheaf X.toRingedSpace.sheaf).property L

/-- The two definitions of the open set `X_s` where a section `s` does not vanish agree. -/
theorem nonvanishingOpen_eq_trivialize (s : L.sections) :
    nonvanishingOpen L s = DCAG.NonvanishingTrivialize.nonvanishingOpen X.toRingedSpace L s :=
  Opens.ext ((DCAG.NonvanishingSpelling.stalkNonvanishingLocus_eq X L s).trans
    (DCAG.NonvanishingSpelling.nonvanishingLocus_eq X L s).symm)

/-- Let `s` be a global section of an invertible module `L` and `W` an open subset of `X_s`.
Multiplication by `sⁿ` is an isomorphism of `H^p(W, F)` with `H^p(W, F ⊗ L^{⊗ n})`. -/
theorem isIso_hfunctor_map_sectionPowerAction (s : L.sections) (F : X.Modules) (n : ℕ)
    (W : X.Opens) (hW : W ≤ nonvanishingOpen L s) (p : ℕ) :
    IsIso ((Hfunctor X.ringCatSheaf W p).map
      (sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L F (n : ℤ)
        (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n))) := by
  refine DCAG.Cohomology.SchemeOpenRestriction.isIso_hfunctor_map_of_bijective_app W p _
    fun V hV ↦ ?_
  exact DCAG.InverseSection.bijective_sectionPowerAction_app X.toRingedSpace L s
    (hV.trans (nonvanishingOpen_eq_trivialize X L s ▸ hW)) F n

end DCAG.Cohomology.Untwisting

end
