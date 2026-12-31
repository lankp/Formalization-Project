/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionPowerCohomology/CokernelSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.MayerVietorisStep
public import SchemeTheory.Divisors.DenominatorSupport

/-!
# The support of the cokernel of multiplication by a power of a section

Let `s` be a global section of an invertible module `L` on a scheme and `X_s` the open set where it
does not vanish.

## Main results

* `DCAG.Cohomology.TwistedLocalizationMap.bijective_twistHom_app`: multiplication by `sⁿ` is
  bijective from the sections of `F` to those of `F ⊗ L^{⊗ n}` over an open subset of `X_s`.
* `DCAG.Cohomology.TwistedLocalizationMap.supp_cokernel_twistHom_subset_compl`: the support of its
  cokernel does not meet `X_s`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules

universe u

namespace DCAG.Cohomology.TwistedLocalizationMap

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

/-- Multiplication by `sⁿ` is bijective from the sections of `F` to those of `F ⊗ L^{⊗ n}` over an
open subset of `X_s`. -/
theorem bijective_twistHom_app (s : L.sections) (F : X.Modules) (n : ℕ) {W : X.Opens}
    (hW : W ≤ nonvanishingOpen L s) :
    Function.Bijective fun t : F.val.obj (op W) ↦ (twistHom X L s F n).val.app (op W) t := by
  have hsheafObj : IsInvertible (SheafedSpace.sheaf X.toRingedSpace).obj
      (_root_.structureSheaf X.toRingedSpace.sheaf).property L := ‹_›
  have : DCAG.SheafOfModules.IsInvertible
      (SheafedSpace.sheaf X.toRingedSpace).obj
      (_root_.structureSheaf X.toRingedSpace.sheaf).property L := hsheafObj
  have : (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
      ⟨(SheafedSpace.sheaf X.toRingedSpace).obj,
        Presheaf.isSheaf_of_isSheaf_comp _ ((SheafedSpace.sheaf X.toRingedSpace).obj)
          (forget₂ CommRingCat RingCat)
          ((_root_.structureSheaf X.toRingedSpace.sheaf).property)⟩).flip.obj (L))).IsEquivalence :=
    TensorPower.isEquivalence_tensorRightFunctor
      (SheafedSpace.sheaf X.toRingedSpace).obj
      (_root_.structureSheaf X.toRingedSpace.sheaf).property L
  exact DCAG.InverseSection.bijective_sectionPowerAction_app X.toRingedSpace L s
    (DCAG.Cohomology.Untwisting.nonvanishingOpen_eq_trivialize X L s ▸ hW) F n

/-- The support of the cokernel of multiplication by `sⁿ` does not meet `X_s`. -/
theorem supp_cokernel_twistHom_subset_compl (s : L.sections) (F : X.Modules) (n : ℕ) :
    _root_.SheafOfModules.supp (cokernel (twistHom X L s F n)) ⊆
      (↑(nonvanishingOpen L s) : Set X)ᶜ :=
  AlgebraicGeometry.supp_cokernel_subset X (twistHom X L s F n)
    ((↑(nonvanishingOpen L s) : Set X)ᶜ) fun _ hx ↦
    ⟨nonvanishingOpen L s, not_not.mp hx, fun _ hV ↦ (bijective_twistHom_app X L s F n hV).2⟩

end DCAG.Cohomology.TwistedLocalizationMap

end
