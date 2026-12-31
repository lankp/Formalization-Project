/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePredicateBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.AffineSectionBasis
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication

/-!
# The two nonvanishing loci as opens

## Main results

* `DCAG.AmplePredicateBridge.coe_nonvanishingOpen_sectionsOfTop` and
  `DCAG.AmplePredicateBridge.coe_nonvanishingOpen_eval`: the open
  `DCAG.SheafOfModules.nonvanishingOpen` is the set `DCAG.Ample.nonvanishingLocus`, for a global
  section and for a compatible family of sections.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DCAG.AmplePredicateBridge

universe u

/-- An invertible module on a scheme is invertible in the sense of
`DCAG.SheafOfModules.IsInvertible`. The instance for sites is not found here, since the instances on
the site of opens are local. -/
instance stacksIsInvertible (X : Scheme.{u}) (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] :
    DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M :=
  inferInstance

/-- The open nonvanishing locus of the restrictions of a global section `m` is the nonvanishing
locus of `m`. -/
theorem coe_nonvanishingOpen_sectionsOfTop (X : Scheme.{u}) (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (m : Γ(M, ⊤)) :
    (DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) M
        (DCAG.SheafOfModules.sectionsOfTop M m) : Set X)
      = DCAG.Ample.nonvanishingLocus M m := by
  ext y
  exact (DCAG.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_sectionsOfTop_iff'
    M m y).symm

/-- The open nonvanishing locus of a compatible family of sections is the nonvanishing locus of its
member over `⊤`. -/
theorem coe_nonvanishingOpen_eval (X : Scheme.{u}) (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (s : M.sections) :
    (DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) M s : Set X)
      = DCAG.Ample.nonvanishingLocus M (s.eval (op ⊤)) := by
  rw [← coe_nonvanishingOpen_sectionsOfTop X M (s.eval (op ⊤))]
  change DCAG.SheafOfModules.nonvanishingLocus M s
      = DCAG.SheafOfModules.nonvanishingLocus M
          (DCAG.SheafOfModules.sectionsOfTop M (s.eval (op ⊤)))
  exact (DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_eval M s).symm

end DCAG.AmplePredicateBridge
