/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingSpelling/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.NonvanishingPullback.StalkBridge
public import Preliminaries.SheavesOfModules.SectionRingGeometric.GlobalSections

/-!
# The nonvanishing locus on a scheme and on its ringed space

The nonvanishing locus of a section is defined for modules on ringed spaces, with sections given as
compatible families, and for modules on schemes, with sections in `Γ(M, ⊤)`.  The two agree.

## Main definitions

* `DCAG.NonvanishingSpelling.sectionsEquiv`: `M.sections ≃ Γ(M, ⊤)`, for a module on a scheme.

## Main results

* `DCAG.NonvanishingSpelling.nonvanishingLocus_eq`, `DCAG.NonvanishingSpelling.nonvanishingOpen_eq`:
  the comparison for `DCAG.NonvanishingTrivialize.nonvanishingLocus`.
* `DCAG.NonvanishingSpelling.stalkNonvanishingLocus_eq`: the comparison for
  `DCAG.SheafOfModules.nonvanishingLocus`.
* `DCAG.NonvanishingSpelling.isInvertible_toRingedSpace`: an invertible module on a scheme is
  invertible on the ringed space.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorSheafification
open DCAG.ModuleStalk

universe u

namespace DCAG.NonvanishingSpelling

variable (X : Scheme.{u}) (M : X.Modules)

/-! ### Modules on the ringed space -/

/-- A module on a scheme, as a module on its ringed space. -/
abbrev toSheafOfModules : SheafOfModules.{u} (_root_.structureSheaf X.toRingedSpace.sheaf) := M

/-- An invertible module on a scheme is invertible as a module on its ringed space. -/
scoped instance isInvertible_toRingedSpace [DCAG.Ample.IsInvertibleModule X M] :
    DCAG.SheafOfModules.IsInvertible X.toRingedSpace.sheaf.obj
      (_root_.structureSheaf X.toRingedSpace.sheaf).property (toSheafOfModules X M) := ‹_›

/-! ### Families of sections and global sections -/

/-- The compatible families of sections of a module on a scheme are its global sections. -/
noncomputable def sectionsEquiv : (toSheafOfModules X M).sections ≃ Γ(M, ⊤) :=
  DCAG.SectionRingGeometric.sectionsEquivObj isTerminalTop M.val

/-- `sectionsEquiv` sends a compatible family of sections to its value over `⊤`. -/
@[simp] theorem sectionsEquiv_apply (s : (toSheafOfModules X M).sections) :
    sectionsEquiv X M s = s.eval (op ⊤) := rfl

/-- The family of a global section consists of its restrictions. -/
@[simp] theorem sectionsEquiv_symm_eval (s : Γ(M, ⊤)) (W : X.Opens) :
    ((sectionsEquiv X M).symm s).eval (op W) =
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s := rfl

/-! ### The nonvanishing locus -/

/-- The submodules `𝔪_x · M_x` for the ringed space and for the scheme agree. -/
@[simp] theorem maximalSmul_eq (x : X) :
    DCAG.NonvanishingTrivialize.maximalSmul X.toRingedSpace (toSheafOfModules X M) x
      = DCAG.ModuleStalk.maximalSmul M x := rfl

/-- The nonvanishing locus of a family of sections on the ringed space is that of its global section
on the scheme. -/
@[simp] theorem nonvanishingLocus_eq (s : (toSheafOfModules X M).sections) :
    DCAG.NonvanishingTrivialize.nonvanishingLocus X.toRingedSpace (toSheafOfModules X M) s
      = DCAG.Ample.nonvanishingLocus M (sectionsEquiv X M s) := rfl

/-- The nonvanishing locus of the family of a global section `s` is that of `s`. -/
theorem nonvanishingLocus_symm_eq (s : Γ(M, ⊤)) :
    DCAG.NonvanishingTrivialize.nonvanishingLocus X.toRingedSpace (toSheafOfModules X M)
        ((sectionsEquiv X M).symm s) = DCAG.Ample.nonvanishingLocus M s := by
  rw [nonvanishingLocus_eq, Equiv.apply_symm_apply]

/-! ### The nonvanishing open -/

variable [DCAG.Ample.IsInvertibleModule X M]

/-- The nonvanishing open of a family of sections on the ringed space is that of its global section
on the scheme. -/
@[simp] theorem nonvanishingOpen_eq (s : (toSheafOfModules X M).sections) :
    DCAG.NonvanishingTrivialize.nonvanishingOpen X.toRingedSpace (toSheafOfModules X M) s
      = DCAG.NonvanishingOpen.nonvanishingOpen X M (sectionsEquiv X M s) := rfl

/-- The nonvanishing open of the family of a global section `s` is that of `s`. -/
theorem nonvanishingOpen_symm_eq (s : Γ(M, ⊤)) :
    DCAG.NonvanishingTrivialize.nonvanishingOpen X.toRingedSpace (toSheafOfModules X M)
        ((sectionsEquiv X M).symm s) = DCAG.NonvanishingOpen.nonvanishingOpen X M s :=
  Opens.ext (nonvanishingLocus_symm_eq X M s)

/-! ### The nonvanishing locus defined by the stalks of the module -/

omit [DCAG.Ample.IsInvertibleModule X M] in
/-- The nonvanishing locus of a family of sections, `DCAG.SheafOfModules.nonvanishingLocus`, is
defined by the stalks of the module as modules over the local rings ([Stacks, Tag 01CB]). It is the
nonvanishing locus of the corresponding global section on the scheme. -/
theorem stalkNonvanishingLocus_eq (s : (toSheafOfModules X M).sections) :
    DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) M s
      = DCAG.Ample.nonvanishingLocus M (sectionsEquiv X M s) := by
  ext x
  rw [DCAG.Ample.mem_nonvanishingLocus_iff, DCAG.NonvanishingPullback.mem_maximalSmul_iff]
  exact not_congr Iff.rfl

omit [DCAG.Ample.IsInvertibleModule X M] in
/-- The nonvanishing locus of the family of a global section `s`, defined by the stalks of the
module as modules over the local rings, is that of `s`. -/
theorem stalkNonvanishingLocus_symm_eq (s : Γ(M, ⊤)) :
    DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) M
        ((sectionsEquiv X M).symm s) = DCAG.Ample.nonvanishingLocus M s := by
  rw [stalkNonvanishingLocus_eq, Equiv.apply_symm_apply]

end DCAG.NonvanishingSpelling
