/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleReducedDimensionOne/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.AmpleTensorPower.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.Varieties.ClosedCoverGlue.Basic

/-!
# Ampleness from one section and the points where it vanishes

An invertible module on a quasi-compact scheme is ample if every point lies in an affine
nonvanishing locus of a section of a positive power ([Stacks, Tag 01PS]).  If one section `t` of `M`
has an affine nonvanishing locus, then only the points outside of it are left.

## Main definitions

* `DCAG.AmpleReducedDimensionOne.tensorPowerModulesOneIso`: `M^⊗ 1 ≅ M`

## Main results

* `DCAG.AmpleReducedDimensionOne.isAmple_of_isAffineOpen_nonvanishingOpen_of_forall_notMem`

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible

universe u

namespace DCAG.AmpleReducedDimensionOne

variable {X : Scheme.{u}} (M : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property M]

/-- The first tensor power of an invertible module is the module.  The exponent is the cast of a
natural number, as in the definition of ampleness. -/
def tensorPowerModulesOneIso :
    AlgebraicGeometry.Scheme.Modules.tensorPowerModules M ((1 : ℕ) : ℤ) ≅ M :=
  DCAG.SheafOfModules.TensorPower.tensorPowerOneIso X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property M

/-- A global section and its image in the first tensor power have the same nonvanishing locus. -/
theorem nonvanishingOpen_tensorPowerModulesOneIso_inv (t : M.sections) :
    nonvanishingOpen (X := X.toRingedSpace)
        (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property M ((1 : ℕ) : ℤ))
        (_root_.SheafOfModules.sectionsMap (tensorPowerModulesOneIso M).inv t)
      = nonvanishingOpen (X := X.toRingedSpace) M t :=
  nonvanishingOpen_sectionsMap (X := X.toRingedSpace) (tensorPowerModulesOneIso M).symm t

/-- Let `t` be a global section of an invertible module `M` on a quasi-compact scheme with affine
nonvanishing locus `X_t`.  If every point outside `X_t` lies in an affine nonvanishing locus of a
section of a positive tensor power of `M`, then `M` is ample. -/
theorem isAmple_of_isAffineOpen_nonvanishingOpen_of_forall_notMem [CompactSpace X]
    (t : M.sections)
    (htaff : IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) M t))
    (hrest : ∀ x : X, x ∉ nonvanishingOpen (X := X.toRingedSpace) M t →
      ∃ n : ℕ, 1 ≤ n ∧
        ∃ s : (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
            (structureSheafRing X.toRingedSpace).property M (n : ℤ)).sections,
          x ∈ nonvanishingOpen (X := X.toRingedSpace)
              (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
                (structureSheafRing X.toRingedSpace).property M (n : ℤ)) s ∧
            IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
              (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
                (structureSheafRing X.toRingedSpace).property M (n : ℤ)) s)) :
    AlgebraicGeometry.Scheme.Modules.IsAmple X M := by
  refine ⟨‹_›, fun x ↦ ?_⟩
  by_cases hx : x ∈ nonvanishingOpen (X := X.toRingedSpace) M t
  · have h := nonvanishingOpen_tensorPowerModulesOneIso_inv M t
    exact ⟨1, le_refl 1, _root_.SheafOfModules.sectionsMap (tensorPowerModulesOneIso M).inv t,
      h.ge hx, h ▸ htaff⟩
  · exact hrest x hx

end DCAG.AmpleReducedDimensionOne
