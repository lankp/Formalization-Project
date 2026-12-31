/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/PowerSectionGradedRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.ModulesOnSites.Sheaf.SectionPowerSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap

/-!
# The powers of a section in the section ring

## Main definitions

* `DCAG.Cohomology.PowerSection.powerSectionValue`: the global section `sⁿ` of `L^{⊗ n}`.

## Main results

* `DCAG.Cohomology.PowerSection.of_powerSectionValue`: the section `sⁿ` is the `n`-th power of `s`
  in the section ring.
* `DCAG.Cohomology.PowerSection.powerSectionValue_add`: the section `s^{k + m}` is the product of
  `s^k` and `s^m`.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DCAG.SheafOfModules DCAG.SheafOfModules.TwistAction
open DCAG.SheafOfModules.TensorSheafification
open scoped DirectSum

universe u

namespace DCAG.Cohomology.PowerSection

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

/-- The open set `X`, as an object of the opposite category. -/
abbrev terminalOpen := op (⊤_ (TopologicalSpace.Opens X.toRingedSpace.toPresheafedSpace))

/-- The group `Γ(X, L^{⊗ n})`. -/
abbrev piece (n : ℕ) : Type u :=
  (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
    (n : ℤ)).val.obj (terminalOpen X)

/-- The global section `sⁿ` of `L^{⊗ n}`. -/
def powerSectionValue (s : L.sections) (n : ℕ) : piece X L n :=
  (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n).val.app (terminalOpen X)
    (1 : (sectionSiteRing X).obj (terminalOpen X))

/-- The unit of the section ring has degree zero. -/
theorem of_zero_one :
    (DirectSum.of _ 0 (1 : (sectionSiteRing X).obj (terminalOpen X)) :
      sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L) = 1 :=
  congrArg (DirectSum.of (piece X L) 0)
    (sectionRingGradedOne_eq (sectionSiteRing X) (sectionSiteSheaf X) L).symm

/-- The product of two homogeneous elements of the section ring. -/
theorem of_mul_of (n m : ℕ) (a : piece X L n) (b : piece X L m) :
    (DirectSum.of _ n a : sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L) *
        DirectSum.of _ m b =
      DirectSum.of _ (n + m)
        (sectionRingMul (sectionSiteRing X) (sectionSiteSheaf X) L n m a b) := by
  rw [DirectSum.of_mul_of]
  exact congrArg (DirectSum.of _ (n + m))
    ((chosenRingStructure (sectionSiteRing X) (sectionSiteSheaf X) L).mul_eq n m a b)

/-- The product of `1` with a section `b` is `b`, along `L^{⊗ (0 + m)} ≅ L^{⊗ m}`. -/
theorem reindex_mulSectionAt_zero_left (m : ℤ)
    (b : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L m).val.obj
      (terminalOpen X)) :
    (TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
        (Int.zero_add m)).hom.val.app (terminalOpen X)
      (tensorPowerMulSectionAt (sectionSiteRing X) (sectionSiteSheaf X) (terminalOpen X) L 0 m
        (1 : (sectionSiteRing X).obj (terminalOpen X)) b) = b := by
  have he := TensorPower.coherentMulIso_zero_left (sectionSiteRing X) (sectionSiteSheaf X) L m
  have h := tensorSections_leftUnitorAt (sectionSiteRing X) (sectionSiteSheaf X) (terminalOpen X)
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L m) b
  rw [← he] at h
  exact h

/-- In degree one, the product of `1` with a section `b` is `b`. -/
theorem mulSectionAt_zero_left_one (b : piece X L 1) :
    tensorPowerMulSectionAt (sectionSiteRing X) (sectionSiteSheaf X) (terminalOpen X) L 0 1
      (1 : (sectionSiteRing X).obj (terminalOpen X)) b = b := by
  have h := reindex_mulSectionAt_zero_left X L 1 b
  rwa [reindexAt_self] at h

/-- The section `sⁿ⁺¹` is the product of `sⁿ` with `s`, along `L^{⊗ 1} ≅ L`. -/
private theorem powerSectionValue_succ_eq_mulSectionAt (s : L.sections) (n : ℕ) :
    powerSectionValue X L s (n + 1) =
      tensorPowerMulSectionAt (sectionSiteRing X) (sectionSiteSheaf X) (terminalOpen X) L
        (n : ℤ) 1 (powerSectionValue X L s n)
        ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
          (terminalOpen X) (s.eval (terminalOpen X))) :=
  SectionPower.sectionPowerSucc_app_one (sectionSiteRing X) (sectionSiteSheaf X) L s (n : ℤ)
    (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n) (terminalOpen X)

/-- The section `s¹` is `s`, along `L^{⊗ 1} ≅ L`. -/
theorem powerSectionValue_one (s : L.sections) :
    powerSectionValue X L s 1 = (TensorPower.tensorPowerOneIso (sectionSiteRing X)
      (sectionSiteSheaf X) L).inv.val.app (terminalOpen X) (s.eval (terminalOpen X)) := by
  exact (powerSectionValue_succ_eq_mulSectionAt X L s 0).trans (mulSectionAt_zero_left_one X L _)

/-- The section `s¹` is `DCAG.SheafOfModules.homogeneousSection` in the section ring. -/
theorem of_powerSectionValue_one (s : L.sections) :
    (DirectSum.of _ 1 (powerSectionValue X L s 1) :
      sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L) = homogeneousSection X L s :=
  congrArg (DirectSum.of _ 1) (powerSectionValue_one X L s)

/-- The section `sⁿ⁺¹` is the product of `sⁿ` and `s¹`. -/
theorem powerSectionValue_succ (s : L.sections) (n : ℕ) :
    powerSectionValue X L s (n + 1) =
      sectionRingMul (sectionSiteRing X) (sectionSiteSheaf X) L n 1
        (powerSectionValue X L s n) (powerSectionValue X L s 1) := by
  rw [sectionRingMul_eq, reindexAt_self]
  exact (powerSectionValue_succ_eq_mulSectionAt X L s n).trans (congrArg
    (tensorPowerMulSectionAt (sectionSiteRing X) (sectionSiteSheaf X) (terminalOpen X) L
      (n : ℤ) 1 (powerSectionValue X L s n)) (powerSectionValue_one X L s).symm)

/-- The section `sⁿ` is the `n`-th power of `s` in the section ring. -/
theorem of_powerSectionValue (s : L.sections) (n : ℕ) :
    (DirectSum.of _ n (powerSectionValue X L s n) :
      sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L) =
      homogeneousSection X L s ^ n := by
  induction n with
  | zero =>
      rw [pow_zero]
      exact of_zero_one X L
  | succ n ih =>
      rw [pow_succ, ← ih, ← of_powerSectionValue_one X L s, of_mul_of, ← powerSectionValue_succ]

/-- The section `s^{k + m}` is the product of `s^k` and `s^m`. -/
theorem powerSectionValue_add (s : L.sections) (k m : ℕ) :
    powerSectionValue X L s (k + m) =
      tensorPowerMulSectionAt (sectionSiteRing X) (sectionSiteSheaf X) (terminalOpen X) L
        (k : ℤ) (m : ℤ)
        (powerSectionValue X L s k) (powerSectionValue X L s m) := by
  have h : (DirectSum.of _ (k + m) (powerSectionValue X L s (k + m)) :
      sectionRing (sectionSiteRing X) (sectionSiteSheaf X) L) =
      DirectSum.of _ (k + m) (sectionRingMul (sectionSiteRing X) (sectionSiteSheaf X) L k m
        (powerSectionValue X L s k) (powerSectionValue X L s m)) := by
    rw [← of_mul_of, of_powerSectionValue, of_powerSectionValue, of_powerSectionValue, pow_add]
  rw [DirectSum.of_injective (β := fun n : ℕ ↦ piece X L n) (k + m) h, sectionRingMul_eq,
    reindexAt_self]

end DCAG.Cohomology.PowerSection

end
