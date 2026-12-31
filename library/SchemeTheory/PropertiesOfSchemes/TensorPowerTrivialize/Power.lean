/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorPowerTrivialize/Power.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorPowerTrivialize.Basic
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Powers of a global section of a power of an invertible module

Let `L` be a module on a scheme and `u` a global section of `L^{⊗ n}`.

## Main definitions

* `DCAG.TensorPowerTrivialize.sectionPow`: the power of `u` of exponent `k + 1`, a section of the
  power of `L` of degree `DCAG.TensorPowerTrivialize.powDeg n k = n * (k + 1)`.

## Main results

* `DCAG.TensorPowerTrivialize.nonvanishingOpen_sectionPow`: for `L` invertible, the positive powers
  of `u` have the nonvanishing locus of `u`.
* `DCAG.TensorPowerTrivialize.resTop_sectionPow`: if `s = f • u` over an open, then
  `s^(k+1) = f^(k+1) • u^(k+1)` there.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.SheafOfModules.TensorSheafification
open DCAG.GradedSections (powSections mul)
open DCAG.SectionProduct (globalSection)

universe u

namespace DCAG.TensorPowerTrivialize

/-! ### Restriction and morphisms -/

variable {X : Scheme.{u}}

/-- Restriction of global sections commutes with morphisms of modules. -/
theorem resTop_app {M N : X.Modules} (φ : M ⟶ N) (t : Γ(M, ⊤)) (V : X.Opens) :
    resTop N (φ.app ⊤ t) V = φ.app V (resTop M t V) := by
  have h := ConcreteCategory.congr_hom
    (φ.mapPresheaf.naturality (homOfLE (le_top : V ≤ ⊤)).op) t
  simpa using h.symm

section Monoidal

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### Powers of a global section of a tensor power -/

/-- The degree `n * (k + 1)` of the power of exponent `k + 1` of a section of degree `n`, by
recursion on `k`. -/
def powDeg (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => powDeg n k + n

/-- `powDeg n 0` is `n`. -/
theorem powDeg_zero (n : ℕ) : powDeg n 0 = n := rfl

/-- `powDeg n (k + 1)` is `powDeg n k + n`. -/
theorem powDeg_succ (n k : ℕ) : powDeg n (k + 1) = powDeg n k + n := rfl

/-- `powDeg n k` is `n * (k + 1)`. -/
theorem powDeg_eq (n k : ℕ) : powDeg n k = n * (k + 1) := by
  induction k with
  | zero => rw [powDeg_zero, Nat.mul_one]
  | succ k ih => rw [powDeg_succ, ih]; ring

variable (L : X.Modules)

/-- The power of exponent `k + 1` of a global section of `L^{⊗ n}`, a global section of `L^{⊗ n (k +
1)}`. -/
noncomputable def sectionPow {n : ℕ} (u : powSections L n) :
    (k : ℕ) → powSections L (powDeg n k)
  | 0 => u
  | k + 1 => mul (sectionPow u k) u

/-- The first power of a section is the section. -/
@[simp] theorem sectionPow_zero {n : ℕ} (u : powSections L n) : sectionPow L u 0 = u := rfl

/-! ### Multiplication over an open -/

/-- The restriction of the global section of `t ≫ φ` is the image under `φ` of the restriction of
that of `t`. -/
theorem resTop_globalSection_comp {M N : X.Modules} (t : 𝟙_ X.Modules ⟶ M) (φ : M ⟶ N)
    (V : X.Opens) :
    resTop N (globalSection X N (t ≫ φ)) V = φ.app V (resTop M (globalSection X M t) V) := by
  rw [DCAG.SectionProduct.globalSection_comp, resTop_app]

/-- Over an open `V`, the product `s · t` is the image of `t` under multiplication by `s`. -/
theorem resTop_globalSection_mul {n m : ℕ} (s : powSections L n) (t : powSections L m)
    (V : X.Opens) :
    resTop (MonoidalCategory.tensorPow L (n + m)) (globalSection X _ (mul s t)) V
      = (DCAG.GradedSections.mulMap s m).app V
          (resTop (MonoidalCategory.tensorPow L m) (globalSection X _ t) V) := by
  rw [DCAG.SectionProduct.globalSection_mul, resTop_app]

variable [DCAG.Ample.IsInvertibleModule X L]

/-- A positive power of a section of a power of an invertible module has the nonvanishing locus of
the section. -/
theorem nonvanishingLocus_sectionPow {n : ℕ} (u : powSections L n) (k : ℕ) :
    DCAG.Ample.nonvanishingLocus (MonoidalCategory.tensorPow L (powDeg n k))
        (globalSection X _ (sectionPow L u k))
      = DCAG.Ample.nonvanishingLocus (MonoidalCategory.tensorPow L n) (globalSection X _ u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h := DCAG.SectionProduct.nonvanishingLocus_mul L (powDeg n k) n
        (sectionPow L u k) u
      rw [ih, Set.inter_self] at h
      exact h

/-- A positive power of a section of a power of an invertible module has the nonvanishing open of
the section. -/
theorem nonvanishingOpen_sectionPow {n : ℕ} (u : powSections L n) (k : ℕ) :
    DCAG.NonvanishingOpen.nonvanishingOpen X (MonoidalCategory.tensorPow L (powDeg n k))
        (globalSection X _ (sectionPow L u k))
      = DCAG.NonvanishingOpen.nonvanishingOpen X (MonoidalCategory.tensorPow L n)
          (globalSection X _ u) :=
  Opens.ext (nonvanishingLocus_sectionPow L u k)

/-! ### Ratios -/

/-- Let `s` and `u` be global sections of `L^{⊗ n}`. If `s = f • u` over an open `V`, then `s^(k+1)
= f^(k+1) • u^(k+1)` over `V`. -/
theorem resTop_sectionPow {n : ℕ} (u s : powSections L n) {V : X.Opens} (f : Γ(X, V))
    (hf : resTop (MonoidalCategory.tensorPow L n) (globalSection X _ s) V
            = f • resTop (MonoidalCategory.tensorPow L n) (globalSection X _ u) V) (k : ℕ) :
    resTop (MonoidalCategory.tensorPow L (powDeg n k)) (globalSection X _ (sectionPow L s k)) V
      = f ^ (k + 1) • resTop (MonoidalCategory.tensorPow L (powDeg n k))
          (globalSection X _ (sectionPow L u k)) V := by
  induction k with
  | zero =>
      simp only [zero_add, pow_one]
      exact hf
  | succ k ih =>
      have hmix : resTop (MonoidalCategory.tensorPow L (powDeg n k + n))
            (globalSection X _ (mul (sectionPow L s k) u)) V
          = f ^ (k + 1) • resTop (MonoidalCategory.tensorPow L (powDeg n k + n))
              (globalSection X _ (mul (sectionPow L u k) u)) V := by
        rw [← DCAG.GradedSections.mul_comm' u (sectionPow L s k),
          ← DCAG.GradedSections.mul_comm' u (sectionPow L u k),
          resTop_globalSection_comp, resTop_globalSection_comp,
          resTop_globalSection_mul, resTop_globalSection_mul, ih,
          Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
      change resTop (MonoidalCategory.tensorPow L (powDeg n k + n))
            (globalSection X _ (mul (sectionPow L s k) s)) V
          = f ^ (k + 1 + 1) • resTop (MonoidalCategory.tensorPow L (powDeg n k + n))
              (globalSection X _ (mul (sectionPow L u k) u)) V
      rw [resTop_globalSection_mul, hf, Scheme.Modules.Hom.app_smul,
        ← resTop_globalSection_mul, hmix, smul_smul, ← pow_succ' f (k + 1)]

end Monoidal

end DCAG.TensorPowerTrivialize
