/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/Powers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Basic
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Powers of a homogeneous section

Let `L` be an invertible module on a scheme. This file defines the powers of a homogeneous element
of the section ring of `L` and shows that ratios of sections are compatible with them.

## Main definitions

* `DCAG.SectionExtension.powSec`: the `k`-th power of a homogeneous section of degree `d`, of degree
  `d * k`.

## Main results

* `DCAG.SectionExtension.resTop_globalSection_powSec`: if `s = f • a` over an open `U`, then
  `s^k = f^k • a^k` over `U`.
* `DCAG.SectionExtension.resTop_app_of_res_eq`: a relation `x = c • y` over an open is preserved by
  morphisms of modules.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.Ample DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance
open DCAG.GradedSections DCAG.SectionProduct

universe u

namespace DCAG.SectionExtension

/-! ### Restriction and morphisms -/

section Naturality

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Restriction of global sections commutes with morphisms of modules. -/
theorem resTop_app (φ : M ⟶ N) (U : X.Opens) (x : Γ(M, ⊤)) :
    resTop U (φ.app ⊤ x) = φ.app U (resTop U x) :=
  (PresheafOfModules.naturality_apply φ.val (homOfLE (le_top : U ≤ ⊤)).op x).symm

/-- If `x = c • y` over an open `U`, then `φ x = c • φ y` over `U` for every morphism `φ` of
modules. -/
theorem resTop_app_of_res_eq (φ : M ⟶ N) {U : X.Opens} (c : Γ(X, U)) (x y : Γ(M, ⊤))
    (h : resTop U x = c • resTop U y) :
    resTop U (φ.app ⊤ x) = c • resTop U (φ.app ⊤ y) := by
  rw [resTop_app, h, Scheme.Modules.Hom.app_smul, resTop_app]

end Naturality

/-! ### Powers of a homogeneous section -/

section Powers

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

attribute [local implicit_reducible] tensorPow

variable {X : Scheme.{u}} (L : X.Modules)

/-- The `k`-th power of a homogeneous section of degree `d`, of degree `d * k`. -/
def powSec {d : ℕ} (a : powSections L d) : (k : ℕ) → powSections L (d * k)
  | 0 => 𝟙 (𝟙_ X.Modules)
  | (k + 1) => mul (powSec a k) a

/-- The zeroth power of a homogeneous section is the identity of the monoidal unit. -/
@[simp] theorem powSec_zero {d : ℕ} (a : powSections L d) :
    powSec L a 0 = 𝟙 (𝟙_ X.Modules) := rfl

/-- The power of exponent `k + 1` of a homogeneous section `a` is its `k`-th power times `a`. -/
theorem powSec_succ {d : ℕ} (a : powSections L d) (k : ℕ) :
    powSec L a (k + 1) = mul (powSec L a k) a := rfl

variable [IsInvertibleModule X L]

/-- The nonvanishing locus of `a^(k+1)` is the intersection of those of `a^k` and `a`. -/
theorem nvLocus_powSec_succ {d : ℕ} (a : powSections L d) (k : ℕ) :
    nvLocus L (powSec L a (k + 1)) = nvLocus L (powSec L a k) ∩ nvLocus L a :=
  nvLocus_mul L (powSec L a k) a

/-- If the first power of `a` has the nonvanishing locus of `a`, then so has every positive power.
-/
theorem nvLocus_powSec {d : ℕ} (a : powSections L d)
    (h1 : nvLocus L (powSec L a 1) = nvLocus L a) (k : ℕ) (hk : 1 ≤ k) :
    nvLocus L (powSec L a k) = nvLocus L a := by
  induction k with
  | zero => lia
  | succ k ih =>
      match k with
      | 0 => exact h1
      | j + 1 => rw [nvLocus_powSec_succ, ih (by lia), Set.inter_self]

/-- Let `a` and `s` be sections of one power of `L`. If `s = f • a` over an open `U`, then `s^k =
f^k • a^k` over `U`. -/
theorem resTop_globalSection_powSec {d : ℕ} (a s : powSections L d) {U : X.Opens} (f : Γ(X, U))
    (hf : resTop U (globalSection X _ s) = f • resTop U (globalSection X _ a)) (k : ℕ) :
    resTop U (globalSection X _ (powSec L s k))
      = f ^ k • resTop U (globalSection X _ (powSec L a k)) := by
  induction k with
  | zero => rw [powSec_zero, powSec_zero, pow_zero, one_smul]
  | succ k ih =>
      change resTop U (globalSection X (tensorPow L (d * k + d))
              (mul (powSec L s k) s))
            = f ^ (k + 1) • resTop U
              (globalSection X (tensorPow L (d * k + d))
                (mul (powSec L a k) a))
      have hcomm : ∀ t : powSections L d,
          globalSection X _ (mul (powSec L t k) a) =
            (mulMap a (d * k) ≫ powCongr L (Nat.add_comm d (d * k))).app ⊤
              (globalSection X _ (powSec L t k)) := by
        intro t
        rw [← mul_comm' a (powSec L t k)]
        exact globalSection_comp _ _ _ _
      have hinner : resTop U (globalSection X _ (mul (powSec L s k) a))
          = f ^ k • resTop U (globalSection X _ (mul (powSec L a k) a)) := by
        rw [hcomm s, hcomm a]
        exact resTop_app_of_res_eq _ _ _ _ ih
      have houter : resTop U (globalSection X _ (mul (powSec L s k) s))
          = f • resTop U (globalSection X _ (mul (powSec L s k) a)) := by
        rw [globalSection_mul, globalSection_mul]
        exact resTop_app_of_res_eq _ _ _ _ hf
      rw [houter, hinner, smul_smul, ← pow_succ']

end Powers

end DCAG.SectionExtension
