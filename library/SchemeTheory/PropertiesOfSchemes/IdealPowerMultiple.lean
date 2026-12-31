/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/IdealPowerMultiple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The product of a power of an ideal sheaf and a module

Let `I` be a quasi-coherent ideal sheaf on a scheme `X` and `M` a module.

## Main definitions

* `SheafOfModules.Submodule.homOfLE`: the inclusion of a submodule of a sheaf of modules in a larger
  one.
* `DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple`: the submodule `I ^ n • M` of `M`, the
  smallest one whose sections over every affine open `U` contain `I(U) ^ n • Γ(M, U)`.
* `DCAG.AlgebraicGeometry.IdealPower.idealPowerMultipleMap`: the inclusion of `I ^ m • M` in
  `I ^ n • M`, for `n ≤ m`.

## Main results

* `DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple_le_iff`: the universal property of
  `I ^ n • M`.
* `DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple_antitone`: `I ^ m • M` is contained in
  `I ^ n • M`, for `n ≤ m`.

## References

* [Stacks Project, Tag 02OA](https://stacks.math.columbia.edu/tag/02OA) uses this filtration;
  the statements proved here are the part of its setup that is independent of cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe v v₁ u₁ u

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{v} R}

/-- The inclusion of a submodule of a sheaf of modules in a larger one. -/
noncomputable def homOfLE {N₁ N₂ : M.Submodule} (hle : N₁ ≤ N₂) :
    N₁.toSheafOfModules ⟶ N₂.toSheafOfModules :=
  ⟨PresheafOfModules.Submodule.homOfLE hle⟩

/-- The inclusion of submodules on presheaves of modules. -/
@[simp]
lemma homOfLE_val {N₁ N₂ : M.Submodule} (hle : N₁ ≤ N₂) :
    (homOfLE hle).val = PresheafOfModules.Submodule.homOfLE hle := rfl

/-- The inclusion of `N₁` in `N₂` is compatible with the inclusions in `M`. -/
@[simp]
lemma homOfLE_ι {N₁ N₂ : M.Submodule} (hle : N₁ ≤ N₂) :
    homOfLE hle ≫ N₂.ι = N₁.ι :=
  Hom.ext (PresheafOfModules.Submodule.homOfLE_ι hle)

/-- The inclusions between submodules compose. -/
lemma homOfLE_comp {N₁ N₂ N₃ : M.Submodule} (h₁ : N₁ ≤ N₂) (h₂ : N₂ ≤ N₃) :
    homOfLE h₁ ≫ homOfLE h₂ = homOfLE (h₁.trans h₂) := rfl

end SheafOfModules.Submodule

namespace AlgebraicGeometry.Scheme.Modules

/-- The submodules of a module on a scheme form a complete lattice. -/
noncomputable instance instCompleteLatticeSubmodule {X : Scheme.{u}} {M : X.Modules} :
    CompleteLattice M.Submodule :=
  SheafOfModules.Submodule.instCompleteLattice

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.AlgebraicGeometry.IdealPower

variable {X : Scheme.{u}}

/-- The submodule `I ^ n • M` of `M`: the smallest one whose sections over every affine open `U`
contain `I(U) ^ n • Γ(M, U)`. -/
noncomputable def idealPowerMultiple (I : X.IdealSheafData) (n : ℕ) (M : X.Modules) :
    M.Submodule :=
  sInf { N | ∀ U : X.affineOpens,
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) ≤ N.toSubmodule.obj (op U.1) }

/-- The sections of `I ^ n • M` over an affine open `U` contain `I(U) ^ n • Γ(M, U)`. -/
lemma le_idealPowerMultiple_obj (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    (U : X.affineOpens) :
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) ≤
      (idealPowerMultiple I n M).toSubmodule.obj (op U.1) := by
  change _ ≤ (sInf ((fun P : M.Submodule ↦ P.toSubmodule) ''
    {P : M.Submodule | ∀ V : X.affineOpens,
      I.ideal V ^ n • (⊤ : Submodule Γ(X, V) Γ(M, V)) ≤
        P.toSubmodule.obj (op V.1)})).obj (op U.1)
  rw [PresheafOfModules.Submodule.sInf_obj]
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := hP
  exact hQ U

/-- A submodule of `M` contains `I ^ n • M` if and only if its sections over every affine open `U`
contain `I(U) ^ n • Γ(M, U)`. -/
lemma idealPowerMultiple_le_iff (I : X.IdealSheafData) (n : ℕ) (M : X.Modules)
    (N : M.Submodule) :
    idealPowerMultiple I n M ≤ N ↔
      ∀ U : X.affineOpens,
        I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) ≤
          N.toSubmodule.obj (op U.1) :=
  ⟨fun h U ↦ (le_idealPowerMultiple_obj I n M U).trans (h (op U.1)), fun h ↦ sInf_le h⟩

/-- The submodule `I ^ m • M` is contained in `I ^ n • M`, for `n ≤ m`. -/
lemma idealPowerMultiple_antitone (I : X.IdealSheafData) (M : X.Modules) {n m : ℕ}
    (h : n ≤ m) : idealPowerMultiple I m M ≤ idealPowerMultiple I n M := by
  rw [idealPowerMultiple_le_iff]
  intro U
  exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right h)).trans
    (le_idealPowerMultiple_obj I n M U)

/-- The inclusion of `I ^ m • M` in `I ^ n • M`, for `n ≤ m`. -/
noncomputable def idealPowerMultipleMap (I : X.IdealSheafData) (M : X.Modules) {n m : ℕ}
    (h : n ≤ m) :
    (idealPowerMultiple I m M).toSheafOfModules ⟶ (idealPowerMultiple I n M).toSheafOfModules :=
  SheafOfModules.Submodule.homOfLE (idealPowerMultiple_antitone I M h)

/-- The inclusion of `I ^ m • M` in `I ^ n • M` is compatible with the inclusions in `M`. -/
@[simp]
lemma idealPowerMultipleMap_comp_ι (I : X.IdealSheafData) (M : X.Modules) {n m : ℕ}
    (h : n ≤ m) :
    idealPowerMultipleMap I M h ≫ (idealPowerMultiple I n M).ι =
      (idealPowerMultiple I m M).ι :=
  SheafOfModules.Submodule.homOfLE_ι _

/-- The inclusions between the `I ^ n • M` compose. -/
lemma idealPowerMultipleMap_comp (I : X.IdealSheafData) (M : X.Modules) {n m k : ℕ}
    (h : n ≤ m) (h' : m ≤ k) :
    idealPowerMultipleMap I M h' ≫ idealPowerMultipleMap I M h =
      idealPowerMultipleMap I M (h.trans h') :=
  SheafOfModules.Submodule.homOfLE_comp _ _

end DCAG.AlgebraicGeometry.IdealPower
