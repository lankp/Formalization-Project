/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/Injectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSections.Basic
public import SchemeTheory.PropertiesOfSchemes.QcqsLocalization
public import SchemeTheory.Schemes.Coherent.HomColimit.IdealPowerSections

/-!
# Powers of an ideal sheaf as modules

## Main definitions

* `DCAG.AlgebraicGeometry.IdealPowerColimit.idealPow`: the power `I ^ n` of an ideal sheaf as a
  module
* `DCAG.AlgebraicGeometry.IdealPowerColimit.oneSection`: its section `1` over the complement of
  `V(I)`

## Main results

* `DCAG.AlgebraicGeometry.IdealPowerColimit.obj_idealPow_affineOpen`: the sections of `I ^ n` over
  an affine open `V` are `I(V) ^ n`.

## Implementation notes

`val_subInclusion_app` is stated for any two submodules: for `idealPowerMultiple` the kernel would
unfold the infimum that defines it.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01PM](https://stacks.math.columbia.edu/tag/01PM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-- The structure sheaf as a module over itself. It is an abbreviation that only fixes the type. -/
abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The structure sheaf is quasi-coherent. -/
local instance instIsQuasicoherentStructureModule (X : Scheme.{u}) :
    (structureModule X).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X

/-- A submodule of a module on a scheme, as an object of `X.Modules`. It is an abbreviation that
only fixes the type. -/
abbrev subMod {M : X.Modules} (N : M.Submodule) : X.Modules :=
  N.toSheafOfModules

/-- The inclusion of a submodule into a larger one. It is an abbreviation that only fixes the
type. -/
abbrev subInclusion {M : X.Modules} {N₁ N₂ : M.Submodule} (hle : N₁ ≤ N₂) :
    subMod N₁ ⟶ subMod N₂ :=
  SheafOfModules.Submodule.homOfLE hle

/-- The inclusion of a submodule into a larger one preserves the underlying section. -/
theorem val_subInclusion_app {M : X.Modules} {N₁ N₂ : M.Submodule} (hle : N₁ ≤ N₂)
    (V : X.Opens) (z : Γ(subMod N₁, V)) :
    (((subInclusion hle).app V z).1 : Γ(M, V)) = (z.1 : Γ(M, V)) := rfl

/-- The inclusion of a submodule into itself is the identity. -/
theorem subInclusion_refl {M : X.Modules} (N : M.Submodule) :
    subInclusion (le_refl N) = 𝟙 (subMod N) := by
  ext V z
  exact Subtype.ext (val_subInclusion_app (le_refl N) V z)

/-- A morphism of modules commutes with restriction of sections. -/
theorem app_naturality {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    N.presheaf.map (homOfLE h).op (φ.app U x)
      = φ.app V (M.presheaf.map (homOfLE h).op x) :=
  (congr($(φ.mapPresheaf.naturality (homOfLE h).op) x)).symm

/-- The power `I ^ n` of an ideal sheaf as a module. It is an abbreviation, so that the lemmas on
submodules apply. -/
abbrev idealPow (I : X.IdealSheafData) (n : ℕ) : X.Modules :=
  subMod (idealPowerMultiple I n (structureModule X))

/-- The sections of `I ^ n` over an affine open `V` are `I(V) ^ n`. -/
theorem obj_idealPow_affineOpen (I : X.IdealSheafData) (n : ℕ) (V : X.affineOpens) :
    (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op V.1)
      = (I.ideal V ^ n : Ideal Γ(X, V.1)) := by
  rw [idealPowerMultiple_obj_affineOpen I n (structureModule X) V]
  change (I.ideal V ^ n) • (⊤ : Ideal Γ(X, V.1)) = _
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

/-- The section `1` of `I ^ n` over the complement of the support of `I`. -/
def oneSection (I : X.IdealSheafData) (n : ℕ) :
    Γ(idealPow I n, (I.support.compl : X.Opens)) :=
  ⟨(1 : Γ(X, (I.support.compl : X.Opens))), by
    rw [idealPowerMultiple_obj_eq_top_of_disjoint_support I n (structureModule X)
      (W := (I.support.compl : X.Opens)) disjoint_compl_left le_rfl]
    exact Submodule.mem_top⟩

/-- The basic open of a section of `I` over an affine open does not meet the support of `I`. -/
theorem basicOpen_le_compl_support (I : X.IdealSheafData) (V : X.affineOpens)
    {f : Γ(X, V.1)} (hf : f ∈ I.ideal V) :
    X.basicOpen f ≤ (I.support.compl : X.Opens) := by
  intro x hx
  have hxV : x ∈ V.1 := X.basicOpen_le f hx
  have hz : x ∉ X.zeroLocus (U := V.1) (I.ideal V : Set Γ(X, V.1)) := by
    rw [Scheme.mem_zeroLocus_iff]
    exact fun h ↦ h f hf hx
  exact fun h ↦ hz ((Scheme.IdealSheafData.mem_supportSet_iff_of_mem hxV).mp h)

end DCAG.AlgebraicGeometry.IdealPowerColimit
