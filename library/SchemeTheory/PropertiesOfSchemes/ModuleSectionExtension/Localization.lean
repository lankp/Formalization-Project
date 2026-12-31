/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleSectionExtension/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange

import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of a quasi-coherent module over a basic open

The sections of a quasi-coherent module over the basic open of a function `f` on an affine open `V`
are the localization at `f` of those over `V`. The statements for elements, with the module
structure over the functions on the basic open:

## Main results

* `DCAG.ModuleSectionExtension.exists_pow_smul_eq_res`: a multiple by a power of `f` of a section
  over the basic open extends to `V`.
* `DCAG.ModuleSectionExtension.exists_pow_smul_eq_zero`: a section over `V` that is zero on the
  basic open is annihilated by a power of `f`.
* `DCAG.ModuleSectionExtension.exists_pow_smul_eq_of_res_eq`: the same for two sections

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.ModuleSectionExtension

variable {X : Scheme.{u}}

/-- Restriction of the sections of a module. It is an abbreviation for the map of the presheaf, with
the inclusion as argument. -/
abbrev res (M : X.Modules) {V W : X.Opens} (h : W ≤ V) (x : Γ(M, V)) : Γ(M, W) :=
  M.presheaf.map (homOfLE h).op x

/-- Restriction of functions. It is an abbreviation for the map of the presheaf, with the inclusion
as argument. -/
abbrev resR {V W : X.Opens} (h : W ≤ V) (x : Γ(X, V)) : Γ(X, W) :=
  X.presheaf.map (homOfLE h).op x

/-- Restriction to the basic open of `f` is localization at `f`. -/
private theorem isLocalizedModule_away_restrictₗ (F : X.Modules) [F.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (f : Γ(X, V)) :
    letI := moduleOfLE F (X.basicOpen_le f)
    IsLocalizedModule.Away f (restrictₗ F (X.basicOpen_le f)) :=
  isLocalizedModule_restrictₗ F hV f rfl (X.basicOpen_le f)

/-- Let `F` be quasi-coherent, `V` an affine open and `f` a function on `V`. For every section `t`
over the basic open of `f` some `f ^ e • t` is the restriction of a section over `V`. -/
@[ega "I 1.4.1" "partial"]
theorem exists_pow_smul_eq_res (F : X.Modules) [F.IsQuasicoherent] {V : X.Opens}
    (hV : IsAffineOpen V) (f : Γ(X, V)) (t : Γ(F, X.basicOpen f)) :
    ∃ (e : ℕ) (c : Γ(F, V)),
      resR (X.basicOpen_le f) f ^ e • t = res F (X.basicOpen_le f) c := by
  let := moduleOfLE F (X.basicOpen_le f)
  have := isLocalizedModule_away_restrictₗ F hV f
  obtain ⟨e, c, hc⟩ := IsLocalizedModule.Away.surj (restrictₗ F (X.basicOpen_le f)) f t
  refine ⟨e, c, ?_⟩
  rw [← map_pow]
  exact hc

/-- Let `F` be quasi-coherent, `V` an affine open and `f` a function on `V`. A section over `V` that
is zero on the basic open of `f` is annihilated by a power of `f`. -/
@[ega "I 1.4.1" "partial"]
theorem exists_pow_smul_eq_zero (F : X.Modules) [F.IsQuasicoherent] {V : X.Opens}
    (hV : IsAffineOpen V) (f : Γ(X, V)) (c : Γ(F, V))
    (hc : res F (X.basicOpen_le f) c = 0) :
    ∃ e : ℕ, f ^ e • c = 0 := by
  let := moduleOfLE F (X.basicOpen_le f)
  have := isLocalizedModule_away_restrictₗ F hV f
  obtain ⟨⟨-, e, rfl⟩, he⟩ :=
    (IsLocalizedModule.eq_zero_iff (S := Submonoid.powers f)
      (restrictₗ F (X.basicOpen_le f))).mp hc
  exact ⟨e, he⟩

/-- Let `F` be quasi-coherent, `V` an affine open and `f` a function on `V`. Two sections over `V`
that agree on the basic open of `f` agree after multiplication with a power of `f`. -/
theorem exists_pow_smul_eq_of_res_eq (F : X.Modules) [F.IsQuasicoherent] {V : X.Opens}
    (hV : IsAffineOpen V) (f : Γ(X, V)) (c c' : Γ(F, V))
    (hc : res F (X.basicOpen_le f) c = res F (X.basicOpen_le f) c') :
    ∃ e : ℕ, f ^ e • c = f ^ e • c' := by
  let := moduleOfLE F (X.basicOpen_le f)
  have := isLocalizedModule_away_restrictₗ F hV f
  exact IsLocalizedModule.Away.exists_of_eq (f := restrictₗ F (X.basicOpen_le f)) f hc

/-- A function `f` acts bijectively on the sections of a module over its basic open. -/
theorem isUnit_algebraMap_end_basicOpen (M : X.Modules) {V : X.Opens} (f : Γ(X, V)) :
    letI := moduleOfLE M (X.basicOpen_le f)
    IsUnit (algebraMap Γ(X, V) (Module.End Γ(X, V) Γ(M, X.basicOpen f)) f) := by
  let := moduleOfLE M (X.basicOpen_le f)
  have h : IsUnit (resR (X.basicOpen_le f) f) := X.toRingedSpace.isUnit_res_basicOpen f
  obtain ⟨v, hv⟩ := h.exists_left_inv
  refine (Module.End.isUnit_iff _).mpr ⟨fun z₁ z₂ hz ↦ h.smul_left_cancel.mp hz, fun z ↦
    ⟨v • z, ?_⟩⟩
  change resR (X.basicOpen_le f) f • v • z = z
  rw [smul_smul, mul_comm, hv, one_smul]

end DCAG.ModuleSectionExtension
