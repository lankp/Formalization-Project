/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/InjectiveQcoh/IdealPowerQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple

/-!
# The powers of a quasi-coherent ideal are quasi-coherent

Let `X` be a scheme and `I` a quasi-coherent ideal of `X`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.submodule_eq_of_obj_affineOpens_eq`: a submodule is determined
  by its sections over the affine opens.
* `AlgebraicGeometry.idealPowerMultiple_unit_obj_affineOpens`: the sections of `I ^ n • 𝒪_X` over an
  affine open `U` are `I(U) ^ n`.
* `AlgebraicGeometry.idealPowerMultiple_unit_isQuasicoherent`: the module `I ^ n • 𝒪_X` is
  quasi-coherent.

## References

* [Stacks Project, Tag 01QO](https://stacks.math.columbia.edu/tag/01QO)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.RegularIdealSheaf (kernelSubmodule kernelSubmoduleIso)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A section is in a submodule if its restrictions to the affine opens are. -/
private theorem mem_of_restrict_mem_affineOpens {M : X.Modules} (P : M.Submodule)
    {V : (Opens X)ᵒᵖ} (s : M.val.obj V)
    (h : ∀ (W : X.affineOpens) (hWV : W.1 ≤ V.unop),
      M.val.map (homOfLE hWV).op s ∈ P.toSubmodule.obj (op W.1)) :
    s ∈ P.toSubmodule.obj V := by
  refine P.isSheaf s ?_
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  obtain ⟨_, ⟨W, hWaff, rfl⟩, hxW, hWV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.unop.2
  exact ⟨(⟨W, hWaff⟩ : X.affineOpens), homOfLE hWV, h ⟨W, hWaff⟩ hWV, hxW⟩

/-- Two submodules with the same sections over all affine opens are equal. -/
public theorem submodule_eq_of_obj_affineOpens_eq {M : X.Modules} (N P : M.Submodule)
    (h : ∀ U : X.affineOpens, N.toSubmodule.obj (op U) = P.toSubmodule.obj (op U)) : N = P := by
  have key : ∀ (A B : M.Submodule),
      (∀ U : X.affineOpens, A.toSubmodule.obj (op U) = B.toSubmodule.obj (op U)) →
      ∀ (V : (Opens X)ᵒᵖ) (s : M.val.obj V), s ∈ A.toSubmodule.obj V →
        s ∈ B.toSubmodule.obj V := fun A B hAB V s hs =>
    mem_of_restrict_mem_affineOpens B s fun W _ => by
      rw [← hAB W]
      exact A.toSubmodule.map_mem _ hs
  exact SheafOfModules.Submodule.ext <| PresheafOfModules.Submodule.ext fun V =>
    le_antisymm (key N P h V) (key P N (fun U => (h U).symm) V)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

open Scheme.Modules

variable {X : Scheme.{u}}

/-- The sections over an affine open `U` of the kernel of `𝒪_X ⟶ i_* 𝒪_Z`, for the closed subscheme
`Z` of `I`, are `I(U)`. -/
public lemma kernelSubmodule_subschemeι_obj_affineOpens (I : X.IdealSheafData)
    (U : X.affineOpens) :
    (kernelSubmodule
        (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)).toSubmodule.obj
        (op U.1) = I.ideal U :=
  I.ker_subschemeι_app U

/-- The product of an ideal `J` of `Γ(X, U)` with `Γ(X, U)` is `J`. -/
public lemma ideal_smul_top_unit (U : X.Opens) (J : Ideal Γ(X, U)) :
    J • (⊤ : Submodule Γ(X, U)
        Γ(show X.Modules from SheafOfModules.unit X.ringCatSheaf, U)) =
      (show Submodule Γ(X, U)
        Γ(show X.Modules from SheafOfModules.unit X.ringCatSheaf, U) from J) := by
  change J • (⊤ : Ideal Γ(X, U)) = J
  simp

/-- The sections of `I ^ n • 𝒪_X` over an affine open `U` are `I(U) ^ n`. -/
public lemma idealPowerMultiple_unit_obj_affineOpens (I : X.IdealSheafData) (n : ℕ)
    (U : X.affineOpens) :
    (idealPowerMultiple I n (SheafOfModules.unit X.ringCatSheaf)).toSubmodule.obj (op U.1) =
      I.ideal U ^ n := by
  have hPK : idealPowerMultiple I n (SheafOfModules.unit X.ringCatSheaf) ≤
      kernelSubmodule
        (SheafOfModules.unitToPushforwardObjUnit (I ^ n).subschemeι.toRingCatSheafHom) := by
    refine (idealPowerMultiple_le_iff I n (SheafOfModules.unit X.ringCatSheaf) _).2 fun V => ?_
    rw [kernelSubmodule_subschemeι_obj_affineOpens (I ^ n) V,
      Scheme.IdealSheafData.ideal_pow, ideal_smul_top_unit]
    exact le_rfl
  refine le_antisymm ?_ ?_
  · have hle := hPK (op U.1)
    rwa [kernelSubmodule_subschemeι_obj_affineOpens (I ^ n) U,
      Scheme.IdealSheafData.ideal_pow] at hle
  · refine le_trans (le_of_eq ?_)
      (le_idealPowerMultiple_obj I n (SheafOfModules.unit X.ringCatSheaf) U)
    exact (ideal_smul_top_unit U.1 (I.ideal U ^ n)).symm

/-- The module `I ^ n • 𝒪_X` is quasi-coherent. -/
public lemma idealPowerMultiple_unit_isQuasicoherent (I : X.IdealSheafData) (n : ℕ) :
    (((idealPowerMultiple I n (SheafOfModules.unit X.ringCatSheaf)).toSheafOfModules :
      X.Modules)).IsQuasicoherent := by
  have hEq : idealPowerMultiple I n (SheafOfModules.unit X.ringCatSheaf) =
      kernelSubmodule
        (SheafOfModules.unitToPushforwardObjUnit (I ^ n).subschemeι.toRingCatSheafHom) := by
    refine submodule_eq_of_obj_affineOpens_eq _ _ fun U => ?_
    rw [idealPowerMultiple_unit_obj_affineOpens,
      kernelSubmodule_subschemeι_obj_affineOpens (I ^ n) U, Scheme.IdealSheafData.ideal_pow]
    rfl
  rw [hEq]
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (kernelSubmoduleIso _).symm
    (DCAG.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf
      (I ^ n).subschemeι)

end AlgebraicGeometry

end

end
