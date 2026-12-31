/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
import Preliminaries.CohomologyOnSites.Slice.FlatLocality
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import SchemeTheory.Divisors.AssociatedPoints.Vanishing
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Defs
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealMultipleGlobalFunctionsBound
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import Preliminaries.ModulesOnSites.Sheaf.MonoImageSubsheaf

/-!
# Global functions in the powers of an ideal of the base

Let `q : W ⟶ Spec A` be a proper morphism of algebraic spaces with `A` Noetherian and
`A ⟶ Γ(W, 𝒪_W)` bijective, and let `I` be an ideal of `A`.  By the theorem on formal functions in
the form of [Stacks, Tag 08AX], an element of `A` whose image in `Γ(W, 𝒪_W)` lies in `I^{b+c} 𝒪_W`
lies in `Iᵇ`, for a constant `c` which does not depend on `b`.

## Main results

* `DCAG.DirectImageLocalization.exists_le_pow_of_baseIdealSheaf_le`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of
  Theorem 7.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08AX.

## Tags

proper morphism, global functions, Rees algebra, powers of an ideal
-/

public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open scoped IsMulCommutative

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- A section of `J 𝒪_W` is the image of a section of the multiple of `𝒪_W` by `J`. -/
private theorem mem_range_of_mem_baseIdealSheaf (q : W ⟶ schemeSpace U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) (A : (SmallEtale B S hS W.1)ᵒᵖ)
    {x : (SheafOfModules.unit (structureRingSheaf B S hS W)).val.obj A}
    (hx : x ∈ (baseIdealSheaf q J).obj A) :
    x ∈ Set.range ((idealMultipleι (globalFunctionsOfMap q)
      (SheafOfModules.unit (structureRingSheaf B S hS W)) J).val.app A) :=
  have := mono_idealMultipleι (globalFunctionsOfMap q)
    (SheafOfModules.unit (structureRingSheaf B S hS W)) J
  (DCAG.SheafOfModules.ImageSubsheaf.mem_imageSubmodule_obj_iff_of_mono _ _).1 hx

/-- Let `q : W ⟶ Spec A` be a proper morphism with `A` Noetherian and `A ⟶ Γ(W, 𝒪_W)` bijective, and
let `I` be an ideal of `A`.  There is a `c` such that every ideal `J` of `A` with
`J 𝒪_W ⊆ I^{b+c} 𝒪_W` lies in `Iᵇ`, for all `b`.  This is AxiomMath's
`AlgebraicGeometry.Space.exists_mem_map_pow_of_isProper` ([Stacks, Tag 08AX] in degree `0`). -/
theorem exists_le_pow_of_baseIdealSheaf_le [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)]
    (q : W ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U)) (hq : IsProperHom q)
    (hb : Function.Bijective (globalFunctionsOfMap q))
    (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    ∃ c : ℕ, ∀ (b : ℕ) (J : Ideal Γ((toScheme B S hS).obj U, ⊤)),
      baseIdealSheaf q J ≤ baseIdealSheaf q (I ^ (b + c)) → J ≤ I ^ b := by
  have : Fact (HasEtaleLocalProperty B S hS W.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :=
    ⟨(BaseChange.isNoetherianSpace_of_isProperHom q hU hq).2.2⟩
  obtain ⟨c, hc⟩ := exists_mem_map_pow_of_isProper q hq I
  refine ⟨c, fun b J h a ha ↦ ?_⟩
  have h₁ : globalFunctionsOfMap q a ∈ (I ^ (b + c - c)).map (globalFunctionsOfMap q) :=
    hc (b + c) (Nat.le_add_left c b)
      ⟨(globalFunctionsOfMap q a).1, (globalFunctionsOfMap q a).2⟩ fun A ↦
      mem_range_of_mem_baseIdealSheaf q _ A (h A (map_le_ringHomIdealSheaf_obj (hX := W.2)
        (φ := globalFunctionsOfMap q) J A.unop (Ideal.mem_map_of_mem _ ha)))
  obtain ⟨a', ha', e⟩ := (Ideal.mem_map_iff_of_surjective (globalFunctionsOfMap q) hb.2).1 h₁
  obtain rfl : a' = a := hb.1 e
  exact (congrArg (a' ∈ I ^ ·) (Nat.add_sub_cancel b c)).mp ha'

end DCAG.DirectImageLocalization
