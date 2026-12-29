/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/CartesianQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.CartesianRestriction
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local

/-!
# Quasi-coherence from the cartesian condition on affine opens

Let `S` be a scheme and let `F` be an `𝒪_S`-module.  For opens `V' ≤ V` of `S` the restriction
map of `F` has a base-change comparison `Γ(S, V') ⊗_{Γ(S, V)} Γ(F, V) ⟶ Γ(F, V')`, namely
`DCAG.PresheafOfModules.restrictionBaseChange`.  This file proves that `F` is quasi-coherent as
soon as that comparison is bijective for every pair of *affine* opens `V' ≤ V`.

Only the basic opens of an affine open are needed: for `a : Γ(S, V)` the open `S.basicOpen a` is
affine and `Γ(S, S.basicOpen a)` is the localization of `Γ(S, V)` away from `a`, so bijectivity of
the comparison says exactly that `Γ(F, S.basicOpen a)` is the localization of `Γ(F, V)` away from
`a`, which is the criterion
`DCAG.AlgebraicGeometry.TorsionQuasicoherent.isQuasicoherent_of_isLocalizedModule_restrictₗ`.

## Main results

* `DCAG.AlgebraicGeometry.CartesianQuasicoherent.isQuasicoherent_of_bijective_restriction`:
  **a module whose base-change comparison is bijective on every pair of nested affine opens is
  quasi-coherent.**

## Implementation notes

`DCAG.PresheafOfModules.restrictionBaseChange` and the comparison map underlying
`IsBaseChange` are the same map: both are `Γ(S, V')`-linear and both send `1 ⊗ₜ x` to the
restriction of `x`, the first by
`DCAG.PresheafOfModules.restrictionBaseChange_one_tmul`.  So the bijectivity hypothesis is fed
to `IsBaseChange.of_equiv` directly, with no induction over the tensor product, and
`isLocalizedModule_iff_isBaseChange` converts the conclusion into the localization statement.

## References

* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open DCAG.AlgebraicGeometry.TorsionQuasicoherent

universe u

namespace DCAG.AlgebraicGeometry.CartesianQuasicoherent

variable {S : Scheme.{u}}

/-- **A module whose restriction maps are base-change bijections between affine opens is
quasi-coherent.**  Applied to a basic open `S.basicOpen a` of an affine open `V`, the hypothesis
says that the sections over `S.basicOpen a` are the localization away from `a` of the sections
over `V`. -/
theorem isQuasicoherent_of_bijective_restriction (F : S.Modules)
    (h : ∀ V V' : S.Opens, IsAffineOpen V → IsAffineOpen V' → ∀ hle : V' ≤ V,
      Function.Bijective (DCAG.PresheafOfModules.restrictionBaseChange
        (R := S.presheaf) F.val (homOfLE hle).op)) :
    F.IsQuasicoherent := by
  refine isQuasicoherent_of_isLocalizedModule_restrictₗ F fun U hU a ↦ ?_
  let := moduleOfLE F (S.basicOpen_le a)
  have hloc : IsLocalization.Away a Γ(S, S.basicOpen a) := hU.isLocalization_basicOpen a
  have htow : IsScalarTower Γ(S, U) Γ(S, S.basicOpen a) Γ(F, S.basicOpen a) :=
    isScalarTowerOfLE F (S.basicOpen_le a)
  refine (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) Γ(S, S.basicOpen a)
    (restrictₗ F (S.basicOpen_le a))).mpr
    (IsBaseChange.of_equiv (LinearEquiv.ofBijective
      (DCAG.PresheafOfModules.restrictionBaseChange (R := S.presheaf) F.val
        (homOfLE (S.basicOpen_le a)).op).hom
      (h U (S.basicOpen a) hU (hU.basicOpen a) (S.basicOpen_le a))) fun x ↦ ?_)
  exact DCAG.PresheafOfModules.restrictionBaseChange_one_tmul (R := S.presheaf) F.val _ x

end DCAG.AlgebraicGeometry.CartesianQuasicoherent

end
