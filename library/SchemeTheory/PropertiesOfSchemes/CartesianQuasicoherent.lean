/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/CartesianQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.CartesianRestriction
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local

/-!
# Quasi-coherence and base change between affine opens

## Main results

* `DCAG.AlgebraicGeometry.CartesianQuasicoherent.isQuasicoherent_of_bijective_restriction`: a module
  `F` on a scheme `S` is quasi-coherent if `Γ(S, V') ⊗ Γ(F, V) ⟶ Γ(F, V')` is bijective for all
  affine opens `V' ⊆ V`.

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

/-- A module `F` on a scheme `S` is quasi-coherent if the map `Γ(S, V') ⊗ Γ(F, V) ⟶ Γ(F, V')`, the
tensor product over `Γ(S, V)`, is bijective for all affine opens `V' ⊆ V`. -/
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
