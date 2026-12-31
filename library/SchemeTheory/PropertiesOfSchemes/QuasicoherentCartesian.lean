/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.CartesianRestriction
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange

/-!
# A quasi-coherent module is cartesian on affine opens

For affine opens `U ≤ V` of a scheme and a quasi-coherent module `F`, the comparison
`Γ(X, U) ⊗_{Γ(X, V)} Γ(F, V) ⟶ Γ(F, U)` is bijective.  `CartesianQuasicoherent` has the converse.

## Main results

* `DCAG.AlgebraicGeometry.CartesianQuasicoherent.bijective_restrictionBaseChange_of_isQuasicoherent`
* `DCAG.AlgebraicGeometry.CartesianQuasicoherent.isIso_restrictionBaseChange_of_isQuasicoherent`

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0GZX](https://stacks.math.columbia.edu/tag/0GZX)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.AlgebraicGeometry.CartesianQuasicoherent

variable {X : Scheme.{u}}

/-- For affine opens `U ≤ V` and a quasi-coherent module `F`, the comparison
`Γ(X, U) ⊗_{Γ(X, V)} Γ(F, V) ⟶ Γ(F, U)` is bijective. -/
theorem bijective_restrictionBaseChange_of_isQuasicoherent (F : X.Modules) [F.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U ≤ V) :
    Function.Bijective (DCAG.PresheafOfModules.restrictionBaseChange
      (R := X.presheaf) F.val (homOfLE h).op) := by
  let := algebraOfLE X h
  let := moduleOfLE F h
  let := isScalarTowerOfLE F h
  have hbc := isBaseChange_restrictₗ F hU hV h
  have key : ∀ x, (DCAG.PresheafOfModules.restrictionBaseChange
      (R := X.presheaf) F.val (homOfLE h).op).hom x = hbc.equiv x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a m =>
        exact (DCAG.PresheafOfModules.restrictionBaseChange_tmul (R := X.presheaf) F.val
          (homOfLE h).op a m).trans (IsBaseChange.equiv_tmul hbc a m).symm
    | add z w h1 h2 =>
        refine (map_add _ z w).trans (Eq.trans ?_ (map_add hbc.equiv z w).symm)
        exact congrArg₂ (· + ·) h1 h2
  refine ⟨fun x y hxy ↦ hbc.equiv.injective ((key x).symm.trans (hxy.trans (key y))),
    fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hbc.equiv.surjective y
  exact ⟨x, (key x).trans hx⟩

/-- For affine opens `U ≤ V` and a quasi-coherent module `F`, the comparison
`Γ(X, U) ⊗_{Γ(X, V)} Γ(F, V) ⟶ Γ(F, U)` is an isomorphism of modules. -/
theorem isIso_restrictionBaseChange_of_isQuasicoherent (F : X.Modules) [F.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U ≤ V) :
    IsIso (DCAG.PresheafOfModules.restrictionBaseChange
      (R := X.presheaf) F.val (homOfLE h).op) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_restrictionBaseChange_of_isQuasicoherent F hU hV h)

end DCAG.AlgebraicGeometry.CartesianQuasicoherent
