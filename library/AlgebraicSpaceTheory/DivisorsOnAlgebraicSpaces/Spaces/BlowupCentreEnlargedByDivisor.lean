/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupCentreEnlargedByDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupDominating
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Enlarging the centre of a blowup by an effective Cartier divisor

Let `Z` and `D` be closed subspaces of an algebraic space `𝔅`, and `Z + D` the closed subspace cut
out by the product of their ideals (Stacks 083U).  A blowup of `𝔅` in `Z` along which the inverse
image of `D` is an effective Cartier divisor is also the blowup of `𝔅` in `Z + D` (Stacks 0867, part
(1)).

## Main results

* `AlgebraicGeometry.Space.isPullbackDefined_sumClosedSubspaces_iff`: the inverse image of a sum is
  an effective Cartier divisor exactly when those of the summands are.
* `AlgebraicGeometry.Space.isBlowupAlong_sumClosedSubspaces`: the blowup in `Z` is the blowup in
  `Z + D`.

## References

* [Stacks Project, Tag 0867](https://stacks.math.columbia.edu/tag/0867)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
* [Stacks Project, Tag 083W](https://stacks.math.columbia.edu/tag/083W)
* [Stacks Project, Tag 0840](https://stacks.math.columbia.edu/tag/0840)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

universe v u

/-- A terminal object of a full subcategory is terminal in every smaller full subcategory that
contains it. -/
def isTerminalOfLe {C : Type u} [Category.{v} C] {P Q : ObjectProperty C}
    (hQP : ∀ Y : C, Q Y → P Y) {X : C} (hPX : P X) (hQX : Q X)
    (h : IsTerminal (⟨X, hPX⟩ : P.FullSubcategory)) :
    IsTerminal (⟨X, hQX⟩ : Q.FullSubcategory) :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ homMk (h.from ⟨Y.obj, hQP Y.obj Y.property⟩).hom)
    fun Y m ↦ hom_ext Q <| (congrArg InducedCategory.Hom.hom <| h.hom_ext
      (homMk (X := (⟨Y.obj, hQP Y.obj Y.property⟩ : P.FullSubcategory)) m.hom)
      (h.from ⟨Y.obj, hQP Y.obj Y.property⟩) :)

end CategoryTheory.ObjectProperty

namespace AlgebraicGeometry.Space

universe u

section

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The inverse image of a sum of two closed subspaces is an effective Cartier divisor exactly when
the inverse images of both summands are (Stacks 083W and 0840). -/
theorem isPullbackDefined_sumClosedSubspaces_iff {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    IsPullbackDefined B S hS f (sumClosedSubspaces B S hS X D₁ D₂) ↔
      IsPullbackDefined B S hS f D₁ ∧ IsPullbackDefined B S hS f D₂ :=
  ⟨fun h ↦ ⟨isPullbackDefined_left_of_sumClosedSubspaces f D₁ D₂ h,
      isPullbackDefined_right_of_sumClosedSubspaces f D₁ D₂ h⟩,
    fun h ↦ isPullbackDefined_sumClosedSubspaces B S hS f D₁ D₂ h.1 h.2⟩

end

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `b : B' ⟶ 𝔅` be the blowup of `𝔅` in a closed subspace `Z`, and `D` a closed subspace whose
inverse image along `b` is an effective Cartier divisor.  Then `b` is the blowup of `𝔅` in `Z + D`
(Stacks 0867, part (1)). -/
theorem isBlowupAlong_sumClosedSubspaces {𝔅 B' : AlgebraicSpaces B S hS}
    (Z D : ClosedSubspaces B S hS 𝔅.1) {b : B' ⟶ 𝔅} (hb : IsBlowupAlong B S hS Z b)
    (hbD : IsPullbackDefined B S hS b D) :
    IsBlowupAlong B S hS (sumClosedSubspaces B S hS 𝔅 Z D) b := by
  obtain ⟨hcart, ⟨ht⟩⟩ := hb
  exact ⟨(isPullbackDefined_sumClosedSubspaces_iff b Z D).2 ⟨hcart, hbD⟩,
    ⟨ObjectProperty.isTerminalOfLe
      (fun Y hY ↦ ((isPullbackDefined_sumClosedSubspaces_iff Y.hom Z D).1 hY).1) hcart _ ht⟩⟩

end AlgebraicGeometry.Space

end
