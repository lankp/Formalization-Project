/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupUniversalLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup

/-!
# The universal property of the blowup of an algebraic space

## Main results

* `AlgebraicGeometry.Space.IsBlowupAlong.existsUnique_lift`: a morphism `y : Y ⟶ X` factors uniquely
  through the blowup of `X` in `Z` if the inverse image of `Z` in `Y` is an effective Cartier
  divisor.
* `AlgebraicGeometry.Space.isBlowupAlong_of_existsUnique_lift`: this property characterizes the
  blowup.

## References

* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X X' : AlgebraicSpaces B S hS}

/-- Let `b : X' ⟶ X` be the blowup of `X` in `Z`. A morphism `y : Y ⟶ X` such that the inverse image
of `Z` in `Y` is an effective Cartier divisor factors uniquely through `b`. -/
theorem IsBlowupAlong.existsUnique_lift {Z : ClosedSubspaces B S hS X.1} {b : X' ⟶ X}
    (hb : IsBlowupAlong B S hS Z b) {Y : AlgebraicSpaces B S hS} (y : Y ⟶ X)
    (hy : IsPullbackDefined B S hS y Z) :
    ∃! l : Y ⟶ X', l ≫ b = y := by
  obtain ⟨hb', ⟨t⟩⟩ := hb
  refine ⟨(t.from (⟨Over.mk y, hy⟩ : CartierOver B S hS Z)).hom.left, Over.w _, fun m hm ↦ ?_⟩
  exact congrArg (fun φ : (⟨Over.mk y, hy⟩ : CartierOver B S hS Z) ⟶ ⟨Over.mk b, hb'⟩ ↦
      φ.hom.left)
    (t.hom_ext (ObjectProperty.homMk (Over.homMk m hm)) (t.from _))

/-- A morphism `b : X' ⟶ X` is the blowup of `X` in `Z` if the inverse image of `Z` in `X'` is an
effective Cartier divisor and every morphism to `X` with this property factors uniquely through
`b`. -/
theorem isBlowupAlong_of_existsUnique_lift {Z : ClosedSubspaces B S hS X.1} {b : X' ⟶ X}
    (hb : IsPullbackDefined B S hS b Z)
    (H : ∀ (Y : AlgebraicSpaces B S hS) (y : Y ⟶ X), IsPullbackDefined B S hS y Z →
      ∃! l : Y ⟶ X', l ≫ b = y) :
    IsBlowupAlong B S hS Z b := by
  refine ⟨hb, ⟨IsTerminal.ofUniqueHom (fun W ↦ ObjectProperty.homMk
    (Over.homMk (H W.1.left W.1.hom W.2).choose
      (H W.1.left W.1.hom W.2).choose_spec.1)) ?_⟩⟩
  intro W m
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  exact (H W.1.left W.1.hom W.2).choose_spec.2 m.hom.left (Over.w m.hom)

end AlgebraicGeometry.Space

end
