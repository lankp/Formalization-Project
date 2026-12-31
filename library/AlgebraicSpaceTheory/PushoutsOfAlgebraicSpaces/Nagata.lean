/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/Nagata.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.NoetherianReduction
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Relocalize

/-!
# Nagata's compactification theorem for algebraic spaces

## Main results

* `AlgebraicGeometry.Space.hasCompactification_of_isSeparated_of_isFiniteType`: a separated morphism
  of finite type to a quasi-compact and quasi-separated algebraic space has a compactification

## References

* [Stacks Project, Tag 0F4D](https://stacks.math.columbia.edu/tag/0F4D)
* [B. Conrad, M. Lieblich, M. Olsson, *Nagata compactification for algebraic spaces*][CLO]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Nagata's compactification theorem.**  Let `Y` be a quasi-compact and quasi-separated algebraic
space over `S`, and `f : X ⟶ Y` a separated morphism of finite type.  Then `f` has a
compactification. -/
@[stacks 0F4D]
theorem hasCompactification_of_isSeparated_of_isFiniteType
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) (f : X ⟶ Y) (hsep : IsSeparated B S hS f)
    (hft : IsFiniteType B S hS f) : HasCompactification B S hS f := by
  let g : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  refine (hasCompactification_relocalize_iff g hY f).1 ?_
  exact hasCompactification_of_isSeparated_of_isFiniteType_specInt _
    (isAlgebraicSpace_viewOver B S (⊤_ Scheme.{u}) hS B.contains_terminal g X hX)
    (isAlgebraicSpace_viewOver B S (⊤_ Scheme.{u}) hS B.contains_terminal g Y hY)
    ((isQuasiCompactSpace_relocalize_iff B S hS (⊤_ Scheme.{u}) B.contains_terminal g Y).2 hYqc)
    (isAbsolutelyQuasiSeparated_viewOverIntegers B S hS Y hYqs)
    (isSeparated_relocalize B S hS B.contains_terminal g hsep)
    ((isFiniteType_relocalize_iff B S hS (⊤_ Scheme.{u}) B.contains_terminal g f).2 hft)

end AlgebraicGeometry.Space
