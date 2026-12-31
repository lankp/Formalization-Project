/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/NoetherianApproximation/Absolute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.NoetherianSystem
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.Induction

/-!
# Absolute Noetherian approximation

A quasi-compact and quasi-separated scheme is the inverse limit of a directed system of schemes of
finite type over the integers whose transition morphisms are affine. This is the case of the empty
open in `AlgebraicGeometry.exists_finiteTypeApproximation_card_le`.

## Main results

* `AlgebraicGeometry.exists_isLimit_finiteType`: absolute Noetherian approximation.
* `AlgebraicGeometry.exists_limitNoetherianSituation`: the same as a `LimitNoetherianSituation`.

## References

* [Stacks Project, Tag 01ZA](https://stacks.math.columbia.edu/tag/01ZA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- A quasi-compact and quasi-separated scheme is the inverse limit of a directed system of schemes
of finite type over the integers with affine transition morphisms. -/
@[stacks 01ZA]
theorem exists_isLimit_finiteType (S : Scheme.{u}) [CompactSpace S]
    [QuasiSeparatedSpace S] :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D),
      (∀ {i j : Iᵒᵖ} (v : i ⟶ j), IsAffineHom (D.map v)) ∧
      (∀ i, LocallyOfFiniteType (terminal.from (D.obj i))) ∧
      (∀ i, QuasiCompact (terminal.from (D.obj i))) ∧
      Nonempty (IsLimit c) ∧ c.pt = S :=
  let A := absoluteFiniteTypeApproximation S
  let _ : Preorder A.indexType := A.indexPreorder
  let e : A.indexTypeᵒᵖ ≌ A.indexTypeᵒᵈ := (orderDualEquivalence A.indexType).symm
  ⟨A.indexType, A.indexPreorder, A.indexNonempty, A.indexDirected,
    e.functor ⋙ A.ambient, (Cone.mk S A.ambientCone).whisker e.functor,
    fun _ ↦ A.transition_affine _, fun _ ↦ A.locallyOfFiniteType _,
    fun _ ↦ A.quasiCompact _, ⟨A.ambientCone_isLimit.whiskerEquivalence e⟩, rfl⟩

/-- A quasi-compact quasi-separated scheme is the limit of a directed inverse system of Noetherian
schemes of finite type over the integers with affine transition morphisms. -/
theorem exists_limitNoetherianSituation (S : Scheme.{u}) [CompactSpace S]
    [QuasiSeparatedSpace S] :
    ∃ (J : Type u) (_ : Preorder J) (_ : Nonempty J) (_ : IsDirected J (· ≤ ·))
      (D : LimitNoetherianSituation.{u, u} J), D.limitScheme = S ∧
        ∀ i : J, LocallyOfFiniteType (terminal.from (D.system.obj (op i))) := by
  obtain ⟨J, _, _, _, D, c, haff, hft, hqc, ⟨hc⟩, hS⟩ := exists_isLimit_finiteType S
  exact ⟨J, inferInstance, inferInstance, inferInstance,
    { system := D
      noetherian := fun i ↦ isNoetherian_of_locallyOfFiniteType_terminal_from _
      transition_affine := fun f ↦ haff f
      limitCone := c
      isLimit := hc }, hS, fun i ↦ hft _⟩

end AlgebraicGeometry
