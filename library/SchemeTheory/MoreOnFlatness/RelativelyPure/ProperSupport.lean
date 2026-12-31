/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/ProperSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity

/-!
# Modules on proper schemes are universally pure

## Main results

* `AlgebraicGeometry.isUniversallyPureRelative_of_isProper`: a quasi-coherent module of finite type
  on a scheme proper over `S` is universally pure relative to `S`.
* `AlgebraicGeometry.isSchemeUniversallyPureRelative_of_isProper`: a scheme proper over `S` is
  universally pure relative to `S`.

## References

* [Stacks Project, Tag 05K3](https://stacks.math.columbia.edu/tag/05K3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An impurity diagram in which the closure of the chosen point has closed image in the test scheme
is not an impurity. -/
private theorem not_isImpurity_of_isClosed_image_closure (P : PrePureSituation.{u})
    (D : ImpurityDiagram P) (h : IsClosed (D.toT.base '' closure {D.xi})) : ¬ IsImpurity P D := by
  rintro ⟨-, hD⟩
  obtain ⟨y, hy, hyt⟩ := D.specializes.mem_closed h ⟨D.xi, subset_closure rfl, D.xi_liesOver⟩
  refine Set.eq_empty_iff_forall_notMem.mp hD y ⟨hy, ?_⟩
  rw [D.toT.range_fiberι]
  exact hyt

/-- A quasi-coherent module of finite type on a scheme proper over `S` is universally pure relative
to `S`. -/
@[stacks 05K3 "part (2)"]
theorem isUniversallyPureRelative_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] :
    IsUniversallyPureRelative f F := by
  intro s D
  refine not_isImpurity_of_isClosed_image_closure _ D ?_
  have : UniversallyClosed D.toT := MorphismProperty.of_isPullback D.isPullback inferInstance
  exact D.toT.isClosedMap _ isClosed_closure

/-- A scheme proper over `S` is universally pure relative to `S`. -/
@[stacks 05K3 "part (3)"]
theorem isSchemeUniversallyPureRelative_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    @IsUniversallyPureRelative.{u} X S f _ _ (SheafOfModules.unit.{u} X.ringCatSheaf)
      (structureSheaf_isFiniteType X)
      (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X) :=
  have : (SheafOfModules.unit.{u} X.ringCatSheaf).IsFiniteType := structureSheaf_isFiniteType X
  isUniversallyPureRelative_of_isProper f (SheafOfModules.unit.{u} X.ringCatSheaf)

end AlgebraicGeometry
