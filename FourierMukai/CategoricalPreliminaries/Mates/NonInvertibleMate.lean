/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.Calculus
public import Mathlib.Algebra.Category.Grp.Adjunctions

/-!
# The mate of an isomorphism need not be an isomorphism

GL26 Remark 7.5(2): the mate correspondence does not preserve invertibility in general.  The witness
is the one [GL26] suggests, the free–forgetful adjunction between types and groups (Mathlib's
`GrpCat.adj`): the identity of the free functor is an isomorphism, its right mate is the unit of the
adjunction (Remark 7.5(1), `FourierMukai.CategoricalPreliminaries.unit_isMate`), and the unit is not
invertible at the empty type, whose free group is not empty.

## Main results

* `FourierMukai.CategoricalPreliminaries.not_isIso_grpCatAdj_unit_app_pEmpty`: the unit of
  `GrpCat.adj` is not an isomorphism at `PEmpty`.
* `FourierMukai.CategoricalPreliminaries.exists_isIso_not_isIso_mate`: **Remark 7.5(2)**
  (`rem:mate_of_iso_needs_not_be_iso`) and the first sentence of **Remark 10.6**: there is an
  isomorphism whose mate is not an isomorphism.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.

## Tags

mate, adjunction, counterexample
-/

public section

namespace FourierMukai.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor

universe u

/-- The unit of the free–forgetful adjunction between types and groups is not an isomorphism at
the empty type: the free group on no generators has an element, its unit. -/
theorem not_isIso_grpCatAdj_unit_app_pEmpty : ¬ IsIso (GrpCat.adj.{u}.unit.app PEmpty) := by
  intro h
  exact (inv (GrpCat.adj.{u}.unit.app PEmpty) (1 : FreeGroup PEmpty)).elim

/-- **Remark 7.5(2)** (`rem:mate_of_iso_needs_not_be_iso`); **Remark 10.6**, first sentence: the
mate of an isomorphism need not be an isomorphism.  For the free–forgetful adjunction
`F ⊣ G` between types and groups, the identity of `F` is an isomorphism, and its right mate under
the square with left `1 ⊣ 1` and right `F ⊣ G` is the unit of the adjunction (Remark 7.5(1)),
which is not invertible.

Source statement (Remark 7.5(2)): It is not true in general that the mate of an isomorphism is an
isomorphism. By \ref{rem:unit_counit_is_mate}, any adjunction whose unit or counit is not an
isomorphism is an example of such behaviour (consider e.g. the free-forgetful adjunction of sets
and groups).

Source statement (Remark 10.6, first sentence):
\Cref{prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms} does not follow formally merely
because $\alpha^{K^r}$ is an isomorphism. Indeed, a mate correspondence need not preserve
invertibility, see \Cref{rem:mate_of_iso_needs_not_be_iso}. -/
@[paper GL26 "rem:mate_of_iso_needs_not_be_iso",
  paper GL26 "10.6" "(a mate correspondence need not preserve invertibility)"]
theorem exists_isIso_not_isIso_mate :
    ∃ (C D : Type (u + 1)) (_ : Category.{u} C) (_ : Category.{u} D) (F : C ⥤ D) (G : D ⥤ C)
      (adj : F ⊣ G) (α : 𝟭 C ⋙ F ⟶ 𝟭 C ⋙ F),
      IsIso α ∧ ¬ IsIso (mate Adjunction.id adj α) := by
  refine ⟨Type u, GrpCat.{u}, inferInstance, inferInstance, _, _, GrpCat.adj, 𝟙 _,
    inferInstance, fun h ↦ not_isIso_grpCatAdj_unit_app_pEmpty ?_⟩
  rw [unit_isMate] at h
  simpa using NatIso.isIso_app_of_isIso ((𝟭 (Type u)).leftUnitor.hom ≫ GrpCat.adj.unit) PEmpty

end FourierMukai.CategoricalPreliminaries
