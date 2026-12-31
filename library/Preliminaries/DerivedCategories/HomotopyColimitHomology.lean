/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits

/-!
# The cohomology of a homotopy colimit

In the derived category of an abelian category with exact colimits over `ℕ`, the cohomology of the
homotopy colimit of a sequence is the colimit of the cohomology of its terms ([Stacks, Tag 0CRK]).

## Main results

* `DerivedCategory.exists_isColimit_homologyFunctor_of_isHomotopyColimitWith`: the statement above,
  with the maps to the colimit induced by the coprojections of the homotopy colimit.

## References

* [Stacks Project, Tag 0CRK](https://stacks.math.columbia.edu/tag/0CRK)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

/-- **The cohomology of a homotopy colimit is the colimit of the cohomologies**
([Stacks, Tag 0CRK], `CategoryTheory.Pretriangulated.exists_iso_colimit_of_isHomotopyColimit`), in
the derived category of an abelian category with exact colimits over `ℕ`. -/
theorem exists_isColimit_homologyFunctor_of_isHomotopyColimitWith {A : Type u} [Category.{v} A]
    [Abelian A] [HasDerivedCategory.{w} A] [HasColimitsOfShape ℕ A]
    [HasExactColimitsOfShape ℕ A] {F : ℕ ⥤ DerivedCategory A} [HasCoproduct F.obj]
    {K : DerivedCategory A} {c : ∀ s, F.obj s ⟶ K} (h : IsHomotopyColimitWith F K c) (n : ℤ) :
    ∃ t : F ⋙ homologyFunctor A n ⟶ (Functor.const ℕ).obj ((homologyFunctor A n).obj K),
      Nonempty (IsColimit (Cocone.mk _ t)) ∧ ∀ s, t.app s = (homologyFunctor A n).map (c s) := by
  have := hasCountableCoproducts_of_hasColimitsOfShape_nat (A := A)
  have := countableAB4_of_hasExactColimitsOfShape_nat (A := A)
  have := DerivedCategory.preservesColimitsOfShape_discrete_homologyFunctor A ℕ n
  obtain ⟨p, q, hT, hp⟩ := h
  obtain ⟨e, he⟩ := exists_iso_colimit_of_isHomotopyColimit F (homologyFunctor A n) p q hT
  exact ⟨(colimit.cocone (F ⋙ homologyFunctor A n)).ι ≫ (Functor.const ℕ).map e.hom,
    ⟨(colimit.isColimit (F ⋙ homologyFunctor A n)).extendIso e.hom⟩,
    fun s ↦ (he s).trans (congrArg _ (hp s))⟩

end DerivedCategory
