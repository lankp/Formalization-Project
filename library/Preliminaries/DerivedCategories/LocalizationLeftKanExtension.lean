/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/LocalizationLeftKanExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Right derived functors along the localization of cochain complexes

Let `D(𝒜)` be the derived category of an abelian category `𝒜`. A right derived functor for the
localization `K(𝒜) ⥤ D(𝒜)` of the homotopy category is also one for the localization of the category
of cochain complexes.

## Main definitions

* `CategoryTheory.Functor.cochainRightDerivedUnit`: the unit on cochain complexes that a unit on the
  homotopy category induces.

## Main results

* `CategoryTheory.Functor.isLeftKanExtension_of_isIso_of_isLocalization`: a functor out of a
  localization is a left Kan extension of its composition with the localization functor.
* `CategoryTheory.Functor.isRightDerivedFunctor_cochainRightDerivedUnit`: the statement on right
  derived functors.
-/

@[expose] public section

namespace CategoryTheory.Functor

open CategoryTheory Category Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

section

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H]

/-- Let `L : C ⥤ D` be a localization functor. A functor `G` out of `D` is the left Kan extension
along `L` of every functor isomorphic to `L ⋙ G`. -/
theorem isLeftKanExtension_of_isIso_of_isLocalization
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    {F : C ⥤ H} (G : D ⥤ H) (α : F ⟶ L ⋙ G) [IsIso α] :
    G.IsLeftKanExtension α := by
  rw [← Functor.isRightDerivedFunctor_iff_isLeftKanExtension _ _ W]
  exact Functor.isRightDerivedFunctor_of_inverts W _ (asIso α).symm

end

section

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{u₂} 𝒜]
  {H : Type u₃} [Category.{v₃} H]

/-- The natural transformation `F₀ ⟶ Q ⋙ G` on cochain complexes that `α : F₀ ⟶ quotient ⋙ F₁` and
`β : F₁ ⟶ Qh ⋙ G` induce. -/
noncomputable def cochainRightDerivedUnit
    {F₀ : CochainComplex 𝒜 ℤ ⥤ H} {F₁ : HomotopyCategory 𝒜 (ComplexShape.up ℤ) ⥤ H}
    (α : F₀ ⟶ HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ) ⋙ F₁)
    {G : DerivedCategory 𝒜 ⥤ H} (β : F₁ ⟶ DerivedCategory.Qh ⋙ G) :
    F₀ ⟶ DerivedCategory.Q ⋙ G :=
  α ≫ whiskerLeft (HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)) β ≫
    (associator _ _ _).inv ≫ whiskerRight (DerivedCategory.quotientCompQhIso 𝒜).hom G

/-- The component of `cochainRightDerivedUnit α β` at a cochain complex. -/
@[simp]
lemma cochainRightDerivedUnit_app
    {F₀ : CochainComplex 𝒜 ℤ ⥤ H} {F₁ : HomotopyCategory 𝒜 (ComplexShape.up ℤ) ⥤ H}
    (α : F₀ ⟶ HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ) ⋙ F₁)
    {G : DerivedCategory 𝒜 ⥤ H} (β : F₁ ⟶ DerivedCategory.Qh ⋙ G)
    (K : CochainComplex 𝒜 ℤ) :
    (cochainRightDerivedUnit α β).app K = α.app K ≫
      β.app ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj K) ≫
        G.map ((DerivedCategory.quotientCompQhIso 𝒜).hom.app K) := by
  simp [cochainRightDerivedUnit]

/-- The morphism `cochainRightDerivedUnit α β` is invertible at every complex at which `α` and `β`
are. -/
lemma isIso_cochainRightDerivedUnit_app
    {F₀ : CochainComplex 𝒜 ℤ ⥤ H} {F₁ : HomotopyCategory 𝒜 (ComplexShape.up ℤ) ⥤ H}
    (α : F₀ ⟶ HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ) ⋙ F₁)
    {G : DerivedCategory 𝒜 ⥤ H} (β : F₁ ⟶ DerivedCategory.Qh ⋙ G)
    (K : CochainComplex 𝒜 ℤ) [IsIso (α.app K)]
    [IsIso (β.app ((HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ)).obj K))] :
    IsIso ((cochainRightDerivedUnit α β).app K) := by
  rw [cochainRightDerivedUnit_app]
  infer_instance

/-- If `G` is the right derived functor of `F₁` for the localization of the homotopy category at the
quasi-isomorphisms, then it is the right derived functor of `quotient ⋙ F₁` for the localization of
the category of cochain complexes at the quasi-isomorphisms. -/
theorem isRightDerivedFunctor_cochainRightDerivedUnit
    {F₀ : CochainComplex 𝒜 ℤ ⥤ H} {F₁ : HomotopyCategory 𝒜 (ComplexShape.up ℤ) ⥤ H}
    (α : F₀ ⟶ HomotopyCategory.quotient 𝒜 (ComplexShape.up ℤ) ⋙ F₁) [IsIso α]
    {G : DerivedCategory 𝒜 ⥤ H} (β : F₁ ⟶ DerivedCategory.Qh ⋙ G)
    [G.IsRightDerivedFunctor β (HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ))] :
    G.IsRightDerivedFunctor (cochainRightDerivedUnit α β)
      (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)) := by
  have h₁ : F₁.IsLeftKanExtension α :=
    isLeftKanExtension_of_isIso_of_isLocalization _
      (HomologicalComplex.homotopyEquivalences 𝒜 (ComplexShape.up ℤ)) _ _
  have h₂ : G.IsLeftKanExtension β := by
    rwa [← isRightDerivedFunctor_iff_isLeftKanExtension _ _
      (HomotopyCategory.quasiIso 𝒜 (ComplexShape.up ℤ))]
  rw [isRightDerivedFunctor_iff_isLeftKanExtension]
  exact (isLeftKanExtension_iff_postcompose (α := α) DerivedCategory.Q
    (DerivedCategory.quotientCompQhIso 𝒜) β (cochainRightDerivedUnit α β) rfl).mp h₂

end

end CategoryTheory.Functor

end
