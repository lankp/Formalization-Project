/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/KInjective/RealizeDerivedIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Morphisms in the derived category to a K-injective complex

## Main definitions

* `CochainComplex.realizeDerivedIso`: a morphism of complexes `L ⟶ I` that induces a given
  isomorphism in the derived category, for `I` K-injective.

## Main results

* `CochainComplex.exists_quasiIso_of_isKInjective_of_iso`: such a morphism exists and is a
  quasi-isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- Let `I` be a K-injective complex. Every isomorphism `e : Q(L) ≅ Q(I)` in the derived category
is induced by a quasi-isomorphism `L ⟶ I`. -/
theorem exists_quasiIso_of_isKInjective_of_iso (L I : CochainComplex C ℤ) [I.IsKInjective]
    (e : DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj I) :
    ∃ f : L ⟶ I, QuasiIso f ∧ DerivedCategory.Q.map f = e.hom := by
  obtain ⟨β, hβ⟩ := (IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj L) I).surjective
    ((DerivedCategory.quotientCompQhIso C).hom.app L ≫ e.hom ≫
      (DerivedCategory.quotientCompQhIso C).inv.app I)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective β
  have h := DerivedCategory.quotientCompQhIso_hom_naturality (C := C) f
  rw [hβ] at h
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h
  have hQ : DerivedCategory.Q.map f = e.hom :=
    ((cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app L)).1 h).symm
  refine ⟨f, ?_, hQ⟩
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, hQ]
  infer_instance

/-- A morphism of complexes `L ⟶ I` that induces the isomorphism `e` in the derived category, for
`I` K-injective. -/
def realizeDerivedIso (L I : CochainComplex C ℤ) [I.IsKInjective]
    (e : DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj I) : L ⟶ I :=
  (exists_quasiIso_of_isKInjective_of_iso L I e).choose

/-- The morphism `realizeDerivedIso L I e` is a quasi-isomorphism. -/
instance quasiIso_realizeDerivedIso (L I : CochainComplex C ℤ) [I.IsKInjective]
    (e : DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj I) :
    QuasiIso (realizeDerivedIso L I e) :=
  (exists_quasiIso_of_isKInjective_of_iso L I e).choose_spec.1

/-- The image of `CochainComplex.realizeDerivedIso L I e` in the derived category is `e.hom`. -/
theorem Q_map_realizeDerivedIso (L I : CochainComplex C ℤ) [I.IsKInjective]
    (e : DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj I) :
    DerivedCategory.Q.map (realizeDerivedIso L I e) = e.hom :=
  (exists_quasiIso_of_isKInjective_of_iso L I e).choose_spec.2

end CochainComplex
