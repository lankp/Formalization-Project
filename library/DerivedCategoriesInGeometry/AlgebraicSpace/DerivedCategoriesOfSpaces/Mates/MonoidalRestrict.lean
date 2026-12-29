/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Restriction of a monoidal functor to monoidal full subcategories

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), Lemma 2.13
(`lem:spacey_Lipman_Hashimoto`), the monoidal part on `D_qc`: the categorical step from `D(𝒪)` to
the full subcategories `D_qc`.

`liftMonoidal`: for monoidal categories `C`, `D`, monoidal full subcategories `P ⊆ C`, `Q ⊆ D`
(Mathlib's `ObjectProperty.IsMonoidal`) and a monoidal functor `F : C ⥤ D` that sends `P` into
`Q`, the restricted functor `P.FullSubcategory ⥤ Q.FullSubcategory` is monoidal, with the unit
and tensor isomorphisms of `F` (`liftMonoidal_ε_hom`, `liftMonoidal_μ_hom`).

`liftBraided`: if moreover `C`, `D` are braided and `F` is a braided functor, the restricted
functor is braided, for the braidings of the full subcategories (Mathlib's
`ObjectProperty.fullBraidedSubcategory`).

## Non-vacuity

The hypotheses are Mathlib type classes; they hold for `D_qc ⊆ D(𝒪)` and `Lf^*`
(`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal/Defs.lean`,
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/BraidedPull.lean`).

## References

* [GL26, Lemma 2.13]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace DCAG.Mates

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (P : ObjectProperty C) (Q : ObjectProperty D) [P.IsMonoidal] [Q.IsMonoidal]

section Monoidal

variable (F : C ⥤ D) [F.Monoidal] (hF : ∀ X : P.FullSubcategory, Q ((P.ι ⋙ F).obj X))

/-- The restriction of a monoidal functor to monoidal full subcategories that it preserves is a
monoidal functor, with the unit and tensor isomorphisms of the given functor. -/
@[instance_reducible]
def liftMonoidal : (Q.lift (P.ι ⋙ F) hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Q.isoMk (Functor.Monoidal.εIso F)
      μIso := fun X Y ↦ Q.isoMk (Functor.Monoidal.μIso F X.obj Y.obj)
      μIso_hom_natural_left := fun f X' ↦ by
        apply ObjectProperty.hom_ext
        simp
      μIso_hom_natural_right := fun X' f ↦ by
        apply ObjectProperty.hom_ext
        simp
      associativity := fun X Y Z ↦ by
        apply ObjectProperty.hom_ext
        simp
      left_unitality := fun X ↦ by
        apply ObjectProperty.hom_ext
        simp
      right_unitality := fun X ↦ by
        apply ObjectProperty.hom_ext
        simp }

/-- The tensor isomorphism of the restricted monoidal functor is that of the given functor. -/
theorem liftMonoidal_μ_hom (X Y : P.FullSubcategory) :
    letI := liftMonoidal P Q F hF
    (Functor.LaxMonoidal.μ (Q.lift (P.ι ⋙ F) hF) X Y).hom = Functor.LaxMonoidal.μ F X.obj Y.obj :=
  rfl

/-- The unit isomorphism of the restricted monoidal functor is that of the given functor. -/
theorem liftMonoidal_ε_hom :
    letI := liftMonoidal P Q F hF
    (Functor.LaxMonoidal.ε (Q.lift (P.ι ⋙ F) hF)).hom = Functor.LaxMonoidal.ε F :=
  rfl

end Monoidal

section Braided

variable [BraidedCategory C] [BraidedCategory D] (F : C ⥤ D) [F.Braided]
  (hF : ∀ X : P.FullSubcategory, Q ((P.ι ⋙ F).obj X))

/-- The restriction of a braided monoidal functor to monoidal full subcategories that it
preserves is a braided monoidal functor (with the monoidal structure `liftMonoidal`). -/
@[instance_reducible]
def liftBraided : (Q.lift (P.ι ⋙ F) hF).Braided :=
  { liftMonoidal P Q F hF with
    braided := fun X Y ↦
      ObjectProperty.hom_ext _ (Functor.LaxBraided.braided (F := F) X.obj Y.obj) }

end Braided

end DCAG.Mates
