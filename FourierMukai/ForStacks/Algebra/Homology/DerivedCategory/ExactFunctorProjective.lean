/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.TwoStepTriangleExactFunctor
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents

/-!
# Exact functors and morphisms out of an object which becomes projective

Let `F` be an exact functor between abelian categories and `P` an object such that
`F(P)` is projective.  A morphism in the derived category from `P`, placed in degree `q`, to a
complex with cohomology in degrees `< q` becomes zero under `F`.

## Main results

* `CategoryTheory.Functor.mapDerivedCategory_map_eq_zero_of_projective`
-/

public section

open CategoryTheory DerivedCategory

namespace CategoryTheory.Functor

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] (F : C₁ ⥤ C₂) [F.Additive]
  [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]

/-- Let `F` be an exact functor and `P` an object such that `F(P)` is projective.  A morphism in
the derived category from `P` in degree `q` to a complex with cohomology in degrees `≤ n`, where
`n < q`, becomes zero under `F` (by AxiomMath's
`from_singleFunctor_obj_eq_zero_of_isLE_of_projective`). -/
lemma mapDerivedCategory_map_eq_zero_of_projective {P : C₁} [Projective (F.obj P)] {q n : ℤ}
    (hn : n < q) {Y : DerivedCategory C₁} [Y.IsLE n] (f : (singleFunctor C₁ q).obj P ⟶ Y) :
    F.mapDerivedCategory.map f = 0 := by
  rw [← cancel_epi ((F.mapDerivedCategorySingleFunctor q).inv.app P), Limits.comp_zero]
  exact from_singleFunctor_obj_eq_zero_of_isLE_of_projective hn _ _

end CategoryTheory.Functor
