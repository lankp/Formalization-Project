/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryOfNatIsoRightUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryAdjunctionUnit

/-!
# The unit of an adjunction between derived categories, with another right adjoint

Let `F ⊣ G` be an adjunction of exact additive functors between abelian categories, `L` a functor on
the derived categories isomorphic to that of `G`, and `hG` a functor on the homotopy categories
isomorphic to that of `G`.

## Main results

* `CategoryTheory.mapDerivedCategoryAdjunction_ofNatIsoRight_unit_app_Qh`: the unit of the
  adjunction between `F` and `L` is the image of the unit of the adjunction between `F` and `hG`.
-/

@[expose] public section

namespace CategoryTheory

open Category

variable {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A] [Category B] [Abelian B]
  [HasDerivedCategory B] {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
  [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
  [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]

/-- Let `F ⊣ G` be an adjunction of exact functors, `L` a functor with an isomorphism `ι` to the
functor that `G` induces on derived categories, `hG` one with an isomorphism `ε` from the functor
that `G` induces on homotopy categories, and `c : Qh ⋙ L ⟶ hG ⋙ Qh` a transformation compatible with
`ι` and `ε`. At the image of `M`, the unit of the adjunction of `F` and `L`, followed by `c`, is the
image of the unit of the adjunction of `F` and `hG`. -/
theorem mapDerivedCategoryAdjunction_ofNatIsoRight_unit_app_Qh (adj₀ : F ⊣ G)
    {L : DerivedCategory B ⥤ DerivedCategory A} (ι : L ≅ G.mapDerivedCategory)
    {hG : HomotopyCategory B (ComplexShape.up ℤ) ⥤ HomotopyCategory A (ComplexShape.up ℤ)}
    (ε : G.mapHomotopyCategory (ComplexShape.up ℤ) ≅ hG)
    (c : DerivedCategory.Qh ⋙ L ⟶ hG ⋙ DerivedCategory.Qh)
    (hfac : ∀ N, ι.hom.app (DerivedCategory.Qh.obj N) ≫ G.mapDerivedCategoryFactorsh.hom.app N =
      c.app N ≫ DerivedCategory.Qh.map (ε.inv.app N))
    (adjD : F.mapDerivedCategory ⊣ L) (hadjD : adjD = adj₀.mapDerivedCategory.ofNatIsoRight ι.symm)
    (hadj : F.mapHomotopyCategory (ComplexShape.up ℤ) ⊣ hG)
    (hhadj : hadj =
      (Adjunction.mapHomotopyCategoryAdjunction adj₀ (ComplexShape.up ℤ)).ofNatIsoRight ε)
    (M : HomotopyCategory A (ComplexShape.up ℤ)) :
    adjD.unit.app (DerivedCategory.Qh.obj M) ≫ L.map (F.mapDerivedCategoryFactorsh.hom.app M) ≫
        c.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj M) =
      DerivedCategory.Qh.map (hadj.unit.app M) := by
  subst hadjD hhadj
  have hc : ∀ N, G.mapDerivedCategoryFactorsh.inv.app N ≫ ι.inv.app (DerivedCategory.Qh.obj N) ≫
      c.app N = DerivedCategory.Qh.map (ε.hom.app N) := by
    intro N
    rw [← cancel_epi (G.mapDerivedCategoryFactorsh.hom.app N), Iso.hom_inv_id_app_assoc,
      ← cancel_epi (ι.hom.app (DerivedCategory.Qh.obj N)), Iso.hom_inv_id_app_assoc,
      reassoc_of% (hfac N), ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id, comp_id]
  have hn := ι.inv.naturality (F.mapDerivedCategoryFactorsh.hom.app M)
  have hu := mapDerivedCategoryAdjunction_unit_app_Qh adj₀ M
  rw [Adjunction.ofNatIsoRight_unit, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerLeft_app, Iso.symm_hom, assoc,
    ← reassoc_of% hn, reassoc_of% hu, hc, Functor.map_comp]

end CategoryTheory
