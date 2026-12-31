/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SingleDegreeExtNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# A functor that commutes with the shift, at a sum of two degrees

## Main results

* `CategoryTheory.Functor.commShiftIso_inv_app_map_shiftFunctorAdd'_inv_app`: the isomorphism
  `R(Y⟦c⟧) ≅ R(Y)⟦c⟧` for `c = a + b` in terms of those for `a` and `b`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w w' t t' v u v' u'

namespace CategoryTheory.Functor

section CommShift

variable {M : Type*} [AddMonoid M] {𝒞 : Type u} [Category.{v} 𝒞] {𝒟 : Type u'} [Category.{v'} 𝒟]
  [HasShift 𝒞 M] [HasShift 𝒟 M]

/-- Let `R` be a functor that commutes with the shift and `c = a + b`. The isomorphism `R(Y⟦c⟧) ≅
R(Y)⟦c⟧` is the composition of those for `a` and `b`. -/
lemma commShiftIso_inv_app_map_shiftFunctorAdd'_inv_app (R : 𝒞 ⥤ 𝒟) [R.CommShift M]
    {a b c : M} (h : a + b = c) (Y : 𝒞) :
    (R.commShiftIso b).inv.app (Y⟦a⟧) ≫
        R.map ((shiftFunctorAdd' 𝒞 a b c h).inv.app Y) ≫ (R.commShiftIso c).hom.app Y =
      ((R.commShiftIso a).hom.app Y)⟦b⟧' ≫ (shiftFunctorAdd' 𝒟 a b c h).inv.app (R.obj Y) := by
  have hadd := NatTrans.congr_app (congr_arg Iso.hom (R.commShiftIso_add' h)) Y
  simp only [CommShift.isoAdd'_hom_app] at hadd
  rw [hadd, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp

end CommShift

end CategoryTheory.Functor

end
