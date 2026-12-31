/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SlicePowerRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SliceSheafification
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison

/-!
# Restriction of exterior powers to an object of the site

## Main definitions

* `PresheafOfModules.sliceRestrict`: the restriction of presheaves of modules to `U`.
* `PresheafOfModules.extPowOverIso`: the presheaf of exterior powers commutes with restriction to
  `U`.
* `DCAG.SheafOfModules.exteriorPowerOverIso`: the exterior powers of a sheaf of modules commute with
  restriction to `U`.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

universe v u w

open CategoryTheory CategoryTheory.Sheaf Opposite
  DCAG.SheafOfModules.SliceSheafification

namespace PresheafOfModules

section SlicePresheaf

variable {C : Type u} [Category.{v} C] (U : C) {O : Cᵒᵖ ⥤ CommRingCat.{w}} (n : ℕ)
  (P : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}))

/-- The restriction of presheaves of modules to `U`. -/
noncomputable abbrev sliceRestrict :
    PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}) ⥤
      PresheafOfModules.{w} ((Over.forget U).op ⋙ (O ⋙ forget₂ CommRingCat.{w} RingCat.{w})) :=
  pushforward₀.{w} (Over.forget U) (O ⋙ forget₂ CommRingCat.{w} RingCat.{w})

/-! ### Exterior powers -/

/-- The morphism from the restriction of the presheaf of exterior powers to that of the restriction,
as groups. -/
noncomputable def extPowOverAb :
    ((sliceRestrict U (O := O)).obj (extPow n P)).presheaf ⟶
      (extPow (O := (Over.forget U).op ⋙ O) n ((sliceRestrict U (O := O)).obj P)).presheaf where
  app X := 𝟙 (((sliceRestrict U (O := O)).obj (extPow n P)).presheaf.obj X)
  naturality _ _ _ := by ext x; rfl

/-- The inverse of `extPowOverAb`. -/
noncomputable def extPowOverAbInv :
    (extPow (O := (Over.forget U).op ⋙ O) n ((sliceRestrict U (O := O)).obj P)).presheaf ⟶
      ((sliceRestrict U (O := O)).obj (extPow n P)).presheaf where
  app X := 𝟙 ((extPow (O := (Over.forget U).op ⋙ O) n
    ((sliceRestrict U (O := O)).obj P)).presheaf.obj X)
  naturality _ _ _ := by ext x; rfl

/-- The presheaf of exterior powers commutes with restriction to `U`. -/
noncomputable def extPowOverIso :
    (sliceRestrict U (O := O)).obj (extPow n P) ≅
      extPow (O := (Over.forget U).op ⋙ O) n ((sliceRestrict U (O := O)).obj P) where
  hom := homMk (extPowOverAb U n P) (fun _ _ _ ↦ rfl)
  inv := homMk (extPowOverAbInv U n P) (fun _ _ _ ↦ rfl)
  hom_inv_id := by ext X x; rfl
  inv_hom_id := by ext X x; rfl

/-- The morphism `extPowOverAb` is the identity on sections. -/
@[simp]
theorem extPowOverAb_app (X : (Over U)ᵒᵖ) : (extPowOverAb U n P).app X =
    𝟙 (((sliceRestrict U (O := O)).obj (extPow n P)).presheaf.obj X) := rfl

end SlicePresheaf

end PresheafOfModules

namespace DCAG.SheafOfModules

open PresheafOfModules _root_.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (M : _root_.SheafOfModules.{w} (toRingCat J Osharp)) (U : C)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  (n : ℕ)

/-- The sheafification of the presheaf of exterior powers commutes with restriction to `U`. -/
noncomputable def sectionwiseExteriorPowerOverIso :
    ((_root_.SheafOfModules.sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).piece
        (n : ℤ)).over U ≅
      (_root_.SheafOfModules.sectionwiseExteriorAlgebra (J.over U) (𝟙 (Osharp.over U).obj)
        ((M.over U).val)).piece (n : ℤ) :=
  (sheafifyOverIso.{w} (toRingCat J Osharp) U (extPow n M.val)).symm ≪≫
    (sheafification.{w} (𝟙 ((toRingCat J Osharp).over U).obj)).mapIso (extPowOverIso U n M.val)

section Exterior

variable (A : _root_.SheafOfModules.GradedAlgebra.{w, w} (toRingCat J Osharp))
  (gen : M ⟶ A.piece 1)
  (hA : _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra A gen)
  (B : _root_.SheafOfModules.GradedAlgebra.{w, w} (toRingCat (J.over U) (Osharp.over U)))
  (gen' : M.over U ⟶ B.piece 1)
  (hB : _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra B gen')

/-- The exterior powers of a sheaf of modules commute with restriction to `U`. -/
noncomputable def exteriorPowerOverIso : (A.piece (n : ℤ)).over U ≅ B.piece (n : ℤ) :=
  (_root_.SheafOfModules.overFunctor (toRingCat J Osharp) U).mapIso
      (_root_.SheafOfModules.exteriorPieceIso M A gen hA (n : ℤ)).symm ≪≫
    sectionwiseExteriorPowerOverIso M U n ≪≫
      _root_.SheafOfModules.exteriorPieceIso (J := J.over U) (Osharp := Osharp.over U)
        (M.over U) B gen' hB (n : ℤ)

end Exterior

end DCAG.SheafOfModules

end
