/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/MulSecFormulaLeft.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecFormula

/-!
# The tensor product of sections is natural in the first variable

Let `𝒪` be a sheaf of commutative rings on a site and `F`, `G` sheaves of `𝒪`-modules.  The
comparison `F ⊗ᵖ G ⟶ F ⊗ G` of the tensor product of presheaves with that of sheaves is natural in
`F`.  On sections, `(f ▷ G)(m ⊗ n) = f(m) ⊗ n` for a morphism `f : F ⟶ F'`.

## Main results

* `DCAG.SectionTensorFormula.sheafifyIsoTensorObj_hom_whiskerRight`: naturality in `F` of the
  isomorphism of the sheafification of `F ⊗ᵖ G` with `F ⊗ G`.
* `DCAG.SectionTensorFormula.toTensorSection_comp_whiskerRight_val`: naturality in `F` of the
  comparison `F ⊗ᵖ G ⟶ F ⊗ G`.

## Implementation notes

The proofs are terms because `(structureSheaf 𝒪 h𝒪).obj` and `structureRingPresheaf 𝒪` agree only
by unfolding, so that `rw` and `simp only` do not apply.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TopologicalSpace Opposite DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules (sheafifyValIso)
open scoped TensorProduct

universe w v u

namespace DCAG.SectionTensorFormula

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-! ### Naturality in the first variable -/

section Left

variable {F F' : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)}
  (G : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))

/-- **The isomorphism of the sheafification of `F ⊗ᵖ G` with `F ⊗ G` is natural in `F`.** -/
theorem sheafifyIsoTensorObj_hom_whiskerRight (f : F ⟶ F') :
    (sheafifyIsoTensorObj 𝒪 h𝒪 F G).hom ≫ f ▷ G =
      (sheafify 𝒪 h𝒪).map (f.val ▷ G.val) ≫ (sheafifyIsoTensorObj 𝒪 h𝒪 F' G).hom := by
  have hmid : ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) ≫ f ▷ G =
      ((sheafify 𝒪 h𝒪).map f.val ▷ (sheafify 𝒪 h𝒪).obj G.val) ≫
        ((sheafifyValIso 𝒪 h𝒪 F').hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, sheafifyCounit_naturality]
  exact calc Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val G.val ≫
          ((sheafifyValIso 𝒪 h𝒪 F).hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) ≫ f ▷ G
      = Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val G.val ≫
          ((sheafify 𝒪 h𝒪).map f.val ▷ (sheafify 𝒪 h𝒪).obj G.val) ≫
            ((sheafifyValIso 𝒪 h𝒪 F').hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) :=
        whisker_eq (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val G.val) hmid
    _ = (Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F.val G.val ≫
          ((sheafify 𝒪 h𝒪).map f.val ▷ (sheafify 𝒪 h𝒪).obj G.val)) ≫
            ((sheafifyValIso 𝒪 h𝒪 F').hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) :=
        (Category.assoc _ _ _).symm
    _ = ((sheafify 𝒪 h𝒪).map (f.val ▷ G.val) ≫
          Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F'.val G.val) ≫
            ((sheafifyValIso 𝒪 h𝒪 F').hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) :=
        eq_whisker (Functor.OplaxMonoidal.δ_natural_left (sheafify 𝒪 h𝒪) f.val G.val)
          ((sheafifyValIso 𝒪 h𝒪 F').hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom)
    _ = (sheafify 𝒪 h𝒪).map (f.val ▷ G.val) ≫
          Functor.OplaxMonoidal.δ (sheafify 𝒪 h𝒪) F'.val G.val ≫
            ((sheafifyValIso 𝒪 h𝒪 F').hom ⊗ₘ (sheafifyValIso 𝒪 h𝒪 G).hom) := Category.assoc _ _ _

/-- **The comparison `F ⊗ᵖ G ⟶ F ⊗ G` is natural in `F`**, as an equality of morphisms of presheaves
of modules. -/
theorem toTensorSection_comp_whiskerRight_val (f : F ⟶ F') :
    toTensorSection 𝒪 h𝒪 F G ≫ (f ▷ G).val =
      (f.val ▷ G.val) ≫ toTensorSection 𝒪 h𝒪 F' G :=
  have hunit : toSheafify 𝒪 h𝒪 (F.val ⊗ G.val) ≫ ((sheafify 𝒪 h𝒪).map (f.val ▷ G.val)).val =
      (f.val ▷ G.val) ≫ toSheafify 𝒪 h𝒪 (F'.val ⊗ G.val) :=
    ((sheafifyAdjunction 𝒪 h𝒪).unit.naturality (f.val ▷ G.val)).symm
  have hstep : (sheafifyIsoTensorObj 𝒪 h𝒪 F G).hom.val ≫ (f ▷ G).val =
      ((sheafify 𝒪 h𝒪).map (f.val ▷ G.val)).val ≫
        (sheafifyIsoTensorObj 𝒪 h𝒪 F' G).hom.val :=
    congrArg SheafOfModules.Hom.val (sheafifyIsoTensorObj_hom_whiskerRight 𝒪 h𝒪 G f)
  (whisker_eq (toSheafify 𝒪 h𝒪 (F.val ⊗ G.val)) hstep).trans
    (eq_whisker hunit (sheafifyIsoTensorObj 𝒪 h𝒪 F' G).hom.val)

end Left

end DCAG.SectionTensorFormula

end
