/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSectionRing/CoherentNormalisation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerCoherenceUnique
public import Preliminaries.SheavesOfModules.GradedSectionRing.Basic

/-!
# The multiplication of a power system is the coherent multiplication

## Main results

* `DCAG.SheafOfModules.Invertible.tensorSheafPowerMulIso_zero_right`: the multiplication isomorphism
  of the nonnegative tensor powers, in degree `(a, 0)`, is the right unit constraint of the tensor
  product sheaf.
* `DCAG.SheafOfModules.Invertible.tensorProductIso_hom_eq_tensorObjIso`: the tensor product sheaf of
  a pair of isomorphisms, read through the comparison with the localized monoidal structure.
* `DCAG.SheafOfModules.Invertible.tensorSheafPowerMulIso_assoc`: the multiplication isomorphisms of
  the nonnegative tensor powers are associative for the fixed associativity constraint of the tensor
  product sheaf.
* `DCAG.SheafOfModules.Invertible.tensorPowerOneIso_hom_eq`: the identification of the first tensor
  power with `L`, read through the comparison of the localized tensor product with the tensor
  product sheaf: it is the left unitor of the localized monoidal structure.
* `DCAG.SheafOfModules.Invertible.tensorSheafPowerMulIso_one_right`: the multiplication isomorphism
  of the nonnegative tensor powers in degree `(a, 1)` is the successor comparison, precomposed with
  the identification of the first power with `L`.
* `DCAG.SheafOfModules.Invertible.tensorSheafPowerMulIso_one_eq`: in the degrees `(a, 1)` the
  multiplication of the power system is the coherent one.
* `DCAG.SheafOfModules.Invertible.tensorSheafPowerMulIso_eq_coherentMulIso`: the multiplication of
  the non-negative tensor powers is the coherent one.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open DCAG.SheafOfModules (IsInvertible)

universe v u w

namespace DCAG.Monoidal.PowerSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The multiplication isomorphism of a power system in degree `(a, 1)` is the `a`-th successor
comparison, precomposed with the identification of the first power with the generator. -/
theorem mulIso_one_hom (S : PowerSystem C) (a : ℕ) :
    (S.mulIso a 1).hom
      = (S.obj a ◁ ((S.succIso 0).inv ≫ (S.objZeroIso.hom ▷ S.gen) ≫ (λ_ S.gen).hom))
          ≫ (S.succIso a).hom := by
  rw [S.mulIso_succ a 0, S.mulIso_zero a]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← associator_inv_naturality_middle_assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (triangle_assoc_comp_right_assoc (S.obj a) S.gen (S.succIso a).hom))

end DCAG.Monoidal.PowerSystem

namespace DCAG.SheafOfModules.Invertible

attribute [local instance] DCAG.SheafOfModules.monoidalCategory
  DCAG.SheafOfModules.braidedCategory DCAG.SheafOfModules.symmetricCategory

attribute [local implicit_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L]

/-- The multiplication isomorphism of the nonnegative tensor powers, in degree `(a, 0)`, is the
right unit constraint of the tensor product sheaf. -/
theorem tensorSheafPowerMulIso_zero_right (a : ℕ) :
    tensorSheafPowerMulIso O hO L a 0
      = tensorProductRightUnitor O hO (TensorPower.tensorPower O hO L (a : ℤ)) := by
  refine Iso.ext ?_
  change (DCAG.SheafOfModules.tensorObjIso O hO (TensorPower.tensorPower O hO L (a : ℤ))
        (_root_.SheafOfModules.unit
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))).inv ≫
      (TensorPower.tensorPower O hO L (a : ℤ) ◁ 𝟙 (_root_.SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))) ≫
      (ρ_ (TensorPower.tensorPower O hO L (a : ℤ))).hom
    = (tensorProductRightUnitor O hO (TensorPower.tensorPower O hO L (a : ℤ))).hom
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← DCAG.SheafOfModules.tensorObjIso_rightUnitor O hO (TensorPower.tensorPower O hO L (a : ℤ)),
    Iso.inv_hom_id_assoc]

/-- The tensor product sheaf of a pair of isomorphisms, read through the comparison with the
localized monoidal structure. -/
theorem tensorProductIso_hom_eq_tensorObjIso
    {M M' N N' : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)}
    (e : M ≅ M') (f : N ≅ N') :
    (tensorProductIso O hO e f).hom
      = (DCAG.SheafOfModules.tensorObjIso O hO M N).inv ≫ (e.hom ⊗ₘ f.hom) ≫
        (DCAG.SheafOfModules.tensorObjIso O hO M' N').hom :=
  DCAG.SheafOfModules.sheafifyTensorHom_eq_comparison O hO e.hom f.hom

/-- The multiplication isomorphism of the nonnegative tensor powers, written with the tensor product
sheaf, is the one for the localized tensor product read through the comparison. -/
theorem tensorSheafPowerMulIso_hom (a b : ℕ) :
    (tensorSheafPowerMulIso O hO L a b).hom
      = (DCAG.SheafOfModules.tensorObjIso O hO (TensorPower.tensorPower O hO L (a : ℤ))
          (TensorPower.tensorPower O hO L (b : ℤ))).inv ≫ (tensorPowerMulIso O hO L a b).hom := rfl

/-- The multiplication isomorphisms of the nonnegative tensor powers are associative for the fixed
associativity constraint of the tensor product sheaf. -/
theorem tensorSheafPowerMulIso_assoc (a b c : ℕ) :
    tensorProductIso O hO (tensorSheafPowerMulIso O hO L a b)
          (Iso.refl (TensorPower.tensorPower O hO L (c : ℤ))) ≪≫
        tensorSheafPowerMulIso O hO L (a + b) c
      = tensorProductAssociator O hO (TensorPower.tensorPower O hO L (a : ℤ))
            (TensorPower.tensorPower O hO L (b : ℤ)) (TensorPower.tensorPower O hO L (c : ℤ)) ≪≫
          tensorProductIso O hO (Iso.refl (TensorPower.tensorPower O hO L (a : ℤ)))
            (tensorSheafPowerMulIso O hO L b c) ≪≫
          tensorSheafPowerMulIso O hO L a (b + c) ≪≫
          eqToIso (congrArg (fun k : ℕ ↦ TensorPower.tensorPower O hO L (k : ℤ))
            (Nat.add_assoc a b c).symm) := by
  refine Iso.ext ?_
  have key := tensorPowerMulIso_assoc O hO L a b c
  simp only [Iso.trans_hom, tensorProductIso_hom_eq_tensorObjIso, tensorSheafPowerMulIso_hom,
    Iso.refl_hom,
    tensorIso_hom, tensorHom_id, id_tensorHom, eqToIso.hom, Iso.symm_hom,
    DCAG.SheafOfModules.tensorProductAssociator_eq_comparison, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc]
  rw [key]

/-- The identification of the first tensor power with `L`, read through the comparison of the
localized tensor product with the tensor product sheaf: it is the left unitor of the localized
monoidal structure. -/
theorem tensorPowerOneIso_hom_eq :
    (TensorPower.tensorPowerOneIso O hO L).hom
      = (DCAG.SheafOfModules.tensorObjIso O hO (TensorPower.tensorPower O hO L (0 : ℤ)) L).inv
          ≫ (λ_ L).hom :=
  (Iso.eq_inv_comp _).mpr (DCAG.SheafOfModules.tensorObjIso_leftUnitor O hO L)

/-- The multiplication isomorphism of the nonnegative tensor powers in degree `(a, 1)`, for the
localized tensor product: the identification of the first power with `L`, then the successor
comparison. -/
theorem tensorPowerMulIso_one_hom (a : ℕ) :
    (tensorPowerMulIso O hO L a 1).hom
      = (TensorPower.tensorPower O hO L (a : ℤ) ◁ (TensorPower.tensorPowerOneIso O hO L).hom)
          ≫ (DCAG.SheafOfModules.tensorObjIso O hO (TensorPower.tensorPower O hO L (a : ℤ)) L).hom
          ≫ (TensorPower.tensorPowerSuccIso O hO L (a : ℤ)).hom := by
  have hid : (𝟙 (TensorPower.tensorPower O hO L (0 : ℤ)) ▷ L) ≫ (λ_ L).hom = (λ_ L).hom := by
    rw [id_whiskerRight]
    exact Category.id_comp _
  have hsucc : (TensorPower.tensorPowerSuccIso O hO L (0 : ℤ)).inv
        ≫ (DCAG.SheafOfModules.tensorObjIso O hO (TensorPower.tensorPower O hO L (0 : ℤ)) L).inv
      = (DCAG.SheafOfModules.tensorObjIso O hO (TensorPower.tensorPower O hO L (0 : ℤ)) L).inv :=
    Category.id_comp _
  have hinner :
      ((TensorPower.tensorPowerSuccIso O hO L (0 : ℤ)).inv
          ≫ (DCAG.SheafOfModules.tensorObjIso O hO (TensorPower.tensorPower O hO L (0 : ℤ)) L).inv)
        ≫ ((𝟙 (TensorPower.tensorPower O hO L (0 : ℤ)) ▷ L) ≫ (λ_ L).hom)
      = (TensorPower.tensorPowerOneIso O hO L).hom := by
    rw [hid, hsucc]
    exact (tensorPowerOneIso_hom_eq O hO L).symm
  exact ((tensorPowerSystem O hO L).mulIso_one_hom a).trans
    (congrArg (fun f ↦ ((tensorPowerSystem O hO L).obj a ◁ f) ≫
      ((tensorPowerSystem O hO L).succIso a).hom) hinner)

/-- The multiplication isomorphism of the nonnegative tensor powers in degree `(a, 1)` is the
successor comparison, precomposed with the identification of the first power with `L`. -/
theorem tensorSheafPowerMulIso_one_right (a : ℕ) :
    tensorSheafPowerMulIso O hO L a 1
      = tensorProductIso O hO (Iso.refl (TensorPower.tensorPower O hO L (a : ℤ)))
          (TensorPower.tensorPowerOneIso O hO L) ≪≫
        TensorPower.tensorPowerSuccIso O hO L (a : ℤ) := by
  refine Iso.ext ?_
  rw [tensorSheafPowerMulIso_hom, tensorPowerMulIso_one_hom, Iso.trans_hom,
    tensorProductIso_hom_eq_tensorObjIso, Iso.refl_hom, id_tensorHom]
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-! ### Agreement with the coherent multiplication of Tag 01CU -/

/-- In the degrees `(a, 1)` the multiplication of the power system is the coherent one. -/
theorem tensorSheafPowerMulIso_one_eq (a : ℕ) :
    tensorSheafPowerMulIso O hO L a 1
      = DCAG.SheafOfModules.TensorPower.coherentMulIso O hO L (a : ℤ) 1 := by
  refine (tensorSheafPowerMulIso_one_right O hO L a).trans ?_
  exact (DCAG.SheafOfModules.TensorPower.coherentMulIso_one_right O hO L (a : ℤ)).symm

/-- The multiplication of the non-negative tensor powers is the coherent one. -/
theorem tensorSheafPowerMulIso_eq_coherentMulIso (a b : ℕ) :
    tensorSheafPowerMulIso O hO L a b
      = DCAG.SheafOfModules.TensorPower.coherentMulIso O hO L (a : ℤ) (b : ℤ) := by
  suffices h : ∀ b a : ℕ, tensorSheafPowerMulIso O hO L a b
      = DCAG.SheafOfModules.TensorPower.coherentMulIso O hO L (a : ℤ) (b : ℤ) from h b a
  intro b
  induction b with
  | zero =>
      intro a
      have h0 : DCAG.SheafOfModules.TensorPower.coherentMulIso O hO L (a : ℤ) ((0 : ℕ) : ℤ)
            ≪≫ Iso.refl _
          = tensorProductRightUnitor O hO (TensorPower.tensorPower O hO L (a : ℤ)) :=
        DCAG.SheafOfModules.TensorPower.coherentMulIso_zero_right O hO L (a : ℤ)
      rw [Iso.trans_refl] at h0
      exact (tensorSheafPowerMulIso_zero_right O hO L a).trans h0.symm
  | succ b ih =>
      intro a
      have hn := tensorSheafPowerMulIso_assoc O hO L a b 1
      rw [ih a, tensorSheafPowerMulIso_one_eq, tensorSheafPowerMulIso_one_eq] at hn
      exact DCAG.SheafOfModules.TensorPower.iso_cancel_right _
        (DCAG.SheafOfModules.TensorPower.iso_cancel_left _
          (DCAG.SheafOfModules.TensorPower.iso_cancel_left _
            (hn.symm.trans (DCAG.SheafOfModules.TensorPower.coherentMulIso_assoc O hO L
              (a : ℤ) (b : ℤ) 1))))

end DCAG.SheafOfModules.Invertible

end
