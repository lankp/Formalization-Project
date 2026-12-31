/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace

/-!
# The unitors of the tensor product sheaf on sections

Let `A` be a sheaf of modules on a ringed site.

## Main definitions

* `DCAG.SheafOfModules.tensorSheafUnitRightIso`: the isomorphism `A ⊗ 𝒪 ≅ A`. It sends `x ⊗ₜ r` to
  `r • x`.
* `DCAG.SheafOfModules.tensorSheafUnitLeftIso`: the isomorphism `𝒪 ⊗ A ≅ A`. It sends `r ⊗ₜ x` to `r
  • x`.

## Implementation notes

The isomorphisms are repeated for a ringed space.

## References

* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [The Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace

open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-! ### Sections of the sheafification and the counit -/

section Sealed

variable (R : Sheaf J CommRingCat.{w})

/-- The sheafification of the presheaf of modules of a sheaf of modules `A` is `A`. -/
noncomputable def sheafificationCounitIso (A : SheafOfModules.{w} (Tensor.ringSheaf R)) :
    (Tensor.sheafification R).obj A.val ≅ A :=
  (asIso (Tensor.sheafificationForgetAdjunction R).counit).app A

/-- `sheafificationCounitIso` undoes the sheafification unit on local sections of `A`. -/
private lemma sheafificationCounitIso_hom_unit_apply
    (A : SheafOfModules.{w} (Tensor.ringSheaf R)) (V : Cᵒᵖ) (x : A.val.obj V) :
    (sheafificationCounitIso R A).hom.val.app V
        (((Tensor.sheafificationAdjunction R).unit.app A.val).app V x) = x := by
  rw [← Tensor.sheafificationForgetAdjunction_unit_app_app_apply]
  exact congrArg (fun k ↦ PresheafOfModules.Hom.app k V x)
    ((Tensor.sheafificationForgetAdjunction R).right_triangle_components A)

/-- The inverse of `sheafificationCounitIso` is the sheafification unit, on local sections. -/
private lemma sheafificationCounitIso_inv_apply
    (A : SheafOfModules.{w} (Tensor.ringSheaf R)) (V : Cᵒᵖ) (x : A.val.obj V) :
    (sheafificationCounitIso R A).inv.val.app V x =
      ((Tensor.sheafificationAdjunction R).unit.app A.val).app V x :=
  (congrArg (fun z ↦ (sheafificationCounitIso R A).inv.val.app V z)
    (sheafificationCounitIso_hom_unit_apply R A V x).symm).trans
    (congrArg (fun k ↦ k.val.app V (((Tensor.sheafificationAdjunction R).unit.app A.val).app V x))
      (sheafificationCounitIso R A).hom_inv_id)

/-- A morphism into `A.val`, sheafified and followed by the counit at `A`, is itself on the image
of a local section under the sheafification unit. -/
private lemma sheafificationCounitIso_hom_map_unit_apply
    (A : SheafOfModules.{w} (Tensor.ringSheaf R))
    {P : PresheafOfModules.{w} (Tensor.ringSheaf R).obj} (f : P ⟶ A.val) (V : Cᵒᵖ)
    (z : P.obj V) :
    (sheafificationCounitIso R A).hom.val.app V
        (((Tensor.sheafification R).map f).val.app V
          (((Tensor.sheafificationAdjunction R).unit.app P).app V z)) = f.app V z :=
  (congrArg _ (Tensor.unit_naturality_apply f V z)).trans
    (sheafificationCounitIso_hom_unit_apply R A V _)

/-- A morphism out of `A.val`, sheafified, sends the image of a local section under the inverse
of the counit at `A` to the sheafification unit of its image. -/
private lemma sheafification_map_sheafificationCounitIso_inv_apply
    (A : SheafOfModules.{w} (Tensor.ringSheaf R))
    {P : PresheafOfModules.{w} (Tensor.ringSheaf R).obj} (f : A.val ⟶ P) (V : Cᵒᵖ)
    (x : A.val.obj V) :
    ((Tensor.sheafification R).map f).val.app V
        ((sheafificationCounitIso R A).inv.val.app V x) =
      ((Tensor.sheafificationAdjunction R).unit.app P).app V (f.app V x) :=
  (congrArg _ (sheafificationCounitIso_inv_apply R A V x)).trans
    (Tensor.unit_naturality_apply f V x)

end Sealed

/-! ### The right unitor -/

/-- The right unitor of the tensor product sheaf: `A ⊗_𝒪 𝒪 ≅ A`. -/
noncomputable def tensorSheafUnitRightIso (A : SheafOfModules.{w} (Tensor.ringSheaf
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ (𝒪) (forget₂ CommRingCat RingCat) (h𝒪)⟩).obj
        (A)).obj ((SheafOfModules.unit (Tensor.ringSheaf
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩)))) ≅ A :=
  (Tensor.sheafification
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).mapIso
      (ρ_ A.val) ≪≫
    sheafificationCounitIso
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩ A

/-- The isomorphism `A ⊗ 𝒪 ≅ A` sends `x ⊗ₜ r` to `r • x`. -/
lemma tensorSheafUnitRightIso_hom_toSheafify_tmul (A : SheafOfModules.{w} (Tensor.ringSheaf
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩))
    (V : Cᵒᵖ) (x : A.val.obj V) (r : (Tensor.ringSheaf
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj.obj V) :
    (tensorSheafUnitRightIso 𝒪 h𝒪 A).hom.val.app V
        (((Tensor.sheafificationAdjunction
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
            (A.val ⊗ (SheafOfModules.unit (Tensor.ringSheaf
              ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
                (forget₂ CommRingCat RingCat) h𝒪⟩)).val)).app V
          (x ⊗ₜ[(Tensor.ringSheaf
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
              (forget₂ CommRingCat RingCat) h𝒪⟩).obj.obj V] r)) = r • x :=
  (sheafificationCounitIso_hom_map_unit_apply _ A (ρ_ A.val).hom V _).trans
    (ModuleCat.MonoidalCategory.rightUnitor_hom_apply x r)

/-- The inverse right unitor on local sections: tensoring with the unit section `1`. -/
lemma tensorSheafUnitRightIso_inv_app (A : SheafOfModules.{w} (Tensor.ringSheaf
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩))
    (V : Cᵒᵖ) (x : A.val.obj V) :
    (tensorSheafUnitRightIso 𝒪 h𝒪 A).inv.val.app V x =
      ((Tensor.sheafificationAdjunction
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
          (A.val ⊗ (SheafOfModules.unit (Tensor.ringSheaf
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
              (forget₂ CommRingCat RingCat) h𝒪⟩)).val)).app V
        (x ⊗ₜ[(Tensor.ringSheaf
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
              (forget₂ CommRingCat RingCat) h𝒪⟩).obj.obj V]
          (1 : (Tensor.ringSheaf
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
              (forget₂ CommRingCat RingCat) h𝒪⟩).obj.obj V)) :=
  (sheafification_map_sheafificationCounitIso_inv_apply _ A (ρ_ A.val).inv V x).trans
    (congrArg (((Tensor.sheafificationAdjunction _).unit.app _).app V)
      (ModuleCat.MonoidalCategory.rightUnitor_inv_apply x))

/-! ### The left unitor -/

/-- The left unitor of the tensor product sheaf: `𝒪 ⊗_𝒪 A ≅ A`. -/
noncomputable def tensorSheafUnitLeftIso (A : SheafOfModules.{w} (Tensor.ringSheaf
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ (𝒪) (forget₂ CommRingCat RingCat) (h𝒪)⟩).obj
        ((SheafOfModules.unit (Tensor.ringSheaf
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
            (forget₂ CommRingCat RingCat) h𝒪⟩)))).obj (A)) ≅ A :=
  (Tensor.sheafification
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).mapIso
      (λ_ A.val) ≪≫
    sheafificationCounitIso
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩ A

/-- The isomorphism `𝒪 ⊗ A ≅ A` sends `r ⊗ₜ x` to `r • x`. -/
lemma tensorSheafUnitLeftIso_hom_toSheafify_tmul (A : SheafOfModules.{w} (Tensor.ringSheaf
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩))
    (V : Cᵒᵖ) (r : (Tensor.ringSheaf
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj.obj V)
    (x : A.val.obj V) :
    (tensorSheafUnitLeftIso 𝒪 h𝒪 A).hom.val.app V
        (((Tensor.sheafificationAdjunction
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
            ((SheafOfModules.unit (Tensor.ringSheaf
              ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
                (forget₂ CommRingCat RingCat) h𝒪⟩)).val ⊗ A.val)).app V
          (r ⊗ₜ[(Tensor.ringSheaf
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
              (forget₂ CommRingCat RingCat) h𝒪⟩).obj.obj V] x)) = r • x :=
  (sheafificationCounitIso_hom_map_unit_apply _ A (λ_ A.val).hom V _).trans
    (ModuleCat.MonoidalCategory.leftUnitor_hom_apply r x)

/-- The inverse left unitor on local sections: tensoring with the unit section `1` on the left. -/
lemma tensorSheafUnitLeftIso_inv_app (A : SheafOfModules.{w} (Tensor.ringSheaf
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩))
    (V : Cᵒᵖ) (x : A.val.obj V) :
    (tensorSheafUnitLeftIso 𝒪 h𝒪 A).inv.val.app V x =
      ((Tensor.sheafificationAdjunction
          ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).unit.app
          ((SheafOfModules.unit (Tensor.ringSheaf
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
              (forget₂ CommRingCat RingCat) h𝒪⟩)).val ⊗ A.val)).app V
        ((1 : (Tensor.ringSheaf
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
              (forget₂ CommRingCat RingCat) h𝒪⟩).obj.obj V) ⊗ₜ[(Tensor.ringSheaf
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪
              (forget₂ CommRingCat RingCat) h𝒪⟩).obj.obj V] x) :=
  (sheafification_map_sheafificationCounitIso_inv_apply _ A (λ_ A.val).inv V x).trans
    (congrArg (((Tensor.sheafificationAdjunction _).unit.app _).app V)
      (ModuleCat.MonoidalCategory.leftUnitor_inv_apply x))

end DCAG.SheafOfModules

namespace DCAG.RingedSpace

open PresheafOfModules

variable (X : _root_.AlgebraicGeometry.RingedSpace.{u, u})
  (A : _root_.SheafOfModules.{u} (structureRingSheaf X))

/-! ### The unitors on a ringed space -/

/-- The right unitor `A ⊗_{𝒪_X} 𝒪_X ≅ A` of sheaves of modules on a ringed space. -/
noncomputable def tensorSheafUnitRightIso :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X)).presheaf, ((X)).IsSheaf⟩))).obj
      (A, _root_.SheafOfModules.unit (structureRingSheaf X)) ≅ A :=
  DCAG.SheafOfModules.tensorSheafUnitRightIso X.sheaf.obj (structureRingSheaf X).property A

/-- The left unitor `𝒪_X ⊗_{𝒪_X} A ≅ A` of sheaves of modules on a ringed space. -/
noncomputable def tensorSheafUnitLeftIso :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X)).presheaf, ((X)).IsSheaf⟩))).obj
      (_root_.SheafOfModules.unit (structureRingSheaf X), A) ≅ A :=
  DCAG.SheafOfModules.tensorSheafUnitLeftIso X.sheaf.obj (structureRingSheaf X).property A

/-- The isomorphism `A ⊗ 𝒪 ≅ A` sends `x ⊗ₜ r` to `r • x`. -/
lemma tensorSheafUnitRightIso_hom_tensorSheafUnit_tmul (U : (Opens X.carrier)ᵒᵖ)
    (x : A.val.obj U) (r : (structureRingSheaf X).obj.obj U) :
    (tensorSheafUnitRightIso X A).hom.val.app U
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
            ⟨X.presheaf, X.IsSheaf⟩).unit.app
          (PresheafOfModules.tensorObj (O := X.presheaf) A.val
            (_root_.SheafOfModules.unit (structureRingSheaf X)).val)) U
          (x ⊗ₜ r)) = r • x :=
  DCAG.SheafOfModules.tensorSheafUnitRightIso_hom_toSheafify_tmul X.sheaf.obj
    (structureRingSheaf X).property A U x r

/-- The isomorphism `𝒪 ⊗ A ≅ A` sends `r ⊗ₜ x` to `r • x`. -/
lemma tensorSheafUnitLeftIso_hom_tensorSheafUnit_tmul (U : (Opens X.carrier)ᵒᵖ)
    (r : (structureRingSheaf X).obj.obj U) (x : A.val.obj U) :
    (tensorSheafUnitLeftIso X A).hom.val.app U
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
            ⟨X.presheaf, X.IsSheaf⟩).unit.app
          (PresheafOfModules.tensorObj (O := X.presheaf)
            (_root_.SheafOfModules.unit (structureRingSheaf X)).val A.val)) U
          (r ⊗ₜ x)) = r • x :=
  DCAG.SheafOfModules.tensorSheafUnitLeftIso_hom_toSheafify_tmul X.sheaf.obj
    (structureRingSheaf X).property A U r x

end DCAG.RingedSpace

namespace AlgebraicGeometry.SheafOfModules

variable (X : RingedSpace.{u, u})
  (F : _root_.SheafOfModules.{u} (structureSheafRing
    X))

/-! ### The unitors on a ringed space -/

/-- The right unitor of the tensor product sheaf: `ℱ ⊗_{𝒪_X} 𝒪_X ≅ ℱ`. -/
noncomputable def tensorSheafUnitRightIso :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
      ((_root_.SheafOfModules.unit (structureSheafRing X)))) ≅ F :=
  DCAG.RingedSpace.tensorSheafUnitRightIso X F

/-- The left unitor of the tensor product sheaf: `𝒪_X ⊗_{𝒪_X} ℱ ≅ ℱ`. -/
noncomputable def tensorSheafUnitLeftIso :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
      ((_root_.SheafOfModules.unit (structureSheafRing X)))).obj (F)) ≅ F :=
  DCAG.RingedSpace.tensorSheafUnitLeftIso X F

/-- On a ringed space, the isomorphism `𝒪 ⊗ A ≅ A` sends `r ⊗ₜ x` to `r • x`. -/
lemma tensorSheafUnitLeftIso_hom_toTensorSheafSection (U : (Opens X.carrier)ᵒᵖ)
    (r : (structureSheafRing X).obj.obj U) (x :
      F.val.obj U) :
    (tensorSheafUnitLeftIso X F).hom.val.app U
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X
          (_root_.SheafOfModules.unit
            (structureSheafRing X)) F U (r ⊗ₜ x)) =
      r • x :=
  DCAG.SheafOfModules.tensorSheafUnitLeftIso_hom_toSheafify_tmul X.sheaf.obj
    (structureSheafRing X).property F U r x

end AlgebraicGeometry.SheafOfModules

end
