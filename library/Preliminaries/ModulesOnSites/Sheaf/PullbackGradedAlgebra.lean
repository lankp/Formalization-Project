/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackGradedAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf

/-!
# The pullback of a sheaf of graded algebras

Let `f : X ⟶ Y` be a morphism of ringed spaces and `A` a sheaf of graded algebras on `Y`.

## Main definitions

* `DCAG.PullbackGradedAlgebra.pullbackGradedAlgebra`: the graded algebra structure on the pullbacks
  `f^*(A_n)`.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI) — pullback and the tensor,
  exterior and symmetric algebras of a sheaf of modules.
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW) — sheaves of graded
  algebras.
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules.
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD) — pullback commutes with the
  tensor product.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Localization AlgebraicGeometry TopologicalSpace
open CategoryTheory.Sheaf PresheafOfModules
open RingedSpaceModuleAdjunction DCAG.RingedSpace

open scoped TensorProduct

universe v₁ v₂ u₁ u₂ v u w

namespace DCAG.MonoidalGraded

/-! ### Transport of a multiplication along a lax monoidal functor -/

section Transport

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]

/-- The image of a multiplication `X ⊗ Y ⟶ Z` under a lax monoidal functor: the tensorator
followed by the functor applied to the multiplication. -/
noncomputable def mapMul {X Y Z : C} (m : X ⊗ Y ⟶ Z) : F.obj X ⊗ F.obj Y ⟶ F.obj Z :=
  Functor.LaxMonoidal.μ F X Y ≫ F.map m

/-- The image of a unit `𝟙_ ⟶ X` under a lax monoidal functor: the unit morphism of the functor
followed by the functor applied to the unit. -/
noncomputable def mapOne {X : C} (o : 𝟙_ C ⟶ X) : 𝟙_ D ⟶ F.obj X :=
  Functor.LaxMonoidal.ε F ≫ F.map o

/-- The morphism `mapMul` is compatible with composition on the right. -/
theorem mapMul_comp {X Y Z W : C} (m : X ⊗ Y ⟶ Z) (g : Z ⟶ W) :
    mapMul F (m ≫ g) = mapMul F m ≫ F.map g := by
  simp only [mapMul, Functor.map_comp, Category.assoc]

/-- A lax monoidal functor transports morphism-level associativity. -/
theorem mapMul_assoc {X₁ X₂ X₃ X₁₂ X₂₃ W : C} (m₁₂ : X₁ ⊗ X₂ ⟶ X₁₂) (m₂₃ : X₂ ⊗ X₃ ⟶ X₂₃)
    (l : X₁₂ ⊗ X₃ ⟶ W) (r : X₁ ⊗ X₂₃ ⟶ W)
    (h : m₁₂ ▷ X₃ ≫ l = (α_ X₁ X₂ X₃).hom ≫ X₁ ◁ m₂₃ ≫ r) :
    mapMul F m₁₂ ▷ F.obj X₃ ≫ mapMul F l =
      (α_ (F.obj X₁) (F.obj X₂) (F.obj X₃)).hom ≫ F.obj X₁ ◁ mapMul F m₂₃ ≫ mapMul F r := by
  have h' : F.map (m₁₂ ▷ X₃) ≫ F.map l =
      F.map (α_ X₁ X₂ X₃).hom ≫ F.map (X₁ ◁ m₂₃) ≫ F.map r := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, h,
      Category.assoc]
  simp only [mapMul, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, h', Functor.LaxMonoidal.associativity_assoc,
    MonoidalCategory.whiskerLeft_comp, Functor.LaxMonoidal.μ_natural_right_assoc]

/-- A lax monoidal functor transports a morphism-level left unit law. -/
theorem mapOne_mul {X Y Z : C} (o : 𝟙_ C ⟶ X) (m : X ⊗ Y ⟶ Z) (l : Y ⟶ Z)
    (h : o ▷ Y ≫ m = (λ_ Y).hom ≫ l) :
    mapOne F o ▷ F.obj Y ≫ mapMul F m = (λ_ (F.obj Y)).hom ≫ F.map l := by
  have h' : F.map (o ▷ Y) ≫ F.map m = F.map (λ_ Y).hom ≫ F.map l := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  simp only [mapMul, mapOne, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left_assoc, h', Functor.LaxMonoidal.left_unitality]

/-- A lax monoidal functor transports a morphism-level right unit law. -/
theorem mapMul_one {X Y Z : C} (o : 𝟙_ C ⟶ Y) (m : X ⊗ Y ⟶ Z) (r : X ⟶ Z)
    (h : X ◁ o ≫ m = (ρ_ X).hom ≫ r) :
    F.obj X ◁ mapOne F o ≫ mapMul F m = (ρ_ (F.obj X)).hom ≫ F.map r := by
  have h' : F.map (X ◁ o) ≫ F.map m = F.map (ρ_ X).hom ≫ F.map r := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  simp only [mapMul, mapOne, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc, h', Functor.LaxMonoidal.right_unitality]

end Transport

end DCAG.MonoidalGraded

namespace SheafOfModules.GradedAlgebra

/-! ### The global unit of a sheaf of graded algebras as a morphism -/

section One

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.TensorSheafWorld.monoidalCategory

variable (A : GradedAlgebra.{w, w} (toRingCat J Osharp))

/-- The global unit of a sheaf of graded algebras, read as a morphism `𝟙_ ⟶ A_0`. -/
noncomputable def oneHom : 𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)) ⟶ A.piece 0 :=
  (A.piece 0).unitHomEquiv.symm A.one

/-- `oneHom` on local sections: a local section `r` of the structure sheaf is carried to
`r` times the global unit. -/
theorem oneHom_val_app (U : Cᵒᵖ) (r : (toRingCat J Osharp).obj.obj U) :
    (oneHom A).val.app U r = r • A.one.eval U := rfl

section Sections

variable (i : ℤ) (U : Cᵒᵖ) (r : (toRingCat J Osharp).obj.obj U) (x : (A.piece i).val.obj U)

/-- Multiplying a local section on the left by the image of a scalar under `oneHom` is
multiplication by that scalar, transported along `0 + i = i`. -/
theorem mul_oneHom_left :
    (A.mul 0 i).app U ((oneHom A).val.app U r) x =
      (eqToHom (congrArg A.piece (zero_add i).symm)).val.app U (r • x) :=
  (congrArg (fun t ↦ (A.mul 0 i).app U t x) (oneHom_val_app A U r)).trans
    (((A.mul 0 i).map_smul_left U r (A.one.eval U) x).trans
      ((congrArg (r • ·) (eq_of_heq ((A.one_mul i U x).trans
        (DCAG.TensorSheafWorld.heq_eqToHom_val_app A.piece
          (zero_add i).symm U x).symm))).trans
        (((eqToHom (congrArg A.piece (zero_add i).symm)).val.app U).hom.map_smul r x).symm))

/-- Multiplying a local section on the right by the image of a scalar under `oneHom` is
multiplication by that scalar, transported along `i + 0 = i`. -/
theorem mul_oneHom_right :
    (A.mul i 0).app U x ((oneHom A).val.app U r) =
      (eqToHom (congrArg A.piece (add_zero i).symm)).val.app U (r • x) :=
  (congrArg ((A.mul i 0).app U x) (oneHom_val_app A U r)).trans
    (((A.mul i 0).map_smul_right U r x (A.one.eval U)).trans
      ((congrArg (r • ·) (eq_of_heq ((A.mul_one i U x).trans
        (DCAG.TensorSheafWorld.heq_eqToHom_val_app A.piece
          (add_zero i).symm U x).symm))).trans
        (((eqToHom (congrArg A.piece (add_zero i).symm)).val.app U).hom.map_smul r x).symm))

end Sections

variable (hO : Presheaf.IsSheaf J (DCAG.ringPresheaf
  Osharp.obj)) (i : ℤ)

include hO

/-- The global unit of a sheaf of graded algebras is a left identity, as an equality of morphisms
out of `𝟙_ ⊗ A_i`. -/
theorem mulSheaf_one_mul :
    oneHom A ▷ A.piece i ≫ mulSheaf A 0 i =
      (λ_ (A.piece i)).hom ≫ eqToHom (congrArg A.piece (zero_add i).symm) := by
  refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := Osharp)
    (F := 𝟙_ (SheafOfModules.{w} (toRingCat J Osharp))) (G := A.piece i)
    (Q := A.piece (0 + i)) fun V s y ↦ ?_
  exact (congrArg ((mulSheaf A 0 i).val.app V)
      (DCAG.TensorSheafWorld.whiskerRight_val_app_tensorSheafUnit Osharp hO V
        (oneHom A) (A.piece i) s y)).trans
    ((mulSheaf_unit A 0 i V ((oneHom A).val.app V s) y).trans
      ((mul_oneHom_left A i V s y).trans
        (congrArg ((eqToHom (congrArg A.piece (zero_add i).symm)).val.app V)
          (DCAG.TensorSheafWorld.leftUnitor_hom_val_app_tensorSheafUnit Osharp hO
            (A.piece i) V s y).symm)))

/-- The global unit of a sheaf of graded algebras is a right identity, as an equality of morphisms
out of `A_i ⊗ 𝟙_`. The right-handed counterpart of `mulSheaf_one_mul`. -/
theorem mulSheaf_mul_one :
    A.piece i ◁ oneHom A ≫ mulSheaf A i 0 =
      (ρ_ (A.piece i)).hom ≫ eqToHom (congrArg A.piece (add_zero i).symm) := by
  refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := Osharp)
    (F := A.piece i) (G := 𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)))
    (Q := A.piece (i + 0)) fun V y s ↦ ?_
  exact (congrArg ((mulSheaf A i 0).val.app V)
      (DCAG.TensorSheafWorld.whiskerLeft_val_app_tensorSheafUnit Osharp hO V
        (A.piece i) (oneHom A) y s)).trans
    ((mulSheaf_unit A i 0 V y ((oneHom A).val.app V s)).trans
      ((mul_oneHom_right A i V s y).trans
        (congrArg ((eqToHom (congrArg A.piece (add_zero i).symm)).val.app V)
          (DCAG.TensorSheafWorld.rightUnitor_hom_val_app_tensorSheafUnit Osharp hO
            (A.piece i) V y s).symm)))

end One

/-! ### A sheaf of graded algebras from morphism-level data -/

section OfMorphismData

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.TensorSheafWorld.monoidalCategory

variable (hO : Presheaf.IsSheaf J (DCAG.ringPresheaf
  Osharp.obj))
  (piece : ℤ → SheafOfModules.{w} (toRingCat J Osharp))
  (mul : ∀ i j : ℤ, piece i ⊗ piece j ⟶ piece (i + j))
  (one : 𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)) ⟶ piece 0)

/-- The bilinear map on local sections underlying a morphism out of the tensor product sheaf:
`x, y ↦ φ (η (x ⊗ₜ y))`, for `η` the sheafification unit. -/
noncomputable def bilinearOfHom (i j : ℤ) :
    SheafOfModules.BilinearMap (piece i) (piece j) (piece (i + j)) :=
  PresheafOfModules.toBilinear
    (PresheafOfModules.tensorSheafUnit (piece i) (piece j) ≫ (mul i j).val)

include hO

private lemma bilinearOfHom_assoc {i j k : ℤ} (h : mul i j ▷ piece k ≫ mul (i + j) k =
      (α_ (piece i) (piece j) (piece k)).hom ≫ piece i ◁ mul j k ≫ mul i (j + k) ≫
        eqToHom (congrArg piece (add_assoc i j k).symm))
    (U : Cᵒᵖ) (x : (piece i).val.obj U) (y : (piece j).val.obj U) (z : (piece k).val.obj U) :
    HEq ((bilinearOfHom piece mul (i + j) k).app U ((bilinearOfHom piece mul i j).app U x y) z)
      ((bilinearOfHom piece mul i (j + k)).app U x ((bilinearOfHom piece mul j k).app U y z)) := by
  have hL : (mul i j ▷ piece k ≫ mul (i + j) k).val.app U
        ((PresheafOfModules.tensorSheafUnit (piece i ⊗ piece j) (piece k)).app U
          ((PresheafOfModules.tensorSheafUnit (piece i) (piece j)).app U (x ⊗ₜ y) ⊗ₜ z)) =
      (bilinearOfHom piece mul (i + j) k).app U
        ((bilinearOfHom piece mul i j).app U x y) z :=
    congrArg ((mul (i + j) k).val.app U)
      (DCAG.TensorSheafWorld.whiskerRight_val_app_tensorSheafUnit Osharp hO U
        (mul i j) (piece k)
        ((PresheafOfModules.tensorSheafUnit (piece i) (piece j)).app U (x ⊗ₜ y)) z)
  have hR : ((α_ (piece i) (piece j) (piece k)).hom ≫ piece i ◁ mul j k ≫
        mul i (j + k) ≫ eqToHom (congrArg piece (add_assoc i j k).symm)).val.app U
        ((PresheafOfModules.tensorSheafUnit (piece i ⊗ piece j) (piece k)).app U
          ((PresheafOfModules.tensorSheafUnit (piece i) (piece j)).app U (x ⊗ₜ y) ⊗ₜ z)) =
      (eqToHom (congrArg piece (add_assoc i j k).symm)).val.app U
        ((bilinearOfHom piece mul i (j + k)).app U x
          ((bilinearOfHom piece mul j k).app U y z)) :=
    congrArg ((eqToHom (congrArg piece (add_assoc i j k).symm)).val.app U)
      (congrArg ((mul i (j + k)).val.app U)
        ((congrArg ((piece i ◁ mul j k).val.app U)
            (DCAG.TensorSheafWorld.associator_hom_val_app_tensorSheafUnit Osharp hO
              (piece i) (piece j) (piece k) U x y z)).trans
          (DCAG.TensorSheafWorld.whiskerLeft_val_app_tensorSheafUnit Osharp hO U
            (piece i) (mul j k) x
            ((PresheafOfModules.tensorSheafUnit (piece j) (piece k)).app U (y ⊗ₜ z)))))
  refine HEq.trans (heq_of_eq (hL.symm.trans ((congrArg
    (fun ψ : (piece i ⊗ piece j) ⊗ piece k ⟶ piece (i + j + k) ↦ ψ.val.app U
      ((PresheafOfModules.tensorSheafUnit (piece i ⊗ piece j) (piece k)).app U
        ((PresheafOfModules.tensorSheafUnit (piece i) (piece j)).app U (x ⊗ₜ y) ⊗ₜ z)))
    h).trans hR))) ?_
  exact DCAG.TensorSheafWorld.heq_eqToHom_val_app piece (add_assoc i j k).symm U _

private lemma bilinearOfHom_one_left {i : ℤ} (h : one ▷ piece i ≫ mul 0 i =
      (λ_ (piece i)).hom ≫ eqToHom (congrArg piece (zero_add i).symm))
    (U : Cᵒᵖ) (x : (piece i).val.obj U) :
    HEq ((bilinearOfHom piece mul 0 i).app U (((piece 0).unitHomEquiv one).eval U) x) x := by
  have hL : (one ▷ piece i ≫ mul 0 i).val.app U
        ((PresheafOfModules.tensorSheafUnit
          (𝟙_ (SheafOfModules.{w} (toRingCat J Osharp))) (piece i)).app U
            ((1 : (toRingCat J Osharp).obj.obj U) ⊗ₜ x)) =
      (bilinearOfHom piece mul 0 i).app U
        (((piece 0).unitHomEquiv one).eval U) x :=
    congrArg ((mul 0 i).val.app U)
      (DCAG.TensorSheafWorld.whiskerRight_val_app_tensorSheafUnit Osharp hO U
        one (piece i) (1 : (toRingCat J Osharp).obj.obj U) x)
  have hR : ((λ_ (piece i)).hom ≫ eqToHom (congrArg piece (zero_add i).symm)).val.app U
        ((PresheafOfModules.tensorSheafUnit
          (𝟙_ (SheafOfModules.{w} (toRingCat J Osharp))) (piece i)).app U
            ((1 : (toRingCat J Osharp).obj.obj U) ⊗ₜ x)) =
      (eqToHom (congrArg piece (zero_add i).symm)).val.app U x :=
    congrArg ((eqToHom (congrArg piece (zero_add i).symm)).val.app U)
      ((DCAG.TensorSheafWorld.leftUnitor_hom_val_app_tensorSheafUnit Osharp hO
        (piece i) U (1 : (toRingCat J Osharp).obj.obj U) x).trans (one_smul _ x))
  refine HEq.trans (heq_of_eq (hL.symm.trans ((congrArg
    (fun ψ : 𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)) ⊗ piece i ⟶ piece (0 + i) ↦
      ψ.val.app U ((PresheafOfModules.tensorSheafUnit
        (𝟙_ (SheafOfModules.{w} (toRingCat J Osharp))) (piece i)).app U
          ((1 : (toRingCat J Osharp).obj.obj U) ⊗ₜ x)))
    h).trans hR))) ?_
  exact DCAG.TensorSheafWorld.heq_eqToHom_val_app piece (zero_add i).symm U x

private lemma bilinearOfHom_one_right {i : ℤ} (h : piece i ◁ one ≫ mul i 0 =
      (ρ_ (piece i)).hom ≫ eqToHom (congrArg piece (add_zero i).symm))
    (U : Cᵒᵖ) (x : (piece i).val.obj U) :
    HEq ((bilinearOfHom piece mul i 0).app U x (((piece 0).unitHomEquiv one).eval U)) x := by
  have hL : (piece i ◁ one ≫ mul i 0).val.app U
        ((PresheafOfModules.tensorSheafUnit (piece i)
          (𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)))).app U
            (x ⊗ₜ (1 : (toRingCat J Osharp).obj.obj U))) =
      (bilinearOfHom piece mul i 0).app U x
        (((piece 0).unitHomEquiv one).eval U) :=
    congrArg ((mul i 0).val.app U)
      (DCAG.TensorSheafWorld.whiskerLeft_val_app_tensorSheafUnit Osharp hO U
        (piece i) one x (1 : (toRingCat J Osharp).obj.obj U))
  have hR : ((ρ_ (piece i)).hom ≫ eqToHom (congrArg piece (add_zero i).symm)).val.app U
        ((PresheafOfModules.tensorSheafUnit (piece i)
          (𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)))).app U
            (x ⊗ₜ (1 : (toRingCat J Osharp).obj.obj U))) =
      (eqToHom (congrArg piece (add_zero i).symm)).val.app U x :=
    congrArg ((eqToHom (congrArg piece (add_zero i).symm)).val.app U)
      ((DCAG.TensorSheafWorld.rightUnitor_hom_val_app_tensorSheafUnit Osharp hO
        (piece i) U x (1 : (toRingCat J Osharp).obj.obj U)).trans (one_smul _ x))
  refine HEq.trans (heq_of_eq (hL.symm.trans ((congrArg
    (fun ψ : piece i ⊗ 𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)) ⟶ piece (i + 0) ↦
      ψ.val.app U ((PresheafOfModules.tensorSheafUnit (piece i)
        (𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)))).app U
          (x ⊗ₜ (1 : (toRingCat J Osharp).obj.obj U))))
    h).trans hR))) ?_
  exact DCAG.TensorSheafWorld.heq_eqToHom_val_app piece (add_zero i).symm U x

/-- A sheaf of graded algebras assembled from morphism-level data. -/
noncomputable def ofMorphismData
    (hassoc : ∀ i j k : ℤ, mul i j ▷ piece k ≫ mul (i + j) k =
      (α_ (piece i) (piece j) (piece k)).hom ≫ piece i ◁ mul j k ≫ mul i (j + k) ≫
        eqToHom (congrArg piece (add_assoc i j k).symm))
    (hone : ∀ i : ℤ, one ▷ piece i ≫ mul 0 i =
      (λ_ (piece i)).hom ≫ eqToHom (congrArg piece (zero_add i).symm))
    (hone' : ∀ i : ℤ, piece i ◁ one ≫ mul i 0 =
      (ρ_ (piece i)).hom ≫ eqToHom (congrArg piece (add_zero i).symm)) :
    GradedAlgebra.{w, w} (toRingCat J Osharp) where
  piece := piece
  mul := bilinearOfHom piece mul
  one := (piece 0).unitHomEquiv one
  mul_assoc i j k := by exact bilinearOfHom_assoc hO piece mul (hassoc i j k)
  one_mul i := by exact bilinearOfHom_one_left hO piece mul one (hone i)
  mul_one i := by exact bilinearOfHom_one_right hO piece mul one (hone' i)

end OfMorphismData

end SheafOfModules.GradedAlgebra

namespace DCAG.PullbackGradedAlgebra

/-! ### The pullback of sheaves of modules is monoidal -/

open DCAG.PullbackMonoidalSheaf DCAG.SheafOfModules.SliceRestriction
open SheafOfModules.GradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The monoidal structure on sheaves of modules on a ringed space. -/
@[instance_reducible]
noncomputable def monoidalCategory (Z : RingedSpace.{u, u}) :
    MonoidalCategory (SheafOfModules.{u} (structureRingSheaf Z)) :=
  DCAG.TensorSheafWorld.monoidalCategory
    (J := Opens.grothendieckTopology Z.carrier) Z.sheaf

attribute [local instance] monoidalCategory

/-- The pullback as a functor between the localized monoidal categories. -/
noncomputable abbrev pullbackFunctorLocalized :
    localizedSrc Y.presheaf (structureSheafRing Y).property ⥤
      localizedSrc X.presheaf (structureSheafRing X).property :=
  pullbackFunctor f

/-- The pullback is a monoidal functor between the localized monoidal categories. -/
@[instance_reducible]
noncomputable def pullbackFunctorLocalizedMonoidal :
    (pullbackFunctorLocalized f).Monoidal :=
  pullbackMonoidal f

/-- The pullback of sheaves of modules along a morphism of ringed spaces is a monoidal functor. -/
@[instance_reducible,
  ega "0 4.3.4" "partial",
  ega "IV 10.2.8" "more general",
  sga "4 IV 13.4" "(c), formula (13.4.4)"]
noncomputable def pullbackStrictMonoidal : (pullbackFunctor f).Monoidal :=
  letI := DCAG.SheafOfModules.Strict.monoidalCategory Y.presheaf
    (structureSheafRing Y).property
  letI := DCAG.SheafOfModules.Strict.monoidalCategory X.presheaf
    (structureSheafRing X).property
  letI := pullbackFunctorLocalizedMonoidal f
  letI := toLocalizedMonoidalMonoidal Y.presheaf (structureSheafRing Y).property
  letI := fromLocalizedMonoidalMonoidal X.presheaf (structureSheafRing X).property
  inferInstanceAs ((DCAG.SheafOfModules.Strict.toLocalizedMonoidal Y.presheaf
    (structureSheafRing Y).property ⋙ pullbackFunctorLocalized f ⋙
      fromLocalizedMonoidal X.presheaf (structureSheafRing X).property).Monoidal)

/-! ### The pulled-back multiplication and unit -/

section Mul

variable (A : SheafOfModules.GradedAlgebra.{u, u}
  (toRingCat (Opens.grothendieckTopology Y.carrier) Y.sheaf))

/-- The multiplication of `f^*A`: the multiplication of `A` in degrees `i` and `j`, conjugated by
the tensorator of the monoidal pullback functor. -/
noncomputable def pullbackMul (i j : ℤ) :
    (pullbackFunctor f).obj (A.piece i) ⊗ (pullbackFunctor f).obj (A.piece j) ⟶
      (pullbackFunctor f).obj (A.piece (i + j)) :=
  letI := pullbackStrictMonoidal f
  DCAG.MonoidalGraded.mapMul (F := pullbackFunctor f) (X := A.piece i) (Y := A.piece j)
    (Z := A.piece (i + j)) (mulSheaf A i j)

/-- The global unit of `f^*A`, as a morphism `𝟙_ ⟶ f^*(A_0)`: the global unit of `A`, conjugated by
the unit morphism of the monoidal pullback functor. -/
noncomputable def pullbackOne : 𝟙_ (SheafOfModules.{u} (structureRingSheaf X)) ⟶
    (pullbackFunctor f).obj (A.piece 0) :=
  letI := pullbackStrictMonoidal f
  DCAG.MonoidalGraded.mapOne (F := pullbackFunctor f) (X := A.piece 0) (oneHom A)

variable (hY : Presheaf.IsSheaf (Opens.grothendieckTopology Y.carrier)
  (ringPresheaf Y.sheaf.obj))

include hY

/-- The multiplication of `f^*A` is associative, as an equality of morphisms out of `f^*(A_i) ⊗
f^*(A_j) ⊗ f^*(A_k)`. -/
theorem pullbackMul_assoc (i j k : ℤ) :
    pullbackMul f A i j ▷ (pullbackFunctor f).obj (A.piece k) ≫ pullbackMul f A (i + j) k =
      (α_ ((pullbackFunctor f).obj (A.piece i)) ((pullbackFunctor f).obj (A.piece j))
            ((pullbackFunctor f).obj (A.piece k))).hom ≫
        (pullbackFunctor f).obj (A.piece i) ◁ pullbackMul f A j k ≫
          pullbackMul f A i (j + k) ≫
            eqToHom (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n))
              (add_assoc i j k).symm) := by
  let _ := pullbackStrictMonoidal f
  refine (DCAG.MonoidalGraded.mapMul_assoc (pullbackFunctor f) (mulSheaf A i j)
    (mulSheaf A j k) (mulSheaf A (i + j) k)
    (mulSheaf A i (j + k) ≫ eqToHom (congrArg A.piece (add_assoc i j k).symm))
    (DCAG.TensorSheafWorld.mulSheaf_assoc Y.sheaf hY A i j k)).trans ?_
  refine congrArg (fun ϑ ↦ (α_ ((pullbackFunctor f).obj (A.piece i))
      ((pullbackFunctor f).obj (A.piece j)) ((pullbackFunctor f).obj (A.piece k))).hom ≫
    (pullbackFunctor f).obj (A.piece i) ◁ pullbackMul f A j k ≫ ϑ) ?_
  exact (DCAG.MonoidalGraded.mapMul_comp (pullbackFunctor f) (mulSheaf A i (j + k))
    (eqToHom (congrArg A.piece (add_assoc i j k).symm))).trans
    (congrArg (fun ϑ ↦ pullbackMul f A i (j + k) ≫ ϑ)
      (eqToHom_map (pullbackFunctor f) (congrArg A.piece (add_assoc i j k).symm)))

/-- The global unit of `f^*A` is a left identity, as an equality of morphisms. -/
theorem pullbackOne_mul (i : ℤ) :
    pullbackOne f A ▷ (pullbackFunctor f).obj (A.piece i) ≫ pullbackMul f A 0 i =
      (λ_ ((pullbackFunctor f).obj (A.piece i))).hom ≫
        eqToHom (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (zero_add i).symm) := by
  let _ := pullbackStrictMonoidal f
  simpa only [pullbackOne, pullbackMul, eqToHom_map] using
    DCAG.MonoidalGraded.mapOne_mul (pullbackFunctor f) (oneHom A) (mulSheaf A 0 i)
      (eqToHom (congrArg A.piece (zero_add i).symm)) (mulSheaf_one_mul A hY i)

/-- The global unit of `f^*A` is a right identity, as an equality of morphisms. -/
theorem pullbackMul_one (i : ℤ) :
    (pullbackFunctor f).obj (A.piece i) ◁ pullbackOne f A ≫ pullbackMul f A i 0 =
      (ρ_ ((pullbackFunctor f).obj (A.piece i))).hom ≫
        eqToHom (congrArg (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (add_zero i).symm) := by
  let _ := pullbackStrictMonoidal f
  simpa only [pullbackOne, pullbackMul, eqToHom_map] using
    DCAG.MonoidalGraded.mapMul_one (pullbackFunctor f) (oneHom A) (mulSheaf A i 0)
      (eqToHom (congrArg A.piece (add_zero i).symm)) (mulSheaf_mul_one A hY i)

/-! ### The sheaf of graded algebras `f^*A` -/

/-- The pullback of a sheaf of graded algebras along a morphism of ringed spaces is a sheaf of
graded algebras, with homogeneous pieces the degreewise pullbacks `f^*(A_n)`. -/
noncomputable def pullbackGradedAlgebra :
    SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X) :=
  ofMorphismData (Osharp := X.sheaf) (structureSheafRing X).property
    (fun n ↦ (pullbackFunctor f).obj (A.piece n)) (pullbackMul f A) (pullbackOne f A)
    (pullbackMul_assoc f A hY) (pullbackOne_mul f A hY) (pullbackMul_one f A hY)

end Mul

end DCAG.PullbackGradedAlgebra

end
