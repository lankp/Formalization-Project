/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafWorldBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections

/-!
# The monoidal structure of sheaves of modules on sections

The sheaf of rings is that of a sheaf of commutative rings.

## Main definitions

* `DCAG.TensorSheafWorld.monoidalCategory`: the monoidal structure whose tensor product is the
  tensor product sheaf.
* `SheafOfModules.GradedAlgebra.mulSheaf`: the morphism out of a tensor product of a bilinear
  multiplication.

## Main results

* `DCAG.TensorSheafWorld.associator_hom_val_app_tensorSheafUnit`: the associator on sections `(m ⊗ₜ
  n) ⊗ₜ p`.
* `PresheafOfModules.tensorSheaf_hom_ext₂`: two morphisms out of a triple tensor product are
  equal if they agree on such sections.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules.
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA) — sheafification and tensor
  products.
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW) — sheaves of graded
  algebras.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CategoryTheory.Sheaf PresheafOfModules
open DCAG (ringPresheaf)

open scoped TensorProduct

universe v u w a

namespace DCAG.TensorSheafWorld

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules

section Bridge

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (Osharp : Sheaf J CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf
    Osharp.obj))

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F G : SheafOfModules.{w} (toRingCat J Osharp))

variable {F' G' : SheafOfModules.{w} (toRingCat J Osharp)}

omit hO in
/-- The tensor product bifunctor on morphisms, computed on a local pure tensor. -/
theorem tensorSheafBifunctor_map_val_app_tensorSheafUnit (f : F ⟶ F') (g : G ⟶ G') (V : Cᵒᵖ)
    (x : F.val.obj V) (y : G.val.obj V) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).map f).app _ ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj _).map g)).val.app V
        ((tensorSheafUnit F G).app V (x ⊗ₜ y)) =
      (tensorSheafUnit F' G').app V (f.val.app V x ⊗ₜ g.val.app V y) := by
  refine (PresheafOfModules.hom_congr_apply
    (congrArg (SheafOfModules.forget
      (DCAG.SheafOfModules.Tensor.ringSheaf Osharp)).map
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Osharp f g)) V
    ((tensorSheafUnit F G).app V (x ⊗ₜ y))).trans ?_
  exact (DCAG.SheafOfModules.Tensor.unit_naturality_apply
      (PresheafOfModules.tensorHom f.val g.val) V (x ⊗ₜ y)).trans
    (congrArg ((tensorSheafUnit F' G').app V)
      (PresheafOfModules.tensorHom_tmul f.val g.val V x y))

end Bridge

section Monoidal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (Osharp : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The monoidal structure on sheaves of modules over the sheaf of rings of a sheaf of commutative
rings. -/
@[instance_reducible]
noncomputable def monoidalCategory :
    MonoidalCategory (SheafOfModules.{w} (toRingCat J Osharp)) :=
  DCAG.SheafOfModules.Strict.monoidalCategory Osharp.obj (toRingCat J Osharp).property

attribute [local instance] monoidalCategory

variable (hO : Presheaf.IsSheaf J (ringPresheaf
  Osharp.obj))
  (M N P : SheafOfModules.{w} (toRingCat J Osharp)) (V : Cᵒᵖ)

include hO

/-- The associator sends `(m ⊗ₜ n) ⊗ₜ p` to `m ⊗ₜ (n ⊗ₜ p)`. -/
theorem associator_hom_val_app_tensorSheafUnit
    (m : M.val.obj V) (n : N.val.obj V) (p : P.val.obj V) :
    (α_ M N P).hom.val.app V
        ((tensorSheafUnit (M ⊗ N) P).app V ((tensorSheafUnit M N).app V (m ⊗ₜ n) ⊗ₜ p)) =
      (tensorSheafUnit M (N ⊗ P)).app V (m ⊗ₜ (tensorSheafUnit N P).app V (n ⊗ₜ p)) :=
  DCAG.SheafOfModules.associator_hom_val_app_tmul Osharp.obj hO M N P V m n p

/-- The left unitor sends `r ⊗ₜ m` to `r • m`. -/
theorem leftUnitor_hom_val_app_tensorSheafUnit (r : (toRingCat J Osharp).obj.obj V)
    (m : M.val.obj V) :
    (λ_ M).hom.val.app V
        ((tensorSheafUnit (𝟙_ (SheafOfModules.{w} (toRingCat J Osharp))) M).app V (r ⊗ₜ m)) =
      r • m :=
  DCAG.SheafOfModules.leftUnitor_hom_val_app_tmul Osharp.obj hO M V r m

/-- The right unitor sends `m ⊗ₜ r` to `r • m`. -/
theorem rightUnitor_hom_val_app_tensorSheafUnit (m : M.val.obj V)
    (r : (toRingCat J Osharp).obj.obj V) :
    (ρ_ M).hom.val.app V
        ((tensorSheafUnit M (𝟙_ (SheafOfModules.{w} (toRingCat J Osharp)))).app V (m ⊗ₜ r)) =
      r • m :=
  DCAG.SheafOfModules.rightUnitor_hom_val_app_tmul Osharp.obj hO M V m r

omit hO in
/-- A morphism of sheaves of modules which is the sheafification of a morphism `ψ` of presheaves
acts on the image of a local section `a` under the sheafification unit by acting as `ψ` on `a`. -/
private theorem val_app_unit_of_eq_sheafify_map
    {M₁ M₂ N₁ N₂ : SheafOfModules.{w} (toRingCat J Osharp)} (φ : M₁ ⊗ N₁ ⟶ M₂ ⊗ N₂)
    (ψ : M₁.val ⊗ N₁.val ⟶ M₂.val ⊗ N₂.val)
    (h : φ = (DCAG.SheafOfModules.Tensor.sheafification Osharp).map ψ)
    (a : (M₁.val ⊗ N₁.val).obj V) :
    φ.val.app V ((tensorSheafUnit M₁ N₁).app V a) = (tensorSheafUnit M₂ N₂).app V (ψ.app V a) :=
  (congrArg (fun φ : M₁ ⊗ N₁ ⟶ M₂ ⊗ N₂ ↦ φ.val.app V ((tensorSheafUnit M₁ N₁).app V a)) h).trans
    (DCAG.SheafOfModules.Tensor.unit_naturality_apply ψ V a)

/-- The morphism `f ▷ N` sends `m ⊗ₜ n` to `f m ⊗ₜ n`. -/
theorem whiskerRight_val_app_tensorSheafUnit {M M' : SheafOfModules.{w} (toRingCat J Osharp)}
    (f : M ⟶ M') (Z : SheafOfModules.{w} (toRingCat J Osharp)) (m : M.val.obj V)
    (z : Z.val.obj V) :
    (f ▷ Z).val.app V ((tensorSheafUnit M Z).app V (m ⊗ₜ z)) =
      (tensorSheafUnit M' Z).app V (f.val.app V m ⊗ₜ z) :=
  val_app_unit_of_eq_sheafify_map Osharp V _ _
    (DCAG.SheafOfModules.whiskerRight_eq_sheafify_map Osharp.obj hO f Z) _

/-- The morphism `M ◁ g` sends `m ⊗ₜ n` to `m ⊗ₜ g n`. -/
theorem whiskerLeft_val_app_tensorSheafUnit (Z : SheafOfModules.{w} (toRingCat J Osharp))
    {M M' : SheafOfModules.{w} (toRingCat J Osharp)} (f : M ⟶ M') (z : Z.val.obj V)
    (m : M.val.obj V) :
    (Z ◁ f).val.app V ((tensorSheafUnit Z M).app V (z ⊗ₜ m)) =
      (tensorSheafUnit Z M').app V (z ⊗ₜ f.val.app V m) :=
  val_app_unit_of_eq_sheafify_map Osharp V _ _
    (DCAG.SheafOfModules.whiskerLeft_eq_sheafify_map Osharp.obj hO Z f) _

end Monoidal

end DCAG.TensorSheafWorld

namespace PresheafOfModules

/-! ### Morphisms out of a twice-iterated tensor product -/

section IteratedHomExt

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {F G H T Q : PresheafOfModules.{a} (O ⋙ forget₂ CommRingCat RingCat)}

/-- Two morphisms out of a twice-iterated objectwise tensor product of presheaves of modules which
agree on the triple pure tensors `(x ⊗ₜ y) ⊗ₜ z` of local sections are equal. -/
theorem tensorObj_hom_ext₂ {φ ψ : tensorObj (tensorObj F G) H ⟶ Q}
    (h : ∀ (U : Cᵒᵖ) (x : F.obj U) (y : G.obj U) (z : H.obj U),
      Hom.app φ U ((x ⊗ₜ y) ⊗ₜ z) = Hom.app ψ U ((x ⊗ₜ y) ⊗ₜ z)) :
    φ = ψ :=
  hom_ext fun U ↦ ModuleCat.hom_ext (TensorProduct.ext_threefold (h U))

/-- Two morphisms out of `tensorObj T H` agreeing on the pure tensors `η (x ⊗ₜ y) ⊗ₜ z` are equal,
provided the target is separated and `η : tensorObj F G ⟶ T` is locally surjective. -/
theorem tensorObj_hom_ext_of_isLocallySurjective (hQ : Presheaf.IsSeparated J Q.presheaf)
    (η : tensorObj F G ⟶ T) [IsLocallySurjective J η] {φ ψ : tensorObj T H ⟶ Q}
    (h : ∀ (U : Cᵒᵖ) (x : F.obj U) (y : G.obj U) (z : H.obj U),
      Hom.app φ U (Hom.app η U (x ⊗ₜ y) ⊗ₜ z) = Hom.app ψ U (Hom.app η U (x ⊗ₜ y) ⊗ₜ z)) :
    φ = ψ := by
  have key : ofBilinear ((toBilinear φ).compLeft η) = ofBilinear ((toBilinear ψ).compLeft η) :=
    tensorObj_hom_ext₂ fun U x y z ↦
      (ofBilinear_tmul ((toBilinear φ).compLeft η) U (x ⊗ₜ y) z).trans
        ((h U x y z).trans (ofBilinear_tmul ((toBilinear ψ).compLeft η) U (x ⊗ₜ y) z).symm)
  refine tensorObj_hom_ext fun U t z ↦ ?_
  exact DCAG.BilinearMap.app_eq_of_isLocallySurjective hQ η (toBilinear φ) (toBilinear ψ)
    (fun X x y ↦ (ofBilinear_tmul _ X x y).symm.trans
      ((congrArg (fun ϑ ↦ Hom.app ϑ X (x ⊗ₜ y)) key).trans (ofBilinear_tmul _ X x y))) U t z

end IteratedHomExt

section TensorSheafIteratedHomExt

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]
  {F G H Q : SheafOfModules.{a} (toRingCat J Osharp)}

/-- Two morphisms out of a twice-iterated tensor product of sheaves of modules which agree on the
images of the triple pure tensors of local sections are equal. -/
theorem tensorSheaf_hom_ext₂
    {φ ψ : ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj F).obj G)).obj H ⟶ Q}
    (h : ∀ (U : Cᵒᵖ) (x : F.val.obj U) (y : G.val.obj U) (z : H.val.obj U),
      φ.val.app U ((tensorSheafUnit (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj F).obj
          G)
          H).app U ((tensorSheafUnit F G).app U (x ⊗ₜ y) ⊗ₜ z)) =
        ψ.val.app U ((tensorSheafUnit (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj F).obj
            G)
          H).app U ((tensorSheafUnit F G).app U (x ⊗ₜ y) ⊗ₜ z))) :
    φ = ψ := by
  have : IsLocallySurjective J (tensorSheafUnit F G) :=
    DCAG.SheafOfModules.Tensor.isLocallySurjective_sheafificationAdjunction_unit_app Osharp
      (tensorObj F.val G.val)
  refine tensorSheaf_hom_ext fun U t z ↦ ?_
  exact hom_congr_apply (tensorObj_hom_ext_of_isLocallySurjective Q.isSheaf.isSeparated
    (tensorSheafUnit F G)
    (φ := tensorSheafUnit (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj F).obj G) H ≫
        φ.val)
    (ψ := tensorSheafUnit (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj F).obj G) H ≫
        ψ.val)
    h) U (t ⊗ₜ z)

end TensorSheafIteratedHomExt

end PresheafOfModules

namespace SheafOfModules.GradedAlgebra

/-! ### Multiplication of a sheaf of graded algebras in two general degrees -/

section Mul

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  (A : GradedAlgebra.{w, a} (toRingCat J Osharp))

/-- Multiplication in degrees `i` and `j`, `A_i ⊗ A_j ⟶ A_{i+j}`, as a morphism out of the
objectwise tensor product of the underlying presheaves of modules. -/
noncomputable def mulPresheaf (i j : ℤ) :
    tensorObj (A.piece i).val (A.piece j).val ⟶ (A.piece (i + j)).val :=
  PresheafOfModules.ofBilinear (A.mul i j)

/-- On local sections, `mulPresheaf A i j` sends `x ⊗ₜ y` to the product
`(A.mul i j).app U x y`. -/
@[simp]
theorem mulPresheaf_tmul (i j : ℤ) (U : Cᵒᵖ) (x : (A.piece i).val.obj U)
    (y : (A.piece j).val.obj U) :
    PresheafOfModules.Hom.app (mulPresheaf A i j) U (x ⊗ₜ y) = (A.mul i j).app U x y :=
  PresheafOfModules.ofBilinear_tmul (A.mul i j) U x y

variable [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- Multiplication in degrees `i` and `j`, `A_i ⊗ A_j ⟶ A_{i+j}`, as a morphism of sheaves of
modules out of the tensor product sheaf. -/
noncomputable def mulSheaf (i j : ℤ) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj (A.piece i)).obj (A.piece j) ⟶ A.piece (i
        + j) :=
  tensorSheafDesc (mulPresheaf A i j)

/-- On the image of a local section `x ⊗ₜ y` under the sheafification unit, `mulSheaf A i j` is
the product `(A.mul i j).app U x y`. -/
@[simp]
theorem mulSheaf_unit (i j : ℤ) (U : Cᵒᵖ) (x : (A.piece i).val.obj U)
    (y : (A.piece j).val.obj U) :
    (mulSheaf A i j).val.app U
        ((tensorSheafUnit (A.piece i) (A.piece j)).app U (x ⊗ₜ y)) = (A.mul i j).app U x y :=
  (tensorSheafDesc_unit (mulPresheaf A i j) U x y).trans (mulPresheaf_tmul A i j U x y)

end Mul

end SheafOfModules.GradedAlgebra

namespace DCAG.TensorSheafWorld

/-! ### Associativity of the multiplication of a sheaf of graded algebras -/

section Assoc

open SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{w}}

/-- Transport of a degreewise family of sheaves of modules along an equality of degrees acts on
local sections as the identity, up to `HEq`. -/
theorem heq_eqToHom_val_app (Y : ℤ → SheafOfModules.{a} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (y : (Y i).val.obj U) :
    HEq ((eqToHom (congrArg Y h)).val.app U y) y := by
  subst h; rfl

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (Osharp : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategory

variable (hO : Presheaf.IsSheaf J (ringPresheaf
  Osharp.obj))
  (A : SheafOfModules.GradedAlgebra.{w, w} (toRingCat J Osharp)) (i j k : ℤ)

include hO

/-- The composite of two multiplications, bracketed from the left, on a tensor of three sections. -/
private lemma whiskerRight_mulSheaf_comp_app (U : Cᵒᵖ) (x : (A.piece i).val.obj U)
    (y : (A.piece j).val.obj U) (z : (A.piece k).val.obj U) :
    (MonoidalCategoryStruct.whiskerRight (C := SheafOfModules.{w} (toRingCat J Osharp))
        (mulSheaf A i j) (A.piece k) ≫ mulSheaf A (i + j) k).val.app U
        ((tensorSheafUnit (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj (A.piece i)).obj
            (A.piece j)) (A.piece k)).app U
          ((tensorSheafUnit (A.piece i) (A.piece j)).app U (x ⊗ₜ y) ⊗ₜ z)) =
      (A.mul (i + j) k).app U ((A.mul i j).app U x y) z :=
  (congrArg ((mulSheaf A (i + j) k).val.app U)
      ((whiskerRight_val_app_tensorSheafUnit Osharp hO U (mulSheaf A i j) (A.piece k)
          ((tensorSheafUnit (A.piece i) (A.piece j)).app U (x ⊗ₜ y)) z).trans
        (congrArg (fun t ↦ (tensorSheafUnit (A.piece (i + j)) (A.piece k)).app U (t ⊗ₜ z))
          (mulSheaf_unit A i j U x y)))).trans
    (mulSheaf_unit A (i + j) k U ((A.mul i j).app U x y) z)

/-- The composite of two multiplications, bracketed from the right, on a tensor of three sections.
-/
private lemma whiskerLeft_mulSheaf_comp_app (U : Cᵒᵖ) (x : (A.piece i).val.obj U)
    (y : (A.piece j).val.obj U) (z : (A.piece k).val.obj U) :
    (mulSheaf A i (j + k)).val.app U ((A.piece i ◁ mulSheaf A j k).val.app U
        ((α_ (A.piece i) (A.piece j) (A.piece k)).hom.val.app U
          ((tensorSheafUnit (((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj
              (A.piece i)).obj (A.piece j)) (A.piece k)).app U
            ((tensorSheafUnit (A.piece i) (A.piece j)).app U (x ⊗ₜ y) ⊗ₜ z)))) =
      (A.mul i (j + k)).app U x ((A.mul j k).app U y z) :=
  (congrArg (fun w ↦ (mulSheaf A i (j + k)).val.app U
      ((A.piece i ◁ mulSheaf A j k).val.app U w))
    (associator_hom_val_app_tensorSheafUnit Osharp hO (A.piece i) (A.piece j) (A.piece k)
      U x y z)).trans
  ((congrArg ((mulSheaf A i (j + k)).val.app U)
    ((whiskerLeft_val_app_tensorSheafUnit Osharp hO U (A.piece i) (mulSheaf A j k) x
        ((tensorSheafUnit (A.piece j) (A.piece k)).app U (y ⊗ₜ z))).trans
      (congrArg (fun t ↦ (tensorSheafUnit (A.piece i) (A.piece (j + k))).app U (x ⊗ₜ t))
        (mulSheaf_unit A j k U y z)))).trans
    (mulSheaf_unit A i (j + k) U x ((A.mul j k).app U y z)))

/-- The multiplication of a sheaf of graded algebras is associative as a morphism out of the
twice-iterated tensor product sheaf. -/
theorem mulSheaf_assoc :
    MonoidalCategoryStruct.whiskerRight (C := SheafOfModules.{w} (toRingCat J Osharp))
        (mulSheaf A i j) (A.piece k) ≫ mulSheaf A (i + j) k =
      (α_ (A.piece i) (A.piece j) (A.piece k)).hom ≫ A.piece i ◁ mulSheaf A j k ≫
        mulSheaf A i (j + k) ≫ eqToHom (congrArg A.piece (add_assoc i j k).symm) := by
  refine PresheafOfModules.tensorSheaf_hom_ext₂ (Osharp := Osharp) (F := A.piece i)
    (G := A.piece j) (H := A.piece k) (Q := A.piece (i + j + k)) fun U x y z ↦ ?_
  have h4 : (A.mul (i + j) k).app U ((A.mul i j).app U x y) z =
      (eqToHom (congrArg A.piece (add_assoc i j k).symm)).val.app U
        ((A.mul i (j + k)).app U x ((A.mul j k).app U y z)) :=
    eq_of_heq ((A.mul_assoc i j k U x y z).trans
      (heq_eqToHom_val_app A.piece (add_assoc i j k).symm U
        ((A.mul i (j + k)).app U x ((A.mul j k).app U y z))).symm)
  refine (whiskerRight_mulSheaf_comp_app Osharp hO A i j k U x y z).trans (h4.trans ?_)
  exact congrArg ((eqToHom (congrArg A.piece (add_assoc i j k).symm)).val.app U)
    (whiskerLeft_mulSheaf_comp_app Osharp hO A i j k U x y z).symm

end Assoc

end DCAG.TensorSheafWorld

end
