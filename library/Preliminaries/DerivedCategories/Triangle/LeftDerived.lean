/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Triangle/LeftDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Opposite.Basic
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Preliminaries.Categories.EssentiallyConstant.Cofinal
import Preliminaries.Categories.EssentiallyConstant.IndObject
public import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.DerivedCategories.Morphisms
public import Preliminaries.Categories.Localization.Saturated.Defs
import Preliminaries.DerivedCategories.Localization.Pretriangulated
import Preliminaries.DerivedCategories.Localization.IndexCategory
import Preliminaries.DerivedCategories.Localization.Resolutions
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.Triangle.RightDerived

/-!
# Derived functors along a distinguished triangle

Let `F : C ⥤ H` be an exact functor of pretriangulated categories and `W` a saturated multiplicative
system of `C` compatible with the triangulation. If the left derived functor `LF` is defined at two
vertices of a distinguished triangle, then it is defined at the third, and the values form a
distinguished triangle. This is the statement for the right derived functor in the opposite
categories.

An object `X` computes `RF` if `RF` is defined at `X` and the canonical morphism `F(X) ⟶ RF(X)` is
an isomorphism, and dually for `LF`. If two vertices of a distinguished triangle compute a derived
functor, then so does the third.

## Main results

In the namespace `CategoryTheory.Functor`:

* `exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished`
* `computesRightDerived_and_computesLeftDerived_of_distTriang`

## References

* [Stacks Project, Tag 05SC](https://stacks.math.columbia.edu/tag/05SC)
* [Stacks Project, Tag 05SZ](https://stacks.math.columbia.edu/tag/05SZ)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped CategoryTheory.Pretriangulated.Opposite

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace DerivedFunctorValues

section Opposite

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {H : Type u₂} [Category.{v₂} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

variable {W : MorphismProperty C}

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The opposite of a saturated class of morphisms is saturated. -/
private lemma isSaturated_op (hW : W.IsSaturated) : W.op.IsSaturated where
  hasLeftCalculusOfFractions := by have := hW.hasRightCalculusOfFractions; infer_instance
  hasRightCalculusOfFractions := by have := hW.hasLeftCalculusOfFractions; infer_instance
  mem_of_comp_mem_comp f g h h₁ h₂ := hW.mem_of_comp_mem_comp h.unop g.unop f.unop h₂ h₁

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The opposite of a class of morphisms compatible with the shift is compatible with the shift. -/
private lemma isCompatibleWithShift_op (hW : W.IsSaturated) [W.IsCompatibleWithShift ℤ] :
    W.op.IsCompatibleWithShift ℤ where
  condition a := by
    apply MorphismProperty.ext
    intro X Y f
    change W.op ((shiftFunctor Cᵒᵖ a).map f) ↔ W.op f
    have := (isSaturated_op hW).respectsIso
    rw [shiftFunctor_op_map f a (-a) (by lia), W.op.cancel_left_of_respectsIso,
      W.op.cancel_right_of_respectsIso]
    exact MorphismProperty.IsCompatibleWithShift.iff W f.unop (-a)

/-- A morphism of distinguished triangles that is given on the second and third vertices, with
components in `W`, can be completed on the first vertex by a morphism in `W`. -/
private lemma exists_mem_of_rotate [W.IsCompatibleWithTriangulation]
    (S₁ S₂ : Triangle C) (h₁ : S₁ ∈ distTriang C) (h₂ : S₂ ∈ distTriang C)
    (b : S₁.obj₂ ⟶ S₂.obj₂) (c : S₁.obj₃ ⟶ S₂.obj₃) (hb : W b) (hc : W c)
    (comm : S₁.mor₂ ≫ c = b ≫ S₂.mor₂) :
    ∃ (a : S₁.obj₁ ⟶ S₂.obj₁) (_ : W a), S₁.mor₁ ≫ b = a ≫ S₂.mor₁ ∧
      S₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ S₂.mor₃ := by
  have key : ∀ a₀ : S₁.obj₁⟦(1 : ℤ)⟧ ⟶ S₂.obj₁⟦(1 : ℤ)⟧, W a₀ →
      S₁.mor₃ ≫ a₀ = c ≫ S₂.mor₃ →
      (-(S₁.mor₁⟦(1 : ℤ)⟧')) ≫ b⟦(1 : ℤ)⟧' = a₀ ≫ (-(S₂.mor₁⟦(1 : ℤ)⟧')) →
      ∃ (a : S₁.obj₁ ⟶ S₂.obj₁) (_ : W a), S₁.mor₁ ≫ b = a ≫ S₂.mor₁ ∧
        S₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ S₂.mor₃ := by
    intro a₀ ha₀ e₂ e₃
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_inj] at e₃
    have hmap := (shiftFunctor C (1 : ℤ)).map_preimage a₀
    refine ⟨(shiftFunctor C (1 : ℤ)).preimage a₀, ?_, ?_, ?_⟩
    · exact (MorphismProperty.IsCompatibleWithShift.iff W _ (1 : ℤ)).mp (by rwa [hmap])
    · exact (shiftFunctor C (1 : ℤ)).map_injective
        (by rwa [Functor.map_comp, Functor.map_comp, hmap])
    · rwa [hmap]
  obtain ⟨a₀, ha₀, e₂, e₃⟩ := MorphismProperty.compatible_with_triangulation
    S₁.rotate S₂.rotate (rot_of_distTriang _ h₁) (rot_of_distTriang _ h₂) b c hb hc comm
  exact key a₀ ha₀ e₂ e₃

/-- The opposite of a class of morphisms compatible with the triangulation is compatible with the
triangulation. -/
private lemma isCompatibleWithTriangulation_op (hW : W.IsSaturated)
    [W.IsCompatibleWithTriangulation] : W.op.IsCompatibleWithTriangulation where
  __ := isCompatibleWithShift_op hW
  compatible_with_triangulation T₁ T₂ hT₁ hT₂ a b ha hb comm := by
    rw [mem_distTriang_op_iff] at hT₁ hT₂
    obtain ⟨c, hc, hc₁, hc₂⟩ := exists_mem_of_rotate (W := W)
      (Triangle.mk T₂.mor₂.unop T₂.mor₁.unop
        (((opShiftFunctorEquivalence C 1).unitIso.inv.app T₂.obj₁).unop ≫
          T₂.mor₃.unop⟦(1 : ℤ)⟧'))
      (Triangle.mk T₁.mor₂.unop T₁.mor₁.unop
        (((opShiftFunctorEquivalence C 1).unitIso.inv.app T₁.obj₁).unop ≫
          T₁.mor₃.unop⟦(1 : ℤ)⟧'))
      hT₂ hT₁ b.unop a.unop hb ha (Quiver.Hom.op_inj comm.symm)
    dsimp only [Triangle.mk_mor₁, Triangle.mk_mor₂, Triangle.mk_mor₃] at hc₁ hc₂
    replace hc₂ := ((opShiftFunctorEquivalence C 1).unitIso.hom.app T₂.obj₁).unop ≫= hc₂
    dsimp at hc₂
    simp only [Category.assoc, Iso.unop_hom_inv_id_app_assoc] at hc₂
    refine ⟨c.op, hc, Quiver.Hom.unop_inj hc₁.symm, Quiver.Hom.unop_inj ?_⟩
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [unop_comp, unop_comp, Functor.map_comp, Functor.map_comp,
      Quiver.Hom.unop_op, hc₂, ← unop_comp_assoc, ← unop_comp_assoc,
      ← opShiftFunctorEquivalence_unitIso_inv_naturality]
    simp

end Opposite

section Duality

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {H : Type u₂} [Category.{v₂} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

variable {W : MorphismProperty C} {X : C}

/-- The index of `W/X` opposite to an index of `(op X)/W.op`. It is an abbreviation so that its
underlying morphism is visible. -/
private abbrev overOfUnderOp (s : W.op.Under ⊤ (Opposite.op X)) : W.Over ⊤ X :=
  MorphismProperty.Over.mk ⊤ s.hom.unop s.prop

/-- The index of `(op X)/W.op` opposite to an index of `W/X`. It is an abbreviation so that its
underlying morphism is visible. -/
private abbrev underOpOfOver (t : W.Over ⊤ X) : W.op.Under ⊤ (Opposite.op X) :=
  MorphismProperty.Under.mk ⊤ t.hom.op t.prop

/-- The morphism of `W/X` opposite to a morphism of `(op X)/W.op`. It is an abbreviation so that its
underlying morphism is visible. -/
private abbrev overOfUnderOpMap {s t : W.op.Under ⊤ (Opposite.op X)} (f : s ⟶ t) :
    overOfUnderOp t ⟶ overOfUnderOp s :=
  MorphismProperty.Over.homMk f.right.unop (Quiver.Hom.op_inj (MorphismProperty.Under.w f))

/-- The morphism of `(op X)/W.op` opposite to a morphism of `W/X`. It is an abbreviation so that its
underlying morphism is visible. -/
private abbrev underOpOfOverMap {s t : W.Over ⊤ X} (f : s ⟶ t) :
    underOpOfOver t ⟶ underOpOfOver s :=
  MorphismProperty.Under.homMk f.left.op (Quiver.Hom.unop_inj (MorphismProperty.Over.w f))

variable (F : C ⥤ H)

/-- The cocone on the ind-object of `F.op` at `op X` opposite to a cone on the pro-object of `F` at
`X`. -/
private def coconeOp (c : Cone (MorphismProperty.Over.forget W ⊤ X ⋙ Over.forget X ⋙ F)) :
    Cocone (MorphismProperty.Under.forget W.op ⊤ (Opposite.op X) ⋙
      Under.forget (Opposite.op X) ⋙ F.op) where
  pt := Opposite.op c.pt
  ι :=
    { app s := (c.π.app (overOfUnderOp s)).op
      naturality _ _ f :=
        (congrArg Quiver.Hom.op (c.w (overOfUnderOpMap f))).trans (Category.comp_id _).symm }

/-- The cone on the pro-object of `F` at `X` opposite to a cocone on the ind-object of `F.op` at
`op X`. -/
private def coneUnop (c : Cocone (MorphismProperty.Under.forget W.op ⊤ (Opposite.op X) ⋙
      Under.forget (Opposite.op X) ⋙ F.op)) :
    Cone (MorphismProperty.Over.forget W ⊤ X ⋙ Over.forget X ⋙ F) where
  pt := c.pt.unop
  π :=
    { app t := (c.ι.app (underOpOfOver t)).unop
      naturality _ _ f := (Category.id_comp _).trans
        (congrArg Quiver.Hom.unop (c.w (underOpOfOverMap f))).symm }

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroObject H] [HasShift H ℤ]
  [Preadditive H] [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] in
/-- A cone is a value of `LF` at `X` if and only if the opposite cocone is a value of the right
derived functor of `F.op` at `op X`. -/
private lemma isRightDerivedValueAt_op_coconeOp_iff
    (c : Cone (MorphismProperty.Over.forget W ⊤ X ⋙ Over.forget X ⋙ F)) :
    F.op.IsRightDerivedValueAt W.op (Opposite.op X) (coconeOp F c) ↔
      F.IsLeftDerivedValueAt W X c := by
  constructor
  · rintro ⟨s₀, r, hr, hfac⟩
    refine ⟨overOfUnderOp s₀, r.unop, Quiver.Hom.op_inj hr, fun s ↦ ?_⟩
    obtain ⟨t, u, v, huv⟩ := hfac (underOpOfOver s)
    exact ⟨overOfUnderOp t, overOfUnderOpMap u, overOfUnderOpMap v,
      (congrArg Quiver.Hom.unop huv).trans (Category.assoc _ _ _)⟩
  · rintro ⟨s₀, r, hr, hfac⟩
    refine ⟨underOpOfOver s₀, r.op, Quiver.Hom.unop_inj hr, fun s ↦ ?_⟩
    obtain ⟨t, u, v, huv⟩ := hfac (overOfUnderOp s)
    exact ⟨underOpOfOver t, underOpOfOverMap u, underOpOfOverMap v,
      (congrArg Quiver.Hom.op huv).trans
        (Category.assoc ((coconeOp F c).ι.app s) r.op (F.op.map (underOpOfOverMap v).right))⟩

end Duality

section Translate

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {H : Type u₂} [Category.{v₂} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

variable (F : C ⥤ H) [F.CommShift ℤ]

omit [HasZeroObject H] [Preadditive H] [∀ n : ℤ, (shiftFunctor H n).Additive]
  [Pretriangulated H] in
/-- For `g : P ⟶ Q⟦1⟧` the composite `P ⟶ P⟦-1⟧⟦1⟧ ⟶ Q⟦1⟧⟦-1⟧⟦1⟧ ⟶ Q⟦1⟧` is `g`. -/
private lemma shiftFunctorCompIsoId_naturality_1_shift {P Q : H} (g : P ⟶ Q⟦(1 : ℤ)⟧) :
    (shiftFunctorCompIsoId H (-1) 1 (neg_add_cancel 1)).inv.app P ≫ ((g⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧') ≫
        ((shiftFunctorCompIsoId H 1 (-1) (add_neg_cancel 1)).hom.app Q)⟦(1 : ℤ)⟧' = g := by
  rw [shift_shiftFunctorCompIsoId_add_neg_cancel_hom_app]
  exact shiftFunctorCompIsoId_naturality_1 g (-1 : ℤ) 1 (neg_add_cancel 1)

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject H] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] in
/-- The composite `P ⟶ F(X) ⟶ F(Y⟦1⟧) ≅ F(Y)⟦1⟧`, expressed by the shift of `Hᵒᵖ` and the
commutation of `F.op` with the shift. -/
private lemma shift_unop_translate {P : H} {X Y : C} (π : P ⟶ F.obj X) (h' : X ⟶ Y⟦(1 : ℤ)⟧) :
    ((opShiftFunctorEquivalence H 1).unitIso.inv.app (Opposite.op P)).unop ≫
        ((((shiftFunctor Hᵒᵖ (1 : ℤ)).map π.op).unop ≫
          ((F.op.commShiftIso (1 : ℤ)).hom.app (Opposite.op X)).unop ≫
            F.map (((opShiftFunctorEquivalence C 1).counitIso.inv.app (Opposite.op Y) ≫
              h'.op⟦(1 : ℤ)⟧').unop))⟦(1 : ℤ)⟧') =
      π ≫ F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app Y := by
  rw [unop_comp, F.map_comp, Functor.map_shift_unop,
    Functor.map_opShiftFunctorEquivalence_counitIso_inv_app_unop]
  simp only [Functor.id_obj, opShiftFunctorEquivalence, Int.reduceNeg, NatIso.op_symm,
    Functor.comp_obj, Functor.op_obj, Iso.trans_inv, Functor.isoWhiskerRight_inv, Iso.symm_inv,
    NatIso.op_inv, NatTrans.comp_app, Functor.whiskerRight_app, Functor.op_map, NatTrans.op_app,
    unop_comp, Quiver.Hom.unop_op, shiftFunctor_op_map (n := (1 : ℤ)) (m := (-1 : ℤ)),
    Category.assoc, NatIso.op_hom, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Iso.unop_hom_inv_id_app_assoc, Functor.map_comp, cancelIso]
  refine Eq.trans ?_ (shiftFunctorCompIsoId_naturality_1_shift
    (π ≫ F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app Y))
  simp [Functor.opId, Functor.opComp]

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The square in `Cᵒᵖ` opposite to a square `r ≫ m = h' ≫ s⟦1⟧`. -/
private lemma op_square_shift {X X' Z Z' : C} {r : Z' ⟶ Z} {m : Z ⟶ X⟦(1 : ℤ)⟧} {s : X' ⟶ X}
    {h' : Z' ⟶ X'⟦(1 : ℤ)⟧} (hsq : r ≫ m = h' ≫ s⟦(1 : ℤ)⟧') :
    ((opShiftFunctorEquivalence C 1).counitIso.inv.app (Opposite.op X) ≫ m.op⟦(1 : ℤ)⟧') ≫
        r.op⟦(1 : ℤ)⟧' =
      s.op ≫ (opShiftFunctorEquivalence C 1).counitIso.inv.app (Opposite.op X') ≫
        h'.op⟦(1 : ℤ)⟧' := by
  have hs : s.op ≫ (opShiftFunctorEquivalence C 1).counitIso.inv.app (Opposite.op X') =
      (opShiftFunctorEquivalence C 1).counitIso.inv.app (Opposite.op X) ≫
        ((s⟦(1 : ℤ)⟧').op)⟦(1 : ℤ)⟧' :=
    opShiftFunctorEquivalence_counitIso_inv_naturality (C := C) (1 : ℤ) s.op
  rw [Category.assoc, ← Functor.map_comp, ← op_comp, hsq, ← Category.assoc, hs, Category.assoc,
    ← Functor.map_comp, op_comp]

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject H] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] in
/-- The relation between the morphism `P ⟶ Q⟦1⟧` induced on values of `LF` and the opposite morphism
`w` of values of the right derived functor of `F.op`. -/
private lemma unitIso_inv_comp_shift_comp {P Q : H} {X Y : C}
    {w : ((shiftFunctor Hᵒᵖ (1 : ℤ)).obj (Opposite.op P)).unop ⟶ Q} {q : Q ⟶ F.obj Y}
    {π : P ⟶ F.obj X} {h' : X ⟶ Y⟦(1 : ℤ)⟧}
    (hw : w ≫ q = (((shiftFunctor Hᵒᵖ (1 : ℤ)).map π.op).unop ≫
      ((F.op.commShiftIso (1 : ℤ)).hom.app (Opposite.op X)).unop) ≫
        F.map (((opShiftFunctorEquivalence C 1).counitIso.inv.app (Opposite.op Y) ≫
          h'.op⟦(1 : ℤ)⟧').unop)) :
    (((opShiftFunctorEquivalence H 1).unitIso.inv.app (Opposite.op P)).unop ≫ w⟦(1 : ℤ)⟧') ≫
        q⟦(1 : ℤ)⟧' = π ≫ F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app Y := by
  rw [← shift_unop_translate F π h', Category.assoc]
  exact congr(_ ≫ $((Functor.map_comp (shiftFunctor H (1 : ℤ)) w q).symm.trans
    congr((shiftFunctor H (1 : ℤ)).map $(hw.trans (Category.assoc _ _ _)))))

end Translate

section LeftDerived

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {H : Type u₂} [Category.{v₂} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

/-- If `LF` is defined at two vertices of a distinguished triangle `T`, then it is defined at the
third. Values at the three vertices form a distinguished triangle, whose morphisms are those induced
by the morphisms of `T`. -/
private theorem exists_isLeftDerivedValueAt_and_triangle_distinguished (F : C ⥤ H)
    [F.CommShift ℤ] [F.IsTriangulated]
    (W : MorphismProperty C) (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation]
    (T : Triangle C) (hT : T ∈ distTriang C) :
    ((∃ c, F.IsLeftDerivedValueAt W T.obj₁ c) → (∃ c, F.IsLeftDerivedValueAt W T.obj₂ c) →
          ∃ c, F.IsLeftDerivedValueAt W T.obj₃ c) ∧
        ((∃ c, F.IsLeftDerivedValueAt W T.obj₂ c) → (∃ c, F.IsLeftDerivedValueAt W T.obj₃ c) →
          ∃ c, F.IsLeftDerivedValueAt W T.obj₁ c) ∧
        ((∃ c, F.IsLeftDerivedValueAt W T.obj₃ c) → (∃ c, F.IsLeftDerivedValueAt W T.obj₁ c) →
          ∃ c, F.IsLeftDerivedValueAt W T.obj₂ c) ∧
        ∀ (cX : Cone (MorphismProperty.Over.forget W ⊤ T.obj₁ ⋙ Over.forget T.obj₁ ⋙ F))
          (_ : F.IsLeftDerivedValueAt W T.obj₁ cX)
          (cY : Cone (MorphismProperty.Over.forget W ⊤ T.obj₂ ⋙ Over.forget T.obj₂ ⋙ F))
          (_ : F.IsLeftDerivedValueAt W T.obj₂ cY)
          (cZ : Cone (MorphismProperty.Over.forget W ⊤ T.obj₃ ⋙ Over.forget T.obj₃ ⋙ F))
          (_ : F.IsLeftDerivedValueAt W T.obj₃ cZ),
          ∃ (u : cX.pt ⟶ cY.pt) (v : cY.pt ⟶ cZ.pt) (w : cZ.pt ⟶ cX.pt⟦(1 : ℤ)⟧),
            Triangle.mk u v w ∈ distTriang H ∧
            (∀ (s : W.Over ⊤ T.obj₁) (t : W.Over ⊤ T.obj₂) (f' : s.left ⟶ t.left),
              s.hom ≫ T.mor₁ = f' ≫ t.hom → u ≫ cY.π.app t = cX.π.app s ≫ F.map f') ∧
            (∀ (t : W.Over ⊤ T.obj₂) (r : W.Over ⊤ T.obj₃) (g' : t.left ⟶ r.left),
              t.hom ≫ T.mor₂ = g' ≫ r.hom → v ≫ cZ.π.app r = cY.π.app t ≫ F.map g') ∧
            ∀ (r : W.Over ⊤ T.obj₃) (s : W.Over ⊤ T.obj₁) (h' : r.left ⟶ s.left⟦(1 : ℤ)⟧),
              r.hom ≫ T.mor₃ = h' ≫ s.hom⟦(1 : ℤ)⟧' →
                w ≫ (cX.π.app s)⟦(1 : ℤ)⟧' =
                  cZ.π.app r ≫ F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app s.left := by
  have hWop := isSaturated_op hW
  have := isCompatibleWithTriangulation_op hW
  have hTop : (triangleOpEquivalence C).functor.obj (Opposite.op T) ∈ distTriang Cᵒᵖ :=
    op_distinguished T hT
  have hR := exists_isRightDerivedValueAt_and_triangle_distinguished F.op W.op hWop _ hTop
  have hiff : ∀ X : C, (∃ c, F.IsLeftDerivedValueAt W X c) ↔
      ∃ c, F.op.IsRightDerivedValueAt W.op (Opposite.op X) c := fun X ↦
    ⟨fun ⟨c, hc⟩ ↦ ⟨coconeOp F c, (isRightDerivedValueAt_op_coconeOp_iff F c).2 hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨coneUnop F c, (isRightDerivedValueAt_op_coconeOp_iff F (coneUnop F c)).1 hc⟩⟩
  refine ⟨fun h₁ h₂ ↦ (hiff _).2 (hR.2.1 ((hiff _).1 h₂) ((hiff _).1 h₁)),
    fun h₂ h₃ ↦ (hiff _).2 (hR.1 ((hiff _).1 h₃) ((hiff _).1 h₂)),
    fun h₃ h₁ ↦ (hiff _).2 (hR.2.2.1 ((hiff _).1 h₁) ((hiff _).1 h₃)), ?_⟩
  intro cX hcX cY hcY cZ hcZ
  obtain ⟨u', v', w', hdist, h1, h2, h3⟩ := hR.2.2.2
    (coconeOp F cZ) ((isRightDerivedValueAt_op_coconeOp_iff F cZ).2 hcZ)
    (coconeOp F cY) ((isRightDerivedValueAt_op_coconeOp_iff F cY).2 hcY)
    (coconeOp F cX) ((isRightDerivedValueAt_op_coconeOp_iff F cX).2 hcX)
  rw [mem_distTriang_op_iff] at hdist
  exact ⟨v'.unop, u'.unop,
    ((opShiftFunctorEquivalence H 1).unitIso.inv.app (Opposite.op cZ.pt)).unop ≫
      w'.unop⟦(1 : ℤ)⟧', hdist,
    fun s t f' hsq ↦ congrArg Quiver.Hom.unop
      (h2 (underOpOfOver t) (underOpOfOver s) f'.op (Quiver.Hom.unop_inj hsq)),
    fun t r g' hsq ↦ congrArg Quiver.Hom.unop
      (h1 (underOpOfOver r) (underOpOfOver t) g'.op (Quiver.Hom.unop_inj hsq)),
    fun r s h' hsq ↦ unitIso_inv_comp_shift_comp F (congrArg Quiver.Hom.unop
      (h3 (underOpOfOver s) (underOpOfOver r) _ (op_square_shift hsq)))⟩

end LeftDerived

end DerivedFunctorValues

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {H : Type u₂} [Category.{v₂} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

/-- Let `F : C ⥤ H` be an exact functor of pretriangulated categories, `W` a saturated
multiplicative system of `C` compatible with the triangulation, and `T` a distinguished triangle of
`C`. If the right derived functor `RF` is defined at two vertices of `T`, then it is defined at the
third. Values at the three vertices form a distinguished triangle of `H`, whose morphisms are
characterized by their compatibility with the coprojections. The same holds for the left derived
functor `LF` and the projections. -/
@[stacks 05SC, sga "4 XVII 1.2.2" "(ii)"]
public theorem exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished
    (F : C ⥤ H) [F.CommShift ℤ] [F.IsTriangulated] (W : MorphismProperty C)
    (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation]
    (T : Triangle C) (hT : T ∈ distTriang C) :
    (((∃ c, F.IsRightDerivedValueAt W T.obj₁ c) → (∃ c, F.IsRightDerivedValueAt W T.obj₂ c) →
          ∃ c, F.IsRightDerivedValueAt W T.obj₃ c) ∧
        ((∃ c, F.IsRightDerivedValueAt W T.obj₂ c) → (∃ c, F.IsRightDerivedValueAt W T.obj₃ c) →
          ∃ c, F.IsRightDerivedValueAt W T.obj₁ c) ∧
        ((∃ c, F.IsRightDerivedValueAt W T.obj₃ c) → (∃ c, F.IsRightDerivedValueAt W T.obj₁ c) →
          ∃ c, F.IsRightDerivedValueAt W T.obj₂ c) ∧
        ∀ (cX : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₁ ⋙ Under.forget T.obj₁ ⋙ F))
          (_ : F.IsRightDerivedValueAt W T.obj₁ cX)
          (cY : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₂ ⋙ Under.forget T.obj₂ ⋙ F))
          (_ : F.IsRightDerivedValueAt W T.obj₂ cY)
          (cZ : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₃ ⋙ Under.forget T.obj₃ ⋙ F))
          (_ : F.IsRightDerivedValueAt W T.obj₃ cZ),
          ∃ (u : cX.pt ⟶ cY.pt) (v : cY.pt ⟶ cZ.pt) (w : cZ.pt ⟶ cX.pt⟦(1 : ℤ)⟧),
            Triangle.mk u v w ∈ distTriang H ∧
            (∀ (s : W.Under ⊤ T.obj₁) (t : W.Under ⊤ T.obj₂) (f' : s.right ⟶ t.right),
              T.mor₁ ≫ t.hom = s.hom ≫ f' → cX.ι.app s ≫ u = F.map f' ≫ cY.ι.app t) ∧
            (∀ (t : W.Under ⊤ T.obj₂) (r : W.Under ⊤ T.obj₃) (g' : t.right ⟶ r.right),
              T.mor₂ ≫ r.hom = t.hom ≫ g' → cY.ι.app t ≫ v = F.map g' ≫ cZ.ι.app r) ∧
            ∀ (r : W.Under ⊤ T.obj₃) (s : W.Under ⊤ T.obj₁) (h' : r.right ⟶ s.right⟦(1 : ℤ)⟧),
              T.mor₃ ≫ s.hom⟦(1 : ℤ)⟧' = r.hom ≫ h' →
                cZ.ι.app r ≫ w =
                  F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app s.right ≫
                    (cX.ι.app s)⟦(1 : ℤ)⟧') ∧
      (((∃ c, F.IsLeftDerivedValueAt W T.obj₁ c) → (∃ c, F.IsLeftDerivedValueAt W T.obj₂ c) →
            ∃ c, F.IsLeftDerivedValueAt W T.obj₃ c) ∧
          ((∃ c, F.IsLeftDerivedValueAt W T.obj₂ c) → (∃ c, F.IsLeftDerivedValueAt W T.obj₃ c) →
            ∃ c, F.IsLeftDerivedValueAt W T.obj₁ c) ∧
          ((∃ c, F.IsLeftDerivedValueAt W T.obj₃ c) → (∃ c, F.IsLeftDerivedValueAt W T.obj₁ c) →
            ∃ c, F.IsLeftDerivedValueAt W T.obj₂ c) ∧
          ∀ (cX : Cone (MorphismProperty.Over.forget W ⊤ T.obj₁ ⋙ Over.forget T.obj₁ ⋙ F))
            (_ : F.IsLeftDerivedValueAt W T.obj₁ cX)
            (cY : Cone (MorphismProperty.Over.forget W ⊤ T.obj₂ ⋙ Over.forget T.obj₂ ⋙ F))
            (_ : F.IsLeftDerivedValueAt W T.obj₂ cY)
            (cZ : Cone (MorphismProperty.Over.forget W ⊤ T.obj₃ ⋙ Over.forget T.obj₃ ⋙ F))
            (_ : F.IsLeftDerivedValueAt W T.obj₃ cZ),
            ∃ (u : cX.pt ⟶ cY.pt) (v : cY.pt ⟶ cZ.pt) (w : cZ.pt ⟶ cX.pt⟦(1 : ℤ)⟧),
              Triangle.mk u v w ∈ distTriang H ∧
              (∀ (s : W.Over ⊤ T.obj₁) (t : W.Over ⊤ T.obj₂) (f' : s.left ⟶ t.left),
                s.hom ≫ T.mor₁ = f' ≫ t.hom → u ≫ cY.π.app t = cX.π.app s ≫ F.map f') ∧
              (∀ (t : W.Over ⊤ T.obj₂) (r : W.Over ⊤ T.obj₃) (g' : t.left ⟶ r.left),
                t.hom ≫ T.mor₂ = g' ≫ r.hom → v ≫ cZ.π.app r = cY.π.app t ≫ F.map g') ∧
              ∀ (r : W.Over ⊤ T.obj₃) (s : W.Over ⊤ T.obj₁) (h' : r.left ⟶ s.left⟦(1 : ℤ)⟧),
                r.hom ≫ T.mor₃ = h' ≫ s.hom⟦(1 : ℤ)⟧' →
                  w ≫ (cX.π.app s)⟦(1 : ℤ)⟧' =
                    cZ.π.app r ≫ F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app s.left) :=
  ⟨DerivedFunctorValues.exists_isRightDerivedValueAt_and_triangle_distinguished F W hW T hT,
    DerivedFunctorValues.exists_isLeftDerivedValueAt_and_triangle_distinguished F W hW T hT⟩

end CategoryTheory.Functor

open Limits MorphismProperty

namespace DerivedFunctorDistTriang

open DerivedFunctorValues

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {H : Type u₂} [Category.{v₂} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

/-- The index `𝟙 X` of the category `W/X`. It is an abbreviation so that its underlying morphism is
visible. -/
private abbrev idOver (W : MorphismProperty C) [W.ContainsIdentities] (X : C) : W.Over ⊤ X :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- A morphism `f : Z ⟶ G X` satisfies `f ≫ G 𝟙 = 𝟙 ≫ f`, for the indices `𝟙 X` and `𝟙 Z`. -/
private lemma comp_idIndex_hom (W : MorphismProperty C) [W.ContainsIdentities] (G : C ⥤ C)
    {X Z : C} (f : Z ⟶ G.obj X) : f ≫ G.map (idIndex W X).hom = (idIndex W Z).hom ≫ f := by
  simp [idIndex, MorphismProperty.Under.mk]

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- A morphism `f : Z ⟶ G X` satisfies `𝟙 ≫ f = f ≫ G 𝟙`, for the indices `𝟙 Z` and `𝟙 X`. -/
private lemma idOver_hom_comp (W : MorphismProperty C) [W.ContainsIdentities] (G : C ⥤ C)
    {X Z : C} (f : Z ⟶ G.obj X) : (idOver W Z).hom ≫ f = f ≫ G.map (idOver W X).hom := by
  simp [idOver, MorphismProperty.Over.mk]

/-- In a morphism of distinguished triangles, if two components are isomorphisms, then so is the
third. -/
private lemma isIso_two_out_of_three (A B : Triangle H) (hA : A ∈ distTriang H)
    (hB : B ∈ distTriang H) {a : A.obj₁ ⟶ B.obj₁} {b : A.obj₂ ⟶ B.obj₂} {c : A.obj₃ ⟶ B.obj₃}
    (h₁ : A.mor₁ ≫ b = a ≫ B.mor₁) (h₂ : A.mor₂ ≫ c = b ≫ B.mor₂)
    (h₃ : A.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ B.mor₃) :
    (IsIso a → IsIso b → IsIso c) ∧ (IsIso b → IsIso c → IsIso a) ∧
      (IsIso c → IsIso a → IsIso b) :=
  let φ : A ⟶ B := ⟨a, b, c, h₁, h₂, h₃⟩
  ⟨fun ha hb ↦ isIso₃_of_isIso₁₂ φ hA hB ha hb, fun hb hc ↦ isIso₁_of_isIso₂₃ φ hA hB hb hc,
    fun hc ha ↦ isIso₂_of_isIso₁₃ φ hA hB ha hc⟩

/-- Let `RF` have values at the vertices of a distinguished triangle. If two of the canonical
morphisms `F(-) ⟶ RF(-)` are isomorphisms, then so is the third. -/
private lemma isIso_ι_idIndex (F : C ⥤ H) [F.CommShift ℤ] [F.IsTriangulated]
    (W : MorphismProperty C) [W.ContainsIdentities] (hW : W.IsSaturated)
    [W.IsCompatibleWithTriangulation] (T : Triangle C) (hT : T ∈ distTriang C)
    (cX : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₁ ⋙ Under.forget T.obj₁ ⋙ F))
    (hcX : F.IsRightDerivedValueAt W T.obj₁ cX)
    (cY : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₂ ⋙ Under.forget T.obj₂ ⋙ F))
    (hcY : F.IsRightDerivedValueAt W T.obj₂ cY)
    (cZ : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₃ ⋙ Under.forget T.obj₃ ⋙ F))
    (hcZ : F.IsRightDerivedValueAt W T.obj₃ cZ) :
    (IsIso (cX.ι.app (idIndex W T.obj₁)) → IsIso (cY.ι.app (idIndex W T.obj₂)) →
        IsIso (cZ.ι.app (idIndex W T.obj₃))) ∧
      (IsIso (cY.ι.app (idIndex W T.obj₂)) → IsIso (cZ.ι.app (idIndex W T.obj₃)) →
        IsIso (cX.ι.app (idIndex W T.obj₁))) ∧
      (IsIso (cZ.ι.app (idIndex W T.obj₃)) → IsIso (cX.ι.app (idIndex W T.obj₁)) →
        IsIso (cY.ι.app (idIndex W T.obj₂))) := by
  obtain ⟨-, -, -, hval⟩ :=
    (F.exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished
      W hW T hT).1
  obtain ⟨u, v, w, hdist, hu, hv, hw⟩ := hval cX hcX cY hcY cZ hcZ
  exact isIso_two_out_of_three (F.mapTriangle.obj T) (Triangle.mk u v w)
    (F.map_distinguished T hT) hdist
    (hu (idIndex W T.obj₁) (idIndex W T.obj₂) T.mor₁ (comp_idIndex_hom W (𝟭 C) T.mor₁)).symm
    (hv (idIndex W T.obj₂) (idIndex W T.obj₃) T.mor₂ (comp_idIndex_hom W (𝟭 C) T.mor₂)).symm
    (by
      have h := hw (idIndex W T.obj₃) (idIndex W T.obj₁) T.mor₃
        (comp_idIndex_hom W (shiftFunctor C 1) T.mor₃)
      rw [← Category.assoc] at h
      exact h.symm)

/-- Let `LF` have values at the vertices of a distinguished triangle. If two of the canonical
morphisms `LF(-) ⟶ F(-)` are isomorphisms, then so is the third. -/
private lemma isIso_π_idOver (F : C ⥤ H) [F.CommShift ℤ] [F.IsTriangulated]
    (W : MorphismProperty C) [W.ContainsIdentities] (hW : W.IsSaturated)
    [W.IsCompatibleWithTriangulation] (T : Triangle C) (hT : T ∈ distTriang C)
    (cX : Cone (MorphismProperty.Over.forget W ⊤ T.obj₁ ⋙ Over.forget T.obj₁ ⋙ F))
    (hcX : F.IsLeftDerivedValueAt W T.obj₁ cX)
    (cY : Cone (MorphismProperty.Over.forget W ⊤ T.obj₂ ⋙ Over.forget T.obj₂ ⋙ F))
    (hcY : F.IsLeftDerivedValueAt W T.obj₂ cY)
    (cZ : Cone (MorphismProperty.Over.forget W ⊤ T.obj₃ ⋙ Over.forget T.obj₃ ⋙ F))
    (hcZ : F.IsLeftDerivedValueAt W T.obj₃ cZ) :
    (IsIso (cX.π.app (idOver W T.obj₁)) → IsIso (cY.π.app (idOver W T.obj₂)) →
        IsIso (cZ.π.app (idOver W T.obj₃))) ∧
      (IsIso (cY.π.app (idOver W T.obj₂)) → IsIso (cZ.π.app (idOver W T.obj₃)) →
        IsIso (cX.π.app (idOver W T.obj₁))) ∧
      (IsIso (cZ.π.app (idOver W T.obj₃)) → IsIso (cX.π.app (idOver W T.obj₁)) →
        IsIso (cY.π.app (idOver W T.obj₂))) := by
  obtain ⟨-, -, -, hval⟩ :=
    (F.exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished
      W hW T hT).2
  obtain ⟨u, v, w, hdist, hu, hv, hw⟩ := hval cX hcX cY hcY cZ hcZ
  exact isIso_two_out_of_three (Triangle.mk u v w) (F.mapTriangle.obj T) hdist
    (F.map_distinguished T hT)
    (hu (idOver W T.obj₁) (idOver W T.obj₂) T.mor₁ (idOver_hom_comp W (𝟭 C) T.mor₁))
    (hv (idOver W T.obj₂) (idOver W T.obj₃) T.mor₂ (idOver_hom_comp W (𝟭 C) T.mor₂))
    (hw (idOver W T.obj₃) (idOver W T.obj₁) T.mor₃
      (idOver_hom_comp W (shiftFunctor C 1) T.mor₃))

/-- Two properties `d` and `i` of the elements of three types: if existence of an element with `d`
follows for each type from the other two, and for elements with `d` the property `i` follows for
each from the other two, then existence of an element with `d` and `i` follows for each type from
the other two. -/
private lemma exists_and_of_two_of_three {A B Z : Sort*} (dA iA : A → Prop) (dB iB : B → Prop)
    (dZ iZ : Z → Prop) (hZ : (∃ a, dA a) → (∃ b, dB b) → ∃ z, dZ z)
    (hX : (∃ b, dB b) → (∃ z, dZ z) → ∃ a, dA a) (hY : (∃ z, dZ z) → (∃ a, dA a) → ∃ b, dB b)
    (h : ∀ a, dA a → ∀ b, dB b → ∀ z, dZ z →
      (iA a → iB b → iZ z) ∧ (iB b → iZ z → iA a) ∧ (iZ z → iA a → iB b)) :
    ((∃ a, dA a ∧ iA a) → (∃ b, dB b ∧ iB b) → ∃ z, dZ z ∧ iZ z) ∧
      ((∃ b, dB b ∧ iB b) → (∃ z, dZ z ∧ iZ z) → ∃ a, dA a ∧ iA a) ∧
      ((∃ z, dZ z ∧ iZ z) → (∃ a, dA a ∧ iA a) → ∃ b, dB b ∧ iB b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha, iA⟩ ⟨b, hb, iB⟩
    obtain ⟨z, hz⟩ := hZ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨z, hz, (h a ha b hb z hz).1 iA iB⟩
  · rintro ⟨b, hb, iB⟩ ⟨z, hz, iZ⟩
    obtain ⟨a, ha⟩ := hX ⟨b, hb⟩ ⟨z, hz⟩
    exact ⟨a, ha, (h a ha b hb z hz).2.1 iB iZ⟩
  · rintro ⟨z, hz, iZ⟩ ⟨a, ha, iA⟩
    obtain ⟨b, hb⟩ := hY ⟨z, hz⟩ ⟨a, ha⟩
    exact ⟨b, hb, (h a ha b hb z hz).2.2 iZ iA⟩

/-- If two vertices of a distinguished triangle compute `RF`, then so does the third. -/
private theorem computesRightDerived_of_distTriang (F : C ⥤ H)
    [F.CommShift ℤ] [F.IsTriangulated] (W : MorphismProperty C) [W.ContainsIdentities]
    (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation]
    (T : Triangle C) (hT : T ∈ distTriang C) :
    (F.ComputesRightDerived W T.obj₁ → F.ComputesRightDerived W T.obj₂ →
        F.ComputesRightDerived W T.obj₃) ∧
      (F.ComputesRightDerived W T.obj₂ → F.ComputesRightDerived W T.obj₃ →
        F.ComputesRightDerived W T.obj₁) ∧
      (F.ComputesRightDerived W T.obj₃ → F.ComputesRightDerived W T.obj₁ →
        F.ComputesRightDerived W T.obj₂) := by
  obtain ⟨hZ, hX, hY, -⟩ :=
    (F.exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished
      W hW T hT).1
  exact exists_and_of_two_of_three _ _ _ _ _ _ hZ hX hY (isIso_ι_idIndex F W hW T hT)

/-- If two vertices of a distinguished triangle compute `LF`, then so does the third. -/
private theorem computesLeftDerived_of_distTriang (F : C ⥤ H)
    [F.CommShift ℤ] [F.IsTriangulated] (W : MorphismProperty C) [W.ContainsIdentities]
    (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation]
    (T : Triangle C) (hT : T ∈ distTriang C) :
    (F.ComputesLeftDerived W T.obj₁ → F.ComputesLeftDerived W T.obj₂ →
        F.ComputesLeftDerived W T.obj₃) ∧
      (F.ComputesLeftDerived W T.obj₂ → F.ComputesLeftDerived W T.obj₃ →
        F.ComputesLeftDerived W T.obj₁) ∧
      (F.ComputesLeftDerived W T.obj₃ → F.ComputesLeftDerived W T.obj₁ →
        F.ComputesLeftDerived W T.obj₂) := by
  obtain ⟨hZ, hX, hY, -⟩ :=
    (F.exists_isRightDerivedValueAt_and_isLeftDerivedValueAt_and_triangle_distinguished
      W hW T hT).2
  exact exists_and_of_two_of_three _ _ _ _ _ _ hZ hX hY (isIso_π_idOver F W hW T hT)

end DerivedFunctorDistTriang

namespace CategoryTheory.Functor

open DerivedFunctorDistTriang

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {H : Type u₂} [Category.{v₂} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

/-- Let `F : C ⥤ H` be an exact functor of pretriangulated categories and `W` a saturated
multiplicative system of `C` compatible with the triangulation. If two vertices of a distinguished
triangle of `C` compute the right derived functor `RF`, then so does the third. The same holds for
the left derived functor `LF`. -/
@[stacks 05SZ]
public theorem computesRightDerived_and_computesLeftDerived_of_distTriang (F : C ⥤ H)
    [F.CommShift ℤ] [F.IsTriangulated] (W : MorphismProperty C) [W.ContainsIdentities]
    (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation]
    (T : Triangle C) (hT : T ∈ distTriang C) :
    (F.ComputesRightDerived W T.obj₁ → F.ComputesRightDerived W T.obj₂ →
        F.ComputesRightDerived W T.obj₃) ∧
      (F.ComputesRightDerived W T.obj₂ → F.ComputesRightDerived W T.obj₃ →
        F.ComputesRightDerived W T.obj₁) ∧
      (F.ComputesRightDerived W T.obj₃ → F.ComputesRightDerived W T.obj₁ →
        F.ComputesRightDerived W T.obj₂) ∧
      (F.ComputesLeftDerived W T.obj₁ → F.ComputesLeftDerived W T.obj₂ →
        F.ComputesLeftDerived W T.obj₃) ∧
      (F.ComputesLeftDerived W T.obj₂ → F.ComputesLeftDerived W T.obj₃ →
        F.ComputesLeftDerived W T.obj₁) ∧
      (F.ComputesLeftDerived W T.obj₃ → F.ComputesLeftDerived W T.obj₁ →
        F.ComputesLeftDerived W T.obj₂) := by
  obtain ⟨r₁, r₂, r₃⟩ := computesRightDerived_of_distTriang F W hW T hT
  obtain ⟨l₁, l₂, l₃⟩ := computesLeftDerived_of_distTriang F W hW T hT
  exact ⟨r₁, r₂, r₃, l₁, l₂, l₃⟩

end CategoryTheory.Functor

end
