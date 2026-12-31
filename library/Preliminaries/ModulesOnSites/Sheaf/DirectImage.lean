/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The right adjoint of restriction along a functor of sites

Let `f : C ⥤ D` be a functor and `R` a presheaf of rings on `D`. Mathlib's
`PresheafOfModules.pushforward₀ f R` restricts presheaves of `R`-modules along `f`.

## Main definitions

* `PresheafOfModules.directImage`: its right adjoint, the pointwise right Kan extension along
  `f.op`.
* `PresheafOfModules.pushforward₀DirectImageAdjunction`: the adjunction.
* `SheafOfModules.directImage`: the functor on sheaves of modules, for a continuous and cocontinuous
  `f`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe r w vC vC₀ vC₁ vC₂ vD uC uC₂ uD

namespace PresheafOfModules

section RestrictScalarsId

variable {C : Type uC} [Category.{vC} C]

variable (R : Cᵒᵖ ⥤ RingCat.{r}) in
/-- Restriction of scalars along the identity morphism of a presheaf of rings is the identity
functor on presheaves of modules. -/
def restrictScalarsId :
    restrictScalars.{w} (𝟙 R) ≅ 𝟭 (PresheafOfModules.{w} R) :=
  NatIso.ofComponents
    (fun M ↦ isoMk (fun X ↦ ModuleCat.restrictScalarsId'App _ (by simp) (M.obj X))
      (fun {_ _} _ ↦ by ext x; rfl))
    (fun _ ↦ by ext X x; rfl)

variable {R : Cᵒᵖ ⥤ RingCat.{r}}

/-- The component of `PresheafOfModules.restrictScalarsId` at a section is the identity. -/
@[simp]
lemma restrictScalarsId_hom_app_apply (M : PresheafOfModules.{w} R) (X : Cᵒᵖ)
    (x : ((restrictScalars.{w} (𝟙 R)).obj M).obj X) :
    Hom.app ((restrictScalarsId.{r, w} R).hom.app M) X x = x :=
  rfl

/-- The component of the inverse of `PresheafOfModules.restrictScalarsId` at a section is the
identity. -/
@[simp]
lemma restrictScalarsId_inv_app_apply (M : PresheafOfModules.{w} R) (X : Cᵒᵖ) (x : M.obj X) :
    Hom.app ((restrictScalarsId.{r, w} R).inv.app M) X x = x :=
  rfl

/-- On abelian presheaves, `restrictScalarsId` is the identity. -/
@[simp]
lemma toPresheaf_map_restrictScalarsId_hom_app (M : PresheafOfModules.{w} R) :
    (toPresheaf.{w} R).map ((restrictScalarsId.{r, w} R).hom.app M) = 𝟙 _ :=
  rfl

/-- The inverse half of `PresheafOfModules.toPresheaf_map_restrictScalarsId_hom_app`. -/
@[simp]
lemma toPresheaf_map_restrictScalarsId_inv_app (M : PresheafOfModules.{w} R) :
    (toPresheaf.{w} R).map ((restrictScalarsId.{r, w} R).inv.app M) = 𝟙 _ :=
  rfl

/-- Restriction of scalars along an identity is invisible on underlying presheaves of abelian
groups. -/
@[simp]
lemma toPresheaf_map_restrictScalars_id_map {M N : PresheafOfModules.{w} R} (f : M ⟶ N) :
    (toPresheaf.{w} R).map ((restrictScalars.{w} (𝟙 R)).map f) = (toPresheaf.{w} R).map f :=
  rfl

end RestrictScalarsId

section

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (f : C ⥤ D) (R : Dᵒᵖ ⥤ RingCat.{r}) (N : PresheafOfModules.{max uC vD w} (f.op ⋙ R))

/-- The families of sections, indexed by the objects of `StructuredArrow x f.op`, that are
compatible with the morphisms of that category. -/
def directImageSections (x : Dᵒᵖ) :
    AddSubgroup (∀ j : StructuredArrow x f.op, N.obj j.right) where
  carrier s := ∀ ⦃j k : StructuredArrow x f.op⦄ (g : j ⟶ k), N.map g.right (s j) = s k
  zero_mem' := by intro j k g; exact (N.map g.right).hom.map_zero
  add_mem' hs ht _ _ g :=
    ((N.map g.right).hom.map_add _ _).trans (congrArg₂ (· + ·) (hs g) (ht g))
  neg_mem' hs _ _ g := ((N.map g.right).hom.map_neg _).trans (congrArg Neg.neg (hs g))

/-- A compatible family of sections of `N` over `StructuredArrow x f.op` can be multiplied by a
section of `R` over `x`, the scalar being transported to the index by the structural morphism. -/
instance directImageSectionsModule (x : Dᵒᵖ) :
    Module (R.obj x) (directImageSections f R N x) where
  smul a s := ⟨fun j ↦ R.map j.hom a • (show N.obj j.right from s.val j), by
    intro j k g
    change N.map g.right (R.map j.hom a • (show N.obj j.right from s.val j)) = _
    rw [N.map_smul]
    have hr : R.map (f.op.map g.right) (R.map j.hom a) = R.map k.hom a := by
      rw [← ConcreteCategory.comp_apply, ← R.map_comp, StructuredArrow.w g]
    change R.map (f.op.map g.right) (R.map j.hom a) • N.map g.right (s.val j) = _
    rw [hr]
    exact congrArg (fun z ↦ R.map k.hom a • z) (s.property g)⟩
  one_smul s := Subtype.ext (funext fun j ↦
    (congrArg (· • s.val j) (R.map j.hom).hom.map_one).trans (one_smul _ _))
  mul_smul a b s := Subtype.ext (funext fun j ↦
    (congrArg (· • s.val j) ((R.map j.hom).hom.map_mul a b)).trans (mul_smul _ _ _))
  smul_zero a := Subtype.ext (funext fun j ↦ smul_zero ((R.map j.hom).hom a))
  smul_add a s t := Subtype.ext (funext fun j ↦ smul_add ((R.map j.hom).hom a) (s.val j) (t.val j))
  add_smul a b s := Subtype.ext (funext fun j ↦
    (congrArg (· • s.val j) ((R.map j.hom).hom.map_add a b)).trans (add_smul _ _ _))
  zero_smul s := Subtype.ext (funext fun j ↦
    (congrArg (· • s.val j) (R.map j.hom).hom.map_zero).trans (zero_smul _ _))

/-- The direct image along `f` of a presheaf of modules, on objects: its sections over `x` are
the compatible families of sections indexed by `StructuredArrow x f.op`. -/
def directImageObj : PresheafOfModules.{max uC vD w} R where
  obj x := ModuleCat.of (R.obj x) (directImageSections f R N x)
  map {x y} a := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (R.map a).hom).obj
      (ModuleCat.of (R.obj y) (directImageSections f R N y)))
    { toFun := fun s ↦ ⟨fun j ↦ s.val ((StructuredArrow.map a).obj j),
        fun {_ _} g ↦ s.property ((StructuredArrow.map a).map g)⟩
      map_add' := by intros; rfl
      map_smul' := by
        intro a' s
        apply Subtype.ext
        funext j
        change R.map (a ≫ j.hom) a' • _ = R.map j.hom (R.map a a') • _
        rw [R.map_comp]
        rfl }
  map_id x := by
    ext s
    apply Subtype.ext
    funext j
    change s.val ((StructuredArrow.map (𝟙 x)).obj j) = s.val j
    rcases j with ⟨⟨⟨⟩⟩, j, b⟩
    change s.val (StructuredArrow.mk (𝟙 x ≫ b)) = s.val (StructuredArrow.mk b)
    rw [Category.id_comp]
  map_comp a b := by
    ext s
    apply Subtype.ext
    funext j
    change s.val ((StructuredArrow.map (a ≫ b)).obj j) =
      s.val ((StructuredArrow.map a).obj ((StructuredArrow.map b).obj j))
    rcases j with ⟨⟨⟨⟩⟩, j, c⟩
    change s.val (StructuredArrow.mk ((a ≫ b) ≫ c)) = s.val (StructuredArrow.mk (a ≫ b ≫ c))
    rw [Category.assoc]

/-- The counit of the direct image, as a morphism of presheaves of abelian groups: a compatible
family indexed by `StructuredArrow (f.op.obj x) f.op` has a value at the identity index. -/
def directImageCounit : f.op ⋙ (directImageObj f R N).presheaf ⟶ N.presheaf where
  app x := AddCommGrpCat.ofHom
    { toFun := fun s ↦ s.val (StructuredArrow.mk (𝟙 (f.op.obj x)))
      map_zero' := rfl
      map_add' := by intros; rfl }
  naturality {x y} a := by
    ext s
    change s.val ((StructuredArrow.map (f.op.map a)).obj
      (StructuredArrow.mk (𝟙 (f.op.obj y)))) =
      N.map a (s.val (StructuredArrow.mk (𝟙 (f.op.obj x))))
    have h := s.property (StructuredArrow.homMk a :
      StructuredArrow.mk (𝟙 (f.op.obj x)) ⟶ StructuredArrow.mk (f.op.map a))
    change N.map a (s.val (StructuredArrow.mk (𝟙 (f.op.obj x)))) =
      s.val (StructuredArrow.mk (f.op.map a)) at h
    change s.val (StructuredArrow.mk (f.op.map a ≫ 𝟙 _)) = _
    rw [Category.comp_id]
    exact h.symm

/-- The counit of the direct image evaluates a compatible family, transported along the
structure arrow of an index `j`, at the identity index; the result is the value of the family
at `j`. -/
lemma directImageCounit_apply (x : Dᵒᵖ) (j : StructuredArrow x f.op)
    (s : directImageSections f R N x) :
    (directImageCounit.{r, w} f R N).app j.right ((directImageObj f R N).map j.hom s) =
      s.val j := by
  change s.val ((StructuredArrow.map j.hom).obj
    (StructuredArrow.mk (𝟙 (f.op.obj j.right)))) = _
  rcases j with ⟨⟨⟨⟩⟩, j, b⟩
  change s.val (StructuredArrow.mk (b ≫ 𝟙 _)) = s.val (StructuredArrow.mk b)
  rw [Category.comp_id]

/-- The direct image of a presheaf of modules is the pointwise right Kan extension of its
underlying presheaf of abelian groups along `f.op`. -/
def isPointwiseRightKanExtensionDirectImageCounit :
    (Functor.RightExtension.mk _
      (directImageCounit.{r, w} f R N)).IsPointwiseRightKanExtension := by
  intro x
  refine {
    lift := fun c ↦ AddCommGrpCat.ofHom
      { toFun := fun s ↦ ⟨fun j ↦ c.π.app j s, fun {_ _} g ↦ ?_⟩
        map_zero' := ?_
        map_add' := ?_ }
    fac := ?_
    uniq := ?_ }
  · exact congrFun (congrArg (fun k ↦ (k.hom : _ → _)) (c.w g)) s
  · apply Subtype.ext; funext j; exact map_zero _
  · intro s t; apply Subtype.ext; funext j; exact map_add _ _ _
  · intro c j
    ext s
    rcases j with ⟨⟨⟨⟩⟩, j, b⟩
    change c.π.app (StructuredArrow.mk (b ≫ 𝟙 _)) s = c.π.app (StructuredArrow.mk b) s
    rw [Category.comp_id]
  · intro c a ha
    ext s
    apply Subtype.ext
    funext j
    exact (directImageCounit_apply.{r, w} f R N x j _).symm.trans
      (ConcreteCategory.congr_hom (ha j) s)

end

section Adjunction

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (f : C ⥤ D) (R : Dᵒᵖ ⥤ RingCat.{r})

/-- The direct image along `f` of a morphism of presheaves of modules. -/
def directImageMap {N N' : PresheafOfModules.{max uC vD w} (f.op ⋙ R)} (g : N ⟶ N') :
    directImageObj f R N ⟶ directImageObj f R N' where
  app x := ModuleCat.ofHom
    { toFun := fun s ↦ ⟨fun j ↦ g.app j.right (s.val j), by
        intro j k a
        dsimp
        change N'.map a.right (g.app j.right (s.val j)) = _
        rw [← PresheafOfModules.naturality_apply]
        exact congrArg (fun z ↦ g.app k.right z) (s.property a)⟩
      map_add' := by intros; apply Subtype.ext; funext j; exact map_add _ _ _
      map_smul' := by
        intro a s
        apply Subtype.ext
        funext j
        change g.app j.right (R.map j.hom a • (show N.obj j.right from s.val j)) =
          R.map j.hom a • (g.app j.right (s.val j))
        exact (g.app j.right).hom.map_smul _ _ }
  naturality := by intros; rfl

/-- The direct image functor on presheaves of modules along a functor `f : C ⥤ D`: it is right
adjoint to the inverse image `PresheafOfModules.pushforward₀ f R`. -/
def directImage : PresheafOfModules.{max uC vD w} (f.op ⋙ R) ⥤
    PresheafOfModules.{max uC vD w} R where
  obj := directImageObj f R
  map := directImageMap f R
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- The unit of the adjunction between the inverse and direct images of presheaves of modules:
a section over `x` gives the compatible family of its restrictions. -/
def directImageUnit : 𝟭 (PresheafOfModules.{max uC vD w} R) ⟶
    pushforward₀ f R ⋙ directImage.{r, w} f R where
  app M :=
    { app x := ModuleCat.ofHom
        { toFun := fun t ↦ ⟨fun j ↦ M.map j.hom t, by
            intro j k g
            change M.map (f.op.map g.right) (M.map j.hom t) = M.map k.hom t
            rw [← M.map_comp_apply, StructuredArrow.w g]⟩
          map_add' := by intro t t'; apply Subtype.ext; funext j; exact map_add _ _ _
          map_smul' := by
            intro a t; apply Subtype.ext; funext j
            exact M.map_smul j.hom a t }
      naturality := by
        intro x y a
        ext t
        apply Subtype.ext
        funext j
        exact (M.map_comp_apply a j.hom t).symm }
  naturality := by
    intro M M' g
    ext x t
    apply Subtype.ext
    funext j
    exact (PresheafOfModules.naturality_apply g j.hom t).symm

/-- The counit of the adjunction for presheaves of modules. -/
def directImageModuleCounit :
    directImage.{r, w} f R ⋙ pushforward₀ f R ⟶
      𝟭 (PresheafOfModules.{max uC vD w} (f.op ⋙ R)) where
  app N := PresheafOfModules.homMk (directImageCounit.{r, w} f R N) (by
    intro x a s
    exact congrArg (fun t : R.obj (f.op.obj x) ↦ t • s.val (StructuredArrow.mk (𝟙 _)))
      (ConcreteCategory.congr_hom (R.map_id (f.op.obj x)) a))
  naturality := by intros; rfl

/-- The inverse image of presheaves of modules is left adjoint to the direct image. -/
def pushforward₀DirectImageAdjunction :
    pushforward₀.{max uC vD w} f R ⊣ directImage.{r, w} f R where
  unit := directImageUnit.{r, w} f R
  counit := directImageModuleCounit.{r, w} f R
  left_triangle_components M := by
    ext x t
    exact ConcreteCategory.congr_hom (M.map_id (f.op.obj x)) t
  right_triangle_components N := by
    ext x s
    apply Subtype.ext
    funext j
    exact directImageCounit_apply.{r, w} f R N x j s

/-- The inverse image `PresheafOfModules.pushforward` for the identity morphism of
`f.op ⋙ R` agrees with `PresheafOfModules.pushforward₀`. -/
def pushforwardIdIsoPushforward₀ :
    pushforward.{max uC vD w} (F := f) (𝟙 (f.op ⋙ R)) ≅ pushforward₀.{max uC vD w} f R :=
  Functor.isoWhiskerLeft (pushforward₀.{max uC vD w} f R)
      (restrictScalarsId.{r, max uC vD w} (f.op ⋙ R)) ≪≫
    (pushforward₀.{max uC vD w} f R).rightUnitor

/-- The inverse image of presheaves of modules, in the form
`PresheafOfModules.pushforward (𝟙 _)` in which it appears on sheaves of modules, is left adjoint
to the direct image. -/
def pushforwardDirectImageAdjunction :
    pushforward.{max uC vD w} (F := f) (𝟙 (f.op ⋙ R)) ⊣ directImage.{r, w} f R :=
  Adjunction.ofNatIsoLeft (pushforward₀DirectImageAdjunction.{r, w} f R)
    (pushforwardIdIsoPushforward₀.{r, w} f R).symm

end Adjunction

section RanComparison

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (f : C ⥤ D) (R : Dᵒᵖ ⥤ RingCat.{r})
  (N : PresheafOfModules.{max uC vD w} (f.op ⋙ R))

/-- The underlying presheaf of abelian groups of the direct image of a presheaf of modules is
a right Kan extension along `f.op`, by
`PresheafOfModules.isPointwiseRightKanExtensionDirectImageCounit`. -/
instance isRightKanExtension_directImageCounit :
    (((directImage.{r, w} f R).obj N).presheaf).IsRightKanExtension
      (directImageCounit.{r, w} f R N) :=
  (isPointwiseRightKanExtensionDirectImageCounit.{r, w} f R N).isRightKanExtension

end RanComparison

end PresheafOfModules

namespace SheafOfModules

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [f.IsContinuous J K] [f.IsCocontinuous J K] (O : Sheaf K RingCat.{r})

/-- The direct image functor on sheaves of modules along a functor of sites which is both continuous
and cocontinuous: the underlying presheaf of modules is the direct image of presheaves of modules,
which is a sheaf because it is a pointwise right Kan extension along `f.op` of a sheaf and `f` is
cocontinuous. -/
def directImage :
    SheafOfModules.{max uC vD w} ((f.sheafPushforwardContinuous RingCat.{r} J K).obj O) ⥤
      SheafOfModules.{max uC vD w} O where
  obj N :=
    { val := PresheafOfModules.directImageObj f O.obj N.val
      isSheaf := by
        rw [Presheaf.isSheaf_iff_multifork]
        intro X S
        exact ⟨RanIsSheafOfIsCocontinuous.isLimitMultifork N.isSheaf
          (PresheafOfModules.isPointwiseRightKanExtensionDirectImageCounit.{r, w}
            f O.obj N.val) S⟩ }
  map g := ⟨PresheafOfModules.directImageMap f O.obj g.val⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- The inverse image of sheaves of modules is left adjoint to the direct image. -/
@[sga "4 Vbis 2.4.0" "partial"]
def pushforwardDirectImageAdjunction :
    pushforward.{max uC vD w} (𝟙 ((f.sheafPushforwardContinuous RingCat.{r} J K).obj O)) ⊣
      directImage.{r, w} f J K O :=
  Adjunction.restrictFullyFaithful
    (PresheafOfModules.pushforwardDirectImageAdjunction.{r, w} f O.obj)
    (fullyFaithfulForget _) (fullyFaithfulForget _)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

/-- The inverse image of sheaves of modules is a left adjoint. -/
instance :
    (pushforward.{max uC vD w}
      (𝟙 ((f.sheafPushforwardContinuous RingCat.{r} J K).obj O))).IsLeftAdjoint :=
  (pushforwardDirectImageAdjunction.{r, w} f J K O).isLeftAdjoint

end SheafOfModules

end
