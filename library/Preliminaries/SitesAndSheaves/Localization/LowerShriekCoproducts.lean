/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/LowerShriekCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Extension from a localized site by coproducts

Let `(C, J)` be a site, `U` an object of `C` and `G` a presheaf of sets on `C/U`. The coproduct
presheaf of `G` is the presheaf `V ↦ ∐_{φ : V ⟶ U} G(φ)` on `C`.

## Main definitions

* `CategoryTheory.OverShriek.presheaf`, `CategoryTheory.OverShriek.presheafFunctor`: the coproduct
  presheaf.
* `CategoryTheory.OverShriek.presheafAdjunction`: it is left adjoint to restriction to `C/U`.
* `CategoryTheory.OverShriek.sheafifyNatIso`: `j_!(G^#)` is the sheaf associated to the coproduct
  presheaf.

## References

* [Stacks Project, Tag 03CD](https://stacks.math.columbia.edu/tag/03CD)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U : C} (G : (Over U)ᵒᵖ ⥤ Type v)

/-- The restriction maps of `G` are compatible with composition. -/
lemma map_op_comp {A B D : Over U} (a : A ⟶ B) (b : B ⟶ D) (s : G.obj (op D)) :
    G.map a.op (G.map b.op s) = G.map (a ≫ b).op s := by
  rw [op_comp, G.map_comp_apply]

/-- Restrictions of a section of `G` along two morphisms of `C/U` with the same underlying morphism
of `C` give the same section of the coproduct presheaf. -/
lemma sigmaMk_eq {V W : C} {φ : W ⟶ U} (s : G.obj (op (Over.mk φ))) {ψ ψ' : V ⟶ U}
    (e : Over.mk ψ ⟶ Over.mk φ) (e' : Over.mk ψ' ⟶ Over.mk φ) (h : e.left = e'.left) :
    (⟨ψ, G.map e.op s⟩ : Σ χ : V ⟶ U, G.obj (op (Over.mk χ))) = ⟨ψ', G.map e'.op s⟩ := by
  have h1 := Over.w e
  have h2 := Over.w e'
  simp only [Over.mk_hom, Over.mk_left] at h1 h2
  have hψ : ψ = ψ' := by rw [← h1, ← h2, h]
  subst hψ
  rw [Over.OverMorphism.ext h]

/-- The restriction of a section of `G` along a morphism over the identity of `V` gives the same
section of the coproduct presheaf. -/
lemma sigmaMk_eq_self {V : C} {φ : V ⟶ U} (s : G.obj (op (Over.mk φ))) {ψ : V ⟶ U}
    (e : Over.mk ψ ⟶ Over.mk φ) (h : e.left = 𝟙 V) :
    (⟨ψ, G.map e.op s⟩ : Σ χ : V ⟶ U, G.obj (op (Over.mk χ))) = ⟨φ, s⟩ := by
  have := sigmaMk_eq G s e (𝟙 (Over.mk φ)) (by simpa using h)
  simpa using this

/-- The restriction of a section of `G` along a composite, as a section of the coproduct presheaf.
-/
lemma sigmaMk_eq_comp {V W X : C} {φ : X ⟶ U} (s : G.obj (op (Over.mk φ)))
    {ψ ψ' : V ⟶ U} {χ : W ⟶ U}
    (e : Over.mk ψ ⟶ Over.mk φ) (e₁ : Over.mk χ ⟶ Over.mk φ) (e₂ : Over.mk ψ' ⟶ Over.mk χ)
    (h : e.left = e₂.left ≫ e₁.left) :
    (⟨ψ, G.map e.op s⟩ : Σ ξ : V ⟶ U, G.obj (op (Over.mk ξ)))
      = ⟨ψ', G.map e₂.op (G.map e₁.op s)⟩ := by
  rw [map_op_comp]
  exact sigmaMk_eq G s e (e₂ ≫ e₁) (by simpa using h)

/-- The presheaf `V ↦ ∐_{φ : V ⟶ U} G(φ)` on `C` of a presheaf `G` on `C/U`. -/
def presheaf : Cᵒᵖ ⥤ Type v where
  obj V := Σ φ : V.unop ⟶ U, G.obj (op (Over.mk φ))
  map {X Y} f := ↾fun p ↦
    ⟨f.unop ≫ p.1, G.map (Over.homMk f.unop rfl : Over.mk (f.unop ≫ p.1) ⟶ Over.mk p.1).op p.2⟩
  map_id X := by
    ext p : 3
    obtain ⟨φ, s⟩ := p
    exact sigmaMk_eq_self G s _ (by simp)
  map_comp {X Y Z} f g := by
    ext p : 3
    obtain ⟨φ, s⟩ := p
    exact sigmaMk_eq_comp G s _ _ _ (by simp)

/-- The restriction along `f` of a section in the summand of `φ` is in the summand of `f ≫ φ`. -/
@[simp]
lemma presheaf_map_apply_fst {X Y : Cᵒᵖ} (f : X ⟶ Y) (p : (presheaf G).obj X) :
    ((presheaf G).map f p).1 = f.unop ≫ p.1 :=
  rfl

/-- The morphism `G ⟶ F|_{C/U}` that a morphism from the coproduct presheaf of `G` to `F` gives. -/
def toRestricted {F : Cᵒᵖ ⥤ Type v} (α : presheaf G ⟶ F) : G ⟶ (Over.forget U).op ⋙ F where
  app X := ↾fun s ↦ α.app (op X.unop.left) ⟨X.unop.hom, s⟩
  naturality {X Y} h := by
    ext s
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply, Functor.comp_map]
    have key : ((presheaf G).map ((Over.forget U).op.map h))
        (⟨X.unop.hom, s⟩ : Σ φ : X.unop.left ⟶ U, G.obj (op (Over.mk φ)))
          = ⟨Y.unop.hom, G.map h s⟩ :=
      sigmaMk_eq G s _ h.unop rfl
    exact (congrArg
        (fun t : (presheaf G).obj (op Y.unop.left) ↦ α.app (op Y.unop.left) t) key).symm.trans
      (NatTrans.naturality_apply α ((Over.forget U).op.map h)
        (⟨X.unop.hom, s⟩ : Σ φ : X.unop.left ⟶ U, G.obj (op (Over.mk φ))))

/-- The morphism from the coproduct presheaf of `G` to `F` that a morphism `G ⟶ F|_{C/U}` gives. -/
def ofRestricted {F : Cᵒᵖ ⥤ Type v} (β : G ⟶ (Over.forget U).op ⋙ F) : presheaf G ⟶ F where
  app V := ↾fun p ↦ β.app (op (Over.mk p.1)) p.2
  naturality {X Y} f := by
    ext p
    obtain ⟨φ, s⟩ := p
    exact NatTrans.naturality_apply β
      (Over.homMk f.unop rfl : Over.mk (f.unop ≫ φ) ⟶ Over.mk φ).op s

/-- Morphisms from the coproduct presheaf of `G` to `F` are morphisms from `G` to the restriction of
`F` to `C/U`. -/
def homEquiv (F : Cᵒᵖ ⥤ Type v) : (presheaf G ⟶ F) ≃ (G ⟶ (Over.forget U).op ⋙ F) where
  toFun := toRestricted G
  invFun := ofRestricted G
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coproduct presheaf as a functor from presheaves on `C/U` to presheaves on `C`. -/
def presheafFunctor : ((Over U)ᵒᵖ ⥤ Type v) ⥤ (Cᵒᵖ ⥤ Type v) where
  obj G := presheaf G
  map {G G'} η :=
    { app := fun V ↦ ↾fun p ↦ ⟨p.1, η.app (op (Over.mk p.1)) p.2⟩
      naturality := fun {X Y} f ↦ by
        ext p
        obtain ⟨φ, s⟩ := p
        exact congrArg (Sigma.mk (f.unop ≫ φ))
          (NatTrans.naturality_apply η
            (Over.homMk f.unop rfl : Over.mk (f.unop ≫ φ) ⟶ Over.mk φ).op s) }
  map_id _ := by ext V p; exact rfl
  map_comp _ _ := by ext V p; exact rfl

/-- The restriction of presheaves from `C` to `C/U`. It is an abbreviation, so that the instances
for composition with a functor apply to it. -/
abbrev restrict : (Cᵒᵖ ⥤ Type v) ⥤ ((Over U)ᵒᵖ ⥤ Type v) :=
  (Functor.whiskeringLeft (Over U)ᵒᵖ Cᵒᵖ (Type v)).obj (Over.forget U).op

/-- The coproduct presheaf is left adjoint to restriction to `C/U`. -/
def presheafAdjunction : presheafFunctor (U := U) ⊣ restrict (U := U) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

noncomputable section

variable (J : GrothendieckTopology C)
variable [HasWeakSheafify (J.over U) (Type v)] [HasWeakSheafify J (Type v)]
variable [((Over.forget U).sheafPushforwardContinuous (Type v) (J.over U) J).IsRightAdjoint]

/-- The extension `j_!(G^#)` of the sheaf associated to `G` is the sheaf associated to the presheaf
`V ↦ ∐_{φ : V ⟶ U} G(φ)`, naturally in `G`. -/
@[sga "4 III 1.7" "Clause 2, special case"]
def sheafifyNatIso :
    presheafToSheaf (J.over U) (Type v) ⋙ (Over.forget U).sheafPullback (Type v) (J.over U) J ≅
      presheafFunctor (U := U) ⋙ presheafToSheaf J (Type v) :=
  Adjunction.leftAdjointUniq
    ((sheafificationAdjunction (J.over U) (Type v)).comp
      ((Over.forget U).sheafAdjunctionContinuous (Type v) (J.over U) J))
    (presheafAdjunction.comp (sheafificationAdjunction J (Type v)))

end

end CategoryTheory.OverShriek
