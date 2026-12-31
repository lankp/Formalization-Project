/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedSitePushforwardEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedSitePushforward

/-!
# Exterior algebras and equivalences of sites
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe t a v v' u u'

namespace SheafOfModules.GradedAlgebra

section Propagation

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {A B : GradedAlgebra.{t, a} R}

/-- Restriction along an isomorphism of the site is surjective. -/
theorem exists_val_map_eq {M : _root_.SheafOfModules.{a} R} {V W : Cᵒᵖ} (e : V ≅ W)
    (y : M.val.obj W) : ∃ x : M.val.obj V, M.val.map e.hom x = y :=
  ⟨M.val.map e.inv y, by
    rw [← PresheafOfModules.map_comp_apply, e.inv_hom_id]
    simp
    rfl⟩

/-- A family of morphisms that is multiplicative over `W` is so over `V ≅ W`. -/
theorem map_mul_of_iso (u : ∀ n : ℤ, A.piece n ⟶ B.piece n) (i j : ℤ) {V W : Cᵒᵖ} (e : W ≅ V)
    (h : ∀ (x : (A.piece i).val.obj W) (y : (A.piece j).val.obj W),
      (u (i + j)).val.app W ((A.mul i j).app W x y) =
        (B.mul i j).app W ((u i).val.app W x) ((u j).val.app W y))
    (x : (A.piece i).val.obj V) (y : (A.piece j).val.obj V) :
    (u (i + j)).val.app V ((A.mul i j).app V x y) =
      (B.mul i j).app V ((u i).val.app V x) ((u j).val.app V y) := by
  obtain ⟨x₀, rfl⟩ := exists_val_map_eq (M := A.piece i) e x
  obtain ⟨y₀, rfl⟩ := exists_val_map_eq (M := A.piece j) e y
  rw [PresheafOfModules.naturality_apply (u i).val e.hom x₀,
    PresheafOfModules.naturality_apply (u j).val e.hom y₀,
    ← (A.mul i j).naturality e.hom x₀ y₀,
    PresheafOfModules.naturality_apply (u (i + j)).val e.hom _, h x₀ y₀,
    (B.mul i j).naturality e.hom]

/-- A family of morphisms that is unital over `W` is so over `V` for each arrow between them. -/
theorem map_one_of_hom (u : ∀ n : ℤ, A.piece n ⟶ B.piece n) {V W : Cᵒᵖ} (g : W ⟶ V)
    (h : (u 0).val.app W (A.one.eval W) = B.one.eval W) :
    (u 0).val.app V (A.one.eval V) = B.one.eval V := by
  have hA : A.one.eval V = (A.piece 0).val.map g (A.one.eval W) :=
    (PresheafOfModules.sections_property A.one g).symm
  have hB : B.one.eval V = (B.piece 0).val.map g (B.one.eval W) :=
    (PresheafOfModules.sections_property B.one g).symm
  rw [hA, hB, PresheafOfModules.naturality_apply (u 0).val g _, h]

variable {M : _root_.SheafOfModules.{a} R}

/-- If the values of `ι` over `W` square to zero, then so do those over `V ≅ W`. -/
theorem SquareZero.of_iso {ι : M ⟶ A.piece 1} {V W : Cᵒᵖ} (e : W ≅ V)
    (h : ∀ s : M.val.obj W, (A.mul 1 1).app W (ι.val.app W s) (ι.val.app W s) = 0)
    (s : M.val.obj V) : (A.mul 1 1).app V (ι.val.app V s) (ι.val.app V s) = 0 := by
  obtain ⟨s₀, rfl⟩ := exists_val_map_eq (M := M) e s
  rw [PresheafOfModules.naturality_apply ι.val e.hom s₀, ← (A.mul 1 1).naturality e.hom, h s₀]
  exact map_zero _

end Propagation

section Descent

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K] {S : Sheaf J RingCat.{t}} {R : Sheaf K RingCat.{t}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{t} J K).obj R)
  {A B : GradedAlgebra.{t, a} R}

/-- The isomorphism of an object with one in the image of `F`. -/
abbrev objPreimageOpIso [F.EssSurj] (V : Dᵒᵖ) :
    (op (F.obj (F.objPreimage V.unop)) : Dᵒᵖ) ≅ V :=
  (F.objObjPreimageIso V.unop).op.symm

/-- A family of morphisms whose restriction along an essentially surjective `F` is a homomorphism is
one. -/
noncomputable def UnitalHom.ofPushforwardMap [F.EssSurj] (u : ∀ n : ℤ, A.piece n ⟶ B.piece n)
    (W : UnitalHom (_root_.SheafOfModules.GradedAlgebra.pushforward φ A)
      (_root_.SheafOfModules.GradedAlgebra.pushforward φ B))
    (hu : ∀ n : ℤ, (_root_.SheafOfModules.pushforward.{a} φ).map (u n) = W.app n) :
    UnitalHom A B where
  app := u
  map_mul i j V x y := by
    refine map_mul_of_iso u i j (objPreimageOpIso (F := F) V) (fun x₀ y₀ ↦ ?_) x y
    have h := W.map_mul i j (op (F.objPreimage V.unop)) x₀ y₀
    simp only [← hu] at h
    exact h
  map_one V := by
    refine map_one_of_hom u (objPreimageOpIso (F := F) V).hom ?_
    have h := W.map_one (op (F.objPreimage V.unop))
    simp only [← hu] at h
    exact h

/-- If restriction along `F` is faithful on modules, then so on homomorphisms of graded algebras. -/
theorem UnitalHom.sitePushforward_injective
    [(_root_.SheafOfModules.pushforward.{a} φ).Faithful] {g h : UnitalHom A B}
    (e : g.sitePushforward φ = h.sitePushforward φ) : g = h :=
  UnitalHom.ext fun n ↦ (_root_.SheafOfModules.pushforward.{a} φ).map_injective
    (congrArg (UnitalHom.app · n) e)

/-- If `F` is essentially surjective and restriction along `F` is full on modules, then so on
homomorphisms of graded algebras. -/
theorem UnitalHom.exists_sitePushforward_eq [F.EssSurj]
    [(_root_.SheafOfModules.pushforward.{a} φ).Full]
    (W : UnitalHom (_root_.SheafOfModules.GradedAlgebra.pushforward φ A)
      (_root_.SheafOfModules.GradedAlgebra.pushforward φ B)) :
    ∃ w : UnitalHom A B, w.sitePushforward φ = W :=
  ⟨UnitalHom.ofPushforwardMap φ
    (fun n ↦ (_root_.SheafOfModules.pushforward.{a} φ).preimage (W.app n)) W
    (fun n ↦ Functor.map_preimage _ _),
   UnitalHom.ext fun n ↦ by
    rw [UnitalHom.sitePushforward_app]
    exact Functor.map_preimage _ _⟩

/-- If the restriction of `A` along `F` is an exterior algebra of that of `M`, then `A` is one of
`M`. -/
theorem IsExteriorAlgebra.of_sitePushforward [F.EssSurj]
    [(_root_.SheafOfModules.pushforward.{a} φ).Full]
    [(_root_.SheafOfModules.pushforward.{a} φ).Faithful]
    {M : _root_.SheafOfModules.{a} R} {ι : M ⟶ A.piece 1}
    (h : IsExteriorAlgebra (_root_.SheafOfModules.GradedAlgebra.pushforward φ A)
      (genSitePushforward φ ι)) : IsExteriorAlgebra A ι := by
  refine ⟨fun V s ↦ SquareZero.of_iso (objPreimageOpIso (F := F) V)
    (fun s₀ ↦ h.1 (op (F.objPreimage V.unop)) s₀) s, fun T κ hκ ↦ ?_⟩
  obtain ⟨w, hw⟩ := UnitalHom.exists_sitePushforward_eq φ
    (h.desc (_root_.SheafOfModules.GradedAlgebra.pushforward φ T)
      (genSitePushforward φ κ) (hκ.sitePushforward φ))
  have hdesc : ∀ g : UnitalHom A T, ι ≫ g.app 1 = κ →
      g.sitePushforward φ = w.sitePushforward φ := fun g hg ↦
    (h.desc_unique _ _ (hκ.sitePushforward φ)
      ((CategoryTheory.Functor.map_comp _ ι (g.app 1)).symm.trans
        (congrArg (_root_.SheafOfModules.pushforward.{a} φ).map hg))).trans hw.symm
  have hwκ : ι ≫ w.app 1 = κ := by
    refine (_root_.SheafOfModules.pushforward.{a} φ).map_injective ?_
    rw [CategoryTheory.Functor.map_comp, ← UnitalHom.sitePushforward_app, hw]
    exact h.desc_extends _ (genSitePushforward φ κ) (hκ.sitePushforward φ)
  exact ⟨w, hwκ, fun g hg ↦ UnitalHom.sitePushforward_injective φ (hdesc g hg)⟩

/-- If the restriction of `A` along `F` is the exterior algebra of its degree-one piece, then so is
`A`. -/
theorem IsExteriorAlgebra.id_of_sitePushforward [F.EssSurj]
    [(_root_.SheafOfModules.pushforward.{a} φ).Full]
    [(_root_.SheafOfModules.pushforward.{a} φ).Faithful]
    (h : IsExteriorAlgebra (_root_.SheafOfModules.GradedAlgebra.pushforward φ A)
      (𝟙 ((_root_.SheafOfModules.GradedAlgebra.pushforward φ A).piece 1))) :
    IsExteriorAlgebra A (𝟙 (A.piece 1)) :=
  IsExteriorAlgebra.of_sitePushforward φ (ι := 𝟙 (A.piece 1)) (by
    rwa [genSitePushforward, CategoryTheory.Functor.map_id])

end Descent

end SheafOfModules.GradedAlgebra

section SiteEquivalence

namespace DCAG.Sites

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D} (eqv : C ≌ D)
  [eqv.functor.IsContinuous J K] [eqv.inverse.IsContinuous K J] (R : Sheaf K RingCat.{t})

/-- The restriction of a sheaf of rings along an equivalence of sites. -/
abbrev pushforwardRingSheafOfEquiv : Sheaf J RingCat.{t} :=
  (eqv.functor.sheafPushforwardContinuous RingCat.{t} J K).obj R

/-- The morphism of the ring sheaves in the other direction. -/
def pushforwardRingSheafCounit :
    R ⟶ (eqv.inverse.sheafPushforwardContinuous RingCat.{t} K J).obj
      (pushforwardRingSheafOfEquiv J eqv R) :=
  ⟨Functor.whiskerRight (NatTrans.op eqv.counit) R.obj⟩

/-- `pushforwardRingSheafCounit` on sections is restriction along the counit. -/
@[simp] theorem pushforwardRingSheafCounit_hom_app (V : Dᵒᵖ) :
    (pushforwardRingSheafCounit J eqv R).hom.app V = R.obj.map (eqv.counit.app V.unop).op := rfl

/-- Restriction of modules along an equivalence of sites is an equivalence. -/
noncomputable def pushforwardModuleEquivOfSiteEquiv :
    _root_.SheafOfModules.{a} R ≌
      _root_.SheafOfModules.{a} (pushforwardRingSheafOfEquiv J eqv R) :=
  _root_.SheafOfModules.pushforwardPushforwardEquivalence (eqv := eqv)
    (𝟙 (pushforwardRingSheafOfEquiv J eqv R)) (pushforwardRingSheafCounit J eqv R)
    (by
      ext V : 2
      change R.obj.map (eqv.counit.app V.unop).op =
        R.obj.map (eqv.counit.app V.unop).op ≫ 𝟙 _
      simp)
    (by
      ext V : 2
      change R.obj.map (eqv.counit.app (eqv.functor.obj V.unop)).op ≫
        R.obj.map (eqv.functor.map (eqv.unit.app V.unop)).op = 𝟙 _
      rw [← CategoryTheory.Functor.map_comp, ← op_comp]
      simp)

/-- Restriction of modules along an equivalence of sites is full. -/
instance full_pushforward_of_siteEquiv :
    (_root_.SheafOfModules.pushforward.{a} (𝟙 (pushforwardRingSheafOfEquiv J eqv R))).Full :=
  inferInstanceAs ((pushforwardModuleEquivOfSiteEquiv.{t, a} J eqv R).functor).Full

/-- Restriction of modules along an equivalence of sites is faithful. -/
instance faithful_pushforward_of_siteEquiv :
    (_root_.SheafOfModules.pushforward.{a} (𝟙 (pushforwardRingSheafOfEquiv J eqv R))).Faithful :=
  inferInstanceAs ((pushforwardModuleEquivOfSiteEquiv.{t, a} J eqv R).functor).Faithful

end DCAG.Sites

end SiteEquivalence
