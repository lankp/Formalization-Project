/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomRestriction.lean,
SheafHomSiteEquivalence.lean and SheafHomSiteEquivalenceHeterogeneous.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Presheaf.PushforwardFullyFaithful

/-!
# The internal Hom complex along slices and equivalences of ringed sites

Let `X` and `Y` be ringed sites and `F : Y ⥤ X` a continuous functor with an isomorphism
`φ : O_Y ≅ F_* O_X`, such that `F` induces an equivalence `Y/W ≌ X/F(W)` for every object `W` of
`Y`. Examples are the forgetful functor `X/U ⥤ X`, equivalences of ringed sites, and composites of
these. For complexes `A` and `B` of `O_X`-modules the sections of `SheafHom(A, B)` over `F(W)` are
those of `SheafHom(F_* A, F_* B)` over `W`, so that `F_* SheafHom(A, B) ≅ SheafHom(F_* A, F_* B)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.pushforwardHomOverEquiv`: the morphisms `M|_{F(W)} ⟶ N|_{F(W)}` are
  the morphisms `(F_* M)|_W ⟶ (F_* N)|_W`.
* `AlgebraicGeometry.RingedSite.pushforwardSectionsEquiv`: the sections of the internal Hom
  complexes, in arbitrary universes.
* `AlgebraicGeometry.RingedSite.pushforwardSheafHomComplexIso`: the isomorphism of complexes.

## Main results

* `AlgebraicGeometry.RingedSite.pushforwardSheafHomComplexIso_apply`: the isomorphism on local
  sections.
* `AlgebraicGeometry.RingedSite.pushforwardSheafHomComplexIso_natural`: the isomorphism is natural.

## References

* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex DCAG.SheafOfModules.Tensor Opposite

universe m u v u' v' w

namespace AlgebraicGeometry.RingedSite

section HomOver

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (F : Y.C ⥤ X.C)
  [F.IsContinuous Y.J X.J]
  (φ : ringSheaf Y.O ⟶ (F.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj (ringSheaf X.O))
  {M N P : SheafOfModules.{m} (ringSheaf X.O)}

/-- The morphism of presheaves of rings `O_Y|_W ⟶ F_* (O_X|_{F(W)})` induced by `φ`. -/
def pushforwardOverRingHom (W : Y.C) :
    ((ringSheaf Y.O).over W).obj ⟶ (Over.post F).op ⋙ ((ringSheaf X.O).over (F.obj W)).obj where
  app Z := φ.hom.app (op Z.unop.left)
  naturality _ _ g := φ.hom.naturality g.unop.left.op

/-- The morphism `(F_* M)|_W ⟶ (F_* N)|_W` of a morphism `f : M|_{F(W)} ⟶ N|_{F(W)}`: its value over
`g : Z ⟶ W` is the value of `f` over `F(g)`. -/
def pushforwardHomOver (W : Y.C) (f : M.over (F.obj W) ⟶ N.over (F.obj W)) :
    ((SheafOfModules.pushforward φ).obj M).over W ⟶
      ((SheafOfModules.pushforward φ).obj N).over W where
  val := (PresheafOfModules.pushforward (pushforwardOverRingHom F φ W)).map f.val

/-- The values of `pushforwardHomOver`. -/
lemma pushforwardHomOver_app (W : Y.C) (f : M.over (F.obj W) ⟶ N.over (F.obj W)) {Z : Y.C}
    (g : Z ⟶ W) (x : M.val.obj (op (F.obj Z))) :
    (pushforwardHomOver F φ W f).val.app (op (Over.mk g)) x =
      f.val.app (op (Over.mk (F.map g))) x := rfl

/-- `pushforwardHomOver` is functorial. -/
lemma pushforwardHomOver_comp (W : Y.C) (f : M.over (F.obj W) ⟶ N.over (F.obj W))
    (g : N.over (F.obj W) ⟶ P.over (F.obj W)) :
    pushforwardHomOver F φ W (f ≫ g) =
      pushforwardHomOver F φ W f ≫ pushforwardHomOver F φ W g := rfl

/-- `pushforwardHomOver` of the restriction of a morphism `f : M ⟶ N` is the restriction of
`F_* f`. -/
lemma pushforwardHomOver_over (W : Y.C) (f : M ⟶ N) :
    pushforwardHomOver F φ W (f.over (F.obj W)) =
      ((SheafOfModules.pushforward φ).map f).over W := rfl

/-- `pushforwardHomOver` is additive. -/
lemma pushforwardHomOver_add (W : Y.C) (f g : M.over (F.obj W) ⟶ N.over (F.obj W)) :
    pushforwardHomOver F φ W (f + g) =
      pushforwardHomOver F φ W f + pushforwardHomOver F φ W g :=
  sheafOfModules_hom_ext_apply fun _ _ ↦
    (add_val_app_apply f g _ _).trans (add_val_app_apply _ _ _ _).symm

variable [∀ W : Y.C, (Over.post (X := W) F).IsEquivalence] [IsIso φ]

instance (W : Y.C) : IsIso (pushforwardOverRingHom F φ W) :=
  have : IsIso φ.hom := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map φ))
  have (Z : (Over W)ᵒᵖ) : IsIso ((pushforwardOverRingHom F φ W).app Z) :=
    inferInstanceAs (IsIso (φ.hom.app (op Z.unop.left)))
  NatIso.isIso_of_isIso_app _

/-- The morphisms `M|_{F(W)} ⟶ N|_{F(W)}` are the morphisms `(F_* M)|_W ⟶ (F_* N)|_W`. -/
def pushforwardHomOverEquiv (W : Y.C) :
    (M.over (F.obj W) ⟶ N.over (F.obj W)) ≃+
      (((SheafOfModules.pushforward φ).obj M).over W ⟶
        ((SheafOfModules.pushforward φ).obj N).over W) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' _ (pushforwardHomOver_add F φ W))
    ⟨fun _ _ h ↦ SheafOfModules.hom_ext <|
        (PresheafOfModules.pushforward (pushforwardOverRingHom F φ W)).map_injective <|
          congrArg SheafOfModules.Hom.val h,
      fun g ↦ by
        obtain ⟨f, hf⟩ := (PresheafOfModules.pushforward
          (pushforwardOverRingHom F φ W)).map_surjective (X := (M.over (F.obj W)).val)
            (Y := (N.over (F.obj W)).val) g.val
        exact ⟨⟨f⟩, SheafOfModules.hom_ext hf⟩⟩

/-- `pushforwardHomOverEquiv` is `pushforwardHomOver`. -/
lemma pushforwardHomOverEquiv_apply (W : Y.C) (f : M.over (F.obj W) ⟶ N.over (F.obj W)) :
    pushforwardHomOverEquiv F φ W f = pushforwardHomOver F φ W f := rfl

end HomOver

section Sections

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w}} (F : Y.C ⥤ X.C)
  [F.IsContinuous Y.J X.J]
  (φ : ringSheaf Y.O ⟶ (F.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj (ringSheaf X.O))

/-- The pushforward of complexes of sheaves of modules along `φ`. -/
abbrev pushforwardComplex : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ ⥤
    CochainComplex (SheafOfModules.{m} (ringSheaf Y.O)) ℤ :=
  (SheafOfModules.pushforward φ).mapHomologicalComplex (ComplexShape.up ℤ)

variable [∀ W : Y.C, (Over.post (X := W) F).IsEquivalence] [IsIso φ]
  {A B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}

/-- The cochains `A|_{F(W)} ⟶ B|_{F(W)}` are the cochains `(F_* A)|_W ⟶ (F_* B)|_W`. -/
def pushforwardCochainEquiv (W : Y.C) (n : ℤ) :
    Cochain (restrictComplex X A (F.obj W)) (restrictComplex X B (F.obj W)) n ≃+
      Cochain (restrictComplex Y ((pushforwardComplex F φ).obj A) W)
        (restrictComplex Y ((pushforwardComplex F φ).obj B) W) n where
  toFun c := Cochain.mk fun p q hpq ↦ pushforwardHomOverEquiv F φ W (c.v p q hpq)
  invFun c := Cochain.mk fun p q hpq ↦ (pushforwardHomOverEquiv F φ W).symm (c.v p q hpq)
  left_inv c := by
    ext p q hpq : 1
    exact (pushforwardHomOverEquiv F φ W).symm_apply_apply _
  right_inv c := by
    ext p q hpq : 1
    exact (pushforwardHomOverEquiv F φ W).apply_symm_apply _
  map_add' c c' := by
    ext p q hpq : 1
    exact map_add (pushforwardHomOverEquiv F φ W) _ _

/-- The components of `pushforwardCochainEquiv`. -/
lemma pushforwardCochainEquiv_v (W : Y.C) {n : ℤ}
    (c : Cochain (restrictComplex X A (F.obj W)) (restrictComplex X B (F.obj W)) n) (p q : ℤ)
    (hpq : p + n = q) :
    (pushforwardCochainEquiv F φ W n c).v p q hpq = pushforwardHomOver F φ W (c.v p q hpq) := rfl

/-- `pushforwardCochainEquiv` commutes with the differential. -/
lemma pushforwardCochainEquiv_δ (W : Y.C) (n n' : ℤ)
    (c : Cochain (restrictComplex X A (F.obj W)) (restrictComplex X B (F.obj W)) n) :
    pushforwardCochainEquiv F φ W n' (δ n n' c) = δ n n' (pushforwardCochainEquiv F φ W n c) := by
  by_cases h : n + 1 = n'
  · ext p q hpq : 1
    rw [pushforwardCochainEquiv_v, δ_v n n' h c p q hpq (q - 1) (p + 1) rfl rfl,
      δ_v n n' h _ p q hpq (q - 1) (p + 1) rfl rfl, pushforwardHomOver_add]
    refine congrArg₂ (· + ·) rfl ?_
    exact map_zsmul (pushforwardHomOverEquiv F φ W) (n'.negOnePow : ℤ) _
  · rw [δ_shape n n' h, δ_shape n n' h, map_zero]

variable (A B)

/-- The sections over `F(W)` of `SheafHom(A, B)` are the sections over `W` of
`SheafHom(F_* A, F_* B)`. -/
def pushforwardSectionsEquiv (W : Y.C) (n : ℤ) :
    ((sheafHomComplex X A B).obj.X n).val.obj (op (F.obj W)) ≃+
      ((sheafHomComplex Y ((pushforwardComplex F φ).obj A)
        ((pushforwardComplex F φ).obj B)).obj.X n).val.obj (op W) :=
  ((sheafHomComplex X A B).sectionsEquiv (F.obj W) n).trans <|
    (pushforwardCochainEquiv F φ W n).trans
      ((sheafHomComplex Y ((pushforwardComplex F φ).obj A)
        ((pushforwardComplex F φ).obj B)).sectionsEquiv W n).symm

/-- `pushforwardSectionsEquiv` on cochains. -/
lemma sectionsEquiv_pushforwardSectionsEquiv (W : Y.C) (n : ℤ)
    (s : ((sheafHomComplex X A B).obj.X n).val.obj (op (F.obj W))) :
    (sheafHomComplex Y ((pushforwardComplex F φ).obj A)
        ((pushforwardComplex F φ).obj B)).sectionsEquiv W n
          (pushforwardSectionsEquiv F φ A B W n s) =
      pushforwardCochainEquiv F φ W n ((sheafHomComplex X A B).sectionsEquiv (F.obj W) n s) :=
  AddEquiv.apply_symm_apply _ _

/-- The section of `SheafHom(F_* A, F_* B)` that corresponds to `s` has the values of `s`. -/
lemma pushforwardSectionsEquiv_apply (W : Y.C) (n p q : ℤ) (hpq : p + n = q)
    (s : ((sheafHomComplex X A B).obj.X n).val.obj (op (F.obj W))) {Z : Y.C} (g : Z ⟶ W)
    (x : (A.X p).val.obj (op (F.obj Z))) :
    applyHomSectionOver Y (sheafHomComplex Y ((pushforwardComplex F φ).obj A)
        ((pushforwardComplex F φ).obj B)) W Z g n p q hpq
        (pushforwardSectionsEquiv F φ A B W n s) x =
      applyHomSectionOver X (sheafHomComplex X A B) (F.obj W) (F.obj Z) (F.map g) n p q hpq s x :=
  congrArg (fun c : Cochain (restrictComplex Y ((pushforwardComplex F φ).obj A) W)
      (restrictComplex Y ((pushforwardComplex F φ).obj B) W) n ↦
    (c.v p q hpq).val.app (op (Over.mk g)) x)
      (sectionsEquiv_pushforwardSectionsEquiv F φ A B W n s)

/-- `pushforwardSectionsEquiv` commutes with the differentials. -/
lemma pushforwardSectionsEquiv_d (W : Y.C) (n n' : ℤ)
    (s : ((sheafHomComplex X A B).obj.X n).val.obj (op (F.obj W))) :
    pushforwardSectionsEquiv F φ A B W n'
        (((sheafHomComplex X A B).obj.d n n').val.app (op (F.obj W)) s) =
      ((sheafHomComplex Y ((pushforwardComplex F φ).obj A)
        ((pushforwardComplex F φ).obj B)).obj.d n n').val.app (op W)
          (pushforwardSectionsEquiv F φ A B W n s) := by
  apply ((sheafHomComplex Y ((pushforwardComplex F φ).obj A)
    ((pushforwardComplex F φ).obj B)).sectionsEquiv W n').injective
  rw [sectionsEquiv_pushforwardSectionsEquiv, SheafHomComplex.sectionsEquiv_d,
    SheafHomComplex.sectionsEquiv_d, sectionsEquiv_pushforwardSectionsEquiv,
    pushforwardCochainEquiv_δ]

/-- `pushforwardSectionsEquiv` is compatible with restriction. -/
lemma pushforwardSectionsEquiv_map {V W : Y.C} (i : V ⟶ W) (n : ℤ)
    (s : ((sheafHomComplex X A B).obj.X n).val.obj (op (F.obj W))) :
    pushforwardSectionsEquiv F φ A B V n
        (((sheafHomComplex X A B).obj.X n).val.map (F.map i).op s) =
      ((sheafHomComplex Y ((pushforwardComplex F φ).obj A)
        ((pushforwardComplex F φ).obj B)).obj.X n).val.map i.op
          (pushforwardSectionsEquiv F φ A B W n s) := by
  refine homSection_ext Y _ V n fun p q hpq Z g x ↦ ?_
  refine (pushforwardSectionsEquiv_apply F φ A B V n p q hpq _ g x).trans ?_
  refine Eq.trans ?_ (applyHomSectionOver_restrict_comp Y _ W V Z i g n p q hpq _ x)
  refine Eq.trans ?_ (pushforwardSectionsEquiv_apply F φ A B W n p q hpq s (g ≫ i) x).symm
  rw [F.map_comp]
  exact (applyHomSectionOver_restrict_comp X _ _ _ _ (F.map i) (F.map g) n p q hpq s x).symm

/-- `pushforwardSectionsEquiv` is linear over the sections of `O_Y`. -/
lemma pushforwardSectionsEquiv_smul (W : Y.C) (n : ℤ) (r : (ringSheaf Y.O).obj.obj (op W))
    (s : ((SheafOfModules.pushforward φ).obj
      ((sheafHomComplex X A B).obj.X n)).val.obj (op W)) :
    pushforwardSectionsEquiv F φ A B W n (r • s) = r • pushforwardSectionsEquiv F φ A B W n s := by
  refine homSection_ext Y _ W n fun p q hpq Z g x ↦ ?_
  refine (pushforwardSectionsEquiv_apply F φ A B W n p q hpq _ g x).trans ?_
  refine Eq.trans ?_ (applyHomSectionOver_smul_left Y _ W Z g r n p q hpq _ x).symm
  refine (applyHomSectionOver_smul_left X _ _ _ (F.map g) (φ.hom.app (op W) r) n p q hpq s x).trans
    ?_
  exact congrArg₂ (fun (r' : (ringSheaf X.O).obj.obj (op (F.obj Z)))
      (y : (B.X q).val.obj (op (F.obj Z))) ↦ r' • y)
    (ConcreteCategory.congr_hom (φ.hom.naturality g.op) r).symm
    (pushforwardSectionsEquiv_apply F φ A B W n p q hpq s g x).symm

end Sections

/-- The isomorphism of complexes of sheaves of modules given by linear bijections on the sections
that are compatible with restriction and with the differentials. -/
def complexIsoOfSectionsEquiv (X : RingedSite.{u, v, w})
    {K L : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}
    (e : ∀ (W : X.C) (n : ℤ), (K.X n).val.obj (op W) ≃+ (L.X n).val.obj (op W))
    (smul : ∀ W n (r : (ringSheaf X.O).obj.obj (op W)) s, e W n (r • s) = r • e W n s)
    (map : ∀ {V W : X.C} (i : V ⟶ W) n s, e V n ((K.X n).val.map i.op s) =
      (L.X n).val.map i.op (e W n s))
    (comm : ∀ W n n' s, e W n' ((K.d n n').val.app (op W) s) =
      (L.d n n').val.app (op W) (e W n s)) : K ≅ L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (SheafOfModules.fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
      (fun W ↦ LinearEquiv.toModuleIso { e W.unop n with map_smul' := smul W.unop n })
      fun _ _ i ↦ ModuleCat.hom_ext <| LinearMap.ext fun s ↦ map i.unop n s)
    fun n n' _ ↦ sheafOfModules_hom_ext_apply fun W s ↦ (comm W.unop n n' s).symm

/-- `complexIsoOfSectionsEquiv` on sections. -/
lemma complexIsoOfSectionsEquiv_hom_apply (X : RingedSite.{u, v, w})
    {K L : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ}
    (e : ∀ (W : X.C) (n : ℤ), (K.X n).val.obj (op W) ≃+ (L.X n).val.obj (op W))
    (smul map comm) (W : X.C) (n : ℤ) (s : (K.X n).val.obj (op W)) :
    ((complexIsoOfSectionsEquiv X e smul map comm).hom.f n).val.app (op W) s = e W n s := rfl

section Iso

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{max u v, v, w}} (F : Y.C ⥤ X.C)
  [F.IsContinuous Y.J X.J] [∀ W : Y.C, (Over.post (X := W) F).IsEquivalence]
  (φ : ringSheaf Y.O ⟶ (F.sheafPushforwardContinuous RingCat.{w} Y.J X.J).obj (ringSheaf X.O))
  [IsIso φ]

/-- `F_* SheafHom(A, B) ≅ SheafHom(F_* A, F_* B)`. -/
def pushforwardSheafHomComplexIso (A B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) :
    (pushforwardComplex F φ).obj (sheafHomComplex X A B).obj ≅
      (sheafHomComplex Y ((pushforwardComplex F φ).obj A) ((pushforwardComplex F φ).obj B)).obj :=
  complexIsoOfSectionsEquiv Y (pushforwardSectionsEquiv F φ A B)
    (pushforwardSectionsEquiv_smul F φ A B) (pushforwardSectionsEquiv_map F φ A B)
    (pushforwardSectionsEquiv_d F φ A B)

/-- `pushforwardSheafHomComplexIso` does not change the values of a section. -/
lemma pushforwardSheafHomComplexIso_apply
    (A B : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (W : Y.C) (n p q : ℤ)
    (hpq : p + n = q) (s : ((sheafHomComplex X A B).obj.X n).val.obj (op (F.obj W))) {Z : Y.C}
    (g : Z ⟶ W) (x : (A.X p).val.obj (op (F.obj Z))) :
    applyHomSectionOver Y (sheafHomComplex Y ((pushforwardComplex F φ).obj A)
        ((pushforwardComplex F φ).obj B)) W Z g n p q hpq
        (((pushforwardSheafHomComplexIso F φ A B).hom.f n).val.app (op W) s) x =
      applyHomSectionOver X (sheafHomComplex X A B) (F.obj W) (F.obj Z) (F.map g) n p q hpq s x :=
  pushforwardSectionsEquiv_apply F φ A B W n p q hpq s g x

/-- `pushforwardSheafHomComplexIso` is natural in both variables. -/
lemma pushforwardSheafHomComplexIso_natural
    {A A' B B' : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ} (f : A' ⟶ A) (g : B ⟶ B') :
    (pushforwardComplex F φ).map (homMap X f g) ≫ (pushforwardSheafHomComplexIso F φ A' B').hom =
      (pushforwardSheafHomComplexIso F φ A B).hom ≫
        homMap Y ((pushforwardComplex F φ).map f) ((pushforwardComplex F φ).map g) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ sheafOfModules_hom_ext_apply fun W s ↦
    homSection_ext Y _ W.unop n fun p q hpq Z i x ↦ ?_
  refine (pushforwardSheafHomComplexIso_apply F φ A' B' W.unop n p q hpq
    (((homMap X f g).f n).val.app (op (F.obj W.unop)) s) i x).trans ?_
  refine (applyHomSectionOver_homMap X f g _ _ (F.map i) n p q hpq s x).trans ?_
  refine Eq.trans ?_ (applyHomSectionOver_homMap Y ((pushforwardComplex F φ).map f)
    ((pushforwardComplex F φ).map g) _ _ i n p q hpq _ x).symm
  exact congrArg ((g.f q).val.app (op (F.obj Z)))
    (pushforwardSheafHomComplexIso_apply F φ A B W.unop n p q hpq s i
      ((f.f p).val.app (op (F.obj Z)) x)).symm

end Iso

end AlgebraicGeometry.RingedSite

end
