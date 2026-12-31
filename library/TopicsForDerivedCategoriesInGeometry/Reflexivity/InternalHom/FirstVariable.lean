/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHomNatural
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedPullbackSheafHomMapComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHomTriangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangePasting
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RelativeDualizingBaseChange

/-!
# The internal Hom of `D_qc(X)` as a functor of its first variable

For an algebraic space `X` with a coherator, `𝐑𝓗om(-, E)` is a contravariant functor on `D_qc(X)`.
It is triangulated, and the comparison `Lf^*𝐑𝓗om(K, E) ⟶ 𝐑𝓗om(Lf^*K, Lf^*E)` is natural in `K`.

## Main definitions

* `qcHomFlip`: the functor `𝐑𝓗om(-, E)`.
* `qcHomPullbackNatTrans`: the comparison `Lf^*𝐑𝓗om(-, E) ⟶ 𝐑𝓗om(Lf^*(-), Lf^*E)`.

## Main results

* `qcHomMapLeft_whiskerRight_comp_counit`: the evaluation is dinatural in the first variable.
* `instIsTriangulatedQcHomFlip`: `𝐑𝓗om(-, E)` is triangulated.
* `qcHomPullbackMap_naturality_left`: naturality of `Lf^*𝐑𝓗om(K, E) ⟶ 𝐑𝓗om(Lf^*K, Lf^*E)` in `K`.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8),
  [Tag 08JC](https://stacks.math.columbia.edu/tag/08JC),
  [Tag 08JF](https://stacks.math.columbia.edu/tag/08JF).

## Tags

internal hom, derived category, quasi-coherent, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
  AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory.Pretriangulated.Opposite

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.Mates DCAG.Reflexivity

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
  {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)

variable (QX) in
/-- The contravariant functor `𝐑𝓗om(-, E) : D_qc(X)ᵒᵖ ⥤ D_qc(X)` for the coherator `QX`, with value
`qcHom adjX K` at `E` for the object `K`. -/
def qcHomFlip (E : (Dqc X).FullSubcategory) :
    (Dqc X).FullSubcategoryᵒᵖ ⥤ (Dqc X).FullSubcategory :=
  (Dqc X).ι.op ⋙ (sheafHom X).flip.obj E.obj ⋙ QX

/-- The value of the contravariant functor `𝐑𝓗om(-, E)` at `K` is the internal Hom `𝐑𝓗om(K, E)` of
`D_qc(X)`. -/
@[simp]
theorem qcHomFlip_obj (E K : (Dqc X).FullSubcategory) :
    (qcHomFlip QX E).obj (op K) = (qcHom adjX K).obj E :=
  rfl

/-- The value of `𝐑𝓗om(-, E)` at a morphism `φ` is `𝐑𝓗om(φ, E)`, followed by the coherator. -/
theorem qcHomFlip_map (E : (Dqc X).FullSubcategory) {K K' : (Dqc X).FullSubcategoryᵒᵖ}
    (φ : K ⟶ K') : (qcHomFlip QX E).map φ =
      QX.map (((sheafHom X).map ((Dqc X).ι.map φ.unop).op).app E.obj) :=
  rfl

/-- The map `𝐑𝓗om(K, E) ⟶ 𝐑𝓗om(K', E)` induced by `φ : K' ⟶ K`. -/
def qcHomMapLeft {K' K : (Dqc X).FullSubcategory} (φ : K' ⟶ K) (E : (Dqc X).FullSubcategory) :
    (qcHom adjX K).obj E ⟶ (qcHom adjX K').obj E :=
  (qcHomFlip QX E).map φ.op

/-- The map induced by `φ` is the image of `φ` under the functor `K ↦ 𝐑𝓗om(K, E)`. -/
theorem qcHomMapLeft_eq {K' K : (Dqc X).FullSubcategory} (φ : K' ⟶ K)
    (E : (Dqc X).FullSubcategory) : qcHomMapLeft adjX φ E = (qcHomFlip QX E).map φ.op :=
  rfl

/-- An isomorphism `K' ≅ K` induces an isomorphism `𝐑𝓗om(K, E) ≅ 𝐑𝓗om(K', E)`. -/
theorem isIso_qcHomMapLeft {K' K : (Dqc X).FullSubcategory} (φ : K' ⟶ K) [IsIso φ]
    (E : (Dqc X).FullSubcategory) : IsIso (qcHomMapLeft adjX φ E) :=
  inferInstanceAs (IsIso ((qcHomFlip QX E).map φ.op))

/-- A functor `F` inverts the map induced by `φ` if and only if `𝐑𝓗om(-, E)` followed by `F` inverts
`φ`. -/
theorem isIso_map_qcHomMapLeft_iff {C : Type*} [Category* C] (F : (Dqc X).FullSubcategory ⥤ C)
    {K' K : (Dqc X).FullSubcategory} (φ : K' ⟶ K) (E : (Dqc X).FullSubcategory) :
    IsIso (F.map (qcHomMapLeft adjX φ E)) ↔ IsIso ((qcHomFlip QX E ⋙ F).map φ.op) :=
  .rfl

/-- Pasting of three commutative squares, in the form used for the evaluation. -/
private theorem comp_eq_of_comm₃ {C : Type*} [Category* C] {A B B' D D' E F : C} {a : A ⟶ B}
    {b : B ⟶ D} {c : A ⟶ B'} {d : B' ⟶ D} {e : D ⟶ F} {r : B' ⟶ E} {e' : E ⟶ F} {p : A ⟶ D'}
    {q : D' ⟶ E} (h₁ : a ≫ b = c ≫ d) (h₂ : d ≫ e = r ≫ e') (h₃ : c ≫ r = p ≫ q) :
    a ≫ b ≫ e = p ≫ q ≫ e' := by
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃]

/-- **The evaluation is dinatural in the first variable**: for `φ : K' ⟶ K`, the two maps
`𝐑𝓗om(K, E) ⊗ K' ⟶ E` agree. -/
theorem qcHomMapLeft_whiskerRight_comp_counit {K' K : (Dqc X).FullSubcategory} (φ : K' ⟶ K)
    (E : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    qcHomMapLeft adjX φ E ▷ K' ≫ (tensorQcRightQcHomAdj adjX K').counit.app E =
      (qcHom adjX K).obj E ◁ φ ≫ (tensorQcRightQcHomAdj adjX K).counit.app E := by
  let := monoidalDqc X
  apply (Dqc X).ι.map_injective
  refine ((Dqc X).ι.map_comp _ _).trans (Eq.trans ?_ ((Dqc X).ι.map_comp _ _).symm)
  refine (congrArg (_ ≫ ·) (ι_map_counit_tensorQcRightQcHomAdj adjX K' E)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (ι_map_counit_tensorQcRightQcHomAdj adjX K E)).symm)
  let T := tensor X
  let c' := adjX.counit.app (sheafHomObj K'.obj E.obj)
  let c := adjX.counit.app (sheafHomObj K.obj E.obj)
  let h := ((sheafHom X).map φ.hom.op).app E.obj
  have e1 : (Dqc X).ι.map (qcHomMapLeft adjX φ E) ≫ c' = c ≫ h := adjX.counit.naturality h
  have e2 : (T.map h).app K'.obj ≫ evalMap K'.obj E.obj =
      (T.obj (sheafHomObj K.obj E.obj)).map φ.hom ≫ evalMap K.obj E.obj := by
    have := conjugateEquiv_counit (tensorSheafHomAdj K.obj) (tensorSheafHomAdj K'.obj)
      ((tensor X).flip.map φ.hom) E.obj
    rwa [conjugateEquiv_tensorSheafHomAdj] at this
  have e3 : (T.map c).app K'.obj ≫ (T.obj (sheafHomObj K.obj E.obj)).map φ.hom =
      (T.obj ((Dqc X).ι.obj ((qcHom adjX K).obj E))).map φ.hom ≫ (T.map c).app K.obj :=
    ((T.map c).naturality φ.hom).symm
  have e4 : (T.map ((Dqc X).ι.map (qcHomMapLeft adjX φ E))).app K'.obj ≫ (T.map c').app K'.obj =
      (T.map c).app K'.obj ≫ (T.map h).app K'.obj :=
    congrArg (fun t ↦ t.app K'.obj)
      ((T.map_comp _ _).symm.trans ((congrArg T.map e1).trans (T.map_comp _ _)))
  exact comp_eq_of_comm₃ e4 e2 e3

/-- The functor `- ⊗ E` on `D_qc(X)` is right whiskering for the monoidal structure. -/
theorem tensorQcRight_map_eq (E : (Dqc X).FullSubcategory) {A C : (Dqc X).FullSubcategory}
    (a : A ⟶ C) : letI := monoidalDqc X
    (tensorQcRight E).map a = a ▷ E :=
  rfl

/-- The comparison `Lf^*𝐑𝓗om(K, E) ⟶ 𝐑𝓗om(Lf^*K, Lf^*E)` followed by the evaluation is the pullback
of the evaluation. -/
theorem qcHomPullbackMap_whiskerRight_comp_counit (f : Y ⟶ X) (K E : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X; letI := monoidalDqc Y; letI := pullQcMonoidal f
    qcHomPullbackMap f adjX adjY K E ▷ (pullQc f).obj K ≫
        (tensorQcRightQcHomAdj adjY ((pullQc f).obj K)).counit.app ((pullQc f).obj E) =
      Functor.LaxMonoidal.μ (pullQc f) ((qcHom adjX K).obj E) K ≫
        (pullQc f).map ((tensorQcRightQcHomAdj adjX K).counit.app E) := by
  let := monoidalDqc X; let := monoidalDqc Y; let := pullQcMonoidal f
  let a := (tensorQcRightQcHomAdj adjY ((pullQc f).obj K)).counit.app ((pullQc f).obj E)
  exact (congrArg (· ≫ a) (tensorQcRight_map_eq _ (qcHomPullbackMap f adjX adjY K E)).symm).trans
    (((tensorQcRightQcHomAdj adjY ((pullQc f).obj K)).homEquiv_counit
      (g := qcHomPullbackMap f adjX adjY K E)).symm.trans
        (homEquiv_symm_qcHomPullbackMap f adjX adjY K E))

/-- **Naturality in the first variable of `Lf^*𝐑𝓗om(K, E) ⟶ 𝐑𝓗om(Lf^*K, Lf^*E)`**
([Stacks, Tag 08JF], [GL26, Lemma 2.16]). -/
theorem qcHomPullbackMap_naturality_left (f : Y ⟶ X) {K' K : (Dqc X).FullSubcategory} (φ : K' ⟶ K)
    (E : (Dqc X).FullSubcategory) :
    (pullQc f).map (qcHomMapLeft adjX φ E) ≫ qcHomPullbackMap f adjX adjY K' E =
      qcHomPullbackMap f adjX adjY K E ≫
        qcHomMapLeft adjY ((pullQc f).map φ) ((pullQc f).obj E) := by
  let := monoidalDqc X; let := monoidalDqc Y; let := pullQcMonoidal f
  refine ((tensorQcRightQcHomAdj adjY ((pullQc f).obj K')).homEquiv _ _).symm.injective ?_
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, tensorQcRight_map_eq,
    tensorQcRight_map_eq]
  have h₁ := qcHomMapLeft_whiskerRight_comp_counit adjY ((pullQc f).map φ) ((pullQc f).obj E)
  have h₂ := congrArg (pullQc f).map (qcHomMapLeft_whiskerRight_comp_counit adjX φ E)
  calc
    _ = (pullQc f).map (qcHomMapLeft adjX φ E) ▷ (pullQc f).obj K' ≫
          qcHomPullbackMap f adjX adjY K' E ▷ (pullQc f).obj K' ≫
            (tensorQcRightQcHomAdj adjY ((pullQc f).obj K')).counit.app ((pullQc f).obj E) :=
      (congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _)
    _ = Functor.LaxMonoidal.μ (pullQc f) ((qcHom adjX K).obj E) K' ≫
          (pullQc f).map (qcHomMapLeft adjX φ E ▷ K') ≫
            (pullQc f).map ((tensorQcRightQcHomAdj adjX K').counit.app E) := by
      rw [qcHomPullbackMap_whiskerRight_comp_counit, Functor.LaxMonoidal.μ_natural_left_assoc]
    _ = Functor.LaxMonoidal.μ (pullQc f) ((qcHom adjX K).obj E) K' ≫
          (pullQc f).map ((qcHom adjX K).obj E ◁ φ) ≫
            (pullQc f).map ((tensorQcRightQcHomAdj adjX K).counit.app E) :=
      congrArg _ (((pullQc f).map_comp _ _).symm.trans (h₂.trans ((pullQc f).map_comp _ _)))
    _ = (pullQc f).obj ((qcHom adjX K).obj E) ◁ (pullQc f).map φ ≫
          qcHomPullbackMap f adjX adjY K E ▷ (pullQc f).obj K ≫
            (tensorQcRightQcHomAdj adjY ((pullQc f).obj K)).counit.app ((pullQc f).obj E) := by
      rw [qcHomPullbackMap_whiskerRight_comp_counit, Functor.LaxMonoidal.μ_natural_right_assoc]
    _ = _ := (whisker_exchange_assoc _ _ _).trans ((congrArg _ h₁.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_whiskerRight _ _ _).symm)))

/-- The natural transformation `Lf^*𝐑𝓗om(-, E) ⟶ 𝐑𝓗om(Lf^*(-), Lf^*E)` of functors on
`D_qc(X)ᵒᵖ`, with components `qcHomPullbackMap`. -/
@[simps]
def qcHomPullbackNatTrans (f : Y ⟶ X) (E : (Dqc X).FullSubcategory) :
    qcHomFlip QX E ⋙ pullQc f ⟶ (pullQc f).op ⋙ qcHomFlip QY ((pullQc f).obj E) where
  app K := qcHomPullbackMap f adjX adjY K.unop E
  naturality _ _ φ := qcHomPullbackMap_naturality_left adjX adjY f φ.unop E

/-- The components of `qcHomPullbackNatTrans` are invertible where `qcHomPullbackMap` is. -/
theorem isIso_qcHomPullbackNatTrans_app_iff (f : Y ⟶ X) (K E : (Dqc X).FullSubcategory) :
    IsIso ((qcHomPullbackNatTrans adjX adjY f E).app (op K)) ↔
      IsIso (qcHomPullbackMap f adjX adjY K E) :=
  .rfl

/-- Pasting of five commutative squares, in the form used for `qcHomPullbackMap_comp`. -/
private theorem comp_eq_of_comm₅ {C : Type*} [Category* C] {A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ B₂ B₃ B₄ B₅ : C}
    {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂} {r : A₂ ⟶ A₃} {d : A₃ ⟶ A₄} {e : A₄ ⟶ A₅} {a' : B₀ ⟶ B₁}
    {b' : B₁ ⟶ B₂} {r' : B₂ ⟶ B₃} {d' : B₃ ⟶ B₄} {e' : B₄ ⟶ B₅} {c₀ : A₀ ⟶ B₀} {c₁ : A₁ ⟶ B₁}
    {c₂ : A₂ ⟶ B₂} {c₃ : A₃ ⟶ B₃} {c₄ : A₄ ⟶ B₄} {c₅ : A₅ ⟶ B₅} {ρ : B₀ ⟶ B₅}
    (he : e ≫ c₅ = c₄ ≫ e') (hd : d ≫ c₄ = c₃ ≫ d') (hr : r ≫ c₃ = c₂ ≫ r')
    (hb : b ≫ c₂ = c₁ ≫ b') (ha : a ≫ c₁ = c₀ ≫ a') (hρ : a' ≫ b' ≫ r' ≫ d' ≫ e' = ρ) :
    c₀ ≫ ρ = (a ≫ b ≫ r ≫ d ≫ e) ≫ c₅ := by
  simp only [Category.assoc, he, reassoc_of% hd, reassoc_of% hr, reassoc_of% hb, reassoc_of% ha, hρ]

/-- **The comparison map of a composite** ([Stacks, Tag 08JF]): `qcHomPullbackMap` for `g ≫ f` is
the pullback along `g` of the one for `f`, followed by the one for `g`, up to the isomorphisms
`L(g ≫ f)^* ≅ Lg^*Lf^*`. -/
theorem qcHomPullbackMap_comp {W : AlgebraicSpaces B S hS}
    {QW : D B S hS W ⥤ (Dqc W).FullSubcategory} (adjW : (Dqc W).ι ⊣ QW) (g : W ⟶ Y) (f : Y ⟶ X)
    (K E : (Dqc X).FullSubcategory) :
    qcHomPullbackMap (g ≫ f) adjX adjW K E =
      (quasicoherentDerivedModulePullbackCompIso g f).inv.app _ ≫
        (pullQc g).map (qcHomPullbackMap f adjX adjY K E) ≫
          qcHomPullbackMap g adjY adjW ((pullQc f).obj K) ((pullQc f).obj E) ≫
            qcHomMapLeft adjW ((quasicoherentDerivedModulePullbackCompIso g f).inv.app K) _ ≫
              (qcHom adjW ((pullQc (g ≫ f)).obj K)).map
                ((quasicoherentDerivedModulePullbackCompIso g f).hom.app E) := by
  let c := smallEtaleDerivedModulePullbackCompIso B S hS g f
  let K' := (pull (g ≫ f)).obj K.obj
  refine (adjW.homEquiv _ _).symm.injective ?_
  refine (adjW.homEquiv_counit _ _ _).trans (Eq.trans ?_ (adjW.homEquiv_counit _ _ _).symm)
  refine (qcHomPullbackMap_comp_counit (g ≫ f) adjX adjW K E).trans ?_
  have hA : (Dqc W).ι.map ((qcHom adjW ((pullQc (g ≫ f)).obj K)).map
      ((quasicoherentDerivedModulePullbackCompIso g f).hom.app E)) ≫ adjW.counit.app _ =
      adjW.counit.app _ ≫ ((sheafHom W).obj (op K')).map (c.hom.app E.obj) :=
    adjW.counit.naturality (((sheafHom W).obj (op K')).map (c.hom.app E.obj))
  have hB : (Dqc W).ι.map (qcHomMapLeft adjW
      ((quasicoherentDerivedModulePullbackCompIso g f).inv.app K)
        ((pullQc g).obj ((pullQc f).obj E))) ≫ adjW.counit.app _ =
      adjW.counit.app _ ≫ ((sheafHom W).map (c.inv.app K.obj).op).app _ :=
    adjW.counit.naturality (((sheafHom W).map (c.inv.app K.obj).op).app _)
  have hC := qcHomPullbackMap_comp_counit g adjY adjW ((pullQc f).obj K) ((pullQc f).obj E)
  have hD := congrArg (pull g).map (qcHomPullbackMap_comp_counit f adjX adjY K E)
  have hD' : (pull g).map ((Dqc Y).ι.map (qcHomPullbackMap f adjX adjY K E)) ≫
      (pull g).map (adjY.counit.app _) =
      (pull g).map ((pull f).map (adjX.counit.app (sheafHomObj K.obj E.obj))) ≫
        (pull g).map (sheafHomPullbackMap f K.obj E.obj) :=
    ((pull g).map_comp _ _).symm.trans (hD.trans ((pull g).map_comp _ _))
  have hE := c.inv.naturality (adjX.counit.app (sheafHomObj K.obj E.obj))
  exact comp_eq_of_comm₅ hA hB hC hD' hE.symm
    (smallEtaleDerivedPullbackSheafHomMap_comp g f K.obj E.obj).symm

/-- `𝐑𝓗om(-, E)` commutes with shifts, for a coherator which does. -/
instance instCommShiftQcHomFlip [QX.CommShift ℤ] (E : (Dqc X).FullSubcategory) :
    (qcHomFlip QX E).CommShift ℤ :=
  inferInstanceAs (((Dqc X).ι.op ⋙ (sheafHom X).flip.obj E.obj ⋙ QX).CommShift ℤ)

/-- **`𝐑𝓗om(-, E)` is a triangulated functor** ([Stacks, Tag 08JC]), for a triangulated
coherator. -/
instance instIsTriangulatedQcHomFlip [QX.CommShift ℤ] [QX.IsTriangulated]
    (E : (Dqc X).FullSubcategory) : (qcHomFlip QX E).IsTriangulated :=
  inferInstanceAs (((Dqc X).ι.op ⋙ (sheafHom X).flip.obj E.obj ⋙ QX).IsTriangulated)

end DCAG.AlgebraicSpace
