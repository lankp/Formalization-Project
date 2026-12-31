/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/
EssentiallySmallInternalHomPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallTensorHomAdjunction
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Direct images of the internal Hom on essentially small ringed sites

Let `X` and `Y` be essentially small ringed sites, let `u : X.C ⥤ Y.C` be a continuous functor, and
let `F` be the direct image functor of modules for a morphism of the structure sheaves, with an
isomorphism `μ : F(A ⊗ B) ≅ F(A) ⊗ F(B)`. This file describes the morphism
`F(Hom(M, K)) ⟶ Hom(F(M), F(K))` on sections and gives a condition for it to be an isomorphism.

## Main definitions

* `AlgebraicGeometry.RingedSite.PushforwardTensorCompat`: `μ` sends `s ⊗ t` to `s ⊗ t`.
* `AlgebraicGeometry.RingedSite.PushforwardSliceUnique`: the morphisms `F(M)|_U ⟶ F(K)|_U` are the
  morphisms `M|_{u(U)} ⟶ K|_{u(U)}`.

## Main results

* `AlgebraicGeometry.RingedSite.pullbackHomMap_internalHomSheafSmall_section`: the morphism on
  sections.
* `AlgebraicGeometry.RingedSite.isIso_pullbackHomMap_internalHomSheafSmall`: under the two
  conditions it is an isomorphism.

## References

* [Stacks Project, Tag 08JF](https://stacks.math.columbia.edu/tag/08JF)
* [Stacks Project, Tag 03EO](https://stacks.math.columbia.edu/tag/03EO)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite MonoidalCategory
open DCAG.PresheafOfModules.InternalHom
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u v w

namespace AlgebraicGeometry.RingedSite

variable {X Y : RingedSite.{u, v, w}} [EssentiallySmall.{w} X.C] [EssentiallySmall.{w} Y.C]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {u : X.C ⥤ Y.C} [u.IsContinuous X.J Y.J]
  (φ : (ringSheaf X.O) ⟶
    (u.sheafPushforwardContinuous RingCat.{w} X.J Y.J).obj
      (ringSheaf Y.O))
  (μ : Functor.uncurry.obj (sheafTensor Y.O) ⋙
      SheafOfModules.pushforward.{w} φ ≅
    (SheafOfModules.pushforward.{w} φ).prod (SheafOfModules.pushforward.{w} φ) ⋙
      Functor.uncurry.obj (sheafTensor X.O))

/-- The isomorphism `μ : F(A ⊗ M) ≅ F(A) ⊗ F(M)` sends the section `s ⊗ t` to `s ⊗ t`. -/
structure PushforwardTensorCompat : Prop where
  tmul : ∀ (A M : SheafOfModules.{w} (ringSheaf Y.O)) (U : X.C)
      (s : (valOf X ((SheafOfModules.pushforward.{w} φ).obj A)).obj (op U))
      (t : (valOf X ((SheafOfModules.pushforward.{w} φ).obj M)).obj (op U)),
      ((μ.inv.app (A, M)).val.app (op U)).hom
          ((((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).unit.app
            ((valOf X ((SheafOfModules.pushforward.{w} φ).obj A) ⊗
              valOf X ((SheafOfModules.pushforward.{w} φ).obj M) :
                PresheafOfModules (DCAG.ringPresheaf X.O.obj)))).app (op U)).hom (s ⊗ₜ t)) =
        (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Y.O).unit.app
            ((valOf Y A ⊗ valOf Y M : PresheafOfModules (DCAG.ringPresheaf Y.O.obj)))).app
              (op (u.obj U))).hom (s ⊗ₜ t)

/-- Every morphism `F(M)|_U ⟶ F(K)|_U` is given on sections by a unique morphism
`M|_{u(U)} ⟶ K|_{u(U)}`. -/
structure PushforwardSliceUnique : Prop where
  existsUnique : ∀ (U : X.C) (M K : SheafOfModules.{w} (ringSheaf Y.O))
      (ψ : (restrFun X.O.obj U).obj (valOf X ((SheafOfModules.pushforward.{w} φ).obj M)) ⟶
        (restrFun X.O.obj U).obj (valOf X ((SheafOfModules.pushforward.{w} φ).obj K))),
      ∃! α : (restrFun Y.O.obj (u.obj U)).obj (valOf Y M) ⟶
          (restrFun Y.O.obj (u.obj U)).obj (valOf Y K),
        ∀ {T : X.C} (q : T ⟶ U)
          (y : (valOf X ((SheafOfModules.pushforward.{w} φ).obj M)).obj (op T)),
          sectionOfRestr X.O.obj (valOf X ((SheafOfModules.pushforward.{w} φ).obj K))
              U q
              ((ψ.app (op (Over.mk q))).hom
                (restrSection X.O.obj
                  (valOf X ((SheafOfModules.pushforward.{w} φ).obj M)) U q y)) =
            sectionOfRestr Y.O.obj (valOf Y K) (u.obj U) (u.map q)
              ((α.app (op (Over.mk (u.map q)))).hom
                (restrSection Y.O.obj (valOf Y M) (u.obj U) (u.map q) y))

/-- Suppose that `μ` sends `s ⊗ t` to `s ⊗ t`. Then `F(Hom(M, K)) ⟶ Hom(F(M), F(K))` sends a section
over `U`, a morphism `z : M|_{u(U)} ⟶ K|_{u(U)}`, to the morphism whose component at `q : T ⟶ U` is
the component of `z` at `u(q)`. -/
theorem pullbackHomMap_internalHomSheafSmall_section
    (hμ : PushforwardTensorCompat φ μ)
    (M K : SheafOfModules.{w} (ringSheaf Y.O)) (U : X.C)
    (z : (valOf X ((SheafOfModules.pushforward.{w} φ).obj
      (internalHomSheafSmall Y M K))).obj (op U))
    {T : X.C} (q : T ⟶ U) (y : (valOf X ((SheafOfModules.pushforward.{w} φ).obj M)).obj (op T)) :
    sectionOfRestr X.O.obj (valOf X ((SheafOfModules.pushforward.{w} φ).obj K)) U q
        (((internalHomSheafSmallSectionEquiv X ((SheafOfModules.pushforward.{w} φ).obj M)
          ((SheafOfModules.pushforward.{w} φ).obj K) U
          (internalHomSheafSmallApplyLinear X
            ((SheafOfModules.pushforward.{w} φ).obj (internalHomSheafSmall Y M K))
            ((SheafOfModules.pushforward.{w} φ).obj M) ((SheafOfModules.pushforward.{w} φ).obj K)
            (PullbackInternalHom.pullbackHomMap
              (sheafTensor.{_, _, _, w, w} Y.O)
              (sheafTensor X.O) μ
              (internalHomSheafSmallBifunctor Y) (internalHomSheafSmallBifunctor X)
              (fun P ↦ internalHomSheafSmallAdjunction Y P)
              (fun P ↦ internalHomSheafSmallAdjunction X P) M K) U z)).app
            (op (Over.mk q))).hom
          (restrSection X.O.obj (valOf X ((SheafOfModules.pushforward.{w} φ).obj M))
            U q y)) =
      sectionOfRestr Y.O.obj (valOf Y K) (u.obj U) (u.map q)
        (((internalHomSheafSmallSectionEquiv Y M K (u.obj U) z).app
            (op (Over.mk (u.map q)))).hom
          (restrSection Y.O.obj (valOf Y M) (u.obj U) (u.map q) y)) := by
  refine (internalHomSheafSmallAdjunction_homEquiv_app X
    ((SheafOfModules.pushforward.{w} φ).obj (internalHomSheafSmall Y M K))
    ((SheafOfModules.pushforward.{w} φ).obj M) ((SheafOfModules.pushforward.{w} φ).obj K)
    (μ.inv.app (internalHomSheafSmall Y M K, M) ≫
      (SheafOfModules.pushforward.{w} φ).map ((internalHomSheafSmallAdjunction Y M).counit.app K))
    U z q y).trans ?_
  refine (congrArg (fun x ↦ ((((internalHomSheafSmallAdjunction Y M).counit.app K).val.app
      (op (u.obj T))).hom x)) (hμ.tmul (internalHomSheafSmall Y M K) M T _ y)).trans ?_
  refine (internalHomSheafSmallAdjunction_counit_app_val_app Y M K (u.obj T) _ y).trans ?_
  refine (congrArg (fun α ↦ sectionOfRestr Y.O.obj (valOf Y K) (u.obj T) (𝟙 (u.obj T))
      ((α.app (op (Over.mk (𝟙 (u.obj T))))).hom
        (restrSection Y.O.obj (valOf Y M) (u.obj T) (𝟙 (u.obj T)) y)))
    (internalHomSheafSmallSectionEquiv_restrict Y M K (u.map q) z)).trans ?_
  refine (homRestr_section Y.O.obj (valOf Y M) (valOf Y K) (u.map q) _ (𝟙 _) y).trans ?_
  have key : ∀ (h : u.obj T ⟶ u.obj U) (_ : 𝟙 (u.obj T) ≫ u.map q = h),
      sectionOfRestr Y.O.obj (valOf Y K) (u.obj U) (𝟙 (u.obj T) ≫ u.map q)
        (((internalHomSheafSmallSectionEquiv Y M K (u.obj U) z).app
            (op (Over.mk (𝟙 (u.obj T) ≫ u.map q)))).hom
          (restrSection Y.O.obj (valOf Y M) (u.obj U) (𝟙 (u.obj T) ≫ u.map q) y)) =
      sectionOfRestr Y.O.obj (valOf Y K) (u.obj U) h
        (((internalHomSheafSmallSectionEquiv Y M K (u.obj U) z).app
            (op (Over.mk h))).hom
          (restrSection Y.O.obj (valOf Y M) (u.obj U) h y)) := by
    intro h e
    subst e
    rfl
  exact key _ (Category.id_comp _)

/-- A morphism `F|_U ⟶ G|_U` of presheaves of modules is determined by its values on the sections
over the objects over `U`. -/
private lemma restrFun_hom_ext {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w})
    (F G : PresheafOfModules.{w} (DCAG.ringPresheaf O)) (U : C)
    {ψ₁ ψ₂ : (restrFun O U).obj F ⟶ (restrFun O U).obj G}
    (h : ∀ {T : C} (q : T ⟶ U) (y : F.obj (op T)),
      sectionOfRestr O G U q
          ((ψ₁.app (op (Over.mk q))).hom (restrSection O F U q y)) =
        sectionOfRestr O G U q
          ((ψ₂.app (op (Over.mk q))).hom (restrSection O F U q y))) :
    ψ₁ = ψ₂ :=
  PresheafOfModules.hom_ext fun ⟨W⟩ ↦ ModuleCat.hom_ext (LinearMap.ext (h W.hom))

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Let `g : F(Hom(M, K)) ⟶ Hom(F(M), F(K))` be given on sections by the restriction of morphisms
along `u`. If the morphisms `F(M)|_U ⟶ F(K)|_U` are the morphisms `M|_{u(U)} ⟶ K|_{u(U)}`, then `g`
is bijective on sections. -/
private lemma bijective_app_of_pushforwardSliceUnique (hslice : PushforwardSliceUnique φ)
    (M K : SheafOfModules.{w} (ringSheaf Y.O))
    (g : (SheafOfModules.pushforward.{w} φ).obj (internalHomSheafSmall Y M K) ⟶
      internalHomSheafSmall X ((SheafOfModules.pushforward.{w} φ).obj M)
        ((SheafOfModules.pushforward.{w} φ).obj K)) (U : X.C)
    (hg : ∀ (z : (valOf X ((SheafOfModules.pushforward.{w} φ).obj
          (internalHomSheafSmall Y M K))).obj (op U)) {T : X.C} (q : T ⟶ U)
        (y : (valOf X ((SheafOfModules.pushforward.{w} φ).obj M)).obj (op T)),
      sectionOfRestr X.O.obj (valOf X ((SheafOfModules.pushforward.{w} φ).obj K)) U q
          (((internalHomSheafSmallSectionEquiv X _ _ U
            (internalHomSheafSmallApplyLinear X _ _ _ g U z)).app (op (Over.mk q))).hom
              (restrSection X.O.obj
                (valOf X ((SheafOfModules.pushforward.{w} φ).obj M)) U q y)) =
        sectionOfRestr Y.O.obj (valOf Y K) (u.obj U) (u.map q)
          (((internalHomSheafSmallSectionEquiv Y M K (u.obj U) z).app
              (op (Over.mk (u.map q)))).hom
            (restrSection Y.O.obj (valOf Y M) (u.obj U) (u.map q) y))) :
    Function.Bijective (g.val.app (op U)) := by
  let ε := internalHomSheafSmallSectionEquiv Y M K (u.obj U)
  let ε' := internalHomSheafSmallSectionEquiv X ((SheafOfModules.pushforward.{w} φ).obj M)
    ((SheafOfModules.pushforward.{w} φ).obj K) U
  refine ⟨fun z z' h ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨α, -, hα⟩ := hslice.existsUnique U M K (ε' ((g.val.app (op U)).hom z))
    refine ε.injective ((hα _ (hg z)).trans (hα _ fun q y ↦ ?_).symm)
    exact (congrArg (fun β ↦ sectionOfRestr X.O.obj _ U q
      ((β.app (op (Over.mk q))).hom (restrSection X.O.obj _ U q y)))
        (congrArg ε' h)).trans (hg z' q y)
  · obtain ⟨α, hα, -⟩ := hslice.existsUnique U M K (ε' s)
    refine ⟨ε.symm α, ε'.injective (restrFun_hom_ext _ _ _ _ fun q y ↦ ?_)⟩
    refine (hg (ε.symm α) q y).trans (Eq.trans ?_ (hα q y).symm)
    exact congrArg (fun β ↦ sectionOfRestr Y.O.obj (valOf Y K) (u.obj U) (u.map q)
      ((β.app (op (Over.mk (u.map q)))).hom
        (restrSection Y.O.obj (valOf Y M) (u.obj U) (u.map q) y)))
          (ε.apply_symm_apply α)

/-- Suppose that `μ` sends `s ⊗ t` to `s ⊗ t` and that the morphisms `F(M)|_U ⟶ F(K)|_U` are the
morphisms `M|_{u(U)} ⟶ K|_{u(U)}`. Then `F(Hom(M, K)) ⟶ Hom(F(M), F(K))` is an isomorphism. -/
theorem isIso_pullbackHomMap_internalHomSheafSmall
    (hμ : PushforwardTensorCompat φ μ)
    (hslice : PushforwardSliceUnique φ)
    (M K : SheafOfModules.{w} (ringSheaf Y.O)) :
    IsIso (PullbackInternalHom.pullbackHomMap (sheafTensor Y.O)
      (sheafTensor X.O) μ
      (internalHomSheafSmallBifunctor Y) (internalHomSheafSmallBifunctor X)
      (fun P ↦ internalHomSheafSmallAdjunction Y P)
      (fun P ↦ internalHomSheafSmallAdjunction X P) M K) := by
  set g := PullbackInternalHom.pullbackHomMap (sheafTensor.{_, _, _, w, w} Y.O) (sheafTensor X.O) μ
      (internalHomSheafSmallBifunctor Y) (internalHomSheafSmallBifunctor X)
      (fun P ↦ internalHomSheafSmallAdjunction Y P)
      (fun P ↦ internalHomSheafSmallAdjunction X P) M K
  have (V : X.Cᵒᵖ) : IsIso (g.val.app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_app_of_pushforwardSliceUnique φ hslice M K g V.unop
        (pullbackHomMap_internalHomSheafSmall_section φ μ hμ M K V.unop))
  have : IsIso ((SheafOfModules.forget _).map g) :=
    (PresheafOfModules.isoMk (fun V ↦ asIso (g.val.app V))
      (fun _ _ f ↦ g.val.naturality f)).isIso_hom
  exact isIso_of_reflects_iso g (SheafOfModules.forget _)

end AlgebraicGeometry.RingedSite

end
