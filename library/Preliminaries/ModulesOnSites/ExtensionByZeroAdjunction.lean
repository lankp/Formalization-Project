/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Preliminaries.Tags.StacksAttribute

/-!
# The direct sum formula for extension by zero

Let `(C, O)` be a ringed site and `U` an object of `C`. The extension by zero `j_{U!} G` of a sheaf
of modules on `C/U` is the sheafification of the presheaf with sections `⨁_{φ : V ⟶ U} G(φ)` over
`V`.

## Main definitions

* `DCAG.Sites.ExtensionByZero.directSumPresheaf`: the presheaf with these direct sums as sections.

## Main results

* `DCAG.Sites.ExtensionByZero.directSumPresheafIso`: it is the presheaf-level pullback along
  `Over.forget U`.
* `DCAG.Sites.ExtensionByZero.extensionByZeroPresheafSectionIso`: the direct sum formula for the
  sections.
* `DCAG.Sites.ExtensionByZero.extensionByZeroPresheafSectionIso_inv_ι`: on each summand it is the
  unit of the adjunction.

## Implementation notes

The functor `j_{U!}` is `SheafOfModules.pullback` along `Over.forget U`. The families of summands
are indexed by objects of `Cᵒᵖ`, so that their coproducts lie in the category `ModuleCat (S.obj X)`
of the sections of a presheaf of modules.

## References

* [Stacks Project, Tag 03DI](https://stacks.math.columbia.edu/tag/03DI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero

universe u c

add_to_stacks 03DI "extension-by-zero functor" SheafOfModules.pullback
add_to_sga "3 I 4.6.1" "more general" SheafOfModules.pullback
add_to_sga "3 III 0.1.4" "more general" SheafOfModules.pullback
add_to_sga "4 VI 8.7.1" "partial" SheafOfModules.pullback
add_to_sga "4 XVII 4.1" SheafOfModules.pullback
add_to_sga "7 XIV 4.5" "more general" SheafOfModules.pullback
add_to_ega "IV 11.9.16" "more general" SheafOfModules.pullback
add_to_ega "IV 2.5.1" "partial" SheafOfModules.pullback
add_to_ega "IV 4.8.2" "more general" SheafOfModules.pullback
add_to_ega "IV 9.4.9" SheafOfModules.pullback
add_to_stacks 03DI "adjunction" SheafOfModules.pullbackPushforwardAdjunction
add_to_sga "3 VIIA 1.3" "more general" SheafOfModules.pullbackPushforwardAdjunction
add_to_stacks 03DI "sheafification" SheafOfModules.pullbackIso

section Presheaf

variable {C : Type c} [Category.{u} C] (U : C) (S : Cᵒᵖ ⥤ RingCat.{u})

/-- The modules `G(φ)`, for `φ : X ⟶ U`. -/
abbrev presheafSummands (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)) (X : Cᵒᵖ) :
    (X.unop ⟶ U) → ModuleCat (S.obj X) :=
  fun φ => G.obj (op (Over.mk φ))

/-- The restriction map of `G` from `G(φ)` to `G(f ≫ φ)`. -/
noncomputable def summandRestriction (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (φ : X.unop ⟶ U) :
    presheafSummands U S G X φ ⟶
      (ModuleCat.restrictScalars (S.map f).hom).obj
        (presheafSummands U S G Y (f.unop ≫ φ)) :=
  G.map (Over.homMk f.unop : Over.mk (f.unop ≫ φ) ⟶ Over.mk φ).op

/-- The restriction map of `directSumPresheaf` along `f`: it sends the summand of `φ` to that of `f
≫ φ` by the restriction map of `G`. -/
noncomputable def presheafRestriction (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (∐ presheafSummands U S G X) ⟶
      (ModuleCat.restrictScalars (S.map f).hom).obj (∐ presheafSummands U S G Y) :=
  Sigma.desc fun φ =>
    summandRestriction U S G f φ ≫
      (ModuleCat.restrictScalars (S.map f).hom).map
        (Sigma.ι (presheafSummands U S G Y) (f.unop ≫ φ))

/-- The map `presheafRestriction` on the summand of `φ`. -/
@[reassoc]
lemma ι_comp_presheafRestriction (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (φ : X.unop ⟶ U) :
    Sigma.ι (presheafSummands U S G X) φ ≫ presheafRestriction U S G f =
      summandRestriction U S G f φ ≫
        (ModuleCat.restrictScalars (S.map f).hom).map
          (Sigma.ι (presheafSummands U S G Y) (f.unop ≫ φ)) :=
  Sigma.ι_comp_desc _ _

/-- The map `presheafRestriction` on an element of the summand of `φ`. -/
@[simp]
lemma presheafRestriction_ι_apply
    (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (φ : X.unop ⟶ U) (ψ : Y.unop ⟶ U)
    (h : f.unop ≫ φ = ψ) (x : G.obj (op (Over.mk φ))) :
    presheafRestriction U S G f (Sigma.ι (presheafSummands U S G X) φ x) =
      Sigma.ι (presheafSummands U S G Y) ψ
        (G.restrictₛₗ (Over.homMk f.unop h : Over.mk ψ ⟶ Over.mk φ).op x) := by
  subst ψ
  exact congrArg (fun k => k x) (ι_comp_presheafRestriction U S G f φ)

/-- The presheaf of modules with sections `⨁_{φ : V ⟶ U} G(φ)`. -/
noncomputable def directSumPresheaf (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)) :
    PresheafOfModules.{u} S where
  obj X := ∐ presheafSummands U S G X
  map f := presheafRestriction U S G f
  map_id X := by
    apply Sigma.hom_ext; intro φ; ext x
    change presheafRestriction U S G (𝟙 X) (Sigma.ι (presheafSummands U S G X) φ x) =
      Sigma.ι (presheafSummands U S G X) φ x
    rw [presheafRestriction_ι_apply U S G (𝟙 X) φ φ (Category.id_comp φ)]
    change Sigma.ι (presheafSummands U S G X) φ (G.map (𝟙 _) x) = _
    simp
  map_comp {X Y Z} f g := by
    apply Sigma.hom_ext; intro φ; ext x
    change presheafRestriction U S G (f ≫ g)
        (Sigma.ι (presheafSummands U S G X) φ x) =
      presheafRestriction U S G g
        (presheafRestriction U S G f (Sigma.ι (presheafSummands U S G X) φ x))
    rw [presheafRestriction_ι_apply U S G (f ≫ g) φ (g.unop ≫ f.unop ≫ φ)
      (Category.assoc _ _ _), presheafRestriction_ι_apply U S G f φ (f.unop ≫ φ) rfl,
      presheafRestriction_ι_apply U S G g (f.unop ≫ φ) (g.unop ≫ f.unop ≫ φ) rfl]
    change @Eq (↑(∐ presheafSummands U S G Z)) _ _
    exact congrArg
      (fun t : G.obj (op (Over.mk (g.unop ≫ f.unop ≫ φ))) =>
        Sigma.ι (presheafSummands U S G Z) (g.unop ≫ f.unop ≫ φ) t)
      (G.map_comp_apply
        (Over.homMk f.unop : Over.mk (f.unop ≫ φ) ⟶ Over.mk φ).op
        (Over.homMk g.unop : Over.mk (g.unop ≫ f.unop ≫ φ) ⟶
          Over.mk (f.unop ≫ φ)).op x)

/-- Restriction of presheaves of modules along `Over.forget U`. -/
noncomputable abbrev restrictionFunctor :
    PresheafOfModules.{u} S ⥤ PresheafOfModules.{u} ((Over.forget U).op ⋙ S) :=
  PresheafOfModules.pushforward (F := Over.forget U)
    (𝟙 ((Over.forget U).op ⋙ S))

/-- The component `G(φ) ⟶ H(X)` of a morphism from `G` to the restriction of `H`. -/
noncomputable def descComponent {G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)}
    {H : PresheafOfModules.{u} S} (α : G ⟶ (restrictionFunctor U S).obj H) (X : Cᵒᵖ)
    (φ : X.unop ⟶ U) : presheafSummands U S G X φ ⟶ H.obj X :=
  α.app (op (Over.mk φ))

/-- The morphism from `G` to the restriction of `directSumPresheaf G`, the inclusion of the summand
of `φ` at `φ`. -/
noncomputable def directSumInclusion (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)) :
    G ⟶ (restrictionFunctor U S).obj (directSumPresheaf U S G) where
  app X := Sigma.ι (presheafSummands U S G (op X.unop.left)) X.unop.hom
  naturality {X Y} f := by
    ext x
    change Sigma.ι (presheafSummands U S G (op Y.unop.left)) Y.unop.hom (G.restrictₛₗ f x) =
      presheafRestriction U S G f.unop.left.op
        (Sigma.ι (presheafSummands U S G (op X.unop.left)) X.unop.hom x)
    exact (presheafRestriction_ι_apply U S G f.unop.left.op X.unop.hom Y.unop.hom (Over.w f.unop)
      x).symm

/-- The maps `⨁_φ G(φ) ⟶ H(X)` induced by `α` commute with the restriction maps. -/
lemma presheafRestriction_comp_desc
    {G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)} {H : PresheafOfModules.{u} S}
    (α : G ⟶ (restrictionFunctor U S).obj H) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    presheafRestriction U S G f ≫
        (ModuleCat.restrictScalars (S.map f).hom).map (Sigma.desc (descComponent U S α Y)) =
      Sigma.desc (descComponent U S α X) ≫ H.map f := by
  apply Sigma.hom_ext; intro φ
  rw [ι_comp_presheafRestriction_assoc, ← Functor.map_comp, Sigma.ι_comp_desc,
    Sigma.ι_comp_desc_assoc]
  exact α.naturality _

/-- The morphism `directSumPresheaf G ⟶ H` that corresponds to a morphism from `G` to the
restriction of `H`. -/
noncomputable def directSumDesc
    {G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)} {H : PresheafOfModules.{u} S}
    (α : G ⟶ (restrictionFunctor U S).obj H) : directSumPresheaf U S G ⟶ H where
  app X := Sigma.desc (descComponent U S α X)
  naturality {_ _} f := presheafRestriction_comp_desc U S α f

variable [(PresheafOfModules.pushforward.{u} (F := Over.forget U)
  (𝟙 ((Over.forget U).op ⋙ S))).IsRightAdjoint]

/-- The adjunction between extension by zero and restriction of presheaves of modules. -/
noncomputable abbrev restrictionAdjunction :=
  PresheafOfModules.pullbackPushforwardAdjunction.{u} (F := Over.forget U)
    (R := S) (S := (Over.forget U).op ⋙ S) (𝟙 ((Over.forget U).op ⋙ S))

/-- The morphism from the direct sum presheaf to the pullback of `G`, induced by the unit of the
adjunction. -/
noncomputable def directSumComparison (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)) :
    directSumPresheaf U S G ⟶ (PresheafOfModules.pullback
      (F := Over.forget U) (𝟙 ((Over.forget U).op ⋙ S))).obj G :=
  directSumDesc U S ((restrictionAdjunction U S).unit.app G)

/-- The morphism from the pullback of `G` to the direct sum presheaf, induced by
`directSumInclusion`. -/
noncomputable def directSumComparisonInv
    (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)) :
    (PresheafOfModules.pullback
      (F := Over.forget U) (𝟙 ((Over.forget U).op ⋙ S))).obj G ⟶ directSumPresheaf U S G :=
  ((restrictionAdjunction U S).homEquiv G (directSumPresheaf U S G)).symm
    (directSumInclusion U S G)

/-- The direct sum presheaf is the pullback of `G` along `Over.forget U`. -/
noncomputable def directSumPresheafIso
    (G : PresheafOfModules.{u} ((Over.forget U).op ⋙ S)) :
    directSumPresheaf U S G ≅ (PresheafOfModules.pullback
      (F := Over.forget U) (𝟙 ((Over.forget U).op ⋙ S))).obj G where
  hom := directSumComparison U S G
  inv := directSumComparisonInv U S G
  hom_inv_id := by
    apply PresheafOfModules.hom_ext; intro X; apply Sigma.hom_ext; intro φ
    change Sigma.ι (presheafSummands U S G X) φ ≫
      Sigma.desc (descComponent U S ((restrictionAdjunction U S).unit.app G) X) ≫
        (directSumComparisonInv U S G).app X =
      Sigma.ι (presheafSummands U S G X) φ ≫ 𝟙 _
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    exact congrArg (fun β => β.app (op (Over.mk φ)))
      (((restrictionAdjunction U S).homEquiv_unit G _
          (directSumComparisonInv U S G)).symm.trans
        (Equiv.apply_symm_apply _ _))
  inv_hom_id := by
    apply ((restrictionAdjunction U S).homEquiv G _).injective
    rw [(restrictionAdjunction U S).homEquiv_naturality_right]
    change ((restrictionAdjunction U S).homEquiv G (directSumPresheaf U S G))
      (((restrictionAdjunction U S).homEquiv G (directSumPresheaf U S G)).symm
        (directSumInclusion U S G)) ≫
        (restrictionFunctor U S).map (directSumComparison U S G) = _
    rw [Equiv.apply_symm_apply, (restrictionAdjunction U S).homEquiv_id]
    exact PresheafOfModules.hom_ext fun X =>
      Sigma.ι_comp_desc (descComponent U S ((restrictionAdjunction U S).unit.app G)
        (op X.unop.left)) X.unop.hom

end Presheaf

section Sheaf

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  (R : Sheaf J RingCat.{u}) (U : C)

/-- Restriction of presheaves of modules over the underlying presheaf of `R` has a left adjoint. -/
instance presheafRestrictionIsRightAdjoint :
    (PresheafOfModules.pushforward.{u} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).IsRightAdjoint :=
  PresheafOfModules.instIsRightAdjointPushforward _

/-- The modules `G(φ)`, for `φ : V ⟶ U` and a sheaf of modules `G`. -/
abbrev extensionByZeroSummands (G : SheafOfModules.{u} (R.over U)) (V : C) :
    (V ⟶ U) → ModuleCat (R.obj.obj (op V)) :=
  fun φ => G.val.obj (op (Over.mk φ))

/-- The sections over `V` of the presheaf-level pullback of `G` are `⨁_{φ : V ⟶ U} G(φ)`. -/
@[stacks 03DI "direct-sum formula"]
noncomputable def extensionByZeroPresheafSectionIso
    (G : SheafOfModules.{u} (R.over U)) (V : C) :
    ((PresheafOfModules.pullback.{u} (F := Over.forget U) (R := R.obj)
      (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).obj G.val).obj (op V) ≅
      (∐ extensionByZeroSummands J R U G V) := by
  let comparison : (∐ extensionByZeroSummands J R U G V) ⟶
      ((PresheafOfModules.pullback.{u} (F := Over.forget U) (R := R.obj)
        (S := (R.over U).obj) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).obj
          G.val).obj (op V) :=
    Sigma.desc fun φ =>
      (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
        (F := Over.forget U) (R := R.obj) (S := (R.over U).obj)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).unit.app G.val).app
          (op (Over.mk φ)))
  haveI : IsIso comparison := by
    change IsIso (((PresheafOfModules.evaluation R.obj (op V)).mapIso
      (directSumPresheafIso U R.obj G.val)).hom)
    infer_instance
  exact (asIso comparison).symm

/-- On the summand of `φ`, the inverse of `extensionByZeroPresheafSectionIso` is the unit of the
adjunction at `φ`. The equality is heterogeneous, since the two rings of sections are equal by
definition only. -/
@[stacks 03DI "canonical direct-sum comparison"]
theorem extensionByZeroPresheafSectionIso_inv_ι
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G : SheafOfModules.{u} (R.over U)) (V : C) (φ : V ⟶ U) :
    HEq (Limits.Sigma.ι (extensionByZeroSummands J R U G V) φ ≫
      (extensionByZeroPresheafSectionIso J R U G V).inv)
    (((PresheafOfModules.pullbackPushforwardAdjunction.{u}
      (F := Over.forget U) (R := R.obj) (S := (R.over U).obj)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)).hom).unit.app G.val).app
        (op (Over.mk φ))) :=
  heq_of_eq <| Sigma.ι_comp_desc (f := extensionByZeroSummands J R U G V)
    (P := ((PresheafOfModules.pullback (F := Over.forget U)
      (𝟙 ((Over.forget U).op ⋙ R.obj))).obj G.val).obj (op V))
    (fun ψ => ((restrictionAdjunction U R.obj).unit.app G.val).app
      (op (Over.mk ψ))) φ

end Sheaf

end DCAG.Sites.ExtensionByZero
