/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/HomSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.ModulesOnSites.Presheaf.RestrictScalarsCoextension
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf of homomorphisms out of a sheaf of algebras

## Main definitions

* `RingedSpaceModuleAdjunction.homSheafObj`: the sheaf of `𝒪₂`-modules `Hom_{𝒪₁}(𝒪₂, F)`, with
  sections over `U` the `𝒪₁|_U`-linear morphisms `𝒪₂|_U ⟶ F|_U`.
* `RingedSpaceModuleAdjunction.homSheaf`: the functor `F ↦ Hom_{𝒪₁}(𝒪₂, F)`.
* `RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction`: the functor `F ↦ Hom_{𝒪₁}(𝒪₂, F)` is
  right adjoint to the restriction of scalars.

## References

* [Stacks Project, Tag 0A6F](https://stacks.math.columbia.edu/tag/0A6F)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace RingedSpaceModuleAdjunction

/-- The isomorphism `CoextendScalars.overRestrictIso` is the identity on groups. -/
private theorem toPresheaf_map_overRestrictIso_hom {C : Type u} [Category.{u} C]
    {O : Cᵒᵖ ⥤ RingCat.{u}} (M : PresheafOfModules.{u} O) {U V : C} (g : V ⟶ U) :
    (PresheafOfModules.toPresheaf ((Over.forget V).op ⋙ O)).map
        (DCAG.PresheafOfModules.CoextendScalars.overRestrictIso V U g M).hom =
      𝟙 ((PresheafOfModules.toPresheaf ((Over.forget V).op ⋙ O)).obj
        (DCAG.PresheafOfModules.CoextendScalars.restrictToOver V M)) := by
  simp only [DCAG.PresheafOfModules.CoextendScalars.overRestrictIso, eqToIso.hom, eqToHom_map]
  exact eqToHom_refl _ _

/-- The inverse of `CoextendScalars.overRestrictIso` is the identity on groups. -/
private theorem toPresheaf_map_overRestrictIso_inv {C : Type u} [Category.{u} C]
    {O : Cᵒᵖ ⥤ RingCat.{u}} (M : PresheafOfModules.{u} O) {U V : C} (g : V ⟶ U) :
    (PresheafOfModules.toPresheaf ((Over.forget V).op ⋙ O)).map
        (DCAG.PresheafOfModules.CoextendScalars.overRestrictIso V U g M).inv =
      𝟙 ((PresheafOfModules.toPresheaf ((Over.forget V).op ⋙ O)).obj
        (DCAG.PresheafOfModules.CoextendScalars.restrictToOver V M)) := by
  simp only [DCAG.PresheafOfModules.CoextendScalars.overRestrictIso, eqToIso.inv, eqToHom_map]
  exact eqToHom_refl _ _

/-- The restriction maps of a presheaf of modules are semilinear. -/
@[sga "3 I 6.4" "more general"]
private theorem presheaf_map_smul {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{u} R) {Y Z : Cᵒᵖ} (f : Y ⟶ Z) (r : R.obj Y) (m : M.presheaf.obj Y) :
    M.presheaf.map f (r • m) = R.map f r • M.presheaf.map f m :=
  M.map_smul f r m

private noncomputable abbrev coextPresheafHom
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) :=
  CategoryTheory.presheafHom (DCAG.PresheafOfModules.CoextendScalars.O'asOModule α.hom).presheaf
    F.val.presheaf

private noncomputable def coextUnderlying
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) (U : C)
    (ψ : DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op U)) :
    (coextPresheafHom α F).obj (Opposite.op U) :=
  (PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ 𝒪₁.obj)).map ψ

/-- The morphism of presheaves of groups of a restriction is the restriction of that morphism. -/
private theorem coextUnderlying_restr
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U V : C} (g : V ⟶ U)
    (ψ : DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op U)) :
    (coextPresheafHom α F).map g.op (coextUnderlying α F U ψ) =
      coextUnderlying α F V (DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val g.op
        ψ) := by
  change Functor.whiskerLeft (Over.map g).op
      ((PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ 𝒪₁.obj)).map ψ) =
    (PresheafOfModules.toPresheaf ((Over.forget V).op ⋙ 𝒪₁.obj)).map
      ((DCAG.PresheafOfModules.CoextendScalars.overRestrictIso V U g
        (DCAG.PresheafOfModules.CoextendScalars.O'asOModule α.hom)).inv ≫
        (DCAG.PresheafOfModules.CoextendScalars.overRestrictFunctor V U g).map ψ ≫
          (DCAG.PresheafOfModules.CoextendScalars.overRestrictIso V U g F.val).hom)
  rw [Functor.map_comp, Functor.map_comp, toPresheaf_map_overRestrictIso_inv,
    toPresheaf_map_overRestrictIso_hom]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem coextRestrFun_comp
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U V W : C}
    (g : W ⟶ V) (f : V ⟶ U) (ψ : DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val
      (Opposite.op U)) :
    DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val (g ≫ f).op ψ =
      DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val g.op
        (DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val f.op ψ) := by
  apply (PresheafOfModules.toPresheaf ((Over.forget W).op ⋙ 𝒪₁.obj)).map_injective
  change coextUnderlying α F W
      (DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val (g ≫ f).op ψ) =
    coextUnderlying α F W
      (DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val g.op
        (DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val f.op ψ))
  rw [← coextUnderlying_restr α F (g ≫ f) ψ,
    ← coextUnderlying_restr α F g (DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom
      F.val f.op ψ),
    ← coextUnderlying_restr α F f ψ, op_comp, Functor.map_comp_apply]

private def coextCompatible
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C}
    (S : (J).Cover U)
    (φ : ∀ I : S.Arrow, DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op
      I.Y)) : Prop :=
  ∀ ⦃I₁ I₂ : S.Arrow⦄ (r : I₁.Relation I₂),
    DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val r.g₁.op (φ I₁) =
      DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val r.g₂.op (φ I₂)

private noncomputable def coextRestrictToCover
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C}
    (S : (J).Cover U)
    (ψ : DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op U)) :
    {φ : ∀ I : S.Arrow, DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op
      I.Y) //
      coextCompatible α F S φ} :=
  ⟨fun I ↦ DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val I.f.op ψ, by
    intro I₁ I₂ r
    rw [← coextRestrFun_comp α F r.g₁ I₁.f, ← coextRestrFun_comp α F r.g₂ I₂.f, r.w]⟩

private theorem coextUnderlyingCompatible
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C}
    (S : (J).Cover U)
    (φ : ∀ I : S.Arrow, DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op
      I.Y))
    (hφ : coextCompatible α F S φ) :
    Presieve.FamilyOfElements.Compatible
      (fun V f hf ↦ coextUnderlying α F V (φ ⟨V, f, hf⟩) :
        Presieve.FamilyOfElements (coextPresheafHom α F) (S : Sieve U).arrows) := by
  intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
  rw [coextUnderlying_restr, coextUnderlying_restr]
  exact congrArg (coextUnderlying α F W)
    (hφ (I₁ := ⟨V₁, f₁, hf₁⟩) (I₂ := ⟨V₂, f₂, hf₂⟩)
      (GrothendieckTopology.Cover.Arrow.Relation.mk W g₁ g₂ hcomm))

/-- The presheaf `coextPresheafHom α F` of homomorphisms of groups is a sheaf. -/
private theorem coextPresheafHom_isSheaf
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) :
    Presheaf.IsSheaf J (coextPresheafHom α F) :=
  Presheaf.IsSheaf.hom (DCAG.PresheafOfModules.CoextendScalars.O'asOModule α.hom).presheaf
    F.val.presheaf F.isSheaf

private noncomputable def coextGluedUnderlying
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C}
    (S : (J).Cover U)
    (φ : ∀ I : S.Arrow, DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op
      I.Y))
    (hφ : coextCompatible α F S φ) : (coextPresheafHom α F).obj (Opposite.op U) :=
  let fam : Presieve.FamilyOfElements (coextPresheafHom α F) (S : Sieve U).arrows :=
    fun V f hf ↦ coextUnderlying α F V (φ ⟨V, f, hf⟩)
  ((coextPresheafHom_isSheaf α F).isSheafFor _ S.2).amalgamate fam
    (coextUnderlyingCompatible α F S φ hφ)

private theorem coextGluedUnderlying_restr
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C}
    (S : (J).Cover U)
    (φ : ∀ I : S.Arrow, DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op
      I.Y))
    (hφ : coextCompatible α F S φ) (I : S.Arrow) :
    (coextPresheafHom α F).map I.f.op (coextGluedUnderlying α F S φ hφ) =
      coextUnderlying α F I.Y (φ I) := by
  exact ((coextPresheafHom_isSheaf α F).isSheafFor _ S.2).valid_glue (x := fun V f hf ↦
    coextUnderlying α F V (φ ⟨V, f, hf⟩)) (coextUnderlyingCompatible α F S φ hφ) I.f I.hf

/-- A morphism from a presheaf to a sheaf of groups that is linear on the members of a covering is
linear. -/
private theorem map_smul_of_cover {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{u}} {M N : PresheafOfModules.{u} R} (hN : Presheaf.IsSheaf J N.presheaf)
    (ψ : M.presheaf ⟶ N.presheaf) {W : C} (T : J.Cover W)
    (h : ∀ (Z : C) (g : Z ⟶ W), (T : Sieve W).arrows g →
      ∀ (r : R.obj (Opposite.op Z)) (m : M.presheaf.obj (Opposite.op Z)),
        ψ.app (Opposite.op Z) (r • m) = r • ψ.app (Opposite.op Z) m)
    (r : R.obj (Opposite.op W)) (m : M.presheaf.obj (Opposite.op W)) :
    ψ.app (Opposite.op W) (r • m) = r • ψ.app (Opposite.op W) m := by
  refine hN.isSeparated W T.1 T.2 _ _ fun Z g hg ↦ ?_
  rw [presheaf_map_smul N g.op r _, ← NatTrans.naturality_apply ψ g.op (r • m),
    ← NatTrans.naturality_apply ψ g.op m, presheaf_map_smul M g.op r m]
  exact h Z g hg _ _

/-- The glued morphism of presheaves of groups is that of `φ I` over the member `I` of the
covering. -/
private theorem coextGluedUnderlying_app
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C} (S : J.Cover U)
    (φ : ∀ I : S.Arrow, DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val
      (Opposite.op I.Y))
    (hφ : coextCompatible α F S φ) (Z : Over U) (hZ : (S : Sieve U).arrows Z.hom) :
    (coextGluedUnderlying α F S φ hφ).app (Opposite.op Z) =
      (coextUnderlying α F Z.left (φ ⟨Z.left, Z.hom, hZ⟩)).app
        (Opposite.op (Over.mk (𝟙 Z.left))) := by
  rw [← coextGluedUnderlying_restr α F S φ hφ ⟨Z.left, Z.hom, hZ⟩]
  exact (presheafHom_map_app
    (F := (DCAG.PresheafOfModules.CoextendScalars.O'asOModule α.hom).presheaf)
    (G := F.val.presheaf) (𝟙 Z.left) Z.hom Z.hom (Category.id_comp Z.hom)
    (coextGluedUnderlying α F S φ hφ)).symm

private noncomputable def coextGluedHom
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C}
    (S : (J).Cover U)
    (φ : ∀ I : S.Arrow, DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op
      I.Y))
    (hφ : coextCompatible α F S φ) :
    DCAG.PresheafOfModules.CoextendScalars.restrictToOver U
      (DCAG.PresheafOfModules.CoextendScalars.O'asOModule α.hom) ⟶
      DCAG.PresheafOfModules.CoextendScalars.restrictToOver U F.val :=
  PresheafOfModules.homMk (coextGluedUnderlying α F S φ hφ) (by
    rintro ⟨W⟩ r m
    refine map_smul_of_cover (J := J.over U)
      (M := DCAG.PresheafOfModules.CoextendScalars.restrictToOver U
        (DCAG.PresheafOfModules.CoextendScalars.O'asOModule α.hom))
      (N := DCAG.PresheafOfModules.CoextendScalars.restrictToOver U F.val)
      ((Over.forget U).op_comp_isSheaf_of_isSheaf
      (J.over U) J F.val.presheaf F.isSheaf) (coextGluedUnderlying α F S φ hφ)
      ⟨(Sieve.overEquiv W).symm ((S : Sieve U).pullback W.hom), by
        rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
        exact J.pullback_stable W.hom S.2⟩ (fun Z g hg r m ↦ ?_) r m
    have hZ : (S : Sieve U).arrows Z.hom := by
      have h : ((Sieve.overEquiv W).symm ((S : Sieve U).pullback W.hom)).arrows g := hg
      rwa [Sieve.overEquiv_symm_iff, Sieve.pullback_apply, Over.w g] at h
    rw [coextGluedUnderlying_app α F S φ hφ Z hZ]
    exact ((φ ⟨Z.left, Z.hom, hZ⟩).app (Opposite.op (Over.mk (𝟙 Z.left)))).hom.map_smul _ _)

private theorem coextRestr_gGlued
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C}
    (S : (J).Cover U)
    (φ : ∀ I : S.Arrow, DCAG.PresheafOfModules.CoextendScalars.coextSec α.hom F.val (Opposite.op
      I.Y))
    (hφ : coextCompatible α F S φ) (I : S.Arrow) :
    DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val I.f.op (coextGluedHom α F S φ
      hφ) = φ I := by
  apply (PresheafOfModules.toPresheaf ((Over.forget I.Y).op ⋙ 𝒪₁.obj)).map_injective
  change coextUnderlying α F I.Y
      (DCAG.PresheafOfModules.CoextendScalars.coextRestrFun α.hom F.val I.f.op (coextGluedHom α F
        S φ hφ)) =
    coextUnderlying α F I.Y (φ I)
  rw [← coextUnderlying_restr]
  exact coextGluedUnderlying_restr α F S φ hφ I

private theorem coextRestrictToCover_bijective
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) {U : C}
    (S : (J).Cover U) :
    Function.Bijective (coextRestrictToCover α F S) := by
  constructor
  · intro ψ ψ' hψ
    apply (PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ 𝒪₁.obj)).map_injective
    apply ((coextPresheafHom_isSheaf α F).isSheafFor S.1 S.2).isSeparatedFor.ext
    intro V f hf
    have hloc := congrFun (congrArg Subtype.val hψ) ⟨V, f, hf⟩
    change (coextPresheafHom α F).map f.op (coextUnderlying α F U ψ) =
      (coextPresheafHom α F).map f.op (coextUnderlying α F U ψ')
    rw [coextUnderlying_restr α F f ψ, coextUnderlying_restr α F f ψ']
    exact congrArg (coextUnderlying α F V) hloc
  · rintro ⟨φ, hφ⟩
    exact ⟨coextGluedHom α F S φ hφ, Subtype.ext (funext (coextRestr_gGlued α F S φ hφ))⟩

private theorem coextObj_isSheaf
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) :
    Presheaf.IsSheaf (J)
      (DCAG.PresheafOfModules.CoextendScalars.coextObj α.hom F.val).presheaf := by
  refine (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{u})).mpr
    ((isSheaf_iff_isSheaf_of_type J _).mpr fun U S hS x hx ↦ ?_)
  obtain ⟨t, ht, h⟩ := (coextRestrictToCover_bijective α F ⟨S, hS⟩).existsUnique
    ⟨fun I ↦ x I.f I.hf, fun I₁ I₂ r ↦ hx r.g₁ r.g₂ I₁.hf I₂.hf r.w⟩
  exact ⟨t, fun V f hf ↦ congrFun (congrArg Subtype.val ht) ⟨V, f, hf⟩,
    fun s hs ↦ h s (Subtype.ext (funext fun I ↦ hs I.f I.hf))⟩

/-- The sheaf of `𝒪₂`-modules `Hom_{𝒪₁}(𝒪₂, F)`, with sections over `U` the `𝒪₁|_U`-linear morphisms
`𝒪₂|_U ⟶ F|_U`. -/
noncomputable def homSheafObj
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) : SheafOfModules.{u} 𝒪₂ where
  val := DCAG.PresheafOfModules.CoextendScalars.coextObj α.hom F.val
  isSheaf := by
    exact coextObj_isSheaf α F

/-- The presheaf of modules of `homSheafObj`. -/
@[simp]
theorem homSheafObj_val
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) :
    (homSheafObj α F).val = DCAG.PresheafOfModules.CoextendScalars.coextObj α.hom F.val := rfl

/-- The sections of `homSheafObj` over `U`. -/
theorem homSheafObj_obj
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) (U : Cᵒᵖ) :
    (homSheafObj α F).val.obj U = DCAG.PresheafOfModules.CoextendScalars.coextObjModule α.hom
      F.val U := rfl

/-- The functor `F ↦ Hom_{𝒪₁}(𝒪₂, F)`. -/
@[stacks 0A6F "the functor"]
noncomputable def homSheaf
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) : SheafOfModules.{u} 𝒪₁ ⥤ SheafOfModules.{u} 𝒪₂ where
  obj F := homSheafObj α F
  map f := ⟨DCAG.PresheafOfModules.CoextendScalars.coextFunMap α.hom f.val⟩
  map_id F :=
    SheafOfModules.hom_ext (DCAG.PresheafOfModules.CoextendScalars.coextFunMap_id α.hom F.val)
  map_comp f g := SheafOfModules.hom_ext
    (DCAG.PresheafOfModules.CoextendScalars.coextFunMap_comp α.hom f.val g.val)

/-- The morphisms of modules over `𝒪₁` from the restriction of scalars of `G` to `F` are those over
`𝒪₂` from `G` to `Hom_{𝒪₁}(𝒪₂, F)`. -/
noncomputable def restrictScalarsHomEquiv
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}} (α : 𝒪₁ ⟶ 𝒪₂)
    (G : SheafOfModules.{u} 𝒪₂) (F : SheafOfModules.{u} 𝒪₁) :
    ((SheafOfModules.restrictScalars.{u} α).obj G ⟶ F) ≃ (G ⟶ (homSheaf α).obj F) where
  toFun f := ⟨DCAG.PresheafOfModules.CoextendScalars.homEquiv α.hom G.val F.val f.val⟩
  invFun f := ⟨(DCAG.PresheafOfModules.CoextendScalars.homEquiv α.hom G.val F.val).symm f.val⟩
  left_inv f := SheafOfModules.hom_ext
    ((DCAG.PresheafOfModules.CoextendScalars.homEquiv α.hom G.val F.val).left_inv f.val)
  right_inv f := SheafOfModules.hom_ext
    ((DCAG.PresheafOfModules.CoextendScalars.homEquiv α.hom G.val F.val).right_inv f.val)

/-- The functor `F ↦ Hom_{𝒪₁}(𝒪₂, F)` is right adjoint to the restriction of scalars. -/
@[stacks 0A6F "the bifunctorial Hom identification", sga "4 IV 14.5" "adjunction i_* ⊣ i^!"]
noncomputable def restrictScalarsHomAdjunction
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {𝒪₁ 𝒪₂ : CategoryTheory.Sheaf J RingCat.{u}}
    (α : 𝒪₁ ⟶ 𝒪₂) :
    SheafOfModules.restrictScalars.{u} α ⊣ homSheaf α :=
  Adjunction.mkOfHomEquiv
    { homEquiv := restrictScalarsHomEquiv α
      homEquiv_naturality_left_symm := by
        intro G G' γ F β
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.Hom.ext
        ext X g
        exact congrArg (DCAG.PresheafOfModules.CoextendScalars.invSecVal α.hom γ.val X)
          (CategoryTheory.comp_apply (F.val.app X) (β.val.app X) g)
      homEquiv_naturality_right := by
        intro G F F' f η
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.Hom.ext
        ext X g
        change DCAG.PresheafOfModules.CoextendScalars.fwdSec α.hom G.val F'.val (f.val ≫ η.val) X
          g =
          DCAG.PresheafOfModules.CoextendScalars.fwdSec α.hom G.val F.val f.val X g ≫
            (PresheafOfModules.pushforward₀ (Over.forget X.unop) 𝒪₁.obj).map η.val
        ext V a'
        simp only [DCAG.PresheafOfModules.CoextendScalars.fwdSec,
          DCAG.PresheafOfModules.CoextendScalars.fwdSecPresheaf,
            DCAG.PresheafOfModules.CoextendScalars.fwdSecApp,
          PresheafOfModules.comp_app, PresheafOfModules.homMk_app, AddCommGrpCat.ofHom]
        rfl }

end RingedSpaceModuleAdjunction

end
