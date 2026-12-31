/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/SectionPullbackInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Descent.QuasiCoherent.DescentData

/-!
# Homomorphisms of invertible modules along a section

## Main results

* `DCAG.Picard.bijective_modulePullback_map_unit`: if `𝒪_Y ⟶ f_* 𝒪_X` is an isomorphism, then `f^*`
  is bijective on the endomorphisms of `𝒪_Y`.
* `DCAG.Picard.bijective_sectionPullback_map_end`: if `𝒪_S ⟶ p_* 𝒪_X` is an isomorphism, then `σ^*`
  is bijective on the endomorphisms of an invertible module for a section `σ` of `p`.
* `DCAG.Picard.bijective_sectionPullback_map`: if `𝒪_S ⟶ p_* 𝒪_X` is an isomorphism, then `σ^*` is
  bijective on `Hom(L, M)` for isomorphic invertible modules `L` and `M` and a section `σ` of `p`.

## References

* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Picard

/-! ### Transport of bijectivity of the action of a functor on homomorphisms -/

/-- A functor isomorphic to one that is bijective on `Hom(A, B)` is bijective on it. -/
private theorem bijective_map_of_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (e : F ≅ G) (A B : C)
    (h : Function.Bijective (G.map : (A ⟶ B) → (G.obj A ⟶ G.obj B))) :
    Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
  have heq : (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) =
      (Iso.homCongr (e.app A).symm (e.app B).symm) ∘ G.map := by
    funext a
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom]
    change F.map a = e.hom.app A ≫ G.map a ≫ e.inv.app B
    rw [← e.hom.naturality_assoc]
    simp
  rw [heq]
  exact (Iso.homCongr (e.app A).symm (e.app B).symm).bijective.comp h

/-- If a functor is bijective on `End(L)`, then it is so on `End(M)` for `M ≅ L`. -/
private theorem bijective_map_end_of_iso {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {L M : C} (e : L ≅ M)
    (h : Function.Bijective (F.map : (L ⟶ L) → (F.obj L ⟶ F.obj L))) :
    Function.Bijective (F.map : (M ⟶ M) → (F.obj M ⟶ F.obj M)) := by
  have heq : (F.map : (M ⟶ M) → (F.obj M ⟶ F.obj M)) =
      (Iso.homCongr (F.mapIso e) (F.mapIso e)) ∘ F.map ∘ (Iso.homCongr e.symm e.symm) := by
    funext a
    simp [Iso.homCongr_apply]
  rw [heq]
  exact (Iso.homCongr (F.mapIso e) (F.mapIso e)).bijective.comp
    (h.comp (Iso.homCongr e.symm e.symm).bijective)

/-- If `F` is bijective on `Hom(A, B)` and `F ⋙ G` is the identity, then `G` is bijective on `Hom(F
A, F B)`. -/
private theorem bijective_map_of_retraction {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (G : D ⥤ C) (e : F ⋙ G ≅ 𝟭 C) (A B : C)
    (h : Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B))) :
    Function.Bijective (G.map : (F.obj A ⟶ F.obj B) → (G.obj (F.obj A) ⟶ G.obj (F.obj B))) := by
  have hcomp : Function.Bijective ((F ⋙ G).map :
      (A ⟶ B) → (G.obj (F.obj A) ⟶ G.obj (F.obj B))) :=
    bijective_map_of_natIso e A B Function.bijective_id
  exact (Function.Bijective.of_comp_iff _ h).mp hcomp

/-- Let `T` be fully faithful and commute with `F`.  If `F` is bijective on `Hom(A, B)`, then it is
so on `Hom(T A, T B)`. -/
private theorem bijective_map_of_tensor_comparison {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (T : C ⥤ C) (U : D ⥤ D) (hT : T.FullyFaithful) (hU : U.FullyFaithful)
    (e : T ⋙ F ≅ F ⋙ U) (A B : C)
    (h : Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B))) :
    Function.Bijective (F.map : (T.obj A ⟶ T.obj B) → (F.obj (T.obj A) ⟶ F.obj (T.obj B))) := by
  have hcomp : Function.Bijective ((T ⋙ F).map : (A ⟶ B) → _) :=
    bijective_map_of_natIso e A B ((hU.map_bijective _ _).comp h)
  exact (Function.Bijective.of_comp_iff _ (hT.map_bijective A B)).mp hcomp

/-- An equivalence of categories is fully faithful. -/
private def fullyFaithfulOfIsEquivalence {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    (h : F.IsEquivalence) : F.FullyFaithful :=
  have := h
  Functor.FullyFaithful.ofFullyFaithful F

/-- If a functor is bijective on `End(L)`, then it is so on `Hom(L, M)` for `M ≅ L`. -/
private theorem bijective_map_of_iso {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {L M : C} (e : L ≅ M)
    (h : Function.Bijective (F.map : (L ⟶ L) → (F.obj L ⟶ F.obj L))) :
    Function.Bijective (F.map : (L ⟶ M) → (F.obj L ⟶ F.obj M)) := by
  refine ⟨fun a b hab ↦ (cancel_mono e.inv).mp
    (h.injective (by simp only [Functor.map_comp, hab])), fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := h.surjective (a ≫ F.map e.inv)
  refine ⟨b ≫ e.hom, ?_⟩
  rw [Functor.map_comp, hb, Category.assoc, ← Functor.map_comp, e.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-! ### Pullback along a morphism with invariant structure sheaf -/

/-- If a morphism of sheaves of rings is an isomorphism, then so is the morphism from the unit
module to the direct image of the unit module. -/
private theorem unitToPushforwardObjUnit_isIso {C D : Type*} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {R : Sheaf K RingCat.{u}} {S : Sheaf J RingCat.{u}} [F.IsContinuous J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R) [IsIso φ] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit φ) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf _),
    ← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _), NatTrans.isIso_iff_isIso_app]
  intro V
  change IsIso ((forget₂ RingCat AddCommGrpCat).map (φ.hom.app V))
  infer_instance

/-- The unit is an isomorphism at `M` if an isomorphism `F(M) ⟶ N` has an isomorphism as its
adjoint. -/
private theorem isIso_unit_app_of_isIso_homEquiv {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {M : C} {N : D} (g : F.obj M ⟶ N)
    (hg : IsIso g) (h : IsIso (adj.homEquiv M N g)) : IsIso (adj.unit.app M) := by
  rw [adj.homEquiv_unit] at h
  exact IsIso.of_isIso_comp_right (Y := G.obj (F.obj M)) _ (G.map g)

/-- A left adjoint is bijective on `Hom(M, N)` if the unit is an isomorphism at `N`. -/
private theorem bijective_map_of_unit_isIso {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (M N : C) [IsIso (adj.unit.app N)] :
    Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N)) := by
  rw [← (adj.homEquiv M (F.obj N)).bijective.of_comp_iff']
  have heq : (adj.homEquiv M (F.obj N)) ∘ F.map = fun a : M ⟶ N ↦ a ≫ adj.unit.app N := by
    funext a
    simp only [Function.comp_apply, Adjunction.homEquiv_unit]
    exact (adj.unit.naturality a).symm
  rw [heq]
  exact ⟨fun _ _ h ↦ (cancel_mono _).mp h, fun a ↦ ⟨a ≫ inv (adj.unit.app N), by simp⟩⟩

/-- If `𝒪_Y ⟶ f_* 𝒪_X` is an isomorphism, then `f^*` is bijective on the endomorphisms of `𝒪_Y`. -/
theorem bijective_modulePullback_map_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso f.toLRSHom.toHom.c] :
    Function.Bijective ((Scheme.Modules.pullback f).map :
      (SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf) →
      ((Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
        (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf))) := by
  have hφ : IsIso (structureSheafHom f.toLRSHom.toShHom) := by
    rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _)]
    change IsIso (Functor.whiskerRight f.toLRSHom.toHom.c (forget₂ CommRingCat RingCat))
    infer_instance
  have hfin : (opensMap f.toLRSHom.toShHom).Final := CategoryTheory.final_of_representablyFlat _
  have hpuu : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (structureSheafHom f.toLRSHom.toShHom)) := inferInstance
  have hunit : IsIso ((SheafOfModules.pullbackPushforwardAdjunction
      (structureSheafHom f.toLRSHom.toShHom)).unit.app (SheafOfModules.unit Y.ringCatSheaf)) := by
    have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (structureSheafHom f.toLRSHom.toShHom)
    exact isIso_unit_app_of_isIso_homEquiv _ _ hpuu
      ((congrArg (fun q ↦ IsIso q) h).mpr (unitToPushforwardObjUnit_isIso _))
  exact bijective_map_of_unit_isIso
    (SheafOfModules.pullbackPushforwardAdjunction (structureSheafHom f.toLRSHom.toShHom)) _ _

/-- If `𝒪_S ⟶ p_* 𝒪_X` is an isomorphism, then `σ^*` is bijective on the endomorphisms of `𝒪_X` for
a section `σ` of `p`. -/
private theorem bijective_sectionPullback_map_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (σ : Y ⟶ X)
    (hσ : σ ≫ f = 𝟙 Y) [IsIso f.toLRSHom.toHom.c] :
    Function.Bijective ((Scheme.Modules.pullback σ).map :
      (SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) →
      ((Scheme.Modules.pullback σ).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
        (Scheme.Modules.pullback σ).obj (SheafOfModules.unit X.ringCatSheaf))) := by
  let e : Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback σ ≅ 𝟭 Y.Modules :=
    Scheme.Modules.pullbackComp σ f ≪≫
      eqToIso (congrArg Scheme.Modules.pullback hσ) ≪≫ Scheme.Modules.pullbackId Y
  exact bijective_map_end_of_iso (Scheme.Modules.pullback σ)
    (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso f)
    (bijective_map_of_retraction _ _ e _ _ (bijective_modulePullback_map_unit f))

/-! ### Pullback along a section is bijective on homomorphisms of invertible modules -/

/-- The tensor product with `L` on morphisms. -/
private theorem tensorSheaf_map_id_left (Y : Scheme.{u}) (L : Y.Modules) {M N : Y.Modules}
    (a : M ⟶ N) (e : L ⟶ L) (he : e = 𝟙 L) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩))).map
        (X := (L, M)) (Y := (L, N)) (e, a) =
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
        ⟨Y.presheaf, Y.IsSheaf⟩).obj (L))).map a := by
  subst he
  exact DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map _ (𝟙 L) a

/-- The functors `M ↦ g^*(L ⊗ M)` and `M ↦ g^* L ⊗ g^* M` are isomorphic. -/
private def modulePullbackTensorLeftIso {X Y : Scheme.{u}} (g : X ⟶ Y) (L : Y.Modules) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj (L)) ⋙
        Scheme.Modules.pullback g ≅
      Scheme.Modules.pullback g ⋙
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
          (((Scheme.Modules.pullback g).obj L))) :=
  NatIso.ofComponents
    (fun M ↦ (DCAG.RingedSpace.comparisonBifunctorIso g.toLRSHom.toShHom).app (L, M))
    (by
      intro M N a
      have h := (DCAG.RingedSpace.comparisonBifunctorIso g.toLRSHom.toShHom).hom.naturality
        (X := (L, M)) (Y := (L, N)) (𝟙 L, a)
      have hY := tensorSheaf_map_id_left Y L a (𝟙 L) rfl
      have hX := tensorSheaf_map_id_left X ((Scheme.Modules.pullback g).obj L)
        ((Scheme.Modules.pullback g).map a) ((Scheme.Modules.pullback g).map (𝟙 L))
        (CategoryTheory.Functor.map_id _ _)
      exact (congrArg (fun t ↦ (Scheme.Modules.pullback g).map t ≫
          (DCAG.RingedSpace.comparisonBifunctorIso g.toLRSHom.toShHom).hom.app (L, N))
            hY.symm).trans (h.trans (congrArg (fun t ↦
          (DCAG.RingedSpace.comparisonBifunctorIso g.toLRSHom.toShHom).hom.app (L, M) ≫ t) hX)))

/-- If `𝒪_S ⟶ p_* 𝒪_X` is an isomorphism, then `σ^*` is bijective on the endomorphisms of an
invertible module for a section `σ` of `p`. -/
theorem bijective_sectionPullback_map_end {X Y : Scheme.{u}} (f : X ⟶ Y) (σ : Y ⟶ X)
    (hσ : σ ≫ f = 𝟙 Y) [IsIso f.toLRSHom.toHom.c] (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    Function.Bijective ((Scheme.Modules.pullback σ).map : (L ⟶ L) →
      ((Scheme.Modules.pullback σ).obj L ⟶ (Scheme.Modules.pullback σ).obj L)) := by
  have hinv : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      ((Scheme.Modules.pullback σ).obj L) :=
    DCAG.RingedSpace.modulePullback_isInvertible σ.toLRSHom.toShHom L
  have h := bijective_map_of_tensor_comparison (Scheme.Modules.pullback σ)
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj (L)))
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj
      (((Scheme.Modules.pullback σ).obj L))))
    (fullyFaithfulOfIsEquivalence _
      (DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence X.presheaf X.ringCatSheaf.2 L))
    (fullyFaithfulOfIsEquivalence _
      (DCAG.SheafOfModules.tensorLeftFunctor_isEquivalence Y.presheaf Y.ringCatSheaf.2
        ((Scheme.Modules.pullback σ).obj L)))
    (modulePullbackTensorLeftIso σ L) (SheafOfModules.unit X.ringCatSheaf)
    (SheafOfModules.unit X.ringCatSheaf) (bijective_sectionPullback_map_unit f σ hσ)
  exact bijective_map_end_of_iso (Scheme.Modules.pullback σ)
    (DCAG.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf X.ringCatSheaf.2 L) h

/-- If `𝒪_S ⟶ p_* 𝒪_X` is an isomorphism, then `σ^*` is bijective on `Hom(L, M)` for isomorphic
invertible modules `L` and `M` and a section `σ` of `p`. -/
theorem bijective_sectionPullback_map {X Y : Scheme.{u}} (f : X ⟶ Y) (σ : Y ⟶ X)
    (hσ : σ ≫ f = 𝟙 Y) [IsIso f.toLRSHom.toHom.c] (L M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (e : L ≅ M) :
    Function.Bijective ((Scheme.Modules.pullback σ).map : (L ⟶ M) →
      ((Scheme.Modules.pullback σ).obj L ⟶ (Scheme.Modules.pullback σ).obj M)) :=
  bijective_map_of_iso _ e (bijective_sectionPullback_map_end f σ hσ L)

/-! ### Restriction of homomorphisms between pullbacks along a section -/

open Pseudofunctor.LocallyDiscreteOpToCat in
/-- If `𝒪_S ⟶ p_* 𝒪_X` is an isomorphism, then the inverse image along a section is bijective on the
homomorphisms of invertible modules that are isomorphic. -/
theorem bijective_pullHom {C : Type*} [Category C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} {X₁ X₂ Y Z : C}
    {M₁ : F.obj (.mk (.op X₁))} {M₂ : F.obj (.mk (.op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (g : Z ⟶ Y) (gf₁ : Z ⟶ X₁) (gf₂ : Z ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂)
    (h : Function.Bijective ((F.map g.op.toLoc).toFunctor.map :
      ((F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂) → _)) :
    Function.Bijective (fun a :
      (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂ =>
        pullHom a g gf₁ gf₂ h₁ h₂) := by
  let e₁ := (Cat.Hom.toNatIso (F.mapComp' f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, h₁]))).app M₁
  let e₂ := (Cat.Hom.toNatIso (F.mapComp' f₂.op.toLoc g.op.toLoc gf₂.op.toLoc
    (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, h₂]))).app M₂
  exact (Iso.homCongr e₁.symm e₂.symm).bijective.comp h

open Pseudofunctor.LocallyDiscreteOpToCat in
/-- The statement of `bijective_pullHom` for the pull-back of a section. -/
theorem bijective_pullHom_section {Y Z₁ Z₂ V : Scheme.{u}} (p : Y ⟶ Z₁) (q : Y ⟶ Z₂)
    (f : Y ⟶ V) (σ : V ⟶ Y) (hσ : σ ≫ f = 𝟙 V) [IsIso f.toLRSHom.toHom.c]
    (L₁ : Z₁.Modules) (L₂ : Z₂.Modules)
    [DCAG.SheafOfModules.IsInvertible Z₁.presheaf Z₁.ringCatSheaf.2 L₁]
    [DCAG.SheafOfModules.IsInvertible Z₂.presheaf Z₂.ringCatSheaf.2 L₂]
    (e : (Scheme.Modules.pullback p).obj L₁ ≅ (Scheme.Modules.pullback q).obj L₂) :
    Function.Bijective (fun a : (Scheme.Modules.pullback p).obj L₁ ⟶
      (Scheme.Modules.pullback q).obj L₂ =>
        pullHom (F := modulePullbackPseudofunctor) a σ (σ ≫ p) (σ ≫ q) rfl rfl) := by
  have h1 : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      ((modulePullbackPseudofunctor.map p.op.toLoc).toFunctor.obj L₁) :=
    DCAG.RingedSpace.modulePullback_isInvertible p.toLRSHom.toShHom L₁
  have h2 : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      ((modulePullbackPseudofunctor.map q.op.toLoc).toFunctor.obj L₂) :=
    DCAG.RingedSpace.modulePullback_isInvertible q.toLRSHom.toShHom L₂
  exact bijective_pullHom (F := modulePullbackPseudofunctor) (M₁ := L₁) (M₂ := L₂)
    (f₁ := p) (f₂ := q) σ (σ ≫ p) (σ ≫ q) rfl rfl
    (bijective_sectionPullback_map f σ hσ _ _ e)

end DCAG.Picard

end
