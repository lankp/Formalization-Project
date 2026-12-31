/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.RestrictScalarsSquare
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedPushforwardStructureSheaf
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SectionsRestriction

/-!
# The direct image of the structure sheaf on an affine chart

Let $i \colon Z \to Y$ be an affine morphism whose restriction to an affine open subset $U =
\operatorname{Spec}(S)$ of $Y$ is $\operatorname{Spec}(B) \to \operatorname{Spec}(S)$.  Then
$R\Gamma(U, (Ri_*\mathcal{O}_Z)|_U)$ is the $S$-module $B$ in degree zero, compatibly with the
restriction to a smaller affine open subset.  For the diagonal of a separated scheme this is the
identification of $R\Delta_*\mathcal{O}_X$ on $U \times U$ with the diagonal bimodule in [Lan26l,
Lemma 5.2] (`lem:global_hoch`).

## Main definitions

* `DCAG.CompleteIntersection.sectionsChartPushforwardEquiv`: the sections over $U$ of
  $i_*N$.
* `DCAG.CompleteIntersection.sectionsPushforwardRingIso` and
  `DCAG.CompleteIntersection.sectionsPushforwardIso`: the sections over $U$ of
  $i_*\mathcal{O}_Z$ are $B$, as rings and as $S$-modules.
* `DCAG.CompleteIntersection.derivedSectionsChartStructureSheafIso`: the isomorphism of
  $R\Gamma(U, (Ri_*\mathcal{O}_Z)|_U)$ with $B$.

## Main results

* `derivedSectionsChartStructureSheafIso_hom_comp_singleToMapSingle` (namespace
  `DCAG.CompleteIntersection`): its compatibility with restriction.

## References

* [Lan26l], Lemma 5.2 (`lem:global_hoch`)
* [Stacks, Tags 01XB, 0G9R]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {Z Y : Scheme.{u}} {S B : CommRingCat.{u}}

/-! ### Sections of a direct image -/

section Chart

variable (i : Z ⟶ Y) (j : Spec S ⟶ Y)
  [IsOpenImmersion j] (φ : S ⟶ B) (j' : Spec B ⟶ Z) [IsOpenImmersion j']
  (sq : IsPullback j' (Spec.map φ) i j)

include sq in
/-- In a cartesian square with $\operatorname{Spec}(S) \to Y$ and $\operatorname{Spec}(B) \to Z$
open immersions, $\operatorname{Spec}(B)$ is the preimage of $\operatorname{Spec}(S)$ under $i
\colon Z \to Y$. -/
lemma image_top_eq_of_isPullback : j' ''ᵁ ⊤ = i ⁻¹ᵁ (j ''ᵁ ⊤) :=
  IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback sq.flip ⊤

include sq in
/-- In a cartesian square as in `image_top_eq_of_isPullback`, the map $\Gamma(U, \mathcal{O}_Y) \to
\Gamma(i^{-1}(U), \mathcal{O}_Z)$, for $U = \operatorname{Spec}(S)$, is $S \to B$. -/
lemma appIso_inv_comp_app_comp_map_eq :
    ((Scheme.ΓSpecIso S).inv ≫ (𝟙 (Spec S) : _ ⟶ _).appTop ≫ (j.appIso ⊤).inv) ≫
      i.app _ ≫ Z.presheaf.map (homOfLE (image_top_eq_of_isPullback i j φ j' sq).le).op =
      φ ≫ (Scheme.ΓSpecIso B).inv ≫ (𝟙 (Spec B) : _ ⟶ _).appTop ≫ (j'.appIso ⊤).inv := by
  have h0 : (Scheme.ΓSpecIso S).inv ≫ (Spec.map φ).appTop = φ ≫ (Scheme.ΓSpecIso B).inv :=
    (Scheme.ΓSpecIso_inv_naturality φ).symm
  rw [← cancel_mono (j'.appIso ⊤).hom]
  simp only [Scheme.Hom.id_app, Category.id_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← h0, Iso.cancel_iso_inv_left, Iso.inv_comp_eq, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE, Scheme.Hom.appIso_hom']
  refine (Scheme.Hom.comp_appLE j' i _ _ _).symm.trans ?_
  refine Eq.trans ?_ (((Scheme.Hom.appLE_comp_appLE (Spec.map φ) j (j ''ᵁ ⊤) ⊤ ⊤
    (j.preimage_image_eq ⊤).ge le_rfl).symm.trans
      (congrArg (_ ≫ ·) (Scheme.Hom.app_eq_appLE (Spec.map φ)).symm)))
  congr 1
  exact sq.w

end Chart

section DirectImage

variable {i : Z ⟶ Y} {j : Spec S ⟶ Y} [IsOpenImmersion j] {φ : S ⟶ B} {j' : Spec B ⟶ Z}
  [IsOpenImmersion j']

/-- Let $i \colon Z \to Y$ be a morphism whose restriction to an affine open subset $U =
\operatorname{Spec}(S)$ of $Y$ is $\operatorname{Spec}(B) \to \operatorname{Spec}(S)$.  For a module
$N$ on $Z$, the sections of $i_*N$ over $U$ are the sections of $N$ over $\operatorname{Spec}(B)$.
-/
def sectionsChartPushforwardEquiv (sq : IsPullback j' (Spec.map φ) i j) (N : Z.Modules) :
    (sectionsChart j).obj ((Scheme.Modules.pushforward i).obj N) ≃+ (sectionsChart j').obj N :=
  (N.presheaf.mapIso
    (eqToIso (image_top_eq_of_isPullback i j φ j' sq)).op).addCommGroupIsoToAddEquiv

/-- The isomorphism `sectionsChartPushforwardEquiv` is given by an equality of open subsets of $Z$.
-/
lemma sectionsChartPushforwardEquiv_apply (sq : IsPullback j' (Spec.map φ) i j) (N : Z.Modules)
    (x : (sectionsChart j).obj ((Scheme.Modules.pushforward i).obj N)) :
    sectionsChartPushforwardEquiv sq N x =
      N.presheaf.map (homOfLE (image_top_eq_of_isPullback i j φ j' sq).le).op x := rfl

/-- The isomorphism `sectionsChartPushforwardEquiv` is linear along $S \to B$. -/
lemma sectionsChartPushforwardEquiv_smul (sq : IsPullback j' (Spec.map φ) i j) (N : Z.Modules)
    (s : S) (x : (sectionsChart j).obj ((Scheme.Modules.pushforward i).obj N)) :
    sectionsChartPushforwardEquiv sq N (s • x) =
      φ.hom s • sectionsChartPushforwardEquiv sq N x := by
  refine (N.map_smul _ _ x).trans ?_
  exact congrArg (fun t : S ⟶ Γ(Z, j' ''ᵁ ⊤) ↦
    t.hom s • (N.presheaf.map (homOfLE (image_top_eq_of_isPullback i j φ j' sq).le).op x :
      Γ(N, j' ''ᵁ ⊤))) (appIso_inv_comp_app_comp_map_eq i j φ j' sq)

variable {S₁ B₁ : CommRingCat.{u}} {j₁ : Spec S₁ ⟶ Y} [IsOpenImmersion j₁] {φ₁ : S₁ ⟶ B₁}
  {j₁' : Spec B₁ ⟶ Z} [IsOpenImmersion j₁']

/-- The isomorphism `sectionsChartPushforwardEquiv` is compatible with the restriction to a smaller
affine open subset of $Y$. -/
lemma sectionsChartRestrict_sectionsChartPushforwardEquiv (sq : IsPullback j' (Spec.map φ) i j)
    (sq₁ : IsPullback j₁' (Spec.map φ₁) i j₁) (a : S ⟶ S₁) (ha : Spec.map a ≫ j = j₁) (b : B ⟶ B₁)
    (hb : Spec.map b ≫ j' = j₁') (N : Z.Modules)
    (x : (sectionsChart j).obj ((Scheme.Modules.pushforward i).obj N)) :
    sectionsChartRestrict j' j₁' b hb N (sectionsChartPushforwardEquiv sq N x) =
      sectionsChartPushforwardEquiv sq₁ N (sectionsChartRestrict j j₁ a ha _ x) := by
  rw [sectionsChartRestrict_apply, sectionsChartRestrict_apply]
  refine (ConcreteCategory.congr_hom (N.presheaf.map_comp
    (homOfLE (image_top_eq_of_isPullback i j φ j' sq).le).op _).symm x).trans ?_
  exact ConcreteCategory.congr_hom (N.presheaf.map_comp _
    (homOfLE (image_top_eq_of_isPullback i j₁ φ₁ j₁' sq₁).le).op) x

end DirectImage

/-! ### The direct image of the structure sheaf -/

variable (i : Z ⟶ Y) (j : Spec S ⟶ Y) [IsOpenImmersion j] (φ : S ⟶ B) (j' : Spec B ⟶ Z)
  [IsOpenImmersion j'] (sq : IsPullback j' (Spec.map φ) i j)

/-- Let $i \colon Z \to Y$ be a morphism whose restriction to an affine open subset $U =
\operatorname{Spec}(S)$ of $Y$ is $\operatorname{Spec}(B) \to \operatorname{Spec}(S)$.  This is the
isomorphism of rings $\Gamma(i^{-1}(U), \mathcal{O}_Z) \cong B$. -/
def sectionsPushforwardRingIso : Γ(Z, i ⁻¹ᵁ (j ''ᵁ ⊤)) ≅ B :=
  Z.presheaf.mapIso (eqToIso (image_top_eq_of_isPullback i j φ j' sq)).op ≪≫ j'.appIso ⊤ ≪≫
    Scheme.ΓSpecIso B

/-- The isomorphism `sectionsPushforwardRingIso` is the restriction of functions to
$\operatorname{Spec}(B)$. -/
theorem sectionsPushforwardRingIso_hom (h : ⊤ ≤ j' ⁻¹ᵁ (i ⁻¹ᵁ (j ''ᵁ ⊤))) :
    (sectionsPushforwardRingIso i j φ j' sq).hom =
      j'.appLE (i ⁻¹ᵁ (j ''ᵁ ⊤)) ⊤ h ≫ (Scheme.ΓSpecIso B).hom := by
  refine (Category.assoc _ _ _).symm.trans (eq_whisker ?_ _)
  refine (whisker_eq _ (Scheme.Hom.appIso_hom' j' ⊤)).trans ?_
  exact Scheme.Hom.map_appLE j' _ _

/-- The isomorphism `sectionsPushforwardRingIso` is linear over $S$. -/
theorem sectionsPushforwardRingIso_hom_smul (s : S)
    (x : (sectionsChart j).obj ((Scheme.Modules.pushforward i).obj
      (SheafOfModules.unit Z.ringCatSheaf))) :
    (sectionsPushforwardRingIso i j φ j' sq).hom.hom (show Γ(Z, i ⁻¹ᵁ (j ''ᵁ ⊤)) from s • x) =
      φ.hom s * (sectionsPushforwardRingIso i j φ j' sq).hom.hom
        (show Γ(Z, i ⁻¹ᵁ (j ''ᵁ ⊤)) from x) := by
  have h : ((Scheme.ΓSpecIso S).inv ≫ (𝟙 (Spec S) : _ ⟶ _).appTop ≫ (j.appIso ⊤).inv) ≫
      i.app _ ≫ (sectionsPushforwardRingIso i j φ j' sq).hom = φ := by
    have h1 := appIso_inv_comp_app_comp_map_eq i j φ j' sq =≫
      ((j'.appIso ⊤).hom ≫ (Scheme.ΓSpecIso B).hom)
    simp only [Category.assoc] at h1
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (h1.trans ?_))
    simp
  refine (map_mul _ _ _).trans ?_
  exact congrArg (fun t : S ⟶ B ↦ t.hom s * (sectionsPushforwardRingIso i j φ j' sq).hom.hom
        (show Γ(Z, i ⁻¹ᵁ (j ''ᵁ ⊤)) from x)) h

/-- The isomorphism of $S$-modules $\Gamma(U, i_*\mathcal{O}_Z) \cong B$. -/
def sectionsPushforwardIso : (sectionsChart j).obj ((Scheme.Modules.pushforward i).obj
      (SheafOfModules.unit Z.ringCatSheaf)) ≅
    (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B) :=
  LinearEquiv.toModuleIso (AddEquiv.toLinearEquiv
    (M := ↑((sectionsChart j).obj ((Scheme.Modules.pushforward i).obj
      (SheafOfModules.unit Z.ringCatSheaf))))
    (M₂ := ↑((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B)))
    (sectionsPushforwardRingIso i j φ j' sq).commRingCatIsoToRingEquiv.toAddEquiv
    (sectionsPushforwardRingIso_hom_smul i j φ j' sq))

variable {S₁ B₁ : CommRingCat.{u}} (j₁ : Spec S₁ ⟶ Y) [IsOpenImmersion j₁] (φ₁ : S₁ ⟶ B₁)
  (j₁' : Spec B₁ ⟶ Z) [IsOpenImmersion j₁'] (sq₁ : IsPullback j₁' (Spec.map φ₁) i j₁)
  (a : S ⟶ S₁) (b : B ⟶ B₁) (ha : Spec.map a ≫ j = j₁) (hb : Spec.map b ≫ j' = j₁')
  (hab : φ ≫ b = a ≫ φ₁)

include hb in
/-- For affine open subsets $\operatorname{Spec}(S_1) \subseteq \operatorname{Spec}(S)$ of $Y$, the
isomorphisms `sectionsPushforwardIso` identify the restriction of sections of $i_*\mathcal{O}_Z$
with $B \to B_1$. -/
theorem sectionsPushforwardIso_hom_comp_restrictScalarsSquareMap :
    (sectionsPushforwardIso i j φ j' sq).hom ≫ ModuleCat.restrictScalarsSquareMap φ φ₁ a b hab =
      sectionsChartRestrictHom j j₁ a ha _ ≫ (ModuleCat.restrictScalars.{u, u, u} a.hom).map
        (sectionsPushforwardIso i j₁ φ₁ j₁' sq₁).hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have h₀ : ⊤ ≤ j' ⁻¹ᵁ (i ⁻¹ᵁ (j ''ᵁ ⊤)) := by
    rw [← image_top_eq_of_isPullback i j φ j' sq, j'.preimage_image_eq]
  have h₁ : ⊤ ≤ j₁' ⁻¹ᵁ (i ⁻¹ᵁ (j₁ ''ᵁ ⊤)) := by
    rw [← image_top_eq_of_isPullback i j₁ φ₁ j₁' sq₁, j₁'.preimage_image_eq]
  have hle : i ⁻¹ᵁ (j₁ ''ᵁ ⊤) ≤ i ⁻¹ᵁ (j ''ᵁ ⊤) := i.preimage_mono (by
    subst ha; rintro _ ⟨x, -, rfl⟩; exact ⟨Spec.map a x, trivial, by simp⟩)
  have h : (sectionsPushforwardRingIso i j φ j' sq).hom ≫ b =
      Z.presheaf.map (homOfLE hle).op ≫ (sectionsPushforwardRingIso i j₁ φ₁ j₁' sq₁).hom := by
    rw [sectionsPushforwardRingIso_hom i j φ j' sq h₀,
      sectionsPushforwardRingIso_hom i j₁ φ₁ j₁' sq₁ h₁, Category.assoc,
      ← Scheme.ΓSpecIso_naturality b, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE (Spec.map b)]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (eq_whisker ?_ _) (Category.assoc _ _ _))
    refine ((Scheme.Hom.appLE_comp_appLE (Spec.map b) j' _ ⊤ ⊤ h₀ le_rfl).trans ?_).trans
      (Scheme.Hom.map_appLE j₁' h₁ (homOfLE hle).op).symm
    congr 1
  refine (ModuleCat.restrictScalarsSquareMap_apply φ φ₁ a b hab _).trans
    ((ConcreteCategory.congr_hom h x).trans (congrArg
      (sectionsPushforwardRingIso i j₁ φ₁ j₁' sq₁).hom.hom ?_))
  exact (sectionsChartRestrict_apply j j₁ a ha _ x).symm.trans
    (sectionsChartRestrictHom_apply j j₁ a ha _ x).symm

variable [IsAffineHom i]

/-- Let $i \colon Z \to Y$ be an affine morphism whose restriction to an affine open subscheme $U =
\operatorname{Spec}(S)$ of $Y$ is a morphism $\operatorname{Spec}(B) \to \operatorname{Spec}(S)$.
This is the isomorphism of $R\Gamma(U, (Ri_*\mathcal{O}_Z)|_U)$ with the $S$-module $B$ in degree
zero. -/
def derivedSectionsChartStructureSheafIso :
    (derivedSectionsChart j).obj (derivedPushforwardStructureSheaf i) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj
        ((ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of B B)) :=
  have : ((Scheme.Modules.pushforward i).obj
      (SheafOfModules.unit Z.ringCatSheaf)).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom i _
  (derivedSectionsChart j).mapIso (derivedPushforwardStructureSheafIsoSingle i) ≪≫
    (asIso (derivedSectionsChartSingleHom j _)).symm ≪≫
      (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).mapIso
        (sectionsPushforwardIso i j φ j' sq)

/-- The diagram chase in the proof of
`derivedSectionsChartStructureSheafIso_hom_comp_singleToMapSingle`. -/
private lemma structureSheaf_diagram {D D' : Type*} [Category D] [Category D'] (F : D' ⥤ D)
    {A A₀ A₁ A₂ A₃ A₄ : D} {B B₀ B₁ B₂ : D'} {e : A ⟶ A₀} {s : A₁ ⟶ A₀} [IsIso s] {p : A₁ ⟶ A₂}
    {r : A₂ ⟶ A₃} {c : A₃ ⟶ F.obj B₂} {θ : A ⟶ F.obj B} {θ₀ : A₀ ⟶ F.obj B₀} {e' : B ⟶ B₀}
    (hθ : e ≫ θ₀ = θ ≫ F.map e') {ρ : A₁ ⟶ A₄} {c₁ : A₄ ⟶ F.obj B₁} {s' : B₁ ⟶ B₀} [IsIso s']
    (hs : s ≫ θ₀ = (ρ ≫ c₁) ≫ F.map s') {p' : B₁ ⟶ B₂} {q : A₄ ⟶ A₃} (hp : p ≫ r = ρ ≫ q)
    (hc : q ≫ c = c₁ ≫ F.map p') :
    (e ≫ inv s ≫ p) ≫ r ≫ c = θ ≫ F.map (e' ≫ inv s' ≫ p') := by
  have h : ρ ≫ c₁ = s ≫ θ₀ ≫ F.map (inv s') := by
    rw [reassoc_of% hs, ← F.map_comp, IsIso.hom_inv_id, F.map_id, Category.comp_id]
  simp only [Category.assoc, F.map_comp] at hs ⊢
  rw [reassoc_of% hp, hc, reassoc_of% h, IsIso.inv_hom_id_assoc, reassoc_of% hθ]

include hb in
/-- For affine open subsets $\operatorname{Spec}(S_1) \subseteq \operatorname{Spec}(S)$ of $Y$, the
isomorphisms `derivedSectionsChartStructureSheafIso` identify the restriction of $Ri_*\mathcal{O}_Z$
with the map $B \to B_1$ in degree zero. -/
theorem derivedSectionsChartStructureSheafIso_hom_comp_singleToMapSingle :
    (derivedSectionsChartStructureSheafIso i j φ j' sq).hom ≫
        (ModuleCat.restrictScalars.{u, u, u} a.hom).singleToMapSingle
          (ModuleCat.restrictScalarsSquareMap φ φ₁ a b hab) 0 =
      derivedSectionsChartRestrict j j₁ a ha _ ≫
        (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategory.map
          (derivedSectionsChartStructureSheafIso i j₁ φ₁ j₁' sq₁).hom := by
  let N := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
  have : N.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom i _
  let F := ModuleCat.restrictScalars.{u, u, u} a.hom
  have hp := congrArg (DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).map
    (sectionsPushforwardIso_hom_comp_restrictScalarsSquareMap i j φ j' sq j₁ φ₁ j₁' sq₁ a b ha hb
      hab)
  rw [Functor.map_comp, Functor.map_comp] at hp
  have hs := derivedSectionsChartSingleHom_comp_restrict j j₁ a ha N
  rw [Functor.singleToMapSingle_eq] at hs ⊢
  exact structureSheaf_diagram F.mapDerivedCategory
    (derivedSectionsChartRestrict_naturality j j₁ a ha
      (derivedPushforwardStructureSheafIsoSingle i).hom)
    hs hp
    ((F.mapDerivedCategorySingleFunctor 0).inv.naturality
      (sectionsPushforwardIso i j₁ φ₁ j₁' sq₁).hom)

end DCAG.CompleteIntersection
