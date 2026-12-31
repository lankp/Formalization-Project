/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeModuleGlue/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.SchemeModuleGlue.Basic

/-!
# Glueing sheaves of modules given on charts

Let `X` be a scheme with open subsets `U i`.

## Main definitions

* `DCAG.AlgebraicGeometry.SchemeModuleGlue.ChartGlueData`: morphisms `hom i : chart i ⟶ X` and
  sheaves of modules on the `chart i`, with isomorphisms of their pushforwards on the
  intersections of the `U i` that satisfy the cocycle condition.
* `DCAG.AlgebraicGeometry.SchemeModuleGlue.ChartGlueData.glued`: the sheaf of modules on `X` given
  by this datum.
* `DCAG.AlgebraicGeometry.SchemeModuleGlue.chartIso`: its restriction to `chart i` is the given
  sheaf, if `hom i` is an open immersion with image in `U i`.

## References

* [Stacks Project, Tag 00AL](https://stacks.math.columbia.edu/tag/00AL)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace PresheafOfModules

variable {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- For a presheaf of modules, the composition of restriction maps `N(A) ⟶ N(B) ⟶ N(A)` is the
identity. -/
theorem map_map_eq_self (N : PresheafOfModules.{u} 𝒪) {A B : Opens X}
    (f : op A ⟶ op B) (g : op B ⟶ op A) (x : N.obj (op A)) : N.map g (N.map f x) = x := by
  rw [← N.map_comp_apply, show f ≫ g = 𝟙 _ from Subsingleton.elim _ _]
  exact congr($(N.presheaf.map_id (op A)) x)

end PresheafOfModules

namespace DCAG.AlgebraicGeometry.SchemeModuleGlue

variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens}

/-- A glueing datum for sheaves of modules on charts: morphisms `hom i : chart i ⟶ X` and sheaves of
modules on the `chart i`, with isomorphisms of the sections of their pushforwards over the open
subsets of `U i ⊓ U j`, compatible with restriction, that satisfy the cocycle condition. -/
structure ChartGlueData (X : Scheme.{u}) {ι : Type u} (U : ι → X.Opens) where
  /-- The `i`-th chart. -/
  chart (i : ι) : Scheme.{u}
  /-- The morphism from the `i`-th chart to `X`. -/
  hom (i : ι) : chart i ⟶ X
  /-- The sheaf of modules carried by the `i`-th chart. -/
  sheaf (i : ι) : (chart i).Modules
  /-- The comparison isomorphism over an open `V` contained in both `U i` and `U j`, as an
  isomorphism of `𝒪_X(V)`-modules between the sections of the two pushforwards over `V`. -/
  trans : ∀ (i j : ι) {V : X.Opens} (_hi : V ≤ U i) (_hj : V ≤ U j),
    ((Scheme.Modules.pushforward (hom i)).obj (sheaf i)).val.obj (op V) ≃ₗ[
        X.ringCatSheaf.obj.obj (op V)]
      ((Scheme.Modules.pushforward (hom j)).obj (sheaf j)).val.obj (op V)
  /-- The comparison isomorphisms commute with the restriction maps. -/
  trans_map : ∀ (i j : ι) {V W : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (hWV : W ≤ V)
      (s : ((Scheme.Modules.pushforward (hom i)).obj (sheaf i)).val.obj (op V)),
    trans i j (hWV.trans hi) (hWV.trans hj)
        (((Scheme.Modules.pushforward (hom i)).obj (sheaf i)).val.resLE hWV s)
      = ((Scheme.Modules.pushforward (hom j)).obj (sheaf j)).val.resLE hWV
          (trans i j hi hj s)
  /-- The cocycle condition. -/
  trans_trans : ∀ (i j k : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k)
      (s : ((Scheme.Modules.pushforward (hom i)).obj (sheaf i)).val.obj (op V)),
    trans j k hj hk (trans i j hi hj s) = trans i k hi hk s

/-- The glueing datum of sheaves of modules on the space `X` given by the pushforwards. -/
def ChartGlueData.toOModuleGlueData (G : ChartGlueData X U) :
    TopCat.Sheaf.OModuleGlueData (X := X.toTopCat) X.ringCatSheaf.obj U where
  sheaf i := chartLocalPresheaf (G.hom i) (G.sheaf i) (U i)
  isSheaf i := isSheaf_chartLocalPresheaf (G.hom i) (G.sheaf i) (U i)
  trans := G.trans
  trans_map := G.trans_map
  trans_trans := G.trans_trans

/-- The sheaf of modules on `X` given by a glueing datum on charts. -/
def ChartGlueData.glued (G : ChartGlueData X U) : X.Modules :=
  gluedModules G.toOModuleGlueData

section ChartIso

/-- If the image of `chart i` is contained in `U i`, then so is that of every open subset of `chart
i`. -/
theorem image_le (G : ChartGlueData X U) (i : ι)
    [hom_isOpenImmersion : IsOpenImmersion (G.hom i)]
    (hi : G.hom i ''ᵁ (⊤ : (G.chart i).Opens) ≤ U i) (W : (G.chart i).Opens) :
    G.hom i ''ᵁ W ≤ U i :=
  ((G.hom i).image_mono le_top).trans hi

/-- For an open immersion `f : Z ⟶ X` and an open subset `W` of `Z`, the composition `Γ(Z, W) ≅ Γ(X,
f(W)) ⟶ Γ(Z, f⁻¹(f(W))) = Γ(Z, W)` is the identity. -/
theorem map_eqToHom_app_appIso_inv {Z : Scheme.{u}} (f : Z ⟶ X) [IsOpenImmersion f]
    (W : Z.Opens) (r : Z.presheaf.obj (op W)) :
    Z.presheaf.map (eqToHom (f.preimage_image_eq W).symm).op
        (f.app (f ''ᵁ W) ((f.appIso W).inv r)) = r := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    f.appIso_inv_app_presheafMap W]
  rfl

/-- The linear map from the sections over `W` of the restriction of the glued sheaf to `chart i` to
those of the given sheaf. -/
def chartSectionHom (G : ChartGlueData X U) (i : ι)
    [hom_isOpenImmersion : IsOpenImmersion (G.hom i)]
    (hi : G.hom i ''ᵁ (⊤ : (G.chart i).Opens) ≤ U i) (W : (G.chart i).Opens) :
    (Scheme.Modules.restrict G.glued (G.hom i)).val.obj (op W) →ₗ[
        (G.chart i).ringCatSheaf.obj.obj (op W)] (G.sheaf i).val.obj (op W) where
  toFun x := (G.sheaf i).val.restrictₛₗ (eqToHom ((G.hom i).preimage_image_eq W).symm).op
    (G.toOModuleGlueData.sectionsLinearEquiv i (image_le G i hi W) x)
  map_add' x y :=
    Eq.trans
      (congrArg ((G.sheaf i).val.restrictₛₗ (eqToHom ((G.hom i).preimage_image_eq W).symm).op)
        (map_add (G.toOModuleGlueData.sectionsLinearEquiv i (image_le G i hi W)) x y))
      (map_add ((G.sheaf i).val.restrictₛₗ
        (eqToHom ((G.hom i).preimage_image_eq W).symm).op) _ _)
  map_smul' r x := by
    let e := G.toOModuleGlueData.sectionsLinearEquiv i (image_le G i hi W)
    let ρ := (G.sheaf i).val.restrictₛₗ (eqToHom ((G.hom i).preimage_image_eq W).symm).op
    have h1 : ∀ (r' : X.ringCatSheaf.obj.obj (op (G.hom i ''ᵁ W)))
        (y : G.toOModuleGlueData.gluedPresheafOfModules.obj (op (G.hom i ''ᵁ W))),
        e (r' • y) = r' • e y := fun r' y ↦ map_smul _ r' y
    have h2 : ∀ (t : (G.chart i).ringCatSheaf.obj.obj (op (G.hom i ⁻¹ᵁ (G.hom i ''ᵁ W))))
        (z : (G.sheaf i).val.obj (op (G.hom i ⁻¹ᵁ (G.hom i ''ᵁ W)))),
        ρ (t • z) = (G.chart i).ringCatSheaf.obj.map
          (eqToHom ((G.hom i).preimage_image_eq W).symm).op t • ρ z := fun t z ↦ map_smulₛₗ _ t z
    refine Eq.trans (congrArg ρ (h1 (((G.hom i).appIso W).inv r) x)) ?_
    refine Eq.trans (h2 ((G.hom i).app (G.hom i ''ᵁ W) (((G.hom i).appIso W).inv r)) (e x)) ?_
    exact congrArg (fun t ↦ t • ρ (e x)) (map_eqToHom_app_appIso_inv (G.hom i) W r)

/-- The sections over `W` of the restriction of the glued sheaf to `chart i` are those of the given
sheaf. -/
def chartSectionEquiv (G : ChartGlueData X U) (i : ι)
    [hom_isOpenImmersion : IsOpenImmersion (G.hom i)]
    (hi : G.hom i ''ᵁ (⊤ : (G.chart i).Opens) ≤ U i) (W : (G.chart i).Opens) :
    (Scheme.Modules.restrict G.glued (G.hom i)).val.obj (op W) ≃ₗ[
        (G.chart i).ringCatSheaf.obj.obj (op W)] (G.sheaf i).val.obj (op W) where
  toLinearMap := chartSectionHom G i hi W
  invFun y := (G.toOModuleGlueData.sectionsLinearEquiv i (image_le G i hi W)).symm
    ((G.sheaf i).val.restrictₛₗ (eqToHom ((G.hom i).preimage_image_eq W)).op y)
  left_inv x :=
    Eq.trans
      (congrArg (G.toOModuleGlueData.sectionsLinearEquiv i (image_le G i hi W)).symm
        (PresheafOfModules.map_map_eq_self (G.sheaf i).val _ _
          (G.toOModuleGlueData.sectionsLinearEquiv i (image_le G i hi W) x)))
      (LinearEquiv.symm_apply_apply _ x)
  right_inv y :=
    Eq.trans
      (congrArg ((G.sheaf i).val.restrictₛₗ (eqToHom ((G.hom i).preimage_image_eq W).symm).op)
        (LinearEquiv.apply_symm_apply
          (G.toOModuleGlueData.sectionsLinearEquiv i (image_le G i hi W)) _))
      (PresheafOfModules.map_map_eq_self (G.sheaf i).val _ _ y)

/-- The isomorphisms on sections are compatible with restriction. -/
theorem chartSectionEquiv_naturality (G : ChartGlueData X U) (i : ι)
    [hom_isOpenImmersion : IsOpenImmersion (G.hom i)]
    (hi : G.hom i ''ᵁ (⊤ : (G.chart i).Opens) ≤ U i)
    {W₁ W₂ : (G.chart i).Opens} (g : (op W₁ : (Opens ↥(G.chart i))ᵒᵖ) ⟶ op W₂)
    (x : (Scheme.Modules.restrict G.glued (G.hom i)).val.obj (op W₁)) :
    chartSectionEquiv G i hi W₂ ((Scheme.Modules.restrict G.glued (G.hom i)).val.map g x)
      = (G.sheaf i).val.map g (chartSectionEquiv G i hi W₁ x) := by
  have hle : G.hom i ''ᵁ W₂ ≤ G.hom i ''ᵁ W₁ := (G.hom i).image_mono (leOfHom g.unop)
  have hres : ∀ (p : (op (G.hom i ⁻¹ᵁ (G.hom i ''ᵁ W₁)) : (Opens ↥(G.chart i))ᵒᵖ) ⟶
        op (G.hom i ⁻¹ᵁ (G.hom i ''ᵁ W₂)))
      (y : (G.sheaf i).val.obj (op (G.hom i ⁻¹ᵁ (G.hom i ''ᵁ W₁)))),
      (G.sheaf i).val.map (eqToHom ((G.hom i).preimage_image_eq W₂).symm).op
          ((G.sheaf i).val.map p y)
        = (G.sheaf i).val.map g ((G.sheaf i).val.map
            (eqToHom ((G.hom i).preimage_image_eq W₁).symm).op y) := by
    intro p y
    rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
      show p ≫ (eqToHom ((G.hom i).preimage_image_eq W₂).symm).op
        = (eqToHom ((G.hom i).preimage_image_eq W₁).symm).op ≫ g from Subsingleton.elim _ _]
  have hcomp := TopCat.Sheaf.GlueData.sectionsEquiv_map
    G.toOModuleGlueData.toAddGlueData.toGlueData i (image_le G i hi W₁) hle x
  exact Eq.trans
    (congrArg ((G.sheaf i).val.restrictₛₗ
      (eqToHom ((G.hom i).preimage_image_eq W₂).symm).op) hcomp) (hres _ _)

/-- The restriction of the glued sheaf to `chart i` is isomorphic to the given sheaf. -/
def chartIso (G : ChartGlueData X U) (i : ι)
    [hom_isOpenImmersion : IsOpenImmersion (G.hom i)]
    (hi : G.hom i ''ᵁ (⊤ : (G.chart i).Opens) ≤ U i) :
    Scheme.Modules.restrict G.glued (G.hom i) ≅ G.sheaf i :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W ↦ (chartSectionEquiv G i hi W.unop).toModuleIso)
      (fun {_W₁ _W₂} g ↦ by
        ext x
        exact chartSectionEquiv_naturality G i hi g x))

/-- The inverse isomorphism is given on sections by the inverse of `chartSectionEquiv`. -/
theorem chartIso_inv_app (G : ChartGlueData X U) (i : ι)
    [hom_isOpenImmersion : IsOpenImmersion (G.hom i)]
    (hi : G.hom i ''ᵁ (⊤ : (G.chart i).Opens) ≤ U i) (W : (G.chart i).Opens)
    (y : (G.sheaf i).val.obj (op W)) :
    (chartIso G i hi).inv.val.app (op W) y = (chartSectionEquiv G i hi W).symm y :=
  rfl

end ChartIso

end DCAG.AlgebraicGeometry.SchemeModuleGlue
