/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/FirstDisplay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.GlobalSections
public import SchemeTheory.PropertiesOfSchemes.Coherent.SheafHomQuasicoherent

/-!
# Homomorphisms on the complement of a closed subscheme

Let `X` be a scheme, `I` a quasi-coherent sheaf of ideals, `U` the complement of its closed
subscheme, and `G`, `F` modules on `X`.  On `U` the submodules `Iⁿ G` and `G` agree, so that a
homomorphism `Iⁿ G ⟶ F` restricts to `G|_U ⟶ F|_U`.  This defines the canonical map
`colimₙ Hom(Iⁿ G, F) ⟶ Hom(G|_U, F|_U)`.

## Main definitions

* `idealPowSmul`: the module `Iⁿ G`.
* `idealPowSmulHomSystem`: the direct system `n ↦ Hom(Iⁿ G, F)`.
* `homRestrict`: the restriction `Hom(Iⁿ G, F) ⟶ Hom(G|_U, F|_U)`.
* `canonicalMapToHomRestrict`: the canonical map from the colimit.

## Main results

* `val_homRestrict_app`: the restriction of `φ` sends a section `g` of `G` to `φ(g)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01YB
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.IdealPower

noncomputable section

universe u

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

variable {X : Scheme.{u}}

/-! ### `Iⁿ G` and its filtration -/

/-- The module `Iⁿ G`. -/
noncomputable abbrev idealPowSmul (I : X.IdealSheafData) (n : ℕ) (G : X.Modules) :
    X.Modules :=
  subMod (idealPowerMultiple I n G)

/-- The inclusion `Iᵐ G ⟶ Iⁿ G` for `n ≤ m`. -/
noncomputable abbrev idealPowSmulMap (I : X.IdealSheafData) (G : X.Modules) {n m : ℕ}
    (h : n ≤ m) : idealPowSmul I m G ⟶ idealPowSmul I n G :=
  idealPowerMultipleMap I G h

/-- The inclusion of `Iⁿ G` into itself is the identity. -/
theorem idealPowSmulMap_refl (I : X.IdealSheafData) (G : X.Modules) (n : ℕ) :
    idealPowSmulMap I G (le_refl n) = 𝟙 (idealPowSmul I n G) :=
  subInclusion_refl _

/-- The inclusions between the modules `Iⁿ G` compose. -/
theorem idealPowSmulMap_comp (I : X.IdealSheafData) (G : X.Modules) {n m k : ℕ}
    (h : n ≤ m) (h' : m ≤ k) :
    idealPowSmulMap I G h' ≫ idealPowSmulMap I G h = idealPowSmulMap I G (h.trans h') :=
  idealPowerMultipleMap_comp I G h h'

/-- The product of a section of `Iⁿ` and a section of `G` is a section of `Iⁿ G`. -/
theorem smul_mem_idealPowerMultiple (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    {V : X.Opens} (a : Γ(X, V))
    (ha : a ∈ (idealPowerMultiple I n (structureModule X)).toSubmodule.obj (op V))
    (g : Γ(G, V)) :
    a • g ∈ (idealPowerMultiple I n G).toSubmodule.obj (op V) := by
  refine mem_of_forall_affineOpens _ (a • g) fun V' hV' ↦ ?_
  rw [Scheme.Modules.map_smul]
  have ha' : X.presheaf.map (homOfLE hV').op a ∈ (I.ideal V' ^ n : Ideal Γ(X, V'.1)) := by
    rw [← obj_idealPow_affineOpen I n V']
    exact (idealPowerMultiple I n (structureModule X)).toSubmodule.map_mem (homOfLE hV').op ha
  exact le_idealPowerMultiple_obj I n G V' (Submodule.smul_mem_smul ha' Submodule.mem_top)

/-! ### The direct system `n ↦ Hom_{𝒪_X}(Iⁿ G, F)` -/

/-- The direct system `n ↦ Hom(Iⁿ G, F)`, with the restrictions to `Iᵐ G ⊆ Iⁿ G` as transition maps.
-/
noncomputable def idealPowSmulHomSystem (I : X.IdealSheafData) (G F : X.Modules) :
    ℕ ⥤ AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of (idealPowSmul I n G ⟶ F)
  map {m n} h := AddCommGrpCat.ofHom (Preadditive.leftComp F (idealPowSmulMap I G (leOfHom h)))
  map_id n := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ by
    change idealPowSmulMap I G (le_refl n) ≫ φ = φ
    rw [idealPowSmulMap_refl, Category.id_comp])
  map_comp {k m n} h h' := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦ by
    change idealPowSmulMap I G (leOfHom (h ≫ h')) ≫ φ
      = idealPowSmulMap I G (leOfHom h') ≫ (idealPowSmulMap I G (leOfHom h) ≫ φ)
    rw [← Category.assoc, idealPowSmulMap_comp])

/-- A transition map of the system `n ↦ Hom(Iⁿ G, F)` is the composition with an inclusion. -/
@[simp] theorem idealPowSmulHomSystem_map (I : X.IdealSheafData) (G F : X.Modules)
    {m n : ℕ} (h : m ⟶ n) (φ : idealPowSmul I m G ⟶ F) :
    (idealPowSmulHomSystem I G F).map h φ = idealPowSmulMap I G (leOfHom h) ≫ φ := rfl

/-! ### `Iⁿ G` and `G` agree away from the support of `I` -/

/-- On an open disjoint from the support of `I`, the modules `Iⁿ G` and `G` have the same sections.
-/
theorem bijective_val_idealPowerMultiple_of_disjoint (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X))
    {V : X.Opens} (hV : V ≤ U) :
    Function.Bijective (Subtype.val :
      ((idealPowerMultiple I n G).toSubmodule.obj (op V)) → Γ(G, V)) := by
  have htop := idealPowerMultiple_obj_eq_top_of_disjoint_support I n G hU hV
  refine ⟨Subtype.val_injective, fun s ↦ ?_⟩
  exact ⟨⟨s, htop ▸ Submodule.mem_top⟩, rfl⟩

/-- The restriction of `Iⁿ G ⟶ G` to an open disjoint from the support of `I` is bijective on
sections. -/
theorem isIso_idealPowerMultiple_ι_over_app (I : X.IdealSheafData) (n : ℕ)
    (G : X.Modules) {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X))
    (V : (Over U)ᵒᵖ) :
    IsIso (((SheafOfModules.forget (Sheaf.over X.ringCatSheaf U) ⋙
      PresheafOfModules.toPresheaf _).map
        ((idealPowerMultiple I n G).ι.over U)).app V) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact bijective_val_idealPowerMultiple_of_disjoint I n G hU (leOfHom V.unop.hom)

/-- The restriction of `Iⁿ G ⟶ G` to an open disjoint from the support of `I` is an isomorphism. -/
theorem isIso_idealPowerMultiple_ι_over (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X)) :
    IsIso ((idealPowerMultiple I n G).ι.over U) := by
  have := isIso_idealPowerMultiple_ι_over_app I n G hU
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (SheafOfModules.forget (Sheaf.over X.ringCatSheaf U) ⋙
    PresheafOfModules.toPresheaf _) (NatIso.isIso_of_isIso_app _) _

/-- The isomorphism `(Iⁿ G)|_U ≅ G|_U` for an open `U` disjoint from the support of `I`. -/
noncomputable def idealPowSmulOverIso (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X)) :
    (idealPowSmul I n G).over U ≅ G.over U :=
  @asIso _ _ _ _ ((idealPowerMultiple I n G).ι.over U)
    (isIso_idealPowerMultiple_ι_over I n G hU)

/-- The isomorphism `(Iⁿ G)|_U ≅ G|_U` is the restriction of the inclusion of `Iⁿ G` into `G`. -/
@[simp] theorem idealPowSmulOverIso_hom (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X)) :
    (idealPowSmulOverIso I n G hU).hom = (idealPowerMultiple I n G).ι.over U := rfl

/-- The isomorphisms `(Iⁿ G)|_U ≅ G|_U` are compatible with the inclusions. -/
theorem idealPowSmulMap_over_comp_hom (I : X.IdealSheafData) (G : X.Modules) {n m : ℕ}
    (h : n ≤ m) {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X)) :
    (idealPowSmulMap I G h).over U ≫ (idealPowSmulOverIso I n G hU).hom =
      (idealPowSmulOverIso I m G hU).hom :=
  ((SheafOfModules.overFunctor _ U).map_comp _ _).symm.trans
    (congrArg ((SheafOfModules.overFunctor _ U).map) (idealPowerMultipleMap_comp_ι I G h))

/-- The inverses of the isomorphisms `(Iⁿ G)|_U ≅ G|_U` are compatible with the inclusions. -/
theorem inv_comp_idealPowSmulMap_over (I : X.IdealSheafData) (G : X.Modules) {n m : ℕ}
    (h : n ≤ m) {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X)) :
    (idealPowSmulOverIso I m G hU).inv ≫ (idealPowSmulMap I G h).over U =
      (idealPowSmulOverIso I n G hU).inv := by
  have hf : (idealPowSmulMap I G h).over U
      = (idealPowSmulOverIso I m G hU).hom ≫ (idealPowSmulOverIso I n G hU).inv :=
    (Iso.eq_comp_inv _).mpr (idealPowSmulMap_over_comp_hom I G h hU)
  rw [hf, Iso.inv_hom_id_assoc]

/-! ### The canonical map -/

/-- The restriction `G|_U ⟶ F|_U` of a homomorphism `Iⁿ G ⟶ F` to an open `U` disjoint from the
support of `I`. -/
noncomputable def homRestrict (I : X.IdealSheafData) {G F : X.Modules} {U : X.Opens}
    (hU : Disjoint (U : Set X) (I.support : Set X)) {n : ℕ} (φ : idealPowSmul I n G ⟶ F) :
    G.over U ⟶ F.over U :=
  (idealPowSmulOverIso I n G hU).inv ≫ φ.over U

/-- On an open disjoint from the support of `I`, every section of `G` is a section of `Iⁿ G`. -/
theorem mem_idealPowerMultiple_of_le (I : X.IdealSheafData) (n : ℕ) (G : X.Modules)
    {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X)) {V : X.Opens} (hV : V ≤ U)
    (g : Γ(G, V)) :
    g ∈ (idealPowerMultiple I n G).toSubmodule.obj (op V) :=
  (idealPowerMultiple_obj_eq_top_of_disjoint_support I n G hU hV).ge Submodule.mem_top

/-- The inverse of `(Iⁿ G)|_U ≅ G|_U` sends a section of `G` to the same section of `Iⁿ G`. -/
theorem coe_idealPowSmulOverIso_inv_val_app (I : X.IdealSheafData) {n : ℕ}
    {G : X.Modules} {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X))
    (V : (Over U)ᵒᵖ) (g : Γ(G, V.unop.left)) :
    ((((idealPowSmulOverIso I n G hU).inv.val.app V).hom g).val : Γ(G, V.unop.left)) = g :=
  congrArg (fun f : (G.over U) ⟶ (G.over U) ↦ (f.val.app V).hom g)
    ((idealPowSmulOverIso I n G hU).inv_hom_id)

/-- The restriction to `U` of `φ : Iⁿ G ⟶ F` sends a section `g` of `G` to `φ(g)`. -/
theorem val_homRestrict_app (I : X.IdealSheafData) {n : ℕ} {G F : X.Modules}
    {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X))
    (φ : idealPowSmul I n G ⟶ F) (V : (Over U)ᵒᵖ) (g : Γ(G, V.unop.left)) :
    ((homRestrict I hU φ).val.app V).hom g
      = φ.app V.unop.left ⟨g, mem_idealPowerMultiple_of_le I n G hU (leOfHom V.unop.hom) g⟩ := by
  change φ.app V.unop.left (((idealPowSmulOverIso I n G hU).inv.val.app V).hom g) = _
  exact congrArg (φ.app V.unop.left)
    (Subtype.ext (coe_idealPowSmulOverIso_inv_val_app I hU V g))

/-- Restricting a morphism out of `Iⁿ G` to `U` is additive. -/
theorem homRestrict_add (I : X.IdealSheafData) {G F : X.Modules} {U : X.Opens}
    (hU : Disjoint (U : Set X) (I.support : Set X)) {n : ℕ}
    (φ ψ : idealPowSmul I n G ⟶ F) :
    homRestrict I hU (φ + ψ) = homRestrict I hU φ + homRestrict I hU ψ := by
  change (idealPowSmulOverIso I n G hU).inv ≫ (φ.over U + ψ.over U) = _
  exact Preadditive.comp_add _ _ _ _ _ _

/-- The restrictions to `U` of `φ : Iⁿ G ⟶ F` and of `Iᵐ G ⟶ Iⁿ G ⟶ F` are equal. -/
theorem homRestrict_idealPowSmulMap (I : X.IdealSheafData) {G F : X.Modules}
    {U : X.Opens} (hU : Disjoint (U : Set X) (I.support : Set X)) {n m : ℕ} (h : n ≤ m)
    (φ : idealPowSmul I n G ⟶ F) :
    homRestrict I hU (idealPowSmulMap I G h ≫ φ) = homRestrict I hU φ := by
  have hmc : (idealPowSmulMap I G h ≫ φ).over U
      = (idealPowSmulMap I G h).over U ≫ φ.over U :=
    (SheafOfModules.overFunctor _ U).map_comp _ _
  rw [homRestrict, homRestrict, hmc, ← Category.assoc,
    inv_comp_idealPowSmulMap_over I G h hU]

/-- The complement of the support of `I` is disjoint from that support. -/
theorem disjoint_supportCompl_support (I : X.IdealSheafData) :
    Disjoint ((I.support.compl : X.Opens) : Set X) (I.support : Set X) :=
  disjoint_compl_left

/-- The cocone of the restrictions `Hom(Iⁿ G, F) ⟶ Hom(G|_U, F|_U)`. -/
noncomputable def homRestrictCocone (I : X.IdealSheafData) (G F : X.Modules) :
    Limits.Cocone (idealPowSmulHomSystem I G F) where
  pt := AddCommGrpCat.of
    (G.over (I.support.compl : X.Opens) ⟶ F.over (I.support.compl : X.Opens))
  ι :=
    { app := fun n ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun φ : idealPowSmul I n G ⟶ F ↦
            homRestrict I (disjoint_supportCompl_support I) φ)
          (homRestrict_add I (disjoint_supportCompl_support I)))
      naturality := fun {m n} h ↦ by
        simp only [Functor.const_obj_map]
        exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ ↦
          homRestrict_idealPowSmulMap I (disjoint_supportCompl_support I) (leOfHom h) φ) }

/-- The canonical map `colimₙ Hom(Iⁿ G, F) ⟶ Hom(G|_U, F|_U)` for the complement `U` of the support
of `I`. -/
noncomputable def canonicalMapToHomRestrict (I : X.IdealSheafData) (G F : X.Modules) :
    Limits.colimit (idealPowSmulHomSystem I G F) ⟶
      AddCommGrpCat.of
        (G.over (I.support.compl : X.Opens) ⟶ F.over (I.support.compl : X.Opens)) :=
  Limits.colimit.desc _ (homRestrictCocone I G F)

/-- The canonical map sends the class of `φ : Iⁿ G ⟶ F` to its restriction. -/
theorem canonicalMapToHomRestrict_ι (I : X.IdealSheafData) (G F : X.Modules) (n : ℕ)
    (φ : idealPowSmul I n G ⟶ F) :
    canonicalMapToHomRestrict I G F
        (Limits.colimit.ι (idealPowSmulHomSystem I G F) n φ)
      = homRestrict I (disjoint_supportCompl_support I) φ :=
  congr($(Limits.colimit.ι_desc (homRestrictCocone I G F) n) φ)

end DCAG.AlgebraicGeometry.IdealPowerColimit

end
