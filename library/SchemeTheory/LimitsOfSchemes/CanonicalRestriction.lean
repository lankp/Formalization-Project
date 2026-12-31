/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/CanonicalRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.PullbackCanonical
public import SchemeTheory.LimitsOfSchemes.RestrictGlue

/-!
# Restricting a morphism of restrictions to a smaller open

For opens `Z ≤ W`, a morphism between the restrictions of two sheaves of modules to `W` restricts to
`Z`. Morphisms on the members of an open covering glue if they agree on the overlaps.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.restrictHomLE`: the restriction, by its action on sections.
* `DCAG.AlgebraicGeometry.ModuleLimits.restrictHomLEComp`: the restriction, by the isomorphisms of
  `AlgebraicGeometry.Scheme.Modules.restrictFunctor`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.canStep_canStep`: `canStep` along a composite.
* `DCAG.AlgebraicGeometry.ModuleLimits.restrictHomLE_eq_restrictHomLEComp`: the two restrictions
  agree.
* `DCAG.AlgebraicGeometry.ModuleLimits.exists_restrictFunctor_map_eq_of_restrictHomLE`: the glueing.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-! ### The composition law for `canStep` -/

/-- The canonical isomorphism carries the pullback of a morphism along `m` to its image under
`canStep`. -/
theorem canHom_comp_canStep {Zk Zj Zi : Scheme.{u}} (m : Zk ⟶ Zj) (g : Zj ⟶ Zi) (mg : Zk ⟶ Zi)
    (hmg : m ≫ g = mg) {F G : Zi.Modules}
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G) :
    canHom m g mg hmg F ≫ canStep m g mg hmg ψ
      = (Scheme.Modules.pullback m).map ψ ≫ canHom m g mg hmg G := by
  rw [canStep, ← canIso_hom m g mg hmg F, Iso.hom_inv_id_assoc, canIso_hom]

/-- A morphism between pullbacks along `mg` to which the canonical isomorphism carries the pullback
of `ψ` along `m` is `canStep m g mg hmg ψ`. -/
theorem eq_canStep_of_canHom_comp {Zk Zj Zi : Scheme.{u}} (m : Zk ⟶ Zj) (g : Zj ⟶ Zi)
    (mg : Zk ⟶ Zi) (hmg : m ≫ g = mg) {F G : Zi.Modules}
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G)
    (θ : (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G)
    (h : canHom m g mg hmg F ≫ θ = (Scheme.Modules.pullback m).map ψ ≫ canHom m g mg hmg G) :
    θ = canStep m g mg hmg ψ := by
  rw [← cancel_epi (canHom m g mg hmg F), h, canHom_comp_canStep]

/-- `canStep` along `u` and then along `v` is `canStep` along `v ≫ u`. -/
theorem canStep_canStep {T₃ T₂ T₁ Y : Scheme.{u}} (v : T₃ ⟶ T₂) (u : T₂ ⟶ T₁) (g : T₁ ⟶ Y)
    (vu : T₃ ⟶ T₁) (ug : T₂ ⟶ Y) (vug : T₃ ⟶ Y) (hvu : v ≫ u = vu) (hug : u ≫ g = ug)
    (hvug : v ≫ ug = vug) (hvu' : vu ≫ g = vug) {F G : Y.Modules}
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G) :
    canStep v ug vug hvug (canStep u g ug hug ψ) = canStep vu g vug hvu' ψ := by
  refine eq_canStep_of_canHom_comp vu g vug hvu' ψ _ ?_
  rw [← cancel_epi (canHom v u vu hvu ((Scheme.Modules.pullback g).obj F)),
    ← reassoc_of% (canHom_comp v u g vu ug vug hvu hug hvu' hvug F),
    canHom_comp_canStep v ug vug hvug, ← Functor.map_comp_assoc,
    canHom_comp_canStep u g ug hug ψ, Functor.map_comp, Category.assoc,
    canHom_comp v u g vu ug vug hvu hug hvu' hvug G,
    canHom_naturality_assoc v u vu hvu ψ]

section

variable {X : Scheme.{u}} {M N : X.Modules}

/-! ### Restriction of a morphism of restrictions to a smaller open -/

/-- The restriction to `Z` of a morphism between the restrictions of `M` and `N` to `W`, for
`Z ≤ W`. -/
noncomputable def restrictHomLE {W Z : X.Opens} (h : Z ≤ W)
    (η : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι) :
    Scheme.Modules.restrict M Z.ι ⟶ Scheme.Modules.restrict N Z.ι :=
  homOfSections
    (fun U m ↦ (N.restrictAppIso Z.ι U).inv
      (restrictHomSection η ((Scheme.Opens.ι_image_le _ U).trans h)
        ((M.restrictAppIso Z.ι U).hom m)))
    (fun U m m' ↦ by
      simp only [map_add, restrictHomSection_add])
    (fun U r m ↦ by
      simp only [Scheme.Modules.smul_restrictAppIso_hom_apply, restrictHomSection_smul,
        Scheme.Modules.smul_restrictAppIso_inv_apply, Iso.inv_hom_id_apply])
    (fun U V hUV m ↦ by
      simp only [Scheme.Modules.map_restrictAppIso_hom_apply,
        restrictHomSection_res η (Scheme.Hom.image_mono Z.ι hUV)
          ((Scheme.Opens.ι_image_le _ V).trans h),
        Scheme.Modules.restrictAppIso_inv_map_apply])

/-- The restriction to `Z` of a morphism of the restrictions to `W` acts on the sections over an
open contained in `Z` as the given morphism does. -/
theorem restrictHomSection_restrictHomLE {W Z : X.Opens} (h : Z ≤ W)
    (η : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι) {U : X.Opens}
    (hU : U ≤ Z) (m : Γ(M, U)) :
    restrictHomSection (restrictHomLE h η) hU m = restrictHomSection η (hU.trans h) m := by
  rw [restrictHomSection, restrictHomLE, homOfSections_app]
  simp only [Iso.inv_hom_id_apply]
  rw [restrictHomSection_res η (Scheme.Opens.image_preimage_ι hU).le (hU.trans h),
    presheaf_map_homOfLE_comp]
  simp

/-! ### The restriction through the composition isomorphisms -/

/-- Restricting a section from an open to itself gives it back. -/
theorem presheaf_map_homOfLE_self {Y : TopCat.{u}} (P : TopCat.Presheaf Ab.{u} Y)
    {U : Opens Y} (h : U ≤ U) (s : P.obj (op U)) : P.map (homOfLE h).op s = s := by
  simp

/-- `AlgebraicGeometry.Scheme.Modules.restrictAppIso` is the identity on sections. -/
theorem restrictAppIso_hom_apply {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M : X.Modules) (V : Y.Opens) (y : Γ(Scheme.Modules.restrict M f, V)) :
    (M.restrictAppIso f V).hom y = y := rfl

/-- The inverse of `AlgebraicGeometry.Scheme.Modules.restrictAppIso` is the identity on sections. -/
theorem restrictAppIso_inv_apply {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M : X.Modules) (V : Y.Opens) (x : Γ(M, f ''ᵁ V)) :
    (M.restrictAppIso f V).inv x = x := rfl

/-- The restriction of `φ` along an open immersion `f` acts on the sections over `V` as `φ` acts on
those over `f ''ᵁ V`. -/
theorem restrictFunctor_map_app {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f]
    {A B : Z.Modules} (φ : A ⟶ B) (V : Y.Opens) :
    ((Scheme.Modules.restrictFunctor f).map φ).app V = φ.app (f ''ᵁ V) := rfl

/-- `restrictHomSection` over `U` is the action of the morphism over any open of `W` with image `U`,
up to the restriction maps of an equality of opens. -/
theorem restrictHomSection_eq_app {W : X.Opens}
    (η : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    (B : W.toScheme.Opens) {U : X.Opens} (hU : U ≤ W) (hB : W.ι ''ᵁ B = U) (m : Γ(M, U)) :
    restrictHomSection η hU m
      = N.presheaf.map (homOfLE hB.ge).op (η.app B (M.presheaf.map (homOfLE hB.le).op m)) := by
  have key := presheaf_map_restrictHomSection η hU B hB.le m
  rw [restrictAppIso_inv_apply, restrictAppIso_hom_apply] at key
  rw [← key, presheaf_map_homOfLE_comp, presheaf_map_homOfLE_self]

/-- The image in `X` of an open of `Z ≤ W` is the image of its image in `W`. -/
theorem image_homOfLE_image {W Z : X.Opens} (h : Z ≤ W) (V : Z.toScheme.Opens) :
    W.ι ''ᵁ (X.homOfLE h ''ᵁ V) = Z.ι ''ᵁ V := by
  simp only [← Scheme.Hom.comp_image, Scheme.homOfLE_ι]

/-- The restriction to `Z` of a morphism of the restrictions of `M` and `N` to `W`, for `Z ≤ W`,
through the composition and congruence isomorphisms of
`AlgebraicGeometry.Scheme.Modules.restrictFunctor`. -/
noncomputable def restrictHomLEComp {W Z : X.Opens} (h : Z ≤ W)
    (η : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι) :
    Scheme.Modules.restrict M Z.ι ⟶ Scheme.Modules.restrict N Z.ι :=
  (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).inv.app M ≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) W.ι).hom.app M ≫
    (Scheme.Modules.restrictFunctor (X.homOfLE h)).map η ≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) W.ι).inv.app N ≫
    (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).hom.app N

/-- `restrictHomLEComp` on the sections over an open of `Z` is the action of `η` over its image in
`W`, up to the restriction maps of an equality of opens. -/
theorem restrictHomLEComp_app {W Z : X.Opens} (h : Z ≤ W)
    (η : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    (V : Z.toScheme.Opens) :
    (restrictHomLEComp h η).app V
      = M.presheaf.map (homOfLE (image_homOfLE_image h V).le).op ≫
          η.app (X.homOfLE h ''ᵁ V) ≫
          N.presheaf.map (homOfLE (image_homOfLE_image h V).ge).op := by
  have e₁ : W.ι ''ᵁ (X.homOfLE h ''ᵁ V) = (X.homOfLE h ≫ W.ι) ''ᵁ V :=
    (Scheme.Hom.comp_image (X.homOfLE h) W.ι V).symm
  have e₂ : (X.homOfLE h ≫ W.ι) ''ᵁ V = Z.ι ''ᵁ V := by
    simp only [Scheme.homOfLE_ι]
  have hsplit : (restrictHomLEComp h η).app V
      = M.presheaf.map (eqToHom e₂).op ≫ M.presheaf.map (eqToHom e₁).op ≫
          η.app (X.homOfLE h ''ᵁ V) ≫ N.presheaf.map (eqToHom e₁.symm).op ≫
          N.presheaf.map (eqToHom e₂.symm).op := by
    rw [restrictHomLEComp]
    simp only [Scheme.Modules.Hom.comp_app]
    simp only [Scheme.Modules.restrictFunctorCongr_inv_app_app,
      Scheme.Modules.restrictFunctorCongr_hom_app_app,
      Scheme.Modules.restrictFunctorComp_hom_app_app,
      Scheme.Modules.restrictFunctorComp_inv_app_app, restrictFunctor_map_app]
    rfl
  rw [hsplit, ← Functor.map_comp_assoc]
  exact congrArg (M.presheaf.map _ ≫ η.app _ ≫ ·) (N.presheaf.map_comp _ _).symm

/-- `restrictHomLEComp_app` on a section. -/
theorem restrictHomLEComp_app_apply {W Z : X.Opens} (h : Z ≤ W)
    (η : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι)
    (V : Z.toScheme.Opens) (x : Γ(M, Z.ι ''ᵁ V)) :
    (restrictHomLEComp h η).app V x
      = N.presheaf.map (homOfLE (image_homOfLE_image h V).ge).op
          (η.app (X.homOfLE h ''ᵁ V)
            (M.presheaf.map (homOfLE (image_homOfLE_image h V).le).op x)) :=
  ConcreteCategory.congr_hom (restrictHomLEComp_app h η V) x

/-- `restrictHomLE` and `restrictHomLEComp` agree. -/
theorem restrictHomLE_eq_restrictHomLEComp {W Z : X.Opens} (h : Z ≤ W)
    (η : Scheme.Modules.restrict M W.ι ⟶ Scheme.Modules.restrict N W.ι) :
    restrictHomLE h η = restrictHomLEComp h η := by
  refine restrictFunctor_map_eq_of_restrictHomSection fun U hU m ↦ ?_
  have hZU : Z.ι ''ᵁ (Z.ι ⁻¹ᵁ U) = U := Scheme.Opens.image_preimage_ι hU
  have hB : W.ι ''ᵁ (X.homOfLE h ''ᵁ (Z.ι ⁻¹ᵁ U)) = U :=
    (image_homOfLE_image h (Z.ι ⁻¹ᵁ U)).trans hZU
  rw [restrictHomSection_restrictHomLE h η hU,
    restrictHomSection_eq_app η (X.homOfLE h ''ᵁ (Z.ι ⁻¹ᵁ U)) (hU.trans h) hB m,
    restrictHomSection_eq_app _ (Z.ι ⁻¹ᵁ U) hU hZU m,
    restrictHomLEComp_app_apply h η (Z.ι ⁻¹ᵁ U), presheaf_map_homOfLE_comp]
  exact (presheaf_map_homOfLE_comp N.presheaf _ _ _).symm

/-- Two morphisms of the restrictions of `M` and `N` to opens `W₁` and `W₂` act in the same way on
the sections over an open contained in both if their restrictions to an open containing the
intersection agree. -/
theorem restrictHomSection_eq_of_restrictHomLE_eq {W₁ W₂ Z : X.Opens} (h₁ : Z ≤ W₁)
    (h₂ : Z ≤ W₂) {η₁ : Scheme.Modules.restrict M W₁.ι ⟶ Scheme.Modules.restrict N W₁.ι}
    {η₂ : Scheme.Modules.restrict M W₂.ι ⟶ Scheme.Modules.restrict N W₂.ι}
    (h : restrictHomLE h₁ η₁ = restrictHomLE h₂ η₂) {U : X.Opens} (hU₁ : U ≤ W₁) (hU₂ : U ≤ W₂)
    (hUZ : U ≤ Z) (m : Γ(M, U)) :
    restrictHomSection η₁ hU₁ m = restrictHomSection η₂ hU₂ m := by
  rw [← restrictHomSection_restrictHomLE h₁ η₁ hUZ, h,
    restrictHomSection_restrictHomLE h₂ η₂ hUZ]

/-- Morphisms of the restrictions of `M` and `N` to the members of an open covering which agree on
the overlaps are the restrictions of a morphism `M ⟶ N`. -/
theorem exists_restrictFunctor_map_eq_of_restrictHomLE {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : X, ∃ a, x ∈ W a)
    (η : ∀ a, Scheme.Modules.restrict M (W a).ι ⟶ Scheme.Modules.restrict N (W a).ι)
    (Z : ι → ι → X.Opens) (hZ₁ : ∀ a b, Z a b ≤ W a) (hZ₂ : ∀ a b, Z a b ≤ W b)
    (hZ : ∀ a b, W a ⊓ W b ≤ Z a b)
    (hagree : ∀ a b, restrictHomLE (hZ₁ a b) (η a) = restrictHomLE (hZ₂ a b) (η b)) :
    ∃ φ : M ⟶ N, ∀ a, (Scheme.Modules.restrictFunctor (W a).ι).map φ = η a :=
  exists_restrictFunctor_map_eq_of_cover W hW η fun a b _U ha hb m ↦
    restrictHomSection_eq_of_restrictHomLE_eq (hZ₁ a b) (hZ₂ a b) (hagree a b) ha hb
      ((le_inf ha hb).trans (hZ a b)) m

/-- `exists_restrictFunctor_map_eq_of_restrictHomLE` with `restrictHomLEComp`. -/
theorem exists_restrictFunctor_map_eq_of_restrictHomLEComp {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : X, ∃ a, x ∈ W a)
    (η : ∀ a, Scheme.Modules.restrict M (W a).ι ⟶ Scheme.Modules.restrict N (W a).ι)
    (Z : ι → ι → X.Opens) (hZ₁ : ∀ a b, Z a b ≤ W a) (hZ₂ : ∀ a b, Z a b ≤ W b)
    (hZ : ∀ a b, W a ⊓ W b ≤ Z a b)
    (hagree : ∀ a b, restrictHomLEComp (hZ₁ a b) (η a) = restrictHomLEComp (hZ₂ a b) (η b)) :
    ∃ φ : M ⟶ N, ∀ a, (Scheme.Modules.restrictFunctor (W a).ι).map φ = η a :=
  exists_restrictFunctor_map_eq_of_restrictHomLE W hW η Z hZ₁ hZ₂ hZ fun a b ↦
    (restrictHomLE_eq_restrictHomLEComp (hZ₁ a b) (η a)).trans
      ((hagree a b).trans (restrictHomLE_eq_restrictHomLEComp (hZ₂ a b) (η b)).symm)

end

end DCAG.AlgebraicGeometry.ModuleLimits
