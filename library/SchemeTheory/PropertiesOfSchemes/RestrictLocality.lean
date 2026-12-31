/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/RestrictLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.MorphismsOfSchemes.Support.Pullback
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic

/-!
# Modules of finite type are local on a scheme

## Main definitions

* `AlgebraicGeometry.generatingSectionsRestrictImage`: generating sections of `(M|_U)|_W` as
  generating sections of `M` over the image of `W`.
* `AlgebraicGeometry.restrictTopRestrictIso`: restricting a module to `⊤` and back is the identity.

## Main results

* `AlgebraicGeometry.isFiniteType_of_iSup_eq_top`: a module is of finite type if its restrictions to
  the members of an open cover are.

## References

* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace

universe u w

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-! ### Restriction along an open immersion -/

/-- A module isomorphic to a quasi-coherent one is quasi-coherent. -/
theorem isQuasicoherent_of_modulesIso {M N : X.Modules} (e : M ≅ N) (h : M.IsQuasicoherent) :
    N.IsQuasicoherent :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf) e h

/-! ### Transport along an isomorphism of schemes -/

open DCAG.AlgebraicGeometry.CoherentTFAE in
/-- A module is of finite type if its restriction along an isomorphism of schemes is. -/
theorem isFiniteType_of_restrict_iso {A : Scheme.{u}} (e : A ≅ Y) (G : Y.Modules)
    (h : (G.restrict e.hom).IsFiniteType) : G.IsFiniteType :=
  have _h0 : (G.restrict e.hom).IsFiniteType := h
  have h1 : ((G.restrict e.hom).restrict e.inv).IsFiniteType := isFiniteType_restrict _ _
  have _h2 : ((G.restrict e.symm.inv).restrict e.symm.hom).IsFiniteType := h1
  DCAG.SheafOfModules.isFiniteType_of_iso.{u} (restrictIsoSelf e.symm G)

open DCAG.AlgebraicGeometry.CoherentTFAE in
/-- A module is quasi-coherent if its restriction along an isomorphism of schemes is. -/
theorem isQuasicoherent_of_restrict_iso {A : Scheme.{u}} (e : A ≅ Y) (G : Y.Modules)
    (h : (G.restrict e.hom).IsQuasicoherent) : G.IsQuasicoherent :=
  have _h0 : (G.restrict e.hom).IsQuasicoherent := h
  have h1 : ((G.restrict e.hom).restrict e.inv).IsQuasicoherent := inferInstance
  isQuasicoherent_of_modulesIso (restrictIsoSelf e.symm G) h1

/-! ### Locality on a family of opens covering the whole scheme -/

/-- Generating sections of `(M|_U)|_W`, for an open `W` of the open subscheme `U`, as generating
sections of the restriction of `M` to the image of `W`. -/
noncomputable def generatingSectionsRestrictImage {M : X.Modules} (U : X.Opens)
    (W : U.toScheme.Opens) (σ : ((M.restrict U.ι).restrict W.ι).GeneratingSections) :
    (M.restrict (U.ι ''ᵁ W).ι).GeneratingSections :=
  let e := U.ι.isoImage W
  let iso₁ : Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.restrictFunctor W.ι ≅
      Scheme.Modules.restrictFunctor (U.ι ''ᵁ W).ι ⋙ Scheme.Modules.restrictFunctor e.hom :=
    (Scheme.Modules.restrictFunctorComp W.ι U.ι).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr (Scheme.Hom.isoImage_hom_ι U.ι W)).symm ≪≫
      Scheme.Modules.restrictFunctorComp e.hom (U.ι ''ᵁ W).ι
  let iso₂ : Scheme.Modules.restrictFunctor e.hom ⋙
      Scheme.Modules.restrictFunctor e.inv ≅ 𝟭 _ :=
    (Scheme.Modules.restrictFunctorComp e.inv e.hom).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.inv_hom_id ≪≫ Scheme.Modules.restrictFunctorId
  GeneratingSections.equivOfIso (iso₂.app (M.restrict (U.ι ''ᵁ W).ι))
    (DCAG.AlgebraicGeometry.CoherentTFAE.generatingSectionsRestrict e.inv
      (GeneratingSections.equivOfIso (iso₁.app M) σ))

/-- The generating sections `generatingSectionsRestrictImage U W σ` are indexed by the index type of
`σ`. -/
@[simp]
theorem generatingSectionsRestrictImage_I {M : X.Modules} (U : X.Opens) (W : U.toScheme.Opens)
    (σ : ((M.restrict U.ι).restrict W.ι).GeneratingSections) :
    (generatingSectionsRestrictImage U W σ).I = σ.I :=
  rfl

/-- A module is of finite type if its restrictions to the members of an open cover are, for a cover
indexed in the universe of the scheme. -/
private theorem isFiniteType_of_iSup_eq_top_aux (M : X.Modules) {I : Type u} (W : I → X.Opens)
    (hW : ⨆ i, W i = ⊤) (h : ∀ i, (M.restrict (W i).ι).IsFiniteType) : M.IsFiniteType := by
  choose D hD using fun i ↦ (h i).exists_localGeneratorsData
  have hcov (i : I) : ⨆ k, (D i).X k = ⊤ :=
    (Opens.coversTop_iff (T := (W i).toScheme.carrier) (D i).X).mp (D i).coversTop
  have key (i : I) : ⨆ k, (W i).ι ''ᵁ (D i).X k = W i :=
    (Scheme.Hom.image_iSup (W i).ι (D i).X).symm.trans <| by
      rw [hcov i]; exact (W i).ι_image_top
  have hcover : ⨆ j : Σ i, (D i).I, (W j.1).ι ''ᵁ (D j.1).X j.2 = ⊤ := by
    rw [iSup_sigma]
    exact (iSup_congr key).trans hW
  refine DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_restrict_generatingSections M
    (I := Σ i, (D i).I) (fun j ↦ (W j.1).ι ''ᵁ (D j.1).X j.2) hcover
    (fun j ↦ generatingSectionsRestrictImage (W j.1) ((D j.1).X j.2)
      (DCAG.AlgebraicGeometry.CoherentFinite.generatingSectionsOfOver ((D j.1).X j.2)
        (M.restrict (W j.1).ι) ((D j.1).generators j.2)))
    fun j ↦ ((hD j.1).isFiniteType j.2).finite

/-- A module is of finite type if its restrictions to the members of an open cover are. -/
theorem isFiniteType_of_iSup_eq_top (M : X.Modules) {I : Type*} (W : I → X.Opens)
    (hW : ⨆ i, W i = ⊤) (h : ∀ i, (M.restrict (W i).ι).IsFiniteType) : M.IsFiniteType := by
  refine isFiniteType_of_iSup_eq_top_aux M (I := (Set.range W : Set X.Opens))
    (fun V ↦ (V : X.Opens)) ?_ ?_
  · rw [← hW]; exact (sSup_eq_iSup' (Set.range W)).symm
  · rintro ⟨V, i, rfl⟩
    exact h i

/-! ### Restriction to the top open -/

/-- Restricting a module to `⊤` and back is the identity. -/
noncomputable def restrictTopRestrictIso (M : X.Modules) :
    (M.restrict (⊤ : X.Opens).ι).restrict X.topIso.inv ≅ M :=
  DCAG.AlgebraicGeometry.CoherentTFAE.restrictIsoSelf X.topIso.symm M

/-- The restriction of `M` to `⊤` is of finite type if and only if `M` is. -/
theorem isFiniteType_restrict_top_iff (M : X.Modules) :
    (M.restrict (⊤ : X.Opens).ι).IsFiniteType ↔ M.IsFiniteType := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · have := hM
    have := DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict X.topIso.inv
      (M.restrict (⊤ : X.Opens).ι)
    exact DCAG.SheafOfModules.isFiniteType_of_iso.{u} (restrictTopRestrictIso M)
  · have := hM
    exact DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict (⊤ : X.Opens).ι M

end AlgebraicGeometry
