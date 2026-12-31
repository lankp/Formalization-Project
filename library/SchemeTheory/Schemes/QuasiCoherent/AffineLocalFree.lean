/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineLocalFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite

/-!
# Quasi-coherent modules on an affine open

Let `U` be an affine open of a scheme `X`. The restriction of a quasi-coherent module `F` along the
open immersion `Spec Γ(X, U) ⟶ X` is the sheaf associated to `Γ(F, U)`. A trivialization of `F`
along an open immersion `g : Y ⟶ X` gives one on an open of `X`.

## Main definitions

* `DCAG.Modules.freeRestrictIso`: the restriction of a free module along an open immersion is free.
* `DCAG.Modules.restrictImageIso`: the restriction of `F` to an open `W` of `Y` is that to `g ''ᵁ
  W`.
* `DCAG.Modules.tildeIsoRestrictFromSpec`: the restriction of `F` to `Spec Γ(X, U)`.

## Main results

* `DCAG.Modules.exists_restrict_iso_free_of_isOpenImmersion`: the trivialization on an open of `X`.

## References

* [Stacks Project, Tag 01IA](https://stacks.math.columbia.edu/tag/01IA)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange
open AlgebraicGeometry.Scheme.Modules (restrictFunctor restrictFunctorComp restrictFunctorCongr
  restrictFunctorId)

universe u

namespace DCAG.Modules

variable {X : Scheme.{u}}

/-- The restriction of a free module along an open immersion is free on the same index type. -/
noncomputable def freeRestrictIso {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (I : Type u) :
    SheafOfModules.free (R := Y.ringCatSheaf) I ≅
      (restrictFunctor f).obj (SheafOfModules.free I) :=
  letI F := restrictFunctor f
  letI h : Limits.PreservesColimitsOfShape.{u, u} (Discrete I) F :=
    Functor.instPreservesColimitsOfShapeOfIsLeftAdjoint.{u, u, u, u + 1, u, u + 1} F
  @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ F I h
    (Scheme.Modules.restrictUnitIso f).symm

/-- Finite local freeness of rank `r` only depends on the isomorphism class of the module. -/
theorem isFiniteLocallyFreeOfRank_of_iso {F G : X.Modules} (e : F ≅ G) (r : ℕ)
    (h : F.IsFiniteLocallyFreeOfRank r) : G.IsFiniteLocallyFreeOfRank r := fun x ↦
  let ⟨U, hU, hi⟩ := h x
  ⟨U, hU, ⟨(restrictFunctor U.ι).mapIso e.symm ≪≫ hi.some⟩⟩

/-- For an open immersion `g : Y ⟶ X` and an open `W` of `Y`, the restriction of `F` to `W` is the
restriction to `g ''ᵁ W` along the isomorphism of `W` with `g ''ᵁ W`. -/
noncomputable def restrictImageIso {Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
    (W : Y.Opens) (F : X.Modules) :
    (F.restrict g).restrict W.ι ≅ (F.restrict (g ''ᵁ W).ι).restrict (g.isoImage W).hom :=
  ((restrictFunctorComp W.ι g).symm ≪≫
    (restrictFunctorCongr (Scheme.Hom.isoImage_hom_ι g W)).symm ≪≫
    restrictFunctorComp (g.isoImage W).hom (g ''ᵁ W).ι).app F

/-- If the restriction of `F` along an open immersion `g` is finite locally free of rank `r`, then
every point of the image of `g` has an open neighbourhood in this image on which `F` is free of
rank `r`. -/
theorem exists_restrict_iso_free_of_isOpenImmersion {Y : Scheme.{u}} (g : Y ⟶ X)
    [IsOpenImmersion g] (F : X.Modules) (r : ℕ) (y : Y)
    (h : (F.restrict g).IsFiniteLocallyFreeOfRank r) :
    ∃ U : X.Opens, g.base y ∈ U ∧ U ≤ g.opensRange ∧
      Nonempty (F.restrict U.ι ≅ SheafOfModules.free.{u} (ULift (Fin r))) := by
  obtain ⟨W, hW, ⟨e⟩⟩ := h y
  let e₀ := g.isoImage W
  let iso₂ : restrictFunctor e₀.hom ⋙ restrictFunctor e₀.inv ≅ 𝟭 _ :=
    (restrictFunctorComp e₀.inv e₀.hom).symm ≪≫
      restrictFunctorCongr e₀.inv_hom_id ≪≫ restrictFunctorId
  refine ⟨g ''ᵁ W, ⟨y, hW, rfl⟩, ?_, ⟨?_⟩⟩
  · rintro _ ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩
  exact (iso₂.app (F.restrict (g ''ᵁ W).ι)).symm ≪≫
    (restrictFunctor e₀.inv).mapIso ((restrictImageIso g W F).symm ≪≫ e) ≪≫
    (freeRestrictIso e₀.inv (ULift (Fin r))).symm

/-- The image of the open immersion `Spec Γ(X, U) ⟶ X` is `U`. -/
theorem image_top_fromSpec {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
  (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec

/-- The global sections of the restriction of `F` to `Spec Γ(X, U)` are `Γ(F, U)`. -/
noncomputable def restrictFromSpecSectionsEquiv (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Γ(F.restrict hU.fromSpec, (⊤ : (Spec Γ(X, U)).Opens)) ≃ₗ[Γ(X, U)] Γ(F, U) :=
  (restrictSectionsEquiv F hU ⊤).trans
    (sectionsCongrSelf F (image_top_fromSpec hU) (fromSpec_image_le hU ⊤))

/-- Let `U` be an affine open of `X`.  The restriction of a quasi-coherent module `F` to
`Spec Γ(X, U)` is the sheaf associated to the `Γ(X, U)`-module `Γ(F, U)`. -/
noncomputable def tildeIsoRestrictFromSpec (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) :
    tilde (R := Γ(X, U)) (ModuleCat.of Γ(X, U) Γ(F, U)) ≅ F.restrict hU.fromSpec :=
  haveI h : IsIso (F.restrict hU.fromSpec).fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ _).mp inferInstance
  (tilde.functor _).mapIso (restrictFromSpecSectionsEquiv F hU).symm.toModuleIso ≪≫
    @asIso _ _ _ _ (F.restrict hU.fromSpec).fromTildeΓ h

/-- **The sections of a quasi-coherent module on an affine open determine its local freeness.**
If `Γ(F, U)` is a finite locally free `Γ(X, U)`-module of rank `r`, the restriction of `F` to
`Spec Γ(X, U)` is a finite locally free `𝒪`-module of rank `r`.

This is `AlgebraicGeometry.isFiniteLocallyFreeOfRank_tilde_iff` of Stacks Tag 05JM,
transported along `DCAG.Modules.tildeIsoRestrictFromSpec`. -/
theorem isFiniteLocallyFreeOfRank_restrict_fromSpec (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (r : ℕ)
    (h : Module.IsFiniteLocallyFreeOfRank Γ(X, U) Γ(F, U) r) :
    (F.restrict hU.fromSpec).IsFiniteLocallyFreeOfRank r :=
  isFiniteLocallyFreeOfRank_of_iso (tildeIsoRestrictFromSpec F hU) r
    ((AlgebraicGeometry.isFiniteLocallyFreeOfRank_tilde_iff Γ(X, U) Γ(F, U) r).mpr h)

/-- **Finite local freeness of rank `r` is affine-local on sections.** A quasi-coherent
`𝒪_X`-module each of whose points lies in an affine open `U` with `Γ(F, U)` a finite locally
free `Γ(X, U)`-module of rank `r` is a finite locally free `𝒪_X`-module of rank `r`.

The point lies in the image of `AlgebraicGeometry.IsAffineOpen.fromSpec` of such a `U`, where
`DCAG.Modules.isFiniteLocallyFreeOfRank_restrict_fromSpec` applies; the trivialisation is
transported back to an open of `X` by
`DCAG.Modules.exists_restrict_iso_free_of_isOpenImmersion`. -/
theorem isFiniteLocallyFreeOfRank_of_module_affineOpens (F : X.Modules) [F.IsQuasicoherent]
    (r : ℕ) (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Module.IsFiniteLocallyFreeOfRank Γ(X, U.1) Γ(F, U.1) r) :
    F.IsFiniteLocallyFreeOfRank r := by
  intro x
  obtain ⟨U, hxU, hmod⟩ := h x
  have hU : IsAffineOpen U.1 := U.2
  have hx : x ∈ Set.range hU.fromSpec.base := by
    rwa [← Scheme.Hom.coe_opensRange, hU.opensRange_fromSpec]
  obtain ⟨y, hy⟩ := hx
  obtain ⟨V, hxV, -, hfree⟩ := exists_restrict_iso_free_of_isOpenImmersion hU.fromSpec F r y
    (isFiniteLocallyFreeOfRank_restrict_fromSpec F hU r hmod)
  exact ⟨V, hy ▸ hxV, hfree⟩

end DCAG.Modules
