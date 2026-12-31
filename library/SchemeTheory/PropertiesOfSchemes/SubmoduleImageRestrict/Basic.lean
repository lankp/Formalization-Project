/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmoduleImageRestrict/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SubmoduleGlueOpens.Basic
public import SchemeTheory.PropertiesOfSchemes.SubmodulePrimitives.Image
public import SchemeTheory.PropertiesOfSchemes.SubmoduleRestrict.Basic

/-!
# Restriction of the image of a morphism along an open immersion

## Main results

* `DCAG.AlgebraicGeometry.SubmodulePrimitives.restrictTo_ofHom`: the image commutes with restriction
  along an open immersion.
* `DCAG.AlgebraicGeometry.SubmodulePrimitives.ofHom_eq_of_iso`: isomorphic monomorphisms to `F` have
  the same image.

## References

* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.SubmodulePrimitives

open DCAG.AlgebraicGeometry.SubmoduleRestrict

variable {Y X : Scheme.{u}} {F : X.Modules}

/-- The restriction of the image of `φ` along an open immersion is the image of the restriction of
`φ`. -/
theorem restrictTo_ofHom (f : Y ⟶ X) [IsOpenImmersion f] {A : X.Modules} (φ : A ⟶ F) :
    restrictTo f (ofHom φ) =
      ofHom ((Scheme.Modules.restrictFunctor f).map φ) := by
  refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V ↦ ?_)
  obtain ⟨V⟩ := V
  refine SetLike.ext fun x ↦ ?_
  refine (mem_restrictTo f (ofHom φ) x).trans ((mem_ofHom_iff φ x).trans
    (Iff.trans ?_ (mem_ofHom_iff ((Scheme.Modules.restrictFunctor f).map φ) x).symm))
  constructor
  · intro h y hy
    obtain ⟨Z, hZ, hfyZ, t, ht⟩ := h (f.base y) ⟨y, hy, rfl⟩
    have hle : f ''ᵁ (V ⊓ f ⁻¹ᵁ Z) ≤ Z :=
      (f.image_mono inf_le_right).trans (f.image_preimage_le Z)
    refine ⟨V ⊓ f ⁻¹ᵁ Z, inf_le_left, ⟨hy, hfyZ⟩, A.val.map (homOfLE hle).op t, ?_⟩
    have step : (F.val.map (homOfLE hle).op).hom ((φ.val.app (op Z)).hom t) =
        (F.presheaf.map (homOfLE (hle.trans hZ)).op).hom x := by
      rw [show (φ.val.app (op Z)).hom t = (F.presheaf.map (homOfLE hZ).op).hom x from ht]
      exact DCAG.AlgebraicGeometry.SubmoduleGlueOpens.valRes_res hZ hle x
    exact (PresheafOfModules.naturality_apply φ.val (homOfLE hle).op t).trans step
  · rintro h _ ⟨y, hy, rfl⟩
    obtain ⟨V', hV', hyV', t, ht⟩ := h y hy
    exact ⟨f ''ᵁ V', f.image_mono hV', ⟨y, hyV', rfl⟩, t, ht⟩

/-- Two monomorphisms to `F` that correspond under an isomorphism of their sources have the same
image. -/
theorem ofHom_eq_of_iso {A B : X.Modules} {φ : A ⟶ F} {ψ : B ⟶ F} [Mono φ] [Mono ψ]
    (e : A ≅ B) (he : e.hom ≫ ψ = φ) : ofHom φ = ofHom ψ := by
  refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V ↦ ?_)
  obtain ⟨V⟩ := V
  have hcomp : ∀ a : Γ(A, V),
      (ψ.val.app (op V)).hom ((e.hom.val.app (op V)).hom a) = (φ.val.app (op V)).hom a :=
    fun a ↦ DFunLike.congr_fun (congrArg (fun g : A ⟶ F ↦ (g.val.app (op V)).hom) he) a
  rw [obj_ofHom_of_mono φ V, obj_ofHom_of_mono ψ V]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨(e.hom.val.app (op V)).hom t, hcomp t⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective (e.hom.app V)).1
      (Scheme.Modules.Hom.isIso_iff_isIso_app.1 (inferInstanceAs (IsIso e.hom)) V)).2 t
    exact ⟨a, (hcomp a).symm.trans (congrArg (ψ.val.app (op V)).hom ha)⟩

/-- If the restriction of `ψ` along an open immersion is isomorphic to a monomorphism `φ` over
`F.restrict f`, then the image of `ψ` restricts to that of `φ`. -/
theorem restrictTo_ofHom_eq_of_iso (f : Y ⟶ X) [IsOpenImmersion f] {A : Y.Modules}
    {H : X.Modules} (ψ : H ⟶ F) (φ : A ⟶ F.restrict f)
    [Mono φ] [Mono ((Scheme.Modules.restrictFunctor f).map ψ)]
    (e : Scheme.Modules.restrict H f ≅ A)
    (he : e.hom ≫ φ = (Scheme.Modules.restrictFunctor f).map ψ) :
    restrictTo f (ofHom ψ) = ofHom φ :=
  (restrictTo_ofHom f ψ).trans (ofHom_eq_of_iso e he)

end DCAG.AlgebraicGeometry.SubmodulePrimitives
