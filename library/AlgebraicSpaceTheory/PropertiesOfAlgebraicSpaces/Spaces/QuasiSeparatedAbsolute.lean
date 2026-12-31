/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiSeparatedAbsolute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuasiSeparatedAtlas
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Quasi-separated algebraic spaces and étale atlases

## Main results

* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_etaleAtlas_quasiCompact_projection`: a
  sheaf `F` with a surjective étale morphism from a quasi-separated scheme `U` and a quasi-compact
  projection `U ×_F U ⟶ U` is quasi-separated.
* `AlgebraicGeometry.Space.isQuasiSeparated_of_etaleAtlas_quasiCompact_projection`: an algebraic
  space `X` with a surjective étale morphism from a quasi-separated scheme `U` and a quasi-compact
  projection `U ×_X U ⟶ U` is quasi-separated.

## References

* [Stacks Project, Tag 07S4](https://stacks.math.columbia.edu/tag/07S4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.OverShriek

universe u

namespace AlgebraicGeometry.Space

/-- A scheme is quasi-separated if and only if its morphism to the terminal scheme is. -/
private theorem quasiSeparatedSpace_iff_quasiSeparated_of_hom_terminal {X : Scheme.{u}}
    (f : X ⟶ ⊤_ Scheme.{u}) : QuasiSeparatedSpace X ↔ QuasiSeparated f := by
  rw [quasiSeparatedSpace_iff_quasiSeparated, terminal.hom_ext (terminal.from X) f]

/-- A sheaf `F` with a surjective étale morphism from a quasi-separated scheme `U` and a
quasi-compact projection `U ×_F U ⟶ U` is quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_of_etaleAtlas_quasiCompact_projection
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    (hq_surj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hq_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hU : QuasiSeparated (B.inclusion.map U.hom ≫ terminal.from S))
    {R : BigFppfOver B S hS} {r₁ r₂ : R ⟶ U}
    (hR : IsPullback (yoneda.map r₁) (yoneda.map r₂) q q)
    (hr : QuasiCompact ((BigFppfOver.toScheme B S hS).map r₂)) :
    IsAbsolutelyQuasiSeparated B S hS F := by
  set g : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩ with hg
  have halg := isAlgebraicSpace_relocalize B (B.obj hS) (B.obj B.contains_terminal) g F hF
  have hpb := isPullback_relocalize_atlas B (B.obj hS) (B.obj B.contains_terminal) g (q := q)
    (r₁ := r₁) (r₂ := r₂) hR
  have key (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
      (hq : (MorphismProperty.presheaf (MorphismProperty.inverseImage P
        (BigFppfOver.toScheme B S hS))) q) :=
    MorphismProperty.RespectsIso.precomp _ ((relocalizeYonedaIso g).app U).inv _
      (@presheaf_map_relocalize _ _ _ _ g
        (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS))
        (MorphismProperty.inverseImage P (BigFppfOver.toScheme B _ B.contains_terminal))
        (MorphismProperty.RespectsIso.inverseImage _ _) (fun _ hk ↦ hk) _ _ _ hq)
  have _ : MorphismProperty.RespectsIso (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have _ : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hUqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj
      ((Over.map g).obj U)) :=
    (quasiSeparatedSpace_iff_quasiSeparated_of_hom_terminal _).2 hU
  have _ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  have hr' := presheaf_yoneda_map_of_inverseImage B (⊤_ Scheme.{u}) B.contains_terminal
    (P := @QuasiCompact.{u}) inferInstance ((Over.map g).map r₂) hr
  refine isQuasiSeparatedOver_of_etaleAtlas_quasiCompact_projection B _ B.contains_terminal _ halg
    ⟨(Over.map g).obj U, _, hUqs, key _ hq_surj, key _ hq_etale, Or.inr ?_⟩
  refine (MorphismProperty.cancel_left_of_respectsIso _ hpb.isoPullback.hom _).1 ?_
  rw [hpb.isoPullback_hom_snd]
  exact hr'

/-- An algebraic space `X` with a surjective étale morphism from a quasi-separated scheme `U` and a
quasi-compact projection `U ×_X U ⟶ U` is quasi-separated. -/
@[stacks 07S4]
theorem isQuasiSeparated_of_etaleAtlas_quasiCompact_projection
    (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    (hAtlas : ∃ (U : BigFppfOver B S hS)
        (q : yoneda.obj U ⟶ X),
      QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) q ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) q ∧
      ((MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) (pullback.fst q q) ∨
       (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) (pullback.snd q q))) :
    IsAbsolutelyQuasiSeparated B S hS X := by
  obtain ⟨U, q, hUqs, hq_surj, hq_etale, hdisj⟩ := hAtlas
  have hU : QuasiSeparated (B.inclusion.map U.hom ≫ terminal.from S) :=
    (quasiSeparatedSpace_iff_quasiSeparated_of_hom_terminal _).1 hUqs
  obtain ⟨R, r₁, r₂, hR⟩ : ∃ (R : BigFppfOver B S hS) (r₁ r₂ : R ⟶ U),
      IsPullback (yoneda.map r₁) (yoneda.map r₂) q q :=
    ⟨_, _, _, hq_surj.rep.isPullback' q⟩
  have key {f : pullback q q ⟶ yoneda.obj U} {g : R ⟶ U}
      (hf : (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f)
      (hfg : hR.isoPullback.hom ≫ f = yoneda.map g) :
      QuasiCompact ((BigFppfOver.toScheme B S hS).map g) := by
    have h := MorphismProperty.RespectsIso.precomp _ hR.isoPullback.hom _ hf
    rw [hfg] at h
    have h' := MorphismProperty.of_relative_map (F := yoneda) h
    exact h'
  rcases hdisj with hfst | hsnd
  · exact isAbsolutelyQuasiSeparated_of_etaleAtlas_quasiCompact_projection B S hS hX
      hq_surj hq_etale hU hR.flip (key hfst hR.isoPullback_hom_fst)
  · exact isAbsolutelyQuasiSeparated_of_etaleAtlas_quasiCompact_projection B S hS hX
      hq_surj hq_etale hU hR (key hsnd hR.isoPullback_hom_snd)

end AlgebraicGeometry.Space

end
