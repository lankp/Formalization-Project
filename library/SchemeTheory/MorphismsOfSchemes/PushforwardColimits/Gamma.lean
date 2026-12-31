/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardColimits/Gamma.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits

/-!
# Colimits of quasi-coherent modules and direct images between spectra

On the spectrum of a ring, global sections commute with colimits of quasi-coherent modules. So does
the direct image along a morphism of spectra.

## Main results

* `DCAG.AlgebraicGeometry.PushforwardColimits.isIso_map_colimit_post`: if `G` preserves the colimit
  of `D ⋙ F` and `F ⋙ G` that of `D`, then `G` sends the comparison morphism for `F` to an
  isomorphism.
* `DCAG.AlgebraicGeometry.PushforwardColimits.preservesColimit_moduleSpecΓFunctor`: global sections
  on a spectrum preserve colimits of quasi-coherent modules.
* `DCAG.AlgebraicGeometry.PushforwardColimits.preservesColimit_pushforward_specMap`: the direct
  image along a morphism of spectra preserves colimits of quasi-coherent modules.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v₂ u₂ u

noncomputable section

namespace DCAG.AlgebraicGeometry.PushforwardColimits

/-! ### A cancellation lemma for colimit comparison morphisms -/

section Cancellation

variable {K : Type u₂} [Category.{v₂} K] {C₁ : Type*} [Category C₁] {C₂ : Type*} [Category C₂]
  {C₃ : Type*} [Category C₃]

/-- If `G` preserves the colimit of `D ⋙ F` and `F ⋙ G` preserves the colimit of `D`, then `G` sends
the comparison morphism `colimit (D ⋙ F) ⟶ F.obj (colimit D)` to an isomorphism. -/
theorem isIso_map_colimit_post (D : K ⥤ C₁) (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [HasColimit D] [HasColimit (D ⋙ F)] [HasColimit ((D ⋙ F) ⋙ G)]
    [PreservesColimit (D ⋙ F) G] [PreservesColimit D (F ⋙ G)] :
    IsIso (G.map (colimit.post D F)) := by
  have h : IsIso (colimit.post (D ⋙ F) G ≫ G.map (colimit.post D F)) := by
    rw [colimit.post_post D F G]
    infer_instance
  exact IsIso.of_isIso_comp_left (colimit.post (D ⋙ F) G) _

end Cancellation

/-! ### Global sections on a spectrum -/

variable {K : Type u₂} [Category.{v₂} K]

/-- Global sections on `Spec R` preserve colimits of quasi-coherent modules. -/
theorem preservesColimit_moduleSpecΓFunctor (R : CommRingCat.{u})
    [HasColimitsOfShape K (ModuleCat.{u} R)] {D : K ⥤ (Spec R).Modules}
    (hD : ∀ k, (D.obj k).IsQuasicoherent) :
    PreservesColimit D (moduleSpecΓFunctor (R := R)) := by
  let P := SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
  let D' : K ⥤ P.FullSubcategory := P.lift D hD
  let E : K ⥤ ModuleCat.{u} R := D' ⋙ (tildeEquiv (R := R)).inverse
  have iso : D ≅ E ⋙ tilde.functor R :=
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft D' (tildeEquiv (R := R)).counitIso.symm) P.ι
  have hcomp : PreservesColimit E (tilde.functor R ⋙ moduleSpecΓFunctor (R := R)) :=
    preservesColimit_of_natIso E tilde.toTildeΓNatIso
  have key : PreservesColimit (E ⋙ tilde.functor R) (moduleSpecΓFunctor (R := R)) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves (tilde.functor R) (colimit.isColimit E))
      (isColimitOfPreserves (tilde.functor R ⋙ moduleSpecΓFunctor (R := R))
        (colimit.isColimit E))
  exact preservesColimit_of_iso_diagram _ iso.symm

/-! ### Direct image along a morphism of spectra -/

variable [HasColimitsOfShape K AddCommGrpCat.{u}]
  [∀ R : CommRingCat.{u}, HasColimitsOfShape K (ModuleCat.{u} R)]

/-- The direct image along a morphism of spectra preserves colimits of quasi-coherent modules. -/
theorem preservesColimit_pushforward_specMap {R T : CommRingCat.{u}} (φ : R ⟶ T)
    [HasColimitsOfShape K ((Spec R).Modules)] [HasColimitsOfShape K ((Spec T).Modules)]
    {D : K ⥤ (Spec T).Modules} (hD : ∀ k, (D.obj k).IsQuasicoherent) :
    PreservesColimit D (Scheme.Modules.pushforward (Spec.map φ)) := by
  have hDF : ∀ k, ((D ⋙ Scheme.Modules.pushforward (Spec.map φ)).obj k).IsQuasicoherent :=
    fun k ↦
      have := hD k
      AffinePushforward.isQuasicoherent_pushforward_specMap φ (D.obj k)
  have h1 : PreservesColimit (D ⋙ Scheme.Modules.pushforward (Spec.map φ))
      (moduleSpecΓFunctor (R := R)) :=
    preservesColimit_moduleSpecΓFunctor R hDF
  have hΓT : PreservesColimit D (moduleSpecΓFunctor (R := T)) :=
    preservesColimit_moduleSpecΓFunctor T hD
  have hrs : PreservesColimit D (SectionsColimit.sectionsRestrictScalars φ) :=
    inferInstanceAs (PreservesColimit D
      (moduleSpecΓFunctor (R := T) ⋙ ModuleCat.restrictScalars φ.hom))
  have h2 : PreservesColimit D
      (Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R)) :=
    preservesColimit_of_natIso D (SectionsColimit.pullbackSectionsIso φ).symm
  have hqc1 : (colimit (D ⋙ Scheme.Modules.pushforward (Spec.map φ))).IsQuasicoherent :=
    QuasicoherentColimits.isQuasicoherent_colimit _ hDF
  have hqc2 : (((Scheme.Modules.pushforward (Spec.map φ))).obj (colimit D)).IsQuasicoherent :=
    have := QuasicoherentColimits.isQuasicoherent_colimit D hD
    AffinePushforward.isQuasicoherent_pushforward_specMap φ (colimit D)
  have hcM : HasColimit ((D ⋙ Scheme.Modules.pushforward (Spec.map φ)) ⋙
      moduleSpecΓFunctor (R := R)) := HasColimitsOfShape.has_colimit _
  have hpost : IsIso (moduleSpecΓFunctor.map
      (colimit.post D (Scheme.Modules.pushforward (Spec.map φ)))) :=
    isIso_map_colimit_post D (Scheme.Modules.pushforward (Spec.map φ))
      (moduleSpecΓFunctor (R := R))
  have hiso : IsIso (colimit.post D (Scheme.Modules.pushforward (Spec.map φ))) :=
    @AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_moduleSpecΓ _ _ _ hqc1 hqc2 _ hpost
  exact preservesColimit_of_isIso_post (Scheme.Modules.pushforward (Spec.map φ)) D

end DCAG.AlgebraicGeometry.PushforwardColimits

end
