/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SchemeModuleBridge/BlowupOfRepresented.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreEquivalences
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAnyCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupSecondCentreChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModificationDomination.AffineCentre
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Blowups of the algebraic space of a scheme

Let `V` be a scheme of the site and `I` an ideal sheaf on `V`.  Every blowup of the algebraic space
of `V` in the closed subspace of `I` is the algebraic space of the blowup of the scheme `V` in `I`.

## Main definitions

* `AlgebraicGeometry.Space.blowUpObj`: the blowup of a scheme of the site, as an object of the site.

## Main results

* `AlgebraicGeometry.Space.exists_iso_yoneda_blowUpObj_of_isBlowupAlong`: the two blowups are
  isomorphic over `V`.

## References

* [Stacks Project, Tag 085R](https://stacks.math.columbia.edu/tag/085R)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The blowup in `K` of the scheme of the site object `T`, as an object of the site over `S`. -/
def blowUpObj (T : BigFppfOver B S hS)
    (K : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) : BigFppfOver B S hS :=
  siteObject B S hS (lt_of_le_of_lt (Scheme.size_blowUp_le K) T.left.property)
    (_root_.AlgebraicGeometry.blowUpToBase K ≫ B.inclusion.map T.hom)

/-- The morphism `blowUp K ⟶ T` of the site. -/
def blowUpObjHom (T : BigFppfOver B S hS)
    (K : ((BigFppfOver.toScheme B S hS).obj T).IdealSheafData) : blowUpObj T K ⟶ T :=
  Over.homMk (ObjectProperty.homMk (_root_.AlgebraicGeometry.blowUpToBase K)) rfl

section Subscheme

variable (V : BigFppfOver B S hS) (I : ((BigFppfOver.toScheme B S hS).obj V).IdealSheafData)

/-- Let `Z` be a closed subspace of `X` whose preimage under `c : V ⟶ X` is the closed subspace of
`I`.  Then the ideal sheaf of the base change of `Z` to `V` is `I`. -/
theorem ker_rep_snd_of_preimage_eq_closedSubspaceOfIdeal {X : AlgebraicSpaces B S hS}
    (Z : ClosedSubspaces B S hS X.1) (c : yoneda.obj V ⟶ X.1)
    (hZ : Z.1.preimage c = (closedSubspaceOfIdeal V I).1) :
    ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd c)).ker = I := by
  have hr : Subfunctor.range (yoneda.map (Z.2.2.rep.snd c)) =
      Subfunctor.range (yoneda.map (closedSubschemeOverι B S hS V I)) :=
    (range_yoneda_snd_eq_preimage B S hS c Z.2.2.rep).trans hZ
  have hq : ((BigFppfOver.toScheme B S hS).map (closedSubschemeOverι B S hS V I)).ker = I := by
    rw [toScheme_map_closedSubschemeOverι]
    exact Scheme.IdealSheafData.ker_subschemeι I
  have : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd c)) :=
    Z.2.2.property_snd _
  rw [← hq]
  exact le_antisymm (ker_le_of_range_yoneda_map_le _ _ hr.ge)
    (ker_le_of_range_yoneda_map_le _ _ hr.le)

/-- Equal ideal sheaves have isomorphic blowups. -/
private theorem exists_blowUp_iso_of_eq {J : ((BigFppfOver.toScheme B S hS).obj V).IdealSheafData}
    (h : J = I) : ∃ e : AlgebraicGeometry.blowUp J ≅ AlgebraicGeometry.blowUp I,
      e.hom ≫ AlgebraicGeometry.blowUpToBase I = AlgebraicGeometry.blowUpToBase J := by
  subst h
  exact ⟨Iso.refl _, Category.id_comp _⟩

/-- Let `I` be the ideal sheaf on `V` of the centre `Z` in the space of `V`.  The relative `Proj` of
the Rees algebra of `Z` on the chart `V` is the blowup of `V` in `I`. -/
private theorem exists_iso_blowUpObj (Z : ClosedSubspaces B S hS (schemeSpace V).1)
    (hJ : reesChartIdeal (centreIdeal Z) (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
      (selfPresentation B S hS V) = I)
    (hc : B.Contains (reesChartSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
        (selfPresentation B S hS V)).relativeProj) :
    ∃ e : reesProjChart (centreIdeal Z) (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
        (selfPresentation B S hS V) hc ≅ blowUpObj V I,
      e.hom ≫ blowUpObjHom V I = reesProjChartHom (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
          (selfPresentation B S hS V) hc := by
  obtain ⟨κ₁, hκ₁⟩ := exists_blowUp_iso_of_eq V I hJ
  let κ := DCAG.Blowup.reesSituationBlowUpIso _ ≪≫ κ₁
  have hκ : κ.hom ≫ AlgebraicGeometry.blowUpToBase I = (BigFppfOver.toScheme B S hS).map
      (reesProjChartHom _ (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z)
        (selfPresentation B S hS V) hc) := by
    change ((DCAG.Blowup.reesSituationBlowUpIso _).hom ≫ κ₁.hom) ≫ _ = _
    rw [Category.assoc, hκ₁, DCAG.Blowup.reesSituationBlowUpIso_hom_blowUpToBase]
    exact (toScheme_map_reesProjChartHom _ _ _ hc).symm
  have hw := congrArg B.inclusion.map (Over.w (reesProjChartHom _
    (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) (selfPresentation B S hS V) hc))
  rw [Functor.map_comp] at hw
  exact ⟨Over.isoMk (ObjectProperty.isoMk _ κ) (by
      apply B.inclusion.map_injective
      rw [Functor.map_comp]
      change κ.hom ≫ AlgebraicGeometry.blowUpToBase I ≫ B.inclusion.map V.hom = _
      rw [← Category.assoc, hκ]
      exact hw),
    (BigFppfOver.toScheme B S hS).map_injective ((Functor.map_comp _ _ _).trans hκ)⟩

/-- Every blowup of the algebraic space of `V` in the closed subspace of `I` is isomorphic over `V`
to the algebraic space of the blowup of the scheme `V` in `I`. -/
theorem exists_iso_yoneda_blowUpObj_of_isBlowupAlong
    {W' : AlgebraicSpaces B S hS} {b : W' ⟶ schemeSpace V}
    (hb : IsBlowupAlong B S hS (closedSubspaceOfIdeal V I) b) :
    ∃ e : yoneda.obj (blowUpObj V I) ≅ W'.1,
      e.hom ≫ b.hom = yoneda.map (blowUpObjHom V I) := by
  let Z := preimageClosedSubspace (𝟙 (schemeSpace V)) (closedSubspaceOfIdeal V I)
  let P := selfPresentation B S hS V
  have hc := contains_relativeProj_reesChartSituation (centreIdeal Z)
    (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P
  obtain ⟨e, he⟩ := exists_iso_schemeSpace_reesProjChart_of_isEtale hb V
    (a := 𝟙 (schemeSpace V)) (fun _ _ hφ ↦ by simpa using hφ) hc
    (contains_relativeProj_reesRelationSituation _ _ P)
    (contains_relativeProj_reesDoubleSituation _ _ P) (IsPullback.id_vert b)
  have hJ : reesChartIdeal (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P = I :=
    (ker_rep_snd_eq_idealSheafDataOfChart B S hS (schemeSpace V) Z (presentationChart P)).symm.trans
      (ker_rep_snd_of_preimage_eq_closedSubspaceOfIdeal V I Z (presentationChart P).1.hom rfl)
  obtain ⟨κ, hκ⟩ := exists_iso_blowUpObj V I Z hJ hc
  have h1 : e.inv.hom ≫ b.hom = yoneda.map (reesProjChartHom (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hc) :=
    congrArg (fun k ↦ k.hom) ((Iso.inv_comp_eq e).2 he.symm)
  refine ⟨yoneda.mapIso κ.symm ≪≫ (ObjectProperty.ι _).mapIso e.symm, ?_⟩
  refine (congrArg (yoneda.map κ.inv ≫ ·) h1).trans ?_
  exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map ((Iso.inv_comp_eq κ).2 hκ.symm))

end Subscheme

end AlgebraicGeometry.Space

end
