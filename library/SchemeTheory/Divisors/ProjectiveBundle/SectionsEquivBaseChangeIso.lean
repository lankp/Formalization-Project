/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/SectionsEquivBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChangeSpec
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ProjectiveBundle.ClassifiesDescent.Uniqueness
public import SchemeTheory.Divisors.ProjectiveBundle.SectionsEquivBaseChange
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange

/-!
# Base change of the bijection between sections and invertible quotients

Let `g : X ⟶ Y` be a morphism of schemes, `E` a quasi-coherent module on `Y` and `E' ≅ g^*E`. If a
section `σ'` of `𝐏(E') ⟶ X` lies over a section `σ` of `𝐏(E) ⟶ Y`, then the invertible quotient
given by `σ'` is the base change of the one given by `σ`.

## Main results

* `DCAG.RelativeProj.classifies_of_comp_projectiveBundleBaseChange`: the statement for a
  tautological datum and its base change.
* `DCAG.RelativeProj.projectiveBundleSectionsEquiv_baseChange_of_iso`: the statement for the
  bijection between sections and classes of invertible quotients.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Y.Modules) [E.IsQuasicoherent]
  (E' : X.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- Let `σ'` lie over `σ`. The isomorphism of `E'` with the pullback of `E` along `X ⟶ 𝐏(E') ⟶ 𝐏(E)
⟶ Y` is `E' ≅ g^*E` followed by the pullback along `g` of the isomorphism of `E` with its pullback
along `Y ⟶ 𝐏(E) ⟶ Y`. -/
@[reassoc] theorem key_coherence_of_iso (σ : Y ⟶ projectiveBundle Y E)
    (hσ : σ ≫ projectiveBundleToBase Y E = 𝟙 Y) (σ' : X ⟶ projectiveBundle X E')
    (hσ' : σ' ≫ projectiveBundleToBase X E' = 𝟙 X)
    (comm : σ' ≫ projectiveBundleBaseChange g E E' hE = g ≫ σ) :
    (Scheme.Modules.pullbackId X).inv.app E' ≫
        (Scheme.Modules.pullbackCongr hσ').inv.app E' ≫
        (Scheme.Modules.pullbackComp σ' (projectiveBundleToBase X E')).inv.app E' ≫
        (Scheme.Modules.pullback σ').map (tautologicalBaseChangeIso g E E' hE).inv ≫
        (DCAG.Modules.pullbackSquareIso σ σ' (projectiveBundleBaseChange g E E' hE) g
            comm.symm).hom.app ((Scheme.Modules.pullback (projectiveBundleToBase Y E)).obj E) =
      hE.hom ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId Y).inv.app E) ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackCongr hσ).inv.app E) ≫
        (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullbackComp σ (projectiveBundleToBase Y E)).inv.app E) := by
  have hnat₁ := (Scheme.Modules.pullbackId X).inv.naturality hE.hom
  have hnat₂ := (Scheme.Modules.pullbackCongr hσ').inv.naturality hE.hom
  have hnat₃ := (Scheme.Modules.pullbackComp σ' (projectiveBundleToBase X E')).inv.naturality
    hE.hom
  simp only [Functor.id_map, Functor.comp_map] at hnat₁ hnat₂ hnat₃
  simp only [DCAG.Modules.pullbackSquareIso, tautologicalBaseChangeIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_inv,
    NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hnat₃, ← reassoc_of% hnat₂, ← reassoc_of% hnat₁]
  congr 1
  exact DCAG.Modules.sectionSquare_coherence_inv g σ (projectiveBundleToBase Y E) σ'
    (projectiveBundleToBase X E') (projectiveBundleBaseChange g E E' hE) hσ hσ'
    (projectiveBundleBaseChange_comp_projectiveBundleToBase g E E' hE) comm E

/-- A section that lies over `σ` classifies the base change of the quotient given by `σ`, for the
base change of a tautological datum. -/
theorem classifies_of_comp_projectiveBundleBaseChange (D : TautologicalDatum Y E)
    (σ : Y ⟶ projectiveBundle Y E) (hσ : σ ≫ projectiveBundleToBase Y E = 𝟙 Y)
    (σ' : X ⟶ projectiveBundle X E') (hσ' : σ' ≫ projectiveBundleToBase X E' = 𝟙 X)
    (comm : σ' ≫ projectiveBundleBaseChange g E E' hE = g ≫ σ) :
    (D.baseChange g E E' hE).Classifies σ' hσ'
      (DCAG.ProjectiveBundleQuotients.InvertibleQuotient.baseChange g hE
        (D.pullbackQuotient σ hσ)) := by
  refine ⟨(DCAG.Modules.pullbackSquareIso σ σ' (projectiveBundleBaseChange g E E' hE) g
      comm.symm).app D.twist, ?_⟩
  have hnat := (DCAG.Modules.pullbackSquareIso σ σ' (projectiveBundleBaseChange g E E' hE) g
      comm.symm).hom.naturality D.univ
  simp only [TautologicalDatum.pullbackQuotient_q, TautologicalDatum.pullbackQuotientMap,
    DCAG.ProjectiveBundleQuotients.InvertibleQuotient.baseChange_q, Iso.app_hom]
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _ (Category.assoc _ _ _)) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))) ?_
  rw [TautologicalDatum.baseChange_univ]
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _
    (Functor.map_comp_assoc _ _ _ _)))) ?_
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (whisker_eq _ hnat)))) ?_
  refine Eq.trans (key_coherence_of_iso_assoc g E E' hE σ hσ σ' hσ' comm _) ?_
  simp only [Functor.comp_map]
  exact whisker_eq _ (((Scheme.Modules.pullback g).map_comp _ _).trans
    ((whisker_eq _ ((Scheme.Modules.pullback g).map_comp _ _)).trans
      (whisker_eq _ (whisker_eq _ ((Scheme.Modules.pullback g).map_comp _ _))))).symm

/-- The statement of `classifies_of_comp_projectiveBundleBaseChange` for isomorphism classes. -/
theorem sectionsMap_of_comp_projectiveBundleBaseChange (D : TautologicalDatum Y E)
    (σ : Y ⟶ projectiveBundle Y E) (hσ : σ ≫ projectiveBundleToBase Y E = 𝟙 Y)
    (σ' : X ⟶ projectiveBundle X E') (hσ' : σ' ≫ projectiveBundleToBase X E' = 𝟙 X)
    (comm : σ' ≫ projectiveBundleBaseChange g E E' hE = g ≫ σ) :
    (D.baseChange g E E' hE).sectionsMap ⟨σ', hσ'⟩ =
      DCAG.ProjectiveBundleQuotients.baseChangeClass g hE (D.sectionsMap ⟨σ, hσ⟩) :=
  ((D.baseChange g E E' hE).sectionsMap_eq_iff _ _).2
    (classifies_of_comp_projectiveBundleBaseChange g E E' hE D σ hσ σ' hσ' comm)

/-- The bijection between sections and classes of invertible quotients maps a section of `𝐏(E') ⟶ X`
that lies over `σ` to the base change of the class given by `σ`. -/
theorem projectiveBundleSectionsEquiv_baseChange_of_iso (σ : Y ⟶ projectiveBundle Y E)
    (hσ : σ ≫ projectiveBundleToBase Y E = 𝟙 Y)
    (σ' : X ⟶ projectiveBundle X E') (hσ' : σ' ≫ projectiveBundleToBase X E' = 𝟙 X)
    (comm : σ' ≫ projectiveBundleBaseChange g E E' hE = g ≫ σ) :
    projectiveBundleSectionsEquiv ⟨σ', hσ'⟩ =
      DCAG.ProjectiveBundleQuotients.baseChangeClass g hE
        (projectiveBundleSectionsEquiv ⟨σ, hσ⟩) := by
  have h : ((tautologicalDatum E).baseChange g E E' hE).sectionsMap =
      (tautologicalDatum E').sectionsMap :=
    TautologicalDatum.sectionsMap_eq_of_univ_comp _ _
      (tautologicalDatumTwistBaseChangeIso g E E' hE)
      (tautologicalDatum_baseChange_univ_comp_tautologicalDatumTwistBaseChangeIso_hom g E E' hE)
  have h' := sectionsMap_of_comp_projectiveBundleBaseChange g E E' hE (tautologicalDatum E) σ hσ
    σ' hσ' comm
  rw [h] at h'
  exact h'

end DCAG.RelativeProj

end
