/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FinitePresentationFromAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness

/-!
# Finite presentation from an affine open cover

## Main results

* `DCAG.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_of_affineCover`: a
  quasi-coherent module is of finite presentation if its sections over the members of an affine open
  cover are finitely presented; (5) ⇒ (3) of [Stacks, Tag 01XZ] without the Noetherian hypothesis.
* `DCAG.AlgebraicGeometry.FinitePresentationLocal.isFinitePresentation_of_presentations`: a module
  is of finite presentation if it has a finite presentation over each member of an open cover.
* `DCAG.AlgebraicGeometry.FinitePresentationLocal.finitePresentation_sections_of_restrict`: a
  converse over an affine open

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01PC](https://stacks.math.columbia.edu/tag/01PC)
* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.FinitePresentationLocal

variable {X : Scheme.{u}}

/-- The restriction of a module of finite presentation along an open immersion is of finite
presentation. -/
theorem isFinitePresentation_restrict {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    (F : X.Modules) (hF : F.IsFinitePresentation) :
    (F.restrict f).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation.{u, u, u} Y.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback f).app F).symm
    (@DCAG.SheafOfModules.modulePullback_isFinitePresentation _ _ f.toLRSHom.toShHom F hF)

/-- The sheaf associated with a finitely presented module has a finite presentation. -/
theorem exists_isFinite_presentation_tilde {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (hM : Module.FinitePresentation R M) :
    ∃ P : (tilde M).Presentation, P.IsFinite := by
  obtain ⟨s, hs, t, ht⟩ := hM.out
  exact ⟨presentationTilde M (s : Set M) hs (t : Set (s →₀ R)) ht,
    ⟨⟨(inferInstance : Finite s)⟩, ⟨(inferInstance : Finite t)⟩⟩⟩

/-- If the sections of a quasi-coherent module over an affine open `U` are finitely presented, then
its restriction to `U` has a finite presentation. -/
theorem exists_isFinite_presentation_restrict (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U)
    (h : Module.FinitePresentation Γ(X, U) Γ(F, U)) :
    ∃ P : (F.restrict U.ι).Presentation, P.IsFinite := by
  have hM : Module.FinitePresentation Γ(X, U)
      (DCAG.AlgebraicGeometry.CoherentTFAE.specModule F hU) :=
    (DCAG.AlgebraicGeometry.CoherentFinite.specSectionsEquiv F hU).finitePresentation_iff.mpr h
  obtain ⟨P, hP⟩ := exists_isFinite_presentation_tilde _ hM
  let e : (tilde (DCAG.AlgebraicGeometry.CoherentTFAE.specModule F hU)).restrict
        hU.isoSpec.hom ≅ F.restrict U.ι :=
    ((Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app
        (tilde (DCAG.AlgebraicGeometry.CoherentTFAE.specModule F hU))) ≪≫
      (DCAG.AlgebraicGeometry.CoherentTFAE.restrictIsoSpecTilde F hU).symm
  exact ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom e.isIso_hom
      (Scheme.Modules.presentationRestrict hU.isoSpec.hom P),
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩

/-- A finite presentation of the restriction of a module to an open `U` gives one of its restriction
to the slice site over `U`. -/
theorem exists_isFinite_presentation_over (U : X.Opens) (F : X.Modules)
    (P : (F.restrict U.ι).Presentation) (hP : P.IsFinite) :
    ∃ Q : (F.over U).Presentation, Q.IsFinite := by
  let e := Scheme.Modules.overEquiv U
  have : e.inverse.IsEquivalence := e.isEquivalence_inverse
  have : PreservesColimitsOfSize.{u, u} e.inverse :=
    CategoryTheory.Adjunction.isEquivalence_preservesColimits e.inverse
  have hpres : PreservesColimitsOfSize.{u, u, u, u, u + 1, u + 1} e.inverse := inferInstance
  let η : SheafOfModules.unit (X.ringCatSheaf.over U) ≅
      e.inverse.obj (SheafOfModules.unit (U : Scheme).ringCatSheaf) :=
    (Opens.sheafOfModulesEquivOverInverseUnit U X.ringCatSheaf).symm
  let P' : (e.inverse.obj (F.restrict U.ι)).Presentation :=
    @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ P e.inverse hpres η
  let iso : e.inverse.obj (F.restrict U.ι) ≅ F.over U :=
    (e.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).app F).symm) ≪≫
      (e.unitIso.app (F.over U)).symm
  exact ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ iso.hom iso.isIso_hom P',
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩

/-- A module whose restriction to each member of an open cover has a finite presentation is of
finite presentation. -/
theorem isFinitePresentation_of_presentations (F : X.Modules) {ι : Type u} (U : ι → X.Opens)
    (hcov : IsOpenCover U)
    (h : ∀ i, ∃ P : (F.restrict (U i).ι).Presentation, P.IsFinite) :
    F.IsFinitePresentation :=
  DCAG.SheafOfModules.isFinitePresentation_of_coversTop U
    ((Opens.coversTop_iff X U).2 hcov)
    fun i ↦ exists_isFinite_presentation_over (U i) F (h i).choose (h i).choose_spec

/-- A quasi-coherent module whose sections over each member of an affine open cover are finitely
presented is of finite presentation. -/
theorem isFinitePresentation_of_affineCover (F : X.Modules) [F.IsQuasicoherent] {ι : Type u}
    (U : ι → X.Opens) (hcov : IsOpenCover U) (hU : ∀ i, IsAffineOpen (U i))
    (h : ∀ i, Module.FinitePresentation Γ(X, U i) Γ(F, U i)) :
    F.IsFinitePresentation :=
  isFinitePresentation_of_presentations F U hcov
    fun i ↦ exists_isFinite_presentation_restrict F (hU i) (h i)

/-- If the restriction of a quasi-coherent module to an affine open `U` is of finite presentation,
then its sections over `U` are finitely presented. -/
theorem finitePresentation_sections_of_restrict (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (h : (F.restrict U.ι).IsFinitePresentation) :
    Module.FinitePresentation Γ(X, U) Γ(F, U) := by
  have hqc : (DCAG.AlgebraicGeometry.CoherentTFAE.specRestrict F hU).IsQuasicoherent :=
    inferInstance
  have htilde : (tilde
      (DCAG.AlgebraicGeometry.CoherentTFAE.specModule F hU)).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation.{u, u, u} (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
      (asIso (DCAG.AlgebraicGeometry.CoherentTFAE.specRestrict F hU).fromTildeΓ).symm
      (isFinitePresentation_restrict hU.isoSpec.inv (F.restrict U.ι) h)
  exact (DCAG.AlgebraicGeometry.CoherentFinite.specSectionsEquiv F hU).finitePresentation_iff.mp
    ((AlgebraicGeometry.tilde_isFinitePresentation_iff _).mp htilde)

end DCAG.AlgebraicGeometry.FinitePresentationLocal
