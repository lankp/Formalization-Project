/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Affine.Support
import FourierMukai.AlgebraicSpace.Noetherian
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.Perfectness.RegularLocusRing
import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedSectionsHomology
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedCoherentEquivalence

/-!
# Bounded coherent complexes on the spectrum of a Noetherian ring

Let `U` be a Noetherian affine scheme with ring of functions `R`, seen as an algebraic space.
The functor `RΓ` carries the bounded coherent complexes on `U` to the complexes of `R`-modules with
bounded and finite cohomology, and every such complex is of this form.

## Main results

* `FourierMukai.Perfectness.Affine.isCoherent_representedAffineAssociated_obj`: the associated
  module of a finite `R`-module is coherent.
* `FourierMukai.Perfectness.Affine.boundedFinite_representedAffineDerivedSections_obj`: `RΓ`
  preserves the bounded complexes with coherent, respectively finite, cohomology.
* `FourierMukai.Perfectness.Affine.exists_dbCoh_nonempty_iso_representedAffineDerivedSections_obj`:
  essential surjectivity.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Perfectness.Affine

open FourierMukai.AlgebraicSpace.Affine

open FourierMukai.AlgebraicSpace

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]

/-- The ring of functions of a Noetherian affine scheme is Noetherian. -/
theorem isNoetherianRing_globalSections :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩

attribute [local instance] isNoetherianRing_globalSections

/-- A Noetherian affine scheme is a Noetherian algebraic space. -/
theorem isNoetherianSpace_space (hZ : B.Contains (⊤_ Scheme.{u})) :
    IsNoetherianSpace hZ (space U) :=
  have : _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj U) := {}
  AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian U

/-- The associated module of a finite module over a Noetherian ring is coherent. -/
theorem isCoherent_representedAffineAssociated_obj
    (N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
    (hN : Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) N) :
    IsCoherent B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
      ((representedAffineAssociated B S hS U).obj N) := by
  have : Fact (HasEtaleLocalProperty B S hS (yoneda.obj U)
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :=
    ⟨hasEtaleLocalProperty_yoneda_isLocallyNoetherian B S hS U⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) N
  let P := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    (ULift.{u} (Fin n → Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))
  let p : P ⟶ N := ModuleCat.ofHom (f.comp ULift.moduleEquiv.toLinearMap)
  have : Epi p := (ModuleCat.epi_iff_surjective p).2 (hf.comp ULift.down_surjective)
  have : Module.Finite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) P :=
    inferInstanceAs (Module.Finite _ (ULift _))
  have : Module.Projective Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) P :=
    inferInstanceAs (Module.Projective _ (ULift _))
  -- the associated module is a quotient of a finite free module
  obtain ⟨m, i, r, h⟩ := (isDirectSummandOfFiniteFree_iff_free _ _).1
    (isDirectSummandOfFiniteFree_representedAffineAssociated_obj B S hS U P)
  have : IsSplitEpi r := ⟨⟨i, h⟩⟩
  let π := r ≫ (representedAffineAssociated B S hS U).map p
  have hπ : Epi π := epi_comp _ _
  let G : ((representedAffineAssociated B S hS U).obj N).GeneratingSections :=
    { I := ULift.{u} (Fin m)
      s := SheafOfModules.freeHomEquiv _ π
      epi := by rwa [Equiv.symm_apply_apply] }
  have : Finite G.I := inferInstanceAs (Finite (ULift.{u} (Fin m)))
  exact (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS _ _ _).2
    ⟨isQuasicoherentOnSite_representedAffineAssociated_obj B S hS U N,
      Stacks.SheafOfModules.isFiniteType_presheaf_of_generatingSections G⟩

/-- The derived global sections of a bounded coherent complex on a Noetherian affine scheme are
bounded with finite cohomology. -/
theorem boundedFinite_representedAffineDerivedSections_obj (hZ : B.Contains (⊤_ Scheme.{u}))
    {E : D B S hS (space U)} (hE : DbCoh (space U) E) :
    boundedFinite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
      ((representedAffineDerivedSections B S hS U).obj E) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hc⟩ :=
    (BaseChange.derivedCategoryBBounded_isCoherent_iff hZ (isNoetherianSpace_space U hZ) E).2 hE
  let e := representedAffineDerivedSectionsHomologyIso B S hS U E hE.1.2
  have := (representedAffineSections B S hS U).preservesZeroMorphisms_of_additive
  refine ⟨⟨⟨a, fun n hn ↦ ?_⟩, b, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · exact ((representedAffineSections B S hS U).map_isZero (ha n hn)).of_iso (e n)
  · exact ((representedAffineSections B S hS U).map_isZero (hb n hn)).of_iso (e n)
  · refine (ModuleCat.isFG _).prop_of_iso (e n).symm ?_
    exact moduleFinite_representedAffineSections B S hS U _ (hc n).toIsQuasicoherentOnSite _
      (isTerminalChartOfIso U (Iso.refl _)) (isAffineChart_representedAffineFinalChart B S hS U)
        (moduleFinite_sections_of_isCoherent B S hS _ _ _ (hc n)
          (isAffineChart_representedAffineFinalChart B S hS U))

/-- The complex associated with a complex of modules over a Noetherian ring with bounded and finite
cohomology is bounded coherent. -/
theorem dbCoh_representedAffineDerivedAssociated_obj (hZ : B.Contains (⊤_ Scheme.{u}))
    {M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))}
    (hM : boundedFinite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) M) :
    DbCoh (space U) ((representedAffineDerivedAssociated B S hS U).obj M) := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hc⟩ := hM
  let e (n : ℤ) := ((representedAffineAssociated B S hS U).mapDerivedCategoryHomologyIso n).app M
  refine (BaseChange.derivedCategoryBBounded_isCoherent_iff hZ (isNoetherianSpace_space U hZ) _).1
    ⟨⟨⟨a, fun n hn ↦ ?_⟩, b, fun n hn ↦ ?_⟩, fun n ↦ ?_⟩
  · exact ((representedAffineAssociated B S hS U).map_isZero (ha n hn)).of_iso (e n)
  · exact ((representedAffineAssociated B S hS U).map_isZero (hb n hn)).of_iso (e n)
  · exact isCoherent_of_iso B S hS _ (e n).symm
      (isCoherent_representedAffineAssociated_obj U _ (hc n))

/-- Every complex of `R`-modules with bounded and finite cohomology is `RΓ(U, E)` for a bounded
coherent complex `E`. -/
theorem exists_dbCoh_nonempty_iso_representedAffineDerivedSections_obj
    (hZ : B.Contains (⊤_ Scheme.{u}))
    {M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))}
    (hM : boundedFinite Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) M) :
    ∃ E, DbCoh (space U) E ∧ Nonempty (M ≅ (representedAffineDerivedSections B S hS U).obj E) :=
  ⟨_, dbCoh_representedAffineDerivedAssociated_obj U hZ hM,
    ⟨(asIso (representedAffineDerivedAdjunction B S hS U).unit).app M⟩⟩

end FourierMukai.Perfectness.Affine
