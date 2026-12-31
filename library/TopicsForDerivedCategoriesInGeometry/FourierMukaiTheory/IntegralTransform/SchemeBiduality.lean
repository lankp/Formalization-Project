/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.DirectSumShift
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeConvolution
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Involution

/-!
# Biduality for relatively perfect complexes on schemes

Let $q \colon X \to Y$ be a proper morphism of schemes with $Y$ Noetherian, and let $E$ be a bounded
complex with coherent cohomology on $X$ which is relatively perfect over $Y$.

## Main results

* `DCAG.IntegralTransform.boundedCoherentDerived_relativeDual`: the complex
  $\mathbf{R}\mathcal{H}om(E, q^\times\mathcal{O}_Y)$ is bounded with coherent cohomology.
* `DCAG.IntegralTransform.nonempty_relativeDual_relativeDual_iso`: $E$ is isomorphic to
  $\mathbf{R}\mathcal{H}om(\mathbf{R}\mathcal{H}om(E, q^\times\mathcal{O}_Y),
  q^\times\mathcal{O}_Y)$.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries

open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.Duality DCAG.RelativelyPerfect
open DCAG.BaseChange DCAG.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

section Site

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W T : BigFppfOver B S hS}
  (q : W ⟶ T) [hW : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj W)]
  [hT : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T)]
  [hq : AlgebraicGeometry.IsProper ((toScheme B S hS).map q)]
  {E : DerivedCategory ((toScheme B S hS).obj W).Modules}
  (hE : boundedCoherentDerived _ E)
  (hrel : IsRelativelyPerfectOver ((toScheme B S hS).map q) E)

include hq hE hrel in
/-- `boundedCoherentDerived_relativeDual` for schemes of a big fppf site. -/
theorem boundedCoherentDerived_relativeDual_site :
    boundedCoherentDerived _ (((toScheme B S hS).map q).relativeDual E) := by
  have hEq := boundedCoherentDerived_le_isQuasicoherent _ E hE
  have hEpc := isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE
  let e : schemeSpace W ≅ schemeSpace W := Iso.refl _
  have hr : e.hom ≫ schemeSpaceMap q = schemeSpaceMap q := Category.id_comp _
  have hY : IsNoetherianSpace (schemeSpace T) := isNoetherian_yoneda_of_isNoetherian T
  have hX : IsNoetherianSpace (schemeSpace W) := isNoetherian_yoneda_of_isNoetherian W
  have hp : IsQcqsHom (schemeSpaceMap q) := isQcqsHom_of_qcqs _ hX.1 hX.2.1 hY.2.1
  let adjZ := coheratorAdj _ hX.1 hX.2.1
  have hK := (DbCoh _).prop_of_iso (pullAssociatedIso e.hom hEq).symm
    (dbCoh_pull_iso e ((dbCoh_schemeAssociated_obj_iff W E hEq).2 hE))
  have hKrel := isRelativelyPerfect_of_iso (pullAssociatedIso e.hom hEq).symm
    ((isRelativelyPerfect_pull_schemeAssociated_iff q e hr hEq).2 hrel)
  obtain ⟨i⟩ := nonempty_pullQc_associatedQc_relativeDual_iso e.hom q hEq hEpc hr hp adjZ
  have hd := ((toScheme B S hS).map q).derivedQuasiCoherent_relativeDual hEpc
  have hD := dbCoh_qcHom_upperTimes_structure _ hY hX
    ((Space.isProper_yoneda_map_iff B S hS q).2 hq) hp adjZ _ hK.2 hKrel
  have hD' := (DbCoh _).prop_of_iso
    ((Dqc _).ι.mapIso i.symm ≪≫ pullAssociatedIso e.hom hd) hD
  exact (dbCoh_schemeAssociated_obj_iff W _ hd).1
    ((DbCoh _).prop_of_iso (pullPullInvIso e _) (dbCoh_pull_iso e.symm hD'))

include hq hE hrel in
/-- `nonempty_relativeDual_relativeDual_iso` for schemes of a big fppf site. -/
theorem nonempty_relativeDual_relativeDual_iso_site :
    Nonempty (((toScheme B S hS).map q).relativeDual
      (((toScheme B S hS).map q).relativeDual E) ≅ E) := by
  have hEq := boundedCoherentDerived_le_isQuasicoherent _ E hE
  have hEpc := isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE
  let e : schemeSpace W ≅ schemeSpace W := Iso.refl _
  have hr : e.hom ≫ schemeSpaceMap q = schemeSpaceMap q := Category.id_comp _
  have hY : IsNoetherianSpace (schemeSpace T) := isNoetherian_yoneda_of_isNoetherian T
  have hX : IsNoetherianSpace (schemeSpace W) := isNoetherian_yoneda_of_isNoetherian W
  have hp : IsQcqsHom (schemeSpaceMap q) := isQcqsHom_of_qcqs _ hX.1 hX.2.1 hY.2.1
  let adjZ := coheratorAdj _ hX.1 hX.2.1
  have hK := (DbCoh _).prop_of_iso (pullAssociatedIso e.hom hEq).symm
    (dbCoh_pull_iso e ((dbCoh_schemeAssociated_obj_iff W E hEq).2 hE))
  have hKrel := isRelativelyPerfect_of_iso (pullAssociatedIso e.hom hEq).symm
    ((isRelativelyPerfect_pull_schemeAssociated_iff q e hr hEq).2 hrel)
  have hKq := (isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh _ hY hX
    ((Space.isProper_yoneda_map_iff B S hS q).2 hq) _
    (dminusCoh_of_isPseudoCoherent hX (dbCoh_le_dqc _ hK) hK.2)).1.1 hKrel
  have hd := ((toScheme B S hS).map q).derivedQuasiCoherent_relativeDual hEpc
  obtain ⟨i⟩ := nonempty_pullQc_associatedQc_relativeDual_iso e.hom q hEq hEpc hr hp adjZ
  obtain ⟨j⟩ := nonempty_pullQc_associatedQc_relativeDual_iso e.hom q hd
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ _
      (boundedCoherentDerived_relativeDual_site q hE hrel)) hr hp adjZ
  have := RelativelyQuasiPerfect.isIso_bidualNu_of_isQuasiPerfect _ hp adjZ _ hKq
  have : (pullQc e.hom).IsEquivalence := isEquivalence_pullQc e.hom
  exact ⟨(DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj W)).ι.mapIso (Y := ⟨E, hEq⟩)
    ((associatedQc W).functor.preimageIso ((pullQc e.hom).preimageIso
      (j ≪≫ (qcHomMapIso adjZ i).app _ ≪≫
        (asIso (RelativelyQuasiPerfect.bidualNu _ hp adjZ _)).symm)))⟩

end Site

variable {X Y : Scheme.{u}} (q : X ⟶ Y) [AlgebraicGeometry.IsNoetherian X]
  [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsProper q]
  {E : DerivedCategory X.Modules} (hE : boundedCoherentDerived _ E)
  (hrel : IsRelativelyPerfectOver q E)

include hE hrel in
/-- The complex $\mathbf{R}\mathcal{H}om(E, q^\times\mathcal{O}_Y)$ is bounded with coherent
cohomology. -/
theorem boundedCoherentDerived_relativeDual : boundedCoherentDerived _ (q.relativeDual E) := by
  have key := induction_on_site.{u} (motive := fun {S Y₁ _} f₁ _ ↦
    ∀ [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsProper f₁] (E : DerivedCategory Y₁.Modules)
    (_ : boundedCoherentDerived _ E) (_ : IsRelativelyPerfectOver f₁ E),
    boundedCoherentDerived _ (f₁.relativeDual E)) ?_ q q
  · exact key E hE hrel
  · exact fun f _ _ _ _ E hE h ↦ boundedCoherentDerived_relativeDual_site f hE h

include hE hrel in
/-- **Biduality for relatively perfect complexes** ([GL26, Lemma 8.5], for the represented algebraic
spaces): $\mathbf{R}\mathcal{H}om(\mathbf{R}\mathcal{H}om(E, q^\times\mathcal{O}_Y),
q^\times\mathcal{O}_Y) \cong E$. -/
theorem nonempty_relativeDual_relativeDual_iso :
    Nonempty (q.relativeDual (q.relativeDual E) ≅ E) := by
  have key := induction_on_site.{u} (motive := fun {S Y₁ _} f₁ _ ↦
    ∀ [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsProper f₁] (E : DerivedCategory Y₁.Modules)
    (_ : boundedCoherentDerived _ E) (_ : IsRelativelyPerfectOver f₁ E),
    Nonempty (f₁.relativeDual (f₁.relativeDual E) ≅ E)) ?_ q q
  · exact key E hE hrel
  · exact fun f _ _ _ _ E hE h ↦ nonempty_relativeDual_relativeDual_iso_site f hE h

end DCAG.IntegralTransform
