/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/AffinePseudoCoherentSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangePseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.FpqcDescent
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections

/-!
# The sections of a pseudo-coherent object on an affine algebraic space are pseudo-coherent

Let `U` be an object of the big fppf site over `S` whose underlying scheme is affine, with ring of
global functions `R`, and let `E` be an object of `D_QCoh(𝒪_{yoneda.obj U})` which is
`m`-pseudo-coherent. Then `RΓ(E)` is an `m`-pseudo-coherent object of `D(R)`.

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentFrom_representedAffineDerivedSections_obj`: `RΓ(E)`
  is `m`-pseudo-coherent.

## References

* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 068R](https://stacks.math.columbia.edu/tag/068R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An isomorphism approximates its target from every `m`. -/
private theorem _root_.DerivedCategory.ApproximatesFrom.of_isIso {C : Type*} [Category* C]
    [Abelian C] [HasDerivedCategory C] {K K' : DerivedCategory C} (f : K ⟶ K') [IsIso f] (m : ℤ) :
    DerivedCategory.ApproximatesFrom f m :=
  ⟨fun _ _ ↦ inferInstance, inferInstance⟩

section Affine

variable (B S hS) (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- **An approximation by a strictly perfect complex on an affine algebraic space.** If
`Φ(M) ∈ D(𝒪_{yoneda.obj U})` is approximated from `m` by a strictly perfect complex, then `M ∈ D(R)`
is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_approximatesFrom_representedAffineDerivedAssociated
    (M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))
    (P : CochainComplex (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) ℤ)
    (hP : IsStrictlyPerfect.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).O)) P)
    (m : ℤ) (ψ : DerivedCategory.Q.obj P ⟶ (representedAffineDerivedAssociated B S hS U).obj M)
    (hψ : DerivedCategory.ApproximatesFrom ψ m) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom M m := by
  obtain ⟨N, a, b, hGE, hLE, hfin, hproj, ⟨e⟩⟩ :=
    exists_iso_representedAffineDerivedAssociated_of_isStrictlyPerfect (DerivedCategory.Q.obj P) P
      hP (Iso.refl _)
  let Φ₀ := representedAffineAssociated B S hS U
  have hff : (representedAffineDerivedAssociated B S hS U).FullyFaithful :=
    (representedAffineDerivedAdjunction B S hS U).fullyFaithfulLOfIsIsoUnit
  have := (representedAffineAssociatedFullyFaithful B S hS U).full
  have := (representedAffineAssociatedFullyFaithful B S hS U).faithful
  let α := hff.preimage (e.inv ≫ ψ)
  have hα' : DerivedCategory.ApproximatesFrom
      ((representedAffineDerivedAssociated B S hS U).map α) m := by
    rw [hff.map_preimage]
    exact (DerivedCategory.ApproximatesFrom.of_isIso e.inv m).comp hψ
  have hα := DerivedCategory.ApproximatesFrom.of_mapDerivedCategory Φ₀ hα'
  have hNperf : DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj N) :=
    ⟨N, a, b, hGE, hLE, hfin, hproj, ⟨Iso.refl _⟩⟩
  obtain ⟨E, hE, β, hβi, hβe⟩ := (DCAG.PseudoCoherence.pseudoCoherent_iff_all _).1
    ((DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension _).1.1 hNperf).1 m
  have hc := DerivedCategory.ApproximatesFrom.comp (φ := β) ⟨hβi, hβe⟩ hα
  exact ⟨E, hE, β ≫ α, hc.1, hc.2⟩

/-- **Pseudo-coherence of the derived sections after an affine étale base change.** If the
pullback of `E ∈ D_QCoh(𝒪_{yoneda.obj U})` to an affine chart `V` of `U` is approximated from `m`
by a bounded complex of retracts of finite free modules, then `RΓ(E) ⊗_R Γ(V, 𝒪_V)` is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_extendScalars_representedAffineDerivedSections_of_approximation
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hQ : QcohDerived B S hS (schemeSpace U) E) (m : ℤ) {V : SmallEtale B S hS (yoneda.obj U)}
    (φ : V ⟶ representedAffineFinalChart B S hS U)
    [hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS _).obj V))]
    (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (chartSpace B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ V))) ℤ)
    (hP : ∀ j, IsRetractOfFiniteFree (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS
      (chartSpace B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ V))) (P.X j))
    (a b : ℤ) (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b)
    (ψ : DerivedCategory.Q.obj P ⟶ (smallEtaleDerivedModulePullback B S hS
      (chartToSpace B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ V)).obj E)
    (hψ : DerivedCategory.ApproximatesFrom ψ m) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS _).map φ))).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (DerivedCategory.Q.objPreimage
          ((representedAffineDerivedSections B S hS U).obj E)))) m := by
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hQ
  let K := (representedAffineDerivedSections B S hS U).obj E
  let K₀ := DerivedCategory.Q.objPreimage K
  let g : (SmallEtale.toOver B S hS _).obj V ⟶ U := (SmallEtale.toOver B S hS _).map φ
  let f := (Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map g)).hom
  have hflat : f.Flat := flat_chartRestrict_of_isAffine
    (hF := isAlgebraicSpace_yoneda B S hS U)
    φ (isAffineChart_representedAffineFinalChart B S hS U) hV
  have hchart : chartToSpace B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ V =
      representedSpaceMap B S hS g :=
    ObjectProperty.hom_ext _ ((CostructuredArrow.w φ.hom).symm.trans (Category.comp_id _))
  let e := (smallEtaleDerivedModulePullbackCongr B S hS hchart).app E ≪≫
    (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).mapIso
      ((asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)).symm ≪≫
        (representedAffineDerivedAssociated B S hS U).mapIso
          (DerivedCategory.Q.objObjPreimageIso K).symm) ≪≫
    (representedAffineDerivedBaseChangeIso B S hS g).app (DerivedCategory.Q.obj K₀) ≪≫
    (representedAffineDerivedAssociated B S hS _).mapIso
      ((RingTheory.TorIndependence.flatDerivedExtensionScalarsIso f hflat).app
        (DerivedCategory.Q.obj K₀) ≪≫
        let := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
        (ModuleCat.extendScalars.{u, u, u} f).mapDerivedCategoryFactors.app K₀)
  exact isPseudoCoherentFrom_of_approximatesFrom_representedAffineDerivedAssociated B S hS _
    _ P (isStrictlyPerfect_of_isRetractOfFiniteFree _ P hP a b ha hb) m (ψ ≫ e.hom)
    (DerivedCategory.ApproximatesFrom.comp_iso ψ e m hψ)

/-- Let `U` be affine and `E ∈ D_QCoh(𝒪_{yoneda.obj U})`.  If the pullback of `E` to a chart `W` is
approximated from `m` by a bounded complex of retracts of finite free modules, then
`RΓ(E) ⊗_R Γ(V, 𝒪_V)` is `m`-pseudo-coherent for every affine chart `V` over `W`. -/
theorem isPseudoCoherentFrom_extendScalars_representedAffineDerivedSections_of_hom
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hQ : QcohDerived B S hS (schemeSpace U) E) (m : ℤ) {V W : SmallEtale B S hS (yoneda.obj U)}
    (φ : V ⟶ representedAffineFinalChart B S hS U) (h : V ⟶ W)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS _).obj V))]
    (hW : HasStrictlyPerfectApproximation B S hS ((smallEtaleDerivedModulePullback B S hS
      (chartToSpace B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ W)).obj E) m) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS _).map φ))).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (DerivedCategory.Q.objPreimage
          ((representedAffineDerivedSections B S hS U).obj E)))) m := by
  obtain ⟨P, hP, ⟨a, b, ha, hb⟩, ψ, hψi, hψe⟩ :=
    HasStrictlyPerfectApproximation.chartRestriction
      (X := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩) h hW
  exact isPseudoCoherentFrom_extendScalars_representedAffineDerivedSections_of_approximation
    B S hS U E hQ m φ P hP a b ha hb ψ ⟨hψi, hψe⟩

/-- **The derived sections of an `m`-pseudo-coherent object on an affine represented algebraic
space are `m`-pseudo-coherent.** If `E ∈ D_QCoh(𝒪_{yoneda.obj U})` is `m`-pseudo-coherent and
`U` has affine underlying scheme `Spec R`, then `RΓ(E)` is an `m`-pseudo-coherent object of
`D(R)`. -/
theorem isPseudoCoherentFrom_representedAffineDerivedSections_obj
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hQ : QcohDerived B S hS (schemeSpace U) E) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherentFrom E m) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom
      ((representedAffineDerivedSections B S hS U).obj E) m := by
  classical
  set K := (representedAffineDerivedSections B S hS U).obj E
  let K₀ := DerivedCategory.Q.objPreimage K
  let X₀ : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  obtain ⟨R, hR, happ⟩ := exists_chart_approximation_of_isPseudoCoherentFrom B S hS (X := X₀) E m hE
    (representedAffineFinalChart B S hS U)
  obtain ⟨n, V, φ, haff, hmem, -, hpre⟩ := SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS
    (yoneda.obj U) (isAffineChart_representedAffineFinalChart B S hS U) hR
  let Ui : Fin n → BigFppfOver B S hS := fun i ↦ (SmallEtale.toOver B S hS _).obj (V i)
  let f : ∀ i, Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) →+*
      Γ((BigFppfOver.toScheme B S hS).obj (Ui i), ⊤) := fun i ↦
    (Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS _).map (φ i)))).hom
  have hloc : ∀ i, DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (f i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K₀)) m := by
    intro i
    have := haff i
    obtain ⟨W, h, k, hk, -⟩ := hmem i
    exact isPseudoCoherentFrom_extendScalars_representedAffineDerivedSections_of_hom B S hS U E hQ m
      (φ i) h (happ k hk)
  have hφ : (RingHom.pi f).FaithfullyFlat := faithfullyFlat_pi_chartRing B S hS (yoneda.obj U)
    (isAlgebraicSpace_yoneda B S hS U) (isAffineChart_representedAffineFinalChart B S hS U) φ
    haff hpre
  let S' : Fin n → Type u := fun j ↦ Γ((BigFppfOver.toScheme B S hS).obj (Ui j), ⊤)
  exact (DCAG.Cohomology.PseudoCoherence.FpqcDescent.isPseudoCoherentFrom_of_faithfullyFlat_pi
    (S := S') f hφ K₀ m hloc).of_iso (DerivedCategory.Q.objObjPreimageIso K)

/-- **On an affine represented algebraic space, `m`-pseudo-coherence of an object of `D_QCoh` is
`m`-pseudo-coherence of its derived sections.** -/
theorem isPseudoCoherentFrom_iff_representedAffineDerivedSections
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hQ : QcohDerived B S hS (schemeSpace U) E) (m : ℤ) :
    (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).IsPseudoCoherentFrom E m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom
        ((representedAffineDerivedSections B S hS U).obj E) m := by
  refine ⟨isPseudoCoherentFrom_representedAffineDerivedSections_obj B S hS U E hQ m,
    fun h ↦ ?_⟩
  have hP : HasStrictlyPerfectApproximation B S hS
      (Y := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩) E m :=
    exists_approximation_of_isPseudoCoherentFrom_representedAffineDerivedSections B S hS U E hQ m h
  refine isPseudoCoherentFrom_of_chart_approximation
    (X := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩) E m fun V ↦
      ⟨fun _ _ ↦ True, ?_, fun W _ _ ↦ hP.smallEtaleDerivedModulePullback_obj
        (chartToSpace B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ W)⟩
  rw [show Sieve.generate (fun (W : SmallEtale B S hS (yoneda.obj U)) (_ : W ⟶ V) ↦ True) = ⊤
    from top_unique fun W g _ ↦ Sieve.le_generate _ _ g trivial]
  exact (SmallEtale.topology B S hS (yoneda.obj U)).top_mem V

end Affine

end AlgebraicGeometry.Space

end
