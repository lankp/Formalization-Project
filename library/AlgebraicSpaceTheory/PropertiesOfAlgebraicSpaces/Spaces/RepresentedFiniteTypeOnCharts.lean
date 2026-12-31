/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedFiniteTypeOnCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationTransport
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetTransport
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType

/-!
# Modules of finite type under an equivalence of ringed sites

Being of finite type is invariant under an equivalence of ringed sites. Hence a quasi-coherent
module of finite type on a scheme gives a module of finite type on the small étale site of the
algebraic space that the scheme represents.

## Main results

* `DCAG.SheafOfModules.FiniteTypeTransport.hasFiniteGlobalGenerators_of_functor`: a functor that
  preserves colimits and the structure sheaf preserves generation by finitely many global sections.
* `DCAG.SheafOfModules.FiniteTypeTransport.hasFiniteGlobalGenerators_reindex`,
  `DCAG.SheafOfModules.FiniteTypeTransport.hasFiniteGlobalGenerators_of_reindex`: an equivalence of
  ringed sites preserves and reflects it.
* `DCAG.SheafOfModules.FiniteTypeTransport.isFiniteTypeOnSite_reindex`,
  `DCAG.SheafOfModules.FiniteTypeTransport.isFiniteTypeOnSite_of_reindex`: the same for modules of
  finite type.
* `AlgebraicGeometry.Space.isFiniteTypeOnSite_representedQuasicoherentSchemeEquivalence`: the
  application to a representable algebraic space.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 08HD](https://stacks.math.columbia.edu/tag/08HD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG.SheafOfModules.FiniteTypeTransport

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A functor that preserves colimits and carries the structure sheaf to the structure sheaf
preserves generation by finitely many global sections. -/
theorem hasFiniteGlobalGenerators_of_functor
    {C' : Type u} [Category.{v} C'] {J' : GrothendieckTopology C'} {R' : Sheaf J' RingCat.{w}}
    (M : SheafOfModules.{w} R)
    {F₀ : SheafOfModules.{w} R ⥤ SheafOfModules.{w} R'}
    {F : SheafOfModules.{max u v w} R ⥤ SheafOfModules.{max u v w} R'}
    [PreservesColimitsOfSize.{max u v w, max u v w} F]
    (η₁ : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (SheafOfModules.unit R)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (SheafOfModules.unit R'))
    (ηM : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} M) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (F₀.obj M))
    (h : M.HasFiniteGlobalGenerators) : (F₀.obj M).HasFiniteGlobalGenerators := by
  let _ : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink F
  obtain ⟨n, P, ι, hP, π, hπ⟩ := h
  have _ : Epi π := hπ
  have hPmap : IsColimit (Cofan.mk (F.obj P) (fun i ↦ F.map (ι i))) :=
    (Cofan.isColimitMapCoconeEquiv F _ (Cofan.mk P ι)).toFun (isColimitOfPreserves F hP.some)
  refine ⟨n, F.obj P, fun i ↦ η₁.inv ≫ F.map (ι i),
    ⟨GlobalPresentationTransport.isColimitCofanPrecompose η₁.symm _ hPmap⟩,
    F.map π ≫ ηM.hom, ?_⟩
  have _ : Epi (F.map π) := inferInstance
  infer_instance

/-- Generation by finitely many global sections is invariant under isomorphism. -/
theorem hasFiniteGlobalGenerators_of_iso {M N : SheafOfModules.{w} R} (e : M ≅ N)
    (h : M.HasFiniteGlobalGenerators) : N.HasFiniteGlobalGenerators := by
  obtain ⟨n, P, ι, hP, π, hπ⟩ := h
  have _ : Epi π := hπ
  exact ⟨n, P, ι, hP, π ≫ (SheafOfModules.uliftForPresentationMapIso.{u, v, w, w, max u v w}
    e).hom, inferInstance⟩

/-- Generation by finitely many global sections is preserved by restriction along a morphism of the
site. -/
theorem hasFiniteGlobalGenerators_overMap (M : SheafOfModules.{w} R) {X Y : C} (f : X ⟶ Y)
    (h : (M.over Y).HasFiniteGlobalGenerators) : (M.over X).HasFiniteGlobalGenerators := by
  have _ (Z : C) : HasSheafify (J.over Z) AddCommGrpCat.{max u v w} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (J.over Z)
  have _ (Z : C) : (J.over Z).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
      max u v, v} (J.over Z)
  have _ : PreservesColimitsOfSize.{max u v w, max u v w}
      (SheafOfModules.overMap.{max u v w} R f) :=
    DCAG.SheafOfModules.overMap_preservesColimits.{u, v, max u v w, w} R f
  have hη₁ : (SheafOfModules.overMap.{max u v w} R f).obj
      (SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
        (SheafOfModules.unit (R.over Y))) ≅
      SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
        (SheafOfModules.unit (R.over X)) :=
    GlobalPresentationTransport.pushforwardUliftIso.{max u v, v, w, max u v w}
        (Sheaf.pushforwardOverMapIso R f).inv (SheafOfModules.unit (R.over Y)) ≪≫
      SheafOfModules.uliftForPresentationMapIso.{max u v, v, w, w, max u v w}
        (SheafOfModules.overMapUnitIso f)
  have hηM : (SheafOfModules.overMap.{max u v w} R f).obj
      (SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w} (M.over Y)) ≅
      SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
        ((SheafOfModules.overMap.{w} R f).obj (M.over Y)) :=
    GlobalPresentationTransport.pushforwardUliftIso.{max u v, v, w, max u v w}
      (Sheaf.pushforwardOverMapIso R f).inv (M.over Y)
  exact hasFiniteGlobalGenerators_of_iso.{max u v, v, w}
    ((SheafOfModules.overFunctorMap R f).app M)
    (hasFiniteGlobalGenerators_of_functor.{max u v, v, w} (M.over Y)
      (F₀ := SheafOfModules.overMap.{w} R f)
      (F := SheafOfModules.overMap.{max u v w} R f) hη₁ hηM h)

end Transport

section Reindex

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

variable (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (R : Sheaf J RingCat.{w})

/-- If a module is generated by finitely many global sections, then so is its transport along an
equivalence of ringed sites. -/
theorem hasFiniteGlobalGenerators_reindex (M : SheafOfModules.{w} R)
    (h : M.HasFiniteGlobalGenerators) :
    ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj
      M).HasFiniteGlobalGenerators := by
  let φ : reindexRing J' e R ⟶
      (e.functor.sheafPushforwardContinuous RingCat.{w} J' J).obj R := 𝟙 _
  let F₀ := SheafOfModules.pushforward.{w} φ
  let eHi : SheafOfModules.{max u v w} R ≌ SheafOfModules.{max u v w} (reindexRing J' e R) :=
    reindexEquivalence e R
  let F := eHi.functor
  let _ : F.IsLeftAdjoint := eHi.isLeftAdjoint_functor
  have hU : F₀.obj (SheafOfModules.unit R) ≅
      SheafOfModules.unit (reindexRing J' e R) := Iso.refl _
  have hη₁ : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
      (SheafOfModules.unit R)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (SheafOfModules.unit (reindexRing J' e R)) :=
    GlobalPresentationTransport.pushforwardUliftIso.{u, v, w, max u v w} φ
        (SheafOfModules.unit R) ≪≫
      SheafOfModules.uliftForPresentationMapIso.{u, v, w, w, max u v w} hU
  have hηM : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} M) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (F₀.obj M) :=
    GlobalPresentationTransport.pushforwardUliftIso.{u, v, w, max u v w} φ M
  exact hasFiniteGlobalGenerators_of_functor (F₀ := F₀) (F := F) M hη₁ hηM h

/-- If the transport of a module along an equivalence of ringed sites is generated by finitely many
global sections, then so is the module. -/
theorem hasFiniteGlobalGenerators_of_reindex (M : SheafOfModules.{w} R)
    (h : ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj
      M).HasFiniteGlobalGenerators) : M.HasFiniteGlobalGenerators := by
  let ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} J J').obj (reindexRing J' e R) :=
    reindexBackSharp e R
  let F₀ := SheafOfModules.pushforward.{w} ψ
  let eLo : SheafOfModules.{w} R ≌ SheafOfModules.{w} (reindexRing J' e R) :=
    reindexEquivalence e R
  let eHi : SheafOfModules.{max u v w} R ≌ SheafOfModules.{max u v w} (reindexRing J' e R) :=
    reindexEquivalence e R
  let F := eHi.inverse
  let _ : F.IsLeftAdjoint := eHi.symm.isLeftAdjoint_functor
  have hU : F₀.obj (SheafOfModules.unit (reindexRing J' e R)) ≅ SheafOfModules.unit R :=
    (eLo.unitIso.app (SheafOfModules.unit R)).symm
  have hη₁ : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
      (SheafOfModules.unit (reindexRing J' e R))) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (SheafOfModules.unit R) :=
    GlobalPresentationTransport.pushforwardUliftIso.{u, v, w, max u v w} ψ
        (SheafOfModules.unit (reindexRing J' e R)) ≪≫
      SheafOfModules.uliftForPresentationMapIso.{u, v, w, w, max u v w} hU
  have hηM : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
      ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj M)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (F₀.obj ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj M)) :=
    GlobalPresentationTransport.pushforwardUliftIso.{u, v, w, max u v w} ψ _
  exact hasFiniteGlobalGenerators_of_iso (eLo.unitIso.app M).symm
    (hasFiniteGlobalGenerators_of_functor (F₀ := F₀) (F := F) _ hη₁ hηM h)

section Slice

variable [e.inverse.IsDenseSubsite J J']

omit [e.inverse.IsContinuous J J'] in
/-- If the restriction of `M` to `e.functor.obj V` is generated by finitely many global sections,
then so is the restriction to `V` of the transport of `M`. -/
theorem hasFiniteGlobalGenerators_over_reindex (M : SheafOfModules.{w} R) (V : C')
    (h : (M.over (e.functor.obj V)).HasFiniteGlobalGenerators) :
    (((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj M).over
      V).HasFiniteGlobalGenerators := by
  rw [over_reindex_eq]
  exact hasFiniteGlobalGenerators_reindex (overSiteEquivalence e V)
    (R.over (e.functor.obj V)) (M.over (e.functor.obj V)) h

omit [e.inverse.IsContinuous J J'] in
/-- If a module is of finite type, then so is its transport along an equivalence of ringed sites. -/
theorem isFiniteTypeOnSite_reindex (M : SheafOfModules.{w} R) [hM : M.IsFiniteTypeOnSite] :
    ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj
      M).IsFiniteTypeOnSite where
  locally_finitelyGenerated V := by
    obtain ⟨I, W, g, hcov, hgen⟩ := hM.locally_finitelyGenerated (e.functor.obj V)
    exact ⟨I, fun i ↦ e.inverse.obj (W i),
      fun i ↦ e.inverse.map (g i) ≫ e.unitIso.inv.app V,
      Sieve.ofArrows_inverse_mem e g hcov,
      fun i ↦ hasFiniteGlobalGenerators_over_reindex e R M _
        (hasFiniteGlobalGenerators_overMap M (e.counitIso.app (W i)).hom (hgen i))⟩

end Slice

section SliceReflect

variable [e.inverse.IsDenseSubsite J J'] [e.functor.IsDenseSubsite J' J]

omit [e.inverse.IsContinuous J J'] [Functor.IsDenseSubsite J' J e.functor] in
/-- If the restriction to `V` of the transport of `M` is generated by finitely many global sections,
then so is the restriction of `M` to `e.functor.obj V`. -/
theorem hasFiniteGlobalGenerators_over_of_reindex (M : SheafOfModules.{w} R) (V : C')
    (h : (((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj M).over
      V).HasFiniteGlobalGenerators) :
    (M.over (e.functor.obj V)).HasFiniteGlobalGenerators := by
  rw [over_reindex_eq] at h
  exact hasFiniteGlobalGenerators_of_reindex (overSiteEquivalence e V)
    (R.over (e.functor.obj V)) (M.over (e.functor.obj V)) h

omit [e.inverse.IsContinuous J J'] in
/-- If the transport of a module along an equivalence of ringed sites is of finite type, then so is
the module. -/
theorem isFiniteTypeOnSite_of_reindex (M : SheafOfModules.{w} R)
    (hN : ((SheafOfModules.pushforward.{w} (𝟙 (reindexRing J' e R))).obj
      M).IsFiniteTypeOnSite) : M.IsFiniteTypeOnSite where
  locally_finitelyGenerated U := by
    let : e.symm.inverse.IsDenseSubsite J' J :=
      inferInstanceAs (e.functor.IsDenseSubsite J' J)
    obtain ⟨I, W, g, hcov, hgen⟩ := hN.locally_finitelyGenerated (e.inverse.obj U)
    exact ⟨I, fun i ↦ e.functor.obj (W i),
      fun i ↦ e.functor.map (g i) ≫ e.counitIso.hom.app U,
      Sieve.ofArrows_inverse_mem e.symm g hcov,
      fun i ↦ hasFiniteGlobalGenerators_over_of_reindex e R M (W i) (hgen i)⟩

end SliceReflect

end Reindex

end DCAG.SheafOfModules.FiniteTypeTransport

namespace AlgebraicGeometry.Space

open DCAG.SheafOfModules.FiniteTypeTransport

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- Let `M` be a quasi-coherent module of finite type on the scheme of `U`. The associated module on
the small étale site of the algebraic space `U` is of finite type. -/
theorem isFiniteTypeOnSite_representedQuasicoherentSchemeEquivalence
    (M : SheafOfModules.{u} ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf)
    (hM : SheafOfModules.IsQuasicoherent M) (hft : SheafOfModules.IsFiniteType M) :
    SheafOfModules.IsFiniteTypeOnSite
      ((representedQuasicoherentSchemeEquivalence B S hS U).functor.obj ⟨M, hM⟩).obj := by
  have : SheafOfModules.IsFiniteTypeOnSite
      ((AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj M) :=
    AlgebraicGeometry.SmallEtale.isFiniteTypeOnSite_associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property M
      (DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType M hft)
  exact isFiniteTypeOnSite_reindex
    (J' := SmallEtale.topology B S hS (yoneda.obj U))
    (representedSmallEtaleEquivalence B S hS U)
    (representedSchemeStructureSheaf B S hS U)
    ((AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj M)

end AlgebraicGeometry.Space
