/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.AlgebraicSpaces.AffineSpaceSiteObject
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RelativeSchemeCharts
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariskiPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariskiTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import Preliminaries.CohomologyOnSites.Perfect.PseudoCoherenceAndTorAmplitudeGeneral
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.EtaleLocality
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.SchemeTorDimension
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.StructureSheaf

/-!
# Relative perfectness and finite Tor dimension over the base

Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces which is flat and
locally of finite presentation.  An object `E` of `D(𝒪_Y)` is called *`X`-perfect* if it is
pseudo-coherent and locally of finite Tor dimension over `f⁻¹𝒪_X` ([Stacks, Tag 0DKN]).  A
pseudo-coherent `E` is `X`-perfect if and only if it is `f`-perfect, that is, `E ⊗^L Lf^*A` is
bounded for every bounded `A ∈ D_qc(X)` ([GL26, Definition 4.1 and Remark 6.19]).

## Main results

* `DCAG.RelativelyPerfect.isPerfectRelativeToCanonical_iff_isRelativelyPerfect`: the comparison, for
  a pseudo-coherent object.
* `DCAG.RelativelyPerfect.isRelativelyPerfect_representedSpaceMap_iff`: relative perfectness
  for a morphism of schemes is finite Tor dimension over the inverse image of the structure sheaf.
* `DCAG.RelativelyPerfect.isPerfectRelativeToCanonical_iff`: an object of `D(𝒪_Y)` is
  `X`-perfect if and only if it is pseudo-coherent and `f`-perfect.
* `DCAG.RelativelyPerfect.isPerfectRelativeToCanonical_structureDerived`: the structure
  sheaf `𝒪_Y` is `X`-perfect.
* `DCAG.RelativelyPerfect.isPerfectRelativeToCanonical_affineSpaceProj_structureDerived`:
  for an affine scheme `T`, the structure sheaf of affine space `𝔸ⁿ_T` is `T`-perfect.

## Implementation notes

Both notions are étale local (`isRelativelyPerfect_iff_etaleLocally`,
`AlgebraicGeometry.Space.isPerfectRelativeToCanonical_tfae_chartDiagram`).  On a square of étale
charts `V ⟶ U` over `f` by quasi-compact quasi-separated schemes, [GVLMRP25, Proposition 3.1]
identifies perfectness relative to `V ⟶ U` with finite Tor dimension over the inverse image of `𝒪_U`
(`DCAG.RelativelyPerfect.isRelativelyPerfect_representedSpaceMap_iff`).  That proposition is about
modules on the Zariski sites of `V` and `U`; its first condition, that `E ⊗^L Lg^*` preserves
bounded objects with quasi-coherent cohomology, is `g`-perfectness on the small étale sites by
`AlgebraicGeometry.Space.isBounded_representedZariskiTensorPullback_iff`.

## References

* [GL26] Definition 4.1, Theorem 4.8, Remark 6.19
* [GVLMRP25] Proposition 3.1
* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 0DKN](https://stacks.math.columbia.edu/tag/0DKN)
* [Stacks Project, Tag 0DKQ](https://stacks.math.columbia.edu/tag/0DKQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] sheafTensor_additive_inverseImageRingedSite_over
  sheafTensor_obj_additive_inverseImageRingedSite_over
  hasMapBifunctor_sheafTensor_inverseImageRingedSite_over

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- A commutative square `q ≫ f = g ≫ p` with `p : U ⟶ X` and `q : V ⟶ Y` étale morphisms from
schemes, as a square of étale charts over `f`. -/
def chartDiagramOfEtaleSquare {f : Y ⟶ X} {U V : BigFppfOver B S hS} {p : yonedaSpace B S hS U ⟶ X}
    {q : yonedaSpace B S hS V ⟶ Y} {g : yonedaSpace B S hS V ⟶ yonedaSpace B S hS U}
    (w : q ≫ f = g ≫ p) (hp : IsEtale B S hS p.hom) (hq : IsEtale B S hS q.hom) :
    ChartDiagram B S hS Y.1 X.1 f.hom where
  U := ⟨CostructuredArrow.mk q.hom, (isEtale_iff_presheaf_of_yoneda B S hS _).1 hq⟩
  V := ⟨CostructuredArrow.mk p.hom, (isEtale_iff_presheaf_of_yoneda B S hS _).1 hp⟩
  g := yoneda.preimage g.hom
  comm := by simpa using congrArg (fun k ↦ k.hom) w

/-- For a pseudo-coherent object `E` of `D(𝒪_Y)` and an étale chart `V ⟶ Y`, the object of `D(𝒪_V)`
on the Zariski site which corresponds to the restriction of `E` is pseudo-coherent
(Stacks 08HE). -/
theorem isPseudoCoherent_chartObject {E : D B S hS Y}
    (hE : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherent E) (hq : Dqc Y E)
    (V : SmallEtale B S hS Y.1) :
    RingedSpace.IsPseudoCoherent (X := (representedScheme B S hS
      ((SmallEtale.toOver B S hS Y.1).obj V)).toRingedSpace) (chartObject V E) := by
  refine (isPseudoCoherent_representedZariskiDerivedPullback_iff _ _).1 ?_
  exact isPseudoCoherent_of_iso (chartObjectIso V E hq).symm
    (isPseudoCoherent_smallEtaleDerivedModulePullback (chartToSpace B S hS Y V) E hE)

/-- Let `g : V ⟶ U` be a morphism of schemes with `U` quasi-separated and `F` an object of `D(𝒪_V)`
on the Zariski site with quasi-coherent cohomology.  The object of `D(𝒪_V)` on the small étale site
which corresponds to `F` is `g`-perfect if and only if `F` has finite Tor dimension over `g⁻¹𝒪_U`:
this is the equivalence of the first and the third condition of [GVLMRP25, Proposition 3.1]. -/
theorem isRelativelyPerfect_representedSpaceMap_iff {V U : BigFppfOver B S hS} (g : V ⟶ U)
    [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U)] {F : RepresentedZariskiDerived V}
    (hF : ∀ j, ((DerivedCategory.homologyFunctor _ j).obj F).IsQuasicoherent) :
    IsRelativelyPerfect (representedSpaceMap B S hS g)
        ((representedZariskiDerivedPullback B S hS V).obj F) ↔
      DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension
        (RingedSpace.inverseImage ((BigFppfOver.toScheme B S hS).obj U).toRingedSpace
          ((BigFppfOver.toScheme B S hS).map g).base)
        (((BigFppfOver.toScheme B S hS).map g).derivedScalarRestriction.obj F) := by
  have htfae := relativePerfectness_tfae ((BigFppfOver.toScheme B S hS).map g) hF
  have hscheme := htfae.out 1 3
  have hF' := isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj B S hS V F hF
  refine Iff.trans ⟨fun h N hN ↦ ?_,
    fun h ↦ isRelativelyPerfect_iff.2 ⟨hF', fun A hA ↦ ?_⟩⟩ hscheme
  · refine ⟨(isBounded_representedZariskiTensorPullback_iff g F N hF hN.2).2
      (h.dbqc_tensorObj_pull ⟨?_, ?_⟩).1,
      isQuasicoherent_homology_representedZariskiTensorPullback g F N hF hN.2⟩
    · exact (isBounded_representedZariskiDerivedPullback_obj_iff N hN.2).2 hN.1
    · exact isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj B S hS U N hN.2
  · let N := (representedZariskiDerivedPushforward B S hS U).obj A
    have hN := isQuasicoherent_homology_representedZariskiDerivedPushforward_obj B S hS U A hA.2
    have := isIso_representedZariskiDerivedAdjunction_counit_app B S hS U A hA.2
    let e : (representedZariskiDerivedPullback B S hS U).obj N ≅ A :=
      asIso ((representedZariskiDerivedAdjunction B S hS U).counit.app A)
    have hNb := (isBounded_representedZariskiDerivedPullback_obj_iff N hN).1
      (Perfectness.dbqc_of_iso e.symm hA).1
    refine Perfectness.dbqc_of_iso (((tensor _).obj _).mapIso
      ((pull (representedSpaceMap B S hS g)).mapIso e))
        ⟨(isBounded_representedZariskiTensorPullback_iff g F N hF hN).1 (h N ⟨hNb, hN⟩).1, ?_⟩
    exact qcohDerived_smallEtaleDerivedTensor _ _ _ hF'
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _
        (isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj B S hS U N hN))

/-- Let `f : Y ⟶ X` be a morphism of algebraic spaces, `E ∈ D_qc(Y)`, and `V ⟶ U` a square of étale
charts over `f` with `V` quasi-compact and `U` quasi-separated.  The restriction of `E` to `V` is
perfect relative to `V ⟶ U` if and only if the corresponding object on the Zariski site of `V` has
locally finite Tor dimension over the inverse image of `𝒪_U`. -/
theorem isRelativelyPerfect_pull_chartToSpace_iff {f : Y ⟶ X} {E : D B S hS Y} (hE : Dqc Y E)
    (d : ChartDiagram B S hS Y.1 X.1 f.hom)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.U))]
    [QuasiSeparatedSpace
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj d.V))] :
    IsRelativelyPerfect (representedSpaceMap B S hS d.g)
        ((pull (chartToSpace B S hS Y d.U)).obj E) ↔
      RingedSpace.LocallyHasFiniteTorDimension _
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
          (RingedSpace.inverseImage (representedScheme B S hS
            ((SmallEtale.toOver B S hS X.1).obj d.V)).toRingedSpace
              ((BigFppfOver.toScheme B S hS).map d.g).base))
        (((BigFppfOver.toScheme B S hS).map d.g).derivedScalarRestriction.obj
          (chartObject d.U E)) := by
  let g₀ := (BigFppfOver.toScheme B S hS).map d.g
  have hiso := chartObjectIso d.U E hE
  have : CompactSpace (RingedSpace.inverseImage ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.1).obj d.V)).toRingedSpace g₀.base).carrier :=
    inferInstanceAs (CompactSpace
      ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.U)))
  have htor := (RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iff _
    (g₀.derivedScalarRestriction.obj (chartObject d.U E))).trans
      (AffineRelativeTorAmplitude.locallyHasFiniteTorDimension_iff_hasFiniteTorDimension _)
  have hperf := (isRelativelyPerfect_representedSpaceMap_iff d.g
    (isQuasicoherent_homology_chartObject d.U E hE)).trans htor.symm
  exact Iff.trans ⟨isRelativelyPerfect_of_iso hiso.symm,
    isRelativelyPerfect_of_iso hiso⟩ hperf

/-- **Remark 6.19** (`rem:comparison_stacks_project`): for a morphism `f : Y ⟶ X` of quasi-compact
quasi-separated algebraic spaces which is flat and locally of finite presentation, a pseudo-coherent
object `E` of `D(𝒪_Y)` is `X`-perfect, that is, locally of finite Tor dimension over `f⁻¹𝒪_X`
(`AlgebraicGeometry.Space.IsPerfectRelativeToCanonical`, [Stacks, Tag 0DKN]), if and only if it is
`f`-perfect.

Source statement: "Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces which is flat and locally of finite presentation. In [Tag 0DKN] (see also
[Lieblich:2006]), a pseudocoherent $E\in D(\mathcal{O}_Y)$ is called $X$-perfect if it locally has
finite tor-dimension as an object of $D(f^{-1}\mathcal{O}_X)$. This agrees with
$f$-perfectness."

The theorem is the last of these sentences; the first two fix the setting and recall the definition.
Both notions are étale local (`isRelativelyPerfect_iff_etaleLocally`,
`AlgebraicGeometry.Space.isPerfectRelativeToCanonical_tfae_chartDiagram`); on étale charts which are
quasi-compact quasi-separated schemes they agree by
`DCAG.RelativelyPerfect.relativePerfectness_tfae` ([GVLMRP25, Proposition 3.1]). -/
@[paper GL26 "rem:comparison_stacks_project"]
theorem isPerfectRelativeToCanonical_iff_isRelativelyPerfect
    (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom) {E : D B S hS Y}
    (hE : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherent E) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hflat hlfp E ↔
      IsRelativelyPerfect f E := by
  have hq : Dqc Y E := derivedCategoryB_of_isPseudoCoherent B S hS _ _ E hE
  have hforall := (isPerfectRelativeToCanonical_tfae_chartDiagram f hflat hlfp E hq).out 1 2
  have hexists := (isPerfectRelativeToCanonical_tfae_chartDiagram f hflat hlfp E hq).out 1 3
  refine ⟨fun h ↦ isRelativelyPerfect_of_etaleLocallyRelativelyPerfect f hXqc
    hXqs hYqc hq <| etaleLocallyRelativelyPerfect_iff.2
      fun U V p q g w hU hV hp hps hq' hqs ↦ ?_, fun h ↦ ?_⟩
  · let d := chartDiagramOfEtaleSquare w hp hq'
    have : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Y.1).obj d.U)) := hV.compactSpace
    have : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.1).obj d.V)) := hU.quasiSeparatedSpace
    have hg : representedSpaceMap B S hS d.g = g :=
      ObjectProperty.hom_ext _ (yoneda.map_preimage g.hom)
    exact hg ▸ (isRelativelyPerfect_pull_chartToSpace_iff hq d).2 (hforall.1 h d).2
  · obtain ⟨U, V, p, q, g, hU, hV, hp, hps, hq', hqs, w⟩ :=
      exists_affine_etale_surjective_square f hXqc hXqs hYqc
    let d := chartDiagramOfEtaleSquare w hp hq'
    have : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Y.1).obj d.U)) :=
      (isQcqsScheme_of_isAffine hV).compactSpace
    have : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.1).obj d.V)) :=
      (isQcqsScheme_of_isAffine hU).quasiSeparatedSpace
    have hloc := etaleLocallyRelativelyPerfect_iff.1 <| (isRelativelyPerfect_iff_etaleLocally f hXqc
      hXqs (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs hYqc _)
      (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS Y.2 hYqs _) hq).1 h
    refine hexists.2 ⟨d, hqs, isPseudoCoherent_chartObject hE hq d.U,
      (isRelativelyPerfect_pull_chartToSpace_iff hq d).1 ?_⟩
    exact hloc _ _ _ _ _ (chartToSpace_comp_eq f d) (isQcqsScheme_of_isAffine hU)
      (isQcqsScheme_of_isAffine hV) hp hps hq' hqs

/-- For a morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces which is flat and
locally of finite presentation, an object of `D(𝒪_Y)` is `X`-perfect, that is, pseudo-coherent and
locally of finite Tor dimension over `f⁻¹𝒪_X` ([Stacks, Tag 0DKN]), if and only if it is
pseudo-coherent and `f`-perfect. -/
theorem isPerfectRelativeToCanonical_iff (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hflat : IsFlat B S hS f.hom) (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (E : D B S hS Y) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hflat hlfp E ↔
      (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherent E ∧ IsRelativelyPerfect f E :=
  ⟨fun h ↦ ⟨h.1, (isPerfectRelativeToCanonical_iff_isRelativelyPerfect f hXqc hXqs hYqc hYqs
      hflat hlfp h.1).1 h⟩,
    fun h ↦ (isPerfectRelativeToCanonical_iff_isRelativelyPerfect f hXqc hXqs hYqc hYqs
      hflat hlfp h.1).2 h.2⟩

/-- For a morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces which is flat and
locally of finite presentation, the structure sheaf `𝒪_Y` is `X`-perfect in the sense of the
Stacks Project (Tag 0DKN): it is perfect, hence pseudo-coherent, and it is `f`-perfect because `f`
is flat (`DCAG.RelativelyPerfect.isRelativelyPerfect_structureObj_of_isFlatHom`). -/
theorem isPerfectRelativeToCanonical_structureDerived (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hflat : IsFlat B S hS f.hom) (hlfp : IsLocallyOfFinitePresentation B S hS f.hom) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hflat hlfp
      (structureDerived Y) :=
  (isPerfectRelativeToCanonical_iff f hXqc hXqs hYqc hYqs hflat hlfp _).2
    ⟨RingedSite.isPseudoCoherent_of_isPerfect_general _ (isPerfect_unit Y),
      isRelativelyPerfect_structureObj_of_isFlatHom f hflat⟩

section AffineSpace

variable {V U : BigFppfOver B S hS}

/-- The tensor bifunctor on a slice of the inverse-image ringed site of a morphism of schemes is
additive. -/
local instance instAdditiveSheafTensorRepresentedSpaceMap (g : V ⟶ U)
    (W : (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).C) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over W).O).Additive :=
  sheafTensor_additive_inverseImageRingedSite_over _ W

/-- The tensor product with a fixed module on a slice of the inverse-image ringed site of a
morphism of schemes is additive. -/
local instance instAdditiveSheafTensorObjRepresentedSpaceMap (g : V ⟶ U)
    (W : (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).C)
    (M : RingedSite.Modules.{u + 1, u, u}
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over W)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over W).O).obj
        M).Additive :=
  sheafTensor_obj_additive_inverseImageRingedSite_over _ W M

/-- The total tensor complexes on a slice of the inverse-image ringed site of a morphism of
schemes exist. -/
local instance instHasMapBifunctorSheafTensorRepresentedSpaceMap (g : V ⟶ U)
    (W : (inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).C)
    (K L : CochainComplex (RingedSite.Modules.{u + 1, u, u}
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over W)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS (representedSpaceMap B S hS g)).over W).O)
      (ComplexShape.up ℤ) :=
  hasMapBifunctor_sheafTensor_inverseImageRingedSite_over _ W K L

/-- For an affine scheme `T`, the structure sheaf of affine space `𝔸ⁿ_T` is perfect relative to the
projection `𝔸ⁿ_T ⟶ T`: it is pseudo-coherent and locally of finite Tor dimension over the inverse
image of `𝒪_T` ([Stacks, Tag 0DKN]).  For `n = 1` and `T` the spectrum of a field this is the affine
line: all hypotheses of
`DCAG.RelativelyPerfect.isPerfectRelativeToCanonical_iff_isRelativelyPerfect` hold there, for a
nonzero object and a morphism which is not an isomorphism. -/
theorem isPerfectRelativeToCanonical_affineSpaceProj_structureDerived (n : ℕ)
    (T : BigFppfOver B S hS)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS
      (representedSpaceMap B S hS (BigFppfOver.affineSpaceProj B S hS n T))
      (isFlat_yoneda_map B S hS _ (BigFppfOver.flat_toScheme_map_affineSpaceProj n T))
      (isLocallyOfFinitePresentation_yoneda_map B S hS _
        (BigFppfOver.locallyOfFinitePresentation_toScheme_map_affineSpaceProj n T))
      (structureDerived _) :=
  have hA := BigFppfOver.isAffine_affineSpace B S hS n T hT
  have hqs := isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS
  isPerfectRelativeToCanonical_structureDerived _
    (isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hT).compactSpace)
    (hqs T hT)
    (isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hA).compactSpace)
    (hqs _ hA) _ _

end AffineSpace

end DCAG.RelativelyPerfect
