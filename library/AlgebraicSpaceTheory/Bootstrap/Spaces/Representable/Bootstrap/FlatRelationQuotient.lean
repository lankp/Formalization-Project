/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/FlatRelationQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Quotients.AlgebraicQuotient
public import AlgebraicSpaceTheory.Bootstrap.Spaces.LocallyQuasiFiniteQuotient
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Quotients.CoveringMap
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.Fppf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.TopologyTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FppfSourceLocalityFiniteType
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.EquivalenceRelationGroupoid
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Quotients.ChartRelation
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.CohenMacaulayQuotientUnchanged
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Cardinality
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.SheavesOfModules.EvaluationZero
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.Conormal.RelativeDifferentials
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.Schemes.ResidueFieldEvaluation
public import SchemeTheory.TopologiesOnSchemes.Fppf.PointsLocallySurjective
public import SchemeTheory.Varieties.SmoothOverField.SeparableClosedPoints

/-!
# Quotients by flat relations

The fppf quotient sheaf of a flat, locally finitely presented equivalence relation is an algebraic
space, for relations of schemes and of algebraic spaces.

## Main results

* `AlgebraicGeometry.isAlgebraicSpace_quotientSheaf_of_flat`: the case of a relation of schemes.
* `AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf`: the case of a relation of algebraic
  spaces.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03XX, 0489, 04S6
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Groupoids

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)

/-! ### Relations of schemes -/

/-- Let `G` be a groupoid scheme with flat target and `p : V ⟶ U` a morphism to its scheme of
objects.  If the site contains `V ×_U R`, it contains `V`. -/
private theorem contains_left_of_contains_pullback_target (G : GroupoidScheme S) {V : Over S}
    (p : V ⟶ G.objects) [Flat G.target.left] (hs : B.Contains (pullback p G.target).left) :
    B.Contains V.left := by
  have := groupoidTarget_surjective G
  have h := ((IsPullback.of_hasPullback p G.target).map (Over.forget S)).flip
  have : Flat (pullback.fst p G.target).left := MorphismProperty.of_isPullback (P := @Flat) h ‹_›
  have : Surjective (pullback.fst p G.target).left :=
    MorphismProperty.of_isPullback (P := @Surjective) h ‹_›
  exact Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit B.cutoff_isStrongPrelimit
    (pullback.fst p G.target).left hs

/-- For a flat, locally finitely presented equivalence relation of schemes in the site there is an
equivalence relation in the site with an isomorphic quotient sheaf whose source and target are flat,
locally of finite presentation and locally quasi-finite.  See [Stacks, Tag 0489]. -/
private theorem exists_groupoidScheme_locallyQuasiFinite
    (G : GroupoidScheme S)
    (hU : B.Contains G.objects.left) [IsEquivalenceRelation G.target G.source]
    [Flat G.source.left] [LocallyOfFinitePresentation G.source.left]
    [Flat G.target.left] [LocallyOfFinitePresentation G.target.left] :
    ∃ G' : GroupoidScheme S, B.Contains G'.objects.left ∧ Mono (groupoidPreRelation G') ∧
      (Flat G'.source.left ∧ Flat G'.target.left) ∧
      (LocallyOfFinitePresentation G'.source.left ∧ LocallyOfFinitePresentation G'.target.left) ∧
      (LocallyQuasiFinite G'.source.left ∧ LocallyQuasiFinite G'.target.left) ∧
      Nonempty (quotientSheaf (BigFppfOver.topology B S hS) (Over.post (X := B.obj hS) B.inclusion)
          (groupoidPreRelation G') ≅
        quotientSheaf (BigFppfOver.topology B S hS) (Over.post (X := B.obj hS) B.inclusion)
          (groupoidPreRelation G)) := by
  let g : Over.mk ((cohenMacaulayOpen G).ι ≫ G.objects.hom) ⟶ G.objects :=
    Over.homMk (cohenMacaulayOpen G).ι
  let H := GroupoidScheme.restrict G g
  have : IsEquivalenceRelation H.groupoid.target H.groupoid.source :=
    isEquivalenceRelation_cohenMacaulayRestriction G
  have := isIso_restrictionQuotientMap_cohenMacaulayOpen B S hS G hU
    (B.contains_arrows_of_isEquivalenceRelation G hU) H
  obtain ⟨N⟩ := exists_quasiFiniteRefinement_cohenMacaulayRestriction B S hS G hU
  let H' := GroupoidScheme.restrict H.groupoid N.projection
  have := GroupoidScheme.isIso_restrictionQuotientMap_of_reach_cover (BigFppfOver.topology B S hS)
    (Over.post (X := B.obj hS) B.inclusion) inferInstance H.groupoid N.projection H' N.siteSource
    N.siteTarget N.siteSourceIso N.siteTargetIso N.cover N.cover_spec N.cover_mem
  refine ⟨H'.groupoid, ?_, mono_groupoidPreRelation_restriction H.groupoid N.projection H',
    ⟨restriction_source_mem _ _ H' _ N.reach_flat, restriction_target_mem _ _ H' _ N.reach_flat⟩,
    ⟨restriction_source_mem _ _ H' _ N.reach_locallyOfFinitePresentation,
      restriction_target_mem _ _ H' _ N.reach_locallyOfFinitePresentation⟩,
    ⟨restriction_source_mem _ _ H' _ N.reach_locallyQuasiFinite,
      restriction_target_mem _ _ H' _ N.reach_locallyQuasiFinite⟩,
    ⟨asIso (GroupoidScheme.restrictionQuotientMap _ _ H.groupoid N.projection H') ≪≫
      asIso (GroupoidScheme.restrictionQuotientMap _ _ G g H)⟩⟩
  have : Flat g.left := inferInstanceAs (Flat (cohenMacaulayOpen G).ι)
  obtain ⟨-, _⟩ := restriction_source_target_mem @Flat g ‹_› ‹_› H
  rw [H'.objects_eq]
  exact contains_left_of_contains_pullback_target H.groupoid N.projection
    ((Scheme.size_congr ((Over.forget S).mapIso N.siteSourceIso)).symm.trans_lt
      N.siteSource.left.property)

/-- **Stacks 04S6**, condition (2).  Let `U` be a scheme over `S` in the big fppf site and
`j : R ⟶ U ×_S U` an equivalence relation of schemes whose source and target are flat and locally of
finite presentation.  Then the fppf quotient sheaf `U/R` is an algebraic space. -/
@[stacks 04S6 "condition (2)"]
theorem isAlgebraicSpace_quotientSheaf_of_flat
    {R U : Over S} (hU : B.Contains U.left) (j : PreRelation R U)
    [IsEquivalenceRelation j.target j.source]
    [Flat j.source.left] [LocallyOfFinitePresentation j.source.left]
    [Flat j.target.left] [LocallyOfFinitePresentation j.target.left] :
    IsAlgebraicSpace B S hS (quotientSheaf (BigFppfOver.topology B S hS)
      (Over.post (X := B.obj hS) B.inclusion) j).obj := by
  obtain ⟨G, ⟨rfl, rfl, hs, ht⟩, -⟩ := existsUnique_groupoidScheme_of_isEquivalenceRelation j
  replace hs : G.source = j.source := by simpa using hs
  replace ht : G.target = j.target := by simpa using ht
  obtain rfl : groupoidPreRelation G = j := prod.hom_ext
    ((prod.lift_fst _ _).trans ht) ((prod.lift_snd _ _).trans hs)
  have : IsEquivalenceRelation G.target G.source := hs ▸ ht ▸ inferInstance
  have : Flat G.source.left := hs ▸ inferInstance
  have : Flat G.target.left := ht ▸ inferInstance
  have : LocallyOfFinitePresentation G.source.left := hs ▸ inferInstance
  have : LocallyOfFinitePresentation G.target.left := ht ▸ inferInstance
  obtain ⟨G', hU', _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨e⟩⟩ := exists_groupoidScheme_locallyQuasiFinite hS G
    hU
  exact isAlgebraicSpace_of_iso B S hS ((sheafToPresheaf _ _).mapIso e).symm
    (isAlgebraicSpace_quotientSheaf_of_locallyQuasiFinite hS hU')

namespace Space

/-! ### Relations of algebraic spaces -/

variable {hS} {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : Over Z}

/-- The arrows of the restriction of `j : R ⟶ U × U` along `g : U' ⟶ U` are the iterated fibre
product `U' ×_U R ×_U U'`, and its components are the outer projections. -/
private theorem exists_isPullback_restriction {C : Type*} [Category* C] [HasBinaryProducts C]
    [HasPullbacks C] {R U U' : C} (j : R ⟶ U ⨯ U) (g : U' ⟶ U) :
    ∃ (A D : C) (a₁ : A ⟶ U') (a₂ : A ⟶ R) (d₁ : D ⟶ R) (d₂ : D ⟶ U')
      (p₁ : pullback (prod.map g g) j ⟶ A) (p₂ : pullback (prod.map g g) j ⟶ D),
      IsPullback a₁ a₂ g (j ≫ prod.fst) ∧ IsPullback d₁ d₂ (j ≫ prod.snd) g ∧
      IsPullback p₁ p₂ a₂ d₁ ∧ pullback.fst (prod.map g g) j ≫ prod.fst = p₁ ≫ a₁ ∧
      pullback.fst (prod.map g g) j ≫ prod.snd = p₂ ≫ d₂ := by
  have hA := IsPullback.of_hasPullback g (j ≫ prod.fst)
  have hD := IsPullback.of_hasPullback (j ≫ prod.snd) g
  have hP := IsPullback.of_hasPullback (pullback.snd g (j ≫ prod.fst))
    (pullback.fst (j ≫ prod.snd) g)
  have h := isPullback_prodLift_of_isPullback hA hD hP
  rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id] at h
  refine ⟨_, _, _, _, _, _, h.isoPullback.inv ≫ pullback.fst _ _,
    h.isoPullback.inv ≫ pullback.snd _ _, hA, hD, hP.of_iso h.isoPullback (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp), ?_, ?_⟩
  · rw [Category.assoc, Iso.eq_inv_comp, h.isoPullback_hom_fst_assoc, prod.lift_fst]
  · rw [Category.assoc, Iso.eq_inv_comp, h.isoPullback_hom_fst_assoc, prod.lift_snd]

/-- A fibre product over `Z` of algebraic spaces is an algebraic space. -/
private theorem isAlgebraicSpace_of_isPullback {P X Y W : Over Z} {p : P ⟶ X} {q : P ⟶ Y}
    {f : X ⟶ W}
    {g : Y ⟶ W} (h : IsPullback p q f g)
    (hX : IsAlgebraicSpace B S hS X.left) (hY : IsAlgebraicSpace B S hS Y.left)
    (hW : IsAlgebraicSpace B S hS W.left) : IsAlgebraicSpace B S hS P.left :=
  isAlgebraicSpace_of_iso B S hS (h.map (Over.forget Z)).isoPullback.symm
    (isAlgebraicSpace_pullback B S hS f.left g.left hX hY hW)

/-- A property of the target and the source of `j` on étale charts passes to the restriction of `j`
along a representable étale morphism `g : U' ⟶ U`. -/
private theorem holdsOnEveryEtaleChart_restrict (P : MorphismProperty Scheme.{u}) {U' : Over Z}
    (j : PreRelation R U) (g : U' ⟶ U)
    (hg : (MorphismProperty.inverseImage @Etale.{u} (BigFppfOver.toScheme B S hS)).presheaf g.left)
    (ht : HoldsOnEveryEtaleChart B S hS P j.target.left)
    (hs : HoldsOnEveryEtaleChart B S hS P j.source.left) :
    HoldsOnEveryEtaleChart B S hS P (PreRelation.restrict j g).target.left ∧
      HoldsOnEveryEtaleChart B S hS P (PreRelation.restrict j g).source.left := by
  obtain ⟨A, D, a₁, a₂, d₁, d₂, p₁, p₂, hA, hD, hP, hit, his⟩ :=
    exists_isPullback_restriction j g
  have : (MorphismProperty.inverseImage @Etale.{u}
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hA := hA.map (Over.forget Z)
  have hD := hD.map (Over.forget Z)
  have hP := hP.map (Over.forget Z)
  have h₁ := MorphismProperty.of_isPullback hP.flip (MorphismProperty.of_isPullback hD.flip hg)
  have h₂ := MorphismProperty.of_isPullback hP (MorphismProperty.of_isPullback hA hg)
  constructor
  · refine (congrArg (·.left) hit) ▸ ?_
    exact holdsOnEveryEtaleChart_etale_comp B S hS _ _ h₁
      (holdsOnEveryEtaleChart_of_isPullback B S hS hA hg ht)
  · refine (congrArg (·.left) his) ▸ ?_
    exact holdsOnEveryEtaleChart_etale_comp B S hS _ _ h₂
      (holdsOnEveryEtaleChart_of_isPullback B S hS hD.flip hg hs)

/-- An algebraic space `P` with an equivalence relation `t, s : P ⟶ V` on a scheme `V` of the site
is a scheme if `s` is locally of finite presentation.  See [Stacks, Tag 03XX]. -/
private theorem isRepresentable_of_isEquivalenceRelation {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) {V : BigFppfOver B S hS} (t s : P ⟶ yoneda.obj V)
    (h : IsEquivalenceRelation t s) (hs : IsLocallyOfFinitePresentation B S hS s) :
    P.IsRepresentable := by
  have : HasBinaryProducts (BigFppfOver B S hS) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hV := isAlgebraicSpace_yoneda B S hS
  let e : yoneda.obj (V ⨯ V) ≅ yoneda.obj V ⨯ yoneda.obj V := PreservesLimitPair.iso yoneda V V
  let q : P ⟶ yoneda.obj (V ⨯ V) := prod.lift t s ≫ e.inv
  have : Mono (prod.lift t s) := by
    obtain ⟨r⟩ := h.nonempty_equivalenceRelation
    refine ⟨fun a b hab ↦ r.right_cancellation _ _ ?_ ?_⟩
    · rw [← prod.lift_fst t s, ← Category.assoc, hab, Category.assoc]
    · rw [← prod.lift_snd t s, ← Category.assoc, hab, Category.assoc]
  have : Mono e.inv := IsIso.mono_of_iso e.inv
  have hq' : Mono q := mono_comp (prod.lift t s) e.inv
  have hq : IsLocallyOfFiniteType B S hS q := by
    refine isLocallyOfFiniteType_of_comp B S hS hP (hV _) (hV V) q (yoneda.map prod.snd) ?_
    rw [Category.assoc, PreservesLimitPair.iso_inv_snd, prod.lift_snd]
    exact isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hs
  exact isRepresentable_of_locallyQuasiFinite_separated B S hS P _ hP (hV _) q inferInstance
    (isLocallyQuasiFinite_of_mono B S hS q hq' hq)
    (isSeparated_of_mono B S hS q hq')

/-- A property of schemes that is stable under base change, étale local on source and target, and
local on the target for the fppf topology, holds for a morphism `f` of the site if it holds on every
étale chart of `a`, where `f` is `a` after an isomorphism of the sources. -/
private theorem property_of_holdsOnEveryEtaleChart (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P) [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget Scheme.fppfPrecoverage] {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X Y : BigFppfOver B S hS} {f : X ⟶ Y} (e : F ≅ yoneda.obj X) {a : F ⟶ yoneda.obj Y}
    (h : yoneda.map f = e.inv ≫ a) (ha : HoldsOnEveryEtaleChart B S hS P a) :
    P ((BigFppfOver.toScheme B S hS).map f) :=
  MorphismProperty.of_relative_map (P := P.inverseImage (BigFppfOver.toScheme B S hS)) (F := yoneda)
    ((holdsOnEveryEtaleChart_iff_relative B S hS P hP (isAlgebraicSpace_yoneda B S hS X)
      (isAlgebraicSpace_yoneda B S hS Y) _ (.map yoneda f)).1
      (h ▸ holdsOnEveryEtaleChart_etale_comp B S hS _ _ (presheaf_etale_of_iso B S hS e.symm) ha))

/-- A property as above that holds on every étale chart of two morphisms to a scheme of the site
holds for the source and the target of the relation of schemes that they define. -/
private theorem relation_source_target_mem (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P) [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget Scheme.fppfPrecoverage] {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X Y : BigFppfOver B S hS} {t s : X ⟶ Y} (e : F ≅ yoneda.obj X) {a b : F ⟶ yoneda.obj Y}
    (ht : yoneda.map t = e.inv ≫ a) (hs : yoneda.map s = e.inv ≫ b)
    (ha : HoldsOnEveryEtaleChart B S hS P a) (hb : HoldsOnEveryEtaleChart B S hS P b) :
    P (relation B S hS s t).source.left ∧ P (relation B S hS s t).target.left := by
  have htr : (relation B S hS s t).target = (Over.post B.inclusion).map t := prod.lift_fst _ _
  have hsr : (relation B S hS s t).source = (Over.post B.inclusion).map s := prod.lift_snd _ _
  exact ⟨hsr ▸ property_of_holdsOnEveryEtaleChart P hP e hs hb,
    htr ▸ property_of_holdsOnEveryEtaleChart P hP e ht ha⟩

/-- A pair of morphisms of the site that is an equivalence relation is one of schemes over `S`. -/
private theorem isEquivalenceRelation_relation {X Y : BigFppfOver B S hS} (t s : X ⟶ Y)
    (h : IsEquivalenceRelation t s) :
    IsEquivalenceRelation (relation B S hS s t).target (relation B S hS s t).source := by
  have : HasFiniteLimits B.Schemes := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesFiniteLimits B.inclusion :=
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks B.inclusion
  have htr : (relation B S hS s t).target = (Over.post B.inclusion).map t := prod.lift_fst _ _
  have hsr : (relation B S hS s t).source = (Over.post B.inclusion).map s := prod.lift_snd _ _
  rw [htr, hsr]
  exact isEquivalenceRelation_map _ t s h

/-- The quotient of a flat, locally finitely presented equivalence relation of algebraic spaces on a
scheme `V` of the site is an algebraic space. -/
private theorem isAlgebraicSpace_quotientSheaf_of_yoneda {V : BigFppfOver B S hS}
    {q : yoneda.obj V ⟶ Z}
    (j : PreRelation R (Over.mk q)) (hR : IsAlgebraicSpace B S hS R.left)
    (hj : IsEquivalenceRelation j.target j.source)
    (ht : IsFlat B S hS j.target.left) (ht' : IsLocallyOfFinitePresentation B S hS j.target.left)
    (hs : IsFlat B S hS j.source.left) (hs' : IsLocallyOfFinitePresentation B S hS j.source.left) :
    IsAlgebraicSpace B S hS (quotientSheaf j).obj := by
  have : HasBinaryProducts (BigFppfOver B S hS) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have := isRepresentable_of_isEquivalenceRelation hR _ _ (isEquivalenceRelation_left _ _ hj) hs'
  let e : R.left ≅ yoneda.obj R.left.reprX := R.left.reprW.symm
  let t := yoneda.preimage (e.inv ≫ j.target.left)
  let s := yoneda.preimage (e.inv ≫ j.source.left)
  have hte : yoneda.map t = e.inv ≫ j.target.left := yoneda.map_preimage _
  have hse : yoneda.map s = e.inv ≫ j.source.left := yoneda.map_preimage _
  have htj : j.target.left = e.hom ≫ yoneda.map t := e.eq_inv_comp.1 hte |>.symm
  have hsj : j.source.left = e.hom ≫ yoneda.map s := e.eq_inv_comp.1 hse |>.symm
  have : MorphismProperty.IsLocalAtTarget (@Flat.{u}) Scheme.fppfPrecoverage :=
    .of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  have : MorphismProperty.IsLocalAtTarget (@LocallyOfFinitePresentation.{u})
      Scheme.fppfPrecoverage := .of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  have : HasPullback s t := HasLimitsOfShape.has_limit _
  have : IsEquivalenceRelation (relation B S hS s t).target (relation B S hS s t).source :=
    isEquivalenceRelation_relation t s
      (isEquivalenceRelation_of_map_of_iso yoneda e t s
        (htj ▸ hsj ▸ isEquivalenceRelation_left _ _ hj))
  obtain ⟨_, _⟩ :=
    relation_source_target_mem @Flat Flat.isEtaleLocalOnSourceAndTarget e hte hse ht hs
  obtain ⟨_, _⟩ := relation_source_target_mem @LocallyOfFinitePresentation
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget e hte hse ht' hs'
  let i := (presheafToSheaf (BigFppfOver.topology B S hS) (Type u)).mapIso
    (quotientPresheafIsoPoints B S hS j s t e htj hsj)
  exact isAlgebraicSpace_of_iso B S hS ((sheafToPresheaf _ _).mapIso i)
    (isAlgebraicSpace_quotientSheaf_of_flat hS (U := (Over.post (X := B.obj hS) B.inclusion).obj V)
      V.left.property (relation B S hS s t))

/-- **Stacks 04S6**, condition (1).  Let `Z` be a presheaf on the big fppf site of `S` and
`j : R ⟶ U ×_Z U` an equivalence relation of algebraic spaces whose target and source are flat and
locally of finite presentation.  Then the fppf quotient sheaf `U/R` is an algebraic space. -/
@[stacks 04S6 "condition (1)"]
theorem isAlgebraicSpace_quotientSheaf (j : PreRelation R U) (hR : IsAlgebraicSpace B S hS R.left)
    (hU : IsAlgebraicSpace B S hS U.left) (hj : IsEquivalenceRelation j.target j.source)
    (ht : IsFlat B S hS j.target.left) (ht' : IsLocallyOfFinitePresentation B S hS j.target.left)
    (hs : IsFlat B S hS j.source.left) (hs' : IsLocallyOfFinitePresentation B S hS j.source.left) :
    IsAlgebraicSpace B S hS (quotientSheaf j).obj := by
  obtain ⟨V, a, ha, ha'⟩ := hU.exists_atlas
  let g : chartInSlice U a ⟶ U := chartInSliceMap U a
  have := isIso_restrictQuotientSheafMap_chartInSliceMap j
    ((isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).1 hj).2 a ha ha'
  obtain ⟨A, D, a₁, a₂, d₁, d₂, p₁, p₂, hA, hD, hP, -⟩ := exists_isPullback_restriction j g
  have hV : IsAlgebraicSpace B S hS (chartInSlice U a).left := isAlgebraicSpace_yoneda B S hS V
  have hR' : IsAlgebraicSpace B S hS (PreRelation.restriction j g).left :=
    isAlgebraicSpace_of_isPullback hP (isAlgebraicSpace_of_isPullback hA hV hR hU)
      (isAlgebraicSpace_of_isPullback hD hR hV hU) hR
  obtain ⟨h₁, h₂⟩ := holdsOnEveryEtaleChart_restrict @Flat j g ha' ht hs
  obtain ⟨h₃, h₄⟩ := holdsOnEveryEtaleChart_restrict @LocallyOfFinitePresentation j g ha' ht' hs'
  exact isAlgebraicSpace_of_iso B S hS
    ((sheafToPresheaf _ _).mapIso (asIso (restrictQuotientSheafMap j g)))
    (isAlgebraicSpace_quotientSheaf_of_yoneda (PreRelation.restrict j g) hR' inferInstance h₁ h₃ h₂
      h₄)

end Space

end AlgebraicGeometry

end
