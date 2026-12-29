/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekEtale
public import SchemeTheory.MoreOnFlatness.NagataCompactification.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.Domination
public import TopicsForDerivedCategoriesInGeometry.Duality.RepresentedCoherent

/-!
# The upper shriek functor of a morphism of schemes and of the algebraic spaces it represents

Let `g : T' ⟶ T` be a morphism of the big fppf site, separated and of finite type on the underlying
schemes, with `T` Noetherian.  Under the equivalences `D_QCoh(𝒪_{T₀}) ≌ D_qc(h_T)` of
[Stacks, Tag 071Q], the functor `g₀^!` of schemes ([Stacks, Tag 0A9Y]) corresponds to the functor
`h_g^!` of algebraic spaces.  Both are the restriction along an open immersion of the right adjoint
of the derived direct image of a compactification.

## Main definitions

* `DCAG.Duality.representedShriekIso`: the comparison for a compactification
  `g = g_p ∘ g_j` in the site.

## Main results

* `DCAG.Duality.nonempty_representedShriek_iso_of_fac`: the comparison for a
  compactification of `g` in the site and an arbitrary compactification of `h_g`.
* `DCAG.Duality.nonempty_representedShriek_iso`: the comparison for arbitrary
  compactifications of `g₀` and of `h_g`.
* `DCAG.Duality.nonempty_upperShriek_representedSpaceMap_iso_pullQc`: `h_g^! ≅ Lh_g^*`
  on `D^+_qc(h_T)` for `g₀` étale ([Stacks, Tag 0FWI]).

## References

* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0E6E](https://stacks.math.columbia.edu/tag/0E6E)
* [Stacks Project, Tag 0FWI](https://stacks.math.columbia.edu/tag/0FWI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 20000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance 100] HasDerivedCategory.standard
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The compactification `h_{T'} ⟶ h_{Tb} ⟶ h_T` of `h_g` given by a factorization `g = g_p ∘ g_j`
in the site with `g_j` an open immersion and `g_p` proper on the underlying schemes. -/
def representedCompactification {T' Tb T : BigFppfOver B S hS} {g : T' ⟶ T} (gj : T' ⟶ Tb)
    (gp : Tb ⟶ T) (hj : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map gj))
    (hp : AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map gp)) (h : gj ≫ gp = g) :
    Compactification (representedSpaceMap B S hS g) where
  space := representedSpace Tb
  j := representedSpaceMap B S hS gj
  p := representedSpaceMap B S hS gp
  isOpenImmersion_j := isOpenImmersion_yoneda_map B S hS gj hj
  isProper_p := isProper_yoneda_map B S hS gp hp
  fac := ObjectProperty.hom_ext _
    ((yoneda.map_comp gj gp).symm.trans (congrArg yoneda.map h))

variable {T' Tb T : BigFppfOver B S hS} {g : T' ⟶ T}
  (gj : T' ⟶ Tb) (gp : Tb ⟶ T)
  (hj : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map gj))
  [AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map gp)] (h : gj ≫ gp = g)
  [CompactSpace ((BigFppfOver.toScheme B S hS).obj T)]
  [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T)]
  [CompactSpace ((BigFppfOver.toScheme B S hS).obj Tb)]
  [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj Tb)]
  (hTqc : IsQuasiCompactSpace B S hS (representedSpace T).1)
  (hTqs : IsQuasiSeparatedSpace (representedSpace T))
  (hTbqc : IsQuasiCompactSpace B S hS (representedSpace Tb).1)
  (hTbqs : IsQuasiSeparatedSpace (representedSpace Tb))

/-- Under the equivalences of [Stacks, Tag 071Q], the functor `g_j₀^* ∘ g_p₀^×` of schemes
corresponds to `h_g^! = Lh_{g_j}^* ∘ h_{g_p}^×`: the right adjoints correspond by
[Stacks, Tag 0E6E] and the pullbacks by [Stacks, Tag 08GH]. -/
def representedShriekIso :
    (DCAG.Duality.twistedInverseImage ((BigFppfOver.toScheme B S hS).map gp)
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
      DCAG.Duality.quasiCoherentDerivedPullback' ((BigFppfOver.toScheme B S hS).map gj)) ⋙
        (representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ≅
      (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor ⋙
        upperShriek (representedCompactification gj gp hj inferInstance h) hTqc hTqs :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (representedQuasicoherentDerivedPullbackIso gj) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (representedRightAdjointIso B.contains_terminal gp hTbqc hTbqs hTqc
      hTqs) _ ≪≫
    Functor.associator _ _ _

/-- **Upper shriek functors for a compactification in the site.**  Let `g = g_p ∘ g_j` in the site
with `g_j` an open immersion and `g_p` proper on the underlying schemes, all of them quasi-compact
and quasi-separated and `T₀` Noetherian.  For every compactification `c` of `h_g`, the functors
`g_j₀^* ∘ g_p₀^×` and `h_g^!` correspond under the equivalences of [Stacks, Tag 071Q]. -/
theorem nonempty_representedShriek_iso_of_fac {T' Tb T : BigFppfOver B S hS} {g : T' ⟶ T}
    (gj : T' ⟶ Tb) (gp : Tb ⟶ T)
    [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj Tb)]
    [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj Tb)]
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T')]
    [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T')]
    (hj : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map gj))
    [AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map gp)] (h : gj ≫ gp = g)
    (c : Compactification (representedSpaceMap B S hS g)) :
    Nonempty ((DCAG.Duality.twistedInverseImage ((BigFppfOver.toScheme B S hS).map gp)
          (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
        DCAG.Duality.quasiCoherentDerivedPullback' ((BigFppfOver.toScheme B S hS).map gj)) ⋙
          (representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ≅
      (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor ⋙
        upperShriek c (isNoetherian_yoneda_of_isNoetherian T).1
          (isNoetherian_yoneda_of_isNoetherian T).2.1) := by
  have hTN : Space.IsNoetherian B S hS B.contains_terminal (representedSpace T).1 :=
    isNoetherian_yoneda_of_isNoetherian T
  have hqs (U : BigFppfOver B S hS) [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U)] :
      IsQuasiSeparatedSpace (representedSpace U) :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS B.contains_terminal U).2
      inferInstance
  obtain ⟨e⟩ := nonempty_upperShriek_iso (representedCompactification gj gp hj inferInstance h) c
    hTN (isQuasiCompactSpace_yoneda_obj B S hS inferInstance) (hqs T')
  exact ⟨representedShriekIso gj gp hj h hTN.1 hTN.2.1
    (isQuasiCompactSpace_yoneda_obj B S hS inferInstance) (hqs Tb) ≪≫ Functor.isoWhiskerLeft _ e⟩

/-- **Upper shriek functors of schemes and of algebraic spaces.**  Let `g : T' ⟶ T` be a morphism of
the site whose underlying morphism of schemes `g₀` is separated and of finite type, with `T₀`
Noetherian.  For every compactification `j` of `g₀` and every compactification `c` of the morphism
`h_g` of algebraic spaces, `g₀^!` and `h_g^!` correspond under the equivalences
`D_QCoh(𝒪_{T₀}) ≌ D_qc(h_T)` of [Stacks, Tag 071Q]. -/
theorem nonempty_representedShriek_iso {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g)]
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g)]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map g)]
    (j : CompactificationOf (Over.mk ((BigFppfOver.toScheme B S hS).map g)))
    (c : Compactification (representedSpaceMap B S hS g)) :
    Nonempty (DCAG.Duality.schemeShriek
          (DCAG.Duality.ftsHomToBase ((BigFppfOver.toScheme B S hS).map g)) j ⋙
        (representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ≅
      (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor ⋙
        upperShriek c (isNoetherian_yoneda_of_isNoetherian T).1
          (isNoetherian_yoneda_of_isNoetherian T).2.1) := by
  have : CompactSpace j.space := QuasiCompact.compactSpace_of_compactSpace j.toBase
  have : IsLocallyNoetherian j.space := LocallyOfFiniteType.isLocallyNoetherian j.toBase
  have : AlgebraicGeometry.IsNoetherian j.space := {}
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj T') :=
    QuasiCompact.compactSpace_of_compactSpace ((BigFppfOver.toScheme B S hS).map g)
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T') :=
    LocallyOfFiniteType.isLocallyNoetherian ((BigFppfOver.toScheme B S hS).map g)
  have hB : B.Contains j.space :=
    (Scheme.size_le_of_locallyOfFiniteType j.toBase).trans_lt T.left.property
  let Tb : BigFppfOver B S hS := siteObject B S hS hB (j.toBase ≫ T.hom.hom)
  let gp : Tb ⟶ T := Over.homMk (ObjectProperty.homMk j.toBase) rfl
  have hfac : j.immersion ≫ j.toBase = (BigFppfOver.toScheme B S hS).map g :=
    DCAG.Duality.immersion_comp_toBase
      (DCAG.Duality.ftsHomToBase ((BigFppfOver.toScheme B S hS).map g)) j
  let gj : T' ⟶ Tb := Over.homMk (ObjectProperty.homMk j.immersion) (by
    refine ObjectProperty.hom_ext _ ?_
    change j.immersion ≫ j.toBase ≫ T.hom.hom = T'.hom.hom
    rw [← Category.assoc, hfac]
    exact congrArg (fun φ ↦ φ.hom) (Over.w g))
  have hgp : AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map gp) :=
    inferInstanceAs (AlgebraicGeometry.IsProper j.toBase)
  have hgj : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map gj) :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion j.immersion)
  have hg : gj ≫ gp = g := by
    ext
    exact hfac
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj Tb) :=
    inferInstanceAs (CompactSpace j.space)
  have : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj Tb) :=
    inferInstanceAs (QuasiSeparatedSpace j.space)
  exact nonempty_representedShriek_iso_of_fac gj gp hgj hg c

/-- **The upper shriek functor of an étale morphism of schemes** ([Stacks, Tag 0FWI]).  Let
`g : T' ⟶ T` be a morphism of the site whose underlying morphism of schemes `g₀` is étale, separated
and quasi-compact, with `T₀` Noetherian.  For every compactification of the morphism `h_g` of
algebraic spaces and every `E ∈ D^+_qc(h_T)`, `h_g^!E ≅ Lh_g^*E`.  This is AxiomMath's
`DCAG.Duality.upperShriekIsoPullbackOfEtale` for `g₀`, under the equivalences of
[Stacks, Tag 071Q]. -/
theorem nonempty_upperShriek_representedSpaceMap_iso_pullQc {T' T : BigFppfOver B S hS}
    (g : T' ⟶ T) [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g)]
    [Etale ((BigFppfOver.toScheme B S hS).map g)]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map g)]
    (hTN : Space.IsNoetherian B S hS B.contains_terminal (representedSpace T).1)
    (c : Compactification (representedSpaceMap B S hS g))
    (E : (Dqc (representedSpace T)).FullSubcategory) (hE : DplusQc (representedSpace T) E.obj) :
    Nonempty ((upperShriek c hTN.1 hTN.2.1).obj E ≅
      (pullQc (representedSpaceMap B S hS g)).obj E) := by
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj T') :=
    QuasiCompact.compactSpace_of_compactSpace ((BigFppfOver.toScheme B S hS).map g)
  have : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T') :=
    quasiSeparatedSpace_of_quasiSeparated ((BigFppfOver.toScheme B S hS).map g)
  obtain ⟨j, -⟩ := hasCompactification_of_compactSpace_quasiSeparatedSpace
    ((BigFppfOver.toScheme B S hS).map g)
  obtain ⟨e⟩ := nonempty_representedShriek_iso g j c
  let Φ := representedDualityQuasicoherentDerivedEquivalence B S hS T
  let Φ' := representedDualityQuasicoherentDerivedEquivalence B S hS T'
  let f := DCAG.Duality.ftsHomToBase ((BigFppfOver.toScheme B S hS).map g)
  let ε : Φ.functor.obj (Φ.inverse.obj E) ≅ E := Φ.counitIso.app E
  have hK : DerivedCategoryB.IsBoundedBelow (Φ.inverse.obj E).obj := by
    obtain ⟨n₀, hn₀⟩ := hE.1
    exact ⟨n₀, fun n hn ↦ (isZero_homology_representedDuality_iff T _ n).1 ((hn₀ n hn).of_iso
      ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) n).mapIso
        ((ObjectProperty.ι _).mapIso ε)))⟩
  have : Etale f.left := inferInstanceAs (Etale ((BigFppfOver.toScheme B S hS).map g))
  exact ⟨(upperShriek c hTN.1 hTN.2.1).mapIso ε.symm ≪≫ (e.app (Φ.inverse.obj E)).symm ≪≫
    Φ'.functor.mapIso ((DCAG.Duality.upperShriekIsoPullbackOfEtale f j).app ⟨_, hK⟩) ≪≫
    (representedQuasicoherentDerivedPullbackIso g).app (Φ.inverse.obj E) ≪≫
    (pullQc (representedSpaceMap B S hS g)).mapIso ε⟩

end DCAG.Duality
