/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.HasFiniteTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffine
public import SchemeTheory.TopologiesOnSchemes.BigFppfAffineObjects
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.EtaleLocality
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.StacksComparison

/-!
# Morphisms of finite tor-dimension, uniformly and on étale charts

For a morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces, two notions of finite
tor-dimension agree: the existence of one interval which contains the degrees of the cohomology of
`Lf^*M` for every quasi-coherent `M` ([GL26, Remark 4.2 (4)], `HasGlobalFiniteTorDimension`), and
the finite Tor dimension of the ring maps of all squares of affine étale charts over `f`
(AxiomMath's `AlgebraicGeometry.Space.HasFiniteTorDimension`).  Both say that `𝒪_Y` is `f`-perfect.

## Main results

* `DCAG.RelativelyPerfect.hasGlobalFiniteTorDimension_iff_hasFiniteTorDimension`: the two
  notions agree.
* `DCAG.RelativelyPerfect.HasGlobalFiniteTorDimension.hasFiniteTorDimension`: the uniform
  notion implies the étale-local one.
* `isRelativelyPerfect_structureDerived_iff_hasFiniteTorDimensionRingHom`: for a
  morphism `g` of affine schemes, the structure sheaf of the source is `g`-perfect if and only if
  the ring map has finite Tor dimension.

## References

* [GL26] Section 4.
* [Stacks] Tags 0652, 0DHY.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry.BigFppfOver (specGlobalSections specGlobalSectionsIso)
open AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

noncomputable section

universe u

namespace DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces such that `𝒪_Y`
is `f`-perfect.  Then `𝒪_{V'}` is `g`-perfect for every square `g ≫ b = c ≫ f` of étale morphisms
`b : V ⟶ X` and `c : V' ⟶ Y` from schemes with `V` affine.  The morphism `b` is quasi-affine by
[GL26, Lemma 2.19], so [GL26, Proposition 4.5] applies to the fibre product `Y ×_X V`, over which
`V'` is étale. -/
theorem isRelativelyPerfect_structureDerived_of_etale_square
    {f : Y ⟶ X}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (h : IsRelativelyPerfect f (structureDerived Y)) {V V' : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] {b : yonedaSpace B S hS V ⟶ X}
    {c : yonedaSpace B S hS V' ⟶ Y} {g : yonedaSpace B S hS V' ⟶ yonedaSpace B S hS V}
    (hb : IsEtale B S hS b.hom) (hc : IsEtale B S hS c.hom) (w : g ≫ b = c ≫ f) :
    IsRelativelyPerfect g (structureDerived _) := by
  have hW := isRelativelyPerfect_pull_of_isQuasiAffineHom f b (IsPullback.of_hasPullback f b)
    hYqc hYqs hXqc hXqs (isQuasiCompactSpace_yoneda_of_isAffine B S hS V inferInstance)
    (isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS B.contains_terminal V inferInstance)
    (isFlat_of_isEtale B S hS hb)
    (AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hXqs V inferInstance b) h
  exact isRelativelyPerfect_of_iso (smallEtaleDerivedPullbackUnitIso B S hS c)
    (isRelativelyPerfect_pull_of_isEtale_of_pullback w.symm hb hc hW)

/-- For a morphism `g : V' ⟶ V` of schemes with `V` quasi-separated, `𝒪_{V'}` on the small étale
site is `g`-perfect if and only if `𝒪_{V'}` on the Zariski site has finite Tor dimension over
`g⁻¹𝒪_V`: the case of the structure sheaf in `isRelativelyPerfect_representedSpaceMap_iff`. -/
theorem isRelativelyPerfect_structureDerived_iff_hasFiniteTorDimension {V V' : BigFppfOver B S hS}
    (g : V' ⟶ V) [QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj V)] :
    IsRelativelyPerfect (representedSpaceMap B S hS g) (structureDerived _) ↔
      DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension
        (RingedSpace.inverseImage ((BigFppfOver.toScheme B S hS).obj V).toRingedSpace
          ((BigFppfOver.toScheme B S hS).map g).base)
        (((BigFppfOver.toScheme B S hS).map g).derivedScalarRestriction.obj
          ((DerivedCategory.singleFunctor ((BigFppfOver.toScheme B S hS).obj V').Modules 0).obj
            (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj V').ringCatSheaf))) := by
  let e := DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackUnitIsoGeneral
    (representedZariskiRingedToposHomRepresentedZariskiRingedToposHom B S hS V')
  refine Iff.trans ⟨isRelativelyPerfect_of_iso e.symm,
    isRelativelyPerfect_of_iso e⟩
      (isRelativelyPerfect_representedSpaceMap_iff g fun j ↦ ?_)
  open DCAG.AlgebraicGeometry.AffinePushforwardTExactness in
  exact isQuasicoherent_homology_singleFunctor_obj 0 _
    (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _) j

/-- Let `e : W ≅ V` and `e' : W' ≅ V'` be isomorphisms of affine schemes and `g : V' ⟶ V` a
morphism.  If `𝒪_{V'}` is `g`-perfect, then `𝒪_{W'}` is `(e' ≫ g ≫ e⁻¹)`-perfect. -/
theorem isRelativelyPerfect_structureDerived_conj {V V' W W' : BigFppfOver B S hS} (e : W ≅ V)
    (e' : W' ≅ V')
    {g : V' ⟶ V} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V')]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]
    (h : IsRelativelyPerfect (representedSpaceMap B S hS g) (structureDerived _)) :
    IsRelativelyPerfect (representedSpaceMap B S hS (e'.hom ≫ g ≫ e.inv))
      (structureDerived _) := by
  have w : representedSpaceMap B S hS (e'.hom ≫ g ≫ e.inv) ≫ representedSpaceMap B S hS e.hom =
      representedSpaceMap B S hS e'.hom ≫ representedSpaceMap B S hS g := by
    refine ObjectProperty.hom_ext _ ?_
    simp only [ObjectProperty.FullSubcategory.comp_hom, schemeSpaceMap_hom, ← Functor.map_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hqc (U : BigFppfOver B S hS) [hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)] :
      IsQuasiCompactSpace B S hS (yonedaSpace B S hS U).1 :=
    isQuasiCompactSpace_yoneda_of_isAffine B S hS U hU
  have hqs (U : BigFppfOver B S hS) [hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)] :
      IsQuasiSeparatedSpace (yonedaSpace B S hS U) :=
    isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS B.contains_terminal U hU
  exact isRelativelyPerfect_structureDerived_of_etale_square (hqc V) (hqs V)
    (hqc V')
    (hqs V') h (isEtale_of_isIso B S hS (yoneda.map e.hom))
      (isEtale_of_isIso B S hS (yoneda.map e'.hom)) w

/-- For a morphism `g : V' ⟶ V` of affine schemes, `𝒪_{V'}` is `g`-perfect if and only if the ring
map `Γ(V, 𝒪_V) ⟶ Γ(V', 𝒪_{V'})` has finite Tor dimension (Stacks 0652). -/
theorem isRelativelyPerfect_structureDerived_iff_hasFiniteTorDimensionRingHom
    {V V' : BigFppfOver B S hS}
    (g : V' ⟶ V) [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V')] :
    IsRelativelyPerfect (representedSpaceMap B S hS g) (structureDerived _) ↔
      HasFiniteTorDimensionRingHom (representedAffineRingCatHom B S hS g).hom := by
  let e := AlgebraicGeometry.BigFppfOver.specGlobalSectionsIso V
  let e' := AlgebraicGeometry.BigFppfOver.specGlobalSectionsIso V'
  have hconj : IsRelativelyPerfect (representedSpaceMap B S hS g) (structureDerived _) ↔
      IsRelativelyPerfect (representedSpaceMap B S hS (e'.hom ≫ g ≫ e.inv))
        (structureDerived _) := by
    refine ⟨isRelativelyPerfect_structureDerived_conj e e', fun h ↦ ?_⟩
    have := isRelativelyPerfect_structureDerived_conj e.symm e'.symm h
    simpa using this
  rw [hconj, isRelativelyPerfect_structureDerived_iff_hasFiniteTorDimension,
    BigFppfOver.toScheme_map_specGlobalSectionsIso_conj]
  exact hasFiniteTorDimension_unit_specMap_iff _

/-- Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces.  If `f` has
finite tor-dimension in the sense of [GL26, Remark 4.2 (4)], with one interval for all
quasi-coherent modules, then it has finite Tor dimension on every square of affine étale charts,
AxiomMath's `AlgebraicGeometry.Space.HasFiniteTorDimension`. -/
theorem HasGlobalFiniteTorDimension.hasFiniteTorDimension
    {f : Y ⟶ X} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (h : HasGlobalFiniteTorDimension f) :
    AlgebraicGeometry.Space.HasFiniteTorDimension f where
  hasFiniteTorDimensionRingHom _ _ _ _ _ _ g₀ hb hc w :=
    (isRelativelyPerfect_structureDerived_iff_hasFiniteTorDimensionRingHom g₀).1
      (isRelativelyPerfect_structureDerived_of_etale_square hXqc hXqs hYqc hYqs
        ((isRelativelyPerfect_structureDerived_iff f).2 h) hb hc w)

/-- For a morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces, finite
tor-dimension in the sense of [GL26, Remark 4.2 (4)], with one interval for all quasi-coherent
modules, is the same as finite Tor dimension on every square of affine étale charts, AxiomMath's
`AlgebraicGeometry.Space.HasFiniteTorDimension`. -/
theorem hasGlobalFiniteTorDimension_iff_hasFiniteTorDimension
    {f : Y ⟶ X} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) :
    HasGlobalFiniteTorDimension f ↔ AlgebraicGeometry.Space.HasFiniteTorDimension f := by
  refine ⟨fun h ↦ h.hasFiniteTorDimension hXqc hXqs hYqc hYqs, fun h ↦ ?_⟩
  obtain ⟨V, V', b, c, g, hV, hV', hb, -, hc, hcs, w⟩ :=
    exists_affine_etale_surjective_square f hXqc hXqs hYqc
  obtain ⟨g₀, rfl⟩ : ∃ g₀, representedSpaceMap B S hS g₀ = g :=
    ⟨yoneda.preimage g.hom, ObjectProperty.hom_ext _ (yoneda.map_preimage g.hom)⟩
  refine (isRelativelyPerfect_structureDerived_iff f).1 (isRelativelyPerfect_of_pull f b c _ w
    (isFlat_of_isEtale B S hS hb) (isFlat_of_isEtale B S hS hc) hcs
    (qcohDerived_singleFunctor_structureModule (X := Y.1) (hX := Y.2)) ?_)
  exact isRelativelyPerfect_of_iso (smallEtaleDerivedPullbackUnitIso B S hS c).symm
    ((isRelativelyPerfect_structureDerived_iff_hasFiniteTorDimensionRingHom g₀).2
      (h.hasFiniteTorDimensionRingHom V V' b c g₀ hb hc w.symm))

end DCAG.RelativelyPerfect
