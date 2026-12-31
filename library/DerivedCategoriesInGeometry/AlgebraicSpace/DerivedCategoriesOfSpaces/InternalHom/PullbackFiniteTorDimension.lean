/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.CoheratorIndependence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.HasFiniteTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.AffineCharts
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Pullback
import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartwiseBaseChangeSheafHomPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartwiseBaseChangeSheafHomPseudoCoherent

/-!
# Derived pullback and internal Hom out of a pseudo-coherent object

Let `f : Y ⟶ X` be a morphism of finite Tor dimension of quasi-compact quasi-separated algebraic
spaces, `E` pseudo-coherent on `X` and `G ∈ D^+_{qc}(X)`.  The canonical morphism
`Lf^*𝐑ℋom(E, G) ⟶ 𝐑ℋom(Lf^*E, Lf^*G)` is an isomorphism ([GL26, Lemma 2.16 (2)]).

## Main results

* `exists_affine_etale_square_of_hasFiniteTorDimension`: étale presentations of `X` and `Y` from
  affine schemes with a morphism between them over `f`, of finite Tor dimension.
* `isIso_pull_map_sheafHomPullbackMap_of_affine_square`: the case of a morphism of affine schemes
  over `f`.
* `isIso_sheafHomPullbackMap_of_hasFiniteTorDimension`: the canonical map `ρ_f : Lf^*R𝓗om(E, G) ⟶
  R𝓗om(Lf^*E, Lf^*G)` on `D(𝒪_Y)` is an isomorphism.
* `isIso_qcHomPullbackMap_of_isPseudoCoherent` (any coherators) and
  `isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent` (the coherators that exist for
  quasi-compact quasi-separated spaces): the statement for the internal Hom of `D_{qc}`.

## Implementation notes

`R𝓗om(E, G)` has quasi-coherent cohomology ([Stacks, Tag 0A8A]), so the statement for `D_{qc}`
follows once `ρ_f` is an isomorphism. The affine case ([GW23, Proposition 22.70]) is AxiomMath's
`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom_of_isPseudoCoherent` ([Stacks, Tag
0E4R]).

"`f` of finite Tor dimension" is AxiomMath's `AlgebraicGeometry.Space.HasFiniteTorDimension f`:
for every square of affine étale charts over `f`, the ring map has finite Tor dimension (the
étale-local form of Stacks 08CG and 06B2).

## References

* [GL26], Lemmas 2.14, 2.15 and 2.16.
* [GW23], Proposition 22.70.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04LX, 06B2, 08CG, 08F4, 08JB, 08JF,
  0A8A, 0CR4, 0E4Q, 0E4R.

## Tags

derived pullback, internal hom, pseudo-coherent, finite Tor dimension, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

section Rho

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel
attribute [local instance 3000] Abelian.toPreadditive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `f : Y ⟶ X` be a morphism of finite Tor dimension from a quasi-compact algebraic space to a
quasi-compact quasi-separated one.  There are affine schemes `U` and `V`, an étale morphism
`p : U ⟶ X`, an étale surjective morphism `q : V ⟶ Y` and `g : V ⟶ U` with `p ∘ g = f ∘ q` whose
ring map has finite Tor dimension. -/
theorem exists_affine_etale_square_of_hasFiniteTorDimension
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : HasFiniteTorDimension f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    ∃ (U V : BigFppfOver B S hS) (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
      (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) (p : yonedaSpace B S hS U ⟶ X)
      (q : yonedaSpace B S hS V ⟶ Y) (g : V ⟶ U), IsEtale B S hS p.hom ∧ IsEtale B S hS q.hom ∧
        IsSurjective B S hS q.hom ∧ representedSpaceMap B S hS g ≫ p = q ≫ f ∧
          HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g).hom := by
  obtain ⟨U, V, p, q, g, hU, hV, hp, -, hq, hqs, hcomm⟩ :=
    DCAG.RelativelyPerfect.exists_affine_etale_surjective_square f hXqc hXqs hYqc
  have hg : representedSpaceMap B S hS (Yoneda.fullyFaithful.preimage g.hom) = g :=
    ObjectProperty.hom_ext _ (Yoneda.fullyFaithful.map_preimage g.hom)
  exact ⟨U, V, hU, hV, p, q, Yoneda.fullyFaithful.preimage g.hom, hp, hq, hqs,
    (congrArg (· ≫ p) hg).trans hcomm.symm, hf.hasFiniteTorDimensionRingHom U V p q _ hp hq
      ((congrArg (· ≫ p) hg).trans hcomm.symm)⟩

/-- Let `q` be étale.  If the map `ρ` of the composite `q ≫ f` is an isomorphism at `(E, G)`, then
`Lq^*` inverts the map `Lf^*R𝓗om(E, G) ⟶ R𝓗om(Lf^*E, Lf^*G)`. -/
private lemma isIso_pull_map_sheafHomPullbackMap_of_comp {X Y V : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (q : V ⟶ Y) (hq : IsEtale B S hS q.hom)
    (E G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hqf : IsIso (smallEtaleDerivedPullbackSheafHomMap (q ≫ f) E G)) :
    IsIso ((smallEtaleDerivedModulePullback B S hS q).map
      (smallEtaleDerivedPullbackSheafHomMap f E G)) := by
  rw [isIso_smallEtaleDerivedPullbackSheafHomMap_comp_iff] at hqf
  have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale _ hq
    ((smallEtaleDerivedModulePullback B S hS f).obj E)
    ((smallEtaleDerivedModulePullback B S hS f).obj G)
  exact IsIso.of_isIso_comp_right
    ((smallEtaleDerivedModulePullback B S hS q).map (smallEtaleDerivedPullbackSheafHomMap f E G))
    (smallEtaleDerivedPullbackSheafHomMap q ((smallEtaleDerivedModulePullback B S hS f).obj E)
      ((smallEtaleDerivedModulePullback B S hS f).obj G))

/-- For `q` flat and surjective, an object with quasi-coherent cohomology is bounded below if its
pullback along `q` is. -/
private lemma isBoundedBelow_of_isBoundedBelow_pull {V Y : AlgebraicSpaces B S hS} (q : V ⟶ Y)
    (hq : IsFlat B S hS q.hom) (hqs : IsSurjective B S hS q.hom)
    {K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    (hK : QcohDerived B S hS Y K)
    (hqK : DerivedCategoryB.IsBoundedBelow ((smallEtaleDerivedModulePullback B S hS q).obj K)) :
    DerivedCategoryB.IsBoundedBelow K := by
  obtain ⟨a, ha⟩ := hqK
  exact ⟨a, fun i hi ↦
    DCAG.AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
      q hq hqs _ i (hK i) (ha i hi)⟩

/-- Let `g : V ⟶ U` be a morphism of affine schemes of finite Tor dimension over `f : Y ⟶ X`, along
étale morphisms `p : U ⟶ X` and `q : V ⟶ Y`.  Then `Lq^*` inverts the map
`Lf^*R𝓗om(E, G) ⟶ R𝓗om(Lf^*E, Lf^*G)` for `E` pseudo-coherent and `G ∈ D^+_{qc}(X)`. -/
theorem isIso_pull_map_sheafHomPullbackMap_of_affine_square {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) {U V : BigFppfOver B S hS} (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) (p : yonedaSpace B S hS U ⟶ X)
    (q : yonedaSpace B S hS V ⟶ Y) (g : V ⟶ U) (hp : IsEtale B S hS p.hom)
    (hq : IsEtale B S hS q.hom) (hcomm : representedSpaceMap B S hS g ≫ p = q ≫ f)
    (hR : HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g).hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hG : DerivedCategoryB.derivedCategoryBPlus
          (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
          (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) G) :
    IsIso ((smallEtaleDerivedModulePullback B S hS q).map
      (smallEtaleDerivedPullbackSheafHomMap f E G)) := by
  let g' : yonedaSpace B S hS V ⟶ yonedaSpace B S hS U := representedSpaceMap B S hS g
  have hg : IsAffineHom B S hS g'.hom :=
    isAffineHom_of_isAffineSpace B S hS _ (isAffineSpace_yoneda B S hS _ hV)
      (isAffineSpace_yoneda B S hS _ hU)
  have hpE := isPseudoCoherent_smallEtaleDerivedModulePullback p E hE
  have hpGqc := AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S
    hS p G hG.2
  have hpGb := isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale p hp G hG.1
  have hgG := isBoundedBelow_smallEtaleDerivedModulePullback_representedSpaceMap B S hS g hR
    _ hpGqc hpGb
  have hfin := hasFiniteTorDimension_smallEtaleModelDerivedEquivalence_functor_obj B S hS
    ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ _
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (smallEtaleModelRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U))) _
    (hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap B S hS g hR)
  -- `ρ_p`, `ρ_q` and `ρ_g` are invertible, hence so is `Lq^*ρ_f`
  have hqf : IsIso (smallEtaleDerivedPullbackSheafHomMap (q ≫ f) E G) := by
    rw [← isIso_smallEtaleDerivedPullbackSheafHomMap_congr hcomm,
      isIso_smallEtaleDerivedPullbackSheafHomMap_comp_iff]
    have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale _ hp E G
    have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom_of_isPseudoCoherent
      g' hg _ _ hpE ⟨hpGb, hpGqc⟩ hgG hfin
    infer_instance
  exact isIso_pull_map_sheafHomPullbackMap_of_comp f q hq E G hqf

/-- **The canonical map of derived internal Homs under pullback is invertible out of a
pseudo-coherent object, for `f` of finite Tor dimension** (Lemma 2.16 (2),
`lem:gortz_wedhorn_internal_hom2`, for the internal Hom of `D(𝒪_X)`): for `f : Y ⟶ X` a morphism of
finite Tor dimension of quasi-compact quasi-separated
algebraic spaces, `E ∈ D(𝒪_X)` pseudo-coherent and `G ∈ D^+_{qc}(X)`,
`Lf^*R𝓗om(E, G) ⟶ R𝓗om(Lf^*E, Lf^*G)` is an isomorphism. -/
theorem isIso_sheafHomPullbackMap_of_hasFiniteTorDimension
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : HasFiniteTorDimension f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hG : DerivedCategoryB.derivedCategoryBPlus
          (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
          (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) G) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap f E G) := by
  obtain ⟨U, V, hU, hV, p, q, g, hp, hq, hqs, hcomm, hR⟩ :=
    exists_affine_etale_square_of_hasFiniteTorDimension f hf hXqc hXqs hYqc
  let g' : yonedaSpace B S hS V ⟶ yonedaSpace B S hS U := representedSpaceMap B S hS g
  have hpGqc := AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S
    hS p G hG.2
  have hpGb := isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale p hp G hG.1
  have hgG := isBoundedBelow_smallEtaleDerivedModulePullback_representedSpaceMap B S hS g hR
    _ hpGqc hpGb
  have hqρ := isIso_pull_map_sheafHomPullbackMap_of_affine_square f hU hV p q g hp hq hcomm hR
    E hE G hG
  have hqfl : IsFlat B S hS q.hom := isFlat_of_isEtale B S hS hq
  have hfGqc := AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S
    hS f G hG.2
  have hfG := isBoundedBelow_of_isBoundedBelow_pull q hqfl hqs hfGqc
    (DerivedCategoryB.isBoundedBelow_of_iso
      ((smallEtaleDerivedPullbackSquareIso B S hS f p g' q hcomm.symm).app G) hgG)
  -- both sides of `ρ_f` lie in `D_qc(Y)`, where `Lq^*` is conservative
  exact DCAG.AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective q hqfl hqs _
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f _
      (sheafHomObj_mem_Dqc_of_isPseudoCoherent hE hG))
    (sheafHomObj_mem_Dqc_of_isPseudoCoherent
      (isPseudoCoherent_smallEtaleDerivedModulePullback f E hE) ⟨hfG, hfGqc⟩) hqρ

end Rho

section QcHom

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.16 (2)** (`lem:gortz_wedhorn_internal_hom2`), for any coherators: for `f : Y ⟶ X` a
morphism of finite Tor dimension of quasi-compact quasi-separated algebraic spaces, coherators
`adjX`, `adjY`, `E` pseudo-coherent and `G ∈ D^+_{qc}(X)`, the canonical morphism
`Lf^*𝐑ℋom(E, G) ⟶ 𝐑ℋom(Lf^*E, Lf^*G)` is an isomorphism.  Finite Tor dimension is AxiomMath's
étale-local notion; by `hasGlobalFiniteTorDimension_iff_hasFiniteTorDimension` it agrees with the
global one of [GL26, Remark 4.2 (4)].

The source statement is quoted at
`isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent`. -/
@[paper GL26 "lem:gortz_wedhorn_internal_hom" "(2), for any coherators"]
theorem isIso_qcHomPullbackMap_of_isPseudoCoherent
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : HasFiniteTorDimension f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (E G : (Dqc X).FullSubcategory) (hE : IsPseudoCoherent X E.obj)
    (hG : DplusQc X G.obj) :
    IsIso (qcHomPullbackMap f adjX adjY E G) :=
  isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso f adjX adjY E G hE hG
    (isIso_sheafHomPullbackMap_of_hasFiniteTorDimension f hf hXqc hXqs hYqc E.obj hE G.obj hG)

/-- **Lemma 2.16 (2)** (`lem:gortz_wedhorn_internal_hom2`): for `f : Y ⟶ X` a morphism of
quasi-compact quasi-separated algebraic spaces of finite Tor dimension, `E` pseudo-coherent on `X`
and `G ∈ D^+_{qc}(X)`, the canonical morphism `Lf^*𝐑ℋom(E, G) ⟶ 𝐑ℋom(Lf^*E, Lf^*G)` is an
isomorphism; the coherators are those that exist for quasi-compact quasi-separated spaces
(`coheratorAdj`).  Finite Tor dimension is AxiomMath's étale-local notion; by
`hasGlobalFiniteTorDimension_iff_hasFiniteTorDimension` it agrees with the global one of [GL26,
Remark 4.2 (4)].

Source statement: Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. The canonical morphism \begin{displaymath} \mathbf{L}f^\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,G) \to \operatorname{\mathbf{R}\mathcal{H}\!
\mathit{om}}(\mathbf{L}f^\ast E, \mathbf{L}f^\ast G) \end{displaymath} is an isomorphism if any of
the following hold: […] (2) $E$ is pseudocoherent on $X$, $G \in D_{\operatorname{qc}}^+ (X)$, and
$f$ is of finite tor-dimension. -/
@[paper GL26 "lem:gortz_wedhorn_internal_hom" "(2)"]
theorem isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : HasFiniteTorDimension f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (E G : (Dqc X).FullSubcategory) (hE : IsPseudoCoherent X E.obj)
    (hG : DplusQc X G.obj) :
    IsIso (qcHomPullbackMap f (coheratorAdj X hXqc hXqs)
      (coheratorAdj Y hYqc hYqs) E G) :=
  isIso_qcHomPullbackMap_of_isPseudoCoherent f hf hXqc hXqs hYqc _ _ E G hE hG

end QcHom

end DCAG.AlgebraicSpace
