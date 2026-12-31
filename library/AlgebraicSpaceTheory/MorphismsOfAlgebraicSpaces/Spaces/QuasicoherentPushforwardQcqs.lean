/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentPushforwardQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.EtaleRelationChart
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedRelationSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.StagesReindex
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePushforwardPresentationExactSequence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardAffineGeometry
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardRelation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.NoetherianSystem
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# The direct image along a quasi-compact quasi-separated morphism

The direct image along a quasi-compact and quasi-separated morphism of algebraic spaces preserves
quasi-coherence (Stacks 03M9).

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-compact algebraic space `X` has a surjective étale chart `U` that is affine, and `U ×_X
U` is an étale chart `R` of `X`. -/
theorem exists_chart_relation_of_isQuasiCompactSpace {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiCompactSpace B S hS X.1) :
    ∃ (U R : SmallEtale B S hS X.1) (t s : R ⟶ U),
      IsAffine (chartScheme U) ∧ IsSurjective B S hS U.1.hom ∧
      IsPullback (yoneda.map ((SmallEtale.toOver B S hS X.1).map t))
        (yoneda.map ((SmallEtale.toOver B S hS X.1).map s)) U.1.hom U.1.hom ∧
      IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
        ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
        ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)) := by
  obtain ⟨W, p, hW, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  have hp := (isEtale_iff_presheaf_of_yoneda B S hS p).1 het
  obtain ⟨T, t, s, hpb, ht, -⟩ := exists_etale_kernelPair B S hS p hp
  let U : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk p, hp⟩
  let R : SmallEtale B S hS X.1 :=
    ⟨CostructuredArrow.mk (yoneda.map t ≫ p), etale_comp_of_scheme B S hS t p ht hp⟩
  let tR : R ⟶ U := ObjectProperty.homMk (CostructuredArrow.homMk t rfl)
  let sR : R ⟶ U := ObjectProperty.homMk (CostructuredArrow.homMk s hpb.w.symm)
  have hpb' : IsPullback (yoneda.map ((SmallEtale.toOver B S hS X.1).map tR))
      (yoneda.map ((SmallEtale.toOver B S hS X.1).map sR)) U.1.hom U.1.hom := hpb
  refine ⟨U, R, tR, sR, hW, isSurjective_of_presheafSurjective B S hS p hsurj, hpb', ?_⟩
  refine IsPullback.of_map_of_faithful (SpacesEtale.toSpaces B S hS X ⋙ ObjectProperty.ι _) ?_
  have hfrom : (SpacesEtale.toSpaces B S hS X ⋙ ObjectProperty.ι _).map
        ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U)) =
      U.1.hom :=
    congrArg (fun k ↦ k.hom)
      (SpacesEtale.toSpaces_map_from_idObj B S hS ((comparisonFunctor B S hS X).obj U))
  rwa [hfrom]

/-- Let `U` be an affine étale chart of `X` and `X ⟶ V` a morphism to an affine scheme. The direct
image along `U ⟶ V` preserves quasi-coherence. -/
theorem isQuasicoherentOnSite_modulePushforward_chartToSpace_comp {X : AlgebraicSpaces B S hS}
    (U : SmallEtale B S hS X.1) (hU : IsAffine (chartScheme U)) {V : BigFppfOver B S hS}
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (g : X ⟶ ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)
    (M : Modules.{u, u} B S hS (chartSpace B S hS X U).1 (chartSpace B S hS X U).2)
    (hM : M.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS (chartToSpace B S hS X U ≫ g)).obj M).IsQuasicoherentOnSite := by
  let g' : (SmallEtale.toOver B S hS X.1).obj U ⟶ V :=
    yoneda.preimage (chartToSpace B S hS X U ≫ g).hom
  have key : chartToSpace B S hS X U ≫ g = representedSpaceMap B S hS g' :=
    ObjectProperty.hom_ext _ (yoneda.map_preimage _).symm
  rw [key]
  have := hU
  have := hV
  exact @isQuasicoherentOnSite_modulePushforward_representedSpaceMap B S hS _ _ g'
    (inferInstance : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map g'))
    M hM

/-- The restriction of a quasi-coherent module to an étale chart is quasi-coherent. -/
private theorem isQuasicoherentOnSite_chart_pullback {X : AlgebraicSpaces B S hS}
    (U : SmallEtale B S hS X.1) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) :
    ((etaleModulePullback.{u, u} B S hS _ ((comparisonFunctor B S hS X).obj U).2).obj
      F).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_etaleModulePullback B S hS _ ((comparisonFunctor B S hS X).obj U).2 F hF

/-- Let `g : X ⟶ V` be a morphism from a quasi-compact algebraic space to an affine scheme. The
direct image of a quasi-coherent module embeds into a quasi-coherent module. -/
theorem exists_mono_isQuasicoherentOnSite_of_isQuasiCompactSpace {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiCompactSpace B S hS X.1) {V : BigFppfOver B S hS}
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (g : X ⟶ ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    ∃ (N : Modules.{u, u} B S hS (yoneda.obj V) (isAlgebraicSpace_yoneda B S hS V))
      (_ : N.IsQuasicoherentOnSite) (m : (modulePushforward B S hS g).obj F ⟶ N), Mono m := by
  obtain ⟨U, R, t, s, hU, hsurj, -, hR⟩ :=
    exists_chart_relation_of_isQuasiCompactSpace B S hS hX
  refine ⟨_, isQuasicoherentOnSite_modulePushforward_chartToSpace_comp B S hS U hU hV g _
    (isQuasicoherentOnSite_chart_pullback B S hS U F hF), _,
    (exact_moduleChartDirectImage B S hS g hsurj hR F).2⟩

/-- Let `g : X ⟶ V` be a quasi-separated morphism from a quasi-compact algebraic space to an affine
scheme. The direct image of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherentOnSite_modulePushforward_of_affine_target {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiCompactSpace B S hS X.1) {V : BigFppfOver B S hS}
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (g : X ⟶ ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)
    (hg : IsQuasiSeparated B S hS g.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS g).obj F).IsQuasicoherentOnSite := by
  obtain ⟨U, R, t, s, hU, hsurj, hpb, hR⟩ :=
    exists_chart_relation_of_isQuasiCompactSpace B S hS hX
  have := hpb.hasPullback
  have hRqc : IsQuasiCompactSpace B S hS (chartSpace B S hS X R).1 := by
    have := hU
    have := hV
    exact (isQuasiCompactSpace_selfPullback B S hS U.1.hom g.hom
      (isAlgebraicSpace_yoneda B S hS _) (isAlgebraicSpace_yoneda B S hS V)
      (isQuasiCompact_yoneda_of_compact B S hS _
        (by
          have : IsAffine ((BigFppfOver.toScheme B S hS).obj U.obj.left) := hU
          infer_instance))
      hg (isQuasiCompact_yoneda_of_isAffine B S hS _ hU hV)).of_iso B S hS hpb.isoPullback.symm
  have hex := exact_moduleChartDirectImage B S hS g hsurj hR F
  have := hex.2
  obtain ⟨N, hN, m, hm⟩ := exists_mono_isQuasicoherentOnSite_of_isQuasiCompactSpace B S hS
    hRqc hV (chartToSpace B S hS X R ≫ g)
    _ (isQuasicoherentOnSite_chart_pullback B S hS R F hF)
  have hA := isQuasicoherentOnSite_modulePushforward_chartToSpace_comp B S hS U hU hV g _
    (isQuasicoherentOnSite_chart_pullback B S hS U F hF)
  have e := (hex.1.fIsKernel.conePointUniqueUpToIso (kernelIsKernel _)).trans
    (kernelCompMono _ m).symm
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso e.symm
    (@isQuasicoherentOnSite_kernel_of_quasicoherent B S hS _ _ _ _ _ hA hN)

variable {X Y : AlgebraicSpaces B S hS}

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces. The direct
image of a quasi-coherent module is quasi-coherent. -/
@[stacks 03M9]
theorem isQuasicoherentOnSite_modulePushforward_of_qcqs (f : X ⟶ Y)
    (quasiCompact : IsQuasiCompact B S hS f.hom)
    (quasiSeparated : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (F_qcoh : F.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite := by
  have := F_qcoh
  exact pushforward_isQuasicoherentOnSite_of_forall_affine_chart B S hS f quasiCompact
    quasiSeparated F
    fun V hV _ hqs hqcs ↦
      isQuasicoherentOnSite_modulePushforward_of_affine_target B S hS hqcs hV
        (chartBaseChangeProjection B S hS f V) hqs _
        (isQuasicoherentOnSite_etaleModulePullback B S hS _
          (isEtale_chartBaseChangeInclusion B S hS f V) F F_qcoh)

end AlgebraicGeometry.Space

end
