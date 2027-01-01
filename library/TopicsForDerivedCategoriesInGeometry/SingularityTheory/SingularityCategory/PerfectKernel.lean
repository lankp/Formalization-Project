/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.Defs
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPointIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleDerivedPerfect
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.Duality.Gorenstein
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Fibres
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FlatFiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.ProperFiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.AdjointPair
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.BaseChange

/-!
# Perfect kernels on fibre products of smooth or Gorenstein morphisms

Let `f_i : Y_i ⟶ S'` be proper morphisms to a Noetherian algebraic space.  If the `f_i` are smooth,
then a bounded coherent kernel on `Y₁ ×_{S'} Y₂` that is relatively perfect over `Y₁` is perfect.
If the `f_i` are Gorenstein, then a perfect kernel `Q` is relatively perfect over each `Y_i`, and
the kernel `Q_R = 𝐑𝓗om(Q, p₂^!𝒪_{Y₂})` of the right adjoint of `Φ_Q` is perfect.

## Main results

* `DCAG.SingularityCategory.perf_of_isSmoothHom`: for smooth proper morphisms a kernel that is
  relatively perfect over `Y₁` is perfect (Example 7.1).
* `DCAG.SingularityCategory.isRelPerfOver_of_perf`,
  `DCAG.SingularityCategory.perf_properRightAdjointKernel`: for proper Gorenstein morphisms a
  perfect kernel is relatively perfect over both factors, and the kernel of its right adjoint is
  perfect (Example 7.2).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Examples 7.1 and 7.2.
* [GL26, Lemma 2.11, Corollaries 1.4 and 6.18, Proposition 9.3].
* [GL26b, Lemmas 4.3, 5.6 and 5.9].
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08JJ and 0FPY.

## Tags

perfect complex, smooth morphism, Gorenstein morphism, integral transform, relatively perfect
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.Openness DCAG.RelativelyPerfect
open DCAG.AlgebraicSpace.Elliptic (IsGorensteinHom)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A Gorenstein morphism of algebraic spaces is flat, by definition ([Stacks, Tag 0E14]).
AxiomMath: `AlgebraicGeometry.Space.isFlat_of_isGorenstein`. -/
theorem isFlatHom_of_isGorensteinHom {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hg : IsGorensteinHom f) : IsFlatHom f :=
  isFlat_of_isGorenstein B S hS f.hom hg

/-- A proper morphism to a Noetherian algebraic space is of finite presentation. -/
theorem isFinitePresentation_of_isProperHom {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) : IsFinitePresentation B S hS f.hom :=
  isFinitePresentation_of_isFiniteType B S hS Y.2 X.2 f.hom hX.2.2 hf.2.1
    (IntegralTransform.isQuasiSeparated_of_isProper hf)

/-- A Gorenstein proper morphism to a Noetherian algebraic space stays Gorenstein after base change
([Stacks, Tag 0E19]). -/
theorem isGorensteinHom_snd {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hg : IsGorensteinHom f) :
    IsGorensteinHom (pullback.snd f t) :=
  isGorenstein_of_isPullback B S hS f t
    (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f t))
    (isFinitePresentation_of_isProperHom f hX hf).1 hg

/-- Let `g : Y ⟶ X` be proper and Gorenstein with `X` Noetherian.  Then `g^!𝒪_X` is perfect: it is
invertible ([GL26b, Lemma 4.3]), hence perfect ([Stacks, Tag 0FPY]).  Here `g^!` is the right
adjoint `g^×` of `Rg_*` ([GL26, Lemma 2.22]). -/
theorem perf_upperTimes_structureQcObj {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hg : IsProperHom g) (hgor : IsGorensteinHom g)
    (hq : Duality.IsQcqsHom g) :
    Perf Y ((Duality.upperTimes g hq).obj (IntegralTransform.structureQcObj X)).obj := by
  let c := Duality.Compactification.ofIsProper g hg
  have h := (Duality.isGorenstein_iff_isInvertible_upperShriek_structureQcObj hX hg
    (isFlatHom_of_isGorensteinHom g hgor) c).1 hgor
  exact (Perf Y).prop_of_iso
    ((Dqc Y).ι.mapIso ((Duality.upperTimesIsoUpperShriek hq hg c hX.1).app _)).symm
    (isPerfect_of_isInvertible Y _ h)

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)

include hS' hf₁ hf₂ in
/-- Let `f_i : Y_i ⟶ S'` be smooth and proper with `S'` Noetherian, and let
`E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` be relatively perfect over `Y₁`.  Then the base change of `E` to the
spectrum of a field representing a point of `S'` is perfect: the fibre is smooth over the field,
hence regular. -/
private theorem perf_baseChangeKernel_representative_of_isSmoothHom (hs₁ : IsSmoothHom f₁)
    (hs₂ : IsSmoothHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h₁ : IsRelPerfOverFst f₁ f₂ E) (x : AlgebraicSpace.Representative S') :
    Perf _ (IntegralTransform.baseChangeKernel f₁ f₂ x.hom E) := by
  have hT := isNoetherianSpace_space x
  let q := pullback.snd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
  have hq : IsSmoothHom (q ≫ pullback.snd f₂ x.hom) :=
    isSmooth_comp B S hS (pullback (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)).2
      (pullback f₂ x.hom).2 x.space.2 _ _
      (AlgebraicSpace.isSmoothHom_pullback_snd _ _ (AlgebraicSpace.isSmoothHom_pullback_snd f₁ x.hom
        hs₁))
      (AlgebraicSpace.isSmoothHom_pullback_snd f₂ x.hom hs₂)
  have hF := isNoetherianSpace_of_isProperHom q (isNoetherianSpace_of_isProperHom
    (pullback.snd f₂ x.hom) hT (isProperHom_snd hf₂)) (isProperHom_snd (isProperHom_snd hf₁))
  exact Perfectness.dbCoh_le_perf_of_isRegularSpace hF.1
    (AlgebraicSpace.isRegularSpace_of_isSmoothHom _ hq) _
    (dbCoh_baseChangeKernel f₁ f₂ x.hom hS' hT
      (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x) hf₁ hf₂
      (isFlat_of_isSmooth B S hS f₂.hom hs₂) hE h₁)

/-- For `t : T ⟶ S'`, the pullback of a kernel `E` to `(Y₁ ×_{S'} Y₂) ×_{S'} T` is perfect if its
base change to `(Y₁ ×_{S'} T) ×_T (Y₂ ×_{S'} T)` is: the two algebraic spaces are isomorphic. -/
private theorem perf_pull_fst_of_perf_baseChangeKernel {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    {E : D B S hS (pullback f₁ f₂)} (h : Perf _ (IntegralTransform.baseChangeKernel f₁ f₂ t E)) :
    Perf _ ((pull (pullback.fst (pullback.snd f₁ f₂ ≫ f₂) t)).obj E) := by
  have sq := (isPullback_cubeMap_snd f₁ f₂ t).paste_vert (IsPullback.of_hasPullback f₂ t)
  have he : sq.isoPullback.inv ≫ cubeMap f₁ f₂ t = pullback.fst (pullback.snd f₁ f₂ ≫ f₂) t :=
    sq.isoPullback_inv_fst
  rw [← he]
  exact (Perf _).prop_of_iso
    ((DCAG.BaseChange.pullComp B S hS sq.isoPullback.inv (cubeMap f₁ f₂ t)).app E).symm
    (DCAG.Perfectness.perf_pull sq.isoPullback.inv h)

include hS' hf₁ hf₂ in
/-- **Example 7.1** (`ex:kernels_for_smooth`): let `f_i : Y_i ⟶ S'` be smooth and proper with `S'`
Noetherian, and let `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` be relatively perfect over `Y₁`.  Then `E` is
perfect.

Source statement: "Let $S$ be a Noetherian algebraic space, $f_i \colon Y_i \to S$ be smooth proper
morphisms of algebraic spaces, and let $E\in D^b_{\operatorname{coh}}(Y_1 \times_S Y_2)$ be
relatively perfect over each $Y_i$. Then $E$ is perfect."  Relative perfectness over `Y₂` is not
needed. -/
@[paper Lan26g "ex:kernels_for_smooth"]
theorem perf_of_isSmoothHom (hs₁ : IsSmoothHom f₁) (hs₂ : IsSmoothHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) (h₁ : IsRelPerfOverFst f₁ f₂ E) :
    Perf _ E := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hπ : IsProperHom (pullback.snd f₁ f₂ ≫ f₂) :=
    isProper_comp B S hS (pullback f₁ f₂).2 Y₂.2 S'.2 _ _ (isProperHom_snd hf₁) hf₂
  refine Perfectness.perf_of_forall_perf_pull_fibre hW (pullback.snd f₁ f₂ ≫ f₂)
    (isFinitePresentation_of_isProperHom _ hS' hπ) hE fun p ↦ ?_
  let x := Openness.residueRepresentative hS'.2.1 p
  exact ⟨x, Openness.residueRepresentative_represents hS'.2.1 p,
    perf_pull_fst_of_perf_baseChangeKernel f₁ f₂ x.hom
      (perf_baseChangeKernel_representative_of_isSmoothHom f₁ f₂ hS' hf₁ hf₂ hs₁ hs₂ hE h₁ x)⟩

include hS' hf₁ hf₂ in
/-- For `f_i : Y_i ⟶ S'` proper with `S'` Noetherian and `f₁` flat, a perfect complex `Q` on
`Y₁ ×_{S'} Y₂` is relatively perfect over `Y₂`: the projection `p₂` is quasi-perfect, so `Φ_Q`
preserves perfect complexes ([GL26, Corollary 1.4]). -/
theorem isRelPerfOverSnd_of_perf (hfl₁ : IsFlatHom f₁) {Q : D B S hS (pullback f₁ f₂)}
    (hQ : Perf _ Q) : IsRelPerfOverSnd f₁ f₂ Q := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hQ' := Perfectness.perf_le_dbCoh hW.1 _ hQ
  have hp := RelativelyPerfect.isQuasiPerfectHom_of_isProperHom hY₂ (isProperHom_snd hf₁)
    (RelativelyPerfect.hasGlobalFiniteTorDimension_of_isFlatHom _
      (BaseChange.isFlatHom_snd f₁ f₂ hfl₁))
  exact (isRelativelyPerfect_iff_transformOver_preserves f₁ f₂ hS' hf₁ hf₂ Q
    (BaseChange.dminusCoh_of_isPseudoCoherent hW hQ'.dqc hQ'.isPseudoCoherent)).2.2 fun A hA ↦ by
      rw [spanTransform_obj]
      exact hp.perf_push
        (RelativelyQuasiPerfect.perf_tensorObj (DCAG.Perfectness.perf_pull _ hA) hQ)

include hS' hf₁ hf₂ in
/-- **Example 7.2** (`ex:perfect_kernels`), relative perfectness: let `f_i : Y_i ⟶ S'` be proper and
Gorenstein with `S'` Noetherian, and let `Q` be a perfect complex on `Y₁ ×_{S'} Y₂`.  Then `Q` is
relatively perfect over each `Y_i`.

Source statement: "Let $S$ be a quasi-compact quasi-separated quasi-excellent algebraic space.
Consider proper Gorenstein morphisms $f_i \colon Y_i \to S$ of Noetherian algebraic spaces. […] For
any $Q\in \operatorname{Perf}(Y_1 \times_S Y_2)$, $Q$ is relatively perfect over each $Y_i$. […] Set
$Q_R:=\operatorname{\mathbf{R}\mathcal{H}\!\mathit{om}}(Q, p_2^! \mathcal{O}_{Y_2})$. […] Since
$\operatorname{\mathbf{R}\mathcal{H}\!\mathit{om}}(Q, \mathcal{O}_{Y_1\times_S Y_2})$ and $p_2^!
\mathcal{O}_{Y_2}$ are perfect, so is $Q_R$. Consequently, the first observation implies that $Q_R$
is relatively perfect over each $Y_i$."  A quasi-compact quasi-separated quasi-excellent space is
Noetherian; the statement implies the printed one. -/
@[paper Lan26g "ex:perfect_kernels" "(relatively perfect)"]
theorem isRelPerfOver_of_perf (hg₁ : IsGorensteinHom f₁) (hg₂ : IsGorensteinHom f₂)
    {Q : D B S hS (pullback f₁ f₂)} (hQ : Perf _ Q) :
    IsRelPerfOverFst f₁ f₂ Q ∧ IsRelPerfOverSnd f₁ f₂ Q := by
  refine ⟨?_, isRelPerfOverSnd_of_perf f₁ f₂ hS' hf₁ hf₂ (isFlatHom_of_isGorensteinHom f₁ hg₁) hQ⟩
  -- the roles of the two factors are exchanged
  have h := isRelPerfOverSnd_of_perf f₂ f₁ hS' hf₂ hf₁ (isFlatHom_of_isGorensteinHom f₂ hg₂)
    (DCAG.Perfectness.perf_pull (pullbackSymmetry f₂ f₁).hom hQ)
  exact RelativelyPerfect.isRelativelyPerfect_of_iso (pullInvPullIso (pullbackSymmetry f₂ f₁) Q)
    (isRelativelyPerfect_pull_of_isoSquare (pullback.snd f₂ f₁) (pullback.fst f₁ f₂)
      (pullbackSymmetry f₂ f₁).symm (Iso.refl _) (by simp) h)

/-- **Example 7.2** (`ex:perfect_kernels`), the kernel of the right adjoint: let `f_i : Y_i ⟶ S'` be
proper with `S'` Noetherian and `f₁` Gorenstein, and let `Q` be a perfect complex on `Y₁ ×_{S'} Y₂`.
Then `Q_R = 𝐑𝓗om(Q, p₂^!𝒪_{Y₂})` is perfect.  The source statement is quoted at
`isRelPerfOver_of_perf`; that theorem, applied to `Q` and to `Q_R`, shows that `Q` and `Q_R` are
relatively perfect over each `Y_i` when both `f_i` are Gorenstein. -/
@[paper Lan26g "ex:perfect_kernels" "(right adjoint)"]
theorem perf_properRightAdjointKernel (hg₁ : IsGorensteinHom f₁)
    {R : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ R) (Q : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hQ : Perf _ Q.obj) :
    Perf _ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ Q).obj := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  let Ω := (Duality.upperTimes (pullback.snd f₁ f₂)
    (isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂)).obj (IntegralTransform.structureQcObj Y₂)
  have hΩ : Perf _ Ω.obj := perf_upperTimes_structureQcObj _ hY₂ (isProperHom_snd hf₁)
    (isGorensteinHom_snd f₁ f₂ hS' hf₁ hg₁) _
  -- `R𝓗om(Q, p₂^!𝒪) ≅ p₂^!𝒪 ⊗^L Q^∨` is perfect, and lies in `D_qc`
  have h : Perf _ (sheafHomObj Q.obj Ω.obj) := (Perf _).prop_of_iso
    ((sheafHomIsoTensorDualRight Q.obj hQ).app Ω.obj).symm
    (RelativelyQuasiPerfect.perf_tensorObj hΩ (perf_dual hQ))
  exact (Perf _).prop_of_iso
    (qcHomObjIso adjZ Q Ω (qcohDerived_of_isPerfect_derivedCategoryB _ _ h)).symm h

end DCAG.SingularityCategory
