/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPointIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.SingleModule
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriekNatural
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Diagonal
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.KernelPreservation
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.LocusOpen
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.PerfectKernel

/-!
# The kernel of a graph

Let `f : Y ⟶ S'` be proper and flat and `g : W ⟶ Y` proper and Gorenstein, with `S'` Noetherian, and
let `Γ_g = (1_W, g) : W ⟶ W ×_{S'} Y` be the graph of `g`.  The integral transform with kernel
`R(Γ_g)_*𝒪_W` is `Rg_*`, and the one of the right adjoint is `g^! ≅ Lg^*(-) ⊗^L g^!𝒪_Y`.  Both
kernels are bounded coherent and relatively perfect over `W` and `Y`.  Hence the loci of points of
`|S'|` at which `Rg_*` induces a fully faithful functor, or an equivalence, on singularity
categories are open when `S'` is quasi-excellent.

## Main definitions

* `DCAG.SingularityCategory.graphKernel`: the kernel `R(Γ_g)_*𝒪_W`.

## Main results

* `DCAG.SingularityCategory.nonempty_transformOver_graphKernel_iso`,
  `DCAG.SingularityCategory.isRelPerfOver_graphKernel`,
  `DCAG.SingularityCategory.isRelPerfOver_properRightAdjointKernel_graphKernel`,
  `DCAG.SingularityCategory.isOpen_fullyFaithfulLocus_graphKernel`,
  `DCAG.SingularityCategory.isOpen_equivalenceLocus_graphKernel`: the transform of the structure
  sheaf of the graph of `g` is `Rg_*`; it and the kernel of its right adjoint are relatively perfect
  over both factors, and its loci are open if the base is quasi-excellent (Proposition 7.3).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Proposition 7.3.
* [GL26, Lemmas 2.22 and 2.24, Corollary 1.4, Proposition 9.3].
* [GL26b, Lemma 4.3].
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03KP and 08IN.

## Tags

graph, integral transform, Gorenstein morphism, upper shriek, singularity category
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.RelativelyPerfect
open DCAG.Duality DCAG.IntegralTransform
open DCAG.BaseChange (pullPseudofunctor)
open DCAG.AlgebraicSpace.Elliptic (IsGorensteinHom)
open AlgebraicSpace (IsQuasiExcellentSpace)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Section

variable {W Z Y : AlgebraicSpaces B S hS} (Γ : W ⟶ Z) (p : Z ⟶ W) (q : Z ⟶ Y) (hp : Γ ≫ p = 𝟙 W)

/-- `Rq_*R(Γ)_*(𝒪_W ⊗^L LΓ^*Lp^*(-)) ≅ R(Γ ≫ q)_*` for a section `Γ` of `p`, by the unit law and
pseudofunctoriality. -/
def pushTensorPullIso :
    pull p ⋙ (pull Γ ⋙ (tensor W).obj (structureObj W) ⋙ push Γ) ⋙ push q ≅ push (Γ ≫ q) :=
  (Functor.isoWhiskerRight (sectionPullIso Γ p hp)
      ((tensor W).obj (structureObj W) ⋙ push Γ ⋙ push q) :
    (pull p ⋙ pull Γ) ⋙ (tensor W).obj (structureObj W) ⋙ push Γ ⋙ push q ≅ _) ≪≫
    Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerRight (tensorLeftUnitor W) (push Γ ⋙ push q) ≪≫ Functor.leftUnitor _ ≪≫
    ((pullPseudofunctor B S hS).pushComp Γ q).symm

/-- **The transform with kernel `RΓ_*𝒪_W`** for a section `Γ : W ⟶ Z` of `p : Z ⟶ W`: the comparison
`Rq_*(Lp^*(-) ⊗^L RΓ_*𝒪_W) ⟶ R(Γ ≫ q)_*` on `D(𝒪_W)`, given by the projection formula. -/
def graphTrans : spanTransform p q ((push Γ).obj (structureObj W)) ⟶ push (Γ ≫ q) :=
  (Functor.isoWhiskerLeft (pull p) (Functor.isoWhiskerRight
      ((tensorBraiding Z).app ((push Γ).obj (structureObj W))).symm (push q))).hom ≫
    Functor.whiskerLeft (pull p)
      (Functor.whiskerRight (projNatRight Γ (structureObj W)) (push q)) ≫
    (pushTensorPullIso Γ p q hp).hom

/-- The comparison `graphTrans` is invertible at every `A ∈ D_qc(W)`, for `Γ` quasi-compact and
quasi-separated, by the projection formula ([Stacks, Tag 08IN]). -/
theorem isIso_graphTrans_app (hqc : IsQuasiCompact B S hS Γ.hom)
    (hqs : IsQuasiSeparated B S hS Γ.hom) {A : D B S hS W} (hA : Dqc W A) :
    IsIso ((graphTrans Γ p q hp).app A) := by
  have : IsIso (smallEtaleProjectionFormulaMap B S hS Γ (structureObj W) ((pull p).obj A)) :=
    isIso_smallEtaleProjectionFormulaMap B S hS _ hqc hqs _ (dqc_structureObj W) _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ A hA)
  have : IsIso ((Functor.whiskerLeft (pull p)
      (Functor.whiskerRight (projNatRight Γ (structureObj W)) (push q))).app A) :=
    inferInstanceAs (IsIso ((push q).map
      (smallEtaleProjectionFormulaMap B S hS Γ (structureObj W) ((pull p).obj A))))
  have h₁ : IsIso ((Functor.isoWhiskerLeft (pull p) (Functor.isoWhiskerRight
      ((tensorBraiding Z).app ((push Γ).obj (structureObj W))).symm (push q))).hom.app A) :=
    inferInstance
  have h₃ : IsIso ((pushTensorPullIso Γ p q hp).hom.app A) := inferInstance
  exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' this h₃)

end Section

variable {S' Y W : AlgebraicSpaces B S hS} (f : Y ⟶ S') (g : W ⟶ Y)

/-- The graph `Γ_g = (1_W, g) : W ⟶ W ×_{S'} Y` of a morphism `g : W ⟶ Y` over `S'`. -/
def graphHom : W ⟶ pullback (g ≫ f) f :=
  pullback.lift (𝟙 W) g (Category.id_comp _)

/-- The graph `W ⟶ W ×_{S'} Y` of a morphism `g : W ⟶ Y` over `S'`, followed by the first
projection, is the identity of `W`. -/
@[reassoc (attr := simp)]
lemma graphHom_fst : graphHom f g ≫ pullback.fst (g ≫ f) f = 𝟙 W :=
  pullback.lift_fst _ _ _

/-- The graph `W ⟶ W ×_{S'} Y` of a morphism `g : W ⟶ Y` over `S'`, followed by the second
projection, is `g`. -/
@[reassoc (attr := simp)]
lemma graphHom_snd : graphHom f g ≫ pullback.snd (g ≫ f) f = g :=
  pullback.lift_snd _ _ _

/-- The kernel `R(Γ_g)_*𝒪_W` on `W ×_{S'} Y`, for the graph `Γ_g` of `g : W ⟶ Y`. -/
def graphKernel : D B S hS (pullback (g ≫ f) f) :=
  (push (graphHom f g)).obj (structureObj W)

/-- The graph of a morphism to a separated algebraic space over `S'` is a closed immersion
([Stacks, Tag 03KP]). -/
theorem isClosedImmersion_graphHom (hf : IsProperHom f) :
    IsClosedImmersion B S hS (graphHom f g).hom :=
  isClosedImmersion_of_isSeparated_of_section B S hS (pullback.fst (g ≫ f) f).hom
    (isProperHom_fst (f₁ := g ≫ f) hf).1 (graphHom f g).hom
    (congrArg (·.hom) (graphHom_fst f g))

/-- **Proposition 7.3** (`prop:compare_dsg_for_smooth`), the transform: let `f : Y ⟶ S'` be proper
and `g : W ⟶ Y` any morphism.  Then the integral transform with kernel `R(Γ_g)_*𝒪_W` is naturally
isomorphic to `Rg_*` on `D_qc(W)`.

Source statement: "Let $S$ be a quasi-compact quasi-separated quasi-excellent algebraic space,
$f\colon Y \to S$ be a proper flat morphism of algebraic spaces, and $g \colon W \to Y$ be a proper
Gorenstein morphism of algebraic spaces. Set $\Gamma_g = (1_W,g) \colon W \to W \times_S Y$ to be
the graph of $g$. Then $\mathbf{R}(\Gamma_g)_\ast \mathcal{O}_W$ satisfies
\Cref{setup:relatively_perfect_adjoint_pair} with respect to $f\circ g$ and $f$. Moreover,
$\Phi_{\mathbf{R}(\Gamma_g)_\ast \mathcal{O}_W}$ is naturally isomorphic to $\mathbf{R}g_\ast$, and
$\operatorname{fm}_{\operatorname{sg}}(\mathbf{R}(\Gamma_g)_\ast \mathcal{O}_W)$ and
$\operatorname{FM}_{\operatorname{sg}}(\mathbf{R}(\Gamma_g)_\ast \mathcal{O}_W)$ are open subsets of
$|S|$." -/
@[paper Lan26g "prop:compare_dsg_for_smooth" "(transform)"]
theorem nonempty_transformOver_graphKernel_iso (hf : IsProperHom f) :
    Nonempty ((Dqc W).ι ⋙ transformOver (g ≫ f) f (graphKernel f g) ≅ (Dqc W).ι ⋙ push g) := by
  have hΓ := isClosedImmersion_graphHom f g hf
  let τ := Functor.whiskerLeft (Dqc W).ι (graphTrans (graphHom f g) (pullback.fst (g ≫ f) f)
    (pullback.snd (g ≫ f) f) (graphHom_fst f g))
  have hτ (A : (Dqc W).FullSubcategory) : IsIso (τ.app A) :=
    isIso_graphTrans_app _ _ _ _ (isQuasiCompact_of_isClosedImmersion' B S hS hΓ)
      (isQuasiSeparated_of_isSeparated B S hS
        (isSeparated_of_isClosedImmersion B S hS _ hΓ)) A.property
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  let e := asIso τ
  exact ⟨e ≪≫ Functor.isoWhiskerLeft _
    (eqToIso (congrArg (fun k ↦ push k) (graphHom_snd f g)))⟩

variable (hS' : IsNoetherianSpace S') (hf : IsProperHom f) (hfl : IsFlatHom f)
  (hg : IsProperHom g) (hgor : IsGorensteinHom g)

/-- The composite of two proper morphisms of algebraic spaces is proper. -/
theorem isProperHom_comp (hf : IsProperHom f) (hg : IsProperHom g) : IsProperHom (g ≫ f) :=
  isProper_comp B S hS W.2 Y.2 S'.2 _ _ hg hf

/-- The composite of two flat morphisms of algebraic spaces is flat. -/
theorem isFlatHom_comp (hf : IsFlatHom f) (hg : IsFlatHom g) : IsFlatHom (g ≫ f) :=
  isFlat_comp B S hS W.2 Y.2 S'.2 _ _ hg hf

include hS' hf hg hgor in
/-- **Proposition 7.3** (`prop:compare_dsg_for_smooth`), the kernel: `R(Γ_g)_*𝒪_W` lies in
`D^b_coh(W ×_{S'} Y)` and is relatively perfect over `W` and `Y`.  Here `f` is proper, `g` is proper
and Gorenstein, and `S'` is Noetherian.  The source statement is quoted at
`nonempty_transformOver_graphKernel_iso`. -/
@[paper Lan26g "prop:compare_dsg_for_smooth" "(setup, the kernel)"]
theorem isRelPerfOver_graphKernel :
    DbCoh _ (graphKernel f g) ∧ IsRelPerfOverFst (g ≫ f) f (graphKernel f g) ∧
      IsRelPerfOverSnd (g ≫ f) f (graphKernel f g) := by
  have hY := isNoetherianSpace_of_isProperHom f hS' hf
  have hW := isNoetherianSpace_of_isProperHom g hY hg
  have hgf := isProperHom_comp f g hf hg
  have hP := isNoetherianSpace_of_isProperHom (pullback.snd (g ≫ f) f) hY (isProperHom_snd hgf)
  have hb := dbCoh_push_structureObj_of_isClosedImmersion hP _
    (isClosedImmersion_graphHom f g hf)
  obtain ⟨e⟩ := nonempty_transformOver_graphKernel_iso f g hf
  have h := isRelativelyPerfect_iff_transformOver_preserves (g ≫ f) f hS' hgf hf
    (graphKernel f g) (BaseChange.dminusCoh_of_isPseudoCoherent hP hb.dqc hb.isPseudoCoherent)
  have hq := RelativelyPerfect.isQuasiPerfectHom_of_isProperHom hY hg
    (RelativelyPerfect.hasGlobalFiniteTorDimension_of_isFlatHom g
      (isFlatHom_of_isGorensteinHom g hgor))
  exact ⟨hb, h.1.2 fun A hA ↦ (DbCoh Y).prop_of_iso (e.app ⟨A, dbCoh_le_dqc _ hA⟩).symm
      (BaseChange.dbCoh_push_of_isProper g hY hg hA),
    h.2.2 fun A hA ↦ (Perf Y).prop_of_iso
      (e.app ⟨A, qcohDerived_of_isPerfect_derivedCategoryB W A hA⟩).symm (hq.perf_push hA)⟩

variable {Q : D B S hS (pullback (g ≫ f) f) ⥤ (Dqc (pullback (g ≫ f) f)).FullSubcategory}
  (adjZ : (Dqc (pullback (g ≫ f) f)).ι ⊣ Q)

/-- The kernel `R(Γ_g)_*𝒪_W` as an object of `D_qc(W ×_{S'} Y)`. -/
def graphKernelQc : (Dqc (pullback (g ≫ f) f)).FullSubcategory :=
  ⟨graphKernel f g, (isRelPerfOver_graphKernel f g hS' hf hg hgor).1.dqc⟩

/-- Let `S'` be Noetherian, `f : Y ⟶ S'` and `g : W ⟶ Y` proper, and `g` Gorenstein. The complex
underlying the object `graphKernelQc` of `D_qc(W ×_{S'} Y)` is the kernel `R(Γ_g)_*𝒪_W` of the graph
of `g`. -/
lemma graphKernelQc_obj :
    (graphKernelQc f g hS' hf hg hgor).obj = graphKernel f g :=
  rfl

/-- There is a perfect complex `Ω` on `W` such that the integral transform with the kernel of the
right adjoint of `Φ_{R(Γ_g)_*𝒪_W}` is `Lg^*(-) ⊗^L Ω` on `D_qc(Y)`.  One can take `Ω = g^!𝒪_Y`: both
the transform and `g^!` are right adjoint to `Rg_*`, and `g^! ≅ Lg^*(-) ⊗^L g^!𝒪_Y`
([GL26, Lemma 2.24]). -/
theorem exists_spanTransform_properRightAdjointKernel_graphKernel_iso :
    ∃ Ω : (Dqc W).FullSubcategory, Perf W Ω.obj ∧
      Nonempty ((Dqc Y).ι ⋙ spanTransform (pullback.snd (g ≫ f) f) (pullback.fst (g ≫ f) f)
          (properRightAdjointKernel (g ≫ f) f hS' (isProperHom_comp f g hf hg) hf adjZ
            (graphKernelQc f g hS' hf hg hgor)).obj ≅
        (Dqc Y).ι ⋙ pull g ⋙ (tensor W).flip.obj Ω.obj) := by
  have hY := isNoetherianSpace_of_isProperHom f hS' hf
  have hW := isNoetherianSpace_of_isProperHom g hY hg
  have hgf := isProperHom_comp f g hf hg
  have hgfl := isFlatHom_of_isGorensteinHom g hgor
  have hK := isRelPerfOver_graphKernel f g hS' hf hg hgor
  have hn : IsNoethSepFpHom g :=
    ⟨hW, hY, hg.1, isFinitePresentation_of_isProperHom g hY hg⟩
  obtain ⟨adj⟩ := (DCAG.BaseChange.exists_adjunction_rightAdjointKernel
    (g ≫ f) f hS' hgf hf (graphKernelQc f g hS' hf hg hgor) hK.1.isPseudoCoherent hK.2.2 _ adjZ).1
    (qcTransform (g ≫ f) f hS' hgf hf (graphKernelQc f g hS' hf hg hgor))
    (qcSymmTransform (g ≫ f) f hS' hgf hf (properRightAdjointKernel (g ≫ f) f hS' hgf hf adjZ
      (graphKernelQc f g hS' hf hg hgor))) (transformCompιIso _ _ _ _ _)
    (transformCompιIso _ _ _ _ _)
  obtain ⟨e⟩ := nonempty_transformOver_graphKernel_iso f g hf
  -- `Φ ≅ Rg_*` on `D_qc`, and uniqueness of right adjoints
  let e' : qcTransform (g ≫ f) f hS' hgf hf (graphKernelQc f g hS' hf hg hgor) ≅
      pushQc g hn.isQcqsHom.qc hn.isQcqsHom.qs :=
    ((Dqc Y).fullyFaithfulι.whiskeringRight _).preimageIso (transformCompιIso _ _ _ _ _ ≪≫ e)
  let r := (adj.ofNatIsoLeft e').rightAdjointUniq (upperTimesAdj g hn.isQcqsHom)
  let c := Compactification.ofIsProper g hg
  let Ω := (upperShriek c hY.1 hY.2.1).obj (structureQcObj Y)
  have hΩ : Perf W Ω.obj := (Perf W).prop_of_iso
    ((Dqc W).ι.mapIso ((upperTimesIsoUpperShriek hn.isQcqsHom hg c hY.1).app _))
    (perf_upperTimes_structureQcObj g hY hg hgor hn.isQcqsHom)
  let i := r ≪≫ upperTimesIsoUpperShriek hn.isQcqsHom hg c hY.1 ≪≫
    (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (tensorQcBiFlipStructureIso Y).symm _ ≪≫
    (pullQcTensorUpperShriekIso hn hgfl c).symm
  exact ⟨Ω, hΩ, ⟨(transformCompιIso _ _ _ _ _).symm ≪≫ Functor.isoWhiskerRight i (Dqc W).ι⟩⟩

/-- **Proposition 7.3** (`prop:compare_dsg_for_smooth`), the kernel of the right adjoint: it is
relatively perfect over `W` and `Y`.  Here `f` is proper, `g` is proper and Gorenstein, and `S'` is
Noetherian; `adjZ` is a choice of the coherator.  With `isRelPerfOver_graphKernel` this gives the
hypotheses of `nonempty_transformSg_adjunction` for `g ≫ f` and `f`.  The source statement is quoted
at `nonempty_transformOver_graphKernel_iso`. -/
@[paper Lan26g "prop:compare_dsg_for_smooth" "(setup, the right adjoint)"]
theorem isRelPerfOver_properRightAdjointKernel_graphKernel :
    IsRelPerfOverFst (g ≫ f) f (properRightAdjointKernel (g ≫ f) f hS' (isProperHom_comp f g hf hg)
        hf adjZ (graphKernelQc f g hS' hf hg hgor)).obj ∧
      IsRelPerfOverSnd (g ≫ f) f (properRightAdjointKernel (g ≫ f) f hS'
        (isProperHom_comp f g hf hg) hf adjZ (graphKernelQc f g hS' hf hg hgor)).obj := by
  have hW := isNoetherianSpace_of_isProperHom g
    (isNoetherianSpace_of_isProperHom f hS' hf) hg
  have hK := isRelPerfOver_graphKernel f g hS' hf hg hgor
  obtain ⟨Ω, hΩ, ⟨e⟩⟩ :=
    exists_spanTransform_properRightAdjointKernel_graphKernel_iso f g hS' hf hg hgor adjZ
  refine isRelPerfOver_of_spanTransform_preserves (g ≫ f) f hS' (isProperHom_comp f g hf hg) hf
    (dbCoh_rightAdjointKernel (g ≫ f) f hS' _ hf (graphKernelQc f g hS' hf hg hgor) hK.1 hK.2.2
      adjZ) (fun A hA ↦ ?_) fun A hA ↦ ?_
  · exact (DbCoh W).prop_of_iso (((tensorBraiding W).app Ω.obj).app ((pull g).obj A) ≪≫
        (e.app ⟨A, dbCoh_le_dqc _ hA⟩).symm)
      (AlgebraicSpace.dbCoh_tensorObj_of_perf hW.1 hΩ
        (dbCoh_pull_of_isFlat g (isFlatHom_of_isGorensteinHom g hgor) hA))
  · exact (Perf W).prop_of_iso
      (e.app ⟨A, qcohDerived_of_isPerfect_derivedCategoryB Y A hA⟩).symm
      (RelativelyQuasiPerfect.perf_tensorObj (DCAG.Perfectness.perf_pull g hA) hΩ)

variable (hqe : IsQuasiExcellentSpace S')
  (hK : DbCoh _ (graphKernel f g)) (h₁ : IsRelPerfOverFst (g ≫ f) f (graphKernel f g))
  (h₂ : IsRelPerfOverSnd (g ≫ f) f (graphKernel f g))

include hS' hf hfl hg hgor hqe hK h₁ h₂ in
/-- **Proposition 7.3** (`prop:compare_dsg_for_smooth`), openness of `fm_sg(R(Γ_g)_*𝒪_W)`: here `f`
is proper and flat, `g` is proper and Gorenstein, and `S'` is Noetherian and quasi-excellent.  The
source statement is quoted at `nonempty_transformOver_graphKernel_iso`. -/
@[paper Lan26g "prop:compare_dsg_for_smooth" "(fully faithful locus)"]
theorem isOpen_fullyFaithfulLocus_graphKernel :
    IsOpen (fullyFaithfulLocus (g ≫ f) f (graphKernel f g)) := by
  have hP := isNoetherianSpace_of_isProperHom (pullback.snd (g ≫ f) f)
    (isNoetherianSpace_of_isProperHom f hS' hf) (isProperHom_snd (isProperHom_comp f g hf hg))
  let adjZ := coheratorAdj (pullback (g ≫ f) f) hP.1 hP.2.1
  have hR := isRelPerfOver_properRightAdjointKernel_graphKernel f g hS' hf hg hgor adjZ
  exact isOpen_fullyFaithfulLocus_of_isQuasiExcellentSpace (g ≫ f) f hS'
    (isProperHom_comp f g hf hg) (isFlatHom_comp f g hfl (isFlatHom_of_isGorensteinHom g hgor)) hf
    hfl (graphKernelQc f g hS' hf hg hgor) hK h₁ h₂ adjZ hR.1 hR.2 hqe

include hS' hf hfl hg hgor hqe hK h₁ h₂ in
/-- **Proposition 7.3** (`prop:compare_dsg_for_smooth`), openness of `FM_sg(R(Γ_g)_*𝒪_W)`, with the
hypotheses of `isOpen_fullyFaithfulLocus_graphKernel`.  The source statement is quoted at
`nonempty_transformOver_graphKernel_iso`. -/
@[paper Lan26g "prop:compare_dsg_for_smooth" "(equivalence locus)"]
theorem isOpen_equivalenceLocus_graphKernel :
    IsOpen (equivalenceLocus (g ≫ f) f (graphKernel f g)) := by
  have hP := isNoetherianSpace_of_isProperHom (pullback.snd (g ≫ f) f)
    (isNoetherianSpace_of_isProperHom f hS' hf) (isProperHom_snd (isProperHom_comp f g hf hg))
  let adjZ := coheratorAdj (pullback (g ≫ f) f) hP.1 hP.2.1
  have hR := isRelPerfOver_properRightAdjointKernel_graphKernel f g hS' hf hg hgor adjZ
  exact isOpen_equivalenceLocus_of_isQuasiExcellentSpace (g ≫ f) f hS'
    (isProperHom_comp f g hf hg) (isFlatHom_comp f g hfl (isFlatHom_of_isGorensteinHom g hgor)) hf
    hfl (graphKernelQc f g hS' hf hg hgor) hK h₁ h₂ adjZ hR.1 hR.2 hqe

end DCAG.SingularityCategory
