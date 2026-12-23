/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Mates.Qcqs
import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullbackNonVacuity
import FourierMukai.BaseChange.Discharge
import FourierMukai.Duality.Discharge
import FourierMukai.AlgebraicSpace.InternalHom.Discharge
import FourierMukai.BaseChange.MorphismOfAdjointsDischarge
import FourierMukai.RelativelyQuasiPerfect.PreservationDischarge
import FourierMukai.Statements.Discharge
import FourierMukai.AlgebraicSpace.Supported.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartwiseBaseChangeTensorRight
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedDualExactPairing

/-!
# Perfect complexes are dualizable; `Lf^*` braided; GL26 Proposition 5.12 (I), unconditional

The results of `FourierMukai/Mates/BraidedPull.lean`, `FourierMukai/Mates/Dualizable.lean` and
`FourierMukai/RelativelyQuasiPerfect/UpperShriekPullbackPerfect.lean` with every input proved:

* `Spaces.Mates.exactPairingDqc`: a perfect `E ∈ D_qc(X)` is dualizable with dual
  `R𝓗om(E, 𝒪_X)` (Stacks 0FPV);
* `Spaces.Mates.pullQcBraided`: `Lg^* : D_qc(X) ⥤ D_qc(X')` is a braided functor;
* `isIso_tensorComparisonQc_of_perf_unconditional`: GL26 **Proposition 5.12**
  (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), part (I) of its
  proof, for perfect `B` (as in `QuasiPerfectRest.isIso_tensorComparisonQc_of_perf`, for every `E ∈
  D_qc(Y)`);
* `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_unconditional`: GL26 **Proposition 5.12**
  (`QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect` with the inputs of
  `Spaces.QuasiPerfectRest.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom` and the two
  above proved; the canonical morphism is natural in `G` and `B`:
  `QuasiPerfectRest.tensorComparisonQc_naturality_left`,
  `QuasiPerfectRest.tensorComparisonQcNatTrans`).

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`: Stacks 0FPT for `Lg^*`.
* `AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`: Stacks 0E4Q (1).
* `Spaces.Mates.exactPairingDqc`: A perfect object of `D_qc(X)` is dualizable (Stacks 0FPV).
* `Spaces.Mates.pullQcBraided`: `Lg^* : D_qc(X) ⥤ D_qc(X')` is braided.
* `isIso_tensorComparisonQc_of_perf_unconditional`: Proposition 5.12 for perfect `B` …
* `isIso_tensorComparisonQc_of_perf_nonVacuity_unconditional`: Non-vacuity of Proposition 5.12 for
  perfect `B` (and of `Spaces.Mates.exactPairingDqc`).
* `isIso_tensorComparisonQc_structureObj_nonVacuity`: the hypotheses of Proposition 5.12 hold for
  `E = B = 𝒪_X` and the identity of an affine space.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Mates RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

/-- **Proposition 5.12 for perfect `B`**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`, part (I) of its
proof), unconditional: `QuasiPerfectRest.isIso_tensorComparisonQc_of_perf` with its inputs proved.
For
`f : Y ⟶ X` with the hypotheses of Stacks 0E55, a coherator `adjY` of `Y`, `E ∈ D_qc(Y)` and
`G, K ∈ D_qc(X)` with `K` perfect, the canonical morphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*K ⟶ 𝐑𝓗om(E, f^×(G ⊗^L K))` is an isomorphism. -/
theorem isIso_tensorComparisonQc_of_perf_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ Q)
    (E : (Spaces.Dqc Y).FullSubcategory) (G₀ K : (Spaces.Dqc X).FullSubcategory) (hK : Spaces.Perf X
        K.obj) :
    IsIso (QuasiPerfectRest.tensorComparisonQc
      f hf
      adjY E G₀ K) :=
  QuasiPerfectRest.isIso_tensorComparisonQc_of_perf
    f
    hf adjY E G₀ K hK

/-- **Non-vacuity of Proposition 5.12 for perfect `B`** (and of `Spaces.Mates.exactPairingDqc`),
unconditional: on an affine `X = h_{T₀}` with `f = 𝟙`, `IsQcqsHom` holds, a coherator exists and
`0 ∈ D_qc(X)` is perfect (`QuasiPerfectRest.isIso_tensorComparisonQc_of_perf_nonVacuity` with its
inputs
proved). -/
theorem isIso_tensorComparisonQc_of_perf_nonVacuity_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqsHom hZ (𝟙 (Space.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Space.representedSpace T₀) ⥤
          (Spaces.Dqc (Space.representedSpace T₀)).FullSubcategory,
        Nonempty ((Spaces.Dqc (Space.representedSpace T₀)).ι ⊣ Q)) ∧
      Spaces.Perf (Space.representedSpace T₀)
        (RelativeFM.Spaces.zeroQc (Space.representedSpace T₀)).obj :=
  QuasiPerfectRest.isIso_tensorComparisonQc_of_perf_nonVacuity
    (isQuasiCompactOfIsIso B S hS) hZ T₀ hT₀

/-- **Non-vacuity of Proposition 5.12 at the structure sheaf**: on an affine `X = h_{T₀}` with
`f = 𝟙`, `IsQcqsHom` holds, a coherator exists, `E = 𝒪_X` is `𝟙`-quasi-perfect and `B = 𝒪_X` is
perfect. -/
theorem isIso_tensorComparisonQc_structureObj_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqsHom hZ (𝟙 (Space.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Space.representedSpace T₀) ⥤
          (Spaces.Dqc (Space.representedSpace T₀)).FullSubcategory,
        Nonempty ((Spaces.Dqc (Space.representedSpace T₀)).ι ⊣ Q)) ∧
      Spaces.IsQuasiPerfect (𝟙 (Space.representedSpace T₀))
        (Kernels.structureObj (Space.representedSpace T₀)) ∧
      Spaces.Perf (Space.representedSpace T₀)
        (Kernels.structureObj (Space.representedSpace T₀)) := by
  obtain ⟨h₁, h₂, -⟩ := isIso_tensorComparisonQc_of_perf_nonVacuity_unconditional hZ T₀ hT₀
  refine ⟨h₁, h₂, ⟨Kernels.Dqc_structureObj _, fun P hP ↦ ?_⟩, QuasiPerfectRest.perf_structureObj _⟩
  exact RingedSite.IsPerfect.of_iso _ hP
    ((derivedModulePushforwardIdIso B S hS _).app _ ≪≫
      (Kernels.tensorLeftUnitor (X := Space.representedSpace T₀)).app P).symm

/-- **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), unconditional:
`QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect` with all its inputs proved.
For `f : Y ⟶ X` with the
hypotheses of Stacks 0E55, `X` quasi-compact, coherators `adjY`, `adjX`, `E ∈ D_qc(Y)`
`f`-quasi-perfect and `G ∈ D_qc(X)`, the canonical morphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*(-) ⟶ 𝐑𝓗om(E, f^×(G ⊗^L -))` of functors `D_qc(X) ⥤ D_qc(Y)` is an
isomorphism.  Non-vacuity: with `f = 𝟙` on an affine space and `E = 0`, by
`isQuasiPerfect_sheafHomObj_upperTimes_of_perf_unconditional_nonVacuity` (`E = 0` is
`𝟙`-quasi-perfect) and
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_unconditional_nonVacuity`
(`IsQcqsHom`, coherators). -/
@[paper GL26
  "prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor"
  "(isomorphism, natural in B)"]
theorem isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_unconditional {hZ : B.Contains (⊤_
    Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory}
    (adjY : (Spaces.Dqc Y).ι ⊣ Q) {QX : D B S hS X ⥤ (Spaces.Dqc X).FullSubcategory}
    (adjX : (Spaces.Dqc X).ι ⊣ QX) (E : (Spaces.Dqc Y).FullSubcategory)
    (hE : Spaces.IsQuasiPerfect f E.obj) (G : (Spaces.Dqc X).FullSubcategory) :
    IsIso (QuasiPerfectRest.tensorComparisonQcNatTrans
      f hf adjY E G) :=
  QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect
    f hf hXqc adjY adjX E hE G

open MonoidalCategory in
/-- **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), naturality in
`G`, unconditional: for `g : G ⟶ G'` in `D_qc(X)`, the canonical morphisms of Proposition 5.12 at
`G` and `G'` commute with `𝐑𝓗om(E, f^×g) ⊗^L Lf^*B` and `𝐑𝓗om(E, f^×(g ⊗^L B))`
(`QuasiPerfectRest.tensorComparisonQc_naturality_left` with its inputs proved). -/
@[paper GL26
  "prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor"
  "(naturality in G)"]
theorem tensorComparisonQc_naturality_left_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ Q)
    (E : (Spaces.Dqc Y).FullSubcategory) {G G' : (Spaces.Dqc X).FullSubcategory} (g : G ⟶ G')
    (K : (Spaces.Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := monoidalDqc Y
    (qcHom adjY E).map ((upperTimes f hf).map g) ▷
          (Spaces.pullQc f).obj K ≫
        QuasiPerfectRest.tensorComparisonQc
          f
          hf adjY E G' K =
      QuasiPerfectRest.tensorComparisonQc
          f
          hf adjY E G K ≫
        (qcHom adjY E).map ((upperTimes f hf).map (g ▷ K)) :=
  QuasiPerfectRest.tensorComparisonQc_naturality_left
    f hf adjY E g K

open MonoidalCategory in
/-- **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), unconditional, as
stated: let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces and
`E ∈ D_qc(Y)` `f`-quasi-perfect.  For `G, B ∈ D_qc(X)` the canonical morphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` is an isomorphism, natural in `B` (it is the
component of a natural transformation in `B`) and in `G`.  A corollary of
`isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_unconditional` and
`tensorComparisonQc_naturality_left_unconditional`.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect, then for all $G,B\in
D_{\operatorname{qc}}(X)$ the canonical morphism
$\mathbf{R}\mathcal{H}om(E,f^\times G)\otimes^{\mathbf{L}}\mathbf{L}f^\ast B\to
\mathbf{R}\mathcal{H}om(E,f^\times(G\otimes^{\mathbf{L}} B))$, which is natural in $G$ and $B$,
is an isomorphism. -/
@[paper GL26 "prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor"]
theorem isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ Q)
    {QX : D B S hS X ⥤ (Spaces.Dqc X).FullSubcategory} (adjX : (Spaces.Dqc X).ι ⊣ QX)
    (E : (Spaces.Dqc Y).FullSubcategory) (hE : Spaces.IsQuasiPerfect f E.obj) :
    (∀ G : (Spaces.Dqc X).FullSubcategory,
      IsIso (QuasiPerfectRest.tensorComparisonQcNatTrans f
        ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
          isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩
        adjY E G)) ∧
    ∀ {G G' : (Spaces.Dqc X).FullSubcategory} (g : G ⟶ G') (K : (Spaces.Dqc X).FullSubcategory),
      letI := monoidalDqc X
      letI := monoidalDqc Y
      (qcHom adjY E).map ((upperTimes f
          ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
            isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩).map
            g) ▷ (Spaces.pullQc f).obj K ≫
          QuasiPerfectRest.tensorComparisonQc f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩
            adjY E G' K =
        QuasiPerfectRest.tensorComparisonQc f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩
            adjY E G K ≫
          (qcHom adjY E).map ((upperTimes f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs
                f.hom⟩).map (g ▷ K)) :=
  ⟨fun G ↦ isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_unconditional f _ hXqc adjY adjX E
      hE G,
    fun g K ↦ tensorComparisonQc_naturality_left_unconditional f _ adjY E g K⟩

end RelativeFM.SpacesVerified
