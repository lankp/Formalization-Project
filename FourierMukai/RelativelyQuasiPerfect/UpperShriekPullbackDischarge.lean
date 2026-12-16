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
  proof, for perfect `B` (deviation as in `QuasiPerfectRest.isIso_tensorComparisonQc_of_perf`: the
  `f`-quasi-perfectness of `E` is not used);
* `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_unconditional`: GL26 **Proposition 5.12**
  (`QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect` with the inputs of
  `Spaces.QuasiPerfectRest.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom` and the two
  above proved; the canonical morphism is natural in `G` and `B`:
  `QuasiPerfectRest.tensorComparisonQc_naturality_left`,
  `QuasiPerfectRest.tensorComparisonQcNatTrans`);
* `isIso_bidualNu_of_isQuasiPerfect_unconditional`, `isIsoBidualNuStatement_holds_unconditional`:
  GL26
  **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), as stated in GL26 and in the
  special case (proper, Noetherian, pseudo-coherent)
  (`QuasiPerfectRest.isIso_bidualNu_of_isQuasiPerfect`,
  `isIsoBidualNuStatement_holds` with all inputs proved); non-vacuity
  `isIso_bidualNu_zero_unconditional`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`: Stacks 0FPT for `Lg^*`.
* `AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`: Stacks 0E4Q (1).
* `Spaces.Mates.exactPairingDqc`: A perfect object of `D_qc(X)` is dualizable (Stacks 0FPV).
* `Spaces.Mates.pullQcBraided`: `Lg^* : D_qc(X) ⥤ D_qc(X')` is braided.
* `isIso_tensorComparisonQc_of_perf_unconditional`: Proposition 5.12 for perfect `B` …
* `isIso_tensorComparisonQc_of_perf_nonVacuity_unconditional`: Non-vacuity of Proposition 5.12 for
  perfect `B` (and of `Spaces.Mates.exactPairingDqc`).
* `isIso_bidualNu_of_isQuasiPerfect_unconditional`: Proposition 5.12
  (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`).
* `isIso_bidualNu_of_isQuasiPerfect`: Proposition 5.16 (`prop:ballard_quasi_perfect_involution`).
* `isIsoBidualNuStatement_holds_unconditional`: Proposition 5.16
  (`prop:ballard_quasi_perfect_involution`).
* `isIso_bidualNu_zero_unconditional`: Non-vacuity of Proposition 5.16.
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
      (tag08IN B S hS) f hf
      adjY E G₀ K) :=
  QuasiPerfectRest.isIso_tensorComparisonQc_of_perf
    (tag08IN B S hS) f
    hf adjY E G₀ K hK

/-- **Non-vacuity of Proposition 5.12 for perfect `B`** (and of `Spaces.Mates.exactPairingDqc`),
unconditional: on an affine `X = h_{T₀}` with `f = 𝟙`, `IsQcqsHom` holds, a coherator exists and
`0 ∈ D_qc(X)` is perfect (`QuasiPerfectRest.isIso_tensorComparisonQc_of_perf_nonVacuity` with its
inputs
proved). -/
theorem isIso_tensorComparisonQc_of_perf_nonVacuity_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqsHom hZ (𝟙 (Supported.representedSpace T₀)) ∧
      (∃ Q : D B S hS (Supported.representedSpace T₀) ⥤
          (Spaces.Dqc (Supported.representedSpace T₀)).FullSubcategory,
        Nonempty ((Spaces.Dqc (Supported.representedSpace T₀)).ι ⊣ Q)) ∧
      Spaces.Perf (Supported.representedSpace T₀)
        (RelativeFM.Spaces.zeroQc (Supported.representedSpace T₀)).obj :=
  QuasiPerfectRest.isIso_tensorComparisonQc_of_perf_nonVacuity
    (isQuasiCompactOfIsIso B S hS) hZ T₀ hT₀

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
      (tag08IN B S hS) f hf adjY E G) :=
  QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect
    (h08IN := tag08IN B S hS)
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
          (tag08IN B S hS) f
          hf adjY E G' K =
      QuasiPerfectRest.tensorComparisonQc
          (tag08IN B S hS) f
          hf adjY E G K ≫
        (qcHom adjY E).map ((upperTimes f hf).map (g ▷ K)) :=
  QuasiPerfectRest.tensorComparisonQc_naturality_left
    (tag08IN B S hS) f hf adjY E g K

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
      IsIso (QuasiPerfectRest.tensorComparisonQcNatTrans (tag08IN B S hS) f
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
          QuasiPerfectRest.tensorComparisonQc (tag08IN B S hS) f
            ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
              isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩
            adjY E G' K =
        QuasiPerfectRest.tensorComparisonQc (tag08IN B S hS) f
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

/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), unconditional:
`QuasiPerfectRest.isIso_bidualNu_of_isQuasiPerfect` with all its inputs proved.  For `f : Y ⟶ X`
with the
hypotheses of Stacks 0E55, a coherator `adjY` and `E ∈ D_qc(Y)` `f`-quasi-perfect, the
biduality map `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)` is an isomorphism.  As stated in GL26, with
`X` not assumed quasi-compact; the special case (proper, Noetherian, pseudo-coherent) is
`isIsoBidualNuStatement_holds_unconditional`. -/
@[paper GL26 "prop:ballard_quasi_perfect_involution" "general form"]
theorem isIso_bidualNu_of_isQuasiPerfect_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ Q)
    (E : (Spaces.Dqc Y).FullSubcategory) (hE : Spaces.IsQuasiPerfect f E.obj) :
    IsIso (QuasiPerfectRest.bidualNu f hf
      adjY E) :=
  QuasiPerfectRest.isIso_bidualNu_of_isQuasiPerfect
    (h08IN := tag08IN B S hS)
    f hf adjY E hE

/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), unconditional, as stated: let
`f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect.  Then the biduality map `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, f^×𝒪_X), f^×𝒪_X)` is an
isomorphism (for the coherator `adjY` of `D_qc(Y)`).  A corollary of
`isIso_bidualNu_of_isQuasiPerfect_unconditional`, which does not need `X` quasi-compact. -/
@[paper GL26 "prop:ballard_quasi_perfect_involution"]
theorem isIso_bidualNu_of_isQuasiPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1) (_hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ Q)
    (E : (Spaces.Dqc Y).FullSubcategory) (hE : Spaces.IsQuasiPerfect f E.obj) :
    IsIso (QuasiPerfectRest.bidualNu f
      ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hYqc f.hom,
        isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ Y.2 hYqs f.hom⟩ adjY E) :=
  isIso_bidualNu_of_isQuasiPerfect_unconditional f _ adjY E hE

/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`), special case
(`QuasiPerfectRest.IsIsoBidualNuStatement`: `f` proper, `X`, `Y` Noetherian, `E` `f`-quasi-perfect
and pseudo-coherent), unconditional. -/
theorem isIsoBidualNuStatement_holds_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) :
    QuasiPerfectRest.IsIsoBidualNuStatement (S := S) (hS := hS)
      hZ :=
  QuasiPerfectRest.isIsoBidualNuStatement_holds
    (h08IN := tag08IN B S hS)
    hZ

open ZeroObject in
/-- **Non-vacuity of Proposition 5.16**, unconditional:
`isIso_bidualNu_of_isQuasiPerfect_unconditional` applies to
`E = 0` (`QuasiPerfectRest.isIso_bidualNu_zero`); with
`isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_unconditional_nonVacuity`
(`f = 𝟙` on an affine space satisfies `IsQcqsHom` and has a coherator) all its hypotheses are met.
For the special case, `setup_hypotheses_satisfiable_unconditional` gives a Noetherian
base space with `𝟙` proper. -/
theorem isIso_bidualNu_zero_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {Q : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ Q) :
    IsIso (QuasiPerfectRest.bidualNu f hf
      adjY ⟨0, Dqc_of_isZero (isZero_zero _)⟩) :=
  isIso_bidualNu_of_isQuasiPerfect_unconditional f hf adjY _ (isQuasiPerfect_of_isZero f
      (isZero_zero _))

end RelativeFM.SpacesVerified
