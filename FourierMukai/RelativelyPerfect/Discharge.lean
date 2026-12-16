/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukaiSpaces
import FourierMukai.RelativelyPerfect.NonVacuity
import FourierMukai.BaseChange.Discharge
import FourierMukai.AlgebraicSpace.InternalHom.Discharge
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.CompactGenerator
import FourierMukai.AlgebraicSpace.Conservative.Discharge
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.BaseChange.Properness.Inputs
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
import FourierMukai.RelativelyQuasiPerfect.Discharge
import FourierMukai.AlgebraicSpace.Supported.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.SelfProdAffine
import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Affine
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardAffine

/-!
# Relative perfectness over algebraic spaces, unconditional: GL26 §4

Guisado Villalgordo–Lank (GL26), §4, with every input proved: Remark 4.2 (1), **Lemma 4.3**
(`lem:finite_coh_dim_implies_restriction_to_bounded`), **Lemma 4.4**
(`lem:quasi_affine_reflects_boundedness`) **as stated**, **Proposition 4.5**
(`prop:relative_perfect_smooth_locality_ascent`) **as stated**, **Proposition 4.6**
(`prop:relative_perfect_smooth_locality_descent`), **Corollary 4.7**
(`cor:smooth_locally_f_perfect_implies_f_perfect`), and **Theorem 4.8**
(`thm:relative_perf_iff_smooth_locally`) **as stated**, with its "Moreover" clause and the case
of `X` separated.

## Main results

* `Spaces.RelPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated`: **Lemma 4.3**.
* `isRelativelyPerfect_pull_of_isQuasiAffineHom_unconditional`: **Proposition 4.5** as stated,
  from `Spaces.RelPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom`;
* `Spaces.RelPerfect.isRelativelyPerfect_of_pull_of_isPullback`: **Proposition 4.6**;
* `Spaces.RelPerfect.isRelativelyPerfect_of_flatLocally`: **Corollary 4.7**;
* `isRelativelyPerfect_iff_etaleLocally_unconditional`: **Theorem 4.8** as stated, from
  `Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts`;
* `isRelativelyPerfect_of_etaleLocallyRelativelyPerfect`: **Theorem 4.8**
  (`thm:relative_perf_iff_smooth_locally`), "Moreover" clause;
* `isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated_unconditional`: Theorem 4.8 for
  `X` separated;
* `isQuasiAffineHom_of_isEtale_of_isAffine`: the case of GL26's Lemma 2.19
  (`lem:quasi_affine_diagonal`) that the proof of Theorem 4.8 uses.

## Implementation notes

The hypothesis `hqa` of
`Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts` (every étale
`u : U' ⟶ X` from an affine is quasi-affine) is the case of GL26's Lemma 2.19
(`lem:quasi_affine_diagonal`) that the proof uses; it is proved here by Zariski's main theorem
(Stacks 082J): `u` is separated (étale out of an affine), locally quasi-finite (étale) and
quasi-compact (Stacks 073B) (`isQuasiAffineHom_of_isEtale_of_isAffine`).

Non-vacuity: `isRelativelyPerfect_iff_etaleLocally_unconditional_nonVacuity`.

## References

* GL26 §4; Stacks Project, Tags 03BS, 03KS, 073B, 073H, 081X, 082J, 086S, 08F7, 08GB.

## Tags

relatively perfect object, quasi-affine morphism, étale locality, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] modulePushforward_additive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Remark 4.2, Lemma 4.3 -/

/-- **Remark 5.2** (`rmk:quasi-perfect_morphisms`), unconditional: a morphism `f : Y ⟶ X` is
quasi-perfect (`Rf_*` sends perfect complexes to perfect complexes) iff `𝒪_Y` is `f`-quasi-perfect
(Definition 5.1).  The sentences of the remark citing [LN07] and De Deyn–Lank–Manali Rahul are
citations.

Source statement: Recall that $f$ is \textbf{quasi-perfect} if $\mathbf{R}f_\ast$ sends perfect
complexes to perfect complexes \cite{Lipman/Neeman:2007}. Hence, $f$ is quasi-perfect if, and only
if, $\mathcal{O}_Y$ is $f$-quasi-perfect. -/
@[paper GL26 "rmk:quasi-perfect_morphisms"]
theorem isQuasiPerfectHom_iff_isQuasiPerfect_unitD {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) :
    Spaces.IsQuasiPerfectHom f ↔ Spaces.IsQuasiPerfect f (BoxGeneration.unitD Y) :=
  RelPerfect.isQuasiPerfectHom_iff_isQuasiPerfect_unitD f

/-! ### Proposition 4.5, 4.6, Corollary 4.7 -/

/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`), as stated in GL26,
unconditional: for `f : Y ⟶ X` a morphism of qcqs spaces, `s : U ⟶ X` flat and quasi-affine from
a qcqs space, and the fibred square `s' : W ⟶ Y`, `f' : W ⟶ U`, if `E` is `f`-perfect then
`L(s')^*E` is `f'`-perfect (`Spaces.RelPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom` with
`RelPerfect.pushReflectsBounded_of_isQuasiAffineHom` and its inputs proved). -/
@[paper GL26 "prop:relative_perfect_smooth_locality_ascent"]
theorem isRelativelyPerfect_pull_of_isQuasiAffineHom_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X U W : AlgebraicSpaces B S hS} (f : Y ⟶ X) (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U}
    (sq : IsPullback s' f' f s)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ U.1)
    (hsfl : IsFlatHom s) (hsqa : Statements.IsQuasiAffineHom s) {E : D B S hS Y}
    (hE : Spaces.IsRelativelyPerfect f E) : Spaces.IsRelativelyPerfect f' ((pull s').obj E) :=
  RelPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom hZ
    (flatBaseChange B S hS) (tag08IN B S hS)
        f s sq hYqc
    hYqs hXqc hXqs hUqc hUqs hsfl hsqa hE

/-! ### Theorem 4.8 -/

/-- **GL26 Lemma 2.19** (`lem:quasi_affine_diagonal`) **for étale morphisms out of an affine**:
for `X` quasi-separated, every étale `u : U' ⟶ X` from an affine object is quasi-affine.  By
Zariski's main theorem (Stacks 082J): `u` is separated (étale out of an affine,
`isSeparated_of_isEtale_of_isAffine`), locally quasi-finite (étale) and quasi-compact
(Stacks 073B).  This is the case of Lemma 2.19 that Theorem 4.8 uses; Lemma 2.19 itself (any
morphism from a quasi-affine scheme) is `Spaces.Points.isQuasiAffineHom_of_isQuasiAffine`. -/
theorem isQuasiAffineHom_of_isEtale_of_isAffine (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (U' : BigFppfOver B S hS) (u : AlgebraicGeometry.yonedaSpace B S hS U' ⟶ X)
    (hU' : IsAffine ((BigFppfOver.toScheme B S hS).obj U')) (hu : IsEtale B S hS u.hom) :
    Statements.IsQuasiAffineHom u :=
  isQuasiAffineHom_of_isQuasiFinite_isSeparated (AlgebraicGeometry.yonedaSpace B S hS U').2 X.2
    ⟨isLocallyQuasiFinite_of_isEtale B S hS X.2 hu,
      AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs
        (isQuasiCompactSpace_yonedaSpace (isQcqsScheme_of_isAffine hU').1)
        u.hom⟩
    (isSeparated_of_isEtale_of_isAffine B S hS X.2 U' hU' u.hom hu)

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), as stated in GL26, unconditional:
let `X` be a quasi-compact quasi-separated algebraic space and `f : Y ⟶ X` a quasi-compact
quasi-separated morphism.  Then `E ∈ D_qc(Y)` is `f`-perfect iff `Lq^*E` is `g`-perfect for every
commutative square `q ≫ f = g ≫ p` with `p : U ⟶ X`, `q : V ⟶ Y` étale surjective morphisms from
quasi-compact quasi-separated schemes
(`Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts` with
`RelPerfect.pushReflectsBounded_of_isQuasiAffineHom`, `isQuasiAffineHom_of_isEtale_of_isAffine`
and its inputs proved). -/
@[paper GL26 "thm:relative_perf_iff_smooth_locally" "(main claim)"]
theorem isRelativelyPerfect_iff_etaleLocally_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) {E : D B S hS Y} (hE : Spaces.Dqc Y E) :
    Spaces.IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts hZ
    (flatBaseChange B S hS) (tag08IN B S hS)
    f hXqc hXqs hfqc hfqs (isQuasiAffineHom_of_isEtale_of_isAffine hZ hXqs) hE

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), "Moreover" clause, unconditional:
let `f : Y ⟶ X` be a morphism of algebraic spaces with `X` quasi-compact quasi-separated and `Y`
quasi-compact, and `E ∈ D_qc(Y)`.  If `Lq^*E` is `g`-perfect for every commutative square
`q ≫ f = g ≫ p` with `p`, `q` étale surjective morphisms from quasi-compact quasi-separated
schemes, then `E` is `f`-perfect (`Spaces.RelPerfect.isRelativelyPerfect_of_etaleLocally` with its
inputs proved). -/
@[paper GL26 "thm:relative_perf_iff_smooth_locally" "(moreover)"]
theorem isRelativelyPerfect_of_etaleLocallyRelativelyPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    {E : D B S hS Y} (hE : Spaces.Dqc Y E) (h : EtaleLocallyRelativelyPerfect f E) :
    Spaces.IsRelativelyPerfect f E :=
  RelPerfect.isRelativelyPerfect_of_etaleLocally hZ
    f hXqc hXqs hYqc hE h

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`) for `X` separated, unconditional
(`Spaces.RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated` with its inputs
proved). -/
theorem isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated_unconditional (hZ : B.Contains
    (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXsep : IsAbsolutelySeparated B S hS hZ X.1) (hfqc : IsQuasiCompact B S hS f.hom)
    {E : D B S hS Y} (hE : Spaces.Dqc Y E) :
    Spaces.IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  RelPerfect.isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated hZ
    (flatBaseChange B S hS)
    (tag08IN B S hS)
    f hXqc hXsep hfqc hE

/-! ### Non-vacuity -/

/-- **Non-vacuity of §4**, unconditional (`Spaces.RelPerfect.nonVacuity_section_4` with its
inputs proved): on an affine object of the site every hypothesis of Lemmas 4.3, 4.4,
Propositions 4.5, 4.6, Corollary 4.7 and Theorem 4.8 is met. -/
theorem isRelativelyPerfect_iff_etaleLocally_unconditional_nonVacuity (hZ : B.Contains (⊤_
    Scheme.{u}))
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQuasiCompactSpace B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (AlgebraicGeometry.yonedaSpace B S hS T₀).1 ∧
      IsQcqsScheme T₀ ∧
      Dbqc (AlgebraicGeometry.yonedaSpace B S hS T₀)
        ((push (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))).obj 0) ∧
      PushReflectsBounded
        (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀) ≫
          𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀)) ∧
      Spaces.IsRelativelyPerfect
        (pullback.snd (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
          (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀) ≫
            𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀)))
        ((pull (pullback.fst (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
          (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀) ≫
            𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀)))).obj 0) ∧
      Spaces.IsRelativelyPerfect (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
        (0 : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀)) ∧
      FlatLocallyRelativelyPerfect (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
        (0 : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀)) ∧
      (Spaces.IsRelativelyPerfect (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
          (0 : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀)) ↔
        EtaleLocallyRelativelyPerfect (𝟙 (AlgebraicGeometry.yonedaSpace B S hS T₀))
          (0 : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T₀))) :=
  RelPerfect.nonVacuity_section_4
    (flatBaseChange B S hS)
    (tag08IN B S hS)
    hZ T₀ hT₀

end RelativeFM.SpacesVerified
