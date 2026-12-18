/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Conservative.QuasiAffine
import FourierMukai.AlgebraicSpace.Supported.Discharge
import FourierMukai.Tags.Attribute
import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement
import FourierMukai.WeakApproximability.ZeroDetectingGenerator

/-!
# Supports along `Lf^*` and `Rf_*`; pulling back compact generators

Supported derived categories `D_{qc,Z}` of algebraic spaces under pullback and pushforward:
Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), Appendix A,
Lemmas A.2, A.3 and A.7.

## Main results

* `pull_mem_dqc_supportedOn_preimage`: **Lemma A.2** (`lem:support_for_pullback`): for a morphism
  `f : Y ⟶ X` of algebraic spaces and any `Z ⊆ |X|`, `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)`.
* `push_mem_dqc_supportedOn`: **Lemma A.3** (`lem:support_for_pushforward`): for a quasi-compact
  quasi-separated morphism `f : Y ⟶ X` and a closed `Z ⊆ |X|`,
  `Rf_*(D_{qc,f⁻¹(Z)}(Y)) ⊆ D_{qc,Z}(X)`.
* `isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative`: for `f` such that `Rf_*` is
  conservative on `D_qc(Y)` and `W ⊆ |X|` closed with quasi-compact complement, `Lf^*G` compactly
  generates `D_{qc,f⁻¹(W)}(Y)` whenever `G` compactly generates `D_{qc,W}(X)`;
  `isCompactObject_and_isPaperGenerator_pullZ_obj_of_factorization`: the case
  `f = j ≫ p` with `j` a quasi-compact open immersion and `p` affine.
* `isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom`: **Lemma A.7**
  (`lem:pullback_compact_generator`), the case of a quasi-affine `f`.

## Implementation notes

* A.2: Stacks 08F4 (`Lf^*` preserves `D_qc`) and 08GF/04K5
  (`AlgebraicGeometry.Space.cohomologySupportedOn_smallEtaleDerivedModulePullback`:
  `Supp Lf^*E ⊆ |f|⁻¹ Supp E`), instead of GL26's base-change argument.
* A.3: Stacks 08FA (1) (`Rf_*` preserves `D_qc`) and 0AFJ (`Rf_*` preserves support in a closed
  subset, `LP26.push_supported`), instead of GL26's argument by 0AEC, 09SN and flat base change.
* A.7, as in GL26 (Lank 2026a, Corollary 3.6): `Lf^*G` is perfect (Stacks 08H6) and supported on
  `|f|⁻¹ W`, hence compact in `D_{qc,|f|⁻¹ W}(Y)` (Stacks 0AED; `|f|⁻¹ W` has quasi-compact
  complement, Stacks 0EMK); if `Hom((Lf^*G)[n], E) = 0` for all `n`, then by the restricted
  adjunction `Lf^* ⊣ Rf_*` (`LP26.pullPushZAdj`) `Hom(G[n], Rf_*E) = 0`, so `Rf_*E ≅ 0` and
  `E ≅ 0` by conservativity: GL26 Lemma 3.2 for a quasi-affine `f`
  (`Conservative.isZero_of_isZero_push_of_isQuasiAffineHom`, Stacks 081X and 086S) with Lemma A.3.
* The triangulated-subcategory instances `(QcohDerived B S hS X).IsTriangulated` and
  `(CohomologySupportedOn … T).IsTriangulated` are instance arguments of the general forms; for
  Lemma A.7 they are the local instances `isTriangulated_qcohDerived'`, `isTriangulated_support'`
  (Stacks 06UQ, 08GF).

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Lemmas 3.2, A.2, A.3, A.7.
* Stacks Project, Tags 04K5, 08F4, 08FA, 08GF, 08H6, 0AED, 0AFJ, 0EMK, 081X, 086S.

## Tags

supported derived category, compact generator, pullback, pushforward, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.Spaces.Supported

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open LP26

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma A.2 -/

/-- **Lemma A.2** (`lem:support_for_pullback`).  Let `f : Y ⟶ X` be a morphism of algebraic
spaces and `Z ⊆ |X|` any subset.  Then `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)` (Stacks 08F4, 08GF).

Source statement: "Let `f : Y → X` be a morphism of algebraic spaces.  Let `Z ⊆ |X|` be a closed
subset.  Then `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f^{-1}(Z)}(Y)`."  Here `Z` need not be closed. -/
@[paper GL26 "lem:support_for_pullback"]
theorem pull_mem_dqc_supportedOn_preimage
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : Set (points B S hS X.1)) (E : D B S hS X) (hE : Dqc X E)
    (hEZ : CohomologySupportedOn B S hS X.1 X.2 Z E) :
    Dqc Y ((pull f).obj E) ∧
      CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z) ((pull f).obj E) :=
  ⟨AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E hE,
    AlgebraicGeometry.Space.cohomologySupportedOn_smallEtaleDerivedModulePullback f
    E hEZ⟩

/-! ### Lemma A.3 -/

/-- **Lemma A.3** (`lem:support_for_pushforward`).  Let `f : Y ⟶ X` be a quasi-compact
quasi-separated morphism of algebraic spaces and `Z ⊆ |X|` a closed subset.  Then
`Rf_*(D_{qc,f⁻¹(Z)}(Y)) ⊆ D_{qc,Z}(X)` (Stacks 08FA (1), 0AFJ).

Source statement: "Let `f : Y → X` be a quasi-compact quasi-separated morphism of algebraic spaces.
Let `Z ⊆ |X|` be a closed subset.  Then `Rf_*(D_{qc,f^{-1}(Z)}(Y)) ⊆ D_{qc,Z}(X)`." -/
@[paper GL26 "lem:support_for_pushforward"]
theorem push_mem_dqc_supportedOn
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (Z : Set (points B S hS X.1)) (hZ : IsClosed Z)
    (E : D B S hS Y) (hE : Dqc Y E)
    (hEZ : CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z) E) :
    Dqc X ((push f).obj E) ∧ CohomologySupportedOn B S hS X.1 X.2 Z ((push f).obj E) :=
  ⟨(AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S
    hS) f hfqc hfqs E hE, push_supported Z f hZ hEZ⟩

/-! ### Lemma A.7 -/

section LemmaA7

/-- **Lemma A.7** (`lem:pullback_compact_generator`), **for a morphism whose `Rf_*` is
conservative on `D_qc(Y)`**.  Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated
algebraic spaces such that `Rf_* E ≅ 0` implies `E ≅ 0` for `E ∈ D_qc(Y)` (GL26 Lemma 3.2 for `f`
quasi-affine), and `W ⊆ |X|` closed with quasi-compact complement.  If `G` is a compact generator
of `D_{qc,W}(X)`, then `Lf^* G` is a compact generator of `D_{qc,f⁻¹(W)}(Y)`.  This is GL26's
proof; Lemma A.7 is the case of a quasi-affine `f`
(`isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom`). -/
theorem isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative
    (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} [(QcohDerived B S hS Y).IsTriangulated]
    [(QcohDerived B S hS X).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (f : Y ⟶ X) (hcons : ∀ E : D B S hS Y, Dqc Y E → IsZero ((push f).obj E) → IsZero E)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) :
    IsCompactObject.{u} ((pullZ f W).obj G) ∧
      IsPaperGenerator ((pullZ f W).obj G) := by
  have hfqc : IsQuasiCompact B S hS f.hom :=
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ X.2 hXqs hYqc f.hom
  have hfqs : IsQuasiSeparated B S hS f.hom :=
    (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS) hZ Y.2
    hYqs f.hom
  have hWY : IsClosed (pointsMap B S hS Y.1 f.hom ⁻¹' W) :=
    hW.preimage (continuous_pointsMap B S hS f.hom)
  have hWYc : _root_.IsCompact (pointsMap B S hS Y.1 f.hom ⁻¹' W)ᶜ :=
    AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact f hYqc hXqs W hW hWc
  have hGp := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported X hXqc hXqs W hW
    hWc G).1 hGc
  refine ⟨(AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported Y hYqc hYqs _ hWY hWYc
    _).2 (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback f _ hGp), ?_⟩
  let adj := pullPushZAdj f W hfqc hfqs hW
  have : (pushZ f W hfqc hfqs hW).Additive := Functor.IsTriangulated.instAdditive _
  have key : ∀ A, IsZero ((pushZ f W hfqc hfqs hW).obj A) → IsZero A := fun A hA =>
    IsZero.of_full_of_faithful_of_isZero (ιZ Y _) A
      (hcons _ A.obj.property ((ιZ X W).map_isZero hA))
  exact @PaperM2.isPaperGenerator_leftAdjoint_obj _ _ _ _ _ _ _ _ _ _ adj _ _ key G hGg

/-- **Lemma A.7** (`lem:pullback_compact_generator`), **for a morphism given with a factorization**
`f = j ≫ p`, `j : Y ⟶ P` a quasi-compact open immersion and `p : P ⟶ X` affine (every quasi-affine
morphism of qcqs spaces has one, Stacks 081X and 086S; see the module docstring).  For `Y`, `X`
quasi-compact quasi-separated and `W ⊆ |X|` closed with quasi-compact complement, `L(j ≫ p)^* G`
compactly generates `D_{qc,(j ≫ p)⁻¹(W)}(Y)` whenever `G` compactly generates `D_{qc,W}(X)`.
Conservativity: `Conservative.isZero_of_isZero_push_of_factorization`.  A special case of
`isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom` that needs no instance
arguments beyond those of the statement. -/
theorem isCompactObject_and_isPaperGenerator_pullZ_obj_of_factorization
    (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y P X : AlgebraicSpaces B S hS} [(QcohDerived B S hS Y).IsTriangulated]
    [(QcohDerived B S hS X).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) :
    IsCompactObject.{u} ((pullZ (j ≫ p) W).obj G) ∧
      IsPaperGenerator ((pullZ (j ≫ p) W).obj G) :=
  isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative
      hZ hYqc hYqs
    hXqc hXqs (j ≫ p)
    (fun E hE h => Conservative.isZero_of_isZero_push_of_factorization j p hj
        hjqc hp E hE h)
    W hW hWc G hGc hGg

attribute [local instance] SpacesVerified.isTriangulated_qcohDerived'
  SpacesVerified.isTriangulated_support'

/-- **Lemma A.7** (`lem:pullback_compact_generator`).  Let `f : Y ⟶ X` be a quasi-affine morphism
of quasi-compact quasi-separated algebraic spaces and `W ⊆ |X|` closed with quasi-compact
complement.  If `G` is a compact generator of `D_{qc,W}(X)`, then `Lf^*G` is a compact generator of
`D_{qc,f⁻¹(W)}(Y)`.  `isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative`, with the
conservativity of `Rf_*` on `D_qc(Y)` from GL26 Lemma 3.2
(`Conservative.isZero_of_isZero_push_of_isQuasiAffineHom`).

Source statement: "Let `f : Y → X` be a quasi-affine morphism of quasi-compact quasi-separated
algebraic spaces.  Fix a closed subset `W ⊆ |X|` with quasi-compact complement.  Then `Lf^*G`
compactly generates `D_{qc,f^{-1}(W)}(Y)` whenever `G ∈ D_{qc,W}(X)` does such for
`D_{qc,W}(X)`." -/
@[paper GL26 "lem:pullback_compact_generator"]
theorem isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (f : Y ⟶ X) (hf : Statements.IsQuasiAffineHom f)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsPaperGenerator G) :
    IsCompactObject.{u} ((pullZ f W).obj G) ∧ IsPaperGenerator ((pullZ f W).obj G) :=
  isCompactObject_and_isPaperGenerator_pullZ_obj_of_conservative hZ hYqc hYqs hXqc hXqs f
    (fun E hE h => Conservative.isZero_of_isZero_push_of_isQuasiAffineHom hZ f hf hYqc hYqs hXqs
      E hE h) W hW hWc G hGc hGg

end LemmaA7

end RelativeFM.Spaces.Supported
