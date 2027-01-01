/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.TargetShift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatExactPairing
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationOfSubsingleton
public import Preliminaries.CohomologyOnSites.KFlat.ChosenResolution
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.OpenOfClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactOpenSubspace
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.NoetherianDerivedEquivalence
public import Preliminaries.Categories.Functor.IsIsoMapOfHypothesis
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.Duality.FiniteTorDimension
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.PerfectCancellation
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ProjectiveCoproducts

/-!
# Base change for a morphism that factors through a smooth proper space

Let `W = X ×_Z Y` be a cartesian square of Noetherian algebraic spaces with `v : Y ⟶ Z` flat, and
let `g : X ⟶ Z` be the composite of a proper morphism `j : X ⟶ P` and a proper perfect morphism
`q : P ⟶ Z`, for instance a closed immersion into the projective bundle of a vector bundle and its
projection.  On the open subspace of `W` where the base change `f : W ⟶ Y` of `g` has finite
Tor-dimension, the base change map `u^*g^× ⟶ f^×v^*` is an isomorphism and the two functors respect
coproducts.

## Main results

* `isIso_pullQc_map_upperTimesBaseChange_app_of_paste_vert`: the base change map of two vertically
  composed squares.
* `isIso_pullQc_map_upperTimesBaseChange_app_of_isSmooth`: the base change map of `g^×` is an
  isomorphism where `f` has finite Tor-dimension, for `g` a closed immersion followed by a smooth
  proper morphism ([Nee23, Lemma 6.5 (i)]).
* `preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isSmooth`,
  `preservesCoproducts_pullQc_comp_upperTimes_comp_pullQc_of_isSmooth`: in the same situation the
  composite of `g^×` with the pullbacks preserves coproducts ([Nee23, Lemma 6.5 (ii)]).

## References

* [Nee23], Section 6.

## Tags

Grothendieck duality, base change, finite Tor-dimension
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Paste

/-- A functor `F` sends `a ≫ b ≫ c ≫ d` to an isomorphism if `a`, `c`, `d` and `F(b)` are
isomorphisms. -/
private theorem isIso_map_comp₄ {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X₁ X₂ X₃ X₄ X₅ : C} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {c : X₃ ⟶ X₄} {d : X₄ ⟶ X₅} (ha : IsIso a)
    (hb : IsIso (F.map b)) (hc : IsIso c) (hd : IsIso d) : IsIso (F.map (a ≫ b ≫ c ≫ d)) := by
  rw [F.map_comp, F.map_comp]
  infer_instance

variable {U V W X Y Z P Q : AlgebraicSpaces B S hS} {u : W ⟶ X} {i : W ⟶ Q} {j : X ⟶ P} {w : Q ⟶ P}
  {p : Q ⟶ Y} {q : P ⟶ Z} {v : Y ⟶ Z}

/-- **Vertically composed squares** (Stacks 0E5E): let `W = X ×_P Q` and `Q = P ×_Z Y` be cartesian
squares over a flat morphism `v : Y ⟶ Z`, and let `r : U ⟶ W`.  If the base change map of the lower
square is an isomorphism, and that of the upper square becomes one after `Lr^*`, then the base
change map of the composed square becomes an isomorphism after `Lr^*`. -/
theorem isIso_pullQc_map_upperTimesBaseChange_app_of_paste_vert (sqt : IsPullback u i j w)
    (sqb : IsPullback w p q v) (hj : IsQcqsHom j) (hq : IsQcqsHom q)
    (hjq : IsQcqsHom (j ≫ q)) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hvf : IsFlat B S hS v.hom)
    (hwf : IsFlat B S hS w.hom) (hQqc : IsQuasiCompactSpace B S hS Q.1)
    (hQqs : IsQuasiSeparatedSpace Q) (r : U ⟶ W)
    (ht : ∀ E, IsIso ((pullQc r).map ((upperTimesBaseChange sqt hj hQqc hQqs hwf).app E)))
    (hb : ∀ E, IsIso ((upperTimesBaseChange sqb hq hYqc hYqs hvf).app E))
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((pullQc r).map
      ((upperTimesBaseChange (sqt.paste_vert sqb) hjq hYqc hYqs hvf).app E)) := by
  have h := quasicoherentDerivedRightAdjointBaseChangeMap_vertical sqt sqb
    hj.srcQc hj.srcQs
    hq.srcQc hq.srcQs hq.tgtQs hQqc hQqs hYqc hYqs (torIndependent_of_isFlat j hwf)
    (torIndependent_of_isFlat q hvf) E
  simp only [upperTimesBaseChange_eq] at ht hb ⊢
  exact (congrArg (fun φ ↦ IsIso ((pullQc r).map φ)) h).mpr (isIso_map_comp₄ (pullQc r)
    (Functor.isIso_map_of_isIso (pullQc u) _ (NatIso.inv_app_isIso _ E)) (ht _)
    (Functor.isIso_map_of_isIso
      (upperTimes i (isQcqsHom_of_isPullback sqt hj hQqc hQqs)) _ (hb E))
    (NatIso.hom_app_isIso _ _))

end Paste

section Factorization

variable {U V W X Y Z P Q : AlgebraicSpaces B S hS} {u : W ⟶ X} {i : W ⟶ Q} {j : X ⟶ P} {w : Q ⟶ P}
  {p : Q ⟶ Y} {q : P ⟶ Z} {v : Y ⟶ Z} {r : U ⟶ W} {i' : U ⟶ V} {s : V ⟶ Q}
  (sqt : IsPullback u i j w) (sqb : IsPullback w p q v) (sql : IsPullback r i' i s)
  (hjq : IsQcqsHom (j ≫ q)) (hjp : IsProper B S hS j.hom) (hqp : IsProper B S hS q.hom)
  (hqs : Space.IsPerfect B S hS p.hom)
  (hZN : IsNoetherian B S hS Z.1) (hYN :
    IsNoetherian B S hS Y.1)
  (hVN : IsNoetherian B S hS V.1) (hvf : IsFlat B S hS v.hom)
  (hsf : IsFlat B S hS s.hom)
  (hi' : Space.IsPerfect B S hS i'.hom)

include sql hjp hqp hqs hZN hVN hsf hi' in
/-- The base change map over `U` for two composed squares: let `g = q ∘ j` with `j` and `q` proper,
let the base change `p` of `q` be perfect, and let `U = W ×_Q V` with `V ⟶ Q` flat and `U ⟶ V`
perfect.  Then `Lr^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is an isomorphism. -/
theorem isIso_pullQc_map_upperTimesBaseChange_app_of_factorization
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((pullQc r).map
      ((upperTimesBaseChange (sqt.paste_vert sqb) hjq hYN.1 hYN.2.1 hvf).app E)) := by
  have hPN := BaseChange.isNoetherianSpace_of_isProperHom q hZN hqp
  have hXN := BaseChange.isNoetherianSpace_of_isProperHom j hPN hjp
  have hpp : IsProper B S hS p.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqb hqp
  have hQN := BaseChange.isNoetherianSpace_of_isProperHom p hYN hpp
  have hj := isQcqsHom_of_qcqs j hXN.1 hXN.2.1 hPN.2.1
  have hq := isQcqsHom_of_qcqs q hPN.1 hPN.2.1 hZN.2.1
  have hwf : IsFlat B S hS w.hom := isFlat_of_isPullback_of_isAlgebraicSpace B S hS
    (AlgebraicSpaces.isPullback_hom B S hS sqb) Y.2 Z.2 hvf
  exact isIso_pullQc_map_upperTimesBaseChange_app_of_paste_vert sqt sqb hj hq hjq hYN.1 hYN.2.1
    hvf hwf hQN.1 hQN.2.1 r
    (isIso_pullQc_map_upperTimesBaseChange_app sqt sql hj hjp hXN hPN hQN hVN hwf hsf hi')
    (isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sqb hq hqp hPN hZN hYN hvf hqs) E

include sqt sqb sql hjp hqp hqs hZN hVN hsf hi' in
/-- In the situation of `isIso_pullQc_map_upperTimesBaseChange_app_of_factorization` the functor
`Lr^*f^×Lv^*` respects coproducts. -/
theorem preservesCoproducts_pullQc_comp_upperTimes_comp_pullQc_of_factorization (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((pullQc v ⋙ upperTimes (i ≫ p)
      (isQcqsHom_of_isPullback (sqt.paste_vert sqb) hjq hYN.1 hYN.2.1)) ⋙ pullQc r) := by
  have hPN := BaseChange.isNoetherianSpace_of_isProperHom q hZN hqp
  have hip : IsProper B S hS i.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqt hjp
  have hpp : IsProper B S hS p.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqb hqp
  have hQN := BaseChange.isNoetherianSpace_of_isProperHom p hYN hpp
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom i hQN hip
  have := preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect sql p
    (isQcqsHom_of_qcqs i hWN.1 hWN.2.1 hQN.2.1) (isQcqsHom_of_qcqs p hQN.1 hQN.2.1 hYN.2.1)
    (isQcqsHom_of_isPullback (sqt.paste_vert sqb) hjq hYN.1 hYN.2.1) hip hpp hWN hQN hVN hYN hsf
    hqs hi' J
  have := preservesCoproducts_pullQc v
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Z.2 hZN.2.1 hYN.1 v.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS Y.2 hYN.2.1
      v.hom) J
  exact preservesColimitsOfShape_of_natIso (Functor.associator _ _ _).symm

end Factorization

section FiniteTorDimension

/-- A base change of a smooth morphism is perfect. -/
theorem isPerfect_of_isSmooth_of_isPullback {Q P Y Z : AlgebraicSpaces B S hS} {w : Q ⟶ P}
    {p : Q ⟶ Y} {q : P ⟶ Z} {v : Y ⟶ Z} (sq : IsPullback w p q v) (hq : IsSmooth B S hS q.hom) :
    Space.IsPerfect B S hS p.hom :=
  have hp : IsSmooth B S hS p.hom :=
    (isSmooth_isStableUnderBaseChange B S hS).of_isPullback sq hq
  isPerfect_of_isFlat_of_isLocallyOfFinitePresentation p (isFlat_of_isSmooth B S hS _ hp)
    (isLocallyOfFinitePresentation_of_isSmooth B S hS hp)

variable {U W X Y Z P Q : AlgebraicSpaces B S hS} {u : W ⟶ X} {i : W ⟶ Q} {j : X ⟶ P} {w : Q ⟶ P}
  {p : Q ⟶ Y} {q : P ⟶ Z} {v : Y ⟶ Z} {r : U ⟶ W}
  (sqt : IsPullback u i j w) (sqb : IsPullback w p q v)
  (hjq : IsQcqsHom (j ≫ q)) (hj : IsClosedImmersion B S hS j.hom)
  (hqp : IsProper B S hS q.hom) (hqs : IsSmooth B S hS q.hom)
  (hZN : IsNoetherian B S hS Z.1) (hYN :
    IsNoetherian B S hS Y.1)
  (hvf : IsFlat B S hS v.hom)
  (hr : IsOpenImmersion B S hS r.hom) (hrf : Space.IsPerfect B S hS (r ≫ i ≫ p).hom)

omit hZN in
include sqt sqb hj hqp hqs hYN hr hrf in
/-- Let `f : W ⟶ Y` be the composite of a closed immersion `i : W ⟶ Q` and a smooth proper morphism
`p : Q ⟶ Y`, and let `U` be an open subspace of `W` over which `f` is perfect.  Then `U = W ×_Q V`
for a quasi-compact open subspace `V` of `Q`, and `U ⟶ V` is perfect. -/
theorem exists_isPullback_isPerfect_of_isOpenImmersion :
    ∃ (V : AlgebraicSpaces B S hS) (i' : U ⟶ V) (s : V ⟶ Q), IsPullback r i' i s ∧
      IsOpenImmersion B S hS s.hom ∧ IsNoetherian B S hS V.1 ∧
        Space.IsPerfect B S hS i'.hom := by
  have hi : IsClosedImmersion B S hS i.hom :=
    (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sqt) hj
  have hpp : IsProper B S hS p.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqb hqp
  have hps : IsSmooth B S hS p.hom :=
    (isSmooth_isStableUnderBaseChange B S hS).of_isPullback sqb hqs
  have hQN := BaseChange.isNoetherianSpace_of_isProperHom p hYN hpp
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom i hQN
    (isProper_of_isClosedImmersion B S hS W.2 Q.2 _ hi)
  obtain ⟨V, i', s, sq, hs, hV⟩ :=
    exists_isPullback_isOpenImmersion_of_isClosedImmersion hr hi
      (isQuasiCompactSpace_of_isImmersion_of_isNoetherian B S hS W.2 U.2 hWN
        r.hom
        (isImmersion_of_isOpenImmersion B S hS hr))
  have hsét := isEtale_of_isOpenImmersion B S hS hs
  have hVN : IsNoetherian B S hS V.1 :=
    isNoetherian_of_isOpenImmersion_of_isQuasiCompactSpace B S hS V.2 Q.2 s.hom
      hs hV hQN
  refine ⟨V, i', s, sq, hs, hVN, isPerfect_of_comp_of_isSmooth U.2 V.2 Y.2 i'.hom (s ≫ p).hom
    (isSmooth_comp B S hS V.2 Q.2 Y.2 s.hom p.hom (isSmooth_of_isEtale B S hS Q.2 hsét) hps) ?_⟩
  have h : i'.hom ≫ (s ≫ p).hom = (r ≫ i ≫ p).hom := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, ← sq.w, Category.assoc]
  exact h ▸ hrf

omit hrf in
include sqt sqb hj hqp hYN hr in
/-- `f` restricted to an open subspace is perfect if it has finite Tor-dimension there. -/
theorem isPerfect_of_hasFiniteTorDimension_of_isOpenImmersion
    (hrf : HasFiniteTorDimension (r ≫ i ≫ p)) : Space.IsPerfect B S hS (r ≫ i ≫ p).hom := by
  have hi : IsClosedImmersion B S hS i.hom :=
    (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sqt) hj
  have hip := isProper_of_isClosedImmersion B S hS W.2 Q.2 i.hom hi
  have hpp : IsProper B S hS p.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sqb hqp
  exact isPerfect_of_hasFiniteTorDimension (r ≫ i ≫ p) hYN
    (isLocallyOfFiniteType_comp B S hS U.2 W.2 Y.2 r.hom (i ≫ p).hom
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS
        (isLocallyOfFinitePresentation_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hr)))
      (isLocallyOfFiniteType_comp B S hS W.2 Q.2 Y.2 i.hom p.hom hip.2.1.1 hpp.2.1.1)) hrf

omit hrf in
include hj hqp hqs hZN hr in
/-- **Lemma 6.5** (i), for Noetherian algebraic spaces: let `W = X ×_Z Y` be a cartesian square with
`v : Y ⟶ Z` flat, in which `g : X ⟶ Z` is the composite of a closed immersion `j : X ⟶ P` and a
smooth proper morphism `q : P ⟶ Z`, and let `r : U ⟶ W` be an open subspace on which `f : W ⟶ Y`
has finite Tor-dimension.  Then `Lr^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is an
isomorphism for every `E ∈ D_qc(Z)`.

Source statement: With the conventions of Notation 6.4, assume further that `θ_Z : \bar Z ⟶ Z` is
the identity map `id : Z ⟶ Z`, and that the quasicoherent sheaf `S' = V'` is a finite-rank vector
bundle on `Z`. Then the conclusions of Notation 6.4 (i), (ii) and (iii) are true.

The conclusion (i) is that `u'^*Φ : u'^*u^*g^× ⟶ u'^*f^×v^*` is an isomorphism, for the open
immersion `u' : U ⟶ W` of the set `U` on which `f` has finite Tor-dimension.  The projection of the
projective bundle of a vector bundle is smooth and proper, and `r` may be `u'`.  The set `U` of the
source consists of the points at which `f` has finite Tor-dimension.  Here the bound is asked on
each affine étale chart of `U`; as `f` is pseudo-coherent, the two agree by [Nee23,
Corollary 5.15]. -/
@[paper Nee23 "6.5" "(i), Noetherian algebraic spaces"]
theorem isIso_pullQc_map_upperTimesBaseChange_app_of_isSmooth
    (hrf : HasFiniteTorDimension (r ≫ i ≫ p)) (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((pullQc r).map
      ((upperTimesBaseChange (sqt.paste_vert sqb) hjq hYN.1 hYN.2.1 hvf).app E)) := by
  obtain ⟨V, i', s, sql, hs, hVN, hi'⟩ := exists_isPullback_isPerfect_of_isOpenImmersion sqt sqb
    hj hqp hqs hYN hr
      (isPerfect_of_hasFiniteTorDimension_of_isOpenImmersion sqt sqb hj hqp hYN hr hrf)
  exact isIso_pullQc_map_upperTimesBaseChange_app_of_factorization sqt sqb sql hjq
    (isProper_of_isClosedImmersion B S hS X.2 P.2 j.hom hj) hqp
    (isPerfect_of_isSmooth_of_isPullback sqb hqs) hZN hYN hVN hvf
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hs)) hi' E

omit hrf in
include sqt sqb hj hqp hqs hZN hr in
/-- **Lemma 6.5** (ii), for Noetherian algebraic spaces: in the situation of (i), the functor
`Lr^*f^×Lv^* : D_qc(Z) ⥤ D_qc(U)` respects coproducts.

Source statement: With the conventions of Notation 6.4, assume further that `θ_Z : \bar Z ⟶ Z` is
the identity map `id : Z ⟶ Z`, and that the quasicoherent sheaf `S' = V'` is a finite-rank vector
bundle on `Z`. Then the conclusions of Notation 6.4 (i), (ii) and (iii) are true.

The conclusion (ii) is that the isomorphic functors `u'^*u^*g^× ≅ u'^*f^×v^*` respect
coproducts. -/
@[paper Nee23 "6.5" "(ii), for f^×, Noetherian algebraic spaces"]
theorem preservesCoproducts_pullQc_comp_upperTimes_comp_pullQc_of_isSmooth
    (hrf : HasFiniteTorDimension (r ≫ i ≫ p)) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((pullQc v ⋙ upperTimes (i ≫ p)
      (isQcqsHom_of_isPullback (sqt.paste_vert sqb) hjq hYN.1 hYN.2.1)) ⋙ pullQc r) := by
  obtain ⟨V, i', s, sql, hs, hVN, hi'⟩ := exists_isPullback_isPerfect_of_isOpenImmersion sqt sqb
    hj hqp hqs hYN hr
      (isPerfect_of_hasFiniteTorDimension_of_isOpenImmersion sqt sqb hj hqp hYN hr hrf)
  exact preservesCoproducts_pullQc_comp_upperTimes_comp_pullQc_of_factorization sqt sqb sql hjq
    (isProper_of_isClosedImmersion B S hS X.2 P.2 j.hom hj) hqp
    (isPerfect_of_isSmooth_of_isPullback sqb hqs) hZN hYN hVN
    (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hs)) hi' J

omit hrf in
include sqt sqb hYN hvf hj hqp hqs hZN hr in
/-- **Lemma 6.5** (ii), for Noetherian algebraic spaces: in the situation of (i), the functor
`Lr^*Lu^*g^× : D_qc(Z) ⥤ D_qc(U)` respects coproducts.

Source statement: With the conventions of Notation 6.4, assume further that `θ_Z : \bar Z ⟶ Z` is
the identity map `id : Z ⟶ Z`, and that the quasicoherent sheaf `S' = V'` is a finite-rank vector
bundle on `Z`. Then the conclusions of Notation 6.4 (i), (ii) and (iii) are true.

The conclusion (ii) is that the isomorphic functors `u'^*u^*g^× ≅ u'^*f^×v^*` respect
coproducts. -/
@[paper Nee23 "6.5" "(ii), for g^×, Noetherian algebraic spaces"]
theorem preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isSmooth
    (hrf : HasFiniteTorDimension (r ≫ i ≫ p)) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((upperTimes (j ≫ q) hjq ⋙ pullQc u) ⋙ pullQc r) := by
  have := preservesCoproducts_pullQc_comp_upperTimes_comp_pullQc_of_isSmooth sqt sqb hjq hj hqp
    hqs hZN hYN hr hrf J
  let Φ := Functor.whiskerRight (upperTimesBaseChange (sqt.paste_vert sqb) hjq hYN.1 hYN.2.1 hvf)
    (pullQc r)
  have (E : (AlgebraicSpace.Dqc Z).FullSubcategory) : IsIso (Φ.app E) :=
    isIso_pullQc_map_upperTimesBaseChange_app_of_isSmooth sqt sqb hjq hj hqp hqs hZN hYN
      hvf hr hrf E
  have : IsIso Φ := NatIso.isIso_of_isIso_app Φ
  exact preservesColimitsOfShape_of_natIso (asIso Φ).symm

end FiniteTorDimension

end DCAG.Duality
