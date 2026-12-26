/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.TorLocus.Pasting

/-!
# Coproducts and `g^×` for a morphism that factors through a proper perfect one

Let `g : W ⟶ Y` be the composite of a proper morphism `i : W ⟶ P` and a proper perfect morphism
`p : P ⟶ Y` of Noetherian algebraic spaces, for instance of a closed immersion into the projective
bundle of a vector bundle and its projection.  Let `s : V ⟶ P` be flat, for instance the inclusion
of an open subspace, `U = W ×_P V` with projections `r : U ⟶ W` and `i' : U ⟶ V`, and suppose that
`i'` is perfect.  Then `Lr^* ∘ g^× : D_qc(Y) ⥤ D_qc(U)` respects coproducts.

It is isomorphic to `i'^× ∘ Ls^* ∘ p^×` by the base change map of the square
(`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`).  The functor `Ls^*` is a left adjoint,
and `p^×` and `i'^×` respect coproducts since `Rp_*` and `Ri'_*` preserve compact objects.

## Main results

* `preservesCoproducts_upperTimes_of_isProper_of_isPerfect`: `g^×` respects coproducts for `g`
  proper and perfect with Noetherian target.
* `preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect`: the statement above
  ([Nee23, Lemma 6.5 (ii)] for `v = id`).

## Implementation notes

That `i'` has finite Tor-dimension is expressed by `Space.IsPerfect`; the two agree for morphisms of
finite type of locally Noetherian spaces ([Stacks, Tag 0687]).

## References

* [Nee23, Corollary 5.18, Lemma 6.5]
* [Stacks, Tags 0687, 09IY, 09M8 and 0E4U]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `Lf^* : D_qc(Y) ⥤ D_qc(X)` respects coproducts, being a left adjoint, for `f` quasi-compact
and quasi-separated. -/
theorem preservesCoproducts_pullQc {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (pullQc f) :=
  have := (quasicoherentDerivedModuleAdjunction B S hS f hfqc hfqs).leftAdjoint_preservesColimits
  (inferInstance : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback f))

/-- **`g^×` respects coproducts for `g` proper and perfect** ([Nee23, Corollary 5.18 (iii)]):
for `g : X ⟶ Y` proper and perfect with `Y` Noetherian, `Rg_*` carries a compact generator `M`
of `D_qc(X)` (Stacks 09IY) to a perfect, hence compact, object (Stacks 0E4U, 09M8), so its right
adjoint `g^×` respects coproducts. -/
theorem preservesCoproducts_upperTimes_of_isProper_of_isPerfect {X Y : AlgebraicSpaces B S hS}
    (g : X ⟶ Y) (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom)
    (hgperf : Space.IsPerfect B S hS g.hom) (hYN : IsNoetherian B S hS B.contains_terminal Y.1)
    (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg) := by
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS B.contains_terminal X hg.srcQc
      hg.srcQs
  have hM := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs M).1 hMc
  have hgM := isPerfect_derivedModulePushforward_of_isProper B S hS B.contains_terminal g hYN hgperf
    hgp M.obj hM
  rw [totalRightDerived_modulePushforward_eq] at hgM
  have hgMc := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hYN.1 hYN.2.1
    ((pushQc g hg.qc hg.qs).obj M)).2 hgM
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS Y.1 Y.2
  let adj : quasicoherentDerivedPushforward B S hS g hg.qc hg.qs ⊣
      (upperTimes g hg : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
        Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) := upperTimesAdj g hg
  have := adj.right_adjoint_additive
  have h := CategoryTheory.Pretriangulated.preservesCoproducts_of_isCompactObject_map
    adj M hMgen hMc hgMc J
  exact h

variable {U W P V Y : AlgebraicSpaces B S hS} {r : U ⟶ W} {i' : U ⟶ V} {i : W ⟶ P}
  {s : V ⟶ P}

/-- **Lemma 6.5** (ii) for `v = id`, for Noetherian algebraic spaces: for `i : W ⟶ P` and
`p : P ⟶ Y` proper, `p` perfect, a cartesian square `U = W ×_P V` with `s : V ⟶ P` flat and
`i' : U ⟶ V` perfect, the functor `Lr^* ∘ (p ∘ i)^× : D_qc(Y) ⥤ D_qc(U)` respects coproducts.

Source statement: With the conventions of Notation 6.4, assume further that `θ_Z : \bar Z ⟶ Z` is
the identity map `id : Z ⟶ Z`, and that the quasicoherent sheaf `S' = V'` is a finite-rank vector
bundle on `Z`. Then the conclusions of Notation 6.4 (i), (ii) and (iii) are true.

The conclusion (ii) is that the isomorphic functors `u'^*u^*g^× ≅ u'^*f^×v^*` respect coproducts.
Here `v` is the identity, `i` is any proper morphism, where the source has a closed immersion into
the projective bundle of a vector bundle, and `p` is any proper perfect morphism, where the source
has the projection of the bundle. -/
@[paper Nee23 "6.5" "(ii), for v = id and g = p ∘ i with p proper and perfect"]
theorem preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect (sq : IsPullback r i' i s)
    (p : P ⟶ Y) (hi : IsQcqsHom i) (hp : IsQcqsHom p) (hip : IsQcqsHom (i ≫ p))
    (hip' : IsProper B S hS i.hom) (hpp : IsProper B S hS p.hom)
    (hWN : IsNoetherian B S hS B.contains_terminal W.1) (hPN :
      IsNoetherian B S hS B.contains_terminal P.1)
    (hVN : IsNoetherian B S hS B.contains_terminal V.1) (hYN :
      IsNoetherian B S hS B.contains_terminal Y.1)
    (hsf : IsFlat B S hS s.hom) (hpperf : Space.IsPerfect B S hS p.hom)
    (hi'perf : Space.IsPerfect B S hS i'.hom) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes (i ≫ p) hip ⋙ pullQc r) := by
  have hi'p : IsProper B S hS i'.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hip'
  have hi' : IsQcqsHom i' := isQcqsHom_of_isPullback sq hi hVN.1 hVN.2.1
  have hsqc : IsQuasiCompact B S hS s.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal P.2 hPN.2.1 hVN.1 s.hom
  have hsqs : IsQuasiSeparated B S hS s.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal V.2 hVN.2.1
      s.hom
  have : ∀ E, IsIso ((upperTimesBaseChange sq hi hVN.1 hVN.2.1 hsf).app E) := fun E ↦
    isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sq hi hip' hWN hPN hVN hsf hi'perf E
  have : IsIso (upperTimesBaseChange sq hi hVN.1 hVN.2.1 hsf) := NatIso.isIso_of_isIso_app _
  have e : upperTimes (i ≫ p) hip ⋙ pullQc r ≅ upperTimes p hp ⋙ (pullQc s ⋙ upperTimes i' hi') :=
    Functor.isoWhiskerRight (upperTimesCompIso i p hi hp hip) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (asIso (upperTimesBaseChange sq hi hVN.1 hVN.2.1 hsf))
  have := preservesCoproducts_upperTimes_of_isProper_of_isPerfect p hp hpp hpperf hYN J
  have := preservesCoproducts_pullQc s hsqc hsqs J
  have := preservesCoproducts_upperTimes_of_isProper_of_isPerfect i' hi' hi'p hi'perf hVN J
  exact preservesColimitsOfShape_of_natIso e.symm

end FourierMukai.Duality

#print axioms
  FourierMukai.Duality.preservesCoproducts_upperTimes_of_isProper_of_isPerfect
#print axioms
  FourierMukai.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isPerfect
