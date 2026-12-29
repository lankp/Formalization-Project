/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriek
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.CoproductDescent
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.FlatDirectImage
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.Localizing
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ProjectiveFactorization
public import TriangulatedCategories.Generation.CoproductComparison
public import TriangulatedCategories.IsIsoMap

/-!
# Base change for `(-)^×` through the compactifications of a chart

Let `W = X ×_Z Y` be a cartesian square of Noetherian algebraic spaces with `v : Y ⟶ Z` flat and
`g : X ⟶ Z` proper.  Let `g' : X₂ ⟶ X₁` be a proper morphism of algebraic spaces with proper
morphisms `q' : X₂ ⟶ X` and `q : X₁ ⟶ Z` such that `q ∘ g' = g ∘ q'`, and let all of this be pulled
back along `v`:
```
W₂ --u₂--> X₂         W₂ --u₂--> X₂
|p'  (1)   |q'        |f'  (3)   |g'
v          v          v          v
W --u----> X          W₁ --u₁--> X₁
|f   (0)   |g         |p   (4)   |q
v          v          v          v
Y --v----> Z          Y --v----> Z
```
Let `r : U ⟶ W₂` be such that `f' ∘ r` is flat and `U = W₂ ×_{W₁} U` (square (2)).  This file
deduces the base change theorem for the square (0) over `p' ∘ r` from the squares (1) and (4): the
diagram argument in the proof of [Nee23, Theorem 6.10], where `X₂` and `X₁` are compactifications of
a chart of `X` over `X` and over `Z`.

## Main results

* `isIso_pullQc_comp_map_upperTimesBaseChange_app`: `L(p' ∘ r)^*` of the base change map
  `Lu^*g^× ⟶ f^×Lv^*` is an isomorphism;
* `preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_comp`: `L(p' ∘ r)^*Lu^*g^×` respects
  coproducts.

## Implementation notes

The hypotheses on the squares (1) and (4) are the conclusions of [Nee23, Proposition 6.8] for them
and for the trivial square of `p'`.  The two factorizations of the base change map of the outer
rectangle are [Stacks, Tag 0E5E]; the square (3) is treated by [Nee23, Lemma 6.2] and the square (2)
by [Nee23, Lemma 5.20].

## References

* [Nee23, Theorem 6.10]
* [Stacks, Tag 0E5E]

## Tags

Grothendieck duality, base change, coproducts, compactification, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Paste

variable {W X Y Z P Q : AlgebraicSpaces B S hS} {u : W ⟶ X} {i : W ⟶ Q} {j : X ⟶ P} {w : Q ⟶ P}
  {p : Q ⟶ Y} {q : P ⟶ Z} {v : Y ⟶ Z}

/-- A functor `F` inverts `a ≫ b ≫ c ≫ d`, with `a` and `d` isomorphisms, if and only if
`F(b) ≫ F(c)` is an isomorphism. -/
private theorem isIso_map_comp₄_iff {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X₁ X₂ X₃ X₄ X₅ : C} {a : X₁ ⟶ X₂} (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) {d : X₄ ⟶ X₅} (ha : IsIso a)
    (hd : IsIso d) : IsIso (F.map (a ≫ b ≫ c ≫ d)) ↔ IsIso (F.map b ≫ F.map c) := by
  rw [F.map_comp, F.map_comp, F.map_comp, isIso_comp_left_iff, ← Category.assoc,
    isIso_comp_right_iff]

/-- **The base change map of two vertically composed squares** ([Stacks, Tag 0E5E]): a functor
inverts the base change map of the composite of `W = X ×_P Q` and `Q = P ×_Z Y` at `E` if and only
if it inverts the composite of the base change map of the upper square at `q^×E` and of `i^×` of
that of the lower square at `E`. -/
theorem isIso_map_upperTimesBaseChange_app_paste_vert_iff {C : Type*} [Category* C]
    (F : (AlgebraicSpace.Dqc W).FullSubcategory ⥤ C) (sqt : IsPullback u i j w)
    (sqb : IsPullback w p q v) (hj : IsQcqsHom j) (hq : IsQcqsHom q)
    (hjq : IsQcqsHom (j ≫ q)) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hvf : Space.IsFlat B S hS v.hom)
    (hwf : Space.IsFlat B S hS w.hom) (hQqc : IsQuasiCompactSpace B S hS Q.1)
    (hQqs : IsQuasiSeparatedSpace Q) (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso (F.map ((upperTimesBaseChange (sqt.paste_vert sqb) hjq hYqc hYqs hvf).app E)) ↔
      IsIso (F.map ((upperTimesBaseChange sqt hj hQqc hQqs hwf).app ((upperTimes q hq).obj E)) ≫
        F.map ((upperTimes i (isQcqsHom_of_isPullback sqt hj hQqc hQqs)).map
          ((upperTimesBaseChange sqb hq hYqc hYqs hvf).app E))) := by
  have h := quasicoherentDerivedRightAdjointBaseChangeMap_vertical B.contains_terminal sqt sqb
    hj.srcQc hj.srcQs
    hq.srcQc hq.srcQs hq.tgtQs hQqc hQqs hYqc hYqs (torIndependent_of_isFlat j hwf)
    (torIndependent_of_isFlat q hvf) E
  simp only [upperTimesBaseChange_eq]
  exact (iff_of_eq (congrArg (fun φ ↦ IsIso (F.map φ)) h)).trans (isIso_map_comp₄_iff F _ _
    (@Functor.map_isIso _ _ _ _ _ _ (pullQc u) _ (NatIso.inv_app_isIso _ E))
    (NatIso.hom_app_isIso _ _))

/-- For equal vertical morphisms `f = f'` and `g = g'`, a functor inverts the base change map of the
one square at `E` if and only if it inverts that of the other. -/
theorem isIso_map_upperTimesBaseChange_app_congr {C : Type*} [Category* C]
    (F : (AlgebraicSpace.Dqc W).FullSubcategory ⥤ C) {f f' : W ⟶ Y} {g g' : X ⟶ Z} (hf : f = f')
    (hg : g = g') (sq : IsPullback u f g v) (sq' : IsPullback u f' g' v) (hgq : IsQcqsHom g)
    (hgq' : IsQcqsHom g') (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hvf : Space.IsFlat B S hS v.hom)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso (F.map ((upperTimesBaseChange sq hgq hYqc hYqs hvf).app E)) ↔
      IsIso (F.map ((upperTimesBaseChange sq' hgq' hYqc hYqs hvf).app E)) := by
  subst hf hg
  rfl

end Paste

section Open

/-- For a proper morphism `f : W ⟶ Q` of Noetherian algebraic spaces and a flat morphism `ε : U ⟶ Q`
such that `W ×_Q U = U`, the functor `f^×` restricted to `U` is `Lε^*`: the base change map of the
square, whose left side is the identity ([Nee23, Lemma 5.20]). -/
def upperTimesCompPullQcIsoOfIsPullback {U W Q : AlgebraicSpaces B S hS} {r : U ⟶ W} {f : W ⟶ Q}
    {ε : U ⟶ Q} (sq : IsPullback r (𝟙 U) f ε) (hf : IsQcqsHom f)
    (hfp : Space.IsProper B S hS f.hom) (hWN : Space.IsNoetherian B S hS B.contains_terminal W.1)
    (hQN : Space.IsNoetherian B S hS B.contains_terminal Q.1)
    (hUN : Space.IsNoetherian B S hS B.contains_terminal U.1)
    (hε : Space.IsFlat B S hS ε.hom) : upperTimes f hf ⋙ pullQc r ≅ pullQc ε :=
  have := fun E ↦ isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sq hf hfp hWN hQN hUN hε
    (isPerfect_of_isIso (𝟙 U)) E
  have : IsIso (upperTimesBaseChange sq hf hUN.1 hUN.2.1 hε) := NatIso.isIso_of_isIso_app _
  asIso (upperTimesBaseChange sq hf hUN.1 hUN.2.1 hε) ≪≫
    Functor.isoWhiskerLeft _ (DCAG.Duality.upperTimesIsoPullQc (𝟙 U) _
      (isOpenImmersion_of_isIso B S hS (𝟙 U.1))
      (by rw [ObjectProperty.FullSubcategory.id_hom, pointsMap_id, Set.range_id]
          exact isClosed_univ) ≪≫ pullQcIdIso U) ≪≫ Functor.rightUnitor _

end Open

section Squares

variable {U W X Y Z X₂ X₁ W₂ W₁ : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
  {v : Y ⟶ Z} {g' : X₂ ⟶ X₁} {q : X₁ ⟶ Z} {q' : X₂ ⟶ X} {u₂ : W₂ ⟶ X₂} {u₁ : W₁ ⟶ X₁} {f' : W₂ ⟶ W₁}
  {p : W₁ ⟶ Y} {p' : W₂ ⟶ W} {r : U ⟶ W₂}
  (sq : IsPullback u f g v) (sq₁ : IsPullback u₂ p' q' u) (sq₃ : IsPullback u₂ f' g' u₁)
  (sq₄ : IsPullback u₁ p q v) (sq₂ : IsPullback r (𝟙 U) f' (r ≫ f'))
  (hc : g' ≫ q = q' ≫ g) (hc' : f' ≫ p = p' ≫ f)
  (hgp : Space.IsProper B S hS g.hom) (hg'p : Space.IsProper B S hS g'.hom)
  (hqp : Space.IsProper B S hS q.hom) (hq'p : Space.IsProper B S hS q'.hom)
  (hXN : Space.IsNoetherian B S hS B.contains_terminal X.1)
  (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
  (hYN : Space.IsNoetherian B S hS B.contains_terminal Y.1)
  (hUN : Space.IsNoetherian B S hS B.contains_terminal U.1)
  (hvf : Space.IsFlat B S hS v.hom) (hrf : Space.IsFlat B S hS (r ≫ f').hom)
  (hg : IsQcqsHom g) (hg' : IsQcqsHom g') (hq : IsQcqsHom q) (hq' : IsQcqsHom q')
  (hf : IsQcqsHom f) (hf' : IsQcqsHom f') (hp : IsQcqsHom p) (hp' : IsQcqsHom p')
  (huf : Space.IsFlat B S hS u.hom) (hu₁f : Space.IsFlat B S hS u₁.hom)
  (hWN : Space.IsNoetherian B S hS B.contains_terminal W.1)
  (hW₁N : Space.IsNoetherian B S hS B.contains_terminal W₁.1)

include sq₃ hc hc' in
/-- The two factorizations of the outer rectangle: `Lr^*p'^×` inverts the base change map of the
square (0) at `E` if `Lr^*` inverts those of the squares (1) at `g^×E` and (3) at `q^×E`, and
`Lr^*f'^×` that of the square (4) at `E`. -/
theorem isIso_pullQc_map_upperTimes_map_upperTimesBaseChange_app
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (h₁ : IsIso ((pullQc r).map ((upperTimesBaseChange sq₁ hq' hWN.1 hWN.2.1 huf).app
      ((upperTimes g hg).obj E))))
    (h₃ : IsIso ((pullQc r).map ((upperTimesBaseChange sq₃ hg' hW₁N.1 hW₁N.2.1 hu₁f).app
      ((upperTimes q hq).obj E))))
    (h₄ : IsIso ((pullQc r).map ((upperTimes f' hf').map
      ((upperTimesBaseChange sq₄ hq hYN.1 hYN.2.1 hvf).app E)))) :
    IsIso ((pullQc r).map ((upperTimes p' hp').map
      ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E))) := by
  have hg'q : IsQcqsHom (g' ≫ q) := isQcqsHom_of_qcqs _ hg'.srcQc hg'.srcQs hq.tgtQs
  have hq'g : IsQcqsHom (q' ≫ g) := hc ▸ hg'q
  have h := (isIso_map_upperTimesBaseChange_app_paste_vert_iff (pullQc r) sq₃ sq₄ hg' hq hg'q hYN.1
    hYN.2.1 hvf hu₁f hW₁N.1 hW₁N.2.1 E).2 (IsIso.comp_isIso' h₃ h₄)
  have h' := (isIso_map_upperTimesBaseChange_app_congr (pullQc r) hc' hc (sq₃.paste_vert sq₄)
    (sq₁.paste_vert sq) hg'q hq'g hYN.1 hYN.2.1 hvf E).1 h
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₁
    ((isIso_map_upperTimesBaseChange_app_paste_vert_iff (pullQc r) sq₁ sq hq' hg hq'g hYN.1
      hYN.2.1 hvf huf hWN.1 hWN.2.1 E).1 h')

/-- `Lr^*p'^×` and `L(p' ∘ r)^*` invert the same morphisms if they kill the same objects. -/
theorem isIso_pullQc_map_upperTimes_map_iff
    (hrq : IsQcqsHom r) (hK : ∀ K, IsZero ((pullQc r).obj ((upperTimes p' hp').obj K)) ↔
      IsZero ((pullQc r).obj ((pullQc p').obj K)))
    {K L : (AlgebraicSpace.Dqc W).FullSubcategory} (φ : K ⟶ L) :
    IsIso ((pullQc r).map ((upperTimes p' hp').map φ)) ↔ IsIso ((pullQc (r ≫ p')).map φ) := by
  have : (quasicoherentDerivedRightAdjoint B.contains_terminal p' hp'.srcQc hp'.srcQs
    hp'.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction B.contains_terminal p' hp'.srcQc hp'.srcQs
      hp'.tgtQs).isTriangulated_rightAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS p' hp'.qc hp'.qs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS r hrq.qc hrq.qs).isTriangulated_leftAdjoint
  exact (Functor.isIso_map_iff_of_isZero_iff
    (quasicoherentDerivedRightAdjoint B.contains_terminal p' hp'.srcQc hp'.srcQs hp'.tgtQs ⋙
      quasicoherentDerivedModulePullback r)
    (quasicoherentDerivedModulePullback p' ⋙ quasicoherentDerivedModulePullback r) hK φ).trans
      (NatIso.isIso_map_iff (quasicoherentDerivedModulePullbackCompIso r p') φ)

variable (h₁ : ∀ K, IsIso ((pullQc r).map ((upperTimesBaseChange sq₁ hq' hWN.1 hWN.2.1 huf).app K)))
  (h₄ : ∀ E, IsIso ((pullQc (r ≫ f')).map ((upperTimesBaseChange sq₄ hq hYN.1 hYN.2.1 hvf).app E)))
  (hK : ∀ K, IsZero ((pullQc r).obj ((upperTimes p' hp').obj K)) ↔
    IsZero ((pullQc r).obj ((pullQc p').obj K)))

include sq₂ hg'p hZN hqp hUN hrf in
/-- The base change map of the square (3) is an isomorphism over `U` ([Nee23, Lemma 6.2] for the
square (2)). -/
theorem isIso_pullQc_map_upperTimesBaseChange_app_of_isPullback_id
    (K : (AlgebraicSpace.Dqc X₁).FullSubcategory) :
    IsIso ((pullQc r).map ((upperTimesBaseChange sq₃ hg' hW₁N.1 hW₁N.2.1 hu₁f).app K)) :=
  have hX₁N := BaseChange.isNoetherianSpace_of_isProperHom q hZN hqp
  isIso_pullQc_map_upperTimesBaseChange_app sq₃ sq₂ hg' hg'p
    (BaseChange.isNoetherianSpace_of_isProperHom g' hX₁N hg'p) hX₁N hW₁N hUN hu₁f hrf
    (isPerfect_of_isIso (𝟙 U)) K

include sq₁ sq₃ sq₄ sq₂ hc hc' hg'p hqp hZN hUN hrf hg' h₁ h₄ hK hf' hu₁f hW₁N in
/-- **The base change map through compactifications** (the diagram argument of [Nee23,
Theorem 6.10]): if the base change map of the square (1) is inverted by `Lr^*` and that of the
square (4) by `L(f' ∘ r)^*`, and if `Lr^*p'^×` and `Lr^*Lp'^*` kill the same objects, then `L(p' ∘
r)^*` inverts the base change map `Lu^*g^×E ⟶ f^×Lv^*E` of the square (0). -/
theorem isIso_pullQc_comp_map_upperTimesBaseChange_app
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((pullQc (r ≫ p')).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E)) := by
  have hW₂N := BaseChange.isNoetherianSpace_of_isProperHom f' hW₁N
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq₃ hg'p)
  refine (isIso_pullQc_map_upperTimes_map_iff hp'
    (isQcqsHom_of_qcqs r hUN.1 hUN.2.1 hf'.srcQs) hK _).1 ?_
  refine isIso_pullQc_map_upperTimes_map_upperTimesBaseChange_app sq sq₁ sq₃ sq₄ hc hc' hYN hvf hg
    hg' hq hq' hf' hp' huf hu₁f hWN hW₁N E (h₁ _)
    (isIso_pullQc_map_upperTimesBaseChange_app_of_isPullback_id sq₃ sq₂ hg'p hqp hZN hUN hrf hg'
      hu₁f hW₁N _) ?_
  exact (NatIso.isIso_map_iff (upperTimesCompPullQcIsoOfIsPullback sq₂ hf'
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq₃ hg'p) hW₂N hW₁N hUN hrf) _).2
      (h₄ E)

/-- The functor `Lr^*p'^×Lu^*g^×` is `L(f' ∘ r)^*Lu₁^*q^×`, by the base change maps of the squares
(1) and (3), which are isomorphisms over `U`, and by `q'^×g^× ≅ g'^×q^×`. -/
def upperTimesCompPullQcCompIso
    (h₁ : IsIso (Functor.whiskerRight (upperTimesBaseChange sq₁ hq' hWN.1 hWN.2.1 huf) (pullQc r)))
    (h₃ : IsIso (Functor.whiskerRight (upperTimesBaseChange sq₃ hg' hW₁N.1 hW₁N.2.1 hu₁f)
      (pullQc r)))
    (e : upperTimes f' hf' ⋙ pullQc r ≅ pullQc (r ≫ f')) :
    (upperTimes g hg ⋙ pullQc u) ⋙ upperTimes p' hp' ⋙ pullQc r ≅
      (upperTimes q hq ⋙ pullQc u₁) ⋙ pullQc (r ≫ f') :=
  have hg'q : IsQcqsHom (g' ≫ q) := isQcqsHom_of_qcqs _ hg'.srcQc hg'.srcQs hq.tgtQs
  have hq'g : IsQcqsHom (q' ≫ g) := isQcqsHom_of_qcqs _ hq'.srcQc hq'.srcQs hg.tgtQs
  calc (upperTimes g hg ⋙ pullQc u) ⋙ upperTimes p' hp' ⋙ pullQc r
    _ ≅ upperTimes g hg ⋙ (pullQc u ⋙ upperTimes p' hp') ⋙ pullQc r := Iso.refl _
    _ ≅ upperTimes g hg ⋙ (upperTimes q' hq' ⋙ pullQc u₂) ⋙ pullQc r :=
      Functor.isoWhiskerLeft _ (@asIso _ _ _ _ _ h₁).symm
    _ ≅ (upperTimes g hg ⋙ upperTimes q' hq') ⋙ pullQc u₂ ⋙ pullQc r := Iso.refl _
    _ ≅ (upperTimes q hq ⋙ upperTimes g' hg') ⋙ pullQc u₂ ⋙ pullQc r :=
      Functor.isoWhiskerRight ((upperTimesCompIso q' g hq' hg hq'g).symm ≪≫
        upperTimesCongr hc.symm hq'g hg'q ≪≫ upperTimesCompIso g' q hg' hq hg'q) _
    _ ≅ upperTimes q hq ⋙ (upperTimes g' hg' ⋙ pullQc u₂) ⋙ pullQc r := Iso.refl _
    _ ≅ upperTimes q hq ⋙ (pullQc u₁ ⋙ upperTimes f' hf') ⋙ pullQc r :=
      Functor.isoWhiskerLeft _ (@asIso _ _ _ _ _ h₃)
    _ ≅ (upperTimes q hq ⋙ pullQc u₁) ⋙ upperTimes f' hf' ⋙ pullQc r := Iso.refl _
    _ ≅ (upperTimes q hq ⋙ pullQc u₁) ⋙ pullQc (r ≫ f') := Functor.isoWhiskerLeft _ e

omit h₄ in
include sq₁ sq₃ sq₂ hc hg'p hqp hZN hUN hrf hg' h₁ hK hf' hu₁f hW₁N in
/-- **Coproducts through compactifications** (the diagram argument of [Nee23, Theorem 6.10]): if
`Lr^*Lu₂^*q'^×` and `L(f' ∘ r)^*Lu₁^*q^×` respect coproducts, the base change map of the square (1)
is inverted by `Lr^*`, and `Lr^*p'^×` and `Lr^*Lp'^*` kill the same objects, then `L(p' ∘
r)^*Lu^*g^×` respects coproducts. -/
theorem preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_comp (J : Type u)
    (hc₁ : PreservesColimitsOfShape (Discrete J) ((upperTimes q' hq' ⋙ pullQc u₂) ⋙ pullQc r))
    (hc₄ : PreservesColimitsOfShape (Discrete J)
      ((upperTimes q hq ⋙ pullQc u₁) ⋙ pullQc (r ≫ f'))) :
    PreservesColimitsOfShape (Discrete J)
      ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc (r ≫ p')) := by
  have hf'p := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq₃ hg'p
  have hW₂N := BaseChange.isNoetherianSpace_of_isProperHom f' hW₁N hf'p
  have h₁' : IsIso (Functor.whiskerRight (upperTimesBaseChange sq₁ hq' hWN.1 hWN.2.1 huf)
      (pullQc r)) := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h₁
  have h₃' : IsIso (Functor.whiskerRight (upperTimesBaseChange sq₃ hg' hW₁N.1 hW₁N.2.1 hu₁f)
      (pullQc r)) := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _
        (isIso_pullQc_map_upperTimesBaseChange_app_of_isPullback_id sq₃ sq₂ hg'p hqp hZN hUN hrf hg'
          hu₁f hW₁N)
  have hrq := isQcqsHom_of_qcqs r hUN.1 hUN.2.1 hf'.srcQs
  have hrp := isQcqsHom_of_qcqs (r ≫ p') hUN.1 hUN.2.1 hp'.tgtQs
  have huq := isQcqsHom_of_qcqs u hWN.1 hWN.2.1 hg.srcQs
  have h₅ := preservesCoproducts_pullQc u huq.qc huq.qs J
  have h₆ := preservesCoproducts_pullQc (r ≫ p') hrp.qc hrp.qs J
  have h₇ : PreservesColimitsOfShape (Discrete J) (pullQc u ⋙ upperTimes p' hp' ⋙ pullQc r) :=
    preservesColimitsOfShape_of_natIso (@asIso _ _ _ _ _ h₁')
  have h₈ : PreservesColimitsOfShape (Discrete J)
      ((upperTimes g hg ⋙ pullQc u) ⋙ upperTimes p' hp' ⋙ pullQc r) :=
    preservesColimitsOfShape_of_natIso (upperTimesCompPullQcCompIso sq₁ sq₃ hc hg hg' hq hq' hf' hp'
      huf hu₁f hWN hW₁N h₁' h₃'
      (upperTimesCompPullQcIsoOfIsPullback sq₂ hf' hf'p hW₂N hW₁N hUN hrf)).symm
  exact @preservesColimitsOfShape_comp_of_isIso_map_imp
    (QcohDerived B S hS Z).FullSubcategory (QcohDerived B S hS X).FullSubcategory
    (QcohDerived B S hS W).FullSubcategory (QcohDerived B S hS U).FullSubcategory
    (QcohDerived B S hS U).FullSubcategory
    _ _ _ _ _ J inferInstance inferInstance inferInstance inferInstance inferInstance
    (upperTimes g hg) (pullQc u) (pullQc (r ≫ p')) (upperTimes p' hp' ⋙ pullQc r) h₅ h₆ h₇ h₈
    fun φ h ↦ (isIso_pullQc_map_upperTimes_map_iff hp' hrq hK φ).1 h

end Squares

section Descent

variable {U V W₀ W : AlgebraicSpaces B S hS} (s : U ⟶ W₀) (ι : W₀ ⟶ W)
  (hsf : Space.IsFlat B S hS s.hom) (hss : IsSurjective B S hS s.hom) (hsq : IsQcqsHom s)

include hsf hss in
/-- A morphism of `D_qc(W)` inverted by `L(ι ∘ s)^*`, for `s : U ⟶ W₀` flat and surjective, is
inverted by `Lρ^*` for every `ρ : V ⟶ W` which factors through `ι : W₀ ⟶ W`. -/
theorem isIso_pullQc_comp_map_of_isFlat_of_isSurjective (ρ : V ⟶ W₀)
    {K L : (AlgebraicSpace.Dqc W).FullSubcategory} (φ : K ⟶ L)
    (h : IsIso ((pullQc (s ≫ ι)).map φ)) : IsIso ((pullQc (ρ ≫ ι)).map φ) := by
  have := reflectsIsomorphisms_pullQc s hsf hss
  have h₁ : IsIso ((pullQc s).map ((pullQc ι).map φ)) :=
    (NatIso.isIso_map_iff (quasicoherentDerivedModulePullbackCompIso s ι) φ).2 h
  have h₂ := isIso_of_reflects_iso ((pullQc ι).map φ) (pullQc s)
  exact (NatIso.isIso_map_iff (quasicoherentDerivedModulePullbackCompIso ρ ι) φ).1
    (@Functor.map_isIso _ _ _ _ _ _ (pullQc ρ) _ h₂)

include hsf hss hsq in
/-- If `F ⋙ L(ι ∘ s)^*` respects coproducts, for `s : U ⟶ W₀` flat and surjective, so does
`F ⋙ Lρ^*` for every `ρ : V ⟶ W` which factors through `ι : W₀ ⟶ W`. -/
theorem preservesCoproducts_comp_pullQc_comp_of_isFlat_of_isSurjective (ρ : V ⟶ W₀)
    (hρ : IsQcqsHom ρ) {𝒯 : Type*} [Category* 𝒯] (F : 𝒯 ⥤ (AlgebraicSpace.Dqc W).FullSubcategory)
    (J : Type u) (h : PreservesColimitsOfShape (Discrete J) (F ⋙ pullQc (s ≫ ι))) :
    PreservesColimitsOfShape (Discrete J) (F ⋙ pullQc (ρ ≫ ι)) := by
  have h₁ : PreservesColimitsOfShape (Discrete J) ((F ⋙ pullQc ι) ⋙ pullQc s) :=
    @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
      (Functor.isoWhiskerLeft F (quasicoherentDerivedModulePullbackCompIso s ι)).symm h
  have h₂ := preservesCoproducts_of_comp_pullQc s hsf hss hsq.qc hsq.qs J h₁
  have h₃ := preservesCoproducts_pullQc ρ hρ.qc hρ.qs J
  have h₄ : PreservesColimitsOfShape (Discrete J) ((F ⋙ pullQc ι) ⋙ pullQc ρ) := inferInstance
  exact @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
    (Functor.isoWhiskerLeft F (quasicoherentDerivedModulePullbackCompIso ρ ι)) h₄

end Descent

end DCAG.Duality
