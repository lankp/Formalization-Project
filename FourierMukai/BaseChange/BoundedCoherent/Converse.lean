/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Coherent.Permanence
public import FourierMukai.AlgebraicSpace.InternalHom.Pullback
public import FourierMukai.BaseChange.BoundedCoherent.Preservation
public import FourierMukai.BaseChange.Properness.CoherentTestObjects
public import FourierMukai.Perfectness.Characterization
public import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.CompactGenerator
public import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.NonVacuity
public import FourierMukai.Statements.Notions
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Proposition 6.8, (2) ⇒ (1), from Theorem 1.3 and Lemmas 5.4 and 6.1

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Proposition 6.8** (`prop:preservation_of_dbcoh`), (2) ⇒ (1): for `S` Noetherian, `f_i : Y_i ⟶ S`
proper and `E ∈ D_qc(Y₁ ×_S Y₂)` pseudo-coherent, if `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` then `E` is
`p₁`-perfect.

## Main results

* `isRelativelyPerfect_of_transformOver_preserves_dbCoh`: Proposition 6.8, (2) ⇒ (1).
* `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`: Proposition 6.8.

## Implementation notes

### Results used

`isRelativelyPerfect_of_transformOver_preserves_dbCoh` is proved from two results of GL26:

* Theorem 1.3 (`thm:stacky_all_coincide`, `BaseChange.isRelativelyPerfect_tfae`), used for
  (2) ⇒ (1): `p₁`-perfectness may be tested on `A ∈ D^b_coh(Y₁)`;
* Lemma 5.4 (`lem:neeman2023cor5_10`, `RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj`): the box
  product of compact generators is a compact generator.

Lemma 6.1 (`lem:boundedness_via_coaisle`) for `Z = |X|`, used on `Y₂` and on `Y₁ ×_S Y₂`, is
`exists_isGE_iff_forall_shift_hom_eq_zero`
(`FourierMukai/BaseChange/BoundedCoherent/GeneratorBoundedBelow.lean`), from
`BaseChange.exists_isGE_iff_hom_shift_eq_zero`.
`isRelativelyPerfect_iff_transformOver_preserves_dbCoh` is Proposition 6.8 as stated, from
`transformOver_preserves_dbCoh_of_isRelativelyPerfect` ((1) ⇒ (2)) and
`isRelativelyPerfect_of_transformOver_preserves_dbCoh` ((2) ⇒ (1)).

### Proof

Let `G_i` be compact generators of `D_qc(Y_i)` and `A ∈ D^b_coh(Y₁)`; put `K = Lp₁^*G₁` and
`M = E ⊗^L Lp₁^*A`, which is pseudo-coherent (Stacks 09J9), hence bounded above.
For every `t`,
`Hom((Lp₁^*G₁ ⊗^L Lp₂^*G₂)[t], M) ≅ Hom(G₂[t], R(p₂)_* R𝓗om(K, M))` (`boxHomEquiv`: symmetry of
`⊗^L`, tensor/hom, `Lp₂^* ⊣ R(p₂)_*`), and
`R𝓗om(K, M) ≅ M ⊗^L K^∨ ≅ Lp₁^*(G₁^∨ ⊗^L A) ⊗^L E` (`sheafHomPullIso`: Stacks 08JJ, Lemma 2.16
(1) in the form `Lp₁^*(G₁^∨) ≅ (Lp₁^*G₁)^∨`, `dualPullIso`, and 07A4), so that
`R(p₂)_* R𝓗om(K, M) ≅ Φ_E(G₁^∨ ⊗^L A)`.  As `G₁^∨ ⊗^L A ∈ D^b_coh(Y₁)`, the right side is in
`D^b_coh(Y₂) ⊆ D^+`; Lemma 6.1 on `Y₂` gives the vanishing of `Hom(G₂[t], -)` for `t ≫ 0`, and
Lemma 6.1 on `Y₁ ×_S Y₂` for the generator `Lp₁^*G₁ ⊗^L Lp₂^*G₂` (Lemma 5.4) gives `M ∈ D^+`.

## References

* [GL26] Proposition 6.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 08I3, 08J8, 08JJ, 09J9.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

open FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The dual of a perfect object and derived pullback -/

section Dual

variable {X Y : AlgebraicSpaces B S hS}

/-- `R𝓗om(G, 𝒪_X) ≅ G^∨` for `G` perfect (Stacks 08JJ at the unit, and `𝒪_X ⊗^L - ≅ id`). -/
def sheafHomUnitIsoDual (G : D B S hS X) (hG : Perf X G) : sheafHomObj G (structureDerived X) ≅
    dual G :=
  (sheafHomIsoTensorDualRight G hG).app (structureDerived X) ≪≫ leftUnitIso (dual G)

/-- **`Lf^*(G^∨) ≅ (Lf^*G)^∨`** for `G` perfect: Lemma 2.16 (1)
(`lem:gortz_wedhorn_internal_hom`, Stacks 08I3 for a perfect first argument) at `𝒪`, with
`Lf^*𝒪 ≅ 𝒪`. -/
def dualPullIso
    (f : Y ⟶ X) (G : D B S hS X) (hG : Perf X G) :
    (pull f).obj (dual G) ≅ dual ((pull f).obj G) :=
  haveI : IsIso (sheafHomPullbackMap f G (structureDerived X)) :=
    AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect f G hG
      (structureDerived X)
  (pull f).mapIso (sheafHomUnitIsoDual G hG).symm ≪≫
    asIso (sheafHomPullbackMap f G (structureDerived X)) ≪≫
    ((AlgebraicSpace.sheafHom Y).obj (op ((pull f).obj G))).mapIso
      (smallEtaleDerivedPullbackUnitIso B S hS f) ≪≫
    sheafHomUnitIsoDual ((pull f).obj G)
      (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback f G hG)

/-- **`R𝓗om(Lf^*G, E ⊗^L Lf^*A) ≅ Lf^*(G^∨ ⊗^L A) ⊗^L E`** for `G` perfect: Stacks 08JJ,
associativity and symmetry of `⊗^L`, `dualPullIso` and Stacks 07A4. -/
def sheafHomPullIso
    (f : Y ⟶ X) (G A : D B S hS X) (hG : Perf X G) (E : D B S hS Y) :
    sheafHomObj ((pull f).obj G) (tensorObj E ((pull f).obj A)) ≅
      tensorObj ((pull f).obj (tensorObj (dual G) A)) E :=
  (sheafHomIsoTensorDualRight ((pull f).obj G)
    (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback f G hG)).app
      (tensorObj E ((pull f).obj A)) ≪≫
    RelativelyQuasiPerfect.tensorAssocIso E ((pull f).obj A) (dual ((pull f).obj G)) ≪≫
    ((tensorBraiding Y).app E).app _ ≪≫
    ((tensor Y).flip.obj E).mapIso
      (((tensorBraiding Y).app ((pull f).obj A)).app (dual ((pull f).obj G)) ≪≫
        ((tensor Y).flip.obj ((pull f).obj A)).mapIso (dualPullIso f G hG).symm ≪≫
        (AlgebraicSpace.pullTensorIso f (dual G) A).symm)

end Dual

/-! ### Maps out of a box product -/

section Box

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- `Hom(G₂[t], R(p₂)_* R𝓗om(Lp₁^*G₁, M)) ≅ Hom((Lp₁^*G₁ ⊗^L Lp₂^*G₂)[t], M)`: the symmetry of
`⊗^L`, tensor/hom (Stacks 08J8) and `Lp₂^* ⊣ R(p₂)_*`
(`RelativelyQuasiPerfect.homEquivPushSheafHom`). -/
def boxHomEquiv (G₁ : D B S hS Y₁) (G₂ : D B S hS Y₂) (M : D B S hS (pullback f₁ f₂)) (t : ℤ) :
    (G₂⟦t⟧ ⟶ (push (pullback.snd f₁ f₂)).obj
        (sheafHomObj ((pull (pullback.fst f₁ f₂)).obj G₁) M)) ≃
      ((boxObj f₁ f₂ G₁ G₂)⟦t⟧ ⟶ M) :=
  (homEquivPushSheafHom (pullback.snd f₁ f₂) G₂ ((pull (pullback.fst f₁ f₂)).obj G₁) M t).trans
    (((shiftFunctor (D B S hS (pullback f₁ f₂)) t).mapIso
      (((tensorBraiding _).app ((pull (pullback.fst f₁ f₂)).obj G₁)).app
        ((pull (pullback.snd f₁ f₂)).obj G₂))).symm.homCongr (Iso.refl M))

end Box

/-! ### Proposition 6.8, (2) ⇒ (1) -/

/-- `R(p₂)_* R𝓗om(Lp₁^*G, E ⊗^L Lp₁^*A) ≅ Φ_E(G^∨ ⊗^L A)` is in `D^b_qc(Y₂)` for `G` perfect and
`A ∈ D^b_coh(Y₁)`, if `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`: `G^∨ ⊗^L A ∈ D^b_coh(Y₁)`. -/
private theorem dbqc_push_sheafHomObj_of_transformOver
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hY₁ : IsNoetherianSpace Y₁) (E : D B S hS (pullback f₁ f₂))
    (h2 : ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A))
    {G A : D B S hS Y₁} (hG : Perf Y₁ G) (hA : DbCoh Y₁ A) :
    Dbqc Y₂ ((push (pullback.snd f₁ f₂)).obj (sheafHomObj ((pull (pullback.fst f₁ f₂)).obj G)
      (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A)))) :=
  Perfectness.dbqc_of_iso ((push (pullback.snd f₁ f₂)).mapIso
    (sheafHomPullIso (pullback.fst f₁ f₂) G A hG E)).symm
    (h2 _ (dbCoh_tensorObj_of_perf hY₁.1 (perf_dual hG) hA)).1

/-- `E ⊗^L Lp₁^*A` is bounded below for `A ∈ D^b_coh(Y₁)`, if `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`:
Lemma 6.1 (`lem:boundedness_via_coaisle`) on `Y₂` for a compact generator `G₂`, then on
`Y₁ ×_{S'} Y₂` for the box product of compact generators (Lemma 5.4,
`lem:neeman2023cor5_10`). -/
private theorem exists_isGE_tensorObj_pull_of_transformOver
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hY₁ : IsNoetherianSpace Y₁) (hY₂ : IsNoetherianSpace Y₂)
    (hP : IsNoetherianSpace (pullback f₁ f₂)) {E : D B S hS (pullback f₁ f₂)}
    (h2 : ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A))
    {A : D B S hS Y₁} (hA : DbCoh Y₁ A)
    (hM : Dqc _ (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A))) :
    ∃ a : ℤ, (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A)).IsGE a := by
  have h61 := exists_isGE_iff_forall_shift_hom_eq_zero (B := B) (S := S) (hS := hS)
  -- compact generators
  obtain ⟨G₁, hG₁⟩ := exists_isCompactGeneratorQc Y₁ hY₁.1 hY₁.2.1
  obtain ⟨G₂, hG₂⟩ := exists_isCompactGeneratorQc Y₂ hY₂.1 hY₂.2.1
  obtain ⟨hGq, hG⟩ := RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj f₁ f₂ hS'.1 hS'.2.1
    hY₁.1 hY₁.2.1 hY₂.1 hY₂.2.1 G₁ G₂ hG₁ hG₂
  have hG₁p : Perf Y₁ (qcObj G₁) := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y₁ hY₁.1
    hY₁.2.1 G₁).1 hG₁.1
  -- `R(p₂)_* R𝓗om(Lp₁^*G₁, M) ≅ Φ_E(G₁^∨ ⊗^L A)` is bounded below
  obtain ⟨⟨a', -, ha', -⟩, hNq⟩ := (Perfectness.dbqc_iff _).1
    (dbqc_push_sheafHomObj_of_transformOver f₁ f₂ hY₁ E h2 hG₁p hA)
  -- Lemma 6.1 on `Y₂`, then on `Y₁ ×_{S'} Y₂`
  obtain ⟨i, hi, hvan⟩ := (h61 Y₂ hY₂.1 hY₂.2.1 G₂ hG₂ _ hNq).1 ⟨a', ha'⟩
  refine (h61 _ hP.1 hP.2.1 ⟨_, hGq⟩ hG _ hM).2 ⟨i, hi, fun t ht g ↦ ?_⟩
  have : Subsingleton ((qcObj G₂)⟦t⟧ ⟶ (push (pullback.snd f₁ f₂)).obj
      (sheafHomObj ((pull (pullback.fst f₁ f₂)).obj (qcObj G₁)) _)) :=
    ⟨fun x y ↦ (hvan t ht x).trans (hvan t ht y).symm⟩
  have := (boxHomEquiv f₁ f₂ (qcObj G₁) (qcObj G₂)
    (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A)) t).symm.subsingleton
  exact Subsingleton.elim _ _

/-- **Proposition 6.8, (2) ⇒ (1)** (`prop:preservation_of_dbcoh`), from Theorem 1.3
(`BaseChange.isRelativelyPerfect_tfae`) and Lemma 6.1 (`exists_isGE_iff_forall_shift_hom_eq_zero`).
Let `S'` be a Noetherian algebraic space, `f_i : Y_i ⟶ S'` proper and `E ∈ D_qc(Y₁ ×_{S'} Y₂)`
pseudo-coherent.  If `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`, then `E` is `p₁`-perfect. -/
theorem isRelativelyPerfect_of_transformOver_preserves_dbCoh
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hEq : Dqc _ E) (hEpc : AlgebraicSpace.IsPseudoCoherent _ E)
    (h2 : ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) :
    RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E := by
  have hY₁ : IsNoetherianSpace Y₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ : IsNoetherianSpace Y₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hP : IsNoetherianSpace (pullback f₁ f₂) :=
    isNoetherianSpace_of_isProperHom (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  -- Theorem 1.3, (2) ⇒ (1), for `p₁`: test on `A ∈ D^b_coh(Y₁)`
  have h21 : (∀ A : D B S hS Y₁, DbCoh Y₁ A →
      DbCoh (pullback f₁ f₂) (tensorObj E ((pull (pullback.fst f₁ f₂)).obj A))) →
      RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E :=
    ((FourierMukai.BaseChange.isRelativelyPerfect_tfae (pullback.fst f₁ f₂) hY₁ hP
        (isProperHom_fst hf₂) E hEq hEpc).out 2 1).1
  refine h21 fun A hA ↦ ?_
  set M := tensorObj E ((pull (pullback.fst f₁ f₂)).obj A) with hM
  have hpA : Dqc _ ((pull (pullback.fst f₁ f₂)).obj A) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ A hA.1.2
  have hMq : Dqc _ M := AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor _ E _ hEq hpA
  have hMpc : AlgebraicSpace.IsPseudoCoherent _ M :=
    RelativelyQuasiPerfect.isPseudoCoherent_tensorObj hEpc
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ A hA.2)
  obtain ⟨b, hb⟩ := (((AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian B S hS) _ _
    B.contains_terminal
    hP M hMq).1 hMpc).1
  obtain ⟨a, ha⟩ := exists_isGE_tensorObj_pull_of_transformOver f₁ f₂ hS' hY₁ hY₂ hP h2 hA hMq
  exact ⟨(Perfectness.dbqc_iff _).2 ⟨⟨a, b, ha, (DerivedCategory.isLE_iff M b).2 hb⟩, hMq⟩, hMpc⟩

/-- **Proposition 6.8** (`prop:preservation_of_dbcoh`): for a
Noetherian algebraic space `S'`, proper morphisms `f_i : Y_i ⟶ S'` and a pseudo-coherent
`E ∈ D_qc(Y₁ ×_{S'} Y₂)`, `E` is `p₁`-perfect iff `Φ_E(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`.  (1) ⇒ (2) is
`transformOver_preserves_dbCoh_of_isRelativelyPerfect`, (2) ⇒ (1)
`isRelativelyPerfect_of_transformOver_preserves_dbCoh`.

Source statement: "Let $S$ be a Noetherian algebraic space. Consider proper morphisms of algebraic
spaces $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$. Denote by $p_i\colon Y_1 \times_{S} Y_2 \to
Y_i$ the natural projections. For any $E\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$
pseudocoherent, the following are equivalent: (1) $E$ is $p_1$-perfect (2) $\Phi_E
(D^b_{\operatorname{coh}}(Y_1))\subseteq D^b_{\operatorname{coh}}(Y_2)$."  The statement is the
printed one. -/
@[paper GL26 "prop:preservation_of_dbcoh"]
theorem isRelativelyPerfect_iff_transformOver_preserves_dbCoh
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (E : D B S hS (pullback f₁ f₂)) (hEq : Dqc _ E) (hEpc : AlgebraicSpace.IsPseudoCoherent _ E) :
    RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A) := by
  exact ⟨fun hrel ↦ transformOver_preserves_dbCoh_of_isRelativelyPerfect
      f₁ f₂ hS' hf₁ hf₂ hEq hEpc hrel,
    isRelativelyPerfect_of_transformOver_preserves_dbCoh
      f₁ f₂ hS' hf₁ hf₂
      hEq hEpc⟩

end FourierMukai.BaseChange
