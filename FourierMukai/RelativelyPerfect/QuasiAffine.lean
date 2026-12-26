/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Conservative.QuasiAffine
public import FourierMukai.RelativelyPerfect.Bounded
public import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineGenerator
public import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
public import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageSpecFactorization
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineCanonicalFactorization
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardAffine
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants

/-!
# GL26 Lemma 4.4 (`lem:quasi_affine_reflects_boundedness`) over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §4,
**Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`): for a quasi-affine morphism
`f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`,
`Rf_*E ∈ D^b_qc(X)` implies `E ∈ D^b_qc(Y)`.

## Main results

"`Rf_*` reflects boundedness on `D_qc(Y)`" is `PushReflectsBounded f`.

* `pushReflectsBounded_of_isAffineHom`: for `p` affine (Stacks 073H: `Rp_*` is `t`-exact and
  conservative on `D_qc`).
* `pushReflectsBounded_of_isOpenImmersion`: for `j` an open immersion (`Lj^* Rj_* ≅ id`, `j` flat).
* `pushReflectsBounded_comp_of_factorization`: **Lemma 4.4 for a morphism given with a
  factorization** `f = j ≫ p`, `j` a quasi-compact open immersion and `p` affine.
* `pushReflectsBounded_of_isQuasiAffineHom`: **Lemma 4.4** as stated (see "Lemma 4.4 as
  stated").

## Implementation notes

### Lemma 4.4 as stated

The canonical factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` of a quasi-affine morphism
(Stacks 081X, 086S; AxiomMath's `directImageSpec`, `toDirectImageSpec`,
`isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec`): for `f` quasi-affine and qcqs take
`j = (toDirectImageSpec f).left` and `p` the structure morphism of `directImageSpec f`, and apply
`pushReflectsBounded_comp_of_factorization` (`pushReflectsBounded_of_isQuasiAffineHom`).

### Proof

*Affine `p`.*  On `D_qc(P)`, `Rp_*` preserves `D^{≤ n}` (Stacks 08F7/073H,
`AlgebraicGeometry.Space.isLE_rightDerived_modulePushforward_of_isAffineHom`, applied to `Rp_*` as a
right derived functor of `p_*`: `pushUnit`) and `D^{≥ n}` (`isGE_push`), and it reflects zero
objects (Stacks 0E4R,
`AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom`); `D_qc(P)` is
stable under the truncations (Stacks 06UQ: `AlgebraicGeometry.Space.qcohDerived_truncLE`,
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`).  By `isLE_of_isLE_obj` and
`isGE_of_isGE_obj` (`FourierMukai/RelativelyPerfect/Bounded.lean`), `Rp_*` reflects `D^{≤ n}` and
`D^{≥ n}` on `D_qc(P)`.  So `Rf'_*` is conservative and `t`-exact.

*Open immersion `j`.*  The counit `Lj^* Rj_* E ⟶ E` is invertible
(`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`) and `Lj^*` commutes
with cohomology sheaves (`j` is étale), so `Rj_*E ∈ D^b_qc` gives `E ≅ Lj^*Rj_*E ∈ D^b_qc` (Stacks
08F4).  No hypothesis on `E`.

*Factorization.*  `R(j ≫ p)_* ≅ Rp_* Rj_*` (Stacks 0D6E) and `Rj_*E ∈ D_qc(P)` (Stacks 08FA).

### Formal statements

`pushReflectsBounded_comp_of_factorization` needs no quasi-compactness or quasi-separatedness of
`Y`, `X`.

The proofs use AxiomMath's `AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.qcohDerived_truncLE`,
`AlgebraicGeometry.Space.isLE_rightDerived_modulePushforward_of_isAffineHom`,
`AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom`,
`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`.

## References

* [GL26] Lemma 4.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06UQ, 073H, 081X, 086S, 08F7, 08FA,
  0D6E, 0E4R.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] modulePushforward_additive

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Rf_*` reflects boundedness on `D_qc`**: every `E ∈ D_qc(Y)` with `Rf_*E ∈ D^b_qc(X)` lies
in `D^b_qc(Y)` (the conclusion of GL26 Lemma 4.4, `lem:quasi_affine_reflects_boundedness`). -/
def PushReflectsBounded {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) : Prop :=
  ∀ E : D B S hS Y, Dqc Y E → Dbqc X ((push f).obj E) → Dbqc Y E

/-! ### `Rg_*` as a right derived functor of `g_*` -/

section RightDerived

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules

variable {W Y : AlgebraicSpaces B S hS}

/-- `Rg_* = Spaces.push g`, typed in the spelling `D(𝒪) = DerivedCategory (Modules …)` in which
AxiomMath states the right derived functors of the direct image of modules (as
`AlgebraicSpace.instCommShiftPush` does; the two spellings are definitionally equal,
`AlgebraicSpace.D_eq_derivedModules`). -/
abbrev pushM (g : W ⟶ Y) : DerivedCategory (Space.Modules.{u, u} B S hS W.1 W.2) ⥤
    DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2) :=
  push g

/-- The comparison `Q ∘ K(g_*) ⟶ Rg_* ∘ Q` exhibiting `Rg_* = Spaces.push g` as a right derived
functor of the direct image of modules `modulePushforward B S hS g`: the unit of the total right
derived functor, transported along AxiomMath's `smallEtaleDerivedModulePushforwardIso`. -/
def pushUnit (g : W ⟶ Y) :
    (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ pushM g :=
  (Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS g)).totalRightDerivedUnit
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) ≫
    Functor.whiskerLeft DerivedCategory.Qh (smallEtaleDerivedModulePushforwardIso B S hS g).inv

/-- `Rg_*`, with `pushUnit g`, is a right derived functor of `g_*` (Mathlib's
`Functor.isLeftKanExtension_iff_of_iso`). -/
instance pushUnit_isRightDerivedFunctor (g : W ⟶ Y) :
    (pushM g).IsRightDerivedFunctor (pushUnit g)
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) := by
  have h : (Stacks.DerivedFunctor.totalRightDerived
        (modulePushforward B S hS g)).IsRightDerivedFunctor
      ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS g)).totalRightDerivedUnit
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)) :=
    inferInstance
  rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension] at h ⊢
  exact (Functor.isLeftKanExtension_iff_of_iso
    (smallEtaleDerivedModulePushforwardIso B S hS g).symm _ _ rfl).1 h

/-- **`Rg_*` preserves `D_qc ∩ D^{≤ c}` for `g` affine** (Stacks 08F7, 073H;
`AlgebraicGeometry.Space.isLE_rightDerived_modulePushforward_of_isAffineHom` at `Rg_* = Spaces.push
g`). -/
theorem isLE_push_of_isAffineHom (g : W ⟶ Y)
    (hg : IsAffineHom B S hS g.hom) (E : D B S hS W) (hE : Dqc W E) (c : ℤ) (hc : E.IsLE c) :
    ((push g).obj E).IsLE c :=
  AlgebraicGeometry.Space.isLE_rightDerived_modulePushforward_of_isAffineHom B S hS g (pushM g)
    (pushUnit g) hg E hE c hc

end RightDerived

/-! ### Affine morphisms -/

/-- **`Rp_*` reflects boundedness on `D_qc` for `p` affine** (GL26, proof of Lemma 4.4: "`Rf'_*` is
conservative and `t`-exact", Stacks 0E4R and 073H). -/
theorem pushReflectsBounded_of_isAffineHom
    {P X : AlgebraicSpaces B S hS} (p : P ⟶ X) (hp : IsAffineHom B S hS p.hom) :
    PushReflectsBounded p := by
  intro E hE h
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (Perfectness.dbqc_iff _).1 h
  have : (Dqc P).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc P
  have htr' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K →
      Dqc P ((DerivedCategory.TStructure.t.truncLE n).obj K) ∧
        Dqc P ((DerivedCategory.TStructure.t.truncGT n).obj K) := fun K n hK ↦
    have h₁ := AlgebraicGeometry.Space.qcohDerived_truncLE (X := P.1) (hX := P.2) K n hK
    ⟨h₁, (Dqc P).ext_of_isTriangulatedClosed₃
      ((DerivedCategory.TStructure.t.triangleLEGT n).obj K)
      (DerivedCategory.TStructure.t.triangleLEGT_distinguished n K) h₁ hK⟩
  have hle' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K → K.IsLE n → ((push p).obj K).IsLE n :=
    fun K n hK hn ↦ isLE_push_of_isAffineHom p hp K hK n hn
  have hge' : ∀ (K : D B S hS P) (n : ℤ), Dqc P K → K.IsGE n → ((push p).obj K).IsGE n :=
    fun K n _ hn ↦ isGE_push p K n hn
  have hzero : ∀ K : D B S hS P, Dqc P K → IsZero ((push p).obj K) → IsZero K :=
    fun K hK hz ↦ AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom
      B S hS p hp K hK hz
  exact (Perfectness.dbqc_iff _).2 ⟨⟨a, b,
    isGE_of_isGE_obj DerivedCategory.TStructure.t DerivedCategory.TStructure.t (push p) (Dqc P)
      htr' hle' hge' hzero E hE a ha,
    isLE_of_isLE_obj DerivedCategory.TStructure.t DerivedCategory.TStructure.t (push p) (Dqc P)
      htr' hle' hge' hzero E hE b hb⟩, hE⟩

/-! ### Open immersions -/

/-- **`Rj_*` reflects boundedness for `j` an open immersion**: `E ≅ Lj^* Rj_* E`
(`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`) and `Lj^*` preserves
`D^b_qc` (`j` is étale).  For every `E ∈ D(𝒪_Y)`. -/
theorem pushReflectsBounded_of_isOpenImmersion {Y P : AlgebraicSpaces B S hS} (j : Y ⟶ P)
    (hj : IsOpenImmersion B S hS j.hom) : PushReflectsBounded j := by
  intro E _ h
  have hét := isEtale_of_isOpenImmersion B S hS hj
  have := WeakApproximability.mono_of_isOpenImmersion j hj
  have : IsIso ((pullPushAdj j).counit.app E) :=
    WeakApproximability.isIso_pullPushAdj_counit_app j hét E
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
        ((AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono B S hS) j hét)
        E)
  refine Perfectness.dbqc_of_iso (asIso ((pullPushAdj j).counit.app E)) ?_
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩ := h
  exact ⟨⟨⟨a, fun i hi ↦ WeakApproximability.isZero_homology_pull_of_isEtale j hét _ i (ha i hi)⟩,
    ⟨b, fun i hi ↦ WeakApproximability.isZero_homology_pull_of_isEtale j hét _ i (hb i hi)⟩⟩,
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS j _ hq⟩

/-! ### Lemma 4.4 -/

/-- **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`), **for a morphism given with its
factorization** `f = j ≫ p` through a quasi-compact open immersion `j : Y ⟶ P` and an affine
morphism `p : P ⟶ X`: for `E ∈ D_qc(Y)`, `R(j ≫ p)_*E ∈ D^b_qc(X)` implies `E ∈ D^b_qc(Y)`.  By
Stacks 081X every quasi-affine morphism of qcqs spaces has such a factorization, which gives GL26's
Lemma 4.4 (`pushReflectsBounded_of_isQuasiAffineHom`). -/
theorem pushReflectsBounded_comp_of_factorization {Y P X : AlgebraicSpaces B S hS}
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom) :
    PushReflectsBounded (j ≫ p) := by
  intro E hE h
  have hqc : Dqc P ((push j).obj E) :=
    AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS j hjqc
      (WeakApproximability.isQuasiSeparated_of_isOpenImmersion j hj) E hE
  have h₁ : Dbqc X ((push p).obj ((push j).obj E)) :=
    Perfectness.dbqc_of_iso ((smallEtaleDerivedPushforwardCompIso B S hS j p).app E).symm h
  exact pushReflectsBounded_of_isOpenImmersion j hj E hE
    (pushReflectsBounded_of_isAffineHom p hp _ hqc h₁)

/-- **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`), as stated in GL26: for a quasi-affine
morphism `f : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces, `Rf_*` reflects boundedness
on `D_qc(Y)`.  Proof: the canonical factorization of Stacks 081X, the first map an open immersion
(086S) and quasi-compact (03KS), the second affine; then
`pushReflectsBounded_comp_of_factorization`.

Source statement: Let $f\colon Y \to X$ be a quasi-affine morphism of quasi-compact quasi-separated
algebraic spaces. If $E\in D_{\operatorname{qc}}(Y)$ satisfies $\mathbf{R}f_\ast E \in
D^b_{\operatorname{qc}}(X)$, then $E\in D^b_{\operatorname{qc}}(Y)$. -/
@[paper GL26 "lem:quasi_affine_reflects_boundedness"]
theorem pushReflectsBounded_of_isQuasiAffineHom
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : Duality.IsQcqsHom f)
    (_hXqc : IsQuasiCompactSpace B S hS X.1) (hfqa : AlgebraicSpace.IsQuasiAffineHom f) :
    PushReflectsBounded f := by
  have hfqc : IsQuasiCompact B S hS f.hom := hf.qc
  have hfqs : IsQuasiSeparated B S hS f.hom := hf.qs
  let P := directImageSpec B S hS f hfqc hfqs
  let j : Y ⟶ P.obj.left := (toDirectImageSpec B S hS f hfqc hfqs).left
  have hw : j ≫ P.obj.hom = f := Over.w (toDirectImageSpec B S hS f hfqc hfqs)
  have hp : IsAffineHom B S hS P.obj.hom.hom := P.property
  have hj : IsOpenImmersion B S hS j.hom :=
    (isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec B S hS f hfqc hfqs).1 hfqa
  have hpqs : IsQuasiSeparated B S hS P.obj.hom.hom :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isAffineHom B S hS P.obj.hom.hom P.obj.left.2 X.2 hp)
  have hcomp : IsQuasiCompact B S hS (j.hom ≫ P.obj.hom.hom) := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, hw]
    exact hfqc
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS j.hom P.obj.hom.hom Y.2 X.2 hcomp hpqs
  have h := pushReflectsBounded_comp_of_factorization
    j P.obj.hom hj hjqc hp
  rw [hw] at h
  exact h

end FourierMukai.RelativelyPerfect
