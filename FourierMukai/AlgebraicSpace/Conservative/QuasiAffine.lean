/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.AlgebraicSpace.OpenPushforward
public import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement
public import FourierMukai.Statements.Notions
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardAffineConservative
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineComposition
public import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
public import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageSpecFactorization
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineCanonicalFactorization
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants

/-!
# GL26 Lemmas 2.18 and 3.2: quasi-affine morphisms

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Lemma 2.18** (`lem:quasi-affine_via_diagonal`): for morphisms `g : Z ⟶ Y`, `f : Y ⟶ X`,
  `h : Z ⟶ X` of algebraic spaces with `g ≫ f = h`, if `h` and the diagonal `Δ_f` are quasi-affine
  then so is `g` (`isQuasiAffineHom_of_comp_of_diagonal`).
* **Lemma 3.2** (`lem:quasi-affine_is_conservative`): for a quasi-affine morphism `f : Y ⟶ X` with
  `Y` quasi-compact quasi-separated and `X` quasi-separated, `Rf_*` is conservative on `D_qc(Y)`
  (`Rf_*E ≅ 0 ⇒ E ≅ 0`) (`isZero_of_isZero_push_of_isQuasiAffineHom`), from the case of a
  morphism given with a factorization `f = j ≫ p`, `j` a quasi-compact open immersion and `p`
  affine (`isZero_of_isZero_push_of_factorization`).

## Main results

* `FourierMukai.AlgebraicSpace.isQuasiAffineHom_of_comp_of_diagonal`: Lemma 2.18
  (`lem:quasi-affine_via_diagonal`): given `g : Z ⟶ Y`, `f : Y ⟶ X` and `h : Z ⟶ X` of algebraic
  spaces with `g ≫ f = h`, if `h` and `Δ_f : Y ⟶ Y ×_X Y` are quasi-affine then `g` is
  quasi-affine.
* `FourierMukai.AlgebraicSpace.isZero_of_fullyFaithful`: a fully faithful functor between
  categories with zero morphisms reflects zero objects.
* `FourierMukai.AlgebraicSpace.isZero_of_isZero_push_of_factorization`: Lemma 3.2
  (`lem:quasi-affine_is_conservative`): for a morphism given with its factorization `f = j ≫ p`
  through a quasi-compact open immersion `j : Y ⟶ P` and an affine morphism `p : P ⟶ X`: for `E ∈
  D_qc(Y)`, `R(j ≫ p)_*E ≅ 0` implies `E ≅ 0`.
* `FourierMukai.AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`: Lemma 3.2
  (`lem:quasi-affine_is_conservative`): let `f : Y ⟶ X` be a quasi-affine morphism of algebraic
  spaces with `Y` quasi-compact quasi-separated and `X` quasi-separated; then `Rf_*` is
  conservative on `D_qc(Y)`: for `E ∈ D_qc(Y)`, `Rf_*E ≅ 0` implies `E ≅ 0`.

## Implementation notes

### Proofs

*Lemma 2.18*, as in GL26: `p₂ : Z ×_X Y ⟶ Y` is the base change of `h` along `f`, quasi-affine by
Stacks 03WO (AxiomMath's `IsQuasiAffineHom.of_isPullback`); the graph `(1, g) : Z ⟶ Z ×_X Y` is the
base change of `Δ_f` along `Z ×_X Y ⟶ Y ×_X Y` (Mathlib's `pullback_lift_diagonal_isPullback`),
hence quasi-affine; and `g = (1, g) ≫ p₂` is quasi-affine by Stacks 03WN (AxiomMath's
`IsQuasiAffineHom.comp`).  Pullbacks in `AlgebraicSpaces` are presheaf pullbacks (AxiomMath's
`AlgebraicSpaces.isPullback_hom`), which is where AxiomMath's quasi-affineness lives.

*Lemma 3.2*, after the factorization: `R(j ≫ p)_* ≅ Rp_* Rj_*` (Stacks 0D6E); `Rj_*E ∈ D_qc` (Stacks
08FA, `AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`; `j` is quasi-compact, and
quasi-separated as a monomorphism); `Rp_*` is conservative on `D_qc` for affine `p` (Stacks 0E4R,
`AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom`); and `Rj_*` is
fully faithful for an open immersion (`Lj^* Rj_* ≅ id`, `WeakApproximability.pushFullyFaithful` from
`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`), so it reflects zero
objects.

### Lemma 3.2 as stated

The canonical factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` of a quasi-compact quasi-separated
`f` (Stacks 081X, AxiomMath's `directImageSpec`, `toDirectImageSpec`,
`Spaces/DirectImageSpecFactorization.lean`), and Stacks 086S (`toDirectImageSpec` is an open
immersion iff `f` is quasi-affine, AxiomMath's
`isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec`,
`Spaces/QuasiAffineCanonicalFactorization.lean`): for `f` quasi-affine and qcqs, take `j =
(toDirectImageSpec f).left`, `p` the structure morphism of `directImageSpec f`; `j` is an open
immersion by 086S, quasi-compact because `f = j ≫ p` is and `p` is separated, and `p` is affine;
then apply `isZero_of_isZero_push_of_factorization` (`isZero_of_isZero_push_of_isQuasiAffineHom`).

### Formal statements

* Quasi-affine is `AlgebraicSpace.IsQuasiAffineHom` (the body of AxiomMath's `IsQuasiAffineHom`, on
  the underlying presheaf morphism); `Δ_f` is Mathlib's `pullback.diagonal f` in
  `AlgebraicSpaces B S hS`.
* `Rf_*` is `AlgebraicSpace.push f` on all of `D(𝒪_Y)`; "conservative" is GL26's "`Rf_*E ≅ 0`
  implies `E ≅ 0`" for `E ∈ D_qc(Y)`.
* `isZero_of_isZero_push_of_factorization` needs no quasi-compactness or quasi-separatedness of `Y`,
  `X`.

The proof of Lemma 3.2 uses AxiomMath's
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono` and
`AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom`.

## References

* [GL26] Lemmas 2.18 and 3.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03KS, 03WN, 03WO, 081X, 086S, 0D6E,
  0E4R.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemma 2.18 -/

/-- **Lemma 2.18** (`lem:quasi-affine_via_diagonal`): given `g : Z ⟶ Y`, `f : Y ⟶ X` and
`h : Z ⟶ X` of algebraic spaces with `g ≫ f = h`, if `h` and `Δ_f : Y ⟶ Y ×_X Y` are
quasi-affine then `g` is quasi-affine.

Source statement: Consider a commutative diagram of algebraic spaces \begin{displaymath}
\begin{tikzcd} {Z} & {Y} \\ & {X.} \arrow["g", from=1-1, to=1-2] \arrow["h"', from=1-1, to=2-2]
\arrow["f", from=1-2, to=2-2] \end{tikzcd} \end{displaymath} If both $h$ and $\Delta_f$ are
quasi-affine, then $g$ is quasi-affine. -/
@[paper GL26 "lem:quasi-affine_via_diagonal"]
theorem isQuasiAffineHom_of_comp_of_diagonal {X Y Z : AlgebraicSpaces B S hS}
    (g : Z ⟶ Y) (h : Z ⟶ X) (f : Y ⟶ X) (w : g ≫ f = h)
    (hh : IsQuasiAffineHom h)
    (hΔ : IsQuasiAffineHom (pullback.diagonal f)) :
    IsQuasiAffineHom g := by
  subst w
  -- `p₂ : Z ×_X Y ⟶ Y` is the base change of `h = g ≫ f` along `f`.
  have hp₂ : Space.IsQuasiAffineHom B S hS (pullback.snd (g ≫ f) f).hom :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback (g ≫ f) f)) hh
  -- the graph `(1, g)` is the base change of `Δ_f`.
  have hγ : Space.IsQuasiAffineHom B S hS
      (pullback.lift (𝟙 Z) g (by simp) : Z ⟶ pullback (g ≫ f) f).hom :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (pullback_lift_diagonal_isPullback g f)) hΔ
  have e : g = (pullback.lift (𝟙 Z) g (by simp) : Z ⟶ pullback (g ≫ f) f) ≫
      pullback.snd (g ≫ f) f := by simp
  rw [e]
  exact AlgebraicGeometry.Space.IsQuasiAffineHom.comp Z.2 (pullback (g ≫ f) f).2 Y.2 hγ hp₂

/-! ### Lemma 3.2 -/

/-- A fully faithful functor between categories with zero morphisms reflects zero objects. -/
theorem isZero_of_fullyFaithful {C : Type*} [Category* C] [Preadditive C] {D : Type*}
    [Category* D] [Preadditive D] {F : C ⥤ D} [F.Additive] (hF : F.FullyFaithful) {E : C}
    (h : IsZero (F.obj E)) : IsZero E := by
  rw [IsZero.iff_id_eq_zero]
  exact hF.map_injective (by rw [F.map_id, F.map_zero]; exact h.eq_of_src _ _)

/-- **Lemma 3.2** (`lem:quasi-affine_is_conservative`), **for a morphism given with its
factorization** `f = j ≫ p` through a quasi-compact open immersion `j : Y ⟶ P` and an affine
morphism `p : P ⟶ X`: for `E ∈ D_qc(Y)`, `R(j ≫ p)_*E ≅ 0` implies `E ≅ 0`.  By Stacks 081X and 086S
every quasi-affine morphism of qcqs spaces has such a factorization, which gives GL26's Lemma 3.2 as
printed (`isZero_of_isZero_push_of_isQuasiAffineHom`; module docstring, "Lemma 3.2 as stated"). -/
theorem isZero_of_isZero_push_of_factorization
    {Y P X : AlgebraicSpaces B S hS}
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom) (E : D B S hS Y)
    (hE : Dqc Y E) (h : IsZero ((push (j ≫ p)).obj E)) : IsZero E := by
  have h₁ : IsZero ((push p).obj ((push j).obj E)) :=
    h.of_iso ((smallEtaleDerivedPushforwardCompIso B S hS j p).app E)
  have hqc : Dqc P ((push j).obj E) :=
    AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS j hjqc
      (WeakApproximability.isQuasiSeparated_of_isOpenImmersion j hj) E hE
  have h₂ : IsZero ((push j).obj E) :=
    AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom B S hS p hp _
    hqc h₁
  exact isZero_of_fullyFaithful (WeakApproximability.pushFullyFaithful j hj) h₂

/-- **Lemma 3.2** (`lem:quasi-affine_is_conservative`): let `f : Y ⟶ X` be a quasi-affine
morphism of algebraic spaces with `Y` quasi-compact quasi-separated and `X` quasi-separated.  Then
`Rf_*` is conservative on
`D_qc(Y)`: for `E ∈ D_qc(Y)`, `Rf_*E ≅ 0` implies `E ≅ 0`.

Proof: the canonical factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` (Stacks 081X),
whose first map is an open immersion (Stacks 086S) and quasi-compact (Stacks 03KS), and whose
second map is affine; then `isZero_of_isZero_push_of_factorization`.

Source statement: Let $f\colon Y \to X$ be a quasi-affine morphism of algebraic spaces with $Y$
quasi-compact quasi-separated and $X$ quasi-separated. Then $\mathbf{R}f_\ast\colon
D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$ is conservative (i.e.\ $\mathbf{R}f_\ast E
\cong 0$ implies $E\cong 0$). -/
@[paper GL26 "lem:quasi-affine_is_conservative"]
theorem isZero_of_isZero_push_of_isQuasiAffineHom
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQuasiAffineHom f)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqs : IsQuasiSeparatedSpace X) (E : D B S hS Y) (hE : Dqc Y E)
    (h : IsZero ((push f).obj E)) : IsZero E := by
  have hfqc : IsQuasiCompact B S hS f.hom :=
    AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2
      hXqs hYqc f.hom
  have hfqs : IsQuasiSeparated B S hS f.hom :=
    AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS
      B.contains_terminal Y.2 hYqs
    f.hom
  -- the canonical factorization of Stacks 081X
  let P := directImageSpec B S hS f hfqc hfqs
  let j : Y ⟶ P.obj.left := (toDirectImageSpec B S hS f hfqc hfqs).left
  have hw : j ≫ P.obj.hom = f := Over.w (toDirectImageSpec B S hS f hfqc hfqs)
  have hp : IsAffineHom B S hS P.obj.hom.hom := P.property
  -- Stacks 086S
  have hj : IsOpenImmersion B S hS j.hom :=
    (isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec B S hS f hfqc hfqs).1 hf
  -- Stacks 03KS, the affine `p` being separated
  have hpqs : IsQuasiSeparated B S hS P.obj.hom.hom :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isAffineHom B S hS P.obj.hom.hom P.obj.left.2 X.2 hp)
  have hcomp : IsQuasiCompact B S hS (j.hom ≫ P.obj.hom.hom) := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, hw]
    exact hfqc
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS j.hom P.obj.hom.hom Y.2 X.2 hcomp hpqs
  have h' : IsZero ((push (j ≫ P.obj.hom)).obj E) := by
    rw [hw]
    exact h
  exact isZero_of_isZero_push_of_factorization j P.obj.hom hj hjqc hp E hE h'

end FourierMukai.AlgebraicSpace
