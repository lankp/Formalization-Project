/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteLocallyFreeBiprod
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.MorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageSpecFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineCanonicalFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardAffineConservative
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.OpenPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Recollement

/-!
# The direct image along a quasi-affine morphism is conservative

Let `f : Y ⟶ X` be a quasi-affine morphism of algebraic spaces with `Y` quasi-compact
quasi-separated and `X` quasi-separated.  For `E ∈ D_qc(Y)`, `Rf_*E ≅ 0` implies `E ≅ 0` ([GL26,
Lemma 3.2]).  This is proved for the two factors of `f`, a quasi-compact open immersion and an
affine morphism.

## Main results

* `DCAG.AlgebraicSpace.isZero_of_fullyFaithful`: a fully faithful functor between
  categories with zero morphisms reflects zero objects.
* `DCAG.AlgebraicSpace.isZero_of_isZero_push_of_factorization`: Lemma 3.2
  (`lem:quasi-affine_is_conservative`): for a morphism given with its factorization `f = j ≫ p`
  through a quasi-compact open immersion `j : Y ⟶ P` and an affine morphism `p : P ⟶ X`: for `E ∈
  D_qc(Y)`, `R(j ≫ p)_*E ≅ 0` implies `E ≅ 0`.
* `DCAG.AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`: Lemma 3.2
  (`lem:quasi-affine_is_conservative`): let `f : Y ⟶ X` be a quasi-affine morphism of algebraic
  spaces with `Y` quasi-compact quasi-separated and `X` quasi-separated; then `Rf_*` is
  conservative on `D_qc(Y)`: for `E ∈ D_qc(Y)`, `Rf_*E ≅ 0` implies `E ≅ 0`.

## Implementation notes

The proof uses AxiomMath's `isPullback_hom`.

### The factorization

The factorization of a quasi-compact quasi-separated quasi-affine morphism into a quasi-compact open
immersion and an affine morphism, through the relative spectrum of `f_*𝒪_Y`, is AxiomMath's
`directImageSpec` and `isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec` ([Stacks, Tag 081X],
[Stacks, Tag 086S]).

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

* [GL26] Lemma 3.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03KS, 03WN, 03WO, 081X, 086S, 0D6E,
  0E4R.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Quasi-affine morphisms -/
/-- A fully faithful functor between categories with zero morphisms reflects zero objects. -/
theorem isZero_of_fullyFaithful {C : Type*} [Category* C] [Preadditive C] {D : Type*}
    [Category* D] [Preadditive D] {F : C ⥤ D} [F.Additive] (hF : F.FullyFaithful) {E : C}
    (h : IsZero (F.obj E)) : IsZero E := by
  rw [IsZero.iff_id_eq_zero]
  exact hF.map_injective (by rw [F.map_id, F.map_zero]; exact h.eq_of_src _ _)

/-- **Lemma 3.2** (`lem:quasi-affine_is_conservative`), **for a morphism given with its
factorization** `f = j ≫ p` through a quasi-compact open immersion `j : Y ⟶ P` and an affine
morphism `p : P ⟶ X`: for `E ∈ D_qc(Y)`, `R(j ≫ p)_*E ≅ 0` implies `E ≅ 0`.  Every quasi-affine
morphism of qcqs spaces has such a factorization ([Stacks, Tag 081X], [Stacks, Tag 086S]), which
gives the lemma as printed (`isZero_of_isZero_push_of_isQuasiAffineHom`). -/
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

The proof factors `f` into a quasi-compact open immersion into the relative spectrum of `f_*𝒪_Y` and
the affine projection of the latter ([Stacks, Tag 081X], [Stacks, Tag 086S]).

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
    AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS X.2
      hXqs hYqc f.hom
  have hfqs : IsQuasiSeparated B S hS f.hom :=
    AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS Y.2 hYqs
    f.hom
  -- the factorization of `f` through the relative spectrum of `f_*𝒪_Y` ([Stacks, Tag 081X])
  let P := directImageSpec B S hS f hfqc hfqs
  let j : Y ⟶ P.obj.left := (toDirectImageSpec B S hS f hfqc hfqs).left
  have hw : j ≫ P.obj.hom = f := Over.w (toDirectImageSpec B S hS f hfqc hfqs)
  have hp : IsAffineHom B S hS P.obj.hom.hom := P.property
  -- `j` is an open immersion, since `f` is quasi-affine ([Stacks, Tag 086S])
  have hj : IsOpenImmersion B S hS j.hom :=
    (isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec B S hS f hfqc hfqs).1 hf
  -- the affine morphism `p` is separated ([Stacks, Tag 03KS])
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

end DCAG.AlgebraicSpace
