/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTraceCriterion
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.UncoheratedTrace
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Schemes.SpecInt

/-!
# The trace map of the internal Hom of `D_qc`

[GL26, Remark 2.12]: for a morphism `f : X ⟶ Y` of quasi-compact quasi-separated algebraic spaces,
`L ∈ D_qc(X)` and `K ∈ D_qc(Y)`, the canonical map `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)` of the
internal Homs of `D_qc` is an isomorphism (Stacks 0E58).  It is the image under the coherator of the
map `Rf_* R𝓗om(L, f^× K) ⟶ R𝓗om(Rf_* L, K)` of the internal Homs of `D(𝒪)`, read along the
isomorphism `Q_Y Rf_* R𝓗om(L, f^×K) ≅ Rf_* Q_X R𝓗om(L, f^×K)` for the right adjoints `Q_X`, `Q_Y` of
the inclusions of `D_qc` ([Stacks, Tag 0GG4]).

## Main definitions

In
`AlgebraicSpace/DerivedCategoriesOfSpaces/InternalHom/Defs.lean`:

* `DCAG.AlgebraicSpace.pushforwardQcHomTrace`: the map
  `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)`.

## Main results

* `DCAG.AlgebraicSpace.isIso_pushforwardQcHomTrace_coheratorAdj`: it is an isomorphism
  (Remark 2.12), for the coherators; `DCAG.AlgebraicSpace.isIso_pushforwardQcHomTrace` for
  any right adjoints of the inclusions.
* `DCAG.AlgebraicSpace.not_isIso_smallEtalePushforwardTrace_affineLineMap`: the map of the
  internal Homs of `D(𝒪)` is not an isomorphism for `𝐀¹ ⟶ Spec ℤ`, `L = 𝒪` and `K = 𝒪` (Remark
  2.12).

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project, Tags 0E58 and 0GG4](https://stacks.math.columbia.edu/tag/0E58)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
  (hYqs : IsQuasiSeparatedSpace Y)
  {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
  (adjX : (Dqc X).ι ⊣ QX) (adjY : (Dqc Y).ι ⊣ QY)

/-- `pushforwardQcHomTrace` is the image under `Q_Y` of the trace map of `D(𝒪)`, read along the
isomorphism `Q_Y Rf_* R𝓗om(L, f^×K) ≅ Rf_* Q_X R𝓗om(L, f^×K)` for the right adjoints `Q_X`, `Q_Y` of
the inclusions of `D_qc` ([Stacks, Tag 0GG4]). -/
theorem pushforwardQcHomTrace_eq (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    pushforwardQcHomTrace f hXqc hXqs hYqs adjX adjY L K =
      (coheratorPushforwardSheafHomIso f hXqc hXqs hYqs adjX adjY L K).inv ≫
        QY.map (smallEtalePushforwardTrace f hXqc hXqs hYqs L K) :=
  rfl

/-- The map `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)` of the internal Homs of `D_qc`
(`pushforwardQcHomTrace`) is an isomorphism for any right adjoints `Q_X`, `Q_Y` of the inclusions
`D_qc ⟶ D(𝒪)`, for `f : X ⟶ Y` with `X` quasi-compact quasi-separated and `Y` quasi-separated.  It
is AxiomMath's `AlgebraicGeometry.Space.isIso_coherator_map_smallEtalePushforwardTrace`
(Stacks 0E58) read along `AlgebraicGeometry.Space.coheratorPushforwardSheafHomIso`
(Stacks 0GG4). -/
theorem isIso_pushforwardQcHomTrace (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    IsIso (pushforwardQcHomTrace f hXqc hXqs hYqs adjX adjY L K) := by
  rw [pushforwardQcHomTrace_eq]
  -- `Iso.isIso_inv` by hand: the structure sheaf is spelled `smallEtaleRingedSite.O` here and
  -- `Tensor.ringSheaf` in AxiomMath, and instance search does not identify the two.
  exact IsIso.comp_isIso' (Iso.isIso_inv _)
    (isIso_coherator_map_smallEtalePushforwardTrace f hXqc hXqs hYqs adjY L K)

/-- **Remark 2.12** (unlabelled): for a morphism `f : X ⟶ Y` of quasi-compact quasi-separated
algebraic spaces, `L ∈ D_qc(X)` and `K ∈ D_qc(Y)`, the map `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)`
of the internal Homs of `D_qc` is an isomorphism, where `𝐑𝓗om` is the internal Hom of `D_qc` of
Lemma 2.11 formed with the coherators of `X` and `Y` (`coheratorAdj`).  It is the case of
`isIso_pushforwardQcHomTrace` for the coherators.  That the map
`Rf_* R𝓗om(L, f^×K) ⟶ R𝓗om(Rf_*L, K)` in `D(𝒪_Y)`, with the internal Homs of `D(𝒪)`, is not an
isomorphism in general is `not_isIso_smallEtalePushforwardTrace_affineLineMap`.

Source statement: "Given a morphism of quasi-compact quasi-separated algebraic spaces, for
$L\in D_{\operatorname{qc}}(X)$ and $K\in D_{\operatorname{qc}}(Y)$, we have canonical maps
$\mathbf{R}f_\ast \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(L,f^\times K)
\to\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(\mathbf{R}f_\ast L,K)$,
$\mathbf{R}f_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(L,f^\times K)
\to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathbf{R}f_\ast L,K)$.  The latter is
obtained by mapping the former under the coherator, see [Stacks, Tag 0GG4] and use Lemma 2.11.
The latter is an isomorphism [Stacks, Tag 0E58], but the former is not an isomorphism in general
[Stacks, Tag 0GEU]." -/
@[paper GL26 "2.12" "the map Rf_*𝐑𝓗om(L, f^×K) ⟶ 𝐑𝓗om(Rf_*L, K) is an isomorphism"]
theorem isIso_pushforwardQcHomTrace_coheratorAdj (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    IsIso (pushforwardQcHomTrace f hXqc hXqs hYqs (coheratorAdj X hXqc hXqs)
      (coheratorAdj Y hYqc hYqs) L K) :=
  isIso_pushforwardQcHomTrace f hXqc hXqs hYqs _ _ L K

/-- **Remark 2.12**, the first map: for the structure morphism `f : 𝐀¹ ⟶ Spec ℤ` of the affine line
and the structure sheaves `L = 𝒪` and `K = 𝒪`, the canonical map
`Rf_* R𝓗om(L, f^× K) ⟶ R𝓗om(Rf_* L, K)` of the internal Homs of `D(𝒪)` (AxiomMath's
`smallEtalePushforwardTrace`, Stacks 0E57) is not an isomorphism.  It is AxiomMath's counterexample
`AlgebraicGeometry.Space.UncoheratedTrace.isEmpty_iso` (Stacks 0GG3, 0GEU), in the form
`AlgebraicGeometry.Space.not_isIso_smallEtalePushforwardTrace_affineLineMap`, for the function `2`
on `Spec ℤ`.  The terminal scheme is `Spec ℤ`.  The statement begins with the facts that the map
uses: the two spaces are quasi-separated, `𝐀¹` is quasi-compact, and `L` and `K` are in `D_qc`.

Source statement: "The latter is an isomorphism [Stacks, Tag 0E58], but the former is not an
isomorphism in general [Stacks, Tag 0GEU]." -/
@[paper GL26 "2.12" "the map Rf_*R𝓗om(L, f^×K) ⟶ R𝓗om(Rf_*L, K) is not an isomorphism in general"]
theorem not_isIso_smallEtalePushforwardTrace_affineLineMap :
    ∃ (hXqc : IsQuasiCompactSpace B _ B.contains_terminal
      (affineLineAlgebraicSpace B _ B.contains_terminal).1)
      (hXqs : IsQuasiSeparatedSpace (affineLineAlgebraicSpace B _ B.contains_terminal))
      (hYqs : IsQuasiSeparatedSpace (affineBaseSpace B _ B.contains_terminal))
      (hL : Dqc (affineLineAlgebraicSpace B _ B.contains_terminal) (structureDerived _))
      (hK : Dqc (affineBaseSpace B _ B.contains_terminal) (structureDerived _)),
      ¬ IsIso (smallEtalePushforwardTrace
        (affineLineMap B _ B.contains_terminal) hXqc hXqs hYqs
        ⟨_, hL⟩ ⟨_, hK⟩) :=
  AlgebraicGeometry.Space.not_isIso_smallEtalePushforwardTrace_affineLineMap
    (hS := B.contains_terminal)
    (Scheme.intRingEquivΓTerminal 2) Scheme.intRingEquivΓTerminal.apply_two_pow_ne

end DCAG.AlgebraicSpace
