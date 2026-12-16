/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.InternalHom.Basic
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.Spaces.DualityPushforwardTraceCriterion

/-!
# The trace map of the internal Hom of `D_qc`

[GL26, Remark 2.12]: for a morphism `f : X ⟶ Y` of quasi-compact quasi-separated algebraic spaces,
`L ∈ D_qc(X)` and `K ∈ D_qc(Y)`, the canonical map
`Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)` of the internal Homs of `D_qc` is an isomorphism
(Stacks 0E58).  It is the image under the coherator of the map
`Rf_* R𝓗om(L, f^× K) ⟶ R𝓗om(Rf_* L, K)` of the internal Homs of `D(𝒪)`, read along the
identification of the coherators of Stacks 0GG4.

## Main definitions

* `RelativeFM.Spaces.pushforwardQcHomTrace`: the map `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)`.

## Main results

* `RelativeFM.Spaces.isIso_pushforwardQcHomTrace_coheratorAdj`: it is an isomorphism
  (Remark 2.12), for the coherators; `RelativeFM.Spaces.isIso_pushforwardQcHomTrace` for any
  right adjoints of the inclusions.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project, Tags 0E58 and 0GG4](https://stacks.math.columbia.edu/tag/0E58)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
  {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
  (adjX : (Dqc X).ι ⊣ QX) (adjY : (Dqc Y).ι ⊣ QY)

/-- **The trace map of the internal Hom of `D_qc`** ([GL26, Remark 2.12], the second map of the
display): for `f : X ⟶ Y` with `X` quasi-compact quasi-separated and `Y` quasi-separated,
right adjoints `Q_X`, `Q_Y` of the inclusions `D_qc ⟶ D(𝒪)`, `L ∈ D_qc(X)` and `K ∈ D_qc(Y)`, the
map `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)` in `D_qc(Y)`, where `𝐑𝓗om = Q ∘ R𝓗om` is the
internal Hom of `D_qc` in the form of Lemma 2.11 (`qcHom`) and `f^×` is the right adjoint of
`Rf_*` on `D_qc` (AxiomMath's `quasicoherentDerivedRightAdjoint`).  As in GL26 it is obtained from
the first map of the display, `Rf_* R𝓗om(L, f^× K) ⟶ R𝓗om(Rf_* L, K)` (AxiomMath's
`smallEtalePushforwardTrace`, Stacks 0E57), by applying `Q_Y` and identifying
`Q_Y Rf_* R𝓗om(L, f^× K)` with `Rf_* Q_X R𝓗om(L, f^× K)` (AxiomMath's
`coheratorPushforwardSheafHomIso`, Stacks 0GG4). -/
def pushforwardQcHomTrace (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    (quasicoherentDerivedPushforward B S hS f
        (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y.2 hYqs hXqc f.hom)
        (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ X.2 hXqs f.hom)).obj
        ((qcHom adjX L).obj ((quasicoherentDerivedRightAdjoint hZ f hXqc hXqs hYqs).obj K)) ⟶
      (qcHom adjY ((quasicoherentDerivedPushforward B S hS f
        (isQuasiCompact_of_isQuasiCompactSpace B S hS hZ Y.2 hYqs hXqc f.hom)
        (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ X.2 hXqs
          f.hom)).obj L)).obj K :=
  (coheratorPushforwardSheafHomIso hZ f hXqc hXqs hYqs adjX adjY L K).inv ≫
    QY.map (smallEtalePushforwardTrace hZ f hXqc hXqs hYqs L K)

/-- `pushforwardQcHomTrace` is the image under `Q_Y` of the trace map of `D(𝒪)`, read along the
identification of the coherators of Stacks 0GG4. -/
theorem pushforwardQcHomTrace_eq (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    pushforwardQcHomTrace hZ f hXqc hXqs hYqs adjX adjY L K =
      (coheratorPushforwardSheafHomIso hZ f hXqc hXqs hYqs adjX adjY L K).inv ≫
        QY.map (smallEtalePushforwardTrace hZ f hXqc hXqs hYqs L K) :=
  rfl

/-- The map `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)` of the internal Homs of `D_qc`
(`pushforwardQcHomTrace`) is an isomorphism for any right adjoints `Q_X`, `Q_Y` of the inclusions
`D_qc ⟶ D(𝒪)`, for `f : X ⟶ Y` with `X` quasi-compact quasi-separated and `Y` quasi-separated.  It
is AxiomMath's `AlgebraicGeometry.Space.isIso_coherator_map_smallEtalePushforwardTrace`
(Stacks 0E58) read along `AlgebraicGeometry.Space.coheratorPushforwardSheafHomIso`
(Stacks 0GG4). -/
theorem isIso_pushforwardQcHomTrace (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    IsIso (pushforwardQcHomTrace hZ f hXqc hXqs hYqs adjX adjY L K) := by
  rw [pushforwardQcHomTrace_eq]
  -- `Iso.isIso_inv` by hand: the structure sheaf is spelled `smallEtaleRingedSite.O` here and
  -- `Tensor.ringSheaf` in AxiomMath, and instance search does not identify the two.
  exact IsIso.comp_isIso' (Iso.isIso_inv _)
    (isIso_coherator_map_smallEtalePushforwardTrace hZ f hXqc hXqs hYqs adjY L K)

/-- **Remark 2.12** (unlabelled): for a morphism `f : X ⟶ Y` of quasi-compact quasi-separated
algebraic spaces, `L ∈ D_qc(X)` and `K ∈ D_qc(Y)`, the map
`Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)` of the internal Homs of `D_qc` is an isomorphism, where
`𝐑𝓗om` is the internal Hom of `D_qc` of Lemma 2.11 formed with the coherators of `X` and `Y`
(`coheratorAdj`).  It is the case of `isIso_pushforwardQcHomTrace` for the coherators.  The
remark's sentence that the first map of the display is not an isomorphism in general
(Stacks 0GEU) is a comment of the source and is not stated.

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
    IsIso (pushforwardQcHomTrace hZ f hXqc hXqs hYqs (coheratorAdj hZ X hXqc hXqs)
      (coheratorAdj hZ Y hYqc hYqs) L K) :=
  isIso_pushforwardQcHomTrace hZ f hXqc hXqs hYqs _ _ L K

end RelativeFM.Spaces
