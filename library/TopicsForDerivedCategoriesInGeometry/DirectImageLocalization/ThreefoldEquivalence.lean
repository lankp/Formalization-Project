/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Schemes
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.DimensionSemicontinuity
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Birational.ConnectedFibers
import SchemeTheory.Varieties.Curve.ModificationCurve
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Equivalence
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Threefold

/-!
# Direct images along proper birational morphisms from threefolds

Let `f : Y ⟶ X` be a proper birational morphism of integral Noetherian algebraic spaces with
`𝒪_X ≅ Rf_*𝒪_Y` and `dim Y ≤ 3`.  Then `Φ^Z_f` is an equivalence for every closed `Z ⊆ |X|`.

## Main results

* `DCAG.AlgebraicSpace.IsBirationalHom.isEquivalence_quotientPush`: the equivalence.
* `DCAG.AlgebraicSpace.IsBirationalHom.isEquivalence_quotientPush_schemeSpaceMap`: the case
  of a morphism from a reduced scheme to an integral scheme of dimension at most three.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark A.8.

## Tags

birational morphism, Verdier quotient, localization, resolution of singularities, threefold
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace.IsBirationalHom

open DCAG.DirectImageLocalization

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark A.8** (`rem:cd2-shen-sun`), threefolds: let `f : Y ⟶ X` be a proper birational morphism
of integral Noetherian algebraic spaces with `dim Y ≤ 3` and `𝒪_X ≅ Rf_*𝒪_Y`.  Then `Φ^Z_f` is an
equivalence for every closed subset `Z` of `|X|`.

Source statement: "Let $f\colon Y \to X$ be a proper birational morphism of integral Noetherian
algebraic spaces with $\dim Y \leq 3$ and $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.  By
[Corollary A.7] and [Theorem A.5], $\Phi^Z_f$ is an equivalence for every closed subset
$Z \subseteq |X|$." -/
@[paper Lan26m "rem:cd2-shen-sun" "(threefolds)"]
theorem isEquivalence_quotientPush {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (h : IsBirationalHom f) (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (hXi : IsIntegralSpace B S hS X.1) (hYi : IsIntegralSpace B S hS Y.1)
    (hd : dimension B S hS Y.1 Y.2 ≤ 3) (hu : IsStructureUnitIso f) {Z : Set (Pts X)}
    (hZ : IsClosed Z) : (quotientPush f hX hf hZ).IsEquivalence :=
  DirectImageLocalization.isEquivalence_quotientPush f hX hf hu
    (h.fibreDimensionLE_two hX hf hXi hYi hd) hZ

/-- **Remark A.8** (`rem:cd2-shen-sun`), resolutions of threefolds: let `h : V ⟶ T` be a proper
birational morphism from a reduced scheme to an integral Noetherian scheme of dimension at most
three, with `𝒪_T ≅ Rh_*𝒪_V`.  Then `Φ^Z_h` is an equivalence for every closed subset `Z` of `|T|`.

Source statement: "This applies to a resolution of singularities $f\colon Y \to X$ (see
[Corollary 11.16]) of a variety $X$ of dimension three over a field $k$ with
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$."

A variety is an integral scheme that is separated and of finite type over $k$, and the source of a
resolution of singularities is a regular scheme; so the hypotheses here are weaker. -/
@[paper Lan26m "rem:cd2-shen-sun" "(resolutions)"]
theorem isEquivalence_quotientPush_schemeSpaceMap {V T : BigFppfOver B S hS} {h : V ⟶ T}
    (hb : IsBirationalHom (schemeSpaceMap h))
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj T)]
    [IsReduced ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)]
    (hd : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj T) ≤ 3)
    (hu : IsStructureUnitIso (schemeSpaceMap h)) {Z : Set (Pts (schemeSpace T))}
    (hZ : IsClosed Z) :
    (quotientPush (schemeSpaceMap h) (isNoetherian_yoneda_of_isNoetherian T)
      (isProper_yoneda_map B S hS h inferInstance) hZ).IsEquivalence := by
  have hb' := (isBirationalHom_schemeSpaceMap_iff h).1 hb
  have := hb'.isIntegral
  have hi (R : BigFppfOver B S hS) [IsIntegral ((BigFppfOver.toScheme B S hS).obj R)] :
      IsIntegralSpace B S hS (schemeSpace R).1 :=
    ⟨hasEtaleLocalProperty_of_representable B S hS _ (fun T : Scheme.{u} ↦ IsReduced T) R
      (Iso.refl _) inferInstance, isDecentSpace_yoneda B S hS R,
      (schemePointsHomeomorph B S hS R).irreducibleSpace_iff.2 inferInstance⟩
  exact hb.isEquivalence_quotientPush _ _ (hi T) (hi V)
    ((dimension_yoneda_eq_topologicalKrullDim B S hS V).trans_le <|
      (hb'.topologicalKrullDim_eq_of_isClosedMap (Scheme.Hom.isClosedMap _)).trans_le hd) hu hZ

end DCAG.AlgebraicSpace.IsBirationalHom
