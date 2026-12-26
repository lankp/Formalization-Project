/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Examples.EllipticFibration.EndGlobalFunctions
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesH01Inputs
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperNormalIntegralChart

/-!
# The structure map generates the global functions of a curve of genus one

Guisado Villalgordo–Lank (GL26), §11, proof of **Theorem 1.7**
(`thm:elliptic_fibration_autoequivalence`).  For a representative `Spec k ⟶ X` of a point and
`π : W ⟶ Spec k` a proper genus-one curve, with `g = schemeSpaceMap π` and
`g^♯ : 𝒪_{Spec k} ⟶ g_*𝒪_W`, every endomorphism `m` of `𝒪_W` satisfies `s₀ ≫ g^♯ = g^♯ ≫ g_*m`
for an endomorphism `s₀` of `𝒪_{Spec k}`
(`exists_comp_unitStructureMap_eq_of_isGenusOneCurve`).  Hence every endomorphism of `𝒪_W` in
`D(𝒪_W)` is the pullback of an endomorphism of `𝒪_{Spec k}`
(`exists_end_structureObj_eq_pull_of_isGenusOneCurve`).

## Main results

* `exists_comp_unitStructureMap_eq_of_isGenusOneCurve`: the structure map generates the global
  functions.
* `exists_end_structureObj_eq_pull_of_isGenusOneCurve`: endomorphisms of `𝒪_W` come from the base
  field.

## Implementation notes

### Proof

The structure map `g^♯` generates the global functions of `W` when `π^♯ : k ⟶ Γ(W, 𝒪_W)` is
surjective (`exists_comp_unitStructureMap_eq_of_surjective`), and `π^♯` is an isomorphism by
Stacks 0BUG (7) (`Elliptic.IsGenusOneCurve.isIso_globalSections`).

## References

* [GL26] Theorem 1.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BUG.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Examples.Elliptic


universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open FourierMukai.AlgebraicSpace in
/-- **On a proper genus-one curve over a field, the structure map generates the global functions**
(`H⁰(W, 𝒪_W) = k`, Stacks 0BUG (7), read on modules): for `π : W ⟶ Spec k` a proper curve of genus
one over a field-valued point `x : Spec k ⟶ X`, with `g = schemeSpaceMap π` and
`g^♯ : 𝒪_{Spec k} ⟶ g_*𝒪_W` (AxiomMath's `RingedToposHom.unitStructureMap`), every endomorphism
`m` of the unit module `𝒪_W` satisfies `g^♯ ≫ g_*(m) = s₀ ≫ g^♯` for an endomorphism `s₀` of
`𝒪_{Spec k}`: on global sections, every global function `m(1)` of `W` is `π^♯(s₀(1))`.  For GL26
Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`). -/
theorem exists_comp_unitStructureMap_eq_of_isGenusOneCurve {X : AlgebraicSpaces B S hS}
    (x : Representative X) {W : BigFppfOver B S hS} (π : W ⟶ x.siteObject B S hS X.1)
    (hπ : IsGenusOneCurve ((BigFppfOver.toScheme B S hS).map π))
    (hprop : IsProper ((BigFppfOver.toScheme B S hS).map π))
    (m : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (schemeSpace W)) ⟶
      SheafOfModules.unit _) :
    ∃ s₀ : SheafOfModules.unit (ringedToposStructureRingSheaf B S hS x.space) ⟶
        SheafOfModules.unit _,
      s₀ ≫ RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS (schemeSpaceMap π)) =
        RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS (schemeSpaceMap π)) ≫
          (smallEtaleRingedToposHom B S hS (schemeSpaceMap π)).pushforwardModules.map m := by
  have hiso := hπ.isIso_globalSections
  have : IsIso ((BigFppfOver.toScheme B S hS).map π).appTop :=
    IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of x.carrier)).inv _
  exact exists_comp_unitStructureMap_eq_of_surjective π
    (ConcreteCategory.bijective_of_isIso ((BigFppfOver.toScheme B S hS).map π).appTop).2 m

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform in
/-- **Endomorphisms of `𝒪_W` come from the base field**, on a proper curve of genus one
`π : W ⟶ Spec k` over a field-valued point `Spec k` of an algebraic space, seen as a morphism of
algebraic spaces: every `t : 𝒪_W ⟶ 𝒪_W` in `D(𝒪_W)` is `Lπ^*s` for an endomorphism `s` of
`𝒪_{Spec k}`, up to `Lπ^*𝒪_{Spec k} ≅ 𝒪_W` (`H⁰(W, 𝒪_W) = k`, Stacks 0BUG (7)).  For GL26
Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`); from
`exists_comp_unitStructureMap_eq_of_isGenusOneCurve` by
`Elliptic.exists_eq_pull_map_of_forall_exists_comp_unitStructureMap`. -/
theorem exists_end_structureObj_eq_pull_of_isGenusOneCurve {X : AlgebraicSpaces B S hS}
    (x : Representative X) {W : BigFppfOver B S hS} (π : W ⟶ x.siteObject B S hS X.1)
    (hπ : IsGenusOneCurve ((BigFppfOver.toScheme B S hS).map π))
    (hprop : IsProper ((BigFppfOver.toScheme B S hS).map π))
    (t : structureObj (schemeSpace W) ⟶ structureObj (schemeSpace W)) :
    ∃ s : structureObj x.space ⟶ structureObj x.space,
      t = (Elliptic.pullStructureIso (schemeSpaceMap π)).inv ≫ (pull (schemeSpaceMap π)).map s ≫
        (Elliptic.pullStructureIso (schemeSpaceMap π)).hom :=
  exists_eq_pull_map_of_forall_exists_comp_unitStructureMap (schemeSpaceMap π)
    (exists_comp_unitStructureMap_eq_of_isGenusOneCurve x π hπ hprop) t

end FourierMukai.Examples.Elliptic
