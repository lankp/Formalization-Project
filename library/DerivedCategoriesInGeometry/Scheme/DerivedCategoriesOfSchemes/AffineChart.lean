/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffineChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.Tags.StacksAttribute

/-!
# Cartesian affine-open charts for a base-change square of schemes

Let

```
X' --g'--> X
|          |
f'         f
v          v
S' --g---> S
```

be a cartesian diagram of schemes. Conditions (2) and (3) of Stacks 0DJ8 quantify over the
data of affine opens `U ⊆ X` and `V' ⊆ S'` both mapping into an affine open `V ⊆ S`, together
with `U' = V' ×_V U`. This module packages that data as a structure and proves the two facts
about it that the source proof uses without comment: that `U'` really is an open of `X'`, and
that every point of `X'` lies in such a `U'`.

Nothing here mentions a derived category, so none of it depends on a choice of model for the
derived category of sheaves of modules.

## Main definitions

* `AlgebraicGeometry.BaseChangeChart`: a Cartesian affine-open chart — the quadruple
  `U, V, V', U'` of Stacks 0DJ8 (2), presented by its four coordinate rings, the three open
  immersions from their spectra, the four induced ring maps and the pushout square
  `𝒪_{X'}(U') = 𝒪_X(U) ⊗_{𝒪_S(V)} 𝒪_{S'}(V')` that expresses `U' = V' ×_V U`.
* `AlgebraicGeometry.BaseChangeChart.ofAffineOpens`: the chart built from affine opens
  `U ⊆ X`, `V ⊆ S`, `V' ⊆ S'` with `f(U) ⊆ V` and `g(V') ⊆ V`.

## Main results

* `AlgebraicGeometry.BaseChangeChart.isOpenImmersion_incU'`: `U'` is an open of `X'`. The
  structure imposes no open-immersion hypothesis on `Spec 𝒪_{X'}(U') ⟶ X'`; once the outer
  square is cartesian this is automatic, `U'` being the base change of `U ⊆ X` and `V' ⊆ S'`
  over `V ⊆ S`.

## Implementation notes

A chart records `U ⊆ X`, `V ⊆ S`, `V' ⊆ S'` as open immersions from affine schemes rather than
as affine opens, because the ring maps and the pushout square are what the cohomological
statements of Stacks 0DJ8 consume. `BaseChangeChart.ofAffineOpens` is the translation from the
affine-open presentation, and `exists_baseChangeChart_covering` goes through it.

The pushout square `IsPushout a b c d` is `𝒪_{X'}(U') = 𝒪_X(U) ⊗_{𝒪_S(V)} 𝒪_{S'}(V')`, which
is the ring-level form of `U' = V' ×_V U`; `isPullback_SpecMap_of_isPushout` converts it back to
a pullback of affine schemes, and that is how `isOpenImmersion_incU'` is proved.

## References

* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- **A Cartesian affine-open chart for a base-change square of schemes.** This is the
quadruple `U, V, V', U'` of Stacks 0DJ8 (2): affine opens `U ⊆ X` and `V' ⊆ S'` both mapping
into an affine open `V ⊆ S`, together with `U' = V' ×_V U`, the last expressed by the pushout
square of coordinate rings. -/
@[stacks 0DJ8 "the Cartesian affine-open chart quantified over in (2) and (3)"]
public structure BaseChangeChart {X X' S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (f' : X' ⟶ S') (g' : X' ⟶ X) where
  /-- The coordinate ring `𝒪_S(V)` of the affine open `V ⊆ S`. -/
  R : CommRingCat.{u}
  /-- The coordinate ring `𝒪_X(U)` of the affine open `U ⊆ X`. -/
  A : CommRingCat.{u}
  /-- The coordinate ring `𝒪_{S'}(V')` of the affine open `V' ⊆ S'`. -/
  R' : CommRingCat.{u}
  /-- The coordinate ring `𝒪_{X'}(U')` of `U' = V' ×_V U`. -/
  A' : CommRingCat.{u}
  /-- The affine open `V ⊆ S`. -/
  incV : Spec R ⟶ S
  /-- The affine open `U ⊆ X`. -/
  incU : Spec A ⟶ X
  /-- The affine open `V' ⊆ S'`. -/
  incV' : Spec R' ⟶ S'
  /-- The open `U' = V' ×_V U` of `X'`. -/
  incU' : Spec A' ⟶ X'
  /-- `V` is an open of `S`. -/
  isOpenImmersion_incV : IsOpenImmersion incV
  /-- `U` is an open of `X`. -/
  isOpenImmersion_incU : IsOpenImmersion incU
  /-- `V'` is an open of `S'`. -/
  isOpenImmersion_incV' : IsOpenImmersion incV'
  /-- The map `𝒪_S(V) → 𝒪_X(U)` induced by `f(U) ⊆ V`. -/
  a : R ⟶ A
  /-- The map `𝒪_S(V) → 𝒪_{S'}(V')` induced by `g(V') ⊆ V`. -/
  b : R ⟶ R'
  /-- The map `𝒪_X(U) → 𝒪_{X'}(U')`. -/
  c : A ⟶ A'
  /-- The map `𝒪_{S'}(V') → 𝒪_{X'}(U')`. -/
  d : R' ⟶ A'
  /-- `U` maps into `V`. -/
  wU : incU ≫ f = Spec.map a ≫ incV
  /-- `V'` maps into `V`. -/
  wV' : incV' ≫ g = Spec.map b ≫ incV
  /-- `U'` maps into `U`. -/
  wU'U : incU' ≫ g' = Spec.map c ≫ incU
  /-- `U'` maps into `V'`. -/
  wU'V' : incU' ≫ f' = Spec.map d ≫ incV'
  /-- `U' = V' ×_V U`, i.e. `𝒪_{X'}(U') = 𝒪_X(U) ⊗_{𝒪_S(V)} 𝒪_{S'}(V')`. -/
  isPushout : IsPushout a b c d

namespace BaseChangeChart

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'}
  {g' : X' ⟶ X}

/-- **`U'` is an open of `X'`.** The structure imposes no open-immersion hypothesis on
`Spec 𝒪_{X'}(U') ⟶ X'`: once the outer square is cartesian the chart data determine that
morphism uniquely, and it is then automatically an open immersion, being the base change of
`U ⊆ X` and `V' ⊆ S'` over `V ⊆ S`. -/
@[stacks 0DJ8 "the U' of a chart is an open of X'"]
public theorem isOpenImmersion_incU' (sq : IsPullback g' f' f g)
    (ch : BaseChangeChart f g f' g') : IsOpenImmersion ch.incU' := by
  let inner := isPullback_SpecMap_of_isPushout ch.a ch.b ch.c ch.d ch.isPushout
  let q := pullback.map (Spec.map ch.a) (Spec.map ch.b) f g
    ch.incU ch.incV' ch.incV ch.wU.symm ch.wV'.symm
  have : IsOpenImmersion ch.incU := ch.isOpenImmersion_incU
  have : IsOpenImmersion ch.incV := ch.isOpenImmersion_incV
  have : IsOpenImmersion ch.incV' := ch.isOpenImmersion_incV'
  have he : ch.incU' = inner.isoPullback.hom ≫ q ≫ sq.isoPullback.inv := by
    apply sq.hom_ext
    · simp only [Category.assoc, sq.isoPullback_inv_fst]
      change ch.incU' ≫ g' = inner.isoPullback.hom ≫
        (pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst f g)
      dsimp only [pullback.map]
      rw [pullback.lift_fst, ← Category.assoc, inner.isoPullback_hom_fst]
      exact ch.wU'U
    · simp only [Category.assoc, sq.isoPullback_inv_snd]
      change ch.incU' ≫ f' = inner.isoPullback.hom ≫
        (pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.snd f g)
      dsimp only [pullback.map]
      rw [pullback.lift_snd, ← Category.assoc, inner.isoPullback_hom_snd]
      exact ch.wU'V'
  rw [he]
  dsimp only [q]
  infer_instance

/-- **The chart on given affine opens.** For affine opens `U ⊆ X`, `V ⊆ S`, `V' ⊆ S'` with
`f(U) ⊆ V` and `g(V') ⊆ V`, the coordinate rings and the tensor product
`𝒪_X(U) ⊗_{𝒪_S(V)} 𝒪_{S'}(V')` form a chart, its `U'` being the canonical open
`V' ×_V U` of `X'`. -/
@[stacks 0DJ8 "the chart on a triple of affine opens"]
public def ofAffineOpens (sq : IsPullback g' f' f g)
    (U : X.Opens) (V : S.Opens) (V' : S'.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (hUV : U ≤ f ⁻¹ᵁ V) (hV'V : V' ≤ g ⁻¹ᵁ V) : BaseChangeChart f g f' g' := by
  let R : CommRingCat := CommRingCat.of Γ(S, V)
  let A : CommRingCat := CommRingCat.of Γ(X, U)
  let R' : CommRingCat := CommRingCat.of Γ(S', V')
  let a : R ⟶ A := f.appLE V U hUV
  let b : R ⟶ R' := g.appLE V V' hV'V
  letI : Algebra Γ(S, V) Γ(X, U) := a.hom.toAlgebra
  letI : Algebra Γ(S, V) Γ(S', V') := b.hom.toAlgebra
  let A' : CommRingCat := CommRingCat.of (Γ(X, U) ⊗[Γ(S, V)] Γ(S', V'))
  let c : A ⟶ A' := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
  let d : R' ⟶ A' := CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let incU : Spec A ⟶ X := hU.fromSpec
  let incV : Spec R ⟶ S := hV.fromSpec
  let incV' : Spec R' ⟶ S' := hV'.fromSpec
  let α := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(X, U)))
  let β := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) Γ(S', V')))
  let e := pullbackSpecIso Γ(S, V) Γ(X, U) Γ(S', V')
  have hefst : e.inv ≫ pullback.fst α β = Spec.map c :=
    pullbackSpecIso_inv_fst Γ(S, V) Γ(X, U) Γ(S', V')
  have hesnd : e.inv ≫ pullback.snd α β = Spec.map d :=
    pullbackSpecIso_inv_snd Γ(S, V) Γ(X, U) Γ(S', V')
  have hwU : α ≫ incV = incU ≫ f := IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV
  have hwV' : β ≫ incV = incV' ≫ g := IsAffineOpen.SpecMap_appLE_fromSpec g hV hV' hV'V
  let q : pullback α β ⟶ pullback f g := pullback.map α β f g incU incV' incV hwU hwV'
  have hqf : q ≫ pullback.fst f g = pullback.fst α β ≫ incU := by
    dsimp only [q, pullback.map]
    rw [pullback.lift_fst]
  have hqg : q ≫ pullback.snd f g = pullback.snd α β ≫ incV' := by
    dsimp only [q, pullback.map]
    rw [pullback.lift_snd]
  let incU' : Spec A' ⟶ X' := e.inv ≫ q ≫ sq.isoPullback.inv
  refine ⟨R, A, R', A', incV, incU, incV', incU', hV.isOpenImmersion_fromSpec,
    hU.isOpenImmersion_fromSpec, hV'.isOpenImmersion_fromSpec, a, b, c, d,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV).symm
  · exact (IsAffineOpen.SpecMap_appLE_fromSpec g hV hV' hV'V).symm
  · dsimp only [incU']
    calc
      e.inv ≫ q ≫ sq.isoPullback.inv ≫ g' = e.inv ≫ q ≫ pullback.fst f g := by
        simp [sq.isoPullback_inv_fst]
      _ = e.inv ≫ pullback.fst α β ≫ incU := by rw [hqf]
      _ = Spec.map c ≫ incU := by rw [← Category.assoc, hefst]
  · dsimp only [incU']
    calc
      e.inv ≫ q ≫ sq.isoPullback.inv ≫ f' = e.inv ≫ q ≫ pullback.snd f g := by
        simp [sq.isoPullback_inv_snd]
      _ = e.inv ≫ pullback.snd α β ≫ incV' := by rw [hqg]
      _ = Spec.map d ≫ incV' := by rw [← Category.assoc, hesnd]
  · exact CommRingCat.isPushout_tensorProduct Γ(S, V) Γ(X, U) Γ(S', V')

end BaseChangeChart

end AlgebraicGeometry

end
