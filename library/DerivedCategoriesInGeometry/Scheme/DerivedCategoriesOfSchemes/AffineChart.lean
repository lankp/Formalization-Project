/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffineChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.Tags.StacksAttribute

/-!
# Cartesian affine-open charts for a base-change square of schemes

Let `X' = X ×_S S'` for morphisms of schemes `f : X ⟶ S` and `g : S' ⟶ S`. A chart consists of
affine opens `U ⊆ X` and `V' ⊆ S'` that map into an affine open `V ⊆ S`, and of `U' = V' ×_V U`.
These are the data of conditions (2) and (3) of [Stacks, Tag 0DJ8]. Every such `U'` is an open of
`X'`.

## Main definitions

* `AlgebraicGeometry.BaseChangeChart`: a Cartesian affine-open chart — the quadruple
  `U, V, V', U'` of [Stacks, Tag 0DJ8] (2), presented by its four coordinate rings, the three open
  immersions from their spectra, the four induced ring maps and the pushout square
  `𝒪_{X'}(U') = 𝒪_X(U) ⊗_{𝒪_S(V)} 𝒪_{S'}(V')` that expresses `U' = V' ×_V U`.
* `AlgebraicGeometry.BaseChangeChart.ofAffineOpens`: the chart built from affine opens
  `U ⊆ X`, `V ⊆ S`, `V' ⊆ S'` with `f(U) ⊆ V` and `g(V') ⊆ V`.

## Main results

* `AlgebraicGeometry.BaseChangeChart.isOpenImmersion_incU'`: `U'` is an open of `X'`. The
  structure imposes no open-immersion hypothesis on `Spec 𝒪_{X'}(U') ⟶ X'`; once the outer
  square is cartesian this is automatic, `U'` being the base change of `U ⊆ X` and `V' ⊆ S'`
  over `V ⊆ S`.

## References

* [Stacks, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- A Cartesian affine-open chart for a base-change square of schemes. This is the
quadruple `U, V, V', U'` of [Stacks, Tag 0DJ8] (2): affine opens `U ⊆ X` and `V' ⊆ S'` both mapping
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

/-- `U'` is an open of `X'`. The structure imposes no open-immersion hypothesis on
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

/-- Affine opens `V ⊆ S`, `U ⊆ X` and `V' ⊆ S'` with `f(U) ⊆ V` and `g(V') ⊆ V`, and a pushout of
their coordinate rings, form a chart. Its morphism to `X'` is the one into the cartesian square. -/
@[simps]
public def ofIsPushout (sq : IsPullback g' f' f g) {R A R' A' : CommRingCat.{u}}
    (incV : Spec R ⟶ S) (incU : Spec A ⟶ X) (incV' : Spec R' ⟶ S') [IsOpenImmersion incV]
    [IsOpenImmersion incU] [IsOpenImmersion incV'] {a : R ⟶ A} {b : R ⟶ R'} {c : A ⟶ A'}
    {d : R' ⟶ A'} (wU : incU ≫ f = Spec.map a ≫ incV) (wV' : incV' ≫ g = Spec.map b ≫ incV)
    (h : IsPushout a b c d) : BaseChangeChart f g f' g' where
  R := R
  A := A
  R' := R'
  A' := A'
  incV := incV
  incU := incU
  incV' := incV'
  incU' := sq.lift (Spec.map c ≫ incU) (Spec.map d ≫ incV') (by
    rw [Category.assoc, Category.assoc, wU, wV', ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, h.w])
  isOpenImmersion_incV := inferInstance
  isOpenImmersion_incU := inferInstance
  isOpenImmersion_incV' := inferInstance
  a := a
  b := b
  c := c
  d := d
  wU := wU
  wV' := wV'
  wU'U := sq.lift_fst _ _ _
  wU'V' := sq.lift_snd _ _ _
  isPushout := h

/-- The chart on given affine opens. For affine opens `U ⊆ X`, `V ⊆ S`, `V' ⊆ S'` with
`f(U) ⊆ V` and `g(V') ⊆ V`, the coordinate rings and the tensor product
`𝒪_X(U) ⊗_{𝒪_S(V)} 𝒪_{S'}(V')` form a chart, its `U'` being the canonical open
`V' ×_V U` of `X'`. -/
@[stacks 0DJ8 "the chart on a triple of affine opens"]
public def ofAffineOpens (sq : IsPullback g' f' f g)
    (U : X.Opens) (V : S.Opens) (V' : S'.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (hUV : U ≤ f ⁻¹ᵁ V) (hV'V : V' ≤ g ⁻¹ᵁ V) : BaseChangeChart f g f' g' := by
  letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  letI : Algebra Γ(S, V) Γ(S', V') := (g.appLE V V' hV'V).hom.toAlgebra
  exact ofIsPushout sq hV.fromSpec hU.fromSpec hV'.fromSpec
    (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU hUV).symm
    (IsAffineOpen.SpecMap_appLE_fromSpec g hV hV' hV'V).symm
    (CommRingCat.isPushout_tensorProduct Γ(S, V) Γ(X, U) Γ(S', V'))

end BaseChangeChart

end AlgebraicGeometry
