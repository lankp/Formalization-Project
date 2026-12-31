/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteOfPresheaf/
TransitionNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.DatumChartLaws
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSitePresheaf

/-!
# Composition of transition isomorphisms on sections

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberChartSpaceHom`: the morphism of charts of the
  algebraic space of a chart given by a morphism of charts of `X`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm_base_comp`: the transition
  isomorphisms on sections compose, also after a change of the algebraic space.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- For a morphism of charts of `X`, the morphism from the first chart, as a chart of the algebraic
space of the second, to the identity chart. -/
def memberChartSpaceHom {j k : I} (V' : SmallEtale B S hS (Yi j).1)
    (V'' : SmallEtale B S hS (Yi k).1)
    (b : (smallEtalePostcomp B S hS (f k) (hf k)).obj V'' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V') :
    (smallEtalePostcomp B S hS (chartMap B S hS X b)
          (isEtale_chartMap B S hS X b)).obj (chartSpaceIdChart B S hS (Yi k) V'') ⟶
      chartSpaceIdChart B S hS (Yi j) V' :=
  ObjectProperty.homMk (CostructuredArrow.homMk b.hom.left (by rfl))

/-- The transition isomorphisms on sections are compatible with pullback along an étale morphism
and restriction. -/
theorem transitionSect_base_restrict (D : DescentDatum B S hS Yi f)
    {T T' : AlgebraicSpaces B S hS} (wv : T' ⟶ T) (hwv : IsEtale B S hS wv.hom) (i j : I)
    (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (hwvi : IsEtale B S hS (wv ≫ vi).hom) (hwvj : IsEtale B S hS (wv ≫ vj).hom)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    (hi' : (wv ≫ v) ≫ pairFst B S hS Yi f i j = wv ≫ vi)
    (hj' : (wv ≫ v) ≫ pairSnd B S hS Yi f i j = wv ≫ vj)
    (U : SmallEtale B S hS T'.1) (U₁ : SmallEtale B S hS T.1)
    (c : (smallEtalePostcomp B S hS wv hwv).obj U ⟶ U₁)
    (s : (D.F i).val.obj (Opposite.op ((smallEtalePostcomp B S hS vi hvi).obj U₁)))
    (t : (D.F i).val.obj (Opposite.op ((smallEtalePostcomp B S hS vi hvi).obj
      ((smallEtalePostcomp B S hS wv hwv).obj U))))
    (ht : t = (D.F i).val.map ((smallEtalePostcomp B S hS vi hvi).map c).op s)
    (e : (smallEtalePostcomp B S hS vj hvj).obj ((smallEtalePostcomp B S hS wv hwv).obj U) ⟶
      (smallEtalePostcomp B S hS vj hvj).obj U₁)
    (he : e = (smallEtalePostcomp B S hS vj hvj).map c) :
    etaleSect B S hS (wv ≫ vj) hwvj (D.F j) U
        ((transitionHom B S hS Yi f D i j (wv ≫ v) (wv ≫ vi) (wv ≫ vj) hi' hj').val.app
          (Opposite.op U)
          (etaleSectInv B S hS (wv ≫ vi) hwvi (D.F i) U t)) =
      ModuleCat.Hom.hom ((D.F j).val.map e.op)
        (etaleSect B S hS vj hvj (D.F j) U₁
          ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app (Opposite.op U₁)
            (etaleSectInv B S hS vi hvi (D.F i) U₁ s))) := by
  subst ht he
  exact (transitionSect_base B S hS Yi f D wv hwv i j v vi vj hvi hvj hwvi hwvj hi hj hi' hj' U
      ((D.F i).val.map ((smallEtalePostcomp B S hS vi hvi).map c).op s)).trans
    (transitionSect_restrict B S hS Yi f D i j v vi vj hvi hvj hi hj c s)

/-- `transitionSect_base_restrict`, with names for the two morphisms from the smaller algebraic
space. -/
theorem transitionSect_base_restrict_of_legs (D : DescentDatum B S hS Yi f)
    {T T' : AlgebraicSpaces B S hS} (wv : T' ⟶ T) (hwv : IsEtale B S hS wv.hom) (i j : I)
    (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (wvi : T' ⟶ Yi i) (wvj : T' ⟶ Yi j)
    (hwvi : IsEtale B S hS wvi.hom) (hwvj : IsEtale B S hS wvj.hom)
    (ewi : wvi = wv ≫ vi) (ewj : wvj = wv ≫ vj)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    (hi' : (wv ≫ v) ≫ pairFst B S hS Yi f i j = wvi)
    (hj' : (wv ≫ v) ≫ pairSnd B S hS Yi f i j = wvj)
    (U : SmallEtale B S hS T'.1) (U₁ : SmallEtale B S hS T.1)
    (c : (smallEtalePostcomp B S hS wv hwv).obj U ⟶ U₁)
    (s : (D.F i).val.obj (Opposite.op ((smallEtalePostcomp B S hS vi hvi).obj U₁)))
    (t : (D.F i).val.obj (Opposite.op ((smallEtalePostcomp B S hS wvi hwvi).obj U)))
    (cc : (smallEtalePostcomp B S hS wvi hwvi).obj U ⟶
      (smallEtalePostcomp B S hS vi hvi).obj U₁)
    (hcc : HEq cc ((smallEtalePostcomp B S hS vi hvi).map c))
    (ht : t = (D.F i).val.map cc.op s)
    (e : (smallEtalePostcomp B S hS wvj hwvj).obj U ⟶
      (smallEtalePostcomp B S hS vj hvj).obj U₁)
    (he : HEq e ((smallEtalePostcomp B S hS vj hvj).map c)) :
    etaleSect B S hS wvj hwvj (D.F j) U
        ((transitionHom B S hS Yi f D i j (wv ≫ v) wvi wvj hi' hj').val.app
          (Opposite.op U)
          (etaleSectInv B S hS wvi hwvi (D.F i) U t)) =
      ModuleCat.Hom.hom ((D.F j).val.map e.op)
        (etaleSect B S hS vj hvj (D.F j) U₁
          ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app (Opposite.op U₁)
            (etaleSectInv B S hS vi hvi (D.F i) U₁ s))) := by
  subst ewi ewj
  obtain rfl := eq_of_heq hcc
  obtain rfl := eq_of_heq he
  exact transitionSect_base_restrict B S hS Yi f D wv hwv i j v vi vj hvi hvj hwvi hwvj
    hi hj hi' hj' U U₁ c s t ht _ rfl

/-- The transition isomorphisms from `i` to `j` on `T` and from `j` to `k` on `T'` compose, on
sections restricted along an étale morphism `T' ⟶ T`, to that from `i` to `k`. -/
theorem transitionEtaleForm_base_comp (D : DescentDatum B S hS Yi f)
    {T T' : AlgebraicSpaces B S hS} (wv : T' ⟶ T) (hwv : IsEtale B S hS wv.hom) (i j k : I)
    (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (wvi : T' ⟶ Yi i) (wvj : T' ⟶ Yi j) (vk : T' ⟶ Yi k)
    (hwvi : IsEtale B S hS wvi.hom) (hwvj : IsEtale B S hS wvj.hom)
    (hvk : IsEtale B S hS vk.hom)
    (ewi : wvi = wv ≫ vi) (ewj : wvj = wv ≫ vj)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    (hi' : (wv ≫ v) ≫ pairFst B S hS Yi f i j = wvi)
    (hj' : (wv ≫ v) ≫ pairSnd B S hS Yi f i j = wvj)
    (vjk : T' ⟶ pair B S hS Yi f j k) (vik : T' ⟶ pair B S hS Yi f i k)
    (hjk₀ : vjk ≫ pairFst B S hS Yi f j k = wvj)
    (hjk₁ : vjk ≫ pairSnd B S hS Yi f j k = vk)
    (hik₀ : vik ≫ pairFst B S hS Yi f i k = wvi)
    (hik₁ : vik ≫ pairSnd B S hS Yi f i k = vk)
    (U : SmallEtale B S hS T'.1) (U₁ : SmallEtale B S hS T.1)
    (c : (smallEtalePostcomp B S hS wv hwv).obj U ⟶ U₁)
    (s : (D.F i).val.obj (Opposite.op ((smallEtalePostcomp B S hS vi hvi).obj U₁)))
    (t : (D.F i).val.obj (Opposite.op ((smallEtalePostcomp B S hS wvi hwvi).obj U)))
    (cc : (smallEtalePostcomp B S hS wvi hwvi).obj U ⟶
      (smallEtalePostcomp B S hS vi hvi).obj U₁)
    (hcc : HEq cc ((smallEtalePostcomp B S hS vi hvi).map c))
    (ht : t = (D.F i).val.map cc.op s)
    (e : (smallEtalePostcomp B S hS wvj hwvj).obj U ⟶
      (smallEtalePostcomp B S hS vj hvj).obj U₁)
    (he : HEq e ((smallEtalePostcomp B S hS vj hvj).map c)) :
    (transitionEtaleForm B S hS Yi f D j k vjk wvj vk hwvj hvk hjk₀ hjk₁).val.app
        (Opposite.op U)
        (ModuleCat.Hom.hom ((D.F j).val.map e.op)
          ((transitionEtaleForm B S hS Yi f D i j v vi vj hvi hvj hi hj).val.app
            (Opposite.op U₁) s)) =
      (transitionEtaleForm B S hS Yi f D i k vik wvi vk hwvi hvk hik₀ hik₁).val.app
        (Opposite.op U) t :=
  (apply_congr (transitionEtaleForm_val_app_apply B S hS Yi f D i j v vi vj hvi hvj hi hj U₁ s)
      (fun z ↦ (transitionEtaleForm B S hS Yi f D j k vjk wvj vk hwvj hvk hjk₀ hjk₁).val.app
        (Opposite.op U) (ModuleCat.Hom.hom ((D.F j).val.map e.op) z))).trans
    ((apply_congr (transitionSect_base_restrict_of_legs B S hS Yi f D wv hwv i j v vi vj hvi hvj
          wvi wvj hwvi hwvj ewi ewj hi hj hi' hj' U U₁ c s t cc hcc ht e he).symm
        (fun z ↦ (transitionEtaleForm B S hS Yi f D j k vjk wvj vk hwvj hvk hjk₀ hjk₁).val.app
          (Opposite.op U) z)).trans
      ((transitionEtaleForm_val_app_apply B S hS Yi f D j k vjk wvj vk hwvj hvk hjk₀ hjk₁ U
            (etaleSect B S hS wvj hwvj (D.F j) U
              ((transitionHom B S hS Yi f D i j (wv ≫ v) wvi wvj hi' hj').val.app
                (Opposite.op U) (etaleSectInv B S hS wvi hwvi (D.F i) U t)))).trans
        ((transitionSect_comp B S hS Yi f D i j k T' wvi wvj vk hwvi hwvj hvk
              (wv ≫ v) vjk vik hi' hj' hjk₀ hjk₁ hik₀ hik₁ U t).trans
          (transitionEtaleForm_val_app_apply B S hS Yi f D i k vik wvi vk hwvi hvk hik₀ hik₁
            U t).symm)))

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
