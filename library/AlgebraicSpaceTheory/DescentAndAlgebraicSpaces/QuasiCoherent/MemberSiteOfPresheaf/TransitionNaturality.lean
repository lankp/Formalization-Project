/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteOfPresheaf/TransitionNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSitePresheaf

/-!
# The transition of a descent datum: bundled legs, naturality and change of test space

The bundled data `.TransitionLegs` a reading of the transition depends on, with its two
readings and their congruences; the identity law of the restriction map of the presheaf on the
charts of the members; the morphism of charts `.memberChartSpaceHom` a morphism of the site
induces on the chart spaces; and the naturality of the transition in the chart and its change of
test space, on variables, joined into the composition law `.transitionEtaleForm_base_comp`.

All names are in the namespace `AlgebraicGeometry.Space.QuasiCoherentDescent`; the overview and
the implementation notes are in the module docstring of
`DescentAndAlgebraicSpaces/QuasiCoherent/MemberSiteOfPresheaf/Coercions.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-! ### The data a reading of the transition depends on, bundled -/

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-! ### The morphism of charts a morphism of the site induces on the chart spaces -/

/-- **The morphism of charts of the chart space of the source chart of a morphism of the site of
the charts of the members, onto the identity chart of the chart space of the target chart.**  Its
underlying morphism of the big fppf site is the one the morphism of the site carries, and the
triangle over the chart space is the one that morphism commutes.

It is written out rather than taken from the terminality
`AlgebraicGeometry.Space.isTerminalIdEtaleChart` of the identity chart, which would give the same
morphism: see the implementation notes. -/
def memberChartSpaceHom {j k : I} (V' : SmallEtale B S hS (Yi j).1)
    (V'' : SmallEtale B S hS (Yi k).1)
    (b : (smallEtalePostcomp B S hS (f k) (hf k)).obj V'' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V') :
    (smallEtalePostcomp B S hS (chartMap B S hS X b)
          (isEtale_chartMap B S hS X b)).obj (chartSpaceIdChart B S hS (Yi k) V'') ⟶
      chartSpaceIdChart B S hS (Yi j) V' :=
  ObjectProperty.homMk (CostructuredArrow.homMk b.hom.left (by rfl))

/-! ### The naturality of the transition in the chart, on variables -/

/-- **The change of test space composed with the naturality in the chart, as one law on
variables.**  This is
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionSect_base` followed by
`.transitionSect_restrict`, joined **inside a statement all of whose charts, legs and sections
are variables**, where the middle term of the join is one and the same term on the nose.

Joining the two at a consumer's concrete charts instead is out of reach: both
instantiations elaborate, their middle terms print character-for-character alike, and `Eq.trans`
between them times out at `isDefEq` — the two carry the chart of the smaller test space in the
two spellings `(smallEtalePostcomp (wv ≫ vj) _).obj U` and `(smallEtalePostcomp vj _).obj
((smallEtalePostcomp wv _).obj U)`, and identifying those inside the ambient type of an equation
between two readings of the transition is the operation this material does not support.  Here
they are the same variable.

The restricted section and the restriction of the target are carried as variables identified by
hypotheses, in the shape of `.memberTransitionSect_restrict` and for the same reason. -/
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
            (etaleSectInv B S hS vi hvi (D.F i) U₁ s))) :=
  by
  subst ht he
  exact (transitionSect_base B S hS Yi f D wv hwv i j v vi vj hvi hvj hwvi hwvj hi hj hi' hj' U
      ((D.F i).val.map ((smallEtalePostcomp B S hS vi hvi).map c).op s)).trans
    (transitionSect_restrict B S hS Yi f D i j v vi vj hvi hvj hi hj c s)

/-! ### The change of test space with the legs of the smaller test space as variables -/

/-- **The change of test space composed with the naturality in the chart, with the two legs of
the smaller test space carried as variables.**  This is `.transitionSect_base_restrict` restated
so that the legs `wvi`, `wvj` over the smaller test space are opaque, identified with the
composites `wv ≫ vi` and `wv ≫ vj` by hypotheses, and so that **every section and every
connecting morphism on the side of the smaller test space is typed through those variables**.

That last point is the whole content.  The implementation notes record a type error for the naive
restatement: with the leg a variable and the connecting morphism of charts still spelled
`(smallEtalePostcomp vi hvi).map c`, the two sides of the hypothesis `ht` have types the
elaborator cannot reconcile, and the statement does not elaborate at all.  Carrying that morphism
as a variable `cc` too, related to `(smallEtalePostcomp vi hvi).map c` by `HEq`, removes the
mismatch: each side of every hypothesis is then written in one spelling only, and the two
spellings meet exactly once, inside this proof, where `subst` has made them one term.

A consumer instantiates it at **its own** spelling of the two legs — at the charts of the members
`memberChartMap V V'' (b ≫ a)` and `memberChartMap V' V'' b` — and discharges `ewi`, `ewj` by
`rfl`.  No leg is ever respelled afterwards, which is what the earlier shapes could not avoid. -/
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

/-! ### The whole join of the composition law, on variables -/

/-- **THE COMPOSITION LAW OF THE TRANSITION ACROSS A CHANGE OF TEST SPACE, on variables.**  For
a morphism `wv : T' ⟶ T` of test spaces, the transition from `i` to `j` read over `T` and
restricted along `wv`, followed by the transition from `j` to `k` read over `T'`, is the
transition from `i` to `k` read over `T'`.

This is the whole of `map_comp` of the presheaf of abelian groups on the charts of the members,
with the charts, the legs, the sections and the two connecting morphisms all opaque.  It is the
bridge `.transitionEtaleForm_val_app_apply` at each of the three transitions,
`.transitionSect_base_restrict_of_legs` for the change of test space and the naturality in the
chart, and
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionSect_comp` — the cocycle — for the join
of the two transitions over `T'`. -/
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
      (fun z => (transitionEtaleForm B S hS Yi f D j k vjk wvj vk hwvj hvk hjk₀ hjk₁).val.app
        (Opposite.op U) (ModuleCat.Hom.hom ((D.F j).val.map e.op) z))).trans
    ((apply_congr (transitionSect_base_restrict_of_legs B S hS Yi f D wv hwv i j v vi vj hvi hvj
          wvi wvj hwvi hwvj ewi ewj hi hj hi' hj' U U₁ c s t cc hcc ht e he).symm
        (fun z => (transitionEtaleForm B S hS Yi f D j k vjk wvj vk hwvj hvk hjk₀ hjk₁).val.app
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
