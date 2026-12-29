/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/DatumChartTransition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteComparison

/-!
# The transition of a descent datum, read on a chart

Let `X` be an algebraic space over a scheme `S` and let `(f i : Y i ⟶ X)` be a family of
algebraic spaces étale over `X`.  A descent datum `D` for quasi-coherent modules relative to that
family carries, on every test space `T` equipped with compatible morphisms `vi : T ⟶ Y i` and
`vj : T ⟶ Y j`, an isomorphism of the two inverse images,
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionOn`.  Along an étale morphism the inverse
image is restriction of sections, by Stacks 03LW, so when `vi` and `vj` are étale that
isomorphism becomes a bijection

`D.F i` over the chart `U ≫ vi` of `Y i`  ⟷  `D.F j` over the chart `U ≫ vj` of `Y j`

for every chart `U` of `T`.  That reading is
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionSect`, and it is the datum from which the
sheaf of modules on the site of the charts of the members of a covering is to be assembled — the
object-level counterpart of `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleForm`, which is
the same reading for a *morphism* of the inverse images and which the full faithfulness clause of
Stacks 04W6 rests on.

This file supplies the reading and the section calculus it needs.  The two laws that make it a
presheaf on the charts of the members — naturality in the chart and the cocycle across three
members — are in
`library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/QuasiCoherent/DatumChartLaws.lean`, stated
with the
reading written out; the implementation notes below say why they cannot be stated with the names
this file defines.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionHom` is the transition of a descent
  datum on a test space, as a bare morphism of the two inverse images.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSectInv_restrict`: reading a section of an
  étale restriction back as a section of the inverse image commutes with restriction along a
  morphism of charts.  This is `.etaleSect_restrict` in the inverse direction, which the reading
  of the *source* of a transition needs.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSect_hom_restrict`: reading the target of a
  morphism into an inverse image commutes with restriction along a morphism of charts.

The last three are stated on variables, which is what makes each of them cost one definitional
step at a use instead of a search.

## Implementation notes

**Why the section calculus is stated on variables.**  The three lemmas above mention only a
morphism of modules, two charts and a section; none of them mentions a descent datum.  Stated
that way they elaborate in milliseconds.  The same statements with the morphism written out as
`(transitionOn … D.F D.transition …).hom` elaborate too — see the next paragraph for what does
not.

**What the names below cannot appear in.**  The naturality of
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionSectRaw` in the chart, namely

```
transitionSectRaw … U' (((modulePullback B S hS vi).obj (D.F i)).val.map c.op m) =
  (D.F j).val.map ((smallEtalePostcomp B S hS vj hvj).map c).op (transitionSectRaw … U m)
```

is exactly `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSect_hom_restrict` instantiated at
`ψ := transitionHom …`, and it does not go through: the elaborator exhausts its recursion depth
matching the instantiated conclusion against the statement.  The failure is **not** in either
half separately — the statement elaborates on its own, as does each side of it, and the generic
lemma elaborates on its own; it is in the match.  Making `transitionSectRaw` an `abbrev`, naming
the transition morphism as `transitionHom` so that the unifier meets a constant rather than an
`Iso.hom` of a large term, and driving the match from a tactic rather than from a term: none of the
three changes the outcome.

What does change the outcome is writing the reading out.  The same law stated with
`etaleSect … ((transitionHom …).val.app …)` in place of `transitionSectRaw …` is closed by that
instantiation in milliseconds, and that is how both laws are proved in
`library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/QuasiCoherent/DatumChartLaws.lean`.  What is
fatal
is a statement in which one of the two names below has to be *matched against* the written-out
composite: an equation naming `transitionSect` on both sides elaborates, the `rfl` equation
between `transitionSect` and its own definition does not, and neither does an `exact` against the
goal left by `unfold transitionSect transitionSectRaw`, which prints as the written-out
statement.  The rule is the one of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/EtaleModulePullbackCompUnit.lean`:
never write a statement
mixing two spellings of one object.

Neither law needs
`AlgebraicGeometry.Space.QuasiCoherentDescent.ModulePullbackCompIsoEtaleRestriction`.  Reading at
a chart of a pairwise fibre product, through
`AlgebraicGeometry.Space.QuasiCoherentDescent.PairChartData` as
`library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/QuasiCoherent/PairChartNaturality.lean` does
for
`AlgebraicGeometry.Space.QuasiCoherentDescent.etaleForm`, would make naturality need it; at the
chart of an arbitrary test space, which is the reading below, both laws are free of it, because
the cocycle condition of a descent datum is itself stated at an arbitrary test space.

The module universe is the universe of the structure rings, because
`AlgebraicGeometry.Space.modulePullback` exists only there.

No `@[stacks]` attribute is carried: nothing below is an assertion of a numbered result.

## References

* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
* [Stacks Project, Tag 04W5](https://stacks.math.columbia.edu/tag/04W5)
* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {C₀ D₀ : AlgebraicSpaces B S hS}

/-! ### The section calculus, on variables -/

/-- **Reading a section of an étale restriction back as a section of the inverse image commutes
with restriction along a morphism of charts.**  This is
`AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSect_restrict` in the inverse direction, which
is the direction needed to read the *source* of a morphism out of an inverse image. -/
theorem etaleSectInv_restrict (g : D₀ ⟶ C₀) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS C₀.1 C₀.2) {U U' : SmallEtale B S hS D₀.1} (c : U' ⟶ U)
    (s : ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.obj (.op U)) :
    etaleSectInv B S hS g hg M U'
        (M.val.map ((smallEtalePostcomp B S hS g hg).map c).op s) =
      ((modulePullback B S hS g).obj M).val.map c.op (etaleSectInv B S hS g hg M U s) :=
  ((congrArg (fun z => etaleSectInv B S hS g hg M U' (M.val.map
            ((smallEtalePostcomp B S hS g hg).map c).op z))
        (etaleSect_etaleSectInv B S hS g hg M U s)).symm.trans
      (congrArg (etaleSectInv B S hS g hg M U')
        (etaleSect_restrict B S hS g hg M c (etaleSectInv B S hS g hg M U s)).symm)).trans
    (etaleSectInv_etaleSect B S hS g hg M U'
      (((modulePullback B S hS g).obj M).val.map c.op (etaleSectInv B S hS g hg M U s)))

/-- **Reading the target of a morphism into an inverse image commutes with restriction along a
morphism of charts.**  Stated on variables: the morphism, the two modules and the two charts are
all opaque, so a use is substitution. -/
theorem etaleSect_hom_restrict (w : D₀ ⟶ C₀) (hw : IsEtale B S hS w.hom)
    {P : Modules.{u, u} B S hS D₀.1 D₀.2} {N : Modules.{u, u} B S hS C₀.1 C₀.2}
    (ψ : P ⟶ (modulePullback B S hS w).obj N)
    {U U' : SmallEtale B S hS D₀.1} (c : U' ⟶ U) (m : P.val.obj (.op U)) :
    etaleSect B S hS w hw N U' (ψ.val.app (.op U') (P.val.map c.op m)) =
      N.val.map ((smallEtalePostcomp B S hS w hw).map c).op
        (etaleSect B S hS w hw N U (ψ.val.app (.op U) m)) :=
  (congrArg (etaleSect B S hS w hw N U') (val_app_restrict B S hS ψ c m)).trans
    (etaleSect_restrict B S hS w hw N c (ψ.val.app (.op U) m))

/-! ### The transition of a descent datum on a chart -/

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- The transition isomorphism of a descent datum, read on a test space `T` equipped with a
morphism to the pairwise fibre product and the two composites to the members, as a bare morphism
of the two inverse images.  Naming it keeps the unifier from meeting an `Iso.hom` of a large term
in the position of a function argument. -/
def transitionHom (D : DescentDatum B S hS Yi f) {T : AlgebraicSpaces B S hS} (i j : I)
    (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj) :
    (modulePullback B S hS vi).obj (D.F i) ⟶ (modulePullback B S hS vj).obj (D.F j) :=
  (transitionOn B S hS Yi f D.F D.transition i j v vi vj hi hj).hom

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
