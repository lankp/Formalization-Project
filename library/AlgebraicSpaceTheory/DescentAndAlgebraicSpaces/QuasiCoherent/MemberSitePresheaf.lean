/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSitePresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberChartTestSpace

/-!
# The presheaf of modules on the site of the charts of the members of a descent datum

Let `X` be an algebraic space over a scheme `S`, let `(f i : Y i ⟶ X)` be a family of algebraic
spaces étale over `X`, and let `D` be a descent datum for quasi-coherent modules relative to that
family.  The charts of the members of the family form a site,
`AlgebraicGeometry.Space.QuasiCoherentDescent.MemberSite`, whose objects are the pairs `(i, V)` of
a member and a chart of it and whose morphisms are the morphisms of the induced charts of `X`.

This file supplies the **data of a presheaf of modules on that site** out of the transition of
`D`: the sections over `(i, V)` are the sections of `D.F i` over `V`, and the restriction along a
morphism `k : (j, V') ⟶ (i, V)` is restriction inside `D.F i` to the chart of `Y i` that `k`
induces, followed by the transition from `i` to `j` read on the test space
`AlgebraicGeometry.Space.chartSpace` of `V'`.  Both factors are morphisms of modules, so the
restriction map is semilinear over the restriction map of the structure sheaf read on the charts
of the members by its type, and semilinearity is not a separate obligation.

All names below are in the namespace `AlgebraicGeometry.Space.QuasiCoherentDescent`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberTransitionChart` and
  `.memberTransitionHom` are the chart of the target member that a morphism of the site induces
  and the morphism of charts from it onto the chart of that member.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberDatumObj` and `.memberDatumMap` are the
  object and the restriction map of the presheaf, the latter **semilinear over the restriction of
  the structure sheaf of `X` read on the charts of the members**.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleConjugate_val_app_etaleSect` and
  `.etaleConjugate_val_app_apply`: **a morphism of the étale restrictions of two modules along
  two different étale morphisms, conjugated from a morphism of the inverse images, read on a
  section.**  Stated on variables.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm_val_app_apply`: **the bundled
  reading `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm` of the transition,
  read on a section, is the written-out reading** of
  `library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/QuasiCoherent/DatumChartTransition.lean`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberTransitionHom_hom_left` and
  `.memberTransitionHom_id`: the morphism of charts a morphism of the site induces has that
  morphism as its underlying morphism of the big fppf site, and is the identity at an identity.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberChartPair_snd'` and
  `.chartToSpace_eq_memberChartMap`: the second compatibility of the test space **retyped onto
  the uniform spelling of the self leg**, which is what makes the identity law usable at all.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.val_map_eq_id_hom_apply` and
  `.memberTransitionHom_op_id`: a restriction along a morphism of charts equal to an identity
  acts as the identity on a section, and the morphism of charts attached to an identity morphism
  of the site is such a morphism.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.apply_congr`, `.comp_hom_apply`,
  `.restrictScalars_map_hom_apply`, `.restrictScalars_map_id_hom_apply`,
  `.comp_hom_apply_eq_of_sect`, `.comp_restrictScalars_map_hom_apply` and
  `.comp_eq_restrictScalarsId'_of_sect`: the semilinear calculus of a restriction map that is a
  composite, every one of them stated on variables.  `.apply_congr` is `congrArg` with the
  equation **before** the function, and that order is what the join needs.
  `.comp_hom_apply_eq_of_sect` splits a composite with **all four modules read off the goal**,
  which is what `.comp_restrictScalars_map_hom_apply` cannot do.

## Implementation notes

The restriction map is **the composite of a restriction inside `D.F i` with the bundled reading
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm` of the transition**, both
morphisms of modules.  That the composite's type is accepted rests on three identifications which
the elaborator performs in the position of a type: the structure ring of a chart `V` of a member
`Y i` is the structure ring of the induced chart of `X` (the reason for the reducible
abbreviations of
`library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/QuasiCoherent/FullnessViaSigmaSite.lean`);
the
sections of an étale restriction over a chart are the sections of the module over the composite
chart; and the chart of `Y i` the morphism induces is the identity chart of the test space pushed
forward along the first leg.  For the last, `.memberTransitionChart` is a reducible abbreviation.

**The bridge from the bundled reading to the written-out one exists, and `rfl` is what fails.**
The implementation notes of
`library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/QuasiCoherent/DatumChartBaseChange.lean`
record that
`(transitionEtaleForm …).val.app (.op U) s = etaleSect … ((transitionHom …).val.app (.op U)
(etaleSectInv … s))` exhausts the elaborator's recursion depth.  What exhausts it is the proof
`rfl`: the statement elaborates in milliseconds, and `.transitionEtaleForm_val_app_apply` proves
it through `.etaleConjugate_val_app_apply`, which is the same equation with the morphism of the
inverse images and its conjugate as variables and is proved by rewriting the two readings and the
composite — `simp only [etaleSect, etaleSectInv, comp_val_app]` after substituting the conjugate —
rather than by reduction.  Unfolding `transitionEtaleForm` inside that `simp only` instead makes
the *kernel* time out, so the conjugate must stay a variable there too.

**What this costs.**  The bridge is available only on a section of the étale
restriction, spelled `((etaleModulePullback vi hvi).obj (D.F i)).val.obj (.op U)`.  The same
section spelled `(D.F i).val.obj (.op ((smallEtalePostcomp vi hvi).obj U))` — which is what a
presheaf on the charts of the members has — is the same type definitionally, and the two spellings
may meet freely in the position of a type (`.memberDatumObj`), of an ordinary function argument
(`etaleSectInv … s`) and in the body of a retyping definition.  They may **not** meet in a
*unification*.

**Why the restriction map carries the reading written out.**  A *named* reading of the
transition — a definition whose body is `(transitionEtaleForm …).val.app (.op U)`, with or
without an ascribed type — can never be related to its own body: the `rfl` equation between the
two exhausts the heartbeat budget at `whnf`, and although `simp only [theDefinition]` does unfold
such a reading inside a goal, the goal it leaves, which *prints identically* to the written-out
identity law, cannot then be closed by `exact` of that law (recursion depth).  So no named
reading may appear in a statement one intends to prove, and `.memberTransitionApp` — which is
such a reading — is not what `.memberDatumMap` is built from.

**Why the legs are spelled uniformly.**  The identity law has to be used at an
identity morphism of the site, where the *source* leg is `memberChartMap V V k` for the `k` the
consumer meets and the *self* leg is the leg of an identity morphism.  The two must be the **same
term**: with the self leg spelled by the reducible abbreviation `.memberSelfLeg`, which differs
from `memberChartMap V V (𝟙 …)` by one delta step at reducible transparency, `exact` of the
identity law exhausts the recursion depth.  That is why the self leg below is written
`memberChartMap V' V' (memberHom (𝟙 q).unop)` — the identity morphism of the site in the spelling
a consumer of `.memberDatumMap` has — and why `.memberChartPair_snd'` exists: the *type* of the
second compatibility is an argument of the transition, and with the type of
`.memberChartPair_snd`, which says `chartToSpace`, `rw [.transitionEtaleForm_id_app]` does not
even find its pattern, while with `.memberChartPair_snd'` it fires.

**Where `map_id` stands.**  The two halves are **joined**:
`.memberDatumFactors_id_apply` says that the transition factor applied to the restriction
factor's value leaves a section alone, with the restriction factor read through the restriction
of scalars along the structure sheaf of the charts of the members — the spelling a field of a
`PresheafOfModules` over `.memberRing` imposes, and the one in which
`.comp_restrictScalars_eq_restrictScalarsId'` asks for its hypothesis.

Two things buy that join.  The restriction half is retyped onto that spelling by
`.memberDatumRestrict_id_hom_apply`, whose coercion carries its two modules **explicitly**: the
crossing between the structure sheaf of the member and the structure sheaf of the charts of the
members then happens once, between a statement and its proof, which is the one position where it
is affordable.  And the two halves are composed by `.apply_congr` rather than by `congrArg`,
because `congrArg` elaborates its function first and so pins the type of the section the
transition factor is applied to, while `.apply_congr` takes the equation first and leaves that
section at the type the restriction half gives it — a function-argument position.

**What remains, and where it fails.**  Only the reduction of `map_id` to that join is missing,
and every known route to it dies on the *middle module of the composite*.
`.memberDatumMap` is `A ≫ (ModuleCat.restrictScalars … ).map B₀`, and the middle module the
elaborator records for that `≫` is `A`'s own target — the restriction of scalars along the
structure sheaf of the **member** — while `.comp_restrictScalars_eq_restrictScalarsId'` builds
its composite with the restriction of scalars along the structure sheaf of the **charts of the
members** in that position.  The two print identically, and:

* `.comp_restrictScalars_eq_restrictScalarsId'` applied to the join, in term mode, inside
  `exact`, and through a `have`, times out at `whnf` or at `isDefEq`;
* `simp only [memberDatumMap]` followed by `.comp_hom_apply` and
  `.restrictScalars_map_hom_apply` does split the composite, and the goal it leaves prints
  character-for-character like the join, but `exact` of the join exhausts the recursion depth;
* so does `.comp_restrictScalars_map_hom_apply`, which performs both splittings and the join
  inside one lemma on variables with all four modules read off its hypotheses;
* `rw`, `simp only` and `conv_lhs => rw` with the restriction half do not find their pattern at
  all, and `.apply_congr` with its equation left a hole times out at `whnf`.

Three reshapings of `.memberDatumMap`'s **body** do not help against this:
pinning the middle module by `show … from` (which leaves a `let` in the term, costs
minutes in this file and makes the kernel time out downstream); pinning it with
`@CategoryStruct.comp` and its three objects explicit (cheap, but the reduction still times
out); and spelling the second factor's restriction of scalars through the member's own structure
sheaf.  `.memberDatumObj` is kept a **reducible abbreviation**, which removes one delta step from
every such unification and costs nothing.

`.comp_eq_restrictScalarsId'_of_sect` reduces `map_id` to a statement about sections with the
restriction map carried as a variable, so instantiating it at `.memberDatumMap … (𝟙 p)` is free
and the single obligation is `ModuleCat.Hom.hom (memberDatumMap … (𝟙 p)) m = m`, which elaborates
in milliseconds.  **The elaborator proves that obligation; the kernel is what refuses it.**  Both
halves of the wall were isolated.

*The obligation is provable, and accepted by the elaborator.*  The transition factor collapses to
an identity under `.transitionEtaleForm_id_app`, and once it has, the composite splits:

```
rw [memberDatumMap, transitionEtaleForm_id_app]
exact comp_hom_apply_eq_of_sect _ _ m m (memberDatumRestrict_id_apply …) m rfl
```

elaborates with no errors and no warnings — the split reads all four modules off the goal, the
restriction half closes the first obligation on the nose in its own spelling, and the second is
`rfl` because the factor is now an identity.  `simp only` in place of `rw`, and
`.memberDatumRestrict_id_hom_apply` in place of `.memberDatumRestrict_id_apply`, elaborate too.
**Every one of them makes the kernel time out.**

*The kernel cost is the rewrite of the transition factor inside the composite, and nothing else.*
`rw [memberDatumMap]` with the goal left open is kernel-clean; `rw [memberDatumMap,
transitionEtaleForm_id_app]` with the goal left open already makes the kernel time out, so the
cost is in the rewrite's own term, not in what closes the goal.  What the motive asks for is the
identification of the module the rewritten factor lives in with the middle module of the
composite, and each of four spellings of the rewritten equation gives a kernel
timeout: the étale restriction (`.transitionEtaleForm_id_app`); the sections over the
induced chart (`.transitionEtaleForm_id_app'`); the same with the equation's type pinned by `@Eq`
to those sections, so that the motive's binder carries that spelling; and collapsing the **whole**
second factor, restriction of scalars and all, in one retyped step whose equation is typed in the
presheaf's own spelling — that last statement does not even elaborate.

*Without the collapse the split itself is out of reach.*
`refine comp_hom_apply_eq_of_sect _ _ m m ?_ m ?_` exhausts the recursion depth, with
`simp only [memberDatumMap]` before it and without.  So does the whole calculation in term mode,
and so does `.comp_restrictScalars_map_hom_apply` and the two-lemma chain that strips the
restriction of scalars from the uncollapsed factor.

*Two further routes are closed.*  `.comp_hom_apply` does **not** fire as a `simp` lemma on the
unfolded body: the module it would have to assign occurs both as the target of the composite and
as the target argument of the coercion, and the body carries two spellings of it there, which
`simp` will not identify.  And the composite cannot be written out at all: a statement containing
`A ≫ (ModuleCat.restrictScalars … ).map B₀` with both factors written explicitly times out at
`whnf`, because that composite typechecks inside `.memberDatumMap` only with the declared type
guiding the unification.  Pinning the composite's target in the obligation's statement — which is
what would let `.comp_hom_apply` fire — times out at `whnf` for the same reason.

**Why the legs are spelled uniformly, at the morphism level.**  The two legs of the test space
attached to a morphism of the site are the arguments on which the types of the transition and of
its bundled reading depend, so two spellings of one leg can never be identified afterwards.  For
`.memberTransitionApp` and `.memberTransitionForm_id` the structure morphism of the source chart
is therefore written `.memberSelfLeg`, that is as the morphism to the target member of an
*identity* morphism of the site, rather than as `AlgebraicGeometry.Space.chartToSpace`: at an
identity morphism the two legs are then one and the same term, and
`.memberTransitionForm_id` is a direct instance of
`AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm_id`, checked in milliseconds.
Read on the sections over the identity chart of the test space the same statement is out of reach:
`memberTransitionApp … (𝟙 …) = 𝟙 …` exhausts the heartbeat budget at `whnf` in every spelling of
its two endpoints tried, although each of
`memberChartMap V V (𝟙 …) = chartToSpace (Yi i) V` and
`memberTransitionChart V V (𝟙 …) = V` is `rfl` in milliseconds.  That is the same wall
`library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/QuasiCoherent/DatumChartBaseChange.lean`
records for the base change, met at the identity: an
identification of two charts is free, and is unaffordable inside the endpoints of a hom of modules
of sections.

No `@[stacks]` attribute is carried: nothing below is an assertion of a numbered result.  In
particular the effectivity clause of Stacks 04W6 is not asserted.

## References

* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

/-! ### The semilinear calculus of a restriction map, on variables -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The bridge from the bundled reading to the written-out one -/

/-- **A morphism of the étale restrictions of two modules along two different étale morphisms,
conjugated from a morphism of the inverse images, read on a section of the source restriction.**
This is `.etaleConjugate_val_app_etaleSect` with the section of the source read back through the
comparison of Stacks 03LW, which is the form in which the written-out readings of
`library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/QuasiCoherent/DatumChartLaws.lean` are
stated. -/
theorem etaleConjugate_val_app_apply {T C₁ C₂ : AlgebraicSpaces B S hS} (vi : T ⟶ C₁)
    (vj : T ⟶ C₂) (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (Mi : Modules.{u, u} B S hS C₁.1 C₁.2) (Mj : Modules.{u, u} B S hS C₂.1 C₂.2)
    (β : (modulePullback B S hS vi).obj Mi ⟶ (modulePullback B S hS vj).obj Mj)
    (θ : (etaleModulePullback.{u, u} B S hS vi hvi).obj Mi ⟶
      (etaleModulePullback.{u, u} B S hS vj hvj).obj Mj)
    (hθ : θ = (modulePullbackIsoEtaleModulePullback B S hS vi hvi).inv.app Mi ≫ β ≫
      (modulePullbackIsoEtaleModulePullback B S hS vj hvj).hom.app Mj)
    (U : SmallEtale B S hS T.1)
    (s : ((etaleModulePullback.{u, u} B S hS vi hvi).obj Mi).val.obj (.op U)) :
    θ.val.app (.op U) s =
      etaleSect B S hS vj hvj Mj U
        (β.val.app (.op U) (etaleSectInv B S hS vi hvi Mi U s)) := by
  subst hθ
  simp only [etaleSect, etaleSectInv, comp_val_app]

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-! ### The bridge at the transition -/

/-- **The bundled reading of the transition of a descent datum, read on a section, is the
written-out reading.**  This is `.etaleConjugate_val_app_apply` at the transition, where the
conjugate is `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm` by its
definition. -/
theorem transitionEtaleForm_val_app_apply (D : DescentDatum B S hS Yi f)
    {T : AlgebraicSpaces B S hS} (i j : I) (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i)
    (vj : T ⟶ Yi j) (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    (U : SmallEtale B S hS T.1)
    (s : ((etaleModulePullback.{u, u} B S hS vi hvi).obj (D.F i)).val.obj (.op U)) :
    (transitionEtaleForm B S hS Yi f D i j v vi vj hvi hvj hi hj).val.app (.op U) s =
      etaleSect B S hS vj hvj (D.F j) U
        ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app (.op U)
          (etaleSectInv B S hS vi hvi (D.F i) U s)) :=
  etaleConjugate_val_app_apply B S hS vi vj hvi hvj (D.F i) (D.F j)
    (transitionHom B S hS Yi f D i j v vi vj hi hj)
    (transitionEtaleForm B S hS Yi f D i j v vi vj hvi hvj hi hj) rfl U s

/-! ### The identity law of the bundled reading -/

/-- A restriction map of an `𝒪`-module along a morphism of charts equal to an identity acts as
the identity on a section.  Stated on variables, and with the chart spelled as an object of the
small étale **ringed** site, which is the spelling the presheaf of modules of an `𝒪`-module
indexes its sections by. -/
theorem val_map_eq_id_hom_apply {C₀ : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS C₀.1 C₀.2)
    {Z : (smallEtaleRingedSite B S hS C₀.1 C₀.2).Cᵒᵖ} (c : Z ⟶ Z) (hc : c = 𝟙 Z)
    (m : M.val.obj Z) :
    ModuleCat.Hom.hom (M.val.map c) m = m := by
  subst hc
  simp only [PresheafOfModules.map_id, ModuleCat.restrictScalarsId'_inv_app,
    ModuleCat.restrictScalarsId'App_inv_apply]
  rfl

/-! ### The transition attached to a morphism of the charts of the members -/

variable (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The identity chart of the chart space of a chart: the chart space is represented by the
scheme of the chart, and this is the identity of that scheme read as a chart of it. -/
abbrev chartSpaceIdChart (Z : AlgebraicSpaces B S hS) (W : SmallEtale B S hS Z.1) :
    SmallEtale B S hS (chartSpace B S hS Z W).1 :=
  idEtaleChart B S hS ((SmallEtale.toOver B S hS Z.1).obj W)

/-- The chart of the target member that a morphism of the site of the charts of the members
induces: the identity chart of the chart space of the source chart, pushed forward along the
morphism to the target member.

This is a reducible abbreviation because it has to be recognized as the chart over which the
bundled reading of the transition reads its source, which the elaborator does only in the
position of a type. -/
abbrev memberTransitionChart {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    SmallEtale B S hS (Yi i).1 :=
  (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V' k)
    (isEtale_memberChartMap B S hS Yi f hf V V' k)).obj (chartSpaceIdChart B S hS (Yi j) V')

/-- **The morphism of charts of the target member that a morphism of the site of the charts of
the members induces.**  It is the structure morphism that the equivalence of Stacks 04M0 attaches
to the identity chart of the chart space of the source chart, pushed forward along the represented
morphism of chart spaces. -/
def memberTransitionHom {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    memberTransitionChart B S hS Yi f hf V V' k ⟶ V :=
  ((SmallEtale.chartLocalization B S hS (Yi i).1 V).obj
    ((smallEtalePostcomp B S hS (chartMap B S hS X k) (isEtale_chartMap B S hS X k)).obj
      (chartSpaceIdChart B S hS (Yi j) V'))).hom

/-- **The morphism of charts induced by a morphism of the site of the charts of the members has
that morphism as its underlying morphism of the big fppf site.**  Postcomposition of charts leaves
the underlying morphism alone, and the equivalence of Stacks 04M0 reads it off the chart. -/
theorem memberTransitionHom_hom_left {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    (memberTransitionHom B S hS Yi f hf V V' k).hom.left = k.hom.left := rfl

/-! ### The legs of the test space, spelled uniformly -/

/-- The structure morphism of a chart of a member is the morphism to the target member attached
to an identity morphism of the site of the charts of the members.

The two are the same morphism on the nose; the point of the statement is that the identity
morphism is carried as a variable, so that a consumer gets the equation in **its own** spelling
of that morphism. -/
theorem chartToSpace_eq_memberChartMap {j : I} (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V')
    (hk : k = 𝟙 ((smallEtalePostcomp B S hS (f j) (hf j)).obj V')) :
    chartToSpace B S hS (Yi j) V' = memberChartMap B S hS Yi f hf V' V' k := by
  subst hk
  rfl

/-- **The second projection of the test space of a morphism of the site of the charts of the
members, with the self leg spelled as the leg of an identity morphism of the site.**  This is
`AlgebraicGeometry.Space.QuasiCoherentDescent.memberChartPair_snd` retyped, and the retyping is
what the two laws of the presheaf need: the *type* of that compatibility is an argument of the
transition, so a compatibility whose type says `chartToSpace` makes every later statement about
the transition unmatchable, which is the reason `.memberChartPair_snd` is not used
directly below. -/
theorem memberChartPair_snd' {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
    (k' : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V')
    (hk' : k' = 𝟙 ((smallEtalePostcomp B S hS (f j) (hf j)).obj V')) :
    memberChartPair B S hS Yi f hf V V' k ≫ pairSnd B S hS Yi f i j =
      memberChartMap B S hS Yi f hf V' V' k' :=
  (memberChartPair_snd B S hS Yi f hf V V' k).trans
    (chartToSpace_eq_memberChartMap B S hS Yi f hf V' k' hk')

/-! ### The presheaf of modules -/

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- **The sections of a descent datum over an object of the site of the charts of the members**:
the sections of the component module of that member over the chart which the **identity**
morphism of the site induces, as a module over the structure ring of the induced chart of `X`.

That chart is the chart of the object itself on the nose, so these are the sections over the
chart itself.  The identity-induced spelling is the one carried because the chart over which the
transition reads its target is that one: with it the restriction of a section needs no chart
crossing in either of the two roles a morphism of the site plays in `map_comp`, which is what the
presheaf of abelian groups assembled in
`StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteOfPresheaf.lean` needs of
it; that file's implementation notes record the measurement.

The result type is ascribed: the structure ring of a chart of a member is the structure ring of
the induced chart of `X` definitionally but not syntactically.  **It is this ascription that
supplies the module structure** on the sections, which is the data
`CategoryTheory.PresheafOfModules.ofPresheaf` asks for beyond the presheaf itself. -/
abbrev memberDatumObj (D : DescentDatum B S hS Yi f) (p : (MemberSite B S hS Yi f hf)ᵒᵖ) :
    ModuleCat ((memberRing B S hS Yi f hf).obj.obj p) :=
  (D.F p.unop.1).val.obj (Opposite.op
    ((smallEtalePostcomp B S hS
        (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))
        (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2
          (memberHom B S hS Yi f hf (𝟙 p).unop))).obj
      (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2)))

/-- `congrArg` with the equation before the function, so that the function is applied to a
section at the type the **equation** gives it rather than at the one the function expects.  The
argument order is the whole content: with `congrArg` the function is elaborated first, which
pins the type of its argument and so forces two spellings of one module of sections to meet in a
unification. -/
theorem apply_congr {α β : Sort*} {a₁ a₂ : α} (h : a₁ = a₂) (F : α → β) : F a₁ = F a₂ :=
  congrArg F h

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
