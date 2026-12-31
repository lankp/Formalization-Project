/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardShift
public import Preliminaries.Categories.Adjunction.CounitMatesComposition
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import TriangulatedCategories.Mates.Restrict

/-!
# The adjoint pair `Lf^* ⊣ Rf_*` on `D_qc` of quasi-compact quasi-separated algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2
(`sec:preliminaries_stacks_lipman_hashimoto`), **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`):

let `Sp` be the category of quasi-compact quasi-separated algebraic spaces over a base scheme.
For `X ∈ Sp` set `X^* = X_* = D_qc(X)`, a closed `Δ`-category with product `⊗` and internal Hom.
For `g : W → Y`, `f : Y → X` in `Sp` write `f^* := Lf^*`, `f_* := Rf_*`, and let `d_{f,g}` and
`c_{f,g}` be the canonical isomorphisms between the functors of a composite and the composites of
the functors ([Stacks, Tag 0D6D], [Stacks, Tag 0D6E]).  In the sense of Lipman (3.6.10), this
defines an adjoint pair `(^*, _*)` of monoidal `Δ`-pseudofunctors on `Sp`: `f ↦ f^*` and `f ↦ f_*`
are functorial up to `d` and `c`, which satisfy the coherence conditions listed below, and `f^* ⊣
f_*` compatibly with them.

## Main definitions

* `dqc : PullPseudofunctor (Sp)` and
  **`dqcPullPushData : PullPushData (Sp)`**: the adjoint pair of pseudofunctors.

## Main results

* `Sp`: the category of quasi-compact quasi-separated algebraic spaces, the full subcategory of
  AxiomMath's `AlgebraicSpaces B S hS` on the spaces `X` that are quasi-compact
  (`IsQuasiCompactSpace`, Stacks 03E2) and quasi-separated over `ℤ`
  (`IsQuasiSeparatedSpace`, Stacks 03BS).  Every morphism of `Sp` is quasi-compact and
  quasi-separated (`isQcqsHom`; AxiomMath's `isQuasiCompact_of_isQuasiCompactSpace`, Stacks 073B
  (1), and `isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`, Stacks 03KR).

## Implementation notes

### How `dqcPullPushData` renders Lipman (3.6.10)

`PullPushData` (`library/TriangulatedCategories/Mates/BaseChange.lean`) is the structure. The
item labels of Lipman's notes below are those cited in the proof of [GL26, Lemma 2.13].  For
`P := dqcPullPushData`:

* `X_* = X^* = D_qc(X)` — here: `P.obj X = (Dqc X.obj).FullSubcategory` (`dqcPullPushData_obj`)
* `(-)^*` is contravariant in the sense of Lipman (3.6.5), `f^* = Lf^*` — here:
  `P.pull f = pullQc f.hom` (`dqcPullPushData_pull`), the restriction of AxiomMath's `Lf^*`
  (Stacks 08F4)
* `d_{f,g}` of Stacks 0D6D — here: `P.pullComp f g : L(f ≫ g)^* ≅ Lf^* Lg^*`, componentwise the
  inverse of AxiomMath's canonical `DerivedPullbackComposition.canonical`
  (`dqcPullPushData_pullComp_inv_app_hom`); `P.pullId : L(𝟙)^* ≅ 𝟭`
* "`d_{1,g} = d_{f,1}` are identities" and (3.6.5.2) commutes — here: `P.pull_id_comp`,
  `P.pull_comp_id`, `P.pull_assoc`.  Here `L(𝟙)^*` is isomorphic, not equal, to the identity
  functor, by `P.pullId`; the two unit laws say that `d_{1,g}` and `d_{f,1}` are the isomorphisms
  induced by it
* `(-)_*` is covariant in the sense of Lipman (3.6.5), `f_* = Rf_*` — here:
  `P.push f = pushQc f.hom …` (`dqcPullPushData_push`), the restriction of AxiomMath's `Rf_*`
  (Stacks 08FA (1), which needs `f` quasi-compact and quasi-separated: this is why the base category
  is `Sp`)
* `c_{f,g}` of Stacks 0D6E, "`c_{1,g} = c_{f,1}` are identities", (3.6.5.1) commutes — here:
  `P.pushComp f g : R(f ≫ g)_* ≅ Rg_* Rf_*`, `P.pushId`, `P.push_assoc`, `P.push_id_comp`,
  `P.push_comp_id`
* the adjunction `f^* ⊣ f_*` (Stacks 07A6; item (5) of the proof) — here: `P.adj f`, with the unit
  and counit of AxiomMath's `smallEtaleDerivedAdjunction` (`dqcPullPushData_adj_unit_app_hom`,
  `dqcPullPushData_adj_counit_app_hom`)
* the derived versions of Lipman (3.6.2), (3.6.2)^op: `d_{f,g}` and `c_{f,g}` are conjugate (item
  (4) of the proof) — here: `P.conj_comp`, `P.conj_id` (`dqcPullPushData_conj_comp`)

`c_{f,g}` is componentwise AxiomMath's comparison of Stacks 0D6E, induced by the units `f_* ⟶ Rf_*`
(`dqcPullPushData_pushComp_hom_app_hom`,
`AlgebraicSpace/DerivedCategoriesOfSpaces/BaseChange/PushComp.lean`).  Its coherence
(3.6.5.1) is that of the direct images of modules, and its conjugacy with `d_{f,g}` is AxiomMath's
derived form of (3.6.2).

### Related files

* **`Δ`** is proved in
  `library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Delta.lean`
  (on `D(𝒪)`: `d_{f,g}`, `c_{f,g}` and the unit
  isomorphisms commute with the shifts; with `delta_pull`, `delta_push`, `delta_adj` below) and
  `library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/DeltaQc.lean`
  (on `D_qc`, with Stacks 06UQ), not in this file.
* **Monoidal.**
  `AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal.lean`: `D(𝒪_X)` and `D_qc(X)` are
  symmetric monoidal
  categories with product `⊗^L` and unit `𝒪_X` (Stacks 0FPT, 08F5);
  `AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/MonoidalClosed.lean`: "closed", `D_qc(X)` is
  monoidal closed with internal Hom
  `𝐑𝓗om(E, -)` of Lemma 2.11 (`monoidalClosedDqc`, `monoidalClosedDqcOfQcqs` with Stacks 0CR4);
  `AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/MonoidalPull.lean`,
  `AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/BraidedPull.lean`: `Lf^*` is a
  symmetric monoidal functor (Stacks 07A4);
  `library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/MonoidalBaseChange.lean`:
  `d_{f,g}` is monoidal
  (`isMonoidal_pullComp_qc`);
  `library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/MonoidalPseudofunctor.lean`: so
  are `L(𝟙)^* ≅ 𝟭`,
  `R(𝟙)_* ≅ 𝟭` and `c_{f,g}` (`isMonoidal_dqcPullPushData`) for the lax monoidal structure of `Rf_*`
  as right adjoint of `Lf^*` (`Adjunction.rightAdjointLaxMonoidal`), whose tensorator is the
  relative cup product (Stacks 0B6C, `BaseChange.pushPairing_eq_μ`); the projection maps are
  invertible (Stacks 08IN, `BaseChange.isIso_projectionFormulaMap_dqcPullPushData`).
  `AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/DeltaMonoidal.lean`: `D_qc(X)` is a closed
  `Δ`-category in the sense of Lipman
  (3.6.7)(c) (`closedDeltaCategory_dqc`).

So this file proves the part of Lemma 2.13 that GL26 §7 uses (footnote `fn:lipman_is_formal`:
Lemmas 7.12, 7.13, 7.17, 7.21 are formal consequences of it): an adjoint pair of pseudofunctors
with conjugate structure isomorphisms.

That `Lf^*` and `Rf_*` preserve quasi-coherent cohomology are AxiomMath's
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback` ([Stacks, Tag 08F4])
and `AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj` ([Stacks, Tag 08FA], part
(1)).

### Non-vacuity

`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/NonVacuity.lean`: over an affine, locally Noetherian
base scheme, `Sp`
contains the base space (`baseSp`); `dqcPullPushData` carries no hypothesis.

## References

* [GL26] Lemma 2.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BS, 03E2, 03KR, 06UQ, 06YY, 073B,
  07A4, 07A6, 08F4, 08F5, 08FA, 08IN, 0B6C, 0CR4, 0D6D, 0D6E, 0E55, 0FPT.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space DCAG.CategoricalPreliminaries

namespace DCAG.Mates

open DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The category `Sp` of quasi-compact quasi-separated algebraic spaces -/

/-- Every morphism of `Sp` satisfies the hypotheses of Stacks 0E55 and 08FA: it is quasi-compact
(Stacks 073B (1), AxiomMath's `isQuasiCompact_of_isQuasiCompactSpace`) and quasi-separated
(Stacks 03KR, AxiomMath's `isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`). -/
theorem isQcqsHom {X Y : Sp B S hS} (f : X ⟶ Y) : Duality.IsQcqsHom f.hom :=
  ⟨X.property.isQuasiCompactSpace, X.property.isQuasiSeparatedSpace,
    Y.property.isQuasiSeparatedSpace,
    isQuasiCompact_of_isQuasiCompactSpace B S hS Y.obj.2
      Y.property.isQuasiSeparatedSpace X.property.isQuasiCompactSpace f.hom.hom,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.obj.2
      X.property.isQuasiSeparatedSpace f.hom.hom⟩

/-! ### The adjoint pair of pseudofunctors on `D_qc` -/

/-- `D_qc(X) ⊆ D(𝒪_X)` is preserved by `Lf^*` (Stacks 08F4) and, for morphisms of `Sp`, by `Rf_*`
(Stacks 08FA (1)): restriction data for the pullback pseudofunctor of algebraic spaces. -/
def dqcRestriction : (pullPseudofunctor B S hS).Restriction IsQcqs where
  prop X := Dqc X
  pull_mem f E hE := AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B
    S hS f.hom E hE
  push_mem f E hE := AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f.hom
    (isQcqsHom f).qc (isQcqsHom f).qs E hE

/-- The objects of `dqcRestriction` over `X` are those of `D_qc(X)`. -/
theorem dqcRestriction_prop (X : AlgebraicSpaces B S hS) :
    (dqcRestriction (S := S) (hS := hS)).prop X = Dqc X :=
  rfl

/-- The pullback pseudofunctor with adjunctions `X ↦ D_qc(X)`, `f ↦ Lf^* ⊣ Rf_*` on `Sp`, with the
adjunctions `adjQc` and the isomorphisms `pullIdQc` and `pullCompQc`.  Its axioms are those of the
restriction of `pullPseudofunctor B S hS`
(`AlgebraicSpace/DerivedCategoriesOfSpaces/BaseChange/PullPush.lean`) along
`dqcRestriction`.  An abbreviation, so that the categories and functors of `dqcPullPushData` are
those of `D_qc` for instance search and `ext`. -/
abbrev dqc : PullPseudofunctor (Sp B S hS) where
  obj X := (Dqc X.obj).FullSubcategory
  pull f := pullQc f.hom
  push f := pushSp f
  adj f := adjQc f
  pullId X := pullIdQc X
  pullComp f g := pullCompQc f g
  pull_assoc := dqcRestriction.restrict.pull_assoc
  pull_id_comp := dqcRestriction.restrict.pull_id_comp
  pull_comp_id := dqcRestriction.restrict.pull_comp_id

/-- Lemma 2.13: `c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*` on `D_qc`, the conjugate of the inverse of
`d_{f,g}`, is the restriction of the canonical isomorphism of Stacks 0D6E (`canonicalPushComp`). -/
theorem pushCompQc_eq_pushIso {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushCompQc f g = dqcRestriction.pushIso (canonicalPushComp f.hom g.hom) :=
  Iso.ext_inv (dqcRestriction.conjugateEquiv_restrict_pullComp_hom f g _
    (conjugateEquiv_pullComp_hom f.hom g.hom))

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the adjoint pair of pseudofunctors: on the
category `Sp` of quasi-compact quasi-separated algebraic spaces, `X ↦ D_qc(X)` with
`f ↦ Lf^*` (contravariant, with composition isomorphisms `d_{f,g} : L(f ≫ g)^* ≅ Lf^* Lg^*`), `f ↦
Rf_*` (covariant, with composition isomorphisms `c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*`), the adjunctions
`Lf^* ⊣ Rf_*`, and the conjugacy of `d` and `c`, is a `PullPushData`: the abstract setting of GL26
§7.2.

This renders the pseudofunctor and adjunction part of Lipman (3.6.10); the table in the module
docstring gives the correspondence field by field.  The `Δ` part is in
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/DeltaQc.lean`.
The monoidal part is in
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal.lean`,
`MonoidalClosed.lean`, `MonoidalPull.lean`, `BraidedPull.lean` and
`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/MonoidalBaseChange.lean`; see the
module docstring.  The functors are on `D_qc`, since `Lf^*` and `Rf_*` preserve quasi-coherent
cohomology ([Stacks, Tag 08F4], [Stacks, Tag 08FA]). -/
abbrev dqcPullPushData : PullPushData (Sp B S hS) where
  __ := dqc.toPullPushDataOfPushComp (fun f g ↦ pushCompQc f g)
    (fun a b d ↦ by
      simp only [pushCompQc_eq_pushIso]
      exact dqcRestriction.pushIso_assoc a b d (fun f g ↦ canonicalPushComp f g)
        (canonicalPushComp_assoc a.hom b.hom d.hom))
    (fun _ _ ↦ rfl)
  pushId X := pushIdQc X
  pushComp f g := pushCompQc f g

section Fields

/-- Lemma 2.13: the value at `X` is `D_qc(X)`. -/
theorem dqcPullPushData_obj (X : Sp B S hS) :
    dqcPullPushData.obj X = (Dqc X.obj).FullSubcategory := rfl

/-- Lemma 2.13: `f^*` is `Lf^* : D_qc(Y) ⥤ D_qc(X)` (`AlgebraicSpace.pullQc`). -/
theorem dqcPullPushData_pull {X Y : Sp B S hS} (f : X ⟶ Y) :
    dqcPullPushData.pull f = pullQc f.hom := rfl

/-- Lemma 2.13: `f_*` is `Rf_* : D_qc(X) ⥤ D_qc(Y)` (`AlgebraicSpace.pushQc`). -/
theorem dqcPullPushData_push {X Y : Sp B S hS} (f : X ⟶ Y) :
    dqcPullPushData.push f =
      pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs := rfl

/-- Lemma 2.13: the unit of `f^* ⊣ f_*` is the unit of AxiomMath's `Lf^* ⊣ Rf_*`
(Stacks 07A6). -/
theorem dqcPullPushData_adj_unit_app_hom {X Y : Sp B S hS} (f : X ⟶ Y)
    (E : (Dqc Y.obj).FullSubcategory) :
    ((dqcPullPushData.adj f).unit.app E).hom =
      (pullPushAdj f.hom).unit.app E.obj := rfl

/-- Lemma 2.13: the counit of `f^* ⊣ f_*` is the counit of AxiomMath's `Lf^* ⊣ Rf_*`
(Stacks 07A6). -/
theorem dqcPullPushData_adj_counit_app_hom {X Y : Sp B S hS} (f : X ⟶ Y)
    (E : (Dqc X.obj).FullSubcategory) :
    ((dqcPullPushData.adj f).counit.app E).hom =
      (pullPushAdj f.hom).counit.app E.obj := rfl

/-- Lemma 2.13: `d_{f,g}` is AxiomMath's canonical isomorphism `Lf^* Lg^* ≅ L(g ∘ f)^*` of
Stacks 0D6D (`DerivedPullbackComposition.canonical`); `pullComp f g` is its inverse. -/
theorem dqcPullPushData_pullComp_inv_app_hom {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : (Dqc Z.obj).FullSubcategory) :
    ((dqcPullPushData.pullComp f g).inv.app E).hom =
      ((DerivedPullbackComposition.canonical B S hS).iso f.hom g.hom (f.hom ≫ g.hom) rfl).hom.app
        E.obj := rfl

/-- Lemma 2.13: the components of `c_{f,g} : R(f ≫ g)_* ≅ Rg_* Rf_*` are those of the canonical
isomorphism of Stacks 0D6E (`canonicalPushComp`). -/
theorem dqcPullPushData_pushComp_hom_app_hom {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : (Dqc X.obj).FullSubcategory) :
    ((dqcPullPushData.pushComp f g).hom.app E).hom =
      (canonicalPushComp f.hom g.hom).hom.app E.obj :=
  (congrArg (fun c : pushSp (f ≫ g) ≅ pushSp f ⋙ pushSp g ↦ (c.hom.app E).hom)
    (pushCompQc_eq_pushIso f g)).trans (dqcRestriction.pushIso_hom_app_hom _ E)

/-- Lemma 2.13, Lipman (3.6.2): the composition isomorphisms `d_{f,g}` of `(-)^*` and `c_{f,g}`
of `(-)_*` are conjugate with respect to `L(f ≫ g)^* ⊣ R(f ≫ g)_*` and the composite
adjunction. -/
theorem dqcPullPushData_conj_comp {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((dqcPullPushData.adj g).comp (dqcPullPushData.adj f))
        (dqcPullPushData.adj (f ≫ g))
        (dqcPullPushData.pullComp f g).hom =
      (dqcPullPushData.pushComp f g).inv :=
  dqcPullPushData.conj_comp f g

end Fields

/-! ### The `Δ`-structure of `Lf^*`, `Rf_*` and of the adjunction, on `D(𝒪)` -/

section Delta

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- Lemma 2.13, `Δ`: `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` is a triangulated functor (Stacks 06YY, AxiomMath's
`isTriangulated_smallEtaleDerivedModulePullback`), for the commutation with shifts it carries as
a total left derived functor (`instCommShiftSmallEtaleDerivedModulePullback`). -/
theorem delta_pull : (pull f).IsTriangulated :=
  isTriangulated_smallEtaleDerivedModulePullback B S hS f

/-- Lemma 2.13, `Δ`: the adjunction `Lf^* ⊣ Rf_*` is compatible with the shifts of `D(𝒪_Y)` and
`D(𝒪_X)`, i.e. its unit and counit are morphisms of `Δ`-functors (AxiomMath's
`smallEtaleDerivedModuleAdjunction_commShift`). -/
theorem delta_adj : (pullPushAdj f).CommShift ℤ := by
  rw [pullPushAdj_eq]
  exact smallEtaleDerivedModuleAdjunction_commShift B S hS f

/-- Lemma 2.13, `Δ`: `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` is a triangulated functor: it is the right adjoint
of the triangulated functor `Lf^*`, the adjunction being compatible with the shifts. -/
theorem delta_push : (push f).IsTriangulated :=
  haveI := delta_adj f
  haveI := delta_pull f
  (pullPushAdj f).isTriangulated_rightAdjoint

end Delta

end DCAG.Mates
