/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap

/-!
# A pushed-forward base change map is a projection-formula map

Consider a square of categories and functors

```
     Lf
  A ---→ B
Lg |     | Lg'
   v     v
  A' --→ B'
     Lf'
```

in which *all four* functors have right adjoints, `Lf ⊣ Rf`, `Lf' ⊣ Rf'`, `Lg ⊣ Rg` and
`Lg' ⊣ Rg'`, and in which the two composites around the square are identified with one functor
`Lc` by `eg : Lg ⋙ Lf' ≅ Lc` and `ef : Lf ⋙ Lg' ≅ Lc`.  The base change map of
`DCAG.CategoryTheory.BaseChange.map` is then a morphism `Lg (Rf K) ⟶ Rf' (Lg' K)`, and
applying `Rg` to it gives

`Rg (Lg (Rf K)) ⟶ Rg (Rf' (Lg' K))`.

This file identifies that morphism: it is a *projection-formula map*, namely the mate under
`Lf ⊣ Rf` of the canonical comparison

`Lf ⋙ (Lg ⋙ Rg) ⟶ (Lg' ⋙ Rg') ⋙ Lf`

obtained by pasting the base change map of the transposed square with the comparison of the two
composites, followed by the conjugate isomorphism `Rg' ⋙ Rf ≅ Rf' ⋙ Rg` of the right adjoints.
No hypothesis is needed.

In the geometric situation of [Stacks, Tag 08IB] — a Cartesian square of schemes with `g` affine
— the two endofunctors `Lg ⋙ Rg = Rg_* Lg^*` and `Lg' ⋙ Rg' = Rg'_* L(g')^*` are identified by
[Stacks, Tag 08I9] with `- ⊗^𝐋 g_*𝒪_{S'}` and `- ⊗^𝐋 g'_*𝒪_{X'}`, and under those two
identifications the mate below becomes the projection-formula map

`Rf_*K ⊗^𝐋_{𝒪_S} A ⟶ Rf_*(K ⊗^𝐋_{𝒪_X} Lf^*A)`

of [Stacks, Tag 08B53] at `A = g_*𝒪_{S'}`.  That last step is supplied here too:
`mateEquiv_tensorTwoSquare_app` says that the abstract projection-formula map
`CategoryTheory.adjunctionTensorMap` of a bifunctor comparison *is* a mate of exactly this
shape, and `pushforward_map_eq_adjunctionTensorMap` carries the identification out, the two
identifications of the endofunctors and their compatibility with the comparison being the data
it takes.

## Main definitions

All in the namespace `DCAG.CategoryTheory.BaseChange`.

* `pullbackComparisonIso` — the comparison `Lg ⋙ Lf' ≅ Lf ⋙ Lg'` of the two composites around
  the square, as an isomorphism; its forward map is
  `DCAG.CategoryTheory.BaseChange.pullbackComparison`.
* `transposedTwoSquare` — the base change morphism `Rg ⋙ Lf ⟶ Lf' ⋙ Rg'` of the *transposed*
  square, the mate of the inverse comparison under `Lg ⊣ Rg` and `Lg' ⊣ Rg'`.
* `pullbackPushforwardSquare` — the comparison `Lf ⋙ (Lg ⋙ Rg) ⟶ (Lg' ⋙ Rg') ⋙ Lf`, the
  horizontal pasting of the comparison of the two composites with the transposed base change
  morphism.
* `projectionTwoSquare` — its mate under `Lf ⊣ Rf`: the projection-formula morphism
  `Rf ⋙ (Lg ⋙ Rg) ⟶ (Lg' ⋙ Rg') ⋙ Rf`.
* `rightCompositeIso` — the conjugate isomorphism `Rg' ⋙ Rf ≅ Rf' ⋙ Rg` of the right adjoints
  of the two composites around the square.

## Main results

* `projectionTwoSquare_app` and `pushforward_map_eq` — **the coherence**: the projection-formula
  morphism at `K` is `Rg` of the base change map at `K` followed by the conjugate isomorphism,
  and conversely.  Neither carries a hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.TwoSquare
open scoped CategoryTheory.Prod

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### The coherence -/

section Square

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Rg : A' ⥤ A} {Lg' : B ⥤ B'} {Rg' : B' ⥤ B} {Lc : A ⥤ B'}

variable (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- The comparison `Lg ⋙ Lf' ≅ Lf ⋙ Lg'` of the two composites around the square, as an
isomorphism.  Its forward map is `DCAG.CategoryTheory.BaseChange.pullbackComparison`. -/
def pullbackComparisonIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg' := eg ≪≫ ef.symm

/-- The base change morphism `Rg ⋙ Lf ⟶ Lf' ⋙ Rg'` of the **transposed** square: the mate,
under `Lg ⊣ Rg` and `Lg' ⊣ Rg'`, of the inverse comparison `Lf ⋙ Lg' ⟶ Lg ⋙ Lf'`. -/
def transposedTwoSquare : TwoSquare Rg Lf' Lf Rg' :=
  mateEquiv adjg adjg' (TwoSquare.mk _ _ _ _ (pullbackComparisonIso eg ef).inv)

/-- The comparison `Lf ⋙ (Lg ⋙ Rg) ⟶ (Lg' ⋙ Rg') ⋙ Lf` of the two endofunctors, obtained by
pasting the comparison of the two composites around the square with the base change morphism of
the transposed square. -/
def pullbackPushforwardSquare : TwoSquare (Lg ⋙ Rg) Lf Lf (Lg' ⋙ Rg') :=
  pullbackComparison eg ef ≫ₕ transposedTwoSquare adjg adjg' eg ef

/-- **The projection-formula morphism** `Rf ⋙ (Lg ⋙ Rg) ⟶ (Lg' ⋙ Rg') ⋙ Rf`: the mate, under
`Lf ⊣ Rf` on both sides, of `pullbackPushforwardSquare`. -/
def projectionTwoSquare : TwoSquare Rf (Lg' ⋙ Rg') (Lg ⋙ Rg) Rf :=
  mateEquiv adjf adjf (pullbackPushforwardSquare adjg adjg' eg ef)

/-- The conjugate isomorphism `Rg' ⋙ Rf ≅ Rf' ⋙ Rg` of the right adjoints of the two composites
around the square. -/
def rightCompositeIso : Rg' ⋙ Rf ≅ Rf' ⋙ Rg :=
  conjugateIsoEquiv (adjf.comp adjg') (adjg.comp adjf') (pullbackComparisonIso eg ef)

/-- The inverse of `rightCompositeIso` is the conjugate of the inverse of
`pullbackComparisonIso`. -/
lemma rightCompositeIso_inv :
    (rightCompositeIso adjf adjf' adjg adjg' eg ef).inv =
      conjugateEquiv (adjg.comp adjf') (adjf.comp adjg') (pullbackComparisonIso eg ef).inv :=
  rfl

/-- The mate, under `Lf' ⊣ Rf'` and `Lf ⊣ Rf`, of the transposed base change morphism is the
inverse of the conjugate isomorphism of the right adjoints of the two composites around the
square. -/
theorem mateEquiv_transposedTwoSquare :
    mateEquiv adjf' adjf (transposedTwoSquare adjg adjg' eg ef) =
      (rightCompositeIso adjf adjf' adjg adjg' eg ef).inv := by
  rw [rightCompositeIso_inv, transposedTwoSquare]
  exact iterated_mateEquiv_conjugateEquiv adjg adjg' adjf adjf'
    (TwoSquare.mk _ _ _ _ (pullbackComparisonIso eg ef).inv)

/-- **The coherence.**  The projection-formula morphism at `K` is `Rg` applied to the base change
map at `K`, followed by the conjugate isomorphism of the two iterated right adjoints. -/
theorem projectionTwoSquare_app (K : B) :
    (projectionTwoSquare adjf adjg adjg' eg ef).app K =
      Rg.map (map adjf adjf' eg ef K) ≫
        (rightCompositeIso adjf adjf' adjg adjg' eg ef).inv.app (Lg'.obj K) := by
  rw [projectionTwoSquare, pullbackPushforwardSquare,
    mateEquiv_vcomp adjf adjf' adjf (pullbackComparison eg ef)
      (transposedTwoSquare adjg adjg' eg ef),
    ← mateEquiv_transposedTwoSquare adjf adjf' adjg adjg' eg ef]
  simp [TwoSquare.vComp, map, twoSquare]

/-- **The coherence, solved for the pushed-forward base change map.**  `Rg` applied to the base
change map at `K` is the projection-formula morphism at `K` followed by the conjugate
isomorphism of the two iterated right adjoints. -/
theorem pushforward_map_eq (K : B) :
    Rg.map (map adjf adjf' eg ef K) =
      (projectionTwoSquare adjf adjg adjg' eg ef).app K ≫
        (rightCompositeIso adjf adjf' adjg adjg' eg ef).hom.app (Lg'.obj K) := by
  rw [projectionTwoSquare_app, Category.assoc,
    ← NatTrans.comp_app, (rightCompositeIso adjf adjf' adjg adjg' eg ef).inv_hom_id]
  simp

end Square

end DCAG.CategoryTheory.BaseChange

end
