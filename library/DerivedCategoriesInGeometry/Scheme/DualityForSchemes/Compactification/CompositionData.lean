/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/CompositionData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekIndependence
public import SchemeTheory.MoreOnFlatness.Compactification.OverIntermediate
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The compactifications that compute `(g ∘ f)^!`, `f^!` and `g^!` together

In the situation of [Stacks, Tag 0F42] let `f : X ⟶ Y` and `g : Y ⟶ Z` be composable morphisms of
`AlgebraicGeometry.FTS S`. The proof of [Stacks, Tag 0ATX] chooses a compactification
`i : Y ⟶ Ȳ` of `Y` over `Z` and then a compactification `X ⟶ X̄` of `X` over `Ȳ`. These two
choices determine

* a compactification `X ⟶ X̄ ⟶ Z` of `X` over `Z`, which computes `(g ∘ f)^!`;
* the inverse image `U = X̄ ×_Ȳ Y` of `Y` in `X̄`, and the compactification `X ⟶ U ⟶ Y` of `X`
  over `Y`, which computes `f^!`;

and the base change square

```
U --fst--> X̄
|q          |p
Y ---i---> Ȳ
```

which is cartesian by construction. This file records the choice, `DCAG.Duality.CompositionData`,
the two derived compactifications, morphisms of choices, and the existence of a choice dominating
two given ones — the reduction step of the second half of the source's proof.

## Main definitions

All in the namespace `DCAG.Duality`.

* `AlgebraicGeometry.CompactificationOf.ofFactorization` — the compactification given by an open
  immersion followed by a proper morphism.
* `CompositionData f g` — a compactification of `Y` over `Z` and one of `X` over it.
* `CompositionData.outer`, `CompositionData.inner` — the compactifications of `f ≫ g` and of `f`
  that a choice determines.

## Main results

* `CompositionData.isPullback_innerFst` — the square `U ⟶ X̄`, `Y ⟶ Ȳ` is cartesian.
* `CompositionData.exists_dense_hom` — two choices are dominated by a third, through morphisms of
  choices out of a choice whose compactifications all have dense interior; this is the step of the
  source's proof that uses [Stacks, Tag 0ATU] and [Stacks, Tag 0ATV].

## References

* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
* [Stacks Project, Tag 0ATV](https://stacks.math.columbia.edu/tag/0ATV)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.CompactificationOf

/-- **The compactification given by a factorization through a proper morphism**: an open
immersion `ι : X ⟶ P` followed by a proper morphism `π : P ⟶ B` whose composite is `h`. -/
@[sga "4 XVII 3.2.5"]
def ofFactorization {X B : Scheme.{u}} {h : X ⟶ B} (P : Scheme.{u}) (ι : X ⟶ P) (π : P ⟶ B)
    [IsOpenImmersion ι] [IsProper π] (w : ι ≫ π = h) : CompactificationOf (Over.mk h) :=
  ⟨StructuredArrow.mk (Y := Over.mk π) (Over.homMk ι w), ⟨inferInstanceAs (IsOpenImmersion ι),
    inferInstanceAs (IsProper π)⟩⟩

/-- A compactification factors its structure morphism. -/
theorem immersion_comp_toBase' {S : Scheme.{u}} {X : Over S} (j : CompactificationOf X) :
    j.immersion ≫ j.toBase = X.hom := by
  simp [CompactificationOf.immersion, CompactificationOf.toBase]

end AlgebraicGeometry.CompactificationOf

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsNoetherian S] {X Y Z : FTS S} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **The choices made in the proof of [Stacks, Tag 0ATX]**: a compactification `i : Y ⟶ Ȳ` of
`Y` over `Z`, and a compactification `X ⟶ X̄` of `X` over `Ȳ`, where `X` lies over `Ȳ` through
`f` followed by `i`. -/
structure CompositionData where
  /-- The compactification `Y ⟶ Ȳ ⟶ Z` of `g`. -/
  base : CompactificationOf (Over.mk g.left)
  /-- The compactification `X ⟶ X̄ ⟶ Ȳ` of `f ≫ i`. -/
  top : CompactificationOf (Over.mk (f.left ≫ base.immersion))

namespace CompositionData

variable {f g} (D : CompositionData f g)

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The compactification of `X` over `Ȳ` factors `f ≫ i`. -/
theorem top_immersion_comp_toBase :
    D.top.immersion ≫ D.top.toBase = f.left ≫ D.base.immersion :=
  D.top.immersion_comp_toBase'

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The compactification of `Y` factors `g`. -/
theorem base_immersion_comp_toBase : D.base.immersion ≫ D.base.toBase = g.left :=
  D.base.immersion_comp_toBase'

/-- **The compactification `X ⟶ X̄ ⟶ Ȳ ⟶ Z` of `f ≫ g`** determined by a choice. -/
def outer : CompactificationOf (Over.mk (f ≫ g).left) :=
  CompactificationOf.ofFactorization D.top.space D.top.immersion
    (D.top.toBase ≫ D.base.toBase) (by
      rw [← Category.assoc, top_immersion_comp_toBase, Category.assoc,
        base_immersion_comp_toBase]
      rfl)

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The ambient scheme of `D.outer` is `X̄`. -/
@[simp] theorem outer_space : D.outer.space = D.top.space := rfl

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The open immersion of `D.outer` is `X ⟶ X̄`. -/
@[simp] theorem outer_immersion : D.outer.immersion = D.top.immersion := rfl

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The proper morphism of `D.outer` is `X̄ ⟶ Ȳ ⟶ Z`. -/
@[simp] theorem outer_toBase : D.outer.toBase = D.top.toBase ≫ D.base.toBase := rfl

/-- The open immersion `i : Y ⟶ Ȳ`, with source `Y` itself. -/
def baseImm : Y.left ⟶ D.base.space := D.base.immersion

/-- The open immersion `X ⟶ X̄`, with source `X` itself. -/
def topImm : X.left ⟶ D.top.space := D.top.immersion

/-- `i : Y ⟶ Ȳ` is an open immersion. -/
instance : IsOpenImmersion D.baseImm := inferInstanceAs (IsOpenImmersion D.base.immersion)

/-- `X ⟶ X̄` is an open immersion. -/
instance : IsOpenImmersion D.topImm := inferInstanceAs (IsOpenImmersion D.top.immersion)

omit [AlgebraicGeometry.IsNoetherian S] in
/-- `X ⟶ X̄ ⟶ Ȳ` is `f` followed by `i`. -/
theorem topImm_comp_toBase : D.topImm ≫ D.top.toBase = f.left ≫ D.baseImm :=
  D.top_immersion_comp_toBase

/-- The inverse image `U = X̄ ×_Ȳ Y` of `Y` in `X̄`. -/
abbrev innerSpace : Scheme.{u} := pullback D.top.toBase D.baseImm

/-- The open immersion `U ⟶ X̄`. -/
abbrev innerFst : D.innerSpace ⟶ D.top.space := pullback.fst _ _

/-- The proper morphism `q : U ⟶ Y`. -/
abbrev innerSnd : D.innerSpace ⟶ Y.left := pullback.snd _ _

/-- The open immersion `X ⟶ U`. -/
def innerImmersion : X.left ⟶ D.innerSpace :=
  pullback.lift D.topImm f.left D.topImm_comp_toBase

omit [AlgebraicGeometry.IsNoetherian S] in
/-- `X ⟶ U ⟶ X̄` is the open immersion of `X` into `X̄`. -/
@[reassoc (attr := simp)]
theorem innerImmersion_fst : D.innerImmersion ≫ D.innerFst = D.topImm :=
  pullback.lift_fst _ _ _

omit [AlgebraicGeometry.IsNoetherian S] in
/-- `X ⟶ U ⟶ Y` is `f`. -/
@[reassoc (attr := simp)]
theorem innerImmersion_snd : D.innerImmersion ≫ D.innerSnd = f.left :=
  pullback.lift_snd _ _ _

/-- `X ⟶ U` is an open immersion, since its composite with the open immersion `U ⟶ X̄` is. -/
instance : IsOpenImmersion D.innerImmersion := by
  have : IsOpenImmersion (D.innerImmersion ≫ D.innerFst) := by
    rw [innerImmersion_fst]; infer_instance
  exact IsOpenImmersion.of_comp _ D.innerFst

omit [AlgebraicGeometry.IsNoetherian S] in
/-- **The square `U ⟶ X̄` over `Y ⟶ Ȳ` is cartesian**, by construction. -/
theorem isPullback_innerFst :
    IsPullback D.innerFst D.innerSnd D.top.toBase D.baseImm :=
  IsPullback.of_hasPullback _ _

/-- **The compactification `X ⟶ U ⟶ Y` of `f`** determined by a choice. -/
def inner : CompactificationOf (Over.mk f.left) :=
  CompactificationOf.ofFactorization D.innerSpace D.innerImmersion D.innerSnd
    D.innerImmersion_snd

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The ambient scheme of `D.inner` is `U`. -/
@[simp] theorem inner_space : D.inner.space = D.innerSpace := rfl

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The open immersion of `D.inner` is `X ⟶ U`. -/
@[simp] theorem inner_immersion : D.inner.immersion = D.innerImmersion := rfl

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The proper morphism of `D.inner` is `q : U ⟶ Y`. -/
@[simp] theorem inner_toBase : D.inner.toBase = D.innerSnd := rfl

/-! ### A choice through given compactifications of `f ≫ g` and of `g` -/

section OfCompactifications

variable (jfg : CompactificationOf (Over.mk (f ≫ g).left))
  (jg : CompactificationOf (Over.mk g.left))

include jfg in
/-- **A compactification of `X` over the compactification `Ȳ` of `Y`**, given compactifications of
`f ≫ g` and of `g`: [Stacks, Tag 0A9Z], applied to `X ⟶ Ȳ ⟶ Z` with `X` compactifiable over `Z`
through the given compactification of `f ≫ g`. -/
theorem exists_top : Nonempty (CompactificationOf (Over.mk (f.left ≫ jg.immersion))) := by
  obtain ⟨j, -⟩ := exists_quasiCompact_compactification_over (f.left ≫ jg.immersion) jg.toBase
    ⟨CompactificationOf.ofFactorization jfg.space jfg.immersion jfg.toBase (by
        rw [jfg.immersion_comp_toBase', Category.assoc, jg.immersion_comp_toBase']
        rfl),
      inferInstance⟩
  exact ⟨j⟩

/-- **A choice of compactifications whose compactification of `Y` is the given one**, the
compactification of `X` over it being given by [Stacks, Tag 0A9Z]. -/
noncomputable def ofCompactifications : CompositionData f g :=
  ⟨jg, Classical.choice (exists_top jfg jg)⟩

/-- The compactification of `Y` in `ofCompactifications jfg jg` is `jg`. -/
@[simp] theorem ofCompactifications_base : (ofCompactifications jfg jg).base = jg := rfl

end OfCompactifications

end CompositionData

end DCAG.Duality

end
