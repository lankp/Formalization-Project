/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/CompositionData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekOfCompactification
public import SchemeTheory.MoreOnFlatness.Compactification.OverIntermediate
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SchemeTheoreticImage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Compactifications for a composite of two morphisms

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes separated and of finite type over a
Noetherian scheme.  Choose a compactification `i : Y ⟶ Ȳ` of `Y` over `Z` and a compactification
`X ⟶ X̄` of `X` over `Ȳ`.  With `U = X̄ ×_Ȳ Y` this gives the compactifications `X ⟶ X̄ ⟶ Z` of
`g ∘ f` and `X ⟶ U ⟶ Y` of `f`, and the cartesian square along which the isomorphism
`(g ∘ f)^! ≅ f^! ∘ g^!` is a base change ([Stacks, Tag 0ATX]):

```
U ----> X̄
|       |
Y --i-> Ȳ
```

## Main definitions

* `AlgebraicGeometry.CompactificationOf.ofFactorization`: the compactification given by an open
  immersion and a proper morphism.
* `DCAG.Duality.CompositionData`: the two chosen compactifications.
* `DCAG.Duality.CompositionData.outer`, `DCAG.Duality.CompositionData.inner`: the compactifications
  of `g ∘ f` and of `f` they give.
* `DCAG.Duality.CompositionData.ofCompactifications`: a choice with a given compactification of `Y`.

## Main results

* `DCAG.Duality.CompositionData.isPullback_innerFst`: the square is cartesian.

## References

* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0A9Z](https://stacks.math.columbia.edu/tag/0A9Z)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.CompactificationOf

/-- **The compactification given by a factorization**: an open immersion `ι : X ⟶ P` followed by a
proper morphism `π : P ⟶ B`, with composite `h`. -/
@[sga "4 XVII 3.2.5"]
def ofFactorization {X B : Scheme.{u}} {h : X ⟶ B} (P : Scheme.{u}) (ι : X ⟶ P) (π : P ⟶ B)
    [IsOpenImmersion ι] [IsProper π] (w : ι ≫ π = h) : CompactificationOf (Over.mk h) :=
  ⟨StructuredArrow.mk (Y := Over.mk π) (Over.homMk ι w), ⟨inferInstanceAs (IsOpenImmersion ι),
    inferInstanceAs (IsProper π)⟩⟩

/-- A compactification factors its structure morphism. -/
theorem immersion_comp_toBase {S : Scheme.{u}} {X : Over S} (j : CompactificationOf X) :
    j.immersion ≫ j.toBase = X.hom := by
  simp [CompactificationOf.immersion, CompactificationOf.toBase]

end AlgebraicGeometry.CompactificationOf

namespace DCAG.Duality

variable {S : Scheme.{u}} [IsNoetherian S] {X Y Z : FTS S} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **A choice of compactifications for a composite** ([Stacks, Tag 0ATX], in the proof): a
compactification `i : Y ⟶ Ȳ` of `Y` over `Z`, and a compactification of `X` over `Ȳ`, where `X` lies
over `Ȳ` by `f` followed by `i`. -/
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
  D.top.immersion_comp_toBase

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The compactification of `Y` factors `g`. -/
theorem base_immersion_comp_toBase : D.base.immersion ≫ D.base.toBase = g.left :=
  D.base.immersion_comp_toBase

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The composite `X ⟶ X̄ ⟶ Ȳ ⟶ Z` is `f ≫ g`. -/
theorem top_immersion_comp_toBase_comp_toBase :
    D.top.immersion ≫ D.top.toBase ≫ D.base.toBase = f.left ≫ g.left := by
  rw [← Category.assoc, top_immersion_comp_toBase, Category.assoc, base_immersion_comp_toBase]

/-- **The compactification `X ⟶ X̄ ⟶ Z` of `f ≫ g`.** -/
def outer : CompactificationOf (Over.mk (f ≫ g).left) :=
  CompactificationOf.ofFactorization D.top.space D.top.immersion
    (D.top.toBase ≫ D.base.toBase) D.top_immersion_comp_toBase_comp_toBase

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The ambient scheme of `D.outer` is `X̄`. -/
@[simp] theorem outer_space : D.outer.space = D.top.space := rfl

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The open immersion of `D.outer` is `X ⟶ X̄`. -/
@[simp] theorem outer_immersion : D.outer.immersion = D.top.immersion := rfl

omit [AlgebraicGeometry.IsNoetherian S] in
/-- The proper morphism of `D.outer` is `X̄ ⟶ Ȳ ⟶ Z`. -/
@[simp] theorem outer_toBase : D.outer.toBase = D.top.toBase ≫ D.base.toBase := rfl

/-- The open immersion `i : Y ⟶ Ȳ`, with source `Y`. -/
def baseImmersion : Y.left ⟶ D.base.space := D.base.immersion

/-- The open immersion `X ⟶ X̄`, with source `X`. -/
def topImmersion : X.left ⟶ D.top.space := D.top.immersion

/-- `i : Y ⟶ Ȳ` is an open immersion. -/
instance : IsOpenImmersion D.baseImmersion := inferInstanceAs (IsOpenImmersion D.base.immersion)

/-- `X ⟶ X̄` is an open immersion. -/
instance : IsOpenImmersion D.topImmersion := inferInstanceAs (IsOpenImmersion D.top.immersion)

omit [AlgebraicGeometry.IsNoetherian S] in
/-- `X ⟶ X̄ ⟶ Ȳ` is `f` followed by `i`. -/
theorem topImmersion_comp_toBase : D.topImmersion ≫ D.top.toBase = f.left ≫ D.baseImmersion :=
  D.top_immersion_comp_toBase

/-- The inverse image `U = X̄ ×_Ȳ Y` of `Y` in `X̄`. -/
abbrev innerSpace : Scheme.{u} := pullback D.top.toBase D.baseImmersion

/-- The open immersion `U ⟶ X̄`. -/
abbrev innerFst : D.innerSpace ⟶ D.top.space := pullback.fst _ _

/-- The proper morphism `U ⟶ Y`. -/
abbrev innerSnd : D.innerSpace ⟶ Y.left := pullback.snd _ _

/-- The open immersion `X ⟶ U`. -/
def innerImmersion : X.left ⟶ D.innerSpace :=
  pullback.lift D.topImmersion f.left D.topImmersion_comp_toBase

omit [AlgebraicGeometry.IsNoetherian S] in
/-- `X ⟶ U ⟶ X̄` is the open immersion of `X` into `X̄`. -/
@[reassoc (attr := simp)]
theorem innerImmersion_fst : D.innerImmersion ≫ D.innerFst = D.topImmersion :=
  pullback.lift_fst _ _ _

omit [AlgebraicGeometry.IsNoetherian S] in
/-- `X ⟶ U ⟶ Y` is `f`. -/
@[reassoc (attr := simp)]
theorem innerImmersion_snd : D.innerImmersion ≫ D.innerSnd = f.left :=
  pullback.lift_snd _ _ _

/-- `X ⟶ U` is an open immersion. -/
instance : IsOpenImmersion D.innerImmersion := by
  have : IsOpenImmersion (D.innerImmersion ≫ D.innerFst) := by
    rw [innerImmersion_fst]; infer_instance
  exact IsOpenImmersion.of_comp _ D.innerFst

omit [AlgebraicGeometry.IsNoetherian S] in
/-- **The square `U ⟶ X̄` over `Y ⟶ Ȳ` is cartesian.** -/
theorem isPullback_innerFst :
    IsPullback D.innerFst D.innerSnd D.top.toBase D.baseImmersion :=
  IsPullback.of_hasPullback _ _

/-- **The compactification `X ⟶ U ⟶ Y` of `f`.** -/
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
/-- The proper morphism of `D.inner` is `U ⟶ Y`. -/
@[simp] theorem inner_toBase : D.inner.toBase = D.innerSnd := rfl

/-! ### A choice with a given compactification of `Y` -/

section OfCompactifications

variable (jfg : CompactificationOf (Over.mk (f ≫ g).left))
  (jg : CompactificationOf (Over.mk g.left))

include jfg in
/-- **`X` has a compactification over the compactification `Ȳ` of `Y`** if it has one over `Z`:
[Stacks, Tag 0A9Z] for `X ⟶ Ȳ ⟶ Z`. -/
theorem exists_top : Nonempty (CompactificationOf (Over.mk (f.left ≫ jg.immersion))) := by
  have hg : jg.immersion ≫ jg.toBase = g.left := jg.immersion_comp_toBase
  have h : (f.left ≫ jg.immersion) ≫ jg.toBase = f.left ≫ g.left := by
    rw [Category.assoc, hg]
  obtain ⟨j, -⟩ := exists_quasiCompact_compactification_over (f.left ≫ jg.immersion) jg.toBase
    ⟨CompactificationOf.ofFactorization jfg.space jfg.immersion jfg.toBase
      (jfg.immersion_comp_toBase.trans h.symm), inferInstance⟩
  exact ⟨j⟩

/-- **A choice whose compactification of `Y` is the given one.** -/
def ofCompactifications : CompositionData f g :=
  ⟨jg, Classical.choice (exists_top jfg jg)⟩

/-- The compactification of `Y` in `ofCompactifications jfg jg` is `jg`. -/
@[simp] theorem ofCompactifications_base : (ofCompactifications jfg jg).base = jg := rfl

end OfCompactifications

end CompositionData

end DCAG.Duality

end
