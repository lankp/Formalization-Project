/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descending morphisms of schemes of finite presentation through an affine-transition limit

Let `D` be a cofiltered diagram of quasi-compact and quasi-separated schemes whose transition
morphisms are affine, and let `c` be a limit cone for it. Stacks 01ZM says that the category of
schemes of finite presentation over `c.pt` is the colimit over the index category of the
categories of schemes of finite presentation over the `D.obj i`. This file proves part (3) of
that statement: two morphisms over `D.obj i` whose base changes to `c.pt` agree already agree
over `D.obj j` for some `j ⟶ i`.

The proof applies Mathlib's
`AlgebraicGeometry.Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType` not to `D` itself but
to the diagram `j ↦ X ×_{D.obj i} D.obj j` of base changes of the source, indexed by the over
category `Over i`. The point is that this diagram is again a cofiltered diagram of quasi-compact
and quasi-separated schemes with affine transition morphisms, and that its limit is
`X ×_{D.obj i} c.pt`.

## Main definitions

* `AlgebraicGeometry.Scheme.baseChangeDiagram` is the diagram `j ↦ X ×_{D.obj i} D.obj j` on
  `Over i`.
* `AlgebraicGeometry.Scheme.baseChangeCone` is its cone with apex `X ×_{D.obj i} c.pt`.
* `AlgebraicGeometry.Scheme.baseChangeStructureMap` is the natural morphism from
  `baseChangeDiagram` to the constant diagram at `D.obj i`.

## Implementation notes

Mathlib's two factorization lemmas are stated for a diagram indexed by a category `I : Type u`
with `[Category.{u} I]`, where `u` is the universe of the schemes. The diagram of base changes is
indexed by `Over i`, whose universes are those of `I`, so the statements here are given for
`{I : Type v} [Category.{w} I] [EssentiallySmall.{u} I]` and transported along
`CategoryTheory.equivSmallModel`; `CategoryTheory.CostructuredArrow.essentiallySmall` then
supplies `EssentiallySmall.{u} (Over i)`. A limit in a smaller category of schemes need not stay
a limit after enlarging the universe, which is why smallness is a hypothesis rather than a
consequence.

`baseChangeDiagram` is defined as a composite of `CategoryTheory.Over.post`,
`CategoryTheory.Over.pullback` and `CategoryTheory.Over.forget`, so that
`CategoryTheory.Over.isLimitConePost` gives `isLimitBaseChangeCone` for free. None of its
components are reducible, so `rw` and `simp` cannot see that `(baseChangeDiagram D i X).obj j` is
`pullback (D.map j.hom) X.hom`; the four lemmas `baseChangeDiagram_map_fst`,
`baseChangeDiagram_map_snd`, `baseChangeCone_π_fst` and `baseChangeCone_π_snd` are the interface
through which the rest of the file works, each proved by `dsimp only` down to a `pullback.lift`
and then `CategoryTheory.Limits.pullback.lift_fst`. They also pin the definitions down: a cone
over a diagram of pullbacks is determined by the two projections of each of its legs.

Parts (1) and (2) of Stacks 01ZM are not proved here. Part (1) — that every scheme of finite
presentation over `c.pt` descends — needs the existence of limits of affine-transition systems
(Stacks 01YX) and the relative approximation result Stacks 0GS1. Part (2) needs
`baseChangeComparison` together with `exists_π_app_comp_eq_of_essentiallySmall`, both provided
here; what blocks it is that `Category.assoc` is not applicable, as a `rw` or a `simp` lemma, to
a term `(h ≫ (baseChangeCone D i X c).π.app j) ≫ pullback.fst _ _`, because that term is not
type-correct at `implicit` transparency.

## References

* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
-/
@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry.Scheme

section BaseChange

variable {I : Type v} [Category.{w} I] (D : I ⥤ Scheme.{u}) (i : I) (X : Over (D.obj i))

/-- Given a diagram `D` of schemes, an index `i` and a scheme `X` over `D.obj i`, the diagram
`j ↦ X ×_{D.obj i} D.obj j` of base changes of `X`, indexed by the objects of `D` over `i`. -/
@[sga "3 VIB 10.0"]
def baseChangeDiagram : Over i ⥤ Scheme.{u} :=
  Over.post D ⋙ Over.pullback X.hom ⋙ Over.forget _

/-- The value of `AlgebraicGeometry.Scheme.baseChangeDiagram` at `j` is the base change of `X`
along the transition morphism `D.obj j.left ⟶ D.obj i`. -/
@[simp]
theorem baseChangeDiagram_obj (j : Over i) :
    (baseChangeDiagram D i X).obj j = pullback (D.map j.hom) X.hom :=
  rfl

/-- The transition morphisms of `AlgebraicGeometry.Scheme.baseChangeDiagram` are, on the
`D`-component, the transition morphisms of `D`. -/
@[reassoc (attr := simp)]
theorem baseChangeDiagram_map_fst {j k : Over i} (e : j ⟶ k) :
    (baseChangeDiagram D i X).map e ≫ pullback.fst (D.map k.hom) X.hom =
      pullback.fst (D.map j.hom) X.hom ≫ D.map e.left := by
  dsimp only [baseChangeDiagram, Functor.comp_map, Over.forget_map]
  exact pullback.lift_fst _ _ _

/-- The transition morphisms of `AlgebraicGeometry.Scheme.baseChangeDiagram` are the identity on
the `X`-component. -/
@[reassoc (attr := simp)]
theorem baseChangeDiagram_map_snd {j k : Over i} (e : j ⟶ k) :
    (baseChangeDiagram D i X).map e ≫ pullback.snd (D.map k.hom) X.hom =
      pullback.snd (D.map j.hom) X.hom := by
  dsimp only [baseChangeDiagram, Functor.comp_map, Over.forget_map]
  exact pullback.lift_snd _ _ _

/-- The transition morphisms of `AlgebraicGeometry.Scheme.baseChangeDiagram` are affine, being
base changes of the transition morphisms of `D`. -/
theorem isAffineHom_baseChangeDiagram_map
    [∀ {j k : I} (e : j ⟶ k), IsAffineHom (D.map e)] {j k : Over i} (e : j ⟶ k) :
    IsAffineHom ((baseChangeDiagram D i X).map e) := by
  have inst : IsAffineHom (D.map e.left) := inferInstance
  have sq : IsPullback ((baseChangeDiagram D i X).map e) (pullback.fst (D.map j.hom) X.hom)
      (pullback.fst (D.map k.hom) X.hom) (D.map e.left) := by
    refine IsPullback.of_right ?_ (baseChangeDiagram_map_fst D i X e)
      ((IsPullback.of_hasPullback (D.map k.hom) X.hom).flip)
    rw [baseChangeDiagram_map_snd, ← D.map_comp, Over.w]
    exact (IsPullback.of_hasPullback (D.map j.hom) X.hom).flip
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip inst

variable (c : Cone D)

/-- The cone over `AlgebraicGeometry.Scheme.baseChangeDiagram` with apex `X ×_{D.obj i} c.pt`
obtained from a cone `c` over `D`. -/
def baseChangeCone : Cone (baseChangeDiagram D i X) :=
  (Over.pullback X.hom ⋙ Over.forget _).mapCone ((Over.conePost _ _).obj c)

/-- The apex of `AlgebraicGeometry.Scheme.baseChangeCone` is the base change of `X` along the
leg of `c` at `i`. -/
@[simp]
theorem baseChangeCone_pt : (baseChangeCone D i X c).pt = pullback (c.π.app i) X.hom :=
  rfl

/-- On the `D`-component, the legs of `AlgebraicGeometry.Scheme.baseChangeCone` are the legs
of `c`. -/
@[reassoc (attr := simp)]
theorem baseChangeCone_π_fst (j : Over i) :
    (baseChangeCone D i X c).π.app j ≫ pullback.fst (D.map j.hom) X.hom =
      pullback.fst (c.π.app i) X.hom ≫ c.π.app j.left := by
  dsimp only [baseChangeCone, Functor.mapCone, Cone.functoriality, Functor.comp_map,
    Over.forget_map]
  exact pullback.lift_fst _ _ _

/-- On the `X`-component, the legs of `AlgebraicGeometry.Scheme.baseChangeCone` are the
identity. -/
@[reassoc (attr := simp)]
theorem baseChangeCone_π_snd (j : Over i) :
    (baseChangeCone D i X c).π.app j ≫ pullback.snd (D.map j.hom) X.hom =
      pullback.snd (c.π.app i) X.hom := by
  dsimp only [baseChangeCone, Functor.mapCone, Cone.functoriality, Functor.comp_map,
    Over.forget_map]
  exact pullback.lift_snd _ _ _

/-- `AlgebraicGeometry.Scheme.baseChangeCone` is a limit cone whenever `c` is: base change
preserves limits, and `CategoryTheory.Over.forget i` is initial on a cofiltered category. -/
def isLimitBaseChangeCone [IsCofiltered I] (hc : IsLimit c) :
    IsLimit (baseChangeCone D i X c) :=
  haveI : IsConnected (Over i) := isConnected_of_isTerminal (Over i) Over.mkIdTerminal
  isLimitOfPreserves (Over.pullback X.hom ⋙ Over.forget _) (Over.isLimitConePost _ hc)

end BaseChange

end AlgebraicGeometry.Scheme

end

end
