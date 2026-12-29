/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicardBasePoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import SchemeTheory.EtaleCohomology.CohomologyOfAPoint
public import SchemeTheory.PicardSchemesOfCurves.CurveDegree
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicardScheme
public import SchemeTheory.ConstructionsOfSchemes.PicardScheme.PicardSequenceSplitExact.DescentGluing
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.PicardSequenceSplitExact.SplittingExactness
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.PicardSequenceSplitExact.Surjectivity
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Limits.VanKampen
public import Preliminaries.Tags.StacksAttribute

/-!
# The `k`-points of the Picard scheme of a curve: clause (2) of Tag 0BA0

Let `X` be a curve over a field `k` with a `k`-rational point, and suppose the Picard functor
`Pic_{X/k}` of [Stacks, Tag 0B9L] is representable — that is [Stacks, Tag 0B9Z], carried here as
a hypothesis exactly as in
`library/SchemeTheory/PicardSchemesOfCurves/PicardScheme/CurvePicardScheme.lean`.
This file supplies the comparison that clause (2) of [Stacks, Tag 0BA0] needs and that
`CurvePicardScheme.lean` records as missing: **the fppf sheafification changes nothing at the
base**, so `Pic(X) ≅ Pic_{X/k}(Spec k)` and the `k`-points of the Picard scheme are the
invertible `𝒪_X`-modules.

## The comparison, and where its two halves come from

`Pic_{X/k}` is by definition the fppf sheafification of the presheaf `T ↦ Pic(X_T)`
(`DCAG.PicardFunctor.picardFunctor`), and the comparison map is the sheafification unit
`DCAG.PicardFunctor.toPicardFunctor`. The assertion is that the unit is *bijective* at the
base object `Spec k`. Both halves are read off the split exact sequence of [Stacks, Tag 0B9N],

`0 ⟶ Pic(T) ⟶ Pic(X_T) ⟶ Pic_{X/S}(T) ⟶ 0`,

which `StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSequenceSplitExact.lean` already proves
for every test scheme `T`:

* *Surjectivity* is `DCAG.PicardFunctor.surjective_toPicardFunctorHom` at `T = Spec k`, with no
  further input. This is where fppf descent of line bundles enters, and it is already discharged
  there: effectivity of fpqc descent for quasi-coherent modules
  (`AlgebraicGeometry.QuasicoherentDescentData.isEffective_fpqcPrecoverage`) produces the module,
  and `DCAG.Picard.isInvertible_of_pullback_fpqcCover` makes it invertible.
* *Injectivity* is new, and is the one place where the base being a **field** is used. By
  exactness in the middle,
  `DCAG.PicardFunctor.exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom`, the kernel
  of the comparison at `T` is the image of `Pic(T)`. At `T = Spec k` that group vanishes —
  `AlgebraicGeometry.subsingleton_picardGroup_spec_field`, Tag 03QV — so the kernel is zero.

So the mathematics of the comparison is: *the relative Picard sequence at the base has
`Pic(Spec k) = 0` on its left, hence its right-hand map is injective as well as surjective.*

## Implementation notes

**What is hypothesis and what is conclusion.** Representability of the Picard functor
(Tag 0B9Z) is the instance hypothesis `(picardFunctor B hX hk f).IsRepresentable`, as in
`CurvePicardScheme.lean`. The `k`-rational point of `X` is carried as `σ` together with `hσ`;
Tag 0BA0 assumes `k` separably closed and `X` a smooth projective curve, under which such a
point exists, and the proof of 0BA0 in the Stacks Project opens by picking one. The
isomorphism `𝒪_T ⟶ f_{T,*}𝒪_{X_T}` for every test scheme is carried as `hOiso`; this is the
standing hypothesis of Tag 0B9N and holds for a proper curve with `H⁰(X, 𝒪_X) = k`. Nothing
here asserts that any of these exist.

**The two models of the Picard group.** `Pic(X_T)` in the relative Picard presheaf is
`DCAG.Picard.ofScheme`, the unshrunk skeleton in `Type (u+1)`, while
`AlgebraicGeometry.picardDegree` is defined on `AlgebraicGeometry.schemePicard`, the shrunk model
in `Type u`. The two are translated by `DCAG.GluePicard.picardModelAddEquiv`, which is pinned
on invertible modules by `DCAG.GluePicard.picardModelAddEquiv_classOf`; clause (2) is stated
with the genuine degree homomorphism across that translation, not with an abstract degree.

**What clause (2) carries.** That `P d` is the degree-`d` component `Pic^d_{X/k}` is not proved
here — it is the part of clause (1) that rests on the openness of the degree subfunctors
(Tag 0B9T) together with the degree of `𝒪(D)`, and `CurvePicardScheme.lean` likewise carries the
degree decomposition rather than constructing it. The degree of `𝒪(D)` is no longer among the
missing ingredients —
`AlgebraicGeometry.exists_isFiniteLocallyFreeOfRank_divisorSubscheme_eq_invertibleCurveDegree`
gives it — so what `hdeg` still carries is the openness of the degree subfunctors. It enters as
the family `j` of monomorphisms together with `hdeg`, which says precisely that a `k`-point of
`Pic_{X/k}` factors through `j d` exactly when the corresponding invertible module has degree `d`.

## References

* [Stacks Project, Tag 03QV](https://stacks.math.columbia.edu/tag/03QV)
* [Stacks Project, Tag 0B9L](https://stacks.math.columbia.edu/tag/0B9L)
* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
* [Stacks Project, Tag 0B9T](https://stacks.math.columbia.edu/tag/0B9T)
* [Stacks Project, Tag 0B9Z](https://stacks.math.columbia.edu/tag/0B9Z)
* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.Picard

/-- **Pullback along an isomorphism of schemes is an isomorphism of Picard groups.** Pullback
along `e.inv` is the two-sided inverse, the two composites being pullback along an identity. -/
def schemePullbackClassAddEquiv {X Y : Scheme.{u}} (e : X ≅ Y) : ofScheme Y ≃+ ofScheme X where
  toFun := schemePullbackClass e.hom
  invFun := schemePullbackClass e.inv
  left_inv x := by rw [schemePullbackClass_comp, e.inv_hom_id, schemePullbackClass_id]
  right_inv x := by rw [schemePullbackClass_comp, e.hom_inv_id, schemePullbackClass_id]
  map_add' := schemePullbackClass_add e.hom

/-- Pullback along an isomorphism, as an additive equivalence, is pullback along its forward
map. -/
@[simp]
theorem schemePullbackClassAddEquiv_apply {X Y : Scheme.{u}} (e : X ≅ Y) (x : ofScheme Y) :
    schemePullbackClassAddEquiv e x = schemePullbackClass e.hom x :=
  rfl

end DCAG.Picard

end
