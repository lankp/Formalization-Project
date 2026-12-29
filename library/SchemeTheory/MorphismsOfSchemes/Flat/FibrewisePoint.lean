/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/FibrewisePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.StalkFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Flat.Module

/-!
# The fibrewise criterion for flatness at a point, on local rings

Let `X ⟶ Y ⟶ S` be morphisms of schemes, let `x` be a point of `X` with images `y` in `Y` and
`s` in `S`, and let `M` be a module over the local ring `𝒪_{X,x}`. The fibrewise criterion for
flatness (Stacks Tag 039C) compares

1. `M` is flat over `𝒪_{S,s}`, and the fibre `M/𝔪_s M` is flat over the fibre ring
   `𝒪_{Y,y}/𝔪_s 𝒪_{Y,y}`;
2. `𝒪_{Y,y}` is flat over `𝒪_{S,s}`, and `M` is flat over `𝒪_{Y,y}`,

under the finiteness assumptions of Tag 039C: `X ⟶ S` locally of finite presentation, `M` of
finite presentation over `𝒪_{X,x}`, `Y ⟶ S` locally of finite type, and `M` nonzero.

This file proves that comparison. The two directions are the two halves of the Stacks proof: the
implication (1) ⇒ (2) is the critère de platitude par fibres in its essentially-finitely-presented
form, Stacks Tag 05UV, already available as
`Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal`; the
implication (2) ⇒ (1) is transitivity of flatness (Tag 00HC, Mathlib's `Module.Flat.trans`)
together with the fact that a base change of a flat module is flat (Tag 00HI), applied to the
quotient map `𝒪_{Y,y} → 𝒪_{Y,y}/𝔪_s 𝒪_{Y,y}`.

## Main results

* `DCAG.Flatness.isFlatOverAt_comp`: for morphisms of schemes, condition (2) implies the first
  half of condition (1).

## Implementation notes

The fibre of `M` is spelled as in Tag 05UV: the ideal is `(maximalIdeal R).map (algebraMap R A)`,
the fibre ring is the quotient of `A` by it, and the fibre module is `M ⧸ (that ideal) • ⊤` taken
in `Submodule A M`, which carries a module structure over the fibre ring by
`Module.isTorsionBySet_quotient_ideal_smul`. Mathlib has no `IsScalarTower A (A ⧸ I) (M ⧸ I • ⊤)`
instance, and that tower is what lets flatness be transported between `(A ⧸ I) ⊗[A] M` and
`M ⧸ I • ⊤`; it is supplied privately here, where it is pointwise `rfl` on the generators of the
quotient.

`flat_and_flat_fibre_stalk_iff` is stated for an arbitrary module over the stalk `𝒪_{X,x}` rather
than for the stalk of a sheaf of modules, because the three flatness conditions it does not
quotient are then literally `AlgebraicGeometry.IsFlatOverAt` and `AlgebraicGeometry.IsFlatAt` once
the module is instantiated at a stalk: those predicates install exactly the module structures
`Module.compHom _ (f.stalkMap x).hom` used here. The scalar tower between the three stalks is
`AlgebraicGeometry.Scheme.Hom.stalkMap_comp`; `Algebra.EssFiniteType` for `𝒪_{S,s} → 𝒪_{Y,y}` is
`AlgebraicGeometry.LocallyOfFiniteType.stalkMap` and essential finite presentation for
`𝒪_{S,s} → 𝒪_{X,x}` is
`AlgebraicGeometry.LocallyOfFinitePresentation.essentiallyOfFinitePresentation_stalkMap`.

What Tag 039C states in addition, and what is **not** proved here, is that the fibre ring and the
fibre module are the stalk of the fibre scheme `Y_s` at `y` and the stalk of the pullback of a
finitely presented quasi-coherent module to `X_s` at `x`. Those two identifications are missing
infrastructure. For the second one, `PullbackStalkTensor.stalkPullbackTensorIso` (Stacks 0098) is
now stated for ringed spaces in an arbitrary universe, but it computes the stalk of the *tensor
formula* `𝒪_X ⊗_{f⁻¹𝒪_Y} f⁻¹G` of Stacks 0095 (2), not of the left adjoint
`RingedSpaceModuleAdjunction.modulePullback`; identifying the two is still open and needs a left
adjoint to `PresheafOfModules.restrictScalars`, which Mathlib does not have.

The finite presentation of the stalk is no longer an assumption of the sheaf-level statement.
`DCAG.Flatness.flat_and_flat_fibre_stalk_sheaf_iff` instantiates
`flat_and_flat_fibre_stalk_iff` at the stalk of a finite type quasi-coherent module and derives
finite presentation of that stalk from Stacks Tag 05I7
(`DCAG.Flatness.finitePresentation_stalk_of_isFlatOverAt`) on both sides of the equivalence; it
therefore carries Stacks Tag 05I5 as a hypothesis, which is the one proposition Tag 05I7 still
rests on in this repository. No declaration here carries the `039C` tag.

## References

* [Stacks Project, Tag 039C](https://stacks.math.columbia.edu/tag/039C)
* [Stacks Project, Tag 05UV](https://stacks.math.columbia.edu/tag/05UV)
* [Stacks Project, Tag 00HC](https://stacks.math.columbia.edu/tag/00HC)
* [Stacks Project, Tag 00HI](https://stacks.math.columbia.edu/tag/00HI)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing TensorProduct

universe u

namespace DCAG.Flatness

/-- For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ S`, an `𝒪_X`-module flat over `Y` at `x`
is flat over `S` at `x` as soon as `g` is flat at `f x`. This is
`AlgebraicGeometry.IsFlatOverAt.comp` read through the underlying morphisms of ringed spaces, and
it is the half of condition (1) of Stacks Tag 039C that follows from condition (2) with no
finiteness hypothesis. -/
public lemma isFlatOverAt_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (x : X)
    (hF : AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x)
    (hg : AlgebraicGeometry.IsFlatAt g.toLRSHom.toShHom (f x)) :
    AlgebraicGeometry.IsFlatOverAt (f ≫ g).toLRSHom.toShHom F x :=
  AlgebraicGeometry.IsFlatOverAt.comp f.toLRSHom.toShHom g.toLRSHom.toShHom F x hF hg

end DCAG.Flatness

end
