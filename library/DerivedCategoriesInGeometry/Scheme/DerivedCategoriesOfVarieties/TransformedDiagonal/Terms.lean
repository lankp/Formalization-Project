/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/TransformedDiagonal/Terms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The terms of the transformed resolution of the diagonal, with nothing carried

The terms `AlgebraicGeometry.DiagonalResolution.transformedTerm` of the complex of
[Stacks, Tag 0G0A], the transport `AlgebraicGeometry.DiagonalResolution.HomTransport` and the
complex `AlgebraicGeometry.DiagonalResolution.HomTransport.complex` it determines all take as an
argument `hG` the perfectness of the second factors `𝒢ᵢ` of the resolution placed in degree
zero — which is what puts them in the source of `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)`. This file
supplies two things those declarations are used with.

* `AlgebraicGeometry.DiagonalResolution.isPerfect_singleFunctor_right` proves `hG`: a second factor
  of a resolution of the diagonal is finite locally free, and a finite locally free module in
  degree zero is perfect. Every later statement about the complex of [Stacks, Tag 0G0A] reads
  `transformedTerm`, `HomTransport` and `HomTransport.complex` at this proof, so none of them
  carries the perfectness of the `𝒢ᵢ` as a hypothesis.
* `AlgebraicGeometry.derivedExternalTensorAt` is the derived external tensor product
  `K ⊠ L = Lp^*K ⊗^𝐋 Lq^*L` with the three models of the derived categories as binders.
  `AlgebraicGeometry.derivedExternalTensor` is stated through `DCAG.Duality.derivedPullback`
  and `DCAG.Duality.derivedTensor`, neither of which takes a `HasDerivedCategory` binder, so it
  is pinned to the locally small model; the version here names instead the ringed-space derived
  pullback of [Stacks, Tag 06YJ] and the ringed-site derived tensor product of
  [Stacks, Tag 06YU], which take theirs as binders, so that it can be read at
  `CategoryTheory.HasDerivedCategory.standard`, where [Stacks, Tag 0FXZ] and the
  Fourier–Mukai vocabulary are stated. At the locally small model the two agree by `rfl`
  (`AlgebraicGeometry.derivedExternalTensorAt_eq`).

## Main definitions

* `AlgebraicGeometry.derivedExternalTensorAt`: `K ⊠ L` at any three models.

## References

* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Cohomology.PerfectComplexes

universe w w₁ w₂ w₃ u

namespace AlgebraicGeometry

/-! ### The three spellings of the category of modules on a scheme -/

/-- `HasDerivedCategory` for `𝒪_W`-modules spelled as sheaves of modules over the structure
sheaf of the underlying ringed space, which is the spelling the derived pullback of
[Stacks, Tag 06YJ] is stated at.  The type is `W.Modules` by `rfl`, but an instance proved at
one spelling is not retrieved at the other. -/
local instance (priority := 10000) hasDerivedCategoryRingedSpace (W : Scheme.{u})
    [i : HasDerivedCategory.{w} W.Modules] :
    HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) := i

/-- `HasDerivedCategory` for `𝒪_W`-modules spelled through
`DCAG.SheafOfModules.Tensor.ringSheaf`, which is the spelling the derived tensor product of
[Stacks, Tag 06YU] is stated at.  Again the type is `W.Modules` by `rfl`. -/
local instance (priority := 10000) hasDerivedCategoryTensorSite (W : Scheme.{u})
    [i : HasDerivedCategory.{w} W.Modules] :
    HasDerivedCategory.{w} (DCAG.DerivedTensor.RingedSite.Modules W.sheaf) := i

/-! ### The derived external tensor product at any model -/

/-- The derived external tensor product `K ⊠ L` of an object of `D(𝒪_X)` and an object of
`D(𝒪_Y)`, for `X` and `Y` schemes over `S`: the derived tensor product on `X ×_S Y` of the
derived pullbacks of `K` and `L` along the two projections, with the three models of the derived
categories as binders.

At the locally small model it is `AlgebraicGeometry.derivedExternalTensor`
(`AlgebraicGeometry.derivedExternalTensorAt_eq`); the binders are what let it be read at
`CategoryTheory.HasDerivedCategory.standard`. -/
@[sga "5 III 6.2", sga "6 III 1.6", sga "6 III 3.5", sga "6 III 4.7"]
def derivedExternalTensorAt {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} Y.Modules]
    [HasDerivedCategory.{w₃} (pullback f g).Modules]
    (K : DerivedCategory X.Modules) (L : DerivedCategory Y.Modules) :
    DerivedCategory (pullback f g).Modules :=
  ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor (pullback f g).sheaf).obj
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        (pullback.fst f g).toLRSHom.toShHom).obj K)).obj
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      (pullback.snd f g).toLRSHom.toShHom).obj L)

end AlgebraicGeometry

end
