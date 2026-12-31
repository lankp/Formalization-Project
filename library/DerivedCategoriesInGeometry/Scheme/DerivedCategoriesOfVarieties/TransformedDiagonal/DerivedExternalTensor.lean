/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/TransformedDiagonal/Terms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# The derived external tensor product for any models of the derived categories

For schemes `X` and `Y` over `S`, the derived external tensor product `K ⊠ L = Lp^*K ⊗^𝐋 Lq^*L` in
`D(𝒪_{X ×_S Y})`, with the models of the three derived categories as instance arguments.

## Main definitions

* `AlgebraicGeometry.derivedExternalTensorAt`: `K ⊠ L`.

## References

* [Stacks Project, Tag 0FXV](https://stacks.math.columbia.edu/tag/0FXV)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits

universe w w₁ w₂ w₃ u

namespace AlgebraicGeometry

/-! ### Derived categories of modules on the ringed space and on the ringed site of a scheme -/

/-- A derived category of `𝒪_W`-modules, for the modules on the underlying ringed space of `W`. -/
local instance (priority := 10000) hasDerivedCategoryRingedSpace (W : Scheme.{u})
    [i : HasDerivedCategory.{w} W.Modules] :
    HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing W.toRingedSpace)) := i

/-- A derived category of `𝒪_W`-modules, for the modules on the ringed site of `W`. -/
local instance (priority := 10000) hasDerivedCategoryTensorSite (W : Scheme.{u})
    [i : HasDerivedCategory.{w} W.Modules] :
    HasDerivedCategory.{w} (DCAG.DerivedTensor.RingedSite.Modules W.sheaf) := i

/-! ### The derived external tensor product at any model -/

/-- The derived external tensor product `K ⊠ L = Lp^*K ⊗^𝐋 Lq^*L` of an object of `D(𝒪_X)` and an
object of `D(𝒪_Y)`, for schemes `X` and `Y` over `S`. -/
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
