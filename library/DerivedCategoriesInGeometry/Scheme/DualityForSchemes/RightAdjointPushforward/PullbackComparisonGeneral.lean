/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparisonGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonStructureSheaf
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorCounitDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyLifting
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext

/-!
# The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` as a natural transformation

Let `f : X ⟶ Y` be a morphism of schemes and `a` a right adjoint of
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.  For fixed `L`, the maps `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` form a
natural transformation of functors of `K`.

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedTensorRight`: the functor `K ↦ K ⊗ᴸ L` on `D_QCoh(𝒪_Z)`.
* `DCAG.Duality.quasiCoherentDerivedPullbackTensorRight`: the functor `K ↦ Lf^*K ⊗ᴸ M`.
* `DCAG.Duality.compareWithPullbackTensorNatTrans`: the natural transformation.

## References

* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (α : quasiCoherentDerivedTensorSwap Y ⋙ quasiCoherentDerivedPullback' f ⟶
      (quasiCoherentDerivedPullback' f).prod (quasiCoherentDerivedPullback' f) ⋙
        quasiCoherentDerivedTensorSwap X)

/-- The functor `K ↦ K ⊗ᴸ L` on `D_QCoh(𝒪_Z)`. -/
abbrev quasiCoherentDerivedTensorRight (Z : Scheme.{u}) (L : quasiCoherentDerivedCategory Z) :
    quasiCoherentDerivedCategory Z ⥤ quasiCoherentDerivedCategory Z :=
  (quasiCoherentDerivedTensor Z).flip.obj L

/-- The functor `K ↦ Lf^*K ⊗ᴸ M` from `D_QCoh(𝒪_Y)` to `D_QCoh(𝒪_X)`. -/
abbrev quasiCoherentDerivedPullbackTensorRight (M : quasiCoherentDerivedCategory X) :
    quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X :=
  quasiCoherentDerivedPullback' f ⋙ quasiCoherentDerivedTensorRight X M

section Comparison

variable [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
    IsIso (projectionFormulaMap f hpush α E K)]
  {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
  (adj : quasiCoherentDerivedPushforward f hpush ⊣ a)

/-- The maps `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)`, for fixed `L`, as a natural transformation of functors of
`K`.  See also [Stacks, Tag 0A9S]. -/
def compareWithPullbackTensorNatTrans (L : quasiCoherentDerivedCategory Y) :
    quasiCoherentDerivedPullbackTensorRight f (a.obj L) ⟶
      quasiCoherentDerivedTensorRight Y L ⋙ a where
  app K := compareWithPullbackTensor f hpush α adj K L
  naturality _ _ h := compareWithPullbackTensor_naturality_left f hpush α adj h L

/-- The component of `compareWithPullbackTensorNatTrans` at `K` is `compareWithPullbackTensor`. -/
@[simp]
theorem compareWithPullbackTensorNatTrans_app (K L : quasiCoherentDerivedCategory Y) :
    (compareWithPullbackTensorNatTrans f hpush α adj L).app K =
      compareWithPullbackTensor f hpush α adj K L :=
  rfl

end Comparison

end DCAG.Duality

end
