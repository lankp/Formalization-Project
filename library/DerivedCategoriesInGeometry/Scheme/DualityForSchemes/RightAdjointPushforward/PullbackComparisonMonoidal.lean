/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparisonMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackMonoidal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonStructureSheaf
public import Preliminaries.Categories.Monoidal.PullbackComparisonDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleCoproduct

/-!
# The map `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)` and the monoidal structure of `D_QCoh`

Let `f : X ⟶ Y` be a morphism of schemes.  The monoidal structures of `D_QCoh(𝒪_X)`, `D_QCoh(𝒪_Y)`
and of the functor `Lf^*` give the data from which the projection formula map and the map
`Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)` are formed.  With these data the two maps are those of the theory of
monoidal adjunctions.

## Main definitions

* `DCAG.Duality.pullbackCotensorator`: the map `Lf^*(K₂ ⊗ᴸ K₁) ⟶ Lf^*K₂ ⊗ᴸ Lf^*K₁`.
* `DCAG.Duality.quasiCoherentRightUnitor`: the isomorphism `K ⊗ᴸ 𝒪_Y ≅ K`.

## Main results

* `DCAG.Duality.projectionFormulaMap_pullbackCotensorator`: the projection formula map is that of
  the monoidal functor `Lf^*`.
* `DCAG.Duality.compareWithPullback_pullbackCotensorator`: the map `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)` is that
  of the monoidal functor `Lf^*`.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)

/-- **The map `Lf^*(K₂ ⊗ᴸ K₁) ⟶ Lf^*K₂ ⊗ᴸ Lf^*K₁`** on `D_QCoh`, natural in `(K₁, K₂)`.  See also
[Stacks, Tag 079U]. -/
def pullbackCotensorator :
    quasiCoherentDerivedTensorSwap Y ⋙ quasiCoherentDerivedPullback' f ⟶
      (quasiCoherentDerivedPullback' f).prod (quasiCoherentDerivedPullback' f) ⋙
        quasiCoherentDerivedTensorSwap X :=
  @MonoidalProjectionFormula.oplaxSwap _ _ _ _ (quasiCoherentDerivedMonoidal Y)
    (quasiCoherentDerivedMonoidal X) (quasiCoherentDerivedPullback' f)
    (quasiCoherentDerivedPullbackMonoidal f)

/-- The isomorphism `K ⊗ᴸ 𝒪_Y ≅ K` on `D_QCoh(𝒪_Y)`, natural in `K`.  See also
[Stacks, Tag 0FPT]. -/
def quasiCoherentRightUnitor :
    (quasiCoherentDerivedTensor Y).flip.obj (derivedStructureSheaf Y) ≅ 𝟭 _ :=
  @rightUnitorNatIso _ _ (quasiCoherentDerivedMonoidal Y)

/-- The projection formula map formed with `pullbackCotensorator f` is that of the monoidal functor
`Lf^*` and the adjunction `Lf^* ⊣ Rf_*`. -/
theorem projectionFormulaMap_pullbackCotensorator (E : quasiCoherentDerivedCategory X)
    (K : quasiCoherentDerivedCategory Y) :
    projectionFormulaMap f hpush (pullbackCotensorator f) E K =
      @MonoidalProjectionFormula.projectionFormulaMap _ _ _ _ (quasiCoherentDerivedMonoidal Y)
        (quasiCoherentDerivedMonoidal X) _ (quasiCoherentDerivedPullbackMonoidal f) _
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpush)
        E K :=
  rfl

variable [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
    IsIso (projectionFormulaMap f hpush (pullbackCotensorator f) E K)]
  {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
  (adj : quasiCoherentDerivedPushforward f hpush ⊣ a)

/-- The map `Lf^*K ⊗ᴸ a(𝒪_Y) ⟶ a(K)` formed with `pullbackCotensorator f` and
`quasiCoherentRightUnitor` is that of the monoidal functor `Lf^*` and the adjunctions
`Lf^* ⊣ Rf_* ⊣ a`. -/
theorem compareWithPullback_pullbackCotensorator (K : quasiCoherentDerivedCategory Y) :
    compareWithPullback f hpush (pullbackCotensorator f) adj quasiCoherentRightUnitor K =
      (@MonoidalProjectionFormula.comparisonUnit _ _ _ _ (quasiCoherentDerivedMonoidal Y)
        (quasiCoherentDerivedMonoidal X) _ (quasiCoherentDerivedPullbackMonoidal f) _
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpush)
        _ adj (by assumption)).app K :=
  rfl

end DCAG.Duality
