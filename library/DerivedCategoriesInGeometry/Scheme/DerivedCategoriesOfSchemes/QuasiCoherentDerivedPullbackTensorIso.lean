/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedPullbackTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidalUnitors
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparison
public import Preliminaries.Categories.Monoidal.FunctorTensorIso
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackKFlatMonoidal
import all DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackMonoidal

/-!
# Derived pullback and the derived tensor product on `D_QCoh`

For a morphism of schemes `f : X ⟶ Y`, the derived pullback `Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)` is
strong monoidal for the derived tensor products, so `Lf^*(K₂ ⊗ᴸ K₁) ≅ Lf^*K₂ ⊗ᴸ Lf^*K₁`
([Stacks, Tag 079U]).

## Main definitions

* `DCAG.Duality.instMonoidalQuasiCoherentDerivedPullback`: the monoidal structure on `Lf^*`.
* `DCAG.Duality.quasiCoherentDerivedPullbackTensorIso`: the natural isomorphism
  `Lf^*(K₂ ⊗ᴸ K₁) ≅ Lf^*K₂ ⊗ᴸ Lf^*K₁`.

## Main results

* `DCAG.Duality.quasiCoherentDerivedPullbackTensorIso_hom_app`: its components in terms of the oplax
  tensorator of `Lf^*`.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

-- `D(R)` for a sheaf of rings and `D(𝒪_X)` in the locally small models, which are not global
-- instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **`Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)` is a strong monoidal functor** for the derived tensor
products ([Stacks, Tag 079U]). -/
instance instMonoidalQuasiCoherentDerivedPullback : (quasiCoherentDerivedPullback' f).Monoidal :=
  letI := Scheme.Modules.canonicalDerivedMonoidal X
  letI := Scheme.Modules.canonicalDerivedMonoidal Y
  letI : (derivedPullback f).Monoidal :=
    DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f.toLRSHom.toShHom
  ObjectProperty.liftMonoidal _ _ _

/-- **The isomorphism `Lf^*(K₂ ⊗ᴸ K₁) ≅ Lf^*K₂ ⊗ᴸ Lf^*K₁`** on `D_QCoh`, natural in `(K₁, K₂)`
([Stacks, Tag 079U]). -/
def quasiCoherentDerivedPullbackTensorIso :
    quasiCoherentDerivedTensorSwap Y ⋙ quasiCoherentDerivedPullback' f ≅
      (quasiCoherentDerivedPullback' f).prod (quasiCoherentDerivedPullback' f) ⋙
        quasiCoherentDerivedTensorSwap X :=
  Functor.Monoidal.swapTensorIso (quasiCoherentDerivedPullback' f)
    (quasiCoherentDerivedTensorIsoCurriedTensor Y) (quasiCoherentDerivedTensorIsoCurriedTensor X)

/-- The components of `Lf^*(K₂ ⊗ᴸ K₁) ≅ Lf^*K₂ ⊗ᴸ Lf^*K₁` are the oplax tensorator of `Lf^*`,
conjugated by the isomorphisms `quasiCoherentDerivedTensorIsoCurriedTensor` on `Y` and `X`. -/
theorem quasiCoherentDerivedPullbackTensorIso_hom_app (P Q : quasiCoherentDerivedCategory Y) :
    (quasiCoherentDerivedPullbackTensorIso f).hom.app (P, Q) =
      (quasiCoherentDerivedPullback' f).map
          (((quasiCoherentDerivedTensorIsoCurriedTensor Y).hom.app Q).app P) ≫
        Functor.OplaxMonoidal.δ (quasiCoherentDerivedPullback' f) Q P ≫
          ((quasiCoherentDerivedTensorIsoCurriedTensor X).inv.app
            ((quasiCoherentDerivedPullback' f).obj Q)).app
              ((quasiCoherentDerivedPullback' f).obj P) :=
  rfl

end DCAG.Duality

end
