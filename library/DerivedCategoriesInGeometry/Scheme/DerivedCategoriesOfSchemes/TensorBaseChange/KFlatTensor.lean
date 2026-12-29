/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/TensorBaseChange/KFlatTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.ModulesStalkTensor
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TotalTensorComplexAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorOnModels
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackFromTheStalkCriterion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.StalkLocalization

/-!
# Stacks 0DJA (1) on K-flat representatives

For a cartesian square of schemes, K-flat complexes `P`, `N` of `𝒪_X`-modules and a map of
complexes `a : g'^*N ⟶ W` such that the map of Stacks 0DJ7 at `L(g')^*N ⟶ W` is invertible at
every point and in every degree, the map of Stacks 0DJ7 at the base-change comparison
`L(g')^*(P ⊗^L N) ⟶ L(g')^*P ⊗^L W` is invertible at every point and in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped TensorProduct ChangeOfRings
open RingTheory.TorIndependence

universe u

namespace AlgebraicGeometry

open DCAG.ModuleSkyscraper DCAG.Cohomology.DerivedPullbackTensor

attribute [local instance] HasDerivedCategory.standard

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- If two maps `φ₁ = φ₂ : L(g')^*K ⟶ K'` are equal and the base-change cohomology map of `φ₂`
at `x'` in degree `n` is an isomorphism, then so is that of `φ₁`. -/
theorem isIso_baseChangeCohomologyMap_of_eq (w : g' ≫ f = f' ≫ g)
    (K : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (φ₁ φ₂ : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      g'.toLRSHom.toShHom).obj K ⟶ K') (e : φ₁ = φ₂) (x' : X') (n : ℤ)
    (h : IsIso (baseChangeCohomologyMap f g f' g' w K K' φ₂ x' n)) :
    IsIso (baseChangeCohomologyMap f g f' g' w K K' φ₁ x' n) := by
  subst e; exact h

end AlgebraicGeometry
