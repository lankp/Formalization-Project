/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/HilbertPolynomialHighTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import SchemeTheory.Varieties.EulerChar.ProperVanishing

/-!
# The alternating sum of dimensions of cohomology of an acyclic sheaf

If the cohomology of a module on a scheme over a field vanishes in all positive degrees, then the
alternating sum of the dimensions of its cohomology is the dimension of its degree-zero cohomology.

## Main results

* `AlgebraicGeometry.finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero`: the
  alternating sum of the dimensions of the cohomology of such a module.

## References

* [Stacks Project, Tag 08AE](https://stacks.math.columbia.edu/tag/08AE)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- If the cohomology of a module `ℱ` on a scheme over a field vanishes in all positive degrees,
then the alternating sum of the dimensions of the cohomology of `ℱ` is the dimension of
`H⁰(X, ℱ)`. -/
theorem finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero (k : Type u)
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (F : X.Modules)
    (hvan : ∀ i : ℕ, 0 < i → IsZero (cohomologyOverField k f F i)) :
    (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank k (cohomologyOverField k f F i) : ℤ)) =
      (Module.finrank k (cohomologyOverField k f F 0) : ℤ) := by
  rw [finsum_eq_single _ 0 fun i hi ↦ ?_]
  · simp
  · have := ModuleCat.subsingleton_of_isZero (hvan i (Nat.pos_of_ne_zero hi))
    simp [Module.finrank_zero_of_subsingleton]

end AlgebraicGeometry

end
