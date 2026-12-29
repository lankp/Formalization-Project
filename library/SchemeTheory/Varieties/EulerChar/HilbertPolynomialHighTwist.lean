/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/HilbertPolynomialHighTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import Mathlib.Algebra.BigOperators.Finprod
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.Varieties.EulerChar.ProperVanishing

/-!
# The Hilbert polynomial of a high twist is the dimension of its global sections

For a coherent sheaf `ℱ` on projective space over a field, the Hilbert polynomial evaluated at
a sufficiently large integer `d` is `dim_k H⁰(ℙⁿ, ℱ(d))`: all the higher cohomology of `ℱ(d)`
vanishes once `d` is large, so the alternating sum defining the Hilbert polynomial collapses to
its degree-zero term. This is [Stacks, Tag 08AE]. Here projective space is the model
`AlgebraicGeometry.projectiveSpaceOverRing`, and the vanishing of [Stacks, Tag 01YS] is a
hypothesis.

## Main results

* `AlgebraicGeometry.finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero`: an
  alternating sum of dimensions of cohomology collapses to its degree-zero term when all the
  positive-degree cohomology vanishes.

## References

* [Stacks Project, Tag 08AE](https://stacks.math.columbia.edu/tag/08AE)
* [Stacks Project, Tag 08AD](https://stacks.math.columbia.edu/tag/08AD)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- **An alternating sum of dimensions of cohomology collapses to its degree-zero term** when
all the positive-degree cohomology vanishes. -/
public theorem finsum_alternating_finrank_cohomologyOverField_eq_finrank_zero (k : Type u)
    [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (F : X.Modules)
    (hvan : ∀ i : ℕ, 0 < i → IsZero (cohomologyOverField k f F i)) :
    (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.finrank k (cohomologyOverField k f F i) : ℤ)) =
      (Module.finrank k (cohomologyOverField k f F 0) : ℤ) := by
  classical
  have hs : Function.support
      (fun i : ℕ => (-1 : ℤ) ^ i * (Module.finrank k (cohomologyOverField k f F i) : ℤ)) ⊆
      ({0} : Finset ℕ) := by
    intro i hi
    by_contra hi0
    have := ModuleCat.subsingleton_of_isZero (hvan i (Nat.pos_of_ne_zero (by simpa using hi0)))
    simp [Function.mem_support, Module.finrank_zero_of_subsingleton] at hi
  rw [finsum_eq_sum_of_support_subset _ hs]
  simp

end AlgebraicGeometry

end
