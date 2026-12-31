/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.RegularLocus

/-!
# The ring `ℤ[√-3]` is excellent

The order `ℤ[√-3]`, the base ring of the arithmetic conic, is of finite type over `ℤ` and hence
excellent.

## Main results

* `DCAG.Examples.ArithmeticConic.isExcellent_baseRing`: the ring `ℤ[√-3]` is excellent.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Example 8.5.
* [Stacks Project, Tag 07QW](https://stacks.math.columbia.edu/tag/07QW)
-/

public section

universe u

namespace DCAG.Examples.ArithmeticConic

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the base ring. The ring `ℤ[√-3]` is excellent,
being a finitely generated `ℤ`-algebra [Stacks, Tag 07QW].

Source statement: "Let $R=\mathbb{Z}[\sqrt{-3}]$ and $S=\operatorname{Spec}(R)$. Then $R$ is
excellent." -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(excellent)"]
theorem isExcellent_baseRing : IsExcellent BaseRing.{u} := by
  obtain ⟨-, -, hZ, -, hft⟩ := isExcellent_of_standard_classes_and_finiteType.{0, u}
  let φ : Polynomial ℤ →ₐ[ℤ] ℤ√(-3) :=
    { toZsqrtd with
      commutes' := fun r ↦ RingHom.congr_fun
        (Subsingleton.elim (toZsqrtd.comp (algebraMap ℤ (Polynomial ℤ))) (algebraMap ℤ _)) r }
  have : Algebra.FiniteType ℤ (ℤ√(-3)) := .of_surjective φ toZsqrtd_surjective
  have : Algebra.FiniteType ℤ BaseRing.{u} := .equiv this ULift.algEquiv.symm
  exact hft ℤ BaseRing.{u} hZ

end DCAG.Examples.ArithmeticConic
