/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/CechComplexAndAmitsur.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Module.Amitsur
public import SchemeTheory.EtaleCohomology.Descent.Module.AmitsurAcyclic

/-!
# Exactness of the Amitsur complex in positive degrees

## Main definitions

* `DCAG.Descent.amitsurCochainComplex`: the complex `A ⊗[R] M → A ⊗[R] A ⊗[R] M → ⋯`.

## Main results

* `DCAG.Descent.exactAt_amitsurCochainComplex_succ`: it is exact in positive degrees if `A` is
  faithfully flat over `R`.

## References

* [Stacks Project, Tag 023F](https://stacks.math.columbia.edu/tag/023F)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe w v v' u u'

namespace DCAG.Descent

variable (R : Type u) (A : Type v) (M : Type w) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- The complex `A ⊗[R] M → A ⊗[R] A ⊗[R] M → ⋯`, with the `(p + 1)`-fold tensor power of `A` in
degree `p`. -/
noncomputable def amitsurCochainComplex : CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  (alternatingCofaceMapComplex (ModuleCat.{max u v w} R)).obj (amitsurAugmentation R A M).right

/-- If `A` is faithfully flat over `R`, then `amitsurCochainComplex R A M` is exact in positive
degrees. -/
theorem exactAt_amitsurCochainComplex_succ [Module.FaithfullyFlat R A] (p : ℕ) :
    (amitsurCochainComplex R A M).ExactAt (p + 1) := by
  have h := (HomologicalComplex.acyclic_iff _).1
    (amitsurExtendedCochainComplex_acyclic_of_faithfullyFlat R A M) (p + 2)
  rw [HomologicalComplex.exactAt_iff' _ (p + 1) (p + 2) (p + 3) (by simp) (by simp)] at h
  rwa [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp)]

end DCAG.Descent
