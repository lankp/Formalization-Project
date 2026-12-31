/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/Dualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.MvPolynomialBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs

/-!
# The algebraic upper shriek preserves dualizing complexes

For a homomorphism `f : R → A` of finite type of Noetherian rings, the upper shriek functor of a
polynomial presentation of `f` takes dualizing complexes of `R` to dualizing complexes of `A`
([Stacks, Tag 0BZL]).

## Main results

* `Dualizing.PolynomialPresentation.upperShriekFunctor_isDualizingComplex`: the statement.

## References

* [Stacks Project, Tag 0BZL](https://stacks.math.columbia.edu/tag/0BZL)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

namespace PolynomialPresentation

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

/-- The derived base change of a presentation is extension of scalars to `R[x_1, …, x_n]`. -/
private theorem derivedExtension_eq (p : PolynomialPresentation f) :
    p.derivedExtension.{u, u} = mvPolynomialExtension R p.variableCount :=
  rfl

/-- **The upper shriek functor of a polynomial presentation of a homomorphism of Noetherian rings
takes dualizing complexes to dualizing complexes.** -/
@[stacks 0BZL]
theorem upperShriekFunctor_isDualizingComplex [IsNoetherianRing R] [IsNoetherianRing A]
    (p : PolynomialPresentation f) (K : DerivedCategory (ModuleCat.{u} R))
    (hK : IsDualizingComplex K) :
    IsDualizingComplex (p.upperShriekFunctor.{u, u}.obj K) := by
  have hP : IsNoetherianRing p.Poly := inferInstance
  have hbase : IsDualizingComplex (p.derivedExtension.{u, u}.obj K) := by
    rw [p.derivedExtension_eq]
    exact mvPolynomialBaseChange_isDualizingComplex p.variableCount K hK
  rw [p.upperShriekFunctor_obj K]
  exact isDualizingComplex_shift _
    (isDualizingComplex_derivedHom_of_finite p.toRingHom p.finite_toRingHom _ hbase)
    (p.variableCount : ℤ)

end PolynomialPresentation

end Dualizing

end
