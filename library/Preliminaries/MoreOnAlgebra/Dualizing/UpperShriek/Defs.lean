/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat

/-!
# The algebraic upper shriek functor

Let `f : R → A` be a homomorphism of finite type of commutative rings, and let `P → A` be a
surjection from a polynomial algebra `P` over `R` in `n` variables. The algebraic upper shriek
functor `D(R) ⥤ D(A)` is $f^!(K) = R\mathrm{Hom}_P(A, K ⊗^L_R P)[n]$.

## Main definitions

* `Dualizing.PolynomialPresentation`: a surjection from a polynomial algebra.
* `Dualizing.PolynomialPresentation.derivedExtension`: the functor $- ⊗^L_R P$.
* `Dualizing.PolynomialPresentation.upperShriekFunctor`: the algebraic upper shriek functor.

## Main results

* `Dualizing.nonempty_polynomialPresentation`: a homomorphism of finite type has a presentation.

## Implementation notes

The functor is defined for each presentation. Up to isomorphism it does not depend on it (Tag 0BZJ).

## References

* [Stacks Project, Tag 0BZI](https://stacks.math.columbia.edu/tag/0BZI)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {R A : Type u} [CommRing R] [CommRing A]

/-- A presentation of `f : R →+* A`: a surjection to `A` from a polynomial algebra over `R` in
finitely many variables that extends `f`. -/
structure PolynomialPresentation (f : R →+* A) where
  /-- The number of variables. -/
  variableCount : ℕ
  /-- The homomorphism from the polynomial algebra to `A`. -/
  toRingHom : MvPolynomial (Fin variableCount) R →+* A
  /-- The surjection extends `f`. -/
  commutes : toRingHom.comp MvPolynomial.C = f
  /-- The homomorphism to `A` is surjective. -/
  surjective : Function.Surjective toRingHom

namespace PolynomialPresentation

variable {f : R →+* A}

/-- The polynomial algebra of a presentation. It is an abbreviation, since the instances of
`MvPolynomial` are used. -/
abbrev Poly (p : PolynomialPresentation f) : Type u := MvPolynomial (Fin p.variableCount) R

/-- The polynomial algebra of a presentation is flat over `R`. -/
theorem flat_C (p : PolynomialPresentation f) :
    (MvPolynomial.C : R →+* p.Poly).Flat :=
  RingHom.flat_algebraMap_iff.mpr inferInstance

/-- The surjection of a presentation of an `R`-algebra, as a homomorphism of `R`-algebras. -/
def toAlgHom [Algebra R A] (p : PolynomialPresentation (algebraMap R A)) : p.Poly →ₐ[R] A :=
  AlgHom.mk p.toRingHom fun r ↦ congrArg (· r) p.commutes

/-- The surjection of a presentation is finite. -/
theorem finite_toRingHom (p : PolynomialPresentation f) : p.toRingHom.Finite :=
  RingHom.Finite.of_surjective p.toRingHom p.surjective

/-- A homomorphism with a presentation is of finite type. -/
theorem finiteType (p : PolynomialPresentation f) : f.FiniteType := by
  let : Algebra R A := f.toAlgebra
  change Algebra.FiniteType R A
  exact Algebra.FiniteType.of_surjective p.toAlgHom p.surjective

/-- The functor $- ⊗^L_R P$ for the polynomial algebra `P` of a presentation. Since `P` is flat over
`R`, it is the tensor product of complexes. -/
noncomputable def derivedExtension (p : PolynomialPresentation f) :
    DerivedCategory (ModuleCat.{max v u} R) ⥤ DerivedCategory (ModuleCat.{max v u} p.Poly) :=
  letI : Limits.PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, max v u} (MvPolynomial.C : R →+* p.Poly)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, v} _ p.flat_C
  (ModuleCat.extendScalars.{u, u, max v u} (MvPolynomial.C : R →+* p.Poly)).mapDerivedCategory

/-- The algebraic upper shriek functor $K ↦ R\mathrm{Hom}_P(A, K ⊗^L_R P)[n]$ of a presentation with
polynomial algebra `P` in `n` variables. -/
noncomputable def upperShriekFunctor (p : PolynomialPresentation f) :
    DerivedCategory (ModuleCat.{max v u} R) ⥤ DerivedCategory (ModuleCat.{max v u} A) :=
  p.derivedExtension.{u, v} ⋙ derivedHom.{u, v, u} p.toRingHom ⋙
    shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) (p.variableCount : ℤ)

/-- The value of the algebraic upper shriek functor on `K` is $R\mathrm{Hom}_P(A, K ⊗^L_R P)[n]$. -/
theorem upperShriekFunctor_obj (p : PolynomialPresentation f)
    (K : DerivedCategory (ModuleCat.{max v u} R)) :
    p.upperShriekFunctor.{u, v}.obj K =
      ((derivedHom.{u, v, u} p.toRingHom).obj (p.derivedExtension.{u, v}.obj K))⟦
        (p.variableCount : ℤ)⟧ :=
  rfl

end PolynomialPresentation

/-- A homomorphism of finite type has a presentation. -/
theorem nonempty_polynomialPresentation (f : R →+* A) (hf : f.FiniteType) :
    Nonempty (PolynomialPresentation f) := by
  let : Algebra R A := f.toAlgebra
  have : Algebra.FiniteType R A := hf
  obtain ⟨n, g, hg⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp inferInstance
  exact ⟨n, g.toRingHom, by ext r; exact g.commutes r, hg⟩

end Dualizing
