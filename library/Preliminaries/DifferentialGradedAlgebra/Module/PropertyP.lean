/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/Module.HasFreeSummands.lean,
StacksFrontier/Algebra/DifferentialGraded/Module/PropertyPGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one definition in independent
universes; proofs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.AdmissibleCriterion
public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSumShifts

/-!
# Property (P) for differential graded modules

A differential graded module has property (P) if it has an exhaustive filtration by differential
graded submodules whose inclusions are admissible monomorphisms and whose successive quotients are
direct sums of shifts of the algebra.

## Main definitions

* `DifferentialGradedModule.PropertyPFiltration`: a filtration as in property (P)

## References

* [Stacks Project, Tag 09KK](https://stacks.math.columbia.edu/tag/09KK)
-/

@[expose] public section

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

/-- A filtration as in property (P): an exhaustive filtration `0 = F₋₁ ⊆ F₀ ⊆ F₁ ⊆ ⋯ ⊆ P` by
differential graded submodules whose inclusions are admissible monomorphisms and whose successive
quotients are direct sums of shifts of `A`. The stages are given by injective homomorphisms to `P`,
the quotients by surjective homomorphisms to direct sums of shifts. -/
@[stacks_fixed 09KK "a filtration as in property (P)"]
structure PropertyPFiltration (P : DifferentialGradedModule.{u, v, w} A) where
  /-- The stages of the filtration. -/
  F : ℕ → DifferentialGradedModule.{u, v, w} A
  /-- The inclusions of the stages in `P`. -/
  ι : ∀ i, Hom (F i) P
  /-- The stages are submodules of `P`. -/
  injective : ∀ i, Function.Injective (ι i).toFun
  /-- The inclusion of a stage in the next one. -/
  incl : ∀ i, Hom (F i) (F (i + 1))
  /-- The inclusions are compatible. -/
  incl_comp : ∀ i x, (ι (i + 1)).toFun ((incl i).toFun x) = (ι i).toFun x
  /-- The inclusion of a stage in the next one is an admissible monomorphism. -/
  admissible : ∀ i, IsAdmissibleMono (incl i)
  /-- The filtration is exhaustive. -/
  exhaustive : ∀ x : P.M, ∃ i y, (ι i).toFun y = x
  /-- The index set of the shifts in `F₀`. -/
  bottomIndex : Type w
  /-- The shifts in `F₀`. -/
  bottomShift : bottomIndex → ℤ
  /-- The isomorphism of `F₀` with a direct sum of shifts of `A`. -/
  bottomMap : Hom (F 0) (directSumShifts A bottomShift)
  /-- The homomorphism `bottomMap` is an isomorphism. -/
  bottom_bijective : Function.Bijective bottomMap.toFun
  /-- The index set of the shifts in the quotient `Fᵢ₊₁ / Fᵢ`. -/
  quotientIndex : ℕ → Type w
  /-- The shifts in the quotient `Fᵢ₊₁ / Fᵢ`. -/
  quotientShift : ∀ i, quotientIndex i → ℤ
  /-- The projection of `Fᵢ₊₁` to the quotient `Fᵢ₊₁ / Fᵢ`, a direct sum of shifts of `A`. -/
  quotientMap : ∀ i, Hom (F (i + 1)) (directSumShifts A (quotientShift i))
  /-- The projection is surjective. -/
  quotient_surjective : ∀ i, Function.Surjective (quotientMap i).toFun
  /-- The kernel of the projection is `Fᵢ`. -/
  quotient_ker : ∀ i, LinearMap.ker (quotientMap i).toFun = LinearMap.range (incl i).toFun

/-- The sequence `0 → Fᵢ → Fᵢ₊₁ → Fᵢ₊₁ / Fᵢ → 0` of a filtration as in property (P) is an admissible
short exact sequence. -/
theorem PropertyPFiltration.isAdmissibleShortExact_incl_quotientMap
    {P : DifferentialGradedModule.{u, v, w} A}
    (F : PropertyPFiltration P) (i : ℕ) : IsAdmissibleShortExact (F.incl i) (F.quotientMap i) :=
  isAdmissibleShortExact_of_ker_eq_range _ _ (F.admissible i) (F.quotient_surjective i)
    (F.quotient_ker i)

end DifferentialGradedModule
