/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormsTrace/MonogenicExample.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.FormsTrace.MonogenicFrame
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import SchemeTheory.DiscriminantsAndDifferents.DualizingComposition.Factorizations
public import SchemeTheory.Divisors.FlatBaseChange
public import SchemeTheory.Divisors.Independence
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.MoreOnFlatness.Flattening.LocalizedModuleComp
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import SchemeTheory.MorphismsOfSchemes.SyntomicBaseChange.Basic

/-!
# Algebras with a power basis are syntomic

## Main results

* `AlgebraicGeometry.syntomic_specMap_of_powerBasis`: `Spec B → Spec A` is syntomic for an algebra
  with a power basis.

## References

* [Stacks Project, Tag 0FLD](https://stacks.math.columbia.edu/tag/0FLD)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Polynomial KaehlerDifferential DCAG.FormsTrace

universe u

namespace AlgebraicGeometry

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- `Spec B → Spec A` is syntomic for an algebra with a power basis. -/
theorem syntomic_specMap_of_powerBasis (pb : PowerBasis A B) :
    Syntomic (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Syntomic), CommRingCat.hom_ofHom, RingHom.syntomic_iff,
    show (algebraMap A B).toAlgebra = ‹Algebra A B› from Algebra.algebra_ext _ _ fun _ ↦ rfl]
  exact syntomic_of_powerBasis pb

end AlgebraicGeometry
