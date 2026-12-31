/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison

/-!
# The structure morphism of the homogeneous spectrum of a polynomial ring

## Main definitions

* `DCAG.ProjectiveCohomology.projModelToSpec`: the structure morphism `Proj R[T₀, …, Tₙ] ⟶ Spec R`.
* `DCAG.ProjectiveCohomology.polyDegreeZeroHom`: the homomorphism from `R` to the part of degree
  zero of `R[T₀, …, Tₙ]`.

## Main results

* `DCAG.ProjectiveCohomology.isProper_projModelToSpec`: the structure morphism is proper.

## References

* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.CechSheaf

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace DCAG.ProjectiveCohomology

/-! ### The structure morphism of `Proj R[T₀, …, Tₙ]` -/

variable (R : Type u) [CommRing R]

/-- The homomorphism from `R` to the part of degree zero of `R[T₀, …, Tₙ]`. -/
def polyDegreeZeroHom (n : ℕ) :
    CommRingCat.of R ⟶ CommRingCat.of (polyGrading R n 0) :=
  CommRingCat.ofHom (DCAG.ProjectiveChart.degreeZeroEquiv R n).symm.toRingHom

/-- The homomorphism from `R` to the part of degree zero of `R[T₀, …, Tₙ]` is an isomorphism. -/
instance isIso_polyDegreeZeroHom (n : ℕ) : IsIso (polyDegreeZeroHom R n) :=
  ((DCAG.ProjectiveChart.degreeZeroEquiv R n).symm.toCommRingCatIso).isIso_hom

/-- The structure morphism `Proj R[T₀, …, Tₙ] ⟶ Spec R`. -/
def projModelToSpec (n : ℕ) :
    AlgebraicGeometry.Proj (polyGrading R n) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (polyGrading R n) ≫ Spec.map (polyDegreeZeroHom R n)

/-- The structure morphism of `Proj R[T₀, …, Tₙ]` is the morphism to the spectrum of the part of
degree zero followed by the isomorphism of this spectrum with `Spec R`. -/
theorem projModelToSpec_eq (n : ℕ) :
    projModelToSpec R n =
      Proj.toSpecZero (polyGrading R n) ≫ Spec.map (polyDegreeZeroHom R n) := rfl

/-- The structure morphism of `Proj R[T₀, …, Tₙ]` is proper. -/
instance isProper_projModelToSpec (n : ℕ) : IsProper (projModelToSpec R n) := by
  rw [projModelToSpec_eq, MorphismProperty.cancel_right_of_respectsIso (P := @IsProper)]
  infer_instance

end DCAG.ProjectiveCohomology

namespace AlgebraicGeometry

/-- The projective space over the integers is proper over the terminal scheme. -/
instance isProper_terminal_from_projectiveSpaceAtUniverse (n : ℕ) :
    IsProper (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  AlgebraicGeometry.ProjectiveSpace.isProper_terminal_from.{u} n

end AlgebraicGeometry

end
