/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjCoherentCohomologyFinite/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.CohomologyOfSchemes.ProjModelStructureMap.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison

/-!
# The structure morphism of Proj is proper
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

namespace DCAG.ProjCoherentCohomologyFinite

open DCAG.AlgebraicGeometry.ProjPolyChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

/-- The structure morphism `Proj R[T₀, …, Tₙ] ⟶ Spec R` is proper. -/
theorem isProper_projToSpecCoeff (n : ℕ) : IsProper (projToSpecCoeff R n) := by
  have hhom : CommRingCat.ofHom ((GradedRing.projZeroRingHom'
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).comp
      (algebraMap R (MvPolynomial (Fin (n + 1)) R)))
      = DCAG.ProjectiveCohomology.polyDegreeZeroHom R n := by
    refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
    change ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.C r)) 0 : MvPolynomial (Fin (n + 1)) R) = MvPolynomial.C r
    exact DirectSum.decompose_of_mem_same _
      ((MvPolynomial.mem_homogeneousSubmodule 0 _).2 (MvPolynomial.isHomogeneous_C _ r))
  have h : projToSpecCoeff R n = DCAG.ProjectiveCohomology.projModelToSpec R n :=
    congrArg (fun φ => Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫ Spec.map φ) hhom
  rw [h]
  infer_instance

end DCAG.ProjCoherentCohomologyFinite

end
