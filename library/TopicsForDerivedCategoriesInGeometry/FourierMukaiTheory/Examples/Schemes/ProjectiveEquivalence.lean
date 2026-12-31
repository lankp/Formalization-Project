/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
import Preliminaries.Topology.Specialization.Lifting
import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
import Preliminaries.MoreOnAlgebra.FiniteTorDimension
import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.ProjectiveSchemes

/-!
# Example: the identity of a projective scheme

For a projective scheme `Y` over a field `k`, the identity of `D^b_coh(Y)` is an exact `k`-linear
equivalence, and the projective spaces over `k` are projective schemes. So the hypotheses of
`DCAG.CompleteIntersection.areFourierMukaiPartners_of_isEquivalence` and of
`DCAG.Invariance.topologicalKrullDim_eq_of_isProjective` are satisfiable.
-/

open CategoryTheory AlgebraicGeometry DCAG.CompleteIntersection

universe u

attribute [local instance 100000] HasDerivedCategory.standard

variable (k : Type u) [Field k]

/-- A projective scheme over a field is a Fourier–Mukai partner of itself, by the identity of
`D^b_coh(Y)`. -/
example {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (hf : IsProjective f) :
    AreFourierMukaiPartners f f :=
  areFourierMukaiPartners_of_isEquivalence k f f hf hf (𝟭 _)
    (letI := modulesLinearOverField k f; { map_smul := fun _ _ ↦ rfl })

/-- Projective space over a field `k` is projective over `k`. -/
example (n : ℕ) : IsProjective (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)) :=
  IsProjectiveMorphism.isProjective ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩
