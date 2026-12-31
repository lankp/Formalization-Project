/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/AmpleFormalSystemAmbient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.Algebraization
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# The projective space over an affine scheme

## References

* [Stacks Project, Tag 089A](https://stacks.math.columbia.edu/tag/089A)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AmpleFormalSystemAmbient

variable (A : Type u) [CommRing A] (N : ℕ)

/-- The projective space of dimension `N` over `Spec A`. -/
abbrev ambient : Scheme.{u} := projectiveSpaceOver N (Spec (.of A))

/-- The structure morphism of the projective space over `Spec A`. -/
abbrev ambientHom : ambient A N ⟶ Spec (.of A) := ambient A N ↘ Spec (.of A)

/-- The projective space over `Spec A` is proper. -/
instance isProper_ambientHom : IsProper (ambientHom A N) :=
  isProper_projectiveSpaceOver N _

end DCAG.AmpleFormalSystemAmbient
