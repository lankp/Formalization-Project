/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalCohomology/CanonicalSectionsMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionTFAE.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import Preliminaries.SheavesOfModules.FiniteType
public import Mathlib.Topology.Sheaves.Flasque
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
import Preliminaries.SheavesOfModules.SectionsColimit.Basic
import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk

/-!
# The complement of the support of an ideal sheaf

## Main definitions

* `DCAG.LocalCohomology.idealComplement`: the open complement of the support of a quasi-coherent
  ideal sheaf.

## References

* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.LocalCohomology

open DCAG.Ample (unitModule)

noncomputable section

/-- The open complement of the support of a quasi-coherent ideal sheaf. -/
def idealComplement {X : Scheme.{u}} (I : X.IdealSheafData) : X.Opens :=
  ⟨(I.support : Set X)ᶜ, I.support.2.isOpen_compl⟩

end

end DCAG.LocalCohomology
