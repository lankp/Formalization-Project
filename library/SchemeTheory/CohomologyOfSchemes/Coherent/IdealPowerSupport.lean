/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/IdealPowerSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.ComparisonInjectivity
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CommutativeAlgebra.Support.Finite
import all SchemeTheory.MorphismsOfSchemes.FlatMorphisms.GenericFlatness
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Points of an affine open and primes of its ring of functions

## Main results

* `DCAG.IdealPowerSupport.exists_primeIdealOf`: every prime of the ring of functions on an affine
  open is the prime of a point of that open.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.Algebraization DCAG.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.IdealPowerSupport

variable {X : Scheme.{u}}

/-- Every prime of the ring of functions on an affine open is the prime of a point of that
open. -/
public lemma exists_primeIdealOf (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U.1)) :
    ∃ (x : X) (hx : x ∈ U.1), U.2.primeIdealOf ⟨x, hx⟩ = p := by
  have hz : ∃ z : ↥U.1, U.2.primeIdealOf z = p :=
    ⟨U.2.isoSpec.inv p, AssociatedPointsMono.primeIdealOf_isoSpec_inv U.2 p⟩
  obtain ⟨z, hz⟩ := hz
  exact ⟨z.1, z.2, hz⟩

end DCAG.IdealPowerSupport
