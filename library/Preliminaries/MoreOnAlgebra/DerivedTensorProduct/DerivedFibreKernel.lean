/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Preliminaries.MoreOnAlgebra.Tor.DerivedFibre

/-!
# The derived fibre along a ring map to a field with given kernel

For a ring map `φ : R ⟶ L` to a field with kernel the prime ideal `p`, the cohomology of
`K ⊗^L_R L` vanishes in the degrees in which that of the derived fibre `K ⊗^L_R κ(p)` does.

## Main results

In the namespace `CochainComplex.DerivedExtensionScalars`:

* `isZero_homology_totalDerivedExtensionScalars_iff_of_ker_eq`: AxiomMath's
  `isZero_homology_totalDerivedExtensionScalars_iff_residueField` for a prime ideal equal to the
  kernel.

## Tags

derived base change, derived fibre, residue field
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace CochainComplex.DerivedExtensionScalars

/-- **The derived fibre along a map to a field**: for a ring map `φ : R ⟶ L` to a field with kernel
`p`, `Hⁱ(K ⊗^L_R L) = 0` if and only if `Hⁱ(K ⊗^L_R κ(p)) = 0`; AxiomMath's
`isZero_homology_totalDerivedExtensionScalars_iff_residueField`. -/
theorem isZero_homology_totalDerivedExtensionScalars_iff_of_ker_eq {R L : Type u} [CommRing R]
    [CommRing L] (hL : IsField L) (φ : R →+* L) (p : Ideal R) [p.IsPrime] (hp : RingHom.ker φ = p)
    (K : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} L) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} φ).functor.obj K)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} p.ResidueField) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R p.ResidueField)).functor.obj
          K)) := by
  subst hp
  exact isZero_homology_totalDerivedExtensionScalars_iff_residueField hL φ K i

end CochainComplex.DerivedExtensionScalars
