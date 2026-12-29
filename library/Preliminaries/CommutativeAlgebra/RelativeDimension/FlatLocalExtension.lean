/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RelativeDimension/FlatLocalExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeNeTop
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Preliminaries.CommutativeAlgebra.RelativeDimension.QuasiFiniteAffineSpace
public import Preliminaries.CommutativeAlgebra.RelativeDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.LocalDimension
public import Mathlib.RingTheory.Valuation.LocalSubring
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Equality of dimensions for a flat local extension of domains

For an injective, flat, essentially finite type local homomorphism of local domains, the
dimension of the closed fibre plus the transcendence degree of the residue-field extension
equals the transcendence degree of the extension of domains.

## Implementation notes

The closed fibre is the quotient of `B` by the extension of the maximal ideal of `A`.
Transcendence degree over domains is written `Algebra.trdeg A B`; this agrees with the
transcendence degree of the corresponding fraction fields. Cardinal-valued transcendence
degrees are sent to `WithBot ℕ∞` by `Cardinal.toENat`.

## References

* [Stacks Project, Tag 053T](https://stacks.math.columbia.edu/tag/053T)
-/

@[expose] public section

namespace IsLocalRing

universe u

open scoped TensorProduct

/-! ### Bridges from the Stacks presentation to the algebra APIs -/

theorem relativeDimensionAt_eq_localKrullDim_of_field
    (k : Type*) {S : Type*} [Field k] [CommRing S] [Algebra k S]
    (q : Ideal S) [q.IsPrime] :
    Algebra.relativeDimensionAt k q =
      TopologicalSpace.localKrullDim (PrimeSpectrum S) ⟨q, ‹_›⟩ := by
  have hset : PrimeSpectrum.comap (algebraMap k S) ⁻¹'
      {PrimeSpectrum.comap (algebraMap k S) (⟨q, ‹_›⟩ : PrimeSpectrum S)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ Subsingleton.elim _ _
  rw [Algebra.relativeDimensionAt, ← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
  exact topologicalKrullDimAt_eq_of_homeomorph
    ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ (PrimeSpectrum S))) _

end IsLocalRing
