/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import SchemeTheory.Divisors.Reflexive.DoubleDual

import SchemeTheory.Divisors.Reflexive.SerreCondition

/-!
# The dualizing module of a normal scheme is reflexive

Let `Z` be a normal integral scheme that is proper over a field.  The dualizing module `ω_Z`
satisfies `(S₂)` and is supported everywhere, so it is reflexive.

## Main results

* `DCAG.Duality.isReflexive_relativeDualizingModule`: `ω_Z` is reflexive.

## References

* [GW23] U. Görtz, T. Wedhorn, *Algebraic Geometry II: Cohomology of Schemes*, Propositions 25.106
  and 25.138.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0FVV.

## Tags

dualizing module, reflexive module
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveModules

-- The files of AxiomMath on the twisted inverse image use this locally small derived category.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace DCAG.Duality

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsProper f]

/-- The dualizing module of an irreducible scheme that is proper over a field is supported
everywhere ([Stacks, Tag 0FVV]). -/
theorem supp_relativeDualizingModule_eq_univ [IrreducibleSpace Z] :
    _root_.SheafOfModules.supp (relativeDualizingModule f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) = Set.univ := by
  rw [(relativeDualizingModule_of_isProper f).2.2]
  refine Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem ⟨?_, ?_⟩)
  · rw [irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  · exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Z).isHomeomorph

/-- **[GW23, Proposition 25.138].**  The dualizing module of a normal integral scheme that is proper
over a field is reflexive. -/
theorem isReflexive_relativeDualizingModule [IsIntegral Z] [IsNormal Z] :
    IsReflexive (relativeDualizingModule f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨hcoh, hS2, -⟩ := relativeDualizingModule_of_isProper f
  exact isReflexive_of_sheafHasPropertySk_two _ hS2 (supp_relativeDualizingModule_eq_univ f)

end DCAG.Duality
