/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/QuasiIsoOfAcyclicKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# Quasi-isomorphisms, kernels and mapping cones

## Main results

* `DCAG.Homology.kernelSequence_shortExact`: the kernel sequence of an epimorphism is short exact.
* `CochainComplex.quasiIso_iff_acyclic_mappingCone`: a morphism of complexes is a quasi-isomorphism
  if and only if its mapping cone is acyclic.
-/

@[expose] public section

namespace DCAG.Homology

open CategoryTheory CategoryTheory.Limits

/-- The kernel sequence `0 ⟶ ker φ ⟶ K ⟶ L ⟶ 0` of an epimorphism is short exact. -/
theorem kernelSequence_shortExact {A : Type*} [Category* A] [Abelian A]
    {K L : A} (φ : K ⟶ L) [Epi φ] :
    (ShortComplex.kernelSequence φ).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact φ)
    inferInstance (inferInstanceAs (Epi φ))

end DCAG.Homology

namespace CochainComplex

open CategoryTheory

/-- A morphism of complexes is a quasi-isomorphism if and only if its mapping cone is acyclic. -/
theorem quasiIso_iff_acyclic_mappingCone {A : Type*} [Category* A] [Abelian A]
    {K L : CochainComplex A ℤ} (f : K ⟶ L) : QuasiIso f ↔ (mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
    ← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  exact ObjectProperty.trW_iff_of_distinguished _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)

end CochainComplex

end
