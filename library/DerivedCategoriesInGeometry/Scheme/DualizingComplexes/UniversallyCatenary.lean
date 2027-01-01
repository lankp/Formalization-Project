/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UniversallyCatenary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionSpecialization
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.EssentiallyFiniteType
public import SchemeTheory.PropertiesOfSchemes.SchemeTypesAndCatenary.Catenary

/-!
# Rings with a dualizing complex are universally catenary

A Noetherian ring with a dualizing complex is universally catenary.

## Main results

* `Dualizing.isUniversallyCatenary_of_isDualizingComplex`: a Noetherian ring with a dualizing
  complex is universally catenary ([Stacks, Tag 0A80]).

## References

* [Stacks Project, Tag 0A80](https://stacks.math.columbia.edu/tag/0A80)
* [Stacks Project, Tag 0A7K](https://stacks.math.columbia.edu/tag/0A7K)
* [Stacks Project, Tag 0A7Z](https://stacks.math.columbia.edu/tag/0A7Z)
* [Stacks Project, Tag 02IA](https://stacks.math.columbia.edu/tag/02IA)
-/

@[expose] public section

open CategoryTheory IrreducibleClosedsCodim TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A ring with catenary prime spectrum is catenary. -/
private theorem ringCatenary_of_catenarySpace {R : Type*} [CommRing R]
    (hR : IrreducibleClosedsCodim.IsCatenarySpace (PrimeSpectrum R)) :
    Ring.IsCatenary R :=
  AlgebraicGeometry.ringIsCatenary_of_catenaryOrder
    ((Catenary.isCatenaryRing_iff_isCatenarySpace_primeSpectrum R).mpr
      (AlgebraicGeometry.catenaryOrder_of_catenarySpace hR))

/-- A dimension function on the prime spectrum makes the ring catenary. -/
private theorem ringCatenary_of_dimensionFunction {R : Type*} [CommRing R]
    (δ : TopologicalSpace.DimensionFunction (PrimeSpectrum R)) : Ring.IsCatenary R :=
  ringCatenary_of_catenarySpace (isCatenarySpace_and_topCodim_eq_of_isDimensionFunction
    (PrimeSpectrum R) (isSoberSpace_iff_t0Space_and_quasiSober.mpr ⟨inferInstance, inferInstance⟩) δ
    ⟨δ.strictAnti_specializes, δ.step_immediate⟩).1

/-- An algebra of finite type is essentially of finite type. -/
theorem isEssentiallyOfFiniteType_of_finiteType {A C : Type u} [CommRing A] [CommRing C]
    [Algebra A C] (hC : Algebra.FiniteType A C) :
    IsEssentiallyOfFiniteType A C (algebraMap A C) := by
  have hft : (algebraMap A C).FiniteType := RingHom.finiteType_algebraMap.mpr hC
  let := (algebraMap A C).toAlgebra
  exact ⟨C, inferInstance, inferInstance, hft, IsUnit.submonoid C, inferInstance,
    inferInstance, inferInstance⟩

/-- **Stacks Project, Tag 0A80.** A Noetherian ring admitting a dualizing complex is universally
catenary: every algebra of finite type over it is catenary. -/
@[stacks 0A80 "universally catenary"]
theorem isUniversallyCatenary_of_isDualizingComplex {A : Type u} [CommRing A] [IsNoetherianRing A]
    {K : DerivedCategory (ModuleCat.{u} A)} (hK : IsDualizingComplex K) :
    Ring.IsUniversallyCatenary A := by
  intro C _ _ hC
  obtain ⟨hC', L, hL⟩ :=
    exists_isDualizingComplex_of_isEssentiallyOfFiniteType
      (isEssentiallyOfFiniteType_of_finiteType hC) K hK
  let _ : IsNoetherianRing C := hC'
  exact ringCatenary_of_dimensionFunction (dualizingDimensionFunction.{u, u} L hL)

end Dualizing
