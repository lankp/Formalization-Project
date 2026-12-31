/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.HomologicalAlgebra.TruncGECokernel
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedExtensionScalars

/-!
# Perfect complexes and flat base change of complexes of modules

A criterion for a bounded above complex of finite projective modules to be perfect, by its cokernel
in the lowest degree, and the derived base change along a flat ring map.

## Main results

* `DCAG.Perfect.isPerfect_of_projective_cokernel`: a bounded above complex `F` of finite
  projective modules which is exact in degrees `< n` is perfect if the cokernel of `Fⁿ⁻¹ → Fⁿ` is
  projective.
* `DerivedCategory.nonempty_iso_extendScalars_of_flat`: the derived base change of a complex along a
  flat ring map is the termwise one.

## References

* [Stacks Project, Tag 0653](https://stacks.math.columbia.edu/tag/0653)

## Tags

perfect complex, flat base change
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

namespace DCAG.Perfect

/-- **Perfectness from the bottom cokernel**: let `F` be a complex of finite projective modules in
degrees `≤ b` which is exact in degrees `< n`.  If the cokernel of `Fⁿ⁻¹ → Fⁿ` is projective, then
`F` is perfect. -/
theorem isPerfect_of_projective_cokernel (F : CochainComplex (ModuleCat.{u} R) ℤ) (n b : ℤ)
    (hb : F.IsStrictlyLE b) (hF : ∀ i, Module.Finite R (F.X i) ∧ Module.Projective R (F.X i))
    (hn : F.IsGE n) (hM : Module.Projective R (cokernel (F.d (n - 1) n) : ModuleCat.{u} R)) :
    IsPerfect (DerivedCategory.Q.obj F) := by
  have h (j : ℤ) : Module.Finite R ((F.truncGE n).X j) ∧
      Module.Projective R ((F.truncGE n).X j) := by
    rcases lt_trichotomy j n with hj | rfl | hj
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (CochainComplex.isZero_of_isStrictlyGE (F.truncGE n) n j hj)
      exact ⟨inferInstance, inferInstance⟩
    · let e := (CochainComplex.truncGEXIsoCokernel F j).toLinearEquiv
      have := (hF j).1
      have : Module.Finite R (cokernel (F.d (j - 1) j) : ModuleCat.{u} R) :=
        Module.Finite.of_surjective (cokernel.π (F.d (j - 1) j)).hom
          ((ModuleCat.epi_iff_surjective _).1 inferInstance)
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
    · let e := (CochainComplex.truncGEXIso F n j hj).toLinearEquiv
      have := (hF j).1
      have := (hF j).2
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
  exact ⟨F.truncGE n, n, b, inferInstance, truncGE_isStrictlyLE.{u, u} F n b hb,
    fun j ↦ (h j).1, fun j ↦ (h j).2, ⟨asIso (DerivedCategory.Q.map (F.πTruncGE n))⟩⟩

end DCAG.Perfect

namespace DerivedCategory

variable (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]

/-- The derived base change `F ⊗^L S` of a complex along a flat `R → S` is the termwise one. -/
theorem nonempty_iso_extendScalars_of_flat (F : CochainComplex (ModuleCat.{u} R) ℤ) :
    Nonempty ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor.obj
        (DerivedCategory.Q.obj F) ≅
      DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u, u, u}
        (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℤ)).obj F)) := by
  have hf : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  exact ⟨(RingTheory.TorIndependence.flatDerivedExtensionScalarsIso _ hf).app _ ≪≫
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapDerivedCategoryFactors.app F⟩

end DerivedCategory
