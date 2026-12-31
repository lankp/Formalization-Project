/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/PerfectSheafHomQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHom.PerfectSource
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology

/-!
# The derived internal Hom from a perfect object on an affine scheme

## Main results

* `DCAG.DerivedQCoh.OpenLift.isQuasicoherent_homology_derivedSheafHom_of_isPerfect`: on an affine
  scheme `R𝓗om(E, E')` has quasi-coherent cohomology if `E` is perfect and `E'` has quasi-coherent
  cohomology.

## References

* [Stacks, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks, Tag 08EB](https://stacks.math.columbia.edu/tag/08EB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.DerivedQCoh.OpenLift

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (R : CommRingCat.{u})

/-- Let `X = Spec R`, `E` a perfect object of `D(𝒪_X)` and `E'` an object with quasi-coherent
cohomology. Then `R𝓗om(E, E')` has quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_derivedSheafHom_of_isPerfect
    (E E' : DerivedCategory ((Spec R).Modules))
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec R).toRingedSpace) E)
    (hE' : ∀ n : ℤ, SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E'))
    (n : ℤ) :
    SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj (op E)).obj E')) := by
  have hEqc : ∀ n : ℤ, SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E) :=
    AlgebraicGeometry.isQuasicoherentDerived_of_isPseudoCoherent (Spec R) E
      (DCAG.Cohomology.TorAmplitude.isPseudoCoherent_of_isPerfect E hE)
  obtain ⟨K, ⟨eK⟩⟩ := AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory R E hEqc
  obtain ⟨L, ⟨eL⟩⟩ := AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory R E' hE'
  have hK : DCAG.Perfect.IsPerfect K :=
    (AlgebraicGeometry.isPerfect_tilde_iff K).mp
      (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := (Spec R).toRingedSpace)
        eK.symm hE)
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso
      ((((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).mapIso eK.op).app E' ≪≫
        ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
            (op ((tilde.functor R).mapDerivedCategory.obj K))).mapIso eL.symm) ≪≫
        AlgebraicGeometry.affinePerfectDerivedSheafHomIso R K L hK)).symm
    (AlgebraicGeometry.isQuasicoherent_homology_mapDerivedCategory_obj R _ n)

end DCAG.DerivedQCoh.OpenLift
