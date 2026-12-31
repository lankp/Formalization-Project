/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.GlobalDimension
public import Preliminaries.DerivedCategories.Resolution.ProjectiveDimensionTruncation
public import Preliminaries.MoreOnAlgebra.Perfect.Module

/-!
# A Noetherian local ring with perfect residue field is regular

Let `R` be a Noetherian local ring whose residue field is a perfect `R`-module, that is, perfect as
an object of `D(R)`.  Then `R` is a regular local ring.

## Main results

* `IsRegularLocalRing.of_isPerfectModule_residueField`: the statement above.
* `IsRegularLocalRing.of_surjective_of_isPerfect`: the same for a surjection of `R` onto a field.

## References

* [Stacks Project, Tag 066Q](https://stacks.math.columbia.edu/tag/066Q)
* [Stacks Project, Tag 00OC](https://stacks.math.columbia.edu/tag/00OC)
-/

public section

open CategoryTheory IsLocalRing

universe u

attribute [local instance] HasDerivedCategory.standard

/-- A Noetherian local ring `R` whose residue field is a perfect `R`-module is regular.  A perfect
module has a finite resolution by finite projective modules ([Stacks, Tag 066Q]; AxiomMath's
`DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution`), hence finite
projective dimension, and `R` is regular if its residue field has finite projective dimension
([Stacks, Tag 00OC]; AxiomMath's `isRegularLocalRing_tfae`). -/
theorem IsRegularLocalRing.of_isPerfectModule_residueField {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R]
    (h : DCAG.Perfect.IsPerfectModule (R := R) (ResidueField R)) :
    IsRegularLocalRing R := by
  obtain ⟨d, F, hF, hd⟩ :=
    (DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution _).1 h
  have : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) d :=
    F.hasProjectiveDimensionLE (fun i ↦ (hF i).2) hd
  exact (isRegularLocalRing_tfae.out 1 3).1 ((projectiveDimension_ne_top_iff _).2 ⟨d, this⟩)

/-- Let `f : R ⟶ k` be a surjection from a Noetherian local ring onto a field.  If `k` is perfect as
an `R`-module, then `R` is regular: `k` is the residue field of `R`. -/
theorem IsRegularLocalRing.of_surjective_of_isPerfect {R k : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing k] (hk : IsField k) (f : R →+* k) (hf : Function.Surjective f)
    (h : DCAG.Perfect.IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      ((ModuleCat.restrictScalars.{u, u, u} f).obj (ModuleCat.of k k)))) :
    IsRegularLocalRing R := by
  let _ := f.toAlgebra
  have hker : RingHom.ker f = maximalIdeal R :=
    eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _
      ((RingHom.quotientKerEquivOfSurjective hf).toMulEquiv.isField hk))
  let e : ResidueField R ≃ₗ[R] k :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((Algebra.linearMap R k).quotKerEquivOfSurjective hf)
  obtain ⟨P, a, b, ha, hb, hfin, hproj, ⟨i⟩⟩ := h
  exact .of_isPerfectModule_residueField ⟨P, a, b, ha, hb, hfin, hproj,
    ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso e.toModuleIso ≪≫ i⟩⟩
