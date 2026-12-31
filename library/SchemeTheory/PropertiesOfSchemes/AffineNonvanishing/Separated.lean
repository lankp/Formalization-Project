/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineNonvanishing/Separated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace

/-!
# The spectrum of the fraction field of a domain

For a domain `A` with fraction field `K`, the morphism `Spec K ⟶ Spec A` is dominant and injective
on global functions. These are used for the separatedness of a scheme with an ample invertible
module ([Stacks, Tag 01PY]).

## Main results

* `AlgebraicGeometry.Scheme.Modules.fraction_appTop_injective`: injectivity on global functions.
* `AlgebraicGeometry.Scheme.Modules.specMap_fraction_isDominant`: dominance.

## References

* [EGA II, Proposition 4.5.6]
* [Stacks Project, Tag 01PY](https://stacks.math.columbia.edu/tag/01PY)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk ringGerm grpStalk grpGerm)

universe u

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.SheafOfModules

/-- For a ring `A` whose total ring of fractions is a field `K`, the map on global functions of
`Spec K ⟶ Spec A` is injective. -/
theorem fraction_appTop_injective (A K : Type u)
    [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] :
    Function.Injective (Spec.map (CommRingCat.ofHom (algebraMap A K))).appTop := by
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom).injective
  apply FaithfulSMul.algebraMap_injective A K
  have H := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A K))
  exact (congrArg (fun e ↦ e a) H).symm.trans
    ((congrArg (Scheme.ΓSpecIso (.of K)).hom hab).trans (congrArg (fun e ↦ e b) H))

/-- For a ring `A` whose total ring of fractions is a field `K`, the morphism `Spec K ⟶ Spec A` is
dominant. -/
theorem specMap_fraction_isDominant (A K : Type u)
    [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (algebraMap A K))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  exact ((RingHom.injective_iff_ker_eq_bot _).mp
    (FaithfulSMul.algebraMap_injective A K)).trans_le bot_le

end AlgebraicGeometry.Scheme.Modules
