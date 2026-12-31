/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FieldPointGaloisDescent
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldExtension.Defs
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.EtaleSplitQuasiFiniteReduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic

/-!
# Spectra of fields and of finite field extensions as algebraic spaces

For a field `k` and a finite extension `L` of `k`, the algebraic spaces `Spec k`, `Spec L` and the
morphism `Spec L ⟶ Spec k` are studied: excellence and, for a separable extension, étaleness.

## Main results

* `DCAG.AlgebraicSpace.isQuasiExcellentSpace_fieldSpace`: the spectrum of a field is
  quasi-excellent.
* `DCAG.AlgebraicSpace.isEtale_extensionHom`: `Spec L ⟶ Spec k` is étale for `L/k`
  separable.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 07QW.

## Tags

field, finite separable extension, étale morphism, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace


variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The spectrum of a field is quasi-excellent (Stacks, Tag 07QW). -/
theorem isQuasiExcellentSpace_fieldSpace : IsQuasiExcellentSpace (fieldSpace hS hk σ) := by
  have h : IsQuasiExcellentScheme (Spec (.of k)) := fun x ↦ by
    refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, ?_⟩
    let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    let _ : Algebra k Γ(Spec (.of k), ⊤) := e.symm.toRingHom.toAlgebra
    have : Algebra.FiniteType k Γ(Spec (.of k), ⊤) :=
      .of_surjective (Algebra.ofId k Γ(Spec (.of k), ⊤)) e.symm.surjective
    exact isQuasiExcellent_and_isExcellent_of_essFiniteType.1
      (isExcellent_of_standard_classes_and_finiteType.{u, u}.1 k).1
  exact (isQuasiExcellentSpace_yonedaSpace_iff _).2 h

variable (L : Type u) [Field L] [Algebra k L] [Module.Finite k L]

/-- For a finite separable extension `L` of `k` the morphism `Spec L ⟶ Spec k` is étale. -/
theorem isEtale_extensionHom [Algebra.IsSeparable k L] :
    IsEtale B S hS (extensionHom (hS := hS) hk σ L).hom :=
  (isEtale_iff_presheaf_of_yoneda B S hS _).2
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ (extensionObjectHom hk σ L)).2
      (etale_specMap_algebraMap k L))

end DCAG.AlgebraicSpace
