/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.DualizingComplex
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.FiniteTypeOverFieldDualizing
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Regular
import StacksFrontier.AlgebraicGeometry.Spaces.C1764Prereq.RepresentedRightAdjointHomology

/-!
# Dualizing complexes on algebraic spaces over a field

The structure sheaf of a Gorenstein scheme locally of finite type over a field, for example of the
spectrum of a field `k`, is a dualizing complex on the algebraic space of the scheme.  Hence
`f^!𝒪_{Spec k}` is a dualizing complex on `Y` for every `f : Y ⟶ Spec k` separated of finite type
([GL26b, Lemma 3.3]).

## Main results

* `FourierMukai.Duality.isDualizingComplexOnSpace_structureQcObj_of_isGorenstein`: the
  structure sheaf of a Gorenstein scheme locally of finite type over a field.
* `FourierMukai.Duality.isDualizingComplexOnSpace_structureQcObj_fieldSpace`: the structure
  sheaf of the spectrum of a field.
* `FourierMukai.Duality.isDualizingComplexOnSpace_upperShriek_fieldSpace`: `f^!𝒪_{Spec k}`.

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [Stacks Project, Tag 0BFQ](https://stacks.math.columbia.edu/tag/0BFQ)
* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace fieldSpace
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

namespace FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
  SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]

/-- The structure sheaf of a Gorenstein scheme `U` locally of finite type over a field is a
dualizing complex on the algebraic space `h_U`.  On the scheme this is AxiomMath's
`Stacks.Duality.isDualizingComplex_unit_overField`. -/
theorem isDualizingComplexOnSpace_structureQcObj_of_isGorenstein {U : BigFppfOver B S hS}
    (g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    [AlgebraicGeometry.IsGorenstein ((BigFppfOver.toScheme B S hS).obj U)]
    (hN : HasEtaleLocalProperty B S hS (representedSpace U).1
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :
    IsDualizingComplexOnSpace B S hS (representedSpace U).1 (representedSpace U).2 hN
      (structureQcObj (representedSpace U)) := by
  refine (isDualizingComplexOnSpace_representedSpace_iff hN _).2 (isDualizingOnRepresented_of_iso
    ((ObjectProperty.ι _).mapIso (C1764Prereq.representedDualityStructureSheafIso U)) ?_)
  exact (isDualizingOnRepresented_equivalence_functor_iff U _).2
    (@Stacks.Duality.isDualizingComplex_unit_overField _ _ _ g _ _
      (Scheme.Modules.hasDerivedCategory _))

variable {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- The structure sheaf of the spectrum of a field is a dualizing complex on it. -/
theorem isDualizingComplexOnSpace_structureQcObj_fieldSpace
    (hN : HasEtaleLocalProperty B S hS (AlgebraicSpace.fieldSpace hS hk σ).1
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :
    IsDualizingComplexOnSpace B S hS (AlgebraicSpace.fieldSpace hS hk σ).1
      (AlgebraicSpace.fieldSpace hS hk σ).2 hN
      (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ)) := by
  let g : (BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ) ⟶ Spec (.of k) :=
    𝟙 (Spec (.of k))
  have : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
  have : AlgebraicGeometry.IsGorenstein
      ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    isGorenstein_of_isRegular (Spec (.of k)) fun _ ↦
      ⟨⟨⊤, isAffineOpen_top _⟩, trivial, IsRegularRing.of_ringEquiv
        (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm⟩
  exact isDualizingComplexOnSpace_structureQcObj_of_isGorenstein g hN

/-- For `f : Y ⟶ Spec k` separated of finite type, `f^!𝒪_{Spec k}` is a dualizing complex on `Y`
([GL26b, Lemma 3.3]). -/
theorem isDualizingComplexOnSpace_upperShriek_fieldSpace {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y : AlgebraicSpaces B S hS} {f : Y ⟶ AlgebraicSpace.fieldSpace hS hk σ}
    (hYN : Space.IsNoetherian B S hS hZ Y.1)
    (hN : Space.IsNoetherian B S hS hZ (AlgebraicSpace.fieldSpace hS hk σ).1)
    (hsep : Space.IsSeparated B S hS f.hom) (hft : Space.IsFiniteType B S hS f.hom)
    (c : Compactification f) :
    IsDualizingComplexOnSpace B S hS Y.1 Y.2 hYN.2.2
      ((upperShriek c hN.1 hN.2.1).obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))) :=
  isDualizingComplexOnSpace_upperShriek_obj hYN hN hsep hft c _
    (isDualizingComplexOnSpace_structureQcObj_fieldSpace hN.2.2)

end FourierMukai.Duality
