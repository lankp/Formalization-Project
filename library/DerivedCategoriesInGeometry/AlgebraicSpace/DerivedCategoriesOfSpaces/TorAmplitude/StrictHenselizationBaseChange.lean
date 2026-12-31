/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/StrictHenselizationBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.TorAmplitudeHenselization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChange

/-!
# Tor amplitude over a local ring and over its strict henselization

## Main results

* `hasTorAmplitudeCanonical_restrictScalars_iff_extendScalars_of_henselizationTower`: let `A` be a
  local ring with strict henselization `R'`, `A ⟶ B` a ring map, `B ⟶ B'` faithfully flat and `R' ⟶
  B'` compatible with these. A complex `P` of `B`-modules has Tor amplitude in `[a, b]` over `A` if
  and only if `P ⊗ B'` has Tor amplitude in `[a, b]` over `R'`.

## References

* [Stacks Project, Tag 0DK7](https://stacks.math.columbia.edu/tag/0DK7)
* [Stacks Project, Tag 0DJF](https://stacks.math.columbia.edu/tag/0DJF)
* [Stacks Project, Tag 0DK0](https://stacks.math.columbia.edu/tag/0DK0)
-/

@[expose] public section

open CategoryTheory IsLocalRing DCAG.TorAmplitude

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.TorAmplitude

variable {A B B' R' : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [CommRing B']
  [CommRing R'] {κ : Type v} [Field κ] [Algebra (ResidueField A) κ]
  [IsSepClosure (ResidueField A) κ]

/-- Let `A` be a local ring with strict henselization `R'`, `A ⟶ B` a ring map, `B ⟶ B'` faithfully
flat and `R' ⟶ B'` compatible with these. A complex `P` of `B`-modules has Tor amplitude in `[a, b]`
over `A` if and only if `P ⊗ B'` has Tor amplitude in `[a, b]` over `R'`. -/
theorem hasTorAmplitudeCanonical_restrictScalars_iff_extendScalars_of_henselizationTower
    (H : HenselizationTower A κ) (e : H.strictHenselization ≃+* R')
    (α : A →+* B) (β : B →+* B') (hβ : β.FaithfullyFlat) (γ : R' →+* B')
    (hcomm : γ.comp (e.toRingHom.comp (algebraMap A H.strictHenselization)) = β.comp α)
    (P : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ) :
    HasTorAmplitudeCanonical A (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars α).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) a b ↔
      HasTorAmplitudeCanonical R' (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars γ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars β).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)))
        a b := by
  let : Algebra A B := α.toAlgebra
  let : Algebra B B' := β.toAlgebra
  let : Algebra A B' := (β.comp α).toAlgebra
  have : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.FaithfullyFlat B B' := hβ
  have h1 := FaithfullyFlat.hasTorAmplitudeIn_iff_extendScalars A B B' P a b
  open AlgebraicGeometry.AffineRelativeTorAmplitude in
  rw [← hasTorAmplitudeCanonical_Q_obj_iff,
    ← hasTorAmplitudeCanonical_Q_obj_iff] at h1
  refine h1.trans ?_
  let N := ((ModuleCat.restrictScalars γ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((ModuleCat.extendScalars β).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
  let Msh := ((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj N
  change HasTorAmplitudeCanonical A (DerivedCategory.Q.obj
      (((ModuleCat.restrictScalars (β.comp α)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.extendScalars β).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))) a b ↔ _
  rw [← hcomm]
  change HasTorAmplitudeCanonical A (DerivedCategory.Q.obj
      (((ModuleCat.restrictScalars (algebraMap A H.strictHenselization)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Msh)) a b ↔ _
  have h2 := (torAmplitude_tfae_henselization.{u, u, u, v, u, u, u, u}
    (R := A) (Rh := H.henselization) (Rsh := H.strictHenselization) (K := κ) Msh a b).out 1 3
  rw [hasTorAmplitudeCanonical_iff_lift, h2, ← hasTorAmplitudeCanonical_iff_lift]
  open AlgebraicGeometry.AffineRelativeTorAmplitude in
  exact hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff e N a b

end DCAG.TorAmplitude

end
