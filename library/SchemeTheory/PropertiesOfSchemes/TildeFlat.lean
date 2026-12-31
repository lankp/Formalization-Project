/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/TildeFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Flat.Localization
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Flatness of a module and of its associated sheaf

## Main results

* `AlgebraicGeometry.isFlat_tilde_iff_flat`: the sheaf `M^~` on `Spec R` is flat if and only if the
  module `M` is flat.

## References

* [Stacks Project, Tag 05P0](https://stacks.math.columbia.edu/tag/05P0)
-/

public section

open AlgebraicGeometry CategoryTheory TopCat TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Flatness of the localization of `M` at a prime `p` does not depend on the models of the
localizations of `M` and of `R`. -/
private lemma flat_iff_flat_localizedModule_atPrime {R M N : Type*} [CommRing R] (A : Type*)
    [CommRing A] [Algebra R A] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : M →ₗ[R] N) [IsLocalizedModule p.primeCompl f] :
    Module.Flat A N ↔ Module.Flat (Localization.AtPrime p) (LocalizedModule.AtPrime p M) :=
  calc
    Module.Flat A N ↔ Module.Flat R N := Module.flat_iff_of_isLocalization A p.primeCompl N
    _ ↔ Module.Flat R (LocalizedModule p.primeCompl M) :=
      (Module.Flat.equiv_iff (IsLocalizedModule.iso p.primeCompl f)).symm
    _ ↔ Module.Flat (Localization.AtPrime p) (LocalizedModule.AtPrime p M) :=
      (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl
        (LocalizedModule.AtPrime p M)).symm

/-- The stalk of `M^~` at a point of `Spec R` is flat over the stalk of the structure sheaf if and
only if the localization of `M` at the prime is flat over that of `R`. -/
private lemma flat_tildeStalk_iff_flat_localized {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (x : Spec.topObj R) :
    letI : x.asIdeal.IsPrime := (x : PrimeSpectrum (↑R)).isPrime
    letI : Module (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := Spec.topObj R)
      (Spec.structureSheaf (↑R)).obj x) ((tilde M).presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (id (tilde M).val : PresheafOfModules.{u}
          ((Spec.structureSheaf (↑R)).obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})) x
    Module.Flat (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := Spec.topObj R)
      (Spec.structureSheaf (↑R)).obj x) ((tilde M).presheaf.stalk x) ↔
      Module.Flat (Localization.AtPrime x.asIdeal)
        (LocalizedModule.AtPrime x.asIdeal (↑M)) := by
  let : x.asIdeal.IsPrime := (x : PrimeSpectrum (↑R)).isPrime
  let A := TopCat.Presheaf.stalk (C := CommRingCat.{u}) (X := Spec.topObj R)
    (Spec.structureSheaf (↑R)).obj x
  let N := (tilde M).presheaf.stalk x
  let : Algebra (↑R) (↑A) := StructureSheaf.stalkAlgebra (↑R) x
  let : Module A N :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (id (tilde M).val : PresheafOfModules.{u}
        ((Spec.structureSheaf (↑R)).obj ⋙ forget₂ CommRingCat.{u} RingCat.{u})) x
  let : Module (↑R) (↑N) :=
    AlgebraicGeometry.tilde.instModuleCarrierCarrierStalkAbPresheaf M x
  let : IsLocalizedModule x.asIdeal.primeCompl (AlgebraicGeometry.tilde.toStalk M x).hom :=
    tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk
      M x
  let : IsScalarTower (↑R) (↑A) (↑N) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let : IsLocalization.AtPrime A x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (↑R) x
  exact flat_iff_flat_localizedModule_atPrime A x.asIdeal
    (AlgebraicGeometry.tilde.toStalk M x).hom

/-- The sheaf associated with an `R`-module on `Spec R` is flat if and only if the module is
flat. -/
@[stacks 05P0, ega "III 1.4.15.5" "case A = B, φ = id", ega "IV 2.1.2" "A = B, φ = id"]
theorem isFlat_tilde_iff_flat {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    AlgebraicGeometry.SheafOfModules.IsFlat (tilde M) ↔ Module.Flat R M := by
  have hiff := AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat
    (X := Spec.topObj R) (Spec.structureSheaf (↑R)) (tilde M)
  exact ⟨fun h ↦ (flat_iff_forall_flat_atPrime (M := (↑M))).2 fun P hP ↦
      (flat_tildeStalk_iff_flat_localized M ⟨P, hP⟩).mp (hiff.mp h ⟨P, hP⟩),
    fun h ↦ hiff.mpr fun x ↦ (flat_tildeStalk_iff_flat_localized M x).mpr
      ((flat_iff_forall_flat_atPrime (M := (↑M))).1 h x.asIdeal
        (x : PrimeSpectrum (↑R)).isPrime)⟩

end AlgebraicGeometry
