/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionCriteria/ComplementTildeStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.LocalCohomology.LocalCohomology.PushforwardCoherence.TildeStalkPrime
public import SchemeTheory.PropertiesOfSchemes.RestrictStalkDepth

/-!
# The stalk of the sheaf associated to a module as a module over the local ring

## Main definitions

* `DCAG.Algebraization.tildeStalkAddEquiv`: the stalk of `M̃` at a prime `𝔭` is `M_𝔭`.

## References

* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Algebraization

/-- Let `σ : B ≅ C` be an isomorphism of `A`-algebras, with `C` a localization of `A`, and `e : M ≅
P` an additive bijection of a `B`-module with a `C`-module. If `e` is linear over `A`, then it is
semilinear over `σ`. -/
theorem smul_eq_of_isLocalization {A : Type u} [CommRing A] {q : Submonoid A}
    {B : Type*} [CommRing B] {C : Type*} [CommRing C] [Algebra A C] [IsLocalization q C]
    {M : Type*} [AddCommGroup M] [Module B M] {P : Type*} [AddCommGroup P] [Module C P]
    (gB : A →+* B) (σ : B ≃+* C) (hσ : ∀ a : A, σ (gB a) = algebraMap A C a)
    (e : M ≃+ P) (he : ∀ (a : A) (m : M), e (gB a • m) = algebraMap A C a • e m)
    (b : B) (m : M) : e (b • m) = σ b • e m := by
  obtain ⟨r, s, hrs⟩ := IsLocalization.exists_mk'_eq q (σ b)
  have hsb : gB (s : A) * b = gB r := by
    refine σ.injective ?_
    rw [map_mul, hσ, hσ, ← hrs]
    exact IsLocalization.mk'_spec' C r s
  have hL : algebraMap A C (s : A) • e (b • m) = algebraMap A C r • e m := by
    rw [← he (s : A) (b • m), ← mul_smul, hsb]
    exact he r m
  have hR : algebraMap A C (s : A) • (σ b • e m) = algebraMap A C r • e m := by
    rw [smul_smul, ← hσ (s : A), ← map_mul, hsb, hσ]
  exact (IsLocalization.map_units C s).smul_left_cancel.mp (hL.trans hR.symm)

/-- The stalk of `M̃` at a prime `𝔭` is a module over the local ring of `Spec R` at `𝔭`. -/
@[instance_reducible]
def tildeStalkModule {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (x : PrimeSpectrum R) :
    Module ↑((Spec R).presheaf.stalk x) ↑((AlgebraicGeometry.tilde M).presheaf.stalk x) :=
  Scheme.Modules.instModuleStalk (AlgebraicGeometry.tilde M) x

attribute [local instance] tildeStalkModule

section Tilde

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (x : PrimeSpectrum R)

/-- The stalk of `M̃` at a prime `𝔭` is `M_𝔭`, as an abelian group. -/
def tildeStalkAddEquiv :
    ↑((AlgebraicGeometry.tilde M).presheaf.stalk x) ≃+
      LocalizedModule x.asIdeal.primeCompl (M : Type u) :=
  (AlgebraicGeometry.tildeStalkLinearEquiv M x).symm.toAddEquiv

/-- The isomorphism of the local ring of `Spec R` at `𝔭` with `R_𝔭` is one of `R`-algebras. -/
theorem specStalkIso_toStalk (a : ↑R) :
    (Spec.stalkIso R x).commRingCatIsoToRingEquiv ((StructureSheaf.toStalk R x).hom a) =
      algebraMap ↑R (Localization.AtPrime x.asIdeal) a := by
  have h : CommRingCat.ofHom (algebraMap ↑R (Localization.AtPrime x.asIdeal)) ≫
      (Spec.stalkIso R x).inv = StructureSheaf.toStalk R x := by
    rw [Spec.algebraMap_stalkIso_inv, Scheme.ΓSpecIso_inv]
    exact StructureSheaf.algebraMap_germ ⊤ x trivial
  have h2 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a
  exact (congrArg (fun t ↦ (Spec.stalkIso R x).commRingCatIsoToRingEquiv t) h2.symm).trans
    ((Spec.stalkIso R x).commRingCatIsoToRingEquiv.apply_symm_apply _)

/-- `tildeStalkAddEquiv` is semilinear over the isomorphism of the local ring with `R_𝔭`. -/
theorem tildeStalkAddEquiv_smul (b : ↑((Spec R).presheaf.stalk x))
    (m : ↑((AlgebraicGeometry.tilde M).presheaf.stalk x)) :
    tildeStalkAddEquiv M x (b • m) =
      (Spec.stalkIso R x).commRingCatIsoToRingEquiv b • tildeStalkAddEquiv M x m := by
  refine smul_eq_of_isLocalization (q := x.asIdeal.primeCompl)
    (show ↑R →+* ↑((Spec R).presheaf.stalk x) from (StructureSheaf.toStalk R x).hom) _
    (specStalkIso_toStalk x) (tildeStalkAddEquiv M x) (fun a m ↦ ?_) b m
  have h1 : (show ↑R →+* ↑((Spec R).presheaf.stalk x) from
      (StructureSheaf.toStalk R x).hom) a • m = a • m := rfl
  have h2 : tildeStalkAddEquiv M x (a • m) = a • tildeStalkAddEquiv M x m :=
    (AlgebraicGeometry.tildeStalkLinearEquiv M x).symm.map_smul a m
  rw [h1, h2, IsScalarTower.algebraMap_smul]

end Tilde

end DCAG.Algebraization
