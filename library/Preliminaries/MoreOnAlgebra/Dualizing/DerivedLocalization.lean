/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Derived extension of scalars to a localization

Let `T` be a multiplicative subset of a commutative ring `R`. Extension of scalars along `R → T⁻¹R`
is the localization of modules, which is exact. So its left derived functor is the functor induced
by the localization on derived categories.

## Main definitions

* `Dualizing.extendScalarsTensorIso`: the isomorphism of the extension of scalars of `M` with
  `S ⊗[R] M`.
* `Dualizing.extendScalarsIsoLocalizedModuleFunctor`: the isomorphism of the extension of scalars
  along `R → T⁻¹R` with the localization.
* `Dualizing.localizationDerivedNatIso`, `Dualizing.localizationDerivedIso`: the isomorphism of the
  derived functors, and its value on an object.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace Dualizing

universe u v wR wA

/-- The extension of scalars of `M` along `algebraMap R S` is `S ⊗[R] M`. -/
def extendScalarsTensorIso {R : Type u} [CommRing R] (S : Type u) [CommRing S]
    [Algebra R S] (M : ModuleCat.{max u v} R) :
    (ModuleCat.extendScalars.{u, u, max u v} (algebraMap R S)).obj M ≅
      ModuleCat.of S (S ⊗[R] M) := by
  haveI : SMulCommClass R S ((ModuleCat.restrictScalars (algebraMap R S)).obj
      (ModuleCat.of S S)) :=
    ⟨fun r s t ↦ mul_left_comm (algebraMap R S r) s (t : S)⟩
  let e : ((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)) ≃ₗ[R] S :=
    { AddEquiv.refl S with
      map_smul' := fun r (s : S) ↦ (Algebra.smul_def r s).symm }
  let E := TensorProduct.congr e (LinearEquiv.refl R M)
  refine LinearEquiv.toModuleIso { E.toAddEquiv with map_smul' := ?_ }
  intro s x
  change E (s • x) = s • E x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [smul_add, hx, hy]
  | tmul a m =>
    change S at a
    change E ((s * a) ⊗ₜ[R, algebraMap R S] m) = s • E (a ⊗ₜ[R, algebraMap R S] m)
    exact (TensorProduct.smul_tmul' s a m).symm

/-- The isomorphism `Dualizing.extendScalarsTensorIso` takes `s ⊗ₜ m` to `s ⊗ₜ m`. -/
theorem extendScalarsTensorIso_hom_tmul {R : Type u} [CommRing R] (S : Type u)
    [CommRing S] [Algebra R S] (M : ModuleCat.{max u v} R) (s : S) (m : M) :
    (extendScalarsTensorIso.{u, v} S M).hom (s ⊗ₜ[R, algebraMap R S] m) = s ⊗ₜ[R] m :=
  TensorProduct.congr_tmul _ _ _ _

/-- The extension of scalars along `R → T⁻¹R` is the localization of modules at `T`. -/
def extendScalarsIsoLocalizedModuleFunctor {R : Type u} [CommRing R] (T : Submonoid R) :
    ModuleCat.extendScalars.{u, u, max u v} (algebraMap R (Localization T)) ≅
      ModuleCat.localizedModuleFunctor.{max u v} T := by
  let S := Localization T
  let E (M : ModuleCat.{max u v} R) :=
    (IsLocalizedModule.isBaseChange T S (M.localizedModuleMkLinearMap T)).equiv
  refine NatIso.ofComponents
    (fun M ↦ extendScalarsTensorIso.{u, v} S M ≪≫ (E M).toModuleIso) ?_
  intro M N f
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change E N ((extendScalarsTensorIso.{u, v} S N).hom
      ((1 : S) ⊗ₜ[R, algebraMap R S] (f.hom m))) =
    ((ModuleCat.localizedModuleFunctor T).map f).hom
      (E M ((extendScalarsTensorIso.{u, v} S M).hom ((1 : S) ⊗ₜ[R, algebraMap R S] m)))
  rw [extendScalarsTensorIso_hom_tmul, extendScalarsTensorIso_hom_tmul]
  simp only [E, IsBaseChange.equiv_tmul, one_smul]
  exact (IsLocalizedModule.map_apply T (M.localizedModuleMkLinearMap T)
    (N.localizedModuleMkLinearMap T) f.hom m).symm

/-- A left derived functor of the extension of scalars along `R → T⁻¹R` is isomorphic to the functor
that the localization at `T` induces on derived categories. -/
def localizationDerivedNatIso {R : Type u} [CommRing R] (T : Submonoid R)
    [HasDerivedCategory.{wR} (ModuleCat.{max u v} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max u v} (Localization T))]
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, v, u, wR, wA}
      (algebraMap R (Localization T))) :
    D.functor ≅ (ModuleCat.localizedModuleFunctor.{max u v} T).mapDerivedCategory := by
  let f := algebraMap R (Localization T)
  let F := ModuleCat.extendScalars.{u, u, max u v} f
  let G := ModuleCat.localizedModuleFunctor.{max u v} T
  let W := HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)
  letI : F.Additive := (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive
  letI : PreservesFiniteLimits F :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat' f
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Localization T) T))
  letI : PreservesColimitsOfSize.{0, 0} F :=
    (ModuleCat.extendRestrictScalarsAdj f).leftAdjoint_preservesColimits
  letI : PreservesFiniteColimits F := PreservesColimitsOfSize.preservesFiniteColimits F
  letI : F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactors.hom W :=
    Functor.isLeftDerivedFunctor_of_inverts W F.mapDerivedCategory F.mapDerivedCategoryFactors
  let comparison : DerivedCategory.Q ⋙ D.functor ⟶
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q := D.comparison
  have : D.functor.IsLeftDerivedFunctor comparison W := D.isLeftDerived
  let eFD : F.mapDerivedCategory ≅ D.functor :=
    Functor.leftDerivedUnique (LF := F.mapDerivedCategory) (LF' := D.functor)
      (α := F.mapDerivedCategoryFactors.hom) (α'₂ := comparison) (W := W)
  exact eFD.symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso F G
      (extendScalarsIsoLocalizedModuleFunctor.{u, v} T)

/-- The value of `Dualizing.localizationDerivedNatIso` on an object of the derived category. -/
def localizationDerivedIso {R : Type u} [CommRing R] (T : Submonoid R)
    [HasDerivedCategory.{wR} (ModuleCat.{max u v} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max u v} (Localization T))]
    (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, v, u, wR, wA}
      (algebraMap R (Localization T)))
    (K : DerivedCategory (ModuleCat.{max u v} R)) :
    D.functor.obj K ≅
      (ModuleCat.localizedModuleFunctor.{max u v} T).mapDerivedCategory.obj K :=
  (localizationDerivedNatIso.{u, v} T D).app K

end Dualizing
