/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology of derived extension of scalars along a flat map

For a flat homomorphism `f : R →+* A` of commutative rings, `Hⁱ(K ⊗ᴸ_R A) ≅ Hⁱ(K) ⊗_R A`, natural
in `K` in `D(R)`.  For a localization of `R` this is the localization of `Hⁱ(K)`.

## Main definitions

* `CochainComplex.DerivedTensor.derivedExtensionScalarsHomologyIso`: the isomorphism.
* `CochainComplex.DerivedTensor.localizedModuleFunctor`: localization of `R`-modules.
* `CochainComplex.DerivedTensor.extensionScalarsLocalizedModuleNatIso`: extension of scalars to a
  localization is localization of modules.
* `CochainComplex.DerivedTensor.derivedExtensionScalarsLocalizationHomologyIso`: the isomorphism
  for a localization.

## References

* [Stacks Project, Tag 0H84](https://stacks.math.columbia.edu/tag/0H84)
* [Stacks Project, Tag 0H85](https://stacks.math.columbia.edu/tag/0H85)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe uR uA v

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]

/-- Extension of scalars of modules in a universe that contains both rings.  An abbreviation, so
that the results on `ModuleCat.extendScalars` apply. -/
abbrev extensionScalars (f : R →+* A) :
    ModuleCat.{max uR uA v} R ⥤ ModuleCat.{max uR uA v} A :=
  ModuleCat.extendScalars f

instance (f : R →+* A) : (extensionScalars.{uR, uA, v} f).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{max uR v, uR, uA} f).isLeftAdjoint

/-- Extension of scalars along a flat ring homomorphism preserves homology. -/
lemma extensionScalars_preservesHomology (f : R →+* A) (hf : f.Flat) :
    (extensionScalars.{uR, uA, v} f).PreservesHomology :=
  have := ModuleCat.extendScalars_preservesFiniteLimits_of_flat.{uR, uA, max uR uA v} f hf
  have := ModuleCat.extendScalars_preservesFiniteColimits.{uR, uA, max uR uA v} f
  Functor.preservesHomologyOfExact _

/-- For `f : R →+* A` flat, `Hⁱ(K ⊗ᴸ_R A) ≅ Hⁱ(K) ⊗_R A`, natural in `K` in `D(R)`. -/
def derivedExtensionScalarsHomologyIso (f : R →+* A) (hf : f.Flat) (i : ℤ) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uR, uA, v} f).functor ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{max uR uA v} A) i ≅
      DerivedCategory.homologyFunctor (ModuleCat.{max uR uA v} R) i ⋙
        ModuleCat.extendScalars f := by
  let F := extensionScalars.{uR, uA, v} f
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uR, uA, v} f
  let W := HomologicalComplex.quasiIso (ModuleCat.{max uR uA v} R) (ComplexShape.up ℤ)
  haveI : PreservesFiniteLimits F := ModuleCat.extendScalars_preservesFiniteLimits_of_flat f hf
  haveI : IsIso D.comparison := Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor
    D.comparison (W := W) fun X Y g (_ : QuasiIso g) ↦
      inferInstanceAs (IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex _).map g)))
  exact Localization.liftNatIso DerivedCategory.Q W
    (DerivedCategory.Q ⋙ (D.functor ⋙ DerivedCategory.homologyFunctor _ i))
    (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor _ i ⋙ F)) _ _
    (Functor.isoWhiskerRight (asIso D.comparison) (DerivedCategory.homologyFunctor _ i) ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors _ i) ≪≫
      F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) i ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors _ i).symm F)

/-- Localization of `R`-modules at a submonoid `S`, as an endofunctor. -/
def localizedModuleFunctor (S : Submonoid R) :
    ModuleCat.{max uR v} R ⥤ ModuleCat.{max uR v} R where
  obj M := ModuleCat.of R (LocalizedModule S M)
  map {M N} g := ModuleCat.ofHom (IsLocalizedModule.map S
    (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S N) g.hom)
  map_id _ := ModuleCat.hom_ext (IsLocalizedModule.map_id S _)
  map_comp {M N P} g h := ModuleCat.hom_ext (IsLocalizedModule.map_comp' S
    (LocalizedModule.mkLinearMap S M) (LocalizedModule.mkLinearMap S N)
    (LocalizedModule.mkLinearMap S P) g.hom h.hom)

/-- The map `m ↦ 1 ⊗ m` from `M` to the `R`-module `A ⊗_R M`. -/
def toExtendScalars (f : R →+* A) (M : ModuleCat.{max uR uA v} R) :
    M →ₗ[R] (ModuleCat.restrictScalars f).obj ((ModuleCat.extendScalars f).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj.{max uR uA v} f).unit.app M).hom

private lemma isLocalizedModule_toExtendScalars_of_isLocalization (S : Submonoid R) (f : R →+* A)
    (h : @IsLocalization R _ S A _ f.toAlgebra) (M : ModuleCat.{max uR uA v} R) :
    IsLocalizedModule S (toExtendScalars.{uR, uA, v} f M) :=
  letI := f.toAlgebra
  haveI := h
  inferInstanceAs (IsLocalizedModule S (TensorProduct.mk R A M 1))

section

variable (S : Submonoid R) [Algebra R A] [IsLocalization S A]

/-- For a localization `A` of `R` at `S`, the map from `M` to `A ⊗_R M` is a localization of `M`
at `S`. -/
lemma isLocalizedModule_toExtendScalars (M : ModuleCat.{max uR uA v} R) :
    IsLocalizedModule S (toExtendScalars.{uR, uA, v} (algebraMap R A) M) :=
  isLocalizedModule_toExtendScalars_of_isLocalization.{uR, uA, v} S (algebraMap R A)
    (by rwa [toAlgebra_algebraMap]) M

/-- For a localization `A` of `R` at `S`, the `R`-module `A ⊗_R M` is `S⁻¹M`. -/
def extensionScalarsLocalizedModuleIso (M : ModuleCat.{max uR uA v} R) :
    (ModuleCat.extendScalars (algebraMap R A) ⋙ ModuleCat.restrictScalars (algebraMap R A)).obj M ≅
      ModuleCat.of R (LocalizedModule S M) :=
  haveI := isLocalizedModule_toExtendScalars.{uR, uA, v} (A := A) S M
  (IsLocalizedModule.linearEquiv S (toExtendScalars.{uR, uA, v} (algebraMap R A) M)
    (LocalizedModule.mkLinearMap S M)).toModuleIso

/-- The isomorphism `extensionScalarsLocalizedModuleIso` is natural in the module. -/
@[ega "0 1.5.4" "first identification"]
def extensionScalarsLocalizedModuleNatIso :
    ModuleCat.extendScalars.{uR, uA, max uR uA v} (algebraMap R A) ⋙
      ModuleCat.restrictScalars (algebraMap R A) ≅ localizedModuleFunctor.{uR, max uA v} S :=
  NatIso.ofComponents (extensionScalarsLocalizedModuleIso S) fun {M N} g ↦ by
    let ι := toExtendScalars.{uR, uA, v} (algebraMap R A)
    let j (M : ModuleCat.{max uR uA v} R) := LocalizedModule.mkLinearMap S M
    have := isLocalizedModule_toExtendScalars.{uR, uA, v} (A := A) S M
    have := isLocalizedModule_toExtendScalars.{uR, uA, v} (A := A) S N
    refine ModuleCat.hom_ext (IsLocalizedModule.linearMap_ext S (ι M) (j N)
      (LinearMap.ext fun x ↦ ?_))
    exact (IsLocalizedModule.linearEquiv_apply S (ι N) (j N) (g.hom x)).trans
      ((IsLocalizedModule.map_apply S (j M) (j N) g.hom x).symm.trans
        (congrArg (IsLocalizedModule.map S (j M) (j N) g.hom)
          (IsLocalizedModule.linearEquiv_apply S (ι M) (j M) x).symm))

/-- For a localization `A` of `R` at `S`, `Hⁱ(K ⊗ᴸ_R A) ≅ S⁻¹Hⁱ(K)` as `R`-modules, natural in `K`
in `D(R)`. -/
def derivedExtensionScalarsLocalizationHomologyIso (i : ℤ) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uR, uA, v}
        (algebraMap R A)).functor ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{max uR uA v} A) i ⋙
        ModuleCat.restrictScalars (algebraMap R A) ≅
      DerivedCategory.homologyFunctor (ModuleCat.{max uR uA v} R) i ⋙
        localizedModuleFunctor.{uR, max uA v} S :=
  Functor.isoWhiskerRight (derivedExtensionScalarsHomologyIso.{uR, uA, v} (algebraMap R A)
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat A S)) i)
      (ModuleCat.restrictScalars.{max uR uA v} (algebraMap R A)) ≪≫
    Functor.isoWhiskerLeft _ (extensionScalarsLocalizedModuleNatIso.{uR, uA, v} (A := A) S)

end

/-- For `f : R`, `Hⁱ(K ⊗ᴸ_R R_f) ≅ Hⁱ(K)_f` as `R`-modules, natural in `K` in `D(R)`. -/
def derivedExtensionScalarsAwayHomologyIso (f : R) (i : ℤ) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{uR, uR, v}
      (algebraMap R (Localization.Away f))).functor ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{max uR v} (Localization.Away f)) i ⋙
        ModuleCat.restrictScalars (algebraMap R (Localization.Away f)) ≅
      DerivedCategory.homologyFunctor (ModuleCat.{max uR v} R) i ⋙
        localizedModuleFunctor.{uR, v} (Submonoid.powers f) :=
  derivedExtensionScalarsLocalizationHomologyIso (Submonoid.powers f) i

end CochainComplex.DerivedTensor

end
