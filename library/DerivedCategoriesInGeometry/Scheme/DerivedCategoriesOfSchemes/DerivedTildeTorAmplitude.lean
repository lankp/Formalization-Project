/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedTildeTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeKFlat
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.PropertiesOfSchemes.TildeFlat
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor
import Preliminaries.Tags.StacksAttribute

/-!
# Tor amplitude on an affine scheme

Let `R` be a commutative ring. An object of `D(R)` has Tor amplitude in `[a, b]`, respectively
finite Tor dimension, if and only if the associated object of `D(𝒪_{Spec R})` has.

## Main results

* `AlgebraicGeometry.hasTorAmplitude_tilde_iff`: Tor amplitude in `[a, b]`.
* `AlgebraicGeometry.hasFiniteTorDimension_tilde_iff`: finite Tor dimension.
* `AlgebraicGeometry.hasTorAmplitudeCanonical_of_tilde_tests`: it suffices to test with
  quasi-coherent sheaves.

## References

* [Stacks Project, Tag 08E9](https://stacks.math.columbia.edu/tag/08E9)
* [Stacks Project, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Tag 0654](https://stacks.math.columbia.edu/tag/0654)
* [Stacks Project, Tag 08DV](https://stacks.math.columbia.edu/tag/08DV)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open StrictlyPerfect

universe u

namespace AlgebraicGeometry

variable {R : CommRingCat.{u}}

/-- The sheaf associated with a module `M` is zero if and only if `M = 0`. -/
private theorem isZero_tilde_iff (M : ModuleCat.{u} R) : IsZero (tilde M) ↔ IsZero M :=
  ⟨IsZero.of_full_of_faithful_of_isZero (tilde.functor R) M, (tilde.functor R).map_isZero⟩

/-- The morphism `f̃ ⊗ id` is that of the tensor product of sheaves. -/
private theorem tildeTensorSheafMap_id {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (N : ModuleCat.{u} R) :
    tildeTensorSheafMap R f (𝟙 N) =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (specCommRingSheaf R)).map
        (tilde.map f)).app (tilde N) :=
  congrArg (fun g : tilde N ⟶ tilde N ↦
    (DCAG.SheafOfModules.Tensor.sheafification (specCommRingSheaf R)).map
      (PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := (Spec R).presheaf) (tilde.map f).val
        g.val)) (tilde.map_id (M := N))

/-- `i ∉ [a, b]` if and only if `i < a` or `b < i`. -/
private theorem notMem_Icc_iff_lt_or_lt {i a b : ℤ} : i ∉ Set.Icc a b ↔ i < a ∨ b < i := by
  simp only [Set.mem_Icc, not_and_or, not_le]

attribute [local instance] HasDerivedCategory.standard

/-- The complex associated with `P ⊗_R N`, for a complex `P` and a module `N`, is `P̃ ⊗ Ñ`. -/
public def tildeTensorRowIso (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (N : ModuleCat.{u} R) :
    tildeComplexMod (DCAG.TorAmplitude.Termwise.tensorComplex P N) ≅
      CochainComplex.KFlatBifunctor.rowComplex
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (specCommRingSheaf R))
        (tildeComplexMod P) (tilde N) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ tildeTensorIso R (P.X n) N)
    (fun i j _ ↦ by
      refine Eq.trans ?_ (tildeTensorIso_natural R (P.d i j) (𝟙 N)).symm
      exact congrArg (fun g ↦ (tildeTensorIso R (P.X i) N).hom ≫ g)
        (tildeTensorSheafMap_id (P.d i j) N).symm)

/-- For a K-flat complex `P` and a module `N`, the derived tensor product of `P̃` and `Ñ` is the
class of the complex associated with `P ⊗_R N`. -/
private def derivedTensorTildeIso
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : CochainComplex.KFlat.{u, u} P)
    (N : ModuleCat.{u} R) :
    ((DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).tensor.obj
          (DerivedCategory.Q.obj (tildeComplexMod P))).obj
        ((DerivedCategory.singleFunctor (OXMod.{u} (Spec R).toRingedSpace) 0).obj (tilde N)) ≅
      DerivedCategory.Q.obj
        (tildeComplexMod (DCAG.TorAmplitude.Termwise.tensorComplex P N)) :=
  ((DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).tensor.obj
        (DerivedCategory.Q.obj (tildeComplexMod P))).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (tilde N)) ≪≫
    (DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).comparisonLeft
      (tildeComplexMod P) _ (kFlat_tilde P hP) ≪≫
    DerivedCategory.Q.mapIso (CochainComplex.KFlatBifunctor.totalSingleIso _ _ _) ≪≫
    DerivedCategory.Q.mapIso (tildeTensorRowIso P N).symm

/-- If `Hⁱ(M̃ ⊗ᴸ Ñ) = 0` for all `i ∉ [a, b]` and all modules `N`, then the cohomology of `M` is
zero in the degrees `> b`. -/
private theorem isLE_of_tilde_tests (M : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    (hE : ∀ (N : ModuleCat.{u} R) (i : ℤ), i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u} (Spec R).toRingedSpace) i).obj
        (((DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).tensor.obj
            ((tilde.functor R).mapDerivedCategory.obj M)).obj
          ((DerivedCategory.singleFunctor (OXMod.{u} (Spec R).toRingedSpace) 0).obj (tilde N))))) :
    M.IsLE b := by
  have hunit : ∀ i : ℤ, i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u} (Spec R).toRingedSpace) i).obj
        ((tilde.functor R).mapDerivedCategory.obj M)) := by
    intro i hi
    refine (hE (ModuleCat.of R R) i hi).of_iso
      ((DerivedCategory.homologyFunctor (OXMod.{u} (Spec R).toRingedSpace) i).mapIso ?_)
    exact ((DCAG.Cohomology.TorAmplitude.derTensorSite (Spec R).toRingedSpace).unitIso
        ((tilde.functor R).mapDerivedCategory.obj M)).symm ≪≫
      (((DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).tensor.obj
        ((tilde.functor R).mapDerivedCategory.obj M)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (tilde (ModuleCat.of R R))).symm)
  rw [DerivedCategory.isLE_iff]
  intro i hi
  refine (isZero_tilde_iff _).mp
    ((hunit i (notMem_Icc_iff_lt_or_lt.2 (by lia))).of_iso ?_)
  exact ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (tilde.functor R) i).app M).symm

/-- If `Hⁱ(M̃ ⊗ᴸ Ñ) = 0` for all `i ∉ [a, b]` and all modules `N`, then `Hⁱ(P ⊗ N) = 0` for these
`i` and every K-flat complex `P` that represents `M`. -/
private theorem isZero_homology_tensorComplex_of_tilde_tests
    (M : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    (hE : ∀ (N : ModuleCat.{u} R) (i : ℤ), i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u} (Spec R).toRingedSpace) i).obj
        (((DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).tensor.obj
            ((tilde.functor R).mapDerivedCategory.obj M)).obj
          ((DerivedCategory.singleFunctor (OXMod.{u} (Spec R).toRingedSpace) 0).obj (tilde N)))))
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) (eP : DerivedCategory.Q.obj P ≅ M)
    (N : ModuleCat.{u} R) (i : ℤ) (hi : i ∉ Set.Icc a b) :
    IsZero ((DCAG.TorAmplitude.Termwise.tensorComplex P N).homology i) := by
  have eT : (tilde.functor R).mapDerivedCategory.obj M ≅
      DerivedCategory.Q.obj (tildeComplexMod P) :=
    (tilde.functor R).mapDerivedCategory.mapIso eP.symm ≪≫
      (tilde.functor R).mapDerivedCategoryFactors.app P
  have hz := hE N i hi
  have hz2 : IsZero ((DerivedCategory.homologyFunctor
      (OXMod.{u} (Spec R).toRingedSpace) i).obj
      (DerivedCategory.Q.obj
        (tildeComplexMod (DCAG.TorAmplitude.Termwise.tensorComplex P N)))) :=
    hz.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
      ((derivedTensorTildeIso P hP N).symm ≪≫
        ((DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).tensor.mapIso
          eT.symm).app ((DerivedCategory.singleFunctor _ 0).obj (tilde N))))
  refine (isZero_tilde_iff _).mp (hz2.of_iso ?_)
  exact ((DerivedCategory.homologyFunctorFactors (OXMod.{u} (Spec R).toRingedSpace) i).app
      (tildeComplexMod (DCAG.TorAmplitude.Termwise.tensorComplex P N)) ≪≫
    (DCAG.PseudoCoherence.mapHomologicalComplexCompHomologyFunctorIso
      (tilde.functor R) i).app
        (DCAG.TorAmplitude.Termwise.tensorComplex P N)).symm

/-- If the derived tensor product of `M̃` and `Ñ` has cohomology in degrees `a` to `b` only, for
every `R`-module `N`, then `M` has Tor amplitude in `[a, b]`. -/
theorem hasTorAmplitudeCanonical_of_tilde_tests
    (M : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    (hE : ∀ (N : ModuleCat.{u} R) (i : ℤ), i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u} (Spec R).toRingedSpace) i).obj
        (((DCAG.Cohomology.TorAmplitude.derTensor (Spec R).toRingedSpace).tensor.obj
            ((tilde.functor R).mapDerivedCategory.obj M)).obj
          ((DerivedCategory.singleFunctor (OXMod.{u} (Spec R).toRingedSpace) 0).obj (tilde N))))) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R M a b := by
  have hMLE := isLE_of_tilde_tests M a b hE
  obtain ⟨C, hCLE, ⟨eC⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE M b
  have := hCLE
  obtain ⟨P, m, π, hPLE, hPproj, hπ⟩ :=
    DCAG.TorAmplitude.exists_projective_resolution C b
  have := hPLE
  have := hπ
  have hP : P.KFlat :=
    DCAG.TorAmplitude.kFlat_of_isStrictlyLE_projective P m hPproj
  have hflat : ∀ i : ℤ, Module.Flat R (P.X i) := fun i ↦ by
    have := hPproj i
    infer_instance
  have hbounded : ∃ n : ℤ, ∀ i : ℤ, n < i → IsZero (P.X i) :=
    ⟨m, fun i hi ↦ P.isZero_of_isStrictlyLE m i hi⟩
  have eP : DerivedCategory.Q.obj P ≅ M := asIso (DerivedCategory.Q.map π) ≪≫ eC.symm
  refine (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative
    R M a b).mpr ?_
  refine (DCAG.TorAmplitude.hasTorAmplitude_iff_hasFlatRepresentative
    (DCAG.TorAmplitude.canonicalTensorComparison R)
    (DCAG.TorAmplitude.canonicalTensorIsLeftDerived R) M a b).mp ?_
  refine (DCAG.TorAmplitude.hasTorAmplitude_of_iso eP a b).mp ?_
  rw [DCAG.TorAmplitude.hasTorAmplitude_iff_termwise_of_flat
    (DCAG.TorAmplitude.canonicalTensorComparison R)
    (DCAG.TorAmplitude.canonicalTensorIsLeftDerived R) P hbounded hflat a b]
  exact fun N i hi ↦ isZero_homology_tensorComplex_of_tilde_tests M a b hE P hP eP N i
    (notMem_Icc_iff_lt_or_lt.2 hi)

/-- If `M` has Tor amplitude in `[a, b]`, then so has `M̃`. -/
private theorem hasTorAmplitude_tilde_of_hasTorAmplitudeCanonical
    (M : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    (hM : DCAG.TorAmplitude.HasTorAmplitudeCanonical R M a b) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude (Spec R).toRingedSpace
      ((tilde.functor R).mapDerivedCategory.obj M) a b := by
  obtain ⟨P, hPflat, hPGE, hPLE, ⟨e⟩⟩ :=
    (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative R M a b).mp hM
  refine DCAG.Cohomology.TorAmplitude.hasTorAmplitude_of_flat_representative
    (X := (Spec R).toRingedSpace) _ a b (tildeComplexMod P) (fun i ↦ ?_) (fun i hi ↦ ?_)
    (((tilde.functor R).mapDerivedCategory.mapIso e) ≪≫
      (tilde.functor R).mapDerivedCategoryFactors.app P).symm
  · exact (isFlat_tilde_iff_flat (P.X i)).2 (hPflat i)
  · rcases notMem_Icc_iff_lt_or_lt.1 hi with h | h
    · exact Functor.map_isZero (tilde.functor R) (P.isZero_of_isStrictlyGE a i h)
    · exact Functor.map_isZero (tilde.functor R) (P.isZero_of_isStrictlyLE b i h)

/-- If `M̃` has Tor amplitude in `[a, b]`, then so has `M`. -/
private theorem hasTorAmplitudeCanonical_of_hasTorAmplitude_tilde
    (M : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    (hE : DCAG.Cohomology.TorAmplitude.HasTorAmplitude (Spec R).toRingedSpace
      ((tilde.functor R).mapDerivedCategory.obj M) a b) :
    DCAG.TorAmplitude.HasTorAmplitudeCanonical R M a b :=
  hasTorAmplitudeCanonical_of_tilde_tests M a b fun N i hi ↦ hE (tilde N) i hi

/-- An object of `D(R)` has Tor amplitude in `[a, b]` if and only if the associated object of
`D(𝒪_{Spec R})` has. -/
@[stacks 08E9 "part (1)"]
theorem hasTorAmplitude_tilde_iff (M : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude (Spec R).toRingedSpace
        ((tilde.functor R).mapDerivedCategory.obj M) a b ↔
      DCAG.TorAmplitude.HasTorAmplitudeCanonical R M a b :=
  ⟨hasTorAmplitudeCanonical_of_hasTorAmplitude_tilde M a b,
    hasTorAmplitude_tilde_of_hasTorAmplitudeCanonical M a b⟩

/-- An object of `D(R)` has finite Tor dimension if and only if the associated object of
`D(𝒪_{Spec R})` has. -/
@[stacks 08E9 "part (2)"]
theorem hasFiniteTorDimension_tilde_iff (M : DerivedCategory (ModuleCat.{u} R)) :
    DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension (Spec R).toRingedSpace
        ((tilde.functor R).mapDerivedCategory.obj M) ↔
      DCAG.TorAmplitude.HasFiniteTorDimensionCanonical R M :=
  (exists_congr fun a ↦ exists_congr fun b ↦ hasTorAmplitude_tilde_iff M a b).trans
    (DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical
      (R : Type u) M).symm

end AlgebraicGeometry

end
