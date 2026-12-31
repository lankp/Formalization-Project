/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/SingleOfCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjResKFlat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel

/-!
# Tor amplitude of a module by projective resolutions

If a module in degree `0` has Tor amplitude in `[a, b]` in `D(R)`, it has it by projective
resolutions ([stacks 0DJF]).
-/

@[expose] public section

namespace DCAG.TorAmplitude

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

/-- A module of finite Tor amplitude in the canonical sense has it as a complex in degree zero. -/
private theorem hasTorAmplitude_single_of_canonical {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
    {a b : ℤ}
    (h : HasTorAmplitude (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor
      (canonicalTensorComparison R) (canonicalTensorIsLeftDerived R) (DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)) a b)
    {P : CochainComplex (ModuleCat R) ℤ} (hPKF : P.KFlat) (hPflat : ∀ i : ℤ, Module.Flat R (P.X i))
    (hPbound : ∃ n : ℤ, ∀ i : ℤ, n < i → IsZero (P.X i))
    {q : P ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M} (hq : QuasiIso q) :
    FaithfullyFlat.HasTorAmplitude ((CochainComplex.singleFunctor (ModuleCat R) 0).obj M) a b := by
  have eQ : DerivedCategory.Q.obj P ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) :=
    asIso (DerivedCategory.Q.map q)
  have hPcanonical : HasTorAmplitude
      (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor
      (canonicalTensorComparison R)
      (canonicalTensorIsLeftDerived R) (DerivedCategory.Q.obj P) a b := by
    exact (hasTorAmplitude_of_iso
      (derivedTensor := (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor)
      (comparison := canonicalTensorComparison R)
      (isLeftDerived := canonicalTensorIsLeftDerived R)
      eQ.symm a b).mp h
  have hPtor : FaithfullyFlat.HasTorAmplitude P a b :=
    (hasTorAmplitude_iff_hasTorAmplitude0DJF
      (canonicalTensorComparison R)
      (canonicalTensorIsLeftDerived R)
      P hPKF hPbound hPflat a b).mp hPcanonical
  intro N i hi
  have hN : IsZero (FaithfullyFlat.derivedTensorHomology P N i) := hPtor N i hi
  have hNres : (FaithfullyFlat.projResComplex N).KFlat := FaithfullyFlat.projResComplex_kFlat N
  have hqN := quasiIso_tensorRight_map hNres q
  have hisoN : IsIso (HomologicalComplex.homologyMap
      ((tensorRight (FaithfullyFlat.projResComplex N)).map q) i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).mp (hqN.quasiIsoAt i)
  exact (asIso (HomologicalComplex.homologyMap
    ((tensorRight (FaithfullyFlat.projResComplex N)).map q) i)).isZero_iff.mp hN

/-- For a module placed in cohomological degree zero, Tor amplitude in `[a, b]` for the canonical
derived tensor product implies Tor amplitude in `[a, b]` computed by projective resolutions,
`FaithfullyFlat.HasTorAmplitude`, of the complex with that module in degree zero. -/
theorem hasTorAmplitude0DJF_single_of_canonical
    (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (a b : ℤ)
    (h : HasTorAmplitude
      (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor
      (canonicalTensorComparison R)
      (canonicalTensorIsLeftDerived R)
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)) a b) :
    FaithfullyFlat.HasTorAmplitude
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) a b := by
  let P := FaithfullyFlat.projResComplex M
  have hPle : P.IsStrictlyLE 0 := by
    change CochainComplex.IsStrictlyLE
      ((CategoryTheory.ProjectiveResolution.of M).complex.extend
        ComplexShape.embeddingDownNat) 0; infer_instance
  have hPKF : P.KFlat := FaithfullyFlat.projResComplex_kFlat M
  have hPflat : ∀ i : ℤ, Module.Flat R (P.X i) := FaithfullyFlat.projResComplex_flat_X M
  have hPbound : ∃ n : ℤ, ∀ i : ℤ, n < i → IsZero (P.X i) :=
    ⟨0, fun i hi ↦ by rw [CochainComplex.isStrictlyLE_iff] at hPle; exact hPle i hi⟩
  let q : P ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M :=
    (CategoryTheory.ProjectiveResolution.of M).π'
  have hq : QuasiIso q := by
    dsimp [q]
    change QuasiIso
      (HomologicalComplex.extendMap (CategoryTheory.ProjectiveResolution.of M).π
        ComplexShape.embeddingDownNat ≫ _)
    have hπ' : QuasiIso (HomologicalComplex.extendMap
        (CategoryTheory.ProjectiveResolution.of M).π ComplexShape.embeddingDownNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).2
        (CategoryTheory.ProjectiveResolution.quasiIso _)
    infer_instance
  exact hasTorAmplitude_single_of_canonical h hPKF hPflat hPbound hq

end DCAG.TorAmplitude
