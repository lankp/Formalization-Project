/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.BoundedOnWeakSerre
public import FourierMukai.ForStacks.AlgebraicGeometry.Perfect.RelativeTorAmplitudeTests
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedTensorAnyModel
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Triangulated

/-!
# Boundedness of tensor products with derived pullbacks

Let `f : Y ⟶ X` be a morphism of schemes and `E ∈ D(𝒪_Y)`.  This file expresses, by a bound on the
cohomology of the objects `E ⊗^L Lf^*M` which is uniform in the module `M`, that `E ⊗^L Lf^*` sends
`D^b_qc(X)` into `D^b_qc(Y)`, and that `E` has finite Tor dimension over `f⁻¹𝒪_X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.forall_derivedCategoryBBounded_tensor_pullback_iff`: `E ⊗^L Lf^*`
  preserves bounded objects with quasi-coherent cohomology if and only if one interval bounds the
  cohomology of `E ⊗^L Lf^*M` for every quasi-coherent `M`.
* `AlgebraicGeometry.Scheme.Hom.exists_bounds_tensor_pullback_iff_hasFiniteTorDimension`: one
  interval bounds the cohomology of `E ⊗^L Lf^*M` for every `𝒪_X`-module `M` if and only if `E` has
  finite Tor dimension over `f⁻¹𝒪_X`.

## References

* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategoryB

universe u

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- For a morphism of schemes `f : Y ⟶ X`, `E ∈ D_qc(Y)` and `K ∈ D_qc(X)`, the object `E ⊗^L Lf^*K`
lies in `D_qc(Y)` (Stacks 08DW (1) and 08DX (1)). -/
theorem derivedCategoryB_tensor_pullback {E : DerivedCategory Y.Modules}
    (hE : derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf) E)
    {K : DerivedCategory X.Modules}
    (hK : derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) K) :
    derivedCategoryB (A := Y.Modules) (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
      (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
        Y.toRingedSpace.sheaf).obj E).obj
          ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
              f.toLRSHom.toShHom).obj K)) := by
  have hP : ∀ j, ((DerivedCategory.homologyFunctor Y.Modules j).obj
    ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
              f.toLRSHom.toShHom).obj K)).IsQuasicoherent :=
    Stacks.Duality.isQuasicoherent_homology_derivedPullback_anyModel f K hK
  exact Stacks.Duality.isQuasicoherent_homology_derivedTensor_anyModel _ E _ hE hP

/-- For a morphism of schemes `f : Y ⟶ X` and `E ∈ D_qc(Y)`, the functor `E ⊗^L Lf^*` sends
`D^b_qc(X)` into `D^b_qc(Y)` if and only if there is an interval `[a, b]` such that
`H^j(E ⊗^L Lf^*M) = 0` for every `j ∉ [a, b]` and every quasi-coherent `𝒪_X`-module `M`. -/
theorem forall_derivedCategoryBBounded_tensor_pullback_iff {E : DerivedCategory Y.Modules}
    (hE : derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf) E) :
    (∀ K : DerivedCategory X.Modules,
      derivedCategoryBBounded (SheafOfModules.isQuasicoherent X.ringCatSheaf) K →
        derivedCategoryBBounded (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
          (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
            Y.toRingedSpace.sheaf).obj E).obj
            ((Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
              f.toLRSHom.toShHom).obj K))) ↔
      ∃ a b : ℤ, ∀ M : X.Modules, M.IsQuasicoherent → ∀ j ∉ Set.Icc a b,
        IsZero ((DerivedCategory.homologyFunctor Y.Modules j).obj
          (f.tensorPullbackSingle E M)) := by
  let T := Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Y.toRingedSpace.sheaf
  let P : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules :=
    Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom
  let : P.CommShift ℤ :=
    Stacks.Cohomology.KFlatDerivedPullback.derivedPullback_commShift f.toLRSHom.toShHom
  have : P.IsTriangulated :=
    Stacks.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated f.toLRSHom.toShHom
  let G : DerivedCategory Y.Modules ⥤ DerivedCategory Y.Modules := T.tensor.obj E
  let : G.CommShift ℤ := T.commShift_right E
  have : G.IsTriangulated := T.exact_right E
  exact DerivedCategory.forall_derivedCategoryBBounded_map_obj_iff (A := X.Modules)
    (C := Y.Modules) (P ⋙ G)
    (Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)
    (Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre Y)
    (Stacks.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape
      (K := Discrete ℕ) X)
    fun M hM ↦ derivedCategoryB_tensor_pullback f hE
        (derivedCategoryB_singleFunctor_obj _
          (Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X) 0 hM)

/-- For a morphism of schemes `f : Y ⟶ X` and `E ∈ D(𝒪_Y)`, there is an interval `[a, b]` such that
`H^j(E ⊗^L Lf^*M) = 0` for every `j ∉ [a, b]` and every `𝒪_X`-module `M` if and only if `E` has
finite Tor dimension as an object of `D(f⁻¹𝒪_X)`. -/
theorem exists_bounds_tensor_pullback_iff_hasFiniteTorDimension (E : DerivedCategory Y.Modules) :
    (∃ a b : ℤ, ∀ M : X.Modules, ∀ j ∉ Set.Icc a b,
      IsZero ((DerivedCategory.homologyFunctor Y.Modules j).obj (f.tensorPullbackSingle E M))) ↔
      Stacks.Cohomology.TorAmplitude.HasFiniteTorDimension
        (RingedSpace.inverseImage X.toRingedSpace f.base) (f.derivedScalarRestriction.obj E) :=
  exists₂_congr fun a b ↦
    f.forall_isZero_homology_tensorPullbackSingle_iff_hasTorAmplitude E a b

end AlgebraicGeometry.Scheme.Hom
