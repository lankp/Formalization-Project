/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.FlatSingleTensorHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PullbackTensorFunctor
public import Preliminaries.CohomologyOfSheaves.GenericFlatness.FlatSingleDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.BoundedFlatRepresentative
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.PullbackIsos
public import SchemeTheory.Varieties.Curve.PullbackDegree
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Unconditional
public import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# Complexes which are invariant under an invertible twist

Let $L$ be an invertible sheaf on a scheme $X$.  If a complex $K$ satisfies
$K \otimes^{\mathbf{L}} L \cong K$, then its cohomology sheaves satisfy
$\mathcal{H}^i(K) \otimes L \cong \mathcal{H}^i(K)$.  If $X$ is a proper curve over a field and
$\mathcal{G}$ is a coherent sheaf with $\mathcal{G} \otimes L \cong \mathcal{G}$ whose stalk at the
generic point is not zero, then $L$ has degree zero.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_homology_tensor_iso_of_dtenR_iso`
* `AlgebraicGeometry.Scheme.Modules.invertibleCurveDegree_eq_zero_of_tensor_iso`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0AYV.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.TorAmplitude.BoundedFlatRepresentative (isFlat_structureSheafModule)
open DCAG.AlgebraicGeometry.ProjRepresentsF1 (pullbackTensorSchemeIso)
open DCAG.AlgebraicGeometry.DerivedVarieties.Orlov (isFlat_of_isInvertible)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The derived tensor product commutes with the shift of the second factor:
$K \otimes^{\mathbf{L}} A[n] \cong (K \otimes^{\mathbf{L}} A)[n]$. -/
theorem nonempty_dtenR_shift_iso (K A : DerivedCategory X.Modules) (n : ℤ) :
    Nonempty ((dtenR X (A⟦n⟧)).obj K ≅ ((dtenR X A).obj K)⟦n⟧) :=
  let : (dtenLeft X K).CommShift ℤ :=
    (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf).commShift_right K
  ⟨((dtenLeft X K).commShiftIso n).app A⟩

/-- If $K \otimes^{\mathbf{L}} A[n] \cong K[n]$, then $K \otimes^{\mathbf{L}} A \cong K$. -/
theorem nonempty_dtenR_iso_of_shift {K A : DerivedCategory X.Modules} {n : ℤ}
    (e : (dtenR X (A⟦n⟧)).obj K ≅ K⟦n⟧) : Nonempty ((dtenR X A).obj K ≅ K) := by
  obtain ⟨a⟩ := nonempty_dtenR_shift_iso K A n
  exact ⟨(shiftFunctor (DerivedCategory X.Modules) n).preimageIso (a.symm ≪≫ e)⟩

/-- $K \otimes^{\mathbf{L}} \mathcal{O}_X[n] \cong K[n]$. -/
theorem nonempty_dtenR_unit_shift_iso (K : DerivedCategory X.Modules) (n : ℤ) :
    Nonempty ((dtenR X (((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf))⟦n⟧)).obj K ≅ K⟦n⟧) := by
  obtain ⟨e⟩ := nonempty_dtenR_shift_iso K ((DerivedCategory.singleFunctor X.Modules 0).obj
    (SheafOfModules.unit X.ringCatSheaf)) n
  exact ⟨e ≪≫ (shiftFunctor _ n).mapIso
    ((dtenRSwapIso X (derivedUnitObject X)).app K ≪≫ (dtenLeftUnitIso X).app K)⟩

/-- $\mathbf{L}g^*(\mathcal{O}_X[n]) \cong \mathcal{O}_Y[n]$. -/
theorem nonempty_dpull_unit_shift_iso (g : Y ⟶ X) (n : ℤ) :
    Nonempty ((dpull g).obj (((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf))⟦n⟧) ≅ ((DerivedCategory.singleFunctor Y.Modules 0).obj
        (SheafOfModules.unit Y.ringCatSheaf))⟦n⟧) :=
  ⟨((derivedPullback g).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
    (DCAG.Cohomology.FlatSingleDerivedPullback.derivedPullbackSingleIso g.toLRSHom.toShHom _
      (isFlat_structureSheafModule X.toRingedSpace) ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
          (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso g.toLRSHom.toShHom))⟩

/-- If $K \otimes^{\mathbf{L}} L \cong K$ for an invertible sheaf $L$, then
$\mathcal{H}^i(K) \otimes L \cong \mathcal{H}^i(K)$. -/
theorem nonempty_homology_tensor_iso_of_dtenR_iso {K : DerivedCategory X.Modules} (L : X.Modules)
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (e : (dtenR X ((DerivedCategory.singleFunctor X.Modules 0).obj L)).obj K ≅ K) (i : ℤ) :
    Nonempty (tensorObjRingedSpace X ((DerivedCategory.homologyFunctor X.Modules i).obj K) L ≅
      (DerivedCategory.homologyFunctor X.Modules i).obj K) :=
  ⟨(homologyTensorSingleFlatIso X K L (isFlat_of_isInvertible L
      ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hL)) i).symm ≪≫
    (DerivedCategory.homologyFunctor X.Modules i).mapIso e⟩

/-- If $\mathcal{G} \otimes L \cong \mathcal{G}$ on $X$, then the pullbacks along
$g \colon Y \to X$ satisfy $g^*\mathcal{G} \otimes g^*L \cong g^*\mathcal{G}$. -/
theorem nonempty_pullback_tensor_iso (g : Y ⟶ X) {G L : X.Modules}
    (e : tensorObjRingedSpace X G L ≅ G) :
    Nonempty (tensorObjRingedSpace Y ((Scheme.Modules.pullback g).obj G)
      ((Scheme.Modules.pullback g).obj L) ≅ (Scheme.Modules.pullback g).obj G) :=
  ⟨(pullbackTensorSchemeIso g G L).symm ≪≫ (Scheme.Modules.pullback g).mapIso e⟩

/-- $\mathbf{L}g^*L \cong g^*L$ for an invertible sheaf $L$ in degree zero. -/
theorem nonempty_derivedPullback_single_iso_of_isInvertible (g : Y ⟶ X) (L : X.Modules)
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    Nonempty ((dpull g).obj ((DerivedCategory.singleFunctor X.Modules 0).obj L) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj ((Scheme.Modules.pullback g).obj L)) :=
  ⟨DCAG.Cohomology.FlatSingleDerivedPullback.derivedPullbackSingleIso g.toLRSHom.toShHom L
    (isFlat_of_isInvertible L
      ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 hL))⟩

/-- If the derived pullback of an invertible sheaf $L$ in degree zero is a sheaf $N$ in degree zero,
then $N \cong g^*L$. -/
theorem nonempty_iso_pullback_of_derivedPullback_iso (g : Y ⟶ X) (L : X.Modules)
    [hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {N : Y.Modules}
    (e : (dpull g).obj ((DerivedCategory.singleFunctor X.Modules 0).obj L) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj N) :
    Nonempty (N ≅ (Scheme.Modules.pullback g).obj L) :=
  ⟨(DerivedCategory.singleFunctor Y.Modules 0).preimageIso (e.symm ≪≫
    (nonempty_derivedPullback_single_iso_of_isInvertible g L).some)⟩

/-- If $\mathcal{G} \otimes L \cong \mathcal{G}$ and $L \cong L'$, then
$\mathcal{G} \otimes L' \cong \mathcal{G}$. -/
theorem nonempty_tensor_iso_congr {G L L' : X.Modules} (e : tensorObjRingedSpace X G L ≅ G)
    (i : L' ≅ L) : Nonempty (tensorObjRingedSpace X G L' ≅ G) :=
  ⟨((DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).obj G).mapIso i ≪≫ e⟩

/-- A coherent sheaf on an integral scheme whose stalk at the generic point is not zero has nonzero
rank there. -/
theorem fiberRank_genericPoint_ne_zero [IsIntegral X] (G : X.Modules) [G.IsCoherent]
    (h : genericPoint X ∈ SheafOfModules.supp G) : fiberRank G (genericPoint X) ≠ 0 := by
  have hf := isField_stalk_genericPoint X
  have hfin := finite_stalk_of_isCoherent G (genericPoint X)
  have hnt := (SheafOfModules.mem_supp_iff_nontrivial_stalk G _).1 h
  rw [fiberRank_eq_finrank_stalk_of_isField G _ hf]
  let := hf.toField
  let : Module (X.presheaf.stalk (genericPoint X))
      (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (genericPoint X)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) G.val _
  have : Module.Finite (X.presheaf.stalk (genericPoint X))
      (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (genericPoint X)) := hfin
  have : Nontrivial (TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (genericPoint X)) := hnt
  exact Module.finrank_pos.ne'

/-- **An invertible sheaf which fixes a coherent sheaf of positive rank has degree zero.**  Let $C$
be a proper curve over a field, $L$ an invertible sheaf on $C$ and $\mathcal{G}$ a coherent sheaf
whose stalk at the generic point is not zero.  If $\mathcal{G} \otimes L \cong \mathcal{G}$, then
$\deg(L) = 0$. -/
theorem invertibleCurveDegree_eq_zero_of_tensor_iso (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] (L G : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] [G.IsCoherent]
    (h : genericPoint X ∈ SheafOfModules.supp G) (e : tensorObjRingedSpace X G L ≅ G) :
    invertibleCurveDegree k f (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le L = 0 := by
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1 :=
    (DCAG.ModuleDescent.isInvertible_iff_isFiniteLocallyFreeOfRank_one X L).1 ‹_›
  let i := ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding _).app L).app G ≪≫ e
  obtain ⟨hc, hχ⟩ :=
    exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_isCurve k f L 1 G
  have hi := @eulerCharacteristic_eq_of_iso k _ X f _ _ G hc _ i
  rw [hi, Nat.cast_one, one_mul, right_eq_add,
    ← invertibleCurveDegree_eq_curveDegree] at hχ
  exact (mul_eq_zero.1 hχ).resolve_left (by exact_mod_cast fiberRank_genericPoint_ne_zero G h)

end AlgebraicGeometry.Scheme.Modules
