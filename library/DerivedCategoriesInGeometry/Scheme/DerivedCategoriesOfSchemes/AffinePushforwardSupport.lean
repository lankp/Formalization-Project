/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DisjointOpenCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionDirectImage

/-!
# The support of a direct image along an affine morphism

Let $f \colon X \to Y$ be an affine morphism of schemes and $K$ an object of $D(X)$ with
quasi-coherent cohomology sheaves. The direct image along $f$ is exact on quasi-coherent sheaves,
and a quasi-coherent sheaf with zero direct image is zero. Hence $\operatorname{Supp}(K)$ is
contained in the inverse image of every closed subset of $Y$ that contains
$\operatorname{Supp}(Rf_*K)$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_isOpenImmersion`: the support of
  the restriction to an open subscheme.
* `AlgebraicGeometry.Scheme.Modules.derivedSupp_subset_preimage_of_isAffineHom`: the support and
  the direct image.

## References

* [Stacks, Tags 01SB, 01XC]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.AffinePushforwardTExactness
  (isZero_homology_of_isZero_homology_derivedPushforward)
open DCAG.Cohomology.DerivedBaseChange
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The support of the restriction of $E$ to an open subscheme is the intersection of the support
of $E$ with the open subscheme. -/
theorem derivedSupp_derivedPullback_of_isOpenImmersion (j : X ⟶ Y) [IsOpenImmersion j]
    (E : DerivedCategory Y.Modules) :
    derivedSupp ((derivedPullbackModules j).obj E) = j ⁻¹' derivedSupp E := by
  rw [derivedSupp_eq_iUnion, derivedSupp_eq_iUnion, Set.preimage_iUnion]
  refine Set.iUnion_congr fun i ↦ ?_
  exact (SheafOfModules.supp_eq_of_iso ((homologyDerivedPullbackIso j i).app E ≪≫
    ((restrictFunctorIsoPullback j).app _).symm)).trans
      (supp_restrictFunctor j _)

/-- For an affine morphism $f$ and $K$ with quasi-coherent cohomology sheaves, a closed subset
which contains $\operatorname{Supp}(Rf_*K)$ has an inverse image which contains
$\operatorname{Supp}(K)$. -/
theorem derivedSupp_subset_preimage_of_isAffineHom (f : X ⟶ Y) [IsAffineHom f]
    {K : DerivedCategory X.Modules}
    (hK : ∀ i, ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent)
    {C : Set Y} (hC : IsClosed C)
    (h : derivedSupp ((derivedPushforward f.toLRSHom.toShHom).obj K) ⊆ C) :
    derivedSupp K ⊆ f ⁻¹' C := by
  let V : Y.Opens := ⟨Cᶜ, hC.isOpen_compl⟩
  let K' : DerivedCategory (f ⁻¹ᵁ V).toScheme.Modules :=
    (derivedPullbackModules (f ⁻¹ᵁ V).ι).obj K
  let e : (derivedPullbackModules V.ι).obj ((derivedPushforward f.toLRSHom.toShHom).obj K) ≅
      (derivedPushforward (f ∣_ V).toLRSHom.toShHom).obj K' :=
    (derivedPushforwardRestrictIsoCanonical _ _ _ _
      (isPullback_toShHom_of_isOpenImmersion _ _ _ _ (isPullback_morphismRestrict f V).flip)).app K
  have hK' (i : ℤ) :
      ((DerivedCategory.homologyFunctor (f ⁻¹ᵁ V).toScheme.Modules i).obj K').IsQuasicoherent := by
    have := hK i
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((restrictFunctorIsoPullback _).app _ ≪≫ ((homologyDerivedPullbackIso _ i).app K).symm)
      (inferInstanceAs ((restrictFunctor (f ⁻¹ᵁ V).ι).obj
        ((DerivedCategory.homologyFunctor X.Modules i).obj K)).IsQuasicoherent)
  have h₀ : IsZero ((derivedPushforward (f ∣_ V).toLRSHom.toShHom).obj K') := by
    refine IsZero.of_iso ((isZero_iff_derivedSupp_eq_empty _).2 ?_) e.symm
    refine (derivedSupp_derivedPullback_of_isOpenImmersion V.ι _).trans ?_
    exact Set.eq_empty_of_forall_notMem fun v hv ↦ v.2 (h hv)
  have h₁ : derivedSupp K' = ∅ := by
    rw [derivedSupp_eq_iUnion, Set.iUnion_eq_empty]
    exact fun i ↦ SheafOfModules.supp_eq_empty_of_isZero
      (isZero_homology_of_isZero_homology_derivedPushforward
        (f ∣_ V) K' hK' ((DerivedCategory.homologyFunctor _ i).map_isZero h₀))
  intro x hx
  by_contra hxC
  exact Set.notMem_empty (⟨x, hxC⟩ : f ⁻¹ᵁ V)
    (((derivedSupp_derivedPullback_of_isOpenImmersion _ K).symm.trans h₁).subset hx)

end AlgebraicGeometry.Scheme.Modules
