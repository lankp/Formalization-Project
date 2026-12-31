/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ProjectiveOfIntegralFibresCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import SchemeTheory.MoreOnFlatness.Flat.ProjectiveOfFlatOverComplete

/-!
# Flat algebras with geometrically integral fibres over an adic completion

Let $A$ be a Noetherian ring, let $C$ be a flat $A$-algebra of finite type with geometrically
integral fibres and let $I$ be a nonzero ideal of $A$. If $C$ is projective over all quotients of
$A$ by nonzero ideals, then it is projective over the $I$-adic completion $\hat A$.

## Main results

* `AdicCompletion.surjective_algebraMap_quotient_map`,
  `AdicCompletion.le_ker_algebraMap_quotient_map`: the map $A → \hat A / I \hat A$ is surjective and
  its kernel contains $I$
* `AdicCompletion.smul_top_ne_top_of_le`: a proper ideal containing $I$ generates a proper ideal of
  $\hat A$
* `Module.Projective.tensorProduct_adicCompletion`: the base change $\hat A ⊗_A C$ is projective

## References

* [Stacks Project, Tag 05FS](https://stacks.math.columbia.edu/tag/05FS)
* [Stacks Project, Tag 05DP](https://stacks.math.columbia.edu/tag/05DP)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

open scoped TensorProduct

universe u

namespace AdicCompletion

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- The map from `A` to the reduction modulo `I` of its `I`-adic completion is surjective. -/
theorem surjective_algebraMap_quotient_map (hI : I.FG) :
    Function.Surjective
      (algebraMap A (AdicCompletion I A ⧸ I.map (algebraMap A (AdicCompletion I A)))) := by
  intro d
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalOneₐ I x)
  refine ⟨a, ?_⟩
  rw [IsScalarTower.algebraMap_apply A (AdicCompletion I A) _]
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr ?_
  rw [← ker_evalOneₐ_eq_map I hI, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, show evalOneₐ I (algebraMap A (AdicCompletion I A) a)
      = Ideal.Quotient.mk I a from rfl, ha, sub_self]

/-- The kernel of the map from `A` to the reduction modulo `I` of its `I`-adic completion contains
`I`. -/
theorem le_ker_algebraMap_quotient_map :
    I ≤ RingHom.ker
      (algebraMap A (AdicCompletion I A ⧸ I.map (algebraMap A (AdicCompletion I A)))) := by
  intro a ha
  rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A (AdicCompletion I A) _,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ ha

/-- A proper ideal of `A` containing `I` generates a proper ideal of the `I`-adic completion. -/
theorem smul_top_ne_top_of_le {m : Ideal A} (hm : m ≠ ⊤) (hIm : I ≤ m) :
    m • (⊤ : Submodule A (AdicCompletion I A)) ≠ ⊤ := by
  intro hc
  have hmap : m • (⊤ : Submodule A (A ⧸ I)) = ⊤ := by
    have := congrArg (Submodule.map (evalOneₐ I).toLinearMap) hc
    rwa [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr
      (evalOneₐ_surjective I)] at this
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff,
    Ideal.Quotient.algebraMap_eq] at hmap
  refine hm (top_unique ?_)
  have hcm := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective m
  rw [Ideal.mk_ker, sup_eq_left.mpr hIm] at hcm
  rw [← hcm, hmap]
  exact le_top

end AdicCompletion

/-- Let `A` be a Noetherian ring, let `C` be a flat `A`-algebra of finite type with geometrically
integral fibres and let `I` be a nonzero ideal of `A`. If `D ⊗[A] C` is projective over `D` for
every quotient `D` of `A` by a nonzero ideal, then the base change of `C` to the `I`-adic completion
of `A` is projective. -/
theorem Module.Projective.tensorProduct_adicCompletion (A C : Type u) [CommRing A] [CommRing C]
    [Algebra A C] [IsNoetherianRing A] [Algebra.FiniteType A C] [Module.Flat A C]
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap A C)))) (I : Ideal A) (hI : I ≠ ⊥)
    (hquot : ∀ (D : Type u) [CommRing D] [Algebra A D],
      Function.Surjective (algebraMap A D) → RingHom.ker (algebraMap A D) ≠ ⊥ →
      Module.Projective D (D ⊗[A] C)) :
    Module.Projective (AdicCompletion I A) (AdicCompletion I A ⊗[A] C) := by
  have hIfg : I.FG := I.fg_of_isNoetherianRing
  set Ac := AdicCompletion I A with hAc
  set J := I.map (algebraMap A Ac) with hJ
  have : IsAdicComplete J Ac := AdicCompletion.isAdicComplete_self I hIfg
  have hker : RingHom.ker (algebraMap A (Ac ⧸ J)) ≠ ⊥ := fun hc =>
    hI (le_bot_iff.mp (hc ▸ AdicCompletion.le_ker_algebraMap_quotient_map I))
  have hD := hquot (Ac ⧸ J) (AdicCompletion.surjective_algebraMap_quotient_map I hIfg) hker
  have h5 : Module.Projective (Ac ⧸ J) ((Ac ⊗[A] C) ⧸ J • (⊤ : Submodule Ac (Ac ⊗[A] C))) :=
    have := hD
    Module.Projective.of_equiv
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange A Ac (Ac ⧸ J) (Ac ⧸ J) C).symm.trans
        (TensorProduct.quotTensorEquivQuotSMulBase Ac (Ac ⊗[A] C) J))
  have h6 := (h.baseChange_algebraMap Ac).map_sup_ne_top J (IsAdicComplete.le_jacobson_bot J)
  exact projective_of_flat_of_projective_quotient_of_associatedPrimes Ac (Ac ⊗[A] C) J
    (Ac ⊗[A] C) h5 h6

end
