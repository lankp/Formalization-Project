/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RelativeDimension/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic

/-!
# Relative dimension under base change

## Main results

* `Algebra.IsPushout.relativeDimensionAt_comap_eq`: let `S` be an `R`-algebra of finite type and
  `S' = R' ⊗_R S`. For a prime `𝔮'` of `S'` over `𝔮` in `S`, `dim_{𝔮'}(S'/R') = dim_𝔮(S/R)`.

## References

* [Stacks Project, Tag 00QI](https://stacks.math.columbia.edu/tag/00QI)
-/

@[expose] public section

section

namespace DCAG.RelativeDimension.BaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section Fibre

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (𝔭 : PrimeSpectrum R)

/-- The prime of `S` that `PrimeSpectrum.preimageHomeomorphFiber` places below a prime `q` of the
fibre ring `κ(𝔭) ⊗_R S` is the contraction of `q` along `S → κ(𝔭) ⊗_R S`. -/
private theorem coe_preimageHomeomorphFiber_symm_apply
    (q : PrimeSpectrum (𝔭.asIdeal.Fiber S)) :
    ((PrimeSpectrum.preimageHomeomorphFiber R S 𝔭).symm q : PrimeSpectrum S) =
      PrimeSpectrum.comap (algebraMap S (𝔭.asIdeal.Fiber S)) q :=
  rfl

/-- Every prime `𝔮` of `S` lying over `𝔭` is the contraction of a prime of the fibre ring
`κ(𝔭) ⊗_R S` along `S → κ(𝔭) ⊗_R S`. -/
private theorem exists_fiber_point (𝔮 : PrimeSpectrum S)
    (h : PrimeSpectrum.comap (algebraMap R S) 𝔮 = 𝔭) :
    ∃ q : PrimeSpectrum (𝔭.asIdeal.Fiber S),
      PrimeSpectrum.comap (algebraMap S (𝔭.asIdeal.Fiber S)) q = 𝔮 := by
  subst h
  refine ⟨PrimeSpectrum.preimageHomeomorphFiber R S _ ⟨𝔮, rfl⟩, ?_⟩
  rw [← coe_preimageHomeomorphFiber_symm_apply, Homeomorph.symm_apply_apply]


end Fibre

/-- Let `S' = R' ⊗_R S` and let `𝔭'` be a prime of `R'` over `𝔭`. Then `κ(𝔭') ⊗_{R'} S'` is the base
change of `κ(𝔭) ⊗_R S` along `κ(𝔭) → κ(𝔭')`, compatibly with `S → S'`. -/
private theorem exists_isPushout_fiber (R S R' S' : Type*) [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra S S'] [Algebra R S']
    [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R S R' S']
    (𝔭 : Ideal R) [𝔭.IsPrime] (𝔭' : Ideal R') [𝔭'.IsPrime] (h : 𝔭 = 𝔭'.comap (algebraMap R R')) :
    ∃ (_ : Algebra 𝔭.ResidueField 𝔭'.ResidueField) (_ : Algebra (𝔭.Fiber S) (𝔭'.Fiber S'))
      (_ : IsScalarTower 𝔭.ResidueField (𝔭.Fiber S) (𝔭'.Fiber S')),
      Algebra.IsPushout 𝔭.ResidueField 𝔭'.ResidueField (𝔭.Fiber S) (𝔭'.Fiber S') ∧
        (algebraMap (𝔭.Fiber S) (𝔭'.Fiber S')).comp (algebraMap S (𝔭.Fiber S)) =
          (algebraMap S' (𝔭'.Fiber S')).comp (algebraMap S S') := by
  let _ : Algebra 𝔭.ResidueField 𝔭'.ResidueField :=
    (Ideal.ResidueField.map 𝔭 𝔭' (algebraMap R R') h).toAlgebra
  have : IsScalarTower R 𝔭.ResidueField 𝔭'.ResidueField := .of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra, Ideal.ResidueField.map_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  let _ : Algebra S (𝔭'.Fiber S') :=
    ((algebraMap S' (𝔭'.Fiber S')).comp (algebraMap S S')).toAlgebra
  have : IsScalarTower S S' (𝔭'.Fiber S') := .of_algebraMap_eq' rfl
  have : IsScalarTower R S' (𝔭'.Fiber S') := .to₁₃₄ R R' S' _
  have : IsScalarTower R S (𝔭'.Fiber S') := .to₁₂₄ R S S' _
  let ψ : 𝔭.Fiber S →ₐ[R] 𝔭'.Fiber S' :=
    Algebra.pushoutDesc (R := R) (S := 𝔭.ResidueField) (R' := S) (𝔭.Fiber S)
      (IsScalarTower.toAlgHom R 𝔭.ResidueField _) (IsScalarTower.toAlgHom R S _)
      fun _ _ ↦ mul_comm _ _
  let _ : Algebra (𝔭.Fiber S) (𝔭'.Fiber S') := ψ.toRingHom.toAlgebra
  have : IsScalarTower R (𝔭.Fiber S) (𝔭'.Fiber S') := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  have : IsScalarTower 𝔭.ResidueField (𝔭.Fiber S) (𝔭'.Fiber S') :=
    .of_algebraMap_eq fun x ↦ (Algebra.pushoutDesc_left (𝔭.Fiber S)
      (IsScalarTower.toAlgHom R 𝔭.ResidueField _) (IsScalarTower.toAlgHom R S _)
        (fun _ _ ↦ mul_comm _ _) x).symm
  have : IsScalarTower S (𝔭.Fiber S) (𝔭'.Fiber S') :=
    .of_algebraMap_eq fun x ↦ (Algebra.pushoutDesc_right (𝔭.Fiber S)
      (IsScalarTower.toAlgHom R 𝔭.ResidueField _) (IsScalarTower.toAlgHom R S _)
        (fun _ _ ↦ mul_comm _ _) x).symm
  have : Algebra.IsPushout R R' S S' := .symm inferInstance
  refine ⟨_, _, inferInstance, ?_, (IsScalarTower.algebraMap_eq S (𝔭.Fiber S) (𝔭'.Fiber S')).symm⟩
  exact (Algebra.IsPushout.comp_iff R 𝔭.ResidueField (T := 𝔭'.ResidueField) S (𝔭.Fiber S)
    (T' := 𝔭'.Fiber S')).mp ((Algebra.IsPushout.comp_iff R R' (T := 𝔭'.ResidueField) S S'
      (T' := 𝔭'.Fiber S')).mpr inferInstance)

/-- Let `S' = R' ⊗_R S` with `S` of finite type over `R`, let `𝔭'` be a prime of `R'` over `𝔭` and
`q'` a prime of `κ(𝔭') ⊗_{R'} S'` over the prime `𝔮'` of `S'`. There is a prime `q` of `κ(𝔭) ⊗_R S`
over `𝔮' ∩ S` at which `Spec (κ(𝔭) ⊗_R S)` has the dimension of `Spec (κ(𝔭') ⊗_{R'} S')` at `q'`. -/
private theorem exists_fiber_point_topologicalKrullDimAt_eq (R S R' S' : Type*) [CommRing R]
    [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R']
    [Algebra R' S'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S']
    [IsScalarTower R S S'] [Algebra.IsPushout R S R' S'] [Algebra.FiniteType R S]
    (𝔭 : PrimeSpectrum R) (𝔭' : PrimeSpectrum R')
    (h𝔭 : 𝔭.asIdeal = 𝔭'.asIdeal.comap (algebraMap R R'))
    (𝔮' : PrimeSpectrum S') (q' : PrimeSpectrum (𝔭'.asIdeal.Fiber S'))
    (hq' : PrimeSpectrum.comap (algebraMap S' (𝔭'.asIdeal.Fiber S')) q' = 𝔮') :
    ∃ q : PrimeSpectrum (𝔭.asIdeal.Fiber S),
      PrimeSpectrum.comap (algebraMap S (𝔭.asIdeal.Fiber S)) q =
          PrimeSpectrum.comap (algebraMap S S') 𝔮' ∧
        topologicalKrullDimAt (PrimeSpectrum (𝔭.asIdeal.Fiber S)) q =
          topologicalKrullDimAt (PrimeSpectrum (𝔭'.asIdeal.Fiber S')) q' := by
  obtain ⟨_, _, _, _, h⟩ := exists_isPushout_fiber R S R' S' 𝔭.asIdeal 𝔭'.asIdeal h𝔭
  refine ⟨PrimeSpectrum.comap (algebraMap (𝔭.asIdeal.Fiber S) (𝔭'.asIdeal.Fiber S')) q', ?_,
    Algebra.IsPushout.topologicalKrullDimAt_comap_eq 𝔭.asIdeal.ResidueField 𝔭'.asIdeal.ResidueField
      (𝔭.asIdeal.Fiber S) (𝔭'.asIdeal.Fiber S') q'⟩
  rw [← PrimeSpectrum.comap_comp_apply, h, PrimeSpectrum.comap_comp_apply, hq']

/-- **Stacks 00QI.** Let `S` be an `R`-algebra of finite type, `R → R'` a ring map and
`S' = R' ⊗_R S`. For every prime `𝔮'` of `S'` with image `𝔮` in `Spec S`,
`dim_{𝔮'}(S'/R') = dim_𝔮(S/R)`. -/
@[stacks 00QI]
theorem _root_.Algebra.IsPushout.relativeDimensionAt_comap_eq (R S R' S' : Type*)
    [CommRing R]
    [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R' S']
    [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
    [Algebra.IsPushout R S R' S'] [Algebra.FiniteType R S] (𝔮' : PrimeSpectrum S') :
    Algebra.relativeDimensionAt R (PrimeSpectrum.comap (algebraMap S S') 𝔮').asIdeal =
      Algebra.relativeDimensionAt R' 𝔮'.asIdeal := by
  generalize h𝔭' : PrimeSpectrum.comap (algebraMap R' S') 𝔮' = 𝔭'
  have h𝔭 : PrimeSpectrum.comap (algebraMap R S) (PrimeSpectrum.comap (algebraMap S S') 𝔮') =
      PrimeSpectrum.comap (algebraMap R R') 𝔭' := by
    rw [← h𝔭', ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  obtain ⟨q', hq'⟩ := exists_fiber_point R' S' 𝔭' 𝔮' h𝔭'
  obtain ⟨q, hq, hdim⟩ := exists_fiber_point_topologicalKrullDimAt_eq R S R' S'
    (PrimeSpectrum.comap (algebraMap R R') 𝔭') 𝔭' rfl 𝔮' q' hq'
  rw [Algebra.relativeDimensionAt_eq_topologicalKrullDimAt _ _ (congrArg PrimeSpectrum.asIdeal h𝔭)
      q.asIdeal (congrArg PrimeSpectrum.asIdeal hq),
    Algebra.relativeDimensionAt_eq_topologicalKrullDimAt _ _ (congrArg PrimeSpectrum.asIdeal h𝔭')
      q'.asIdeal (congrArg PrimeSpectrum.asIdeal hq'), hdim]

end DCAG.RelativeDimension.BaseChange

end

/-! ### Relative dimension under base change, for a pushout square -/
