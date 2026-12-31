/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/RelativeHomothetySelfExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.RelativeHomothety

/-!
# Self-extensions if the homothety is an isomorphism

Let `A` be a commutative ring and `K` an object of `D(A)` for which the homothety `A ⟶ RHom_A(K, K)`
is an isomorphism. Then `A = End(K)`, and `Hom(K, K⟦n⟧) = 0` for `n ≠ 0`.

## Main results

* `Dualizing.bijective_smul_id_of_isIso_relativeHomothety`: the endomorphisms are the scalars.
* `Dualizing.subsingleton_shift_of_isIso_relativeHomothety`: the other self-extensions vanish.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Dualizing

open DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

universe u

noncomputable section

variable (A : Type u) [CommRing A]

/-- The endomorphisms of the module `A` in degree zero are the scalars. -/
private theorem bijective_smul_id_single :
    Function.Bijective (fun a : A ↦ a • 𝟙 ((DerivedCategory.singleFunctor
      (ModuleCat.{u} A) 0).obj (ModuleCat.of A (ULift.{0} A)))) := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  have h₁ : Function.Bijective (fun a : A ↦ a • 𝟙 (ModuleCat.of A (ULift.{0} A))) := by
    constructor
    · intro a b h
      simpa using congrArg ULift.down (ConcreteCategory.congr_hom h (ULift.up 1))
    · intro f
      refine ⟨(f (ULift.up 1)).down, ModuleCat.hom_ext (LinearMap.ext fun ⟨x⟩ ↦ ?_)⟩
      have hx : (ULift.up x : ULift.{0} A) = x • ULift.up 1 := by ext; simp
      simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
        id_eq]
      rw [hx, map_smul]
      ext
      simp [mul_comm]
  have h₂ : Function.Bijective
      (S.map (X := ModuleCat.of A (ULift.{0} A)) (Y := ModuleCat.of A (ULift.{0} A))) :=
    ⟨S.map_injective, S.map_surjective⟩
  convert h₂.comp h₁ using 1
  ext a
  simp [S, Functor.map_smul]

/-- The endomorphisms of the unit of the derived tensor product are the scalars. -/
private theorem bijective_smul_id_derivedTensorUnit :
    Function.Bijective (fun a : A ↦ a • 𝟙 (derivedTensorUnit.{u, 0} A)) := by
  let e := ExtComparison.unitIsoSingle.{u, 0} A
  convert (Iso.homCongr e.symm e.symm).bijective.comp (bijective_smul_id_single A) using 1
  ext a
  simp [Iso.homCongr, Linear.smul_comp, Linear.comp_smul]

/-- The homothety `A ⟶ RHom_A(K, K)` corresponds to the identity of `K`. -/
private theorem homZeroEquivOverRing_relativeHomothety (K : DerivedCategory (ModuleCat.{u} A)) :
    ExtComparison.homZeroEquivOverRing.{u, 0} A K K (relativeHomothety A K) = 𝟙 K := by
  simp [ExtComparison.homZeroEquivOverRing, relativeHomothety, derivedHomothety]

/-- If the homothety `A ⟶ RHom_A(K, K)` is an isomorphism, the endomorphisms of `K` are the scalars.
-/
theorem bijective_smul_id_of_isIso_relativeHomothety (K : DerivedCategory (ModuleCat.{u} A))
    [IsIso (relativeHomothety A K)] :
    Function.Bijective (fun a : A ↦ a • 𝟙 K) := by
  let e₁ := ExtComparison.homZeroEquivOverRing.{u, 0} A K K
  have key : (fun a : A ↦ a • 𝟙 K) =
      e₁ ∘ (fun g ↦ g ≫ relativeHomothety A K) ∘
        (fun a : A ↦ a • 𝟙 (derivedTensorUnit.{u, 0} A)) := by
    ext a
    simp only [Function.comp_apply, Linear.smul_comp, Category.id_comp]
    rw [ExtComparison.homZeroEquivOverRing_map_smul, homZeroEquivOverRing_relativeHomothety]
  rw [key]
  refine e₁.bijective.comp (Function.Bijective.comp ?_ (bijective_smul_id_derivedTensorUnit A))
  convert (Iso.homCongr (Iso.refl (derivedTensorUnit.{u, 0} A))
    (asIso (relativeHomothety A K))).bijective using 1
  ext g
  simp [Iso.homCongr]

/-- If the homothety `A ⟶ RHom_A(K, K)` is an isomorphism, then `Hom(K, K⟦n⟧) = 0` for `n ≠ 0`. -/
theorem subsingleton_shift_of_isIso_relativeHomothety (K : DerivedCategory (ModuleCat.{u} A))
    [IsIso (relativeHomothety A K)] (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (K ⟶ K⟦n⟧) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) n
  have hU : IsZero (H.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
      (ModuleCat.of A (ULift.{0} A)))) := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact DerivedCategory.isZero_of_isGE _ 0 n h
    · exact DerivedCategory.isZero_of_isLE _ 0 n h
  have hRHom : IsZero (H.obj ((derivedHomAdjunctionOverRing.{u, 0} A).hom.obj
      (Opposite.op K, K))) :=
    hU.of_iso (H.mapIso ((asIso (relativeHomothety A K)).symm ≪≫
      ExtComparison.unitIsoSingle.{u, 0} A))
  exact ModuleCat.subsingleton_of_isZero (((ModuleCat.uliftFunctor.{u + 1, u} A).map_isZero
    hRHom).of_iso ((ExtComparison.extCohomologyComparisonIso.{u, 0} A K n).app (Opposite.op K)))

end

end Dualizing
