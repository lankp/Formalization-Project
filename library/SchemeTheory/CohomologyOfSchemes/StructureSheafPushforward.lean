/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/StructureSheafPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import SchemeTheory.CohomologyOfSchemes.DegreeZero
public import SchemeTheory.CohomologyOfSchemes.KoszulTopDegree
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.Proper
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.StructureSheaf

/-!
# The direct image of the structure sheaf of projective space

For the structure morphism `f : ℙⁿ_S ⟶ S` over a scheme `S` the homomorphism `𝒪_S ⟶ f_* 𝒪` is an
isomorphism.

## Main definitions

* `pushforwardUnitIso`: the isomorphism `f_* 𝒪 ≅ 𝒪_S`.
* `pushZeroTwistIso`: the isomorphism `R⁰f_* 𝒪(0) ≅ 𝒪_S`.

## Main results

* `isIso_unitToPushforwardUnit_projectiveSpaceOver`: the homomorphism `𝒪_S ⟶ f_* 𝒪` is an
  isomorphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XW
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver twistZeroIsoUnit)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] HasDerivedCategory.standard

/-- The homomorphism of sheaves of rings `𝒪_S ⟶ f_* 𝒪` for `f : ℙⁿ_S ⟶ S` is an isomorphism. -/
theorem isIso_c_structureMorphism_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    IsIso (projectiveSpaceOver n S ↘ S).c :=
  DCAG.AlgebraicGeometry.isIso_c_of_isIso_app_basicOpen (projectiveSpaceOver n S ↘ S)
    (fun V : S.affineOpens ↦ (V : S.Opens)) (fun V ↦ V.2) (iSup_affineOpens_eq_top S)
    fun V r ↦ isIso_app_structureMorphism_projectiveSpaceOver n S (V.2.basicOpen r)

/-- The homomorphism of modules `𝒪_S ⟶ f_* 𝒪` for `f : ℙⁿ_S ⟶ S` is an isomorphism. -/
theorem isIso_unitToPushforwardUnit_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    IsIso (Scheme.Modules.unitToPushforwardUnit (projectiveSpaceOver n S ↘ S)) :=
  (AlgebraicGeometry.Scheme.Hom.isIso_c_iff_isIso_unitToPushforwardObjUnit
    (projectiveSpaceOver n S ↘ S)).1 (isIso_c_structureMorphism_projectiveSpaceOver n S)

/-- The isomorphism `f_* 𝒪 ≅ 𝒪_S` for `f : ℙⁿ_S ⟶ S`. -/
def pushforwardUnitIso (n : ℕ) (S : Scheme.{u}) :
    (Scheme.Modules.pushforward (projectiveSpaceOver n S ↘ S)).obj
        (Scheme.unitModule (projectiveSpaceOver n S)) ≅ Scheme.unitModule S :=
  (@asIso _ _ _ _ _ (isIso_unitToPushforwardUnit_projectiveSpaceOver n S)).symm

/-- The isomorphism `R⁰f_* 𝒪(0) ≅ 𝒪_S` for `f : ℙⁿ_S ⟶ S`. -/
def pushZeroTwistIso (m : ℕ) (S : Scheme.{u}) :
    (push m S 0).obj (twistOver (m + 1) S 0) ≅ Scheme.unitModule S :=
  (DCAG.AlgebraicGeometry.DerivedPushforward.pushforwardRightDerivedZeroIso
      (projectiveSpaceOver (m + 1) S ↘ S)).app (twistOver (m + 1) S 0) ≪≫
    (Scheme.Modules.pushforward (projectiveSpaceOver (m + 1) S ↘ S)).mapIso
      (twistZeroIsoUnit (m + 1) S) ≪≫
    pushforwardUnitIso (m + 1) S

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
