/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/StalkBaseChangeComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.InfinitesimalBaseIdealSections
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# The stalk of a direct image and base change

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes, `y ∈ Y` and
`X' = X ×_Y Spec 𝒪_{Y,y}`.  The homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)` is an isomorphism: for an
affine open neighbourhood `U` of `y` both rings are the localization of the functions on `f⁻¹(U)` at
the functions on `U` that do not vanish at `y`.

## Main results

* `isLocalization_stalkBaseChange`: the functions on `X'` as a localization.
* `bijective_stalkBaseChangeRestrictHom`: the isomorphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XJ, 02KH, 02OD
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.FormalFunctions

variable {X Y : Scheme.{u}}

/-- For an affine open neighbourhood `U` of `y` the functions on `X' = X ×_Y Spec 𝒪_{Y,y}` are the
pushout of the functions on `f⁻¹(U)` and on `Spec 𝒪_{Y,y}` over those on `U`. -/
theorem isPushout_appLE_stalkBaseChange (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (y : Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (hy : y ∈ U) :
    IsPushout (f.app U)
      ((Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy))
      ((stalkBaseChangeι f y).appLE (f ⁻¹ᵁ U) ⊤ (top_le_preimage_stalkBaseChangeι f y U hy))
      ((stalkBaseChangeStructure f y).appLE ⊤ ⊤ le_top) := by
  have H : IsPullback (stalkBaseChangeι f y) (stalkBaseChangeStructure f y) f
      (Y.fromSpecStalk y) := IsPullback.of_hasPullback f (Y.fromSpecStalk y)
  have hUST : (⊤ : (Spec (Y.presheaf.stalk y)).Opens) ≤ Y.fromSpecStalk y ⁻¹ᵁ U :=
    le_preimage_fromSpecStalk_of_mem y U hy
  have hUY : (⊤ : (stalkBaseChange f y).Opens) =
      stalkBaseChangeι f y ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ stalkBaseChangeStructure f y ⁻¹ᵁ ⊤ :=
    le_antisymm (le_inf (top_le_preimage_stalkBaseChangeι f y U hy) le_top) le_top
  have : Flat (Y.fromSpecStalk y) := flat_fromSpecStalk Y y
  have h := (isIso_pushoutSection_iff H hUST (le_refl (f ⁻¹ᵁ U)) hUY).mp
    (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hUST le_rfl hUY hU
      (isAffineOpen_top _) (f.isCompact_preimage hU.isCompact)
      (f.isQuasiSeparated_preimage hU.isQuasiSeparated))
  rwa [Scheme.Hom.appLE_eq_app] at h

/-- For an affine open neighbourhood `U` of `y` the functions on `X' = X ×_Y Spec 𝒪_{Y,y}` are the
localization of the functions on `f⁻¹(U)` at the functions on `U` that do not vanish at `y`. -/
theorem isLocalization_stalkBaseChange (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (y : Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (hy : y ∈ U) :
    letI : Algebra Γ(X, f ⁻¹ᵁ U) Γ(stalkBaseChange f y, ⊤) :=
      ((stalkBaseChangeι f y).appLE (f ⁻¹ᵁ U) ⊤
        (top_le_preimage_stalkBaseChangeι f y U hy)).hom.toAlgebra
    IsLocalization ((hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl.map (f.app U).hom)
      Γ(stalkBaseChange f y, ⊤) := by
  have hP := isPushout_appLE_stalkBaseChange f y hU hy
  let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Algebra Γ(Y, U) Γ(Spec (Y.presheaf.stalk y), ⊤) :=
    ((Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy)).hom.toAlgebra
  let : Algebra Γ(X, f ⁻¹ᵁ U) Γ(stalkBaseChange f y, ⊤) :=
    ((stalkBaseChangeι f y).appLE (f ⁻¹ᵁ U) ⊤
      (top_le_preimage_stalkBaseChangeι f y U hy)).hom.toAlgebra
  let : Algebra Γ(Spec (Y.presheaf.stalk y), ⊤) Γ(stalkBaseChange f y, ⊤) :=
    ((stalkBaseChangeStructure f y).appLE ⊤ ⊤ le_top).hom.toAlgebra
  let : Algebra Γ(Y, U) Γ(stalkBaseChange f y, ⊤) :=
    ((algebraMap Γ(X, f ⁻¹ᵁ U) Γ(stalkBaseChange f y, ⊤)).comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(stalkBaseChange f y, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Y, U) Γ(Spec (Y.presheaf.stalk y), ⊤) Γ(stalkBaseChange f y, ⊤) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hP.w)
  have : IsLocalization (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      Γ(Spec (Y.presheaf.stalk y), ⊤) := isLocalization_sections_fromSpecStalk y hU hy
  exact (Algebra.isLocalization_iff_isPushout (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    Γ(Spec (Y.presheaf.stalk y), ⊤)).mpr (CommRingCat.isPushout_iff_isPushout.mp hP)

/-- For a quasi-compact and quasi-separated morphism `f` the homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)`
is bijective. -/
theorem bijective_stalkBaseChangeRestrictHom (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] (y : Y) : Function.Bijective (stalkBaseChangeRestrictHom f y).hom := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let : Algebra Γ(X, f ⁻¹ᵁ U) Γ(stalkBaseChange f y, ⊤) :=
    ((stalkBaseChangeι f y).appLE (f ⁻¹ᵁ U) ⊤
      (top_le_preimage_stalkBaseChangeι f y U hy)).hom.toAlgebra
  let : Algebra Γ(X, f ⁻¹ᵁ U) ((pushforwardStructurePresheaf f).stalk y) :=
    ((pushforwardStructurePresheaf f).germ U y hy).hom.toAlgebra
  let M := (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl.map (f.app U).hom
  have : IsLocalization M Γ(stalkBaseChange f y, ⊤) := isLocalization_stalkBaseChange f y hU hy
  have : IsLocalization M ((pushforwardStructurePresheaf f).stalk y) :=
    hU.isLocalization_pushforwardStalk f hy
  let e := IsLocalization.algEquiv M ((pushforwardStructurePresheaf f).stalk y)
    Γ(stalkBaseChange f y, ⊤)
  have h : (stalkBaseChangeRestrictHom f y).hom = (e : _ →+* _) :=
    IsLocalization.ringHom_ext M (RingHom.ext fun s ↦
      (stalkBaseChangeRestrictHom_germ f y U hy s).trans (e.commutes s).symm)
  rw [h]
  exact e.bijective

/-- For a quasi-compact and quasi-separated morphism `f` the homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)`
is an isomorphism. -/
instance isIso_stalkBaseChangeRestrictHom (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (y : Y) : IsIso (stalkBaseChangeRestrictHom f y) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_stalkBaseChangeRestrictHom f y)

end DCAG.FormalFunctions
