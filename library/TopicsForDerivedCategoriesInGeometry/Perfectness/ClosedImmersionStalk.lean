/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Localization.EssSurj
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.FlatDescent
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular

/-!
# Perfect direct images from a regular affine space, after localization

Let `T` be an affine Noetherian scheme and `i : Z ⟶ T` a finitely presented morphism from a regular
affine space with `Ri_*𝒪_Z` perfect.  Then `Ri_*` maps `Dᵇ_coh(Z)` into `Perf(T)`, and the same
holds for the base change of `i` along `Spec 𝒪_{T,p} ⟶ T`.

## Main results

* `DCAG.Perfectness.perf_push_of_dbCoh_of_isRegularSpace`: the statement over `T`.
* `DCAG.Perfectness.perf_push_of_dbCoh_of_isPullback_stalkHom`: the statement over
  `Spec 𝒪_{T,p}`.

## References

* [GL26b], proof of Lemma 5.6
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

namespace DCAG.Perfectness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `i : Z ⟶ Y` be a morphism from a regular affine space with `Ri_*𝒪_Z` perfect.  Then `Ri_*E`
is perfect for every `E ∈ Dᵇ_coh(Z)`: the structure sheaf finitely builds `Dᵇ_coh(Z)`
([GL26b, Example 2.1]). -/
theorem perf_push_of_dbCoh_of_isRegularSpace {Z Y : AlgebraicSpaces B S hS} (i : Z ⟶ Y)
    (hZ : IsAffineSpace B S hS Z.1) (hreg : IsRegularSpace Z)
    (h : Perf Y ((push i).obj (IntegralTransform.structureObj Z))) {E : D B S hS Z}
    (hE : DbCoh Z E) :
    Perf Y ((push i).obj E) := by
  have : (Perf Y).IsStableUnderRetracts := perfectProperty_isStableUnderRetracts Y
  have : (Perf Y).IsTriangulated := perfectProperty_isTriangulated Y
  rw [← triangEnvelope_structureObj_eq_dbCoh hZ hreg] at hE
  have : ((Perf Y).inverseImage (push i)).IsStableUnderRetracts :=
    ⟨fun r hr ↦ (Perf Y).prop_of_retract (r.map (push i)) hr⟩
  have hle : (ObjectProperty.singleton (IntegralTransform.structureObj Z)).triangEnvelope ≤
      (Perf Y).inverseImage (push i) :=
    (ObjectProperty.triangEnvelope_le_iff _).2 (ObjectProperty.singleton_le_iff.2 h)
  exact hle _ hE

/-- Let `T` be an affine Noetherian scheme, `p` a point of `T`, and `i : Z ⟶ T` a finitely presented
morphism from a regular affine space with `Ri_*𝒪_Z` perfect.  Let `i' : Z' ⟶ Spec 𝒪_{T,p}` be the
base change of `i`.  Then `Ri'_*F` is perfect for every `F ∈ Dᵇ_coh(Z')`: `F` is the restriction of
an object of `Dᵇ_coh(Z)` ([Lan26g, Lemma 4.8]), and direct image commutes with the flat base change
`Spec 𝒪_{T,p} ⟶ T`. -/
theorem perf_push_of_dbCoh_of_isPullback_stalkHom
    (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (p : (BigFppfOver.toScheme B S hS).obj T) {Z Z' : AlgebraicSpaces B S hS}
    {i : Z ⟶ Space.yonedaSpace B S hS T} {g : Z' ⟶ Z}
    {i' : Z' ⟶ Space.yonedaSpace B S hS (stalkObject T p)}
    (sq : IsPullback g i' i (stalkHom T p)) (hi : IsFinitePresentation B S hS i.hom)
    (hZaff : IsAffineSpace B S hS Z.1) (hreg : IsRegularSpace Z)
    (h : Perf _ ((push i).obj (IntegralTransform.structureObj Z))) {F : D B S hS Z'}
    (hF : DbCoh Z' F) :
    Perf _ ((push i').obj F) := by
  obtain ⟨A, ⟨e⟩⟩ :=
    (essSurj_pullDbCoh_of_isPullback_stalkHom T p sq hi).mem_essImage ⟨F, hF⟩
  have hβ := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq hi.2.1 hi.2.2
    (TorIndependent.symm B S hS (torIndependent_of_isFlat_left (stalkHom T p) i
      (isFlat_stalkHom T p))) A.obj A.property.1.2
  exact RingedSite.IsPerfect.of_iso _
    (DCAG.Perfectness.perf_pull (stalkHom T p)
      (perf_push_of_dbCoh_of_isRegularSpace i hZaff hreg h A.property))
    (@asIso _ _ _ _ _ hβ ≪≫ (push i').mapIso ((ObjectProperty.ι _).mapIso e))

end DCAG.Perfectness
