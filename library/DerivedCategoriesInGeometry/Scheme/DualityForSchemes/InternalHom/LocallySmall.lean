/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/InternalHom/LocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeSheafPseudoCoherentHomQuasicoherent
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.PerfectLift
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryTargetNaturality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHom.HomComplexTilde
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHom.PerfectSource
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import SchemeTheory.Schemes.InternalHomTilde.Basic
public import SchemeTheory.Schemes.Modules.AffineInternalHom
public import SchemeTheory.Schemes.Modules.TildeExactness
public import Preliminaries.Categories.IsoNaturality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparisonNaturality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
import all DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePseudoCoherentHomQuasicoherent

/-!
# The derived internal Hom at the locally small model

For a scheme `X`, the derived internal Hom `R𝓗om_{𝒪_X}(P, -)` of [Stacks, Tag 08DH] is
constructed at `CategoryTheory.HasDerivedCategory.standard`
(`DCAG.SheafOfModules.derivedSheafHom`). This file reads it at the locally small model
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` of `D(𝒪_X)`, where the compact generation
of `D_QCoh(𝒪_X)` is available, by conjugating with the comparison of the two models, which is the
identity on objects.

## Main definitions

* `DCAG.Duality.InternalHom.derivedSheafHom`: `R𝓗om_{𝒪_X}(P, -) : D(𝒪_X) ⥤ D(𝒪_X)` at the
  locally small model.

## Main results

* `DCAG.Duality.InternalHom.isZero_derivedRestrict_derivedSheafHom`: if `E|_U = 0` for an open
  immersion `j : U ⟶ X`, then `R𝓗om(P, E)|_U = 0`. This is the consequence of
  [Stacks, Tag 08DL] (the derived internal Hom commutes with restriction to opens) that the proof
  of [Stacks, Tag 0A9C] uses.
* `DCAG.Duality.InternalHom.isQuasicoherent_homology_derivedSheafHom_of_isPseudoCoherent`:
  part (1) of [Stacks, Tag 0A6H] at the locally small model: for `P` pseudo-coherent and `E` in
  `D⁺_QCoh(𝒪_X)` the cohomology sheaves of `R𝓗om(P, E)` are quasi-coherent.

## Implementation notes

Perfectness, pseudo-coherence, quasi-coherence of cohomology and vanishing of stalks of
cohomology do not depend on the model
(`Scheme/DerivedCategoriesOfSchemes/PerfectApproximation/LocallySmall.lean`), so the
statements are transported from the standard model object by object.
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.PerfectApproximation

universe u

namespace DCAG.Duality.InternalHom

open DCAG.Duality.OpenImmersion (derivedRestrict)

variable {X : Scheme.{u}}

/-- The derived internal Hom of the standard model, as a bifunctor on its derived category. -/
abbrev standardSheafHom (X : Scheme.{u}) :
    (@DerivedCategory X.Modules _ _ (standardModel X))ᵒᵖ ⥤
      @DerivedCategory X.Modules _ _ (standardModel X) ⥤
        @DerivedCategory X.Modules _ _ (standardModel X) :=
  letI := standardModel X
  DCAG.SheafOfModules.derivedSheafHom X.sheaf

section StandardTensor

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived tensor product of the standard model, as a bifunctor on its derived category. -/
abbrev standardTensor (X : Scheme.{u}) :
    @DerivedCategory X.Modules _ _ (standardModel X) ⥤
      @DerivedCategory X.Modules _ _ (standardModel X) ⥤
        @DerivedCategory X.Modules _ _ (standardModel X) :=
  DCAG.SheafOfModules.derivedTensorProductFunctor (DCAG.SheafOfModules.ringedSite X.sheaf)

/-- [Stacks, Tag 08J8] at the standard model: `- ⊗ᴸ P ⊣ R𝓗om(P, -)`. -/
abbrev standardTensorSheafHomAdjunction (X : Scheme.{u})
    (P : @DerivedCategory X.Modules _ _ (standardModel X)) :
    (standardTensor X).flip.obj P ⊣ (standardSheafHom X).obj (op P) :=
  RingedSite.derivedTensorSheafHomAdjunction (DCAG.SheafOfModules.ringedSite X.sheaf) P

end StandardTensor

/-- **`R𝓗om_{𝒪_X}(P, -)` at the locally small model**: the derived internal Hom out of `P` of
the standard model, conjugated by the comparison of the two models. -/
def derivedSheafHom (P : DerivedCategory X.Modules) :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (DCAG.DerivedModel.schemeModulesComparison X).inverse ⋙
    (standardSheafHom X).obj
      (op ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P)) ⋙
    (DCAG.DerivedModel.schemeModulesComparison X).functor

/-- **[Stacks, Tag 0A6H] part (1) at the locally small model.** For `P` pseudo-coherent and `E`
in `D⁺_QCoh(𝒪_X)`, the cohomology sheaves of `R𝓗om(P, E)` are quasi-coherent. -/
theorem isQuasicoherent_homology_derivedSheafHom_of_isPseudoCoherent
    (P E : DerivedCategory X.Modules) (hP : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) P)
    (hE : DerivedCategoryB.derivedCategoryBPlus (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) E)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj ((derivedSheafHom P).obj E)).IsQuasicoherent
    := by
  have h := AlgebraicGeometry.derivedCategoryB_derivedSheafHom_of_isPseudoCoherent X
    ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P)
    ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj E)
    ((isPseudoCoherent_standard_iff P).2 hP)
    ⟨by
      obtain ⟨n, hn⟩ := hE.1
      exact ⟨n, fun k hk => (isZero_homology_standard_iff E k).2 (hn k hk)⟩,
     fun k => (isQuasicoherent_homology_standard_iff E k).2 (hE.2 k)⟩
  exact (isQuasicoherent_homology_standard_iff _ i).1 (h i)

/-- `- ⊗ᴸ P : D(𝒪_X) ⥤ D(𝒪_X)` at the locally small model, transported from the standard model:
the derived tensor product with `P` of [Stacks, Tag 08J8] conjugated by the comparison of the two
models. -/
def derivedTensorRight (P : DerivedCategory X.Modules) :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (DCAG.DerivedModel.schemeModulesComparison X).inverse ⋙
    (standardTensor X).flip.obj
      ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P) ⋙
    (DCAG.DerivedModel.schemeModulesComparison X).functor

/-- **[Stacks, Tag 08J8] at the locally small model.** For an object `P` of `D(𝒪_X)`, tensoring
with `P` is left adjoint to `R𝓗om(P, -)`: `Hom(I ⊗ᴸ P, E) ≃ Hom(I, R𝓗om(P, E))`, naturally in
`I` and `E`. It is the adjunction of the standard model conjugated by the comparison of the two
models. -/
def derivedTensorSheafHomAdjunction (P : DerivedCategory X.Modules) :
    derivedTensorRight P ⊣ derivedSheafHom P :=
  ((DCAG.DerivedModel.schemeModulesComparison X).symm.toAdjunction.comp
    (standardTensorSheafHomAdjunction X
      ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P))).comp
      (DCAG.DerivedModel.schemeModulesComparison X).toAdjunction

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- At the standard model: the cohomology sheaves of `R𝓗om(P, E)` vanish at the points of an open
`W` at whose points those of `E` vanish. The restriction to `W` of `R𝓗om(P, E)` is
`R𝓗om(P|_W, E|_W)` by [Stacks, Tag 08DL], and `E|_W = 0`. -/
private theorem isZero_stalk_standardSheafHom (W : X.Opens)
    (P E : DerivedCategory (DCAG.SheafOfModules.StructureSheafModules X.sheaf))
    (hE : ∀ (k : ℤ) (v : W.toScheme), IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules k).obj E).val.presheaf) (W.ι v)))
    (i : ℤ) (v : W.toScheme) :
    IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules i).obj
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op P)).obj E)).val.presheaf)
          (W.ι v)) := by
  let _ := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
    (R := X.ringCatSheaf) W
  let _ := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits
    (R := X.ringCatSheaf) W
  refine IsZero.of_iso ?_
    (DCAG.Duality.OpenImmersion.stalkHomologyDerivedRestrictIso W.ι _ i v).symm
  refine (DCAG.Duality.OpenImmersion.isZero_homology_iff_forall_isZero_stalk _ i).1 ?_ v
  refine (DerivedCategory.homologyFunctor _ i).map_isZero ?_
  refine IsZero.of_iso ?_ (DCAG.SheafOfModules.derivedSheafHomSchemeRestrictionIso W P E)
  have hEW : IsZero ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    exact fun k => (DCAG.Duality.OpenImmersion.isZero_homology_iff_forall_isZero_stalk _ k).2
      fun v' => (hE k v').of_iso
        (DCAG.Duality.OpenImmersion.stalkHomologyDerivedRestrictIso W.ι E k v')
  exact (IsZero.iff_id_eq_zero _).2
    (((RingedSite.derivedTensorSheafHomAdjunction
      (DCAG.SheafOfModules.ringedSite W.toScheme.sheaf) _).homEquiv _ _).symm.injective
        (hEW.eq_of_tgt _ _))

end Standard

/-- **The derived internal Hom vanishes where its target does.** For an open immersion
`j : U ⟶ X` and objects `P`, `E` of `D(𝒪_X)` with `E|_U = 0`, also `R𝓗om(P, E)|_U = 0`. On
`W = j(U)` the derived internal Hom commutes with restriction by [Stacks, Tag 08DL], and the
derived internal Hom into zero vanishes. -/
theorem isZero_derivedRestrict_derivedSheafHom {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (P E : DerivedCategory X.Modules) (hE : IsZero ((derivedRestrict j).obj E)) :
    IsZero ((derivedRestrict j).obj ((derivedSheafHom P).obj E)) := by
  refine DCAG.Duality.OpenImmersion.isZero_derivedRestrict_of_isZero_stalk j _ fun i u => ?_
  let W : X.Opens := j.opensRange
  let w : W.toScheme := ⟨j u, ⟨u, rfl⟩⟩
  refine (isZero_stalk_homology_standard_iff ((derivedSheafHom P).obj E) i (W.ι w)).1 ?_
  refine isZero_stalk_standardSheafHom W
    ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P)
    ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj E) (fun k v => ?_) i w
  obtain ⟨u', hu'⟩ := v.2
  have h := DCAG.Duality.OpenImmersion.isZero_stalk_of_isZero_derivedRestrict j E hE k u'
  rw [show j u' = W.ι v from hu'] at h
  exact (isZero_stalk_homology_standard_iff E k _).2 h

/-- **Restriction along an open immersion preserves perfectness, at the standard model.** This is
`DCAG.Duality.CompactPerfect.isPerfect_derivedRestrict` read across the comparison of the two
models, perfectness being independent of the model. -/
theorem isPerfect_restrictFunctor_standard {Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g]
    (K : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    @DCAG.Cohomology.PerfectComplexes.IsPerfect Y.toRingedSpace (standardModel Y)
      (@Functor.mapDerivedCategory X.Modules _ _ (standardModel X) Y.Modules _ _
        (standardModel Y) (Scheme.Modules.restrictFunctor g) _ _ _ |>.obj K) := by
  refine (isPerfect_standard_iff _).2 ?_
  have e := (@DCAG.Injectives.mapDerivedCategoryTargetModelIso Y.Modules _ _ _ X.Modules _ _
      (standardModel X) (Scheme.Modules.restrictFunctor g) _ _ _).app K ≪≫
    (DCAG.Injectives.mapDerivedCategoryModelIso X.Modules
      (Scheme.Modules.restrictFunctor g)).app K
  exact DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso e.symm
    (DCAG.Duality.CompactPerfect.isPerfect_derivedRestrict g K hK)

section StandardPerfect

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Part (2) of [Stacks, Tag 0A6H] on the spectrum of a ring**, at the standard model: for `E`
perfect and `F` with quasi-coherent cohomology, `R𝓗om(E, F)` has quasi-coherent cohomology. Both
are sheafifications, `E ≅ K̃` with `K` perfect ([Stacks, Tag 08EB]) and `F ≅ L̃`
([Stacks, Tag 06Z0]), and `R𝓗om(K̃, L̃) ≅ R Hom_R(K, L)~` by part (3)(b). -/
theorem derivedCategoryB_derivedSheafHom_of_isPerfect_spec (R : CommRingCat.{u})
    (E F : DerivedCategory (Spec R).Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec R).toRingedSpace) E)
    (hF : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj (op E)).obj F) := by
  have hE' : RingedSpace.IsPerfect (X := (Spec R).toRingedSpace) E := hE
  have hEq : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
      E).IsQuasicoherent :=
    isQuasicoherentDerived_of_isPseudoCoherent (Spec R) E hE'.isPseudoCoherent
  obtain ⟨K, ⟨eK⟩⟩ := AlgebraicGeometry.StandardModel.exists_iso_mapDerivedCategory R E hEq
  obtain ⟨L, ⟨eL⟩⟩ := AlgebraicGeometry.StandardModel.exists_iso_mapDerivedCategory R F hF
  have hK : DCAG.Perfect.IsPerfect K :=
    (AlgebraicGeometry.isPerfect_tilde_iff K).1 (hE'.of_iso eK.symm)
  intro n
  have e := (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).mapIso eK.op).app
      ((tilde.functor R).mapDerivedCategory.obj L)).symm ≪≫
    ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj (op E)).mapIso eL
  have h₂ := (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso
      (AlgebraicGeometry.affinePerfectDerivedSheafHomIso R K L hK)).symm
    (AlgebraicGeometry.isQuasicoherent_homology_mapDerivedCategory_obj R
      ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj (op K, L)) n)
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e) h₂

/-- Perfectness travels along restriction along an open immersion, at the standard model. -/
theorem isPerfect_restrictFunctor_mapDerivedCategory {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    [IsOpenImmersion g] (K : DerivedCategory Z.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Z.toRingedSpace) K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace)
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K) :=
  isPerfect_restrictFunctor_standard g K ((isPerfect_standard_iff K).1 hK)

/-- If the cohomology of `B` is quasi-coherent and `B` is the restriction of `A` along an open
immersion, so is the restriction of the cohomology of `A`. -/
private theorem isQuasicoherent_restrictFunctor_homology_of_iso {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    [IsOpenImmersion g] (n : ℤ) {A : DerivedCategory Z.Modules} {B : DerivedCategory Y.Modules}
    (e : (Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj A ≅ B)
    (h : ((DerivedCategory.homologyFunctor Y.Modules n).obj B).IsQuasicoherent) :
    ((Scheme.Modules.restrictFunctor g).obj
      ((DerivedCategory.homologyFunctor Z.Modules n).obj A)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    ((DerivedCategoryB.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor g) n).app _)
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e).symm h)

/-- **Part (2) of [Stacks, Tag 0A6H] on an affine scheme**, at the standard model, transported
along `W.isoSpec.inv` from the case of the spectrum of a ring. -/
theorem derivedCategoryB_derivedSheafHom_of_isPerfect_of_isAffine (W : Scheme.{u})
    [IsAffine W] (E F : DerivedCategory W.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := W.toRingedSpace) E)
    (hF : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent W.ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent W.ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom W.sheaf).obj (op E)).obj F) := by
  have h := derivedCategoryB_derivedSheafHom_of_isPerfect_spec Γ(W, ⊤) _ _
    (isPerfect_restrictFunctor_mapDerivedCategory W.isoSpec.inv E hE)
    (fun n => AlgebraicGeometry.isQuasicoherent_homology_restrictFunctor_mapDerivedCategory
      W.isoSpec.inv hF n)
  intro n
  refine DCAG.Descent.isQuasicoherent_of_restrictFunctor_zariski
    (fun _ : PUnit.{u + 1} => W.isoSpec.inv)
    (by simpa using Scheme.Hom.opensRange_of_isIso W.isoSpec.inv) _ fun _ => ?_
  exact isQuasicoherent_restrictFunctor_homology_of_iso _ n
    (DCAG.SheafOfModules.derivedSheafHomSchemeIsoIso W.isoSpec.inv E F) (h n)

/-- **Part (2) of [Stacks, Tag 0A6H]**, at the standard model: on a scheme `Y`, for `E` perfect and
`F` with quasi-coherent cohomology, `R𝓗om(E, F)` has quasi-coherent cohomology. Both the
hypotheses and the conclusion are local, and on an affine open this is the affine case,
[Stacks, Tag 08DL] identifying the restriction of `R𝓗om(E, F)` with `R𝓗om(E|_U, F|_U)`. -/
theorem derivedCategoryB_derivedSheafHom_of_isPerfect (Y : Scheme.{u})
    (E F : DerivedCategory Y.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) E)
    (hF : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom Y.sheaf).obj (op E)).obj F) := by
  intro n
  refine DCAG.Descent.isQuasicoherent_of_restrictFunctor_zariski
    (fun U : Y.affineOpens => (U : Y.Opens).ι)
    (by simpa only [Scheme.Opens.opensRange_ι] using iSup_affineOpens_eq_top Y) _ fun U => ?_
  let _ := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
    (R := Y.ringCatSheaf) (U : Y.Opens)
  let _ := DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits
    (R := Y.ringCatSheaf) (U : Y.Opens)
  let _ : IsAffine (U : Y.Opens).toScheme := U.2
  have hres := derivedCategoryB_derivedSheafHom_of_isPerfect_of_isAffine
    (U : Y.Opens).toScheme
    ((Scheme.Modules.restrictFunctor (U : Y.Opens).ι).mapDerivedCategory.obj E)
    ((Scheme.Modules.restrictFunctor (U : Y.Opens).ι).mapDerivedCategory.obj F)
    (isPerfect_restrictFunctor_mapDerivedCategory (U : Y.Opens).ι E hE)
    (fun k => AlgebraicGeometry.isQuasicoherent_homology_restrictFunctor_mapDerivedCategory
      (U : Y.Opens).ι hF k)
  exact isQuasicoherent_restrictFunctor_homology_of_iso _ n
    (DCAG.SheafOfModules.derivedSheafHomSchemeRestrictionIso (U : Y.Opens) E F) (hres n)

end StandardPerfect

/-- **[Stacks, Tag 0A6H] part (2) at the locally small model.** For `P` perfect and `E` with
quasi-coherent cohomology, the cohomology sheaves of `R𝓗om(P, E)` are quasi-coherent. -/
theorem isQuasicoherent_homology_derivedSheafHom_of_isPerfect
    (P E : DerivedCategory X.Modules)
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) P)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj ((derivedSheafHom P).obj E)).IsQuasicoherent
    := by
  have h := derivedCategoryB_derivedSheafHom_of_isPerfect X
    ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P)
    ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj E)
    ((isPerfect_standard_iff P).2 hP)
    (fun k => (isQuasicoherent_homology_standard_iff E k).2 (hE k))
  exact (isQuasicoherent_homology_standard_iff _ i).1 (h i)

end DCAG.Duality.InternalHom

end
