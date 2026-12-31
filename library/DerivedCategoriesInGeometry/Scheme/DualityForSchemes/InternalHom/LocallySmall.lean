/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/InternalHom/LocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.PerfectLift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeSheafPseudoCoherentHomQuasicoherent
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
import all DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePseudoCoherentHomQuasicoherent

/-!
# The derived internal Hom in the locally small model

For a scheme `X` and an object `P` of `D(𝒪_X)`, this file has the functors `- ⊗ᴸ P` and `R𝓗om(P, -)`
on the locally small model of `D(𝒪_X)`, their adjunction, and the quasi-coherence of the cohomology
of `R𝓗om(P, E)` for `P` pseudo-coherent or perfect.  They are obtained from the functors on the
model `HasDerivedCategory.standard` by the equivalence of the two models.

## Main definitions

* `DCAG.Duality.InternalHom.derivedSheafHom`: the functor `R𝓗om(P, -)`.
* `DCAG.Duality.InternalHom.derivedTensorRight`: the functor `- ⊗ᴸ P`.
* `DCAG.Duality.InternalHom.derivedTensorSheafHomAdjunction`: the adjunction `- ⊗ᴸ P ⊣ R𝓗om(P, -)`.

## Main results

* `DCAG.Duality.InternalHom.isQuasicoherent_homology_derivedSheafHom_of_isPseudoCoherent`: for `P`
  pseudo-coherent and `E` in `D⁺_QCoh(𝒪_X)`, the cohomology of `R𝓗om(P, E)` is quasi-coherent.
* `DCAG.Duality.InternalHom.isQuasicoherent_homology_derivedSheafHom_of_isPerfect`: the same for `P`
  perfect and `E` in `D_QCoh(𝒪_X)`.
* `DCAG.Duality.InternalHom.isZero_derivedRestrict_derivedSheafHom`: if `E|_U = 0`, then
  `R𝓗om(P, E)|_U = 0`.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.PerfectApproximation

universe u

namespace DCAG.Duality.InternalHom

open DCAG.Duality.OpenImmersion (derivedRestrict)

variable {X : Scheme.{u}}

/-- The derived internal Hom [Stacks, Tag 08DH] as a bifunctor on the standard model of `D(𝒪_X)`. -/
abbrev standardSheafHom (X : Scheme.{u}) :
    (@DerivedCategory X.Modules _ _ (standardModel X))ᵒᵖ ⥤
      @DerivedCategory X.Modules _ _ (standardModel X) ⥤
        @DerivedCategory X.Modules _ _ (standardModel X) :=
  letI := standardModel X
  DCAG.SheafOfModules.derivedSheafHom X.sheaf

section StandardTensor

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived tensor product as a bifunctor on the standard model of `D(𝒪_X)`. -/
abbrev standardTensor (X : Scheme.{u}) :
    @DerivedCategory X.Modules _ _ (standardModel X) ⥤
      @DerivedCategory X.Modules _ _ (standardModel X) ⥤
        @DerivedCategory X.Modules _ _ (standardModel X) :=
  DCAG.SheafOfModules.derivedTensorProductFunctor (DCAG.SheafOfModules.ringedSite X.sheaf)

/-- The adjunction `- ⊗ᴸ P ⊣ R𝓗om(P, -)` of [Stacks, Tag 08J8] on the standard model. -/
abbrev standardTensorSheafHomAdjunction (X : Scheme.{u})
    (P : @DerivedCategory X.Modules _ _ (standardModel X)) :
    (standardTensor X).flip.obj P ⊣ (standardSheafHom X).obj (op P) :=
  RingedSite.derivedTensorSheafHomAdjunction (DCAG.SheafOfModules.ringedSite X.sheaf) P

end StandardTensor

/-- **The derived internal Hom `R𝓗om(P, -) : D(𝒪_X) ⥤ D(𝒪_X)`** on the locally small model. -/
def derivedSheafHom (P : DerivedCategory X.Modules) :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (DCAG.DerivedModel.schemeModulesComparison X).inverse ⋙
    (standardSheafHom X).obj
      (op ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P)) ⋙
    (DCAG.DerivedModel.schemeModulesComparison X).functor

/-- **The cohomology sheaves of `R𝓗om(P, E)` are quasi-coherent** for `P` pseudo-coherent and `E` in
`D⁺_QCoh(𝒪_X)`.  See also [Stacks, Tag 0A6H (1)]. -/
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
      exact ⟨n, fun k hk ↦ (isZero_homology_standard_iff E k).2 (hn k hk)⟩,
     fun k ↦ (isQuasicoherent_homology_standard_iff E k).2 (hE.2 k)⟩
  exact (isQuasicoherent_homology_standard_iff _ i).1 (h i)

/-- **The derived tensor product `- ⊗ᴸ P : D(𝒪_X) ⥤ D(𝒪_X)`** on the locally small model. -/
def derivedTensorRight (P : DerivedCategory X.Modules) :
    DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (DCAG.DerivedModel.schemeModulesComparison X).inverse ⋙
    (standardTensor X).flip.obj
      ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P) ⋙
    (DCAG.DerivedModel.schemeModulesComparison X).functor

/-- **The adjunction `- ⊗ᴸ P ⊣ R𝓗om(P, -)`** on the locally small model.  See also
[Stacks, Tag 08J8]. -/
def derivedTensorSheafHomAdjunction (P : DerivedCategory X.Modules) :
    derivedTensorRight P ⊣ derivedSheafHom P :=
  ((DCAG.DerivedModel.schemeModulesComparison X).symm.toAdjunction.comp
    (standardTensorSheafHomAdjunction X
      ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P))).comp
      (DCAG.DerivedModel.schemeModulesComparison X).toAdjunction

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- The stalks of the cohomology sheaves of `R𝓗om(P, E)` vanish at the points of an open `W` if
those of `E` do. -/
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
    exact fun k ↦ (DCAG.Duality.OpenImmersion.isZero_homology_iff_forall_isZero_stalk _ k).2
      fun v' ↦ (hE k v').of_iso
        (DCAG.Duality.OpenImmersion.stalkHomologyDerivedRestrictIso W.ι E k v')
  exact (IsZero.iff_id_eq_zero _).2
    (((RingedSite.derivedTensorSheafHomAdjunction
      (DCAG.SheafOfModules.ringedSite W.toScheme.sheaf) _).homEquiv _ _).symm.injective
        (hEW.eq_of_tgt _ _))

end Standard

/-- **If the restriction of `E` along an open immersion is zero, so is that of `R𝓗om(P, E)`.** See
also [Stacks, Tag 08DL]. -/
theorem isZero_derivedRestrict_derivedSheafHom {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (P E : DerivedCategory X.Modules) (hE : IsZero ((derivedRestrict j).obj E)) :
    IsZero ((derivedRestrict j).obj ((derivedSheafHom P).obj E)) := by
  refine DCAG.Duality.OpenImmersion.isZero_derivedRestrict_of_isZero_stalk j _ fun i u ↦ ?_
  let W : X.Opens := j.opensRange
  let w : W.toScheme := ⟨j u, ⟨u, rfl⟩⟩
  refine (isZero_stalk_homology_standard_iff ((derivedSheafHom P).obj E) i (W.ι w)).1 ?_
  refine isZero_stalk_standardSheafHom W
    ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj P)
    ((DCAG.DerivedModel.schemeModulesComparison X).inverse.obj E) (fun k v ↦ ?_) i w
  obtain ⟨u', hu'⟩ := v.2
  have h := DCAG.Duality.OpenImmersion.isZero_stalk_of_isZero_derivedRestrict j E hE k u'
  rw [show j u' = W.ι v from hu'] at h
  exact (isZero_stalk_homology_standard_iff E k _).2 h

/-- The restriction of a perfect complex along an open immersion is perfect; `K` is an object of the
locally small model and its restriction one of the standard model. -/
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

/-- **On the spectrum of a ring, `R𝓗om(E, F)` lies in `D_QCoh`** for `E` perfect and `F` in
`D_QCoh`.  See also [Stacks, Tag 0A6H (2)]. -/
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
  obtain ⟨K, ⟨eK⟩⟩ := AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory R E hEq
  obtain ⟨L, ⟨eL⟩⟩ := AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory R F hF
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

/-- The restriction of a perfect complex along an open immersion is perfect, in the standard
model. -/
theorem isPerfect_restrictFunctor_mapDerivedCategory {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    [IsOpenImmersion g] (K : DerivedCategory Z.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Z.toRingedSpace) K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace)
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K) :=
  isPerfect_restrictFunctor_standard g K ((isPerfect_standard_iff K).1 hK)

/-- If the restriction of `A` along an open immersion is isomorphic to `B`, and `H^n(B)` is
quasi-coherent, then so is the restriction of `H^n(A)`. -/
private theorem isQuasicoherent_restrictFunctor_homology_of_iso {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    [IsOpenImmersion g] (n : ℤ) {A : DerivedCategory Z.Modules} {B : DerivedCategory Y.Modules}
    (e : (Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj A ≅ B)
    (h : ((DerivedCategory.homologyFunctor Y.Modules n).obj B).IsQuasicoherent) :
    ((Scheme.Modules.restrictFunctor g).obj
      ((DerivedCategory.homologyFunctor Z.Modules n).obj A)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor g) n).app
      _)
    ((SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e).symm h)

/-- **On an affine scheme, `R𝓗om(E, F)` lies in `D_QCoh`** for `E` perfect and `F` in `D_QCoh`.  See
also [Stacks, Tag 0A6H (2)]. -/
theorem derivedCategoryB_derivedSheafHom_of_isPerfect_of_isAffine (W : Scheme.{u})
    [IsAffine W] (E F : DerivedCategory W.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := W.toRingedSpace) E)
    (hF : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent W.ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent W.ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom W.sheaf).obj (op E)).obj F) := by
  have h := derivedCategoryB_derivedSheafHom_of_isPerfect_spec Γ(W, ⊤) _ _
    (isPerfect_restrictFunctor_mapDerivedCategory W.isoSpec.inv E hE)
    (fun n ↦ AlgebraicGeometry.isQuasicoherent_homology_restrictFunctor_mapDerivedCategory
      W.isoSpec.inv hF n)
  intro n
  refine DCAG.Descent.isQuasicoherent_of_restrictFunctor_zariski
    (fun _ : PUnit.{u + 1} ↦ W.isoSpec.inv)
    (by simpa using Scheme.Hom.opensRange_of_isIso W.isoSpec.inv) _ fun _ ↦ ?_
  exact isQuasicoherent_restrictFunctor_homology_of_iso _ n
    (DCAG.SheafOfModules.derivedSheafHomSchemeIsoIso W.isoSpec.inv E F) (h n)

/-- **On a scheme, `R𝓗om(E, F)` lies in `D_QCoh`** for `E` perfect and `F` in `D_QCoh`, in the
standard model.  See also [Stacks, Tag 0A6H (2)]. -/
theorem derivedCategoryB_derivedSheafHom_of_isPerfect (Y : Scheme.{u})
    (E F : DerivedCategory Y.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) E)
    (hF : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf) F) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
      (((DCAG.SheafOfModules.derivedSheafHom Y.sheaf).obj (op E)).obj F) := by
  intro n
  refine DCAG.Descent.isQuasicoherent_of_restrictFunctor_zariski
    (fun U : Y.affineOpens ↦ (U : Y.Opens).ι)
    (by simpa only [Scheme.Opens.opensRange_ι] using iSup_affineOpens_eq_top Y) _ fun U ↦ ?_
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
    (fun k ↦ AlgebraicGeometry.isQuasicoherent_homology_restrictFunctor_mapDerivedCategory
      (U : Y.Opens).ι hF k)
  exact isQuasicoherent_restrictFunctor_homology_of_iso _ n
    (DCAG.SheafOfModules.derivedSheafHomSchemeRestrictionIso (U : Y.Opens) E F) (hres n)

end StandardPerfect

/-- **The cohomology sheaves of `R𝓗om(P, E)` are quasi-coherent** for `P` perfect and `E` in
`D_QCoh(𝒪_X)`.  See also [Stacks, Tag 0A6H (2)]. -/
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
    (fun k ↦ (isQuasicoherent_homology_standard_iff E k).2 (hE k))
  exact (isQuasicoherent_homology_standard_iff _ i).1 (h i)

end DCAG.Duality.InternalHom

end
