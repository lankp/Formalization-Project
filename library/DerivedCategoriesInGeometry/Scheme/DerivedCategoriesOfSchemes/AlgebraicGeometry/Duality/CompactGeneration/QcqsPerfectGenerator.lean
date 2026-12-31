/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/QcqsPerfectGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePerfectGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RestrictionOfPerfectObjects
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedPerfectGenerator
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalPerfectness
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RepresentativeIndependence
public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree

/-!
# Compact objects of `D_QCoh(𝒪_X)` are perfect

Let `X` be a quasi-compact and quasi-separated scheme.  A compact object of `D_QCoh(𝒪_X)` is
perfect, and conversely ([Stacks, Tag 09M1]); this file has the first half.  Restriction to an
affine open preserves compact objects, a compact object of `D(R)` is perfect ([Stacks, Tag 07LT]),
and perfectness is local.  So the compact generators of the objects supported on a closed subset are
perfect ([Stacks, Tag 0A9A]).

## Main results

* `DCAG.Duality.SupportedGeneration.isPerfect_Q_obj_iff_isPerfectComplex`: a complex is perfect if
  and only if it is so in the derived category, in every model.
* `DCAG.Duality.SupportedGeneration.isPerfect_of_forall_derivedRestrict`: perfectness is local for
  coverings by open immersions.
* `DCAG.Duality.SupportedGeneration.isPerfect_of_isCompactObject_spec`: a compact object of
  `D_QCoh(𝒪_{Spec R})` is perfect.
* `DCAG.Duality.SupportedGeneration.isPerfect_of_isCompactObject`: a compact object of `D_QCoh(𝒪_X)`
  is perfect.

## Implementation notes

The derived categories are taken in the locally small model, to which compactness refers.  What is
known in the standard model is carried over by complexes, whose perfectness does not depend on a
model.

## References

* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
* [Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated TopologicalSpace

universe u d

namespace DCAG.Duality.SupportedGeneration

open DCAG.Duality.OpenImmersion DCAG.Duality.Supported

/-! ### Perfect complexes and perfect objects -/

section Model

/-- **The object of a complex in the derived category is perfect if and only if the complex is
perfect** ([Stacks, Tag 08CN]). -/
theorem isPerfect_Q_obj_iff_isPerfectComplex {X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    (E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) :
    RingedSpace.IsPerfect (DerivedCategory.Q.obj E) ↔ RingedSpace.IsPerfectComplex E :=
  ⟨fun h ↦ RingedSpace.isPerfectComplex_of_isPerfect_representation h ⟨Iso.refl _⟩,
    fun h ↦ h.isPerfect⟩

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- The restriction of a complex along an open immersion is a perfect complex if and only if the
restriction of its object in the standard derived category is perfect. -/
private theorem isPerfectComplex_restrictFunctor_iff_isPerfect_mapDerivedCategory
    {A B : Scheme.{u}} (g : A ⟶ B) [IsOpenImmersion g] (E : CochainComplex B.Modules ℤ) :
    RingedSpace.IsPerfectComplex (X := A.toRingedSpace)
      (((Scheme.Modules.restrictFunctor g).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) ↔
    RingedSpace.IsPerfect (X := A.toRingedSpace)
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj (DerivedCategory.Q.obj E)) :=
  ⟨fun h ↦ DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := A.toRingedSpace)
      ((Scheme.Modules.restrictFunctor g).mapDerivedCategoryFactors.app E).symm
      (RingedSpace.IsPerfectComplex.isPerfect.{u, u + 1} h),
    fun h ↦ RingedSpace.isPerfectComplex_of_isPerfect_representation
      (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := A.toRingedSpace)
        ((Scheme.Modules.restrictFunctor g).mapDerivedCategoryFactors.app E) h) ⟨Iso.refl _⟩⟩

/-- Restriction along an isomorphism of schemes preserves perfect complexes. -/
theorem isPerfectComplex_restrictFunctor_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]
    (E : CochainComplex B.Modules ℤ)
    (hE : RingedSpace.IsPerfectComplex (X := B.toRingedSpace) E) :
    RingedSpace.IsPerfectComplex (X := A.toRingedSpace)
      (((Scheme.Modules.restrictFunctor g).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) :=
  (isPerfectComplex_restrictFunctor_iff_isPerfect_mapDerivedCategory g E).2
    (Scheme.Modules.isPerfect_restrictFunctor_mapDerivedCategory_of_isIso g _
      (RingedSpace.IsPerfectComplex.isPerfect.{u, u + 1} hE))

/-- A complex on a scheme whose restriction to an open neighbourhood of every point is perfect is
perfect. -/
theorem isPerfectComplex_of_forall_restrict {X : Scheme.{u}} (E : CochainComplex X.Modules ℤ)
    (V : X → X.Opens) (hxV : ∀ x, x ∈ V x)
    (h : ∀ x, RingedSpace.IsPerfectComplex (X := (V x).toScheme.toRingedSpace)
      (((Scheme.Modules.restrictFunctor (V x).ι).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E)) :
    RingedSpace.IsPerfectComplex (X := X.toRingedSpace) E := by
  have hK : RingedSpace.IsPerfect (X := X.toRingedSpace) (DerivedCategory.Q.obj E) :=
    DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect
      (X := X.toRingedSpace) (DerivedCategory.Q.obj E) fun x ↦ ⟨V x, hxV x,
        DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
          (X := (V x).toScheme.toRingedSpace)
          ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor X (V x)).app _).symm
          ((isPerfectComplex_restrictFunctor_iff_isPerfect_mapDerivedCategory _ E).1 (h x))⟩
  exact RingedSpace.isPerfectComplex_of_isPerfect_representation hK ⟨Iso.refl _⟩

end Standard

/-- An object of `D(𝒪_X)` is perfect if and only if a complex that represents it is perfect. -/
private theorem isPerfect_iff_isPerfectComplex_objPreimage {X : Scheme.{u}}
    (K : DerivedCategory X.Modules) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) K ↔
      RingedSpace.IsPerfectComplex (X := X.toRingedSpace) (DerivedCategory.Q.objPreimage K) :=
  ⟨fun h ↦ (isPerfect_Q_obj_iff_isPerfectComplex _).1
      (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := X.toRingedSpace)
        (DerivedCategory.Q.objObjPreimageIso K).symm h),
    fun h ↦ DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := X.toRingedSpace)
      (DerivedCategory.Q.objObjPreimageIso K) ((isPerfect_Q_obj_iff_isPerfectComplex _).2 h)⟩

/-- The restriction of an object of the derived category is perfect if and only if the restriction
of a complex that represents it is perfect. -/
private theorem isPerfect_derivedRestrict_iff_isPerfectComplex_objPreimage {A B : Scheme.{u}}
    (g : A ⟶ B) [IsOpenImmersion g] (K : DerivedCategory B.Modules) :
    RingedSpace.IsPerfect (X := A.toRingedSpace) ((derivedRestrict g).obj K) ↔
      RingedSpace.IsPerfectComplex (X := A.toRingedSpace)
        (((Scheme.Modules.restrictFunctor g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (DerivedCategory.Q.objPreimage K)) :=
  let e := (((Scheme.Modules.restrictFunctor g).mapDerivedCategoryFactors).app
      (DerivedCategory.Q.objPreimage K)).symm ≪≫
    (derivedRestrict g).mapIso (DerivedCategory.Q.objObjPreimageIso K)
  ⟨fun h ↦ (isPerfect_Q_obj_iff_isPerfectComplex _).1
      (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := A.toRingedSpace) e.symm h),
    fun h ↦ DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := A.toRingedSpace) e
      ((isPerfect_Q_obj_iff_isPerfectComplex _).2 h)⟩

/-- **An object of `D(𝒪_X)` whose restrictions along a jointly surjective family of open immersions
are perfect is perfect.** -/
theorem isPerfect_of_forall_derivedRestrict {X : Scheme.{u}} (K : DerivedCategory X.Modules)
    {I : Type*} {U : I → Scheme.{u}} (j : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (hcov : ∀ x : X, ∃ i y, j i y = x)
    (h : ∀ i, RingedSpace.IsPerfect (X := (U i).toRingedSpace) ((derivedRestrict (j i)).obj K)) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) K := by
  choose i y hy using hcov
  refine (isPerfect_iff_isPerfectComplex_objPreimage K).2
    (isPerfectComplex_of_forall_restrict _ (fun x ↦ (j (i x)).opensRange)
      (fun x ↦ ⟨y x, hy x⟩) fun x ↦ ?_)
  let φ := (j (i x)).isoOpensRange
  have hφ : φ.inv ≫ j (i x) = (j (i x)).opensRange.ι := by
    rw [Iso.inv_comp_eq]
    exact (Scheme.Hom.isoOpensRange_hom_ι _).symm
  exact (isPerfectComplex_restrictFunctor_of_isIso φ.inv _
    ((isPerfect_derivedRestrict_iff_isPerfectComplex_objPreimage _ K).1 (h (i x)))).of_iso
    ((NatIso.mapHomologicalComplex
      (Scheme.Modules.restrictFunctorCongr hφ.symm ≪≫ Scheme.Modules.restrictFunctorComp φ.inv _)
        (ComplexShape.up ℤ)).app _).symm

end Model

/-! ### Compact objects are perfect -/

/-- **A compact object of `D_QCoh(𝒪_{Spec R})` is perfect**: it corresponds to a compact object of
`D(R)` ([Stacks, Tag 06Z0]), which is perfect by [Stacks, Tag 07LT]. -/
theorem isPerfect_of_isCompactObject_spec (R : CommRingCat.{u})
    (L : DCAG.Duality.quasiCoherentDerivedCategory (Spec R)) (hL : IsCompactObject.{u} L) :
    RingedSpace.IsPerfect (X := (Spec R).toRingedSpace) L.obj := by
  let M := (derivedTilde R).objPreimage L
  let eM : (derivedTilde R).obj M ≅ L := (derivedTilde R).objObjPreimageIso L
  have hM : IsCompactObject.{u} M :=
    (isCompactObject_iff_isCompactObject_obj (derivedTilde R) M).2 (isCompactObject_of_iso eM hL)
  obtain ⟨P, a, b, ha, hb, hfin, hproj, ⟨eP⟩⟩ :=
    (DCAG.Perfect.AnyModel.isPerfect_iff_isCompactObject_max.{u, u} M).2 hM
  have hbdd : {i : ℤ | ¬ IsZero (P.X i)}.Finite := by
    refine (Set.finite_Icc a b).subset fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq] at hi
    exact ⟨not_lt.1 fun h ↦ hi (P.isZero_of_isStrictlyGE a i h),
      not_lt.1 fun h ↦ hi (P.isZero_of_isStrictlyLE b i h)⟩
  have hsp := DCAG.AffineTilde.isStrictlyPerfect_tildeComplex_of_projective P hbdd
    fun i ↦ ⟨hfin i, hproj i⟩
  let ι := (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι
  exact DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := (Spec R).toRingedSpace)
    ((((tilde.functor R).mapDerivedCategoryFactors).app P).symm ≪≫
      (tilde.functor R).mapDerivedCategory.mapIso eP.symm ≪≫
      ((derivedTildeCompι R).app M).symm ≪≫ ι.mapIso eM)
    (RingedSpace.isPerfect_Q_obj_of_isStrictlyPerfect hsp)

/-- **A compact object of `D_QCoh(𝒪_X)` is perfect**, for `X` quasi-compact and quasi-separated
([Stacks, Tag 09M1], one direction). -/
theorem isPerfect_of_isCompactObject (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (K : DCAG.Duality.quasiCoherentDerivedCategory X) (hK : IsCompactObject.{u} K) :
    RingedSpace.IsPerfect (X := X.toRingedSpace) K.obj := by
  have hV : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V := fun x ↦ by
    obtain ⟨V, hV, hxV, -⟩ := (Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens)
      (Opens.mem_top x : x ∈ (⊤ : X.Opens))
    exact ⟨V, hV, hxV⟩
  choose V hVa hxV using hV
  refine isPerfect_of_forall_derivedRestrict K.obj (fun x ↦ (hVa x).fromSpec) (fun x ↦ ?_)
    fun x ↦ ?_
  · obtain ⟨y, hy⟩ : x ∈ Set.range (hVa x).fromSpec := by
      rw [(hVa x).range_fromSpec]
      exact hxV x
    exact ⟨x, y, hy⟩
  · let j := (hVa x).fromSpec
    have : ∀ α : Type u, PreservesColimitsOfShape (Discrete α)
        (DCAG.Duality.quasiCoherentDerivedPushforward j
          (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)) :=
      preservesColimitsOfShape_discrete_restrictedDerivedPushforward j
    exact isPerfect_of_isCompactObject_spec _ ((restrictedDerivedRestrict j).obj K)
      (isCompactObject_map_of_adjunction (restrictedDerivedRestrictAdjunction j) hK)

end DCAG.Duality.SupportedGeneration

end
