/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/AffineLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.KoszulLift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.PartialIdentityCone
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.PerfectSheafHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.RestrictionMonoidal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.SupportedLift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PowerTorsionAffineOpen
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeIsoModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbedding
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.TwoOpens
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualAtTheSpaceHypothesis
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.DerivedTensorDatumBridge
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Lifting morphisms and perfect objects from an open of an affine scheme

Let `X` be an affine scheme, `U ⊆ X` a quasi-compact open, `E` a perfect object of `D(𝒪_X)` and `E'`
an object with quasi-coherent cohomology.

## Main results

* `DCAG.DerivedQCoh.exists_isPerfect_lift_of_structureSheaf_of_isAffine`: for every morphism
  `a : 𝒪_U ⟶ E'|_U` there are a perfect object `I` and morphisms `b : I ⟶ 𝒪_X` and `c : I ⟶ E'` such
  that `b|_U` is an isomorphism and `b|_U` followed by `a` is `c|_U`.
* `DCAG.DerivedQCoh.isQuasicoherent_homology_derivedSheafHom_of_isAffine`: `R𝓗om(E, E')` has
  quasi-coherent cohomology.
* `DCAG.DerivedQCoh.OpenLift.exists_isPerfect_derivedTensor_lift_of_isAffine`: the first statement
  for morphisms `E|_U ⟶ E'|_U`, with `E ⊗ I` in place of `I`.
* `DCAG.DerivedQCoh.OpenLift.exists_isPerfectComplex_restrict_iso_biprod_shift_of_isAffine`: for
  every perfect object `F` of `D(𝒪_U)` the object `F ⊕ F[1]` is the restriction of a perfect complex
  on `X`.

## References

* [Stacks, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH)
* [Stacks, Tag 08EI](https://stacks.math.columbia.edu/tag/08EI)
* [Stacks, Tag 08DD](https://stacks.math.columbia.edu/tag/08DD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace CategoryTheory.Functor

variable {C C' D D' : Type*} [Category C] [Category C'] [Category D] [Category D']

/-- Let `Φ : C ⥤ C'` be an equivalence, `Θ : D ⥤ D'` fully faithful, `R ⋙ Θ ≅ Φ ⋙ R'` and
`Φ(O) ≅ O'`. Suppose that for every `a' : R'(O') ⟶ R'(Φ(H))` there are an object `I'` with the
property `P'` and morphisms `b' : I' ⟶ O'` and `c' : I' ⟶ Φ(H)` such that `R'(b')` is an isomorphism
and `R'(b') ≫ a' = R'(c')`. Let `P'` be invariant under isomorphism and let `P'(Φ(I))` imply `P(I)`.
Then the same holds for morphisms `R(O) ⟶ R(H)` and the property `P`. -/
theorem exists_map_comp_eq_map_of_equivalence (Φ : C ⥤ C') [Φ.Full] [Φ.Faithful] [Φ.EssSurj]
    (R : C ⥤ D) (R' : C' ⥤ D') (Θ : D ⥤ D') [Θ.Full] [Θ.Faithful] (κ : R ⋙ Θ ≅ Φ ⋙ R')
    (O : C) (O' : C') (ω : Φ.obj O ≅ O') (P : C → Prop) (P' : C' → Prop)
    (hP : ∀ I, P' (Φ.obj I) → P I) (hP' : ∀ {I J : C'}, (I ≅ J) → P' I → P' J) (H : C)
    (hlift : ∀ a' : R'.obj O' ⟶ R'.obj (Φ.obj H), ∃ (I' : C') (b' : I' ⟶ O')
      (c' : I' ⟶ Φ.obj H), P' I' ∧ IsIso (R'.map b') ∧ R'.map b' ≫ a' = R'.map c')
    (a : R.obj O ⟶ R.obj H) :
    ∃ (I : C) (b : I ⟶ O) (c : I ⟶ H), P I ∧ IsIso (R.map b) ∧ R.map b ≫ a = R.map c := by
  have hΘ : ∀ {X Y : C} (g : X ⟶ Y),
      Θ.map (R.map g) = κ.hom.app X ≫ R'.map (Φ.map g) ≫ κ.inv.app Y := fun g ↦ by
    have h := κ.hom.naturality g
    simp only [Functor.comp_map] at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  obtain ⟨I', b', c', hI', hb', hc'⟩ :=
    hlift (R'.map ω.inv ≫ κ.inv.app O ≫ Θ.map a ≫ κ.hom.app H)
  let e := Φ.objObjPreimageIso I'
  refine ⟨Φ.objPreimage I', Φ.preimage (e.hom ≫ b' ≫ ω.inv), Φ.preimage (e.hom ≫ c'),
    hP _ (hP' e.symm hI'), ?_, ?_⟩
  · have h1 : IsIso (Θ.map (R.map (Φ.preimage (e.hom ≫ b' ≫ ω.inv)))) := by
      rw [hΘ, Functor.map_preimage, Functor.map_comp, Functor.map_comp]
      infer_instance
    exact (FullyFaithful.ofFullyFaithful Θ).isIso_of_isIso_map _
  · apply Θ.map_injective
    rw [Θ.map_comp, hΘ, hΘ, Functor.map_preimage, Functor.map_preimage]
    simp [← hc']

end CategoryTheory.Functor

namespace DCAG.DerivedQCoh

open DCAG.DerivedCategoryComparisons (mapDerivedCategoryCompIso mapDerivedCategoryIsoOfNatIso)

open DCAG.DerivedQCoh.OpenLift
open DCAG.Duality.OpenImmersion (derivedRestrict)

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] Scheme.Modules.restrictFunctor_preservesFiniteLimits
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- The equivalence of derived categories that an isomorphism of schemes defines by restriction. -/
def derivedRestrictEquivalence {A B : Scheme.{u}} (e : A ≅ B) :
    DerivedCategory A.Modules ≌ DerivedCategory B.Modules :=
  CategoryTheory.Equivalence.mk (derivedRestrict e.inv) (derivedRestrict e.hom)
    (derivedRestrictCompIso e).symm (derivedRestrictCompIso e.symm)

/-- The restriction along a composite of open immersions is the composite of the restrictions. -/
def derivedRestrictComp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) [IsOpenImmersion f]
    [IsOpenImmersion g] : derivedRestrict (f ≫ g) ≅ derivedRestrict g ⋙ derivedRestrict f :=
  mapDerivedCategoryIsoOfNatIso _ _ (Scheme.Modules.restrictFunctorComp f g) ≪≫
    mapDerivedCategoryCompIso _ _

/-- The restrictions along equal open immersions are isomorphic. -/
def derivedRestrictEq {A B : Scheme.{u}} {f g : A ⟶ B} [IsOpenImmersion f] [IsOpenImmersion g]
    (h : f = g) : derivedRestrict f ≅ derivedRestrict g :=
  mapDerivedCategoryIsoOfNatIso _ _ (Scheme.Modules.restrictFunctorCongr h)

/-- The restriction of the structure sheaf in degree zero is the structure sheaf in degree zero. -/
def derivedRestrictStructureSheafIso {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f] :
    (derivedRestrict f).obj ((DerivedCategory.singleFunctor B.Modules 0).obj
        (SheafOfModules.unit B.ringCatSheaf)) ≅
      (DerivedCategory.singleFunctor A.Modules 0).obj (SheafOfModules.unit A.ringCatSheaf) :=
  ((Scheme.Modules.restrictFunctor f).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor A.Modules 0).mapIso (Scheme.Modules.restrictUnitIso f)

/-- An object is perfect if its restriction along an isomorphism of schemes is perfect. -/
theorem isPerfect_of_isPerfect_derivedRestrict_iso {A B : Scheme.{u}} (e : A ≅ B)
    (I : DerivedCategory A.Modules)
    (hI : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := B.toRingedSpace)
      ((derivedRestrict e.inv).obj I)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := A.toRingedSpace) I :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1}
    ((derivedRestrictCompIso e).app I) (isPerfect_derivedRestrict_of_isIso e.hom _ hI)

/-- The statement of `exists_isPerfect_lift_of_structureSheaf_of_isAffine` for `X = Spec A`. -/
theorem exists_isPerfect_lift_of_structureSheaf_spec {A : CommRingCat.{u}} (U : (Spec A).Opens)
    (hU : IsCompact (U : Set (Spec A))) (H : DerivedCategory (Spec A).Modules)
    (hH : ∀ i : ℤ, ((DerivedCategory.homologyFunctor (Spec A).Modules i).obj H).IsQuasicoherent)
    (a : (derivedRestrict U.ι).obj ((DerivedCategory.singleFunctor (Spec A).Modules 0).obj
        (SheafOfModules.unit (Spec A).ringCatSheaf)) ⟶ (derivedRestrict U.ι).obj H) :
    ∃ (I : DerivedCategory (Spec A).Modules)
      (b : I ⟶ (DerivedCategory.singleFunctor (Spec A).Modules 0).obj
        (SheafOfModules.unit (Spec A).ringCatSheaf))
      (c : I ⟶ H),
        DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := (Spec A).toRingedSpace) I ∧
        IsIso ((derivedRestrict U.ι).map b) ∧
        (derivedRestrict U.ι).map b ≫ a = (derivedRestrict U.ι).map c := by
  let ψ := derivedRestrictionIsoDerivedRestrictModules U ≪≫
    AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor (Spec A) U
  obtain ⟨I, hI, β, γ, hβ, hγ⟩ := exists_isPerfect_lift_of_structureSheaf U hU H hH
    (ψ.hom.app _ ≫ a ≫ ψ.inv.app _)
  exact ⟨I, β, γ, hI, (NatIso.isIso_map_iff ψ β).mp hβ,
    Functor.map_comp_eq_map_of_iso _ _ ψ β a γ (by simpa only [Category.assoc] using hγ)⟩

/-- Let `X` be an affine scheme, `U ⊆ X` a quasi-compact open and `H` an object of `D(𝒪_X)` with
quasi-coherent cohomology. For every morphism `a : 𝒪_U ⟶ H|_U` there are a perfect object `I` and
morphisms `b : I ⟶ 𝒪_X` and `c : I ⟶ H` such that `b|_U` is an isomorphism and `b|_U` followed by
`a` is `c|_U`. -/
theorem exists_isPerfect_lift_of_structureSheaf_of_isAffine (X : Scheme.{u}) [IsAffine X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) (H : DerivedCategory X.Modules)
    (hH : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj H).IsQuasicoherent)
    (a : (derivedRestrict U.ι).obj ((DerivedCategory.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf)) ⟶ (derivedRestrict U.ι).obj H) :
    ∃ (I : DerivedCategory X.Modules)
      (b : I ⟶ (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf))
      (c : I ⟶ H),
        DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) I ∧
        IsIso ((derivedRestrict U.ι).map b) ∧
        (derivedRestrict U.ι).map b ≫ a = (derivedRestrict U.ι).map c := by
  let e := X.isoSpec
  let Φ := derivedRestrict e.inv
  have : Φ.IsEquivalence := (derivedRestrictEquivalence e).isEquivalence_functor
  let U' := e.hom ''ᵁ U
  let j := e.hom.isoImage U
  have hj : U'.ι ≫ e.inv = j.inv ≫ U.ι := by
    rw [← cancel_epi j.hom, Scheme.Hom.isoImage_hom_ι_assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id]
  let Θ := derivedRestrict j.inv
  have : Θ.IsEquivalence := (derivedRestrictEquivalence j).isEquivalence_functor
  let κ : derivedRestrict U.ι ⋙ Θ ≅ Φ ⋙ derivedRestrict U'.ι :=
    (derivedRestrictComp j.inv U.ι).symm ≪≫ derivedRestrictEq hj.symm ≪≫
      derivedRestrictComp U'.ι e.inv
  have hU' : IsCompact (U' : Set (Spec Γ(X, ⊤))) := by
    change IsCompact (e.hom.base '' (U : Set X))
    exact hU.image e.hom.base.hom.continuous
  exact Functor.exists_map_comp_eq_map_of_equivalence Φ (derivedRestrict U.ι)
    (derivedRestrict U'.ι) Θ κ _ _ (derivedRestrictStructureSheafIso e.inv)
    (fun I ↦ DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) I)
    (fun I ↦ DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1}
      (X := (Spec Γ(X, ⊤)).toRingedSpace) I)
    (isPerfect_of_isPerfect_derivedRestrict_iso e)
    (fun i hI ↦ DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1} i hI) H
    (exists_isPerfect_lift_of_structureSheaf_spec U' hU' (Φ.obj H)
      (fun i ↦ isQuasicoherent_homology_restrictFunctor_mapDerivedCategory e.inv hH i)) a

/-- If `B ≅ A` and `Hⁱ(B)` is quasi-coherent, then so is `Hⁱ(A)`. -/
private theorem isQuasicoherent_homology_of_iso {X : Scheme.{u}} {A B : DerivedCategory X.Modules}
    (e : B ≅ A) {i : ℤ}
    (h : ((DerivedCategory.homologyFunctor X.Modules i).obj B).IsQuasicoherent) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj A).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DerivedCategory.homologyFunctor X.Modules i).mapIso e) h

/-- An object has quasi-coherent cohomology if its restriction along an isomorphism of schemes has.
-/
theorem isQuasicoherent_homology_of_derivedRestrict_iso {A B : Scheme.{u}} (e : A ≅ B)
    (H : DerivedCategory A.Modules)
    (hH : ∀ i : ℤ, ((DerivedCategory.homologyFunctor B.Modules i).obj
      ((derivedRestrict e.inv).obj H)).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor A.Modules i).obj H).IsQuasicoherent :=
  isQuasicoherent_homology_of_iso ((derivedRestrictCompIso e).app H)
    (isQuasicoherent_homology_restrictFunctor_mapDerivedCategory e.hom hH i)

/-- Let `X` be an affine scheme, `E` a perfect object of `D(𝒪_X)` and `E'` an object with
quasi-coherent cohomology. Then `R𝓗om(E, E')` has quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_derivedSheafHom_of_isAffine (X : Scheme.{u}) [IsAffine X]
    (E E' : DerivedCategory X.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) E)
    (hE' : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E').IsQuasicoherent)
    (n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj
      (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (Opposite.op E)).obj
        E')).IsQuasicoherent := by
  let e := X.isoSpec
  refine isQuasicoherent_homology_of_derivedRestrict_iso e _ (fun i ↦ ?_) n
  refine isQuasicoherent_homology_of_iso
    (DCAG.SheafOfModules.derivedSheafHomSchemeIsoIso e.inv E E').symm ?_
  exact DCAG.DerivedQCoh.OpenLift.isQuasicoherent_homology_derivedSheafHom_of_isPerfect
    Γ(X, ⊤) _ _ (isPerfect_derivedRestrict_of_isIso e.inv E hE)
    (fun j ↦ isQuasicoherent_homology_restrictFunctor_mapDerivedCategory e.inv hE' j) i

end DCAG.DerivedQCoh

namespace DCAG.DerivedQCoh.OpenLift

open CategoryTheory.MonoidalCategory DCAG.SheafOfModules DCAG.DerivedQCoh
open DCAG.DerivedTensor.ExtensionByZero (restriction)
open DCAG.Duality.OpenImmersion (derivedRestrict)

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory
attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- Let `X` be an affine scheme, `E` a perfect object of `D(𝒪_X)` and `E'` an object with
quasi-coherent cohomology. Then `E' ⊗ E^∨` has quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_tensor_derivedDual_of_isAffine (X : Scheme.{u})
    [IsAffine X] (E E' : DerivedCategory (SheafOfModules X.ringCatSheaf))
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) E)
    (hE' : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E').IsQuasicoherent)
    (i : ℤ) :
    letI := derivedMonoidalStructure X.sheaf
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      (E' ⊗ derivedDual X.sheaf E :
        DerivedCategory (SheafOfModules X.ringCatSheaf))).IsQuasicoherent := by
  have := isIso_derivedTensorDualToSheafHom_of_isPerfectSpace X.toRingedSpace E E' hE
  exact isQuasicoherent_homology_of_iso (asIso (derivedTensorDualToSheafHom X.sheaf E E')).symm
    (isQuasicoherent_homology_derivedSheafHom_of_isAffine X E E' hE hE' i)

/-- Let `F : C ⥤ D` be a monoidal functor from a braided to a monoidal category, `Φ : D ⥤ D'` an
equivalence and `F ⋙ Φ ≅ R`. Let `b : I ⟶ 𝟙` be a morphism such that `R(b)` is an isomorphism,
`β : E ⊗ I ⟶ E` the morphism that it induces and `α : R(E) ⟶ R(E')`. If `γ₀ : I ⊗ E ⟶ E'` lifts `α`
along `b ⊗ E`, then `R(β)` is an isomorphism and `R(β)` followed by `α` is the value of `R` at
`E ⊗ I ≅ I ⊗ E ⟶ E'`. -/
private theorem isIso_and_map_whiskerLeft_rightUnitor_comp_eq_map {C D D' : Type*} [Category C]
    [Category D] [Category D'] [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (Φ : D ⥤ D') (hΦ : Φ.IsEquivalence) (R : C ⥤ D') (ri : F ⋙ Φ ≅ R)
    {I E E' : C} (b : I ⟶ 𝟙_ C) (hb : IsIso (R.map b)) (α : R.obj E ⟶ R.obj E') (γ₀ : I ⊗ E ⟶ E')
    (hγ₀ : F.map (b ▷ E ≫ (λ_ E).hom) ≫ Φ.preimage (ri.hom.app E ≫ α ≫ ri.inv.app E') =
      F.map γ₀) :
    IsIso (R.map (E ◁ b ≫ (ρ_ E).hom)) ∧
      R.map (E ◁ b ≫ (ρ_ E).hom) ≫ α = R.map ((β_ E I).hom ≫ γ₀) := by
  have hβ : E ◁ b ≫ (ρ_ E).hom = (β_ E I).hom ≫ b ▷ E ≫ (λ_ E).hom := by
    rw [← braiding_leftUnitor, BraidedCategory.braiding_naturality_right_assoc]
  have hFb : IsIso (F.map b) := Functor.isIso_map_of_natIso F Φ hΦ.full hΦ.faithful R ri b hb
  have hFβ : IsIso (F.map (E ◁ b ≫ (ρ_ E).hom)) := by
    rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
    infer_instance
  refine ⟨(NatIso.isIso_map_iff ri _).mp (Functor.map_isIso Φ (F.map _)),
    Functor.map_comp_eq_map_of_comp_preimage_eq F Φ hΦ.full R ri _ α _ ?_⟩
  rw [hβ, F.map_comp, Category.assoc, hγ₀, F.map_comp]

/-- Let `X` be an affine scheme, `U ⊆ X` a quasi-compact open, `E` a perfect object of `D(𝒪_X)` and
`E'` an object with quasi-coherent cohomology. For every morphism `α : E|_U ⟶ E'|_U` there are a
perfect object `I`, a morphism `b : I ⟶ 𝒪_X` and a morphism `γ : E ⊗ I ⟶ E'` such that `b|_U` is an
isomorphism, `E ⊗ I` is perfect, and for the morphism `β : E ⊗ I ⟶ E` that `b` induces, `β|_U` is an
isomorphism and `β|_U` followed by `α` is `γ|_U`. -/
@[stacks 08EH]
theorem exists_isPerfect_derivedTensor_lift_of_isAffine (X : Scheme.{u}) [IsAffine X]
    (U : X.Opens) (hU : IsCompact (U : Set X))
    (E E' : DerivedCategory (SheafOfModules X.ringCatSheaf))
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) E)
    (hE' : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E').IsQuasicoherent)
    (α : (derivedRestrict U.ι).obj E ⟶ (derivedRestrict U.ι).obj E') :
    letI := derivedMonoidalStructure X.sheaf
    ∃ (I : DerivedCategory (SheafOfModules X.ringCatSheaf))
      (b : I ⟶ 𝟙_ (DerivedCategory (SheafOfModules X.ringCatSheaf))) (γ : E ⊗ I ⟶ E'),
      DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) I ∧
      IsIso ((derivedRestrict U.ι).map b) ∧
      DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace)
        (E ⊗ I : DerivedCategory (SheafOfModules X.ringCatSheaf)) ∧
      IsIso ((derivedRestrict U.ι).map (E ◁ b ≫ (ρ_ E).hom)) ∧
      (derivedRestrict U.ι).map (E ◁ b ≫ (ρ_ E).hom) ≫ α = (derivedRestrict U.ι).map γ := by
  let := derivedMonoidalStructure X.sheaf
  let := derivedSymmetricStructure X.sheaf
  let := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal ((ringedSite X.sheaf).O.over U)
  let := DCAG.DerivedTensor.ExtensionByZero.additive_restriction (ringedSite X.sheaf) U
  let := DCAG.DerivedTensor.ExtensionByZero.preservesFiniteLimits_restriction
    (ringedSite X.sheaf) U
  let := DCAG.DerivedTensor.ExtensionByZero.preservesFiniteColimits_restriction
    (ringedSite X.sheaf) U
  let := sliceRestrictionMonoidal X.sheaf U
  let := exactPairingDerivedDual X.sheaf E
    (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect _ E hE)
  let R := derivedRestrict U.ι
  let F := 𝟭 (DerivedCategory (SheafOfModules X.ringCatSheaf)) ⋙
    (restriction (ringedSite X.sheaf) U).mapDerivedCategory
  let Φ := ((Scheme.Modules.overEquiv U).functor).mapDerivedCategory
  let ri : F ⋙ Φ ≅ R := derivedOverFunctorEquiv U
  have hΦ : Φ.IsEquivalence := inferInstance
  let H : DerivedCategory (SheafOfModules X.ringCatSheaf) := E' ⊗ derivedDual X.sheaf E
  obtain ⟨I, b, γ₀, ⟨hI, hb⟩, hγ₀⟩ := exists_map_whiskerRight_leftUnitor_comp_eq_map F E
    (derivedDual X.sheaf E) E'
    (fun I b ↦ DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1}
      (X := X.toRingedSpace) I ∧ IsIso (R.map b))
    (Φ.preimage (ri.hom.app E ≫ α ≫ ri.inv.app E')) (fun a ↦ by
      obtain ⟨I, β, c, hI, hβ, hc⟩ := exists_isPerfect_lift_of_structureSheaf_of_isAffine X U hU
        H (isQuasicoherent_homology_tensor_derivedDual_of_isAffine X E E' hE hE')
        (ri.inv.app (𝟙_ _) ≫ Φ.map a ≫ ri.hom.app H)
      exact ⟨I, β, c, ⟨hI, hβ⟩, Functor.map_comp_eq_map_of_natIso F Φ hΦ.faithful R ri β a c hc⟩)
  obtain ⟨hβ, hγ⟩ := isIso_and_map_whiskerLeft_rightUnitor_comp_eq_map F Φ hΦ R ri b hb α γ₀ hγ₀
  exact ⟨I, b, (β_ E I).hom ≫ γ₀, hI, hb,
    AlgebraicGeometry.RingedSpace.isPerfect_derivedTensor (X := X.toRingedSpace) E I hE hI, hβ, hγ⟩

open CategoryTheory.Pretriangulated in
/-- Let `X` be an affine scheme, `U ⊆ X` a quasi-compact open, `E` a perfect object of `D(𝒪_X)` and
`A ⊕ B ≅ E|_U`. Then there are a perfect object `E₁ ≅ E ⊗ I` with `E₁|_U ≅ A ⊕ B` and a morphism
`E₁ ⟶ E` whose restriction to `U` is the identity on `A` and zero on `B`. -/
theorem exists_isPerfect_derivedTensor_restrict_eq_biprod_map_id_zero_of_isAffine
    (X : Scheme.{u}) [IsAffine X] (U : X.Opens) (hU : IsCompact (U : Set X))
    (E : DerivedCategory (SheafOfModules X.ringCatSheaf))
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) E)
    (A' B : DerivedCategory U.toScheme.Modules)
    (b : A' ⊞ B ≅ (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E) :
    ∃ (E₁ : DerivedCategory (SheafOfModules X.ringCatSheaf)) (γ : E₁ ⟶ E)
      (a : A' ⊞ B ≅
        (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E₁),
      DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) E₁ ∧
      (∃ I : DerivedCategory (SheafOfModules X.ringCatSheaf),
        Nonempty (E₁ ≅ ((DCAG.SheafOfModules.derivedTensor X.sheaf).obj E).obj I)) ∧
      a.hom ≫ (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).map γ =
        biprod.map (𝟙 A') (0 : B ⟶ B) ≫ b.hom := by
  let R' := AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U
  let ψ := (AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor X U).symm
  let α' := b.inv ≫ biprod.map (𝟙 A') (0 : B ⟶ B) ≫ b.hom
  suffices key : ∀ (E₁ : DerivedCategory (SheafOfModules X.ringCatSheaf))
      (_ : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) E₁)
      (_ : ∃ I : DerivedCategory (SheafOfModules X.ringCatSheaf),
        Nonempty (E₁ ≅ ((DCAG.SheafOfModules.derivedTensor X.sheaf).obj E).obj I))
      (β γ : E₁ ⟶ E), IsIso ((derivedRestrict U.ι).map β) →
      (derivedRestrict U.ι).map β ≫ ψ.hom.app E ≫ α' ≫ ψ.inv.app E =
        (derivedRestrict U.ι).map γ →
      ∃ (E₁ : DerivedCategory (SheafOfModules X.ringCatSheaf)) (γ : E₁ ⟶ E)
        (a : A' ⊞ B ≅ R'.obj E₁),
        DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) E₁ ∧
        (∃ I : DerivedCategory (SheafOfModules X.ringCatSheaf),
          Nonempty (E₁ ≅ ((DCAG.SheafOfModules.derivedTensor X.sheaf).obj E).obj I)) ∧
        a.hom ≫ R'.map γ = biprod.map (𝟙 A') (0 : B ⟶ B) ≫ b.hom by
    let := DCAG.SheafOfModules.derivedMonoidalStructure X.sheaf
    obtain ⟨I, b₀, γ, -, -, hEI, hβ, hγ⟩ :=
      exists_isPerfect_derivedTensor_lift_of_isAffine X U hU E E hE
        (fun i ↦ PerfectApproximation.isQuasicoherent_homology_of_isPerfect X E hE i)
        (ψ.hom.app E ≫ α' ≫ ψ.inv.app E)
    exact key _ hEI ⟨I, ⟨Iso.refl _⟩⟩ _ γ hβ hγ
  intro E₁ hE₁ hE₁I β γ hβ hγ
  have hβ' : IsIso (R'.map β) := (NatIso.isIso_map_iff ψ β).mp hβ
  have hγ' : R'.map β ≫ α' = R'.map γ := Functor.map_comp_eq_map_of_iso _ R' ψ β α' γ hγ
  refine ⟨E₁, γ, b ≪≫ (asIso (R'.map β)).symm, hE₁, hE₁I, ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (b.hom ≫ ·)
    ((congrArg ((asIso (R'.map β)).inv ≫ ·) hγ'.symm).trans
      ((asIso (R'.map β)).inv_hom_id_assoc α'))).trans (Iso.hom_inv_id_assoc b _))

/-- Let `X` be an affine scheme and `U ⊆ X` a quasi-compact open. For every perfect object `F` of
`D(𝒪_U)` there is a perfect complex of `𝒪_X`-modules whose restriction to `U` represents `F ⊕ F[1]`.
-/
@[stacks 08EI]
theorem exists_isPerfectComplex_restrict_iso_biprod_shift_of_isAffine (X : Scheme.{u})
    [IsAffine X] (U : X.Opens) (hU : IsCompact (U : Set X))
    (F : DerivedCategory U.toScheme.Modules)
    (hF : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := U.toScheme.toRingedSpace) F) :
    ∃ P : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ,
      DCAG.Cohomology.PerfectComplexes.IsPerfectComplex P ∧
      Nonempty ((F ⊞ F⟦(1 : ℤ)⟧) ≅ DerivedCategory.Q.obj
        (((RingedSpace.restrictModules.{u, u} X.toRingedSpace
          U).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) := by
  obtain ⟨r, G, P₀, -, hP₀, ⟨e⟩⟩ :=
    exists_finiteLocallyFree_biprod_iso_restrict_of_isPerfect X U hU F hF
  have hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      (DerivedCategory.Q.obj P₀ :
        DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)) :=
    ⟨P₀, hP₀, ⟨Iso.refl _⟩⟩
  have ee : ((DerivedCategory.singleFunctor U.toScheme.Modules r).obj G ⊞ F) ≅
      (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).obj
        (DerivedCategory.Q.obj P₀) :=
    e ≪≫ (AlgebraicGeometry.RingedSpace.derivedRestrictModulesObjQIso X.toRingedSpace U P₀).symm
  obtain ⟨E₁, γ, a, hE₁, -, hγ⟩ :=
    exists_isPerfect_derivedTensor_restrict_eq_biprod_map_id_zero_of_isAffine X U hU _ hE
      ((DerivedCategory.singleFunctor U.toScheme.Modules r).obj G) F ee
  exact exists_isPerfectComplex_restrict_iso_biprod_shift_of_partialId X U hE₁ hE γ a ee hγ

end DCAG.DerivedQCoh.OpenLift
