/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/SupportedDerivedModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EssentialImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.TwoOpens
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.RestrictTarget
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae

/-!
# Derived modules on a scheme supported on a subset

Let `X` be a scheme and `T ⊆ X` a subset. An object of `D(𝒪_X)` is supported on `T` if the stalks of
its cohomology sheaves vanish outside `T` ([Stacks, Tag 08DA]). This is compatible with restriction
to an open subscheme and, for closed `T`, with the derived direct image along its inclusion. The
file ends with the induction on the support over a finite affine cover of [Stacks, Tag 09T6].

## Main results

* `DCAG.DerivedQCoh.cohomologySupportedOn_mono_standard`: the support condition grows with the
  subset.
* `DCAG.DerivedQCoh.isZero_of_cohomologySupportedOn_empty_standard`: an object supported on the
  empty set is zero.
* `DCAG.DerivedQCoh.cohomologySupportedOn_derivedRestrict`: restriction to an open subscheme
  pulls the support back.
* `DCAG.DerivedQCoh.isQuasicoherent_derivedRestrict`: restriction to an open subscheme
  preserves quasi-coherence of the cohomology sheaves.
* `DCAG.DerivedQCoh.cohomologySupportedOn_derivedPushforward`: derived direct image along the
  inclusion of an open subscheme preserves a closed support.
* `DCAG.DerivedQCoh.exists_derivedRestrict_triangle`: the triangle on the unit
  `E ⟶ Rj_*(E|_U)` has third vertex supported on `T \ U`.
* `DCAG.DerivedQCoh.property_of_finite_affine_support_standard`: the finite affine-cover
  induction on the support, over a quasi-compact scheme, at the standard model.

## References

* [Stacks, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks, Tag 08DA](https://stacks.math.columbia.edu/tag/08DA)
* [Stacks, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [Stacks, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Topology (openSubspace)
open ExtensionByZeroModules RingedSpaceModuleAdjunction
open DCAG.Cohomology.ClosedSupportPerfect
  (pullbackOpenRestrictionIso derivedRestrictionAlongOpen_isRightDerived)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing

namespace DCAG.DerivedQCoh

variable {X : Scheme.{u}}

/-- Enlarging the subset preserves the condition that all cohomology be supported on it. -/
theorem cohomologySupportedOn_mono_standard {S T : Set X} (hST : S ⊆ T)
    {E : DerivedCategory X.Modules} (hE : CohomologySupportedOn X.ringCatSheaf S E) :
    CohomologySupportedOn X.ringCatSheaf T E :=
  fun i x hx ↦ hE i x fun h ↦ hx (hST h)

/-- An object of the derived category all of whose cohomology is supported on the empty set is
zero: every cohomology sheaf then has all its stalks zero. -/
theorem isZero_of_cohomologySupportedOn_empty_standard (E : DerivedCategory X.Modules)
    (hE : CohomologySupportedOn X.ringCatSheaf (∅ : Set X) E) : IsZero E := by
  refine (DerivedCategory.isZero_iff_forall_isZero_homology E).2 fun n ↦ ?_
  exact SheafOfModules.isZero_of_isZero_stalk X.ringCatSheaf _ fun x ↦ hE n x (by simp)

/-- Restriction of sheaves of modules along the inclusion of an open subscheme is the
restriction of modules to an open subspace of the underlying space. -/
private def restrictFunctorIsoJStar (U : X.Opens) :
    Scheme.Modules.restrictFunctor U.ι ≅ jStar U X.ringCatSheaf :=
  ((jStarAdjunction U X.ringCatSheaf).leftAdjointUniq
    (Scheme.Modules.restrictAdjunction U.ι)).symm

/-- The stalks of a cohomology sheaf of a restriction. At a point `y` of an open subscheme
`U ⊆ X`, the stalk of the `n`-th cohomology sheaf of the restriction of `E` to `U` is the stalk
at the image of `y` of the `n`-th cohomology sheaf of `E`. -/
private def stalkDerivedRestrictIso (U : X.Opens) (n : ℤ) (E : DerivedCategory X.Modules)
    (y : openSubspace U) :
    TopCat.Presheaf.stalk (X := openSubspace U)
        (((DerivedCategory.homologyFunctor U.toScheme.Modules n).obj
          ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E)).val.presheaf) y ≅
      TopCat.Presheaf.stalk (X := X)
        (((DerivedCategory.homologyFunctor X.Modules n).obj E).val.presheaf) y.1 :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).mapIso
      ((toAb (resRing U X.ringCatSheaf)).mapIso
        (((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryHomologyIso n).app E ≪≫
          (restrictFunctorIsoJStar U).app _)) ≪≫
    TopCat.Presheaf.stalkRestrictIso U
      (((DerivedCategory.homologyFunctor X.Modules n).obj E).val.presheaf) y

/-- Restriction to an open subscheme pulls back the support. If every cohomology sheaf of
`E` has vanishing stalks outside `T`, the same holds for the restriction of `E` to an open
subscheme `U` and the preimage of `T` in `U`. -/
theorem cohomologySupportedOn_derivedRestrict (U : X.Opens) (T : Set X)
    (E : DerivedCategory X.Modules) (hE : CohomologySupportedOn X.ringCatSheaf T E) :
    CohomologySupportedOn U.toScheme.ringCatSheaf (Subtype.val ⁻¹' T)
      ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E) :=
  fun n y hy ↦ (hE n y.1 hy).of_iso (stalkDerivedRestrictIso U n E y)

/-- Restriction to an open subscheme preserves quasi-coherence of the cohomology. -/
theorem isQuasicoherent_derivedRestrict (U : X.Opens) (E : DerivedCategory X.Modules)
    (hE : DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) E) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)
      ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E) := by
  intro n
  let _ : ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent := hE n
  refine (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso
    ((((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryHomologyIso n).app E).symm) ?_
  exact inferInstanceAs ((Scheme.Modules.restrictFunctor U.ι).obj
    ((DerivedCategory.homologyFunctor X.Modules n).obj E)).IsQuasicoherent

/-- A sheaf of modules which is a zero object has all its stalks zero. -/
private theorem isZero_stalk_of_isZero_sheafOfModules {Y : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}) {M : SheafOfModules.{u} O}
    (hM : IsZero M) (y : Y) :
    IsZero (TopCat.Presheaf.stalk (X := Y) M.val.presheaf y) :=
  (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero ((SheafOfModules.toSheaf O).obj M)).1
    (Functor.map_isZero (SheafOfModules.toSheaf O) hM) y

/-- The cohomology of a zero object of the derived category vanishes in every degree. -/
theorem isZero_homology_of_isZero {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K : DerivedCategory C} (hK : IsZero K) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj K) :=
  Functor.map_isZero _ hK

/-- An object whose cohomology is supported on `T` restricts to zero on an open subscheme
disjoint from `T`. -/
private theorem isZero_derivedRestrict_of_supported (T : Set X) (V : X.Opens)
    (hV : (V : Set X) ⊆ Tᶜ) (E : DerivedCategory X.Modules)
    (hE : CohomologySupportedOn X.ringCatSheaf T E) :
    IsZero ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj E) := by
  refine (DerivedCategory.isZero_iff_forall_isZero_homology _).2 fun n ↦ ?_
  exact SheafOfModules.isZero_of_isZero_stalk (resRing V X.ringCatSheaf) _
    fun y ↦ cohomologySupportedOn_derivedRestrict V T E hE n y (hV y.2)

/-- An object restricting to zero on an open subscheme is supported on its complement. -/
public theorem cohomologySupportedOn_compl_opens_of_isZero_derivedRestrict (U : X.Opens)
    (G : DerivedCategory X.Modules)
    (hG : IsZero ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj G)) :
    CohomologySupportedOn X.ringCatSheaf ((U : Set X)ᶜ) G := by
  intro n x hx
  have hxU : x ∈ U := by simpa using hx
  refine IsZero.of_iso ?_ (stalkDerivedRestrictIso U n G ⟨x, hxU⟩).symm
  exact isZero_stalk_of_isZero_sheafOfModules (resRing U X.ringCatSheaf)
    (isZero_homology_of_isZero hG n) ⟨x, hxU⟩

/-- Restriction to an open subscheme is zero exactly when the derived pullback along the open
immersion of ringed spaces is. -/
private theorem isZero_derivedRestrict_iff_isZero_derivedPullback {Y : Scheme.{u}} (V : Y.Opens)
    (E : DerivedCategory Y.Modules) :
    IsZero ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj E) ↔
      IsZero ((modulePullback
        (Y.toRingedSpace.ofRestrict V.isOpenEmbedding)).mapDerivedCategory.obj E) := by
  have h (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((modulePullback (Y.toRingedSpace.ofRestrict V.isOpenEmbedding)).mapDerivedCategory.obj
          E)) := by
    refine (((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategoryHomologyIso n).app
      E).isZero_iff.trans ?_
    rw [Scheme.Modules.restrictFunctor_eq_moduleRestriction Y V]
    refine Iff.trans ?_ (((modulePullback
      (Y.toRingedSpace.ofRestrict V.isOpenEmbedding)).mapDerivedCategoryHomologyIso n).app
        E).isZero_iff.symm
    exact ((pullbackOpenRestrictionIso Y.toRingedSpace V).app _).isZero_iff.symm
  exact ⟨fun hz ↦ (DerivedCategory.isZero_iff_forall_isZero_homology _).2 fun n ↦
      (h n).1 (isZero_homology_of_isZero hz n),
    fun hz ↦ (DerivedCategory.isZero_iff_forall_isZero_homology _).2 fun n ↦
      (h n).2 (isZero_homology_of_isZero hz n)⟩

/-- Any total right derived functor of direct image along the inclusion of an open subscheme is
canonically isomorphic to `DCAG.Duality.derivedPushforward`. -/
private def derivedPushforwardIsoOfModel (U : X.Opens)
    (Rj : DerivedCategory U.toScheme.Modules ⥤ DerivedCategory X.Modules)
    (ηj : (Scheme.Modules.pushforward U.ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    [Rj.IsRightDerivedFunctor ηj
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ))] :
    Rj ≅ DCAG.Duality.derivedPushforward U.ι :=
  Functor.rightDerivedUnique Rj (DCAG.Duality.derivedPushforward U.ι) ηj
    ((DCAG.Duality.homotopyPushforward U.ι).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ))

/-- For opens `U` and `V` of `X`, the restriction to `V` of the derived direct image of an object of
`D(𝒪_U)` is the derived direct image of its restriction to `U ∩ V`. -/
private theorem nonempty_derivedPushforward_restrict_iso (U V : X.Opens) :
    Nonempty (DCAG.Duality.derivedPushforward U.ι ⋙ (modulePullback
        (X.toRingedSpace.ofRestrict V.isOpenEmbedding)).mapDerivedCategory ≅
      (modulePullback (U.toScheme.toRingedSpace.ofRestrict
        (U.ι ⁻¹ᵁ V).isOpenEmbedding)).mapDerivedCategory ⋙
          DCAG.Duality.derivedPushforward (U.ι ∣_ V)) := by
  let W : U.toScheme.Opens := U.ι ⁻¹ᵁ V
  let Fi := modulePullback (U.toScheme.toRingedSpace.ofRestrict W.isOpenEmbedding)
  let Fj := modulePullback (X.toRingedSpace.ofRestrict V.isOpenEmbedding)
  have hDf : (DCAG.Duality.derivedPushforward U.ι).IsRightDerivedFunctor
      ((DCAG.Duality.homotopyPushforward U.ι).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ)) := inferInstance
  have hDg : (DCAG.Duality.derivedPushforward (U.ι ∣_ V)).IsRightDerivedFunctor
      ((DCAG.Duality.homotopyPushforward (U.ι ∣_ V)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso W.toScheme.Modules (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso W.toScheme.Modules (ComplexShape.up ℤ)) := inferInstance
  exact ⟨@DCAG.Cohomology.derivedPushforwardRestrictIso _ _ _ _ U.ι.toLRSHom.toShHom
    W.ι.toLRSHom.toShHom V.ι.toLRSHom.toShHom (U.ι ∣_ V).toLRSHom.toShHom _ _
    (AlgebraicGeometry.isPullback_toShHom W.ι (U.ι ∣_ V) U.ι V.ι
      (AlgebraicGeometry.isPullback_morphismRestrict U.ι V).flip) _ _ _ _ _ _
    Fi.mapDerivedCategory Fj.mapDerivedCategory _ _ Fi.mapDerivedCategoryFactorsh.inv
    Fj.mapDerivedCategoryFactorsh.inv hDf hDg
    (derivedRestrictionAlongOpen_isRightDerived U.toScheme.toRingedSpace W)
    (derivedRestrictionAlongOpen_isRightDerived X.toRingedSpace V)⟩

/-- Derived direct image along the inclusion of an open subscheme preserves a closed
support. Let `U ⊆ X` be an open subscheme, let `T ⊆ X` be closed and let `E` be an object of
the unbounded derived category of `𝒪_U`-modules whose cohomology is supported on the preimage
of `T`. Then the cohomology of `Rj_*E` is supported on `T`, for an arbitrary total right derived
functor `Rj_*` of direct image along the inclusion. -/
theorem cohomologySupportedOn_derivedPushforward (U : X.Opens) (T : Set X) (hT : IsClosed T)
    (Rj : DerivedCategory U.toScheme.Modules ⥤ DerivedCategory X.Modules)
    (ηj : (Scheme.Modules.pushforward U.ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    [Rj.IsRightDerivedFunctor ηj
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ))]
    (E : DerivedCategory U.toScheme.Modules)
    (hE : CohomologySupportedOn U.toScheme.ringCatSheaf (Subtype.val ⁻¹' T) E) :
    CohomologySupportedOn X.ringCatSheaf T (Rj.obj E) := by
  let V : X.Opens := ⟨Tᶜ, hT.isOpen_compl⟩
  let Dg := DCAG.Duality.derivedPushforward (U.ι ∣_ V)
  obtain ⟨e⟩ := nonempty_derivedPushforward_restrict_iso U V
  have : Dg.IsRightAdjoint :=
    (DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction (U.ι ∣_ V)).isRightAdjoint
  have : Dg.Additive := Functor.additive_of_preserves_binary_products _
  have h := (isZero_derivedRestrict_iff_isZero_derivedPullback (U.ι ⁻¹ᵁ V) E).1
    (isZero_derivedRestrict_of_supported (X := U.toScheme) (Subtype.val ⁻¹' T) (U.ι ⁻¹ᵁ V)
      (fun _ hy ↦ hy) E hE)
  have h' := (isZero_derivedRestrict_iff_isZero_derivedPullback V _).2
    (((Dg.map_isZero h).of_iso (e.app E)).of_iso
      (Functor.mapIso _ ((derivedPushforwardIsoOfModel U Rj ηj).app E)))
  exact fun n x hx ↦ cohomologySupportedOn_compl_opens_of_isZero_derivedRestrict V (Rj.obj E) h' n x
    fun h ↦ h hx

/-- The cone of a morphism that becomes invertible on an open subscheme. If two objects have
their cohomology supported on a closed subset `T` and a morphism between them restricts to an
isomorphism on an open subscheme `U`, the third vertex of a distinguished triangle on that
morphism has its cohomology supported on `T \ U`. -/
private theorem exists_cocone_supportedOn_diff (U : X.Opens) (T : Set X) (hT : IsClosed T)
    {E F : DerivedCategory X.Modules} (f : E ⟶ F)
    (hE : CohomologySupportedOn X.ringCatSheaf T E)
    (hF : CohomologySupportedOn X.ringCatSheaf T F)
    (hIso : IsIso ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.map f)) :
    ∃ (G : DerivedCategory X.Modules) (g : F ⟶ G) (δ : G ⟶ E⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk f g δ ∈ distTriang _ ∧
        CohomologySupportedOn X.ringCatSheaf (T \ (U : Set X)) G := by
  classical
  obtain ⟨G, g, δ, hDist⟩ := Pretriangulated.distinguished_cocone_triangle f
  let V : X.Opens := ⟨Tᶜ, hT.isOpen_compl⟩
  have hGV : IsZero ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj G) :=
    Pretriangulated.Triangle.isZero₃_of_isZero₁₂
      ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.mapTriangle.obj
        (Pretriangulated.Triangle.mk f g δ))
      ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.map_distinguished _ hDist)
      (isZero_derivedRestrict_of_supported T V le_rfl E hE)
      (isZero_derivedRestrict_of_supported T V le_rfl F hF)
  have hGU : IsZero ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj G) :=
    Pretriangulated.Triangle.isZero₃_of_isIso₁
      ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.mapTriangle.obj
        (Pretriangulated.Triangle.mk f g δ))
      ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.map_distinguished _ hDist) hIso
  refine ⟨G, g, δ, hDist, fun n x hx ↦ ?_⟩
  by_cases hxT : x ∈ T
  · exact cohomologySupportedOn_compl_opens_of_isZero_derivedRestrict U G hGU n x
      fun h ↦ hx ⟨hxT, h⟩
  · exact cohomologySupportedOn_compl_opens_of_isZero_derivedRestrict V G hGV n x
      fun h ↦ h hxT

/-- Derived restriction is left adjoint to any total right derived functor of direct image
along the inclusion of an open subscheme. -/
private def derivedRestrictAdjunctionOfModel (U : X.Opens)
    (Rj : DerivedCategory U.toScheme.Modules ⥤ DerivedCategory X.Modules)
    (ηj : (Scheme.Modules.pushforward U.ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    [Rj.IsRightDerivedFunctor ηj
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ))] :
    (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory ⊣ Rj :=
  (DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction U.ι).ofNatIsoRight
    (derivedPushforwardIsoOfModel U Rj ηj).symm

/-- Any total right derived functor of direct image along the inclusion of an open subscheme is
fully faithful: the counit of the derived adjunction is invertible. -/
private theorem nonempty_fullyFaithful_of_model (U : X.Opens)
    (Rj : DerivedCategory U.toScheme.Modules ⥤ DerivedCategory X.Modules)
    (ηj : (Scheme.Modules.pushforward U.ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    [Rj.IsRightDerivedFunctor ηj
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ))] :
    Nonempty Rj.FullyFaithful :=
  ⟨((DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction
      U.ι).fullyFaithfulROfIsIsoCounit).ofIso (derivedPushforwardIsoOfModel U Rj ηj).symm⟩

/-- Let `U ⊆ X` be an open subscheme, `T ⊆ X` closed and `E` an object of `D(𝒪_X)` with cohomology
supported on `T`. There is a distinguished triangle `E ⟶ Rj_*(E|_U) ⟶ G ⟶ E[1]` with the cohomology
of `G` supported on `T \ U`. -/
theorem exists_derivedRestrict_triangle (U : X.Opens) (T : Set X) (hT : IsClosed T)
    (Rj : DerivedCategory U.toScheme.Modules ⥤ DerivedCategory X.Modules)
    (ηj : (Scheme.Modules.pushforward U.ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    [Rj.IsRightDerivedFunctor ηj
      (HomotopyCategory.quasiIso U.toScheme.Modules (ComplexShape.up ℤ))]
    (E : DerivedCategory X.Modules) (hE : CohomologySupportedOn X.ringCatSheaf T E) :
    ∃ S : Pretriangulated.Triangle (DerivedCategory X.Modules),
      S.obj₁ = E ∧
        S.obj₂ = Rj.obj ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E) ∧
        S ∈ distTriang _ ∧
        CohomologySupportedOn X.ringCatSheaf (T \ (U : Set X)) S.obj₃ := by
  obtain ⟨ff⟩ := nonempty_fullyFaithful_of_model U Rj ηj
  let _ := ff.full
  let _ := ff.faithful
  let a := derivedRestrictAdjunctionOfModel U Rj ηj
  obtain ⟨G, g, δ, hS, hG⟩ :=
    exists_cocone_supportedOn_diff U T hT (a.unit.app E) hE
      (cohomologySupportedOn_derivedPushforward U T hT Rj ηj _
        (cohomologySupportedOn_derivedRestrict U T E hE)) inferInstance
  exact ⟨Pretriangulated.Triangle.mk (a.unit.app E) g δ, rfl, rfl, hS, hG⟩

/-- The induction step of `property_of_finite_affine_support_standard`: the property `P` holds for
the objects that satisfy `Q` and are supported on a closed subset of a finite union of affine opens.
-/
private theorem property_of_support_subset_iUnion (X : Scheme.{u})
    (P Q : ObjectProperty (DerivedCategory X.Modules))
    (hzero : ∀ E, IsZero E → P E)
    (htri : ∀ T : Pretriangulated.Triangle (DerivedCategory X.Modules),
      T ∈ distTriang _ → P T.obj₂ → P T.obj₃ → P T.obj₁)
    (hstep : ∀ (U : X.Opens), IsAffineOpen U → ∀ (S : Set X), IsClosed S → ∀ E, Q E →
      CohomologySupportedOn X.ringCatSheaf S E →
      ∃ T : Pretriangulated.Triangle (DerivedCategory X.Modules),
        T.obj₁ = E ∧ T ∈ distTriang _ ∧ P T.obj₂ ∧ Q T.obj₃ ∧
        CohomologySupportedOn X.ringCatSheaf (S \ (U : Set X)) T.obj₃) :
    ∀ (s : Finset X.Opens), (∀ U ∈ s, IsAffineOpen U) → ∀ (S : Set X), IsClosed S →
      S ⊆ ⋃ U ∈ s, (U : Set X) →
        ∀ E, Q E → CohomologySupportedOn X.ringCatSheaf S E → P E := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ S _ hSE E _ hE
    exact hzero E (isZero_of_cohomologySupportedOn_empty_standard E
      (cohomologySupportedOn_mono_standard (by simpa using hSE) hE))
  | @insert U s hUs ih =>
    intro ha S hS hSE E hQE hE
    obtain ⟨T, hTE, hT, hP, hQ, hSupp⟩ := hstep U (ha U (by simp)) S hS E hQE hE
    have hrem : S \ (U : Set X) ⊆ ⋃ V ∈ s, (V : Set X) := by
      intro x hx
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (hSE hx.1)
      rcases Finset.mem_insert.mp hV with rfl | hV
      · exact (hx.2 hxV).elim
      · exact Set.mem_iUnion₂.mpr ⟨V, hV, hxV⟩
    exact hTE ▸ htri T hT hP
      (ih (fun V hV ↦ ha V (Finset.mem_insert_of_mem hV)) (S \ (U : Set X))
        (hS.inter U.isOpen.isClosed_compl) hrem T.obj₃ hQ hSupp)

/-- Finite affine-cover induction on the support. Let `P` and `Q` be properties of objects
of the unbounded derived category of `𝒪_X`-modules on a quasi-compact scheme `X`. Suppose `P`
holds for zero objects and is stable under passing from the last two vertices of a
distinguished triangle to the first, and suppose that for every affine open `U` and every
closed `S` an object satisfying `Q` with cohomology supported on `S` fits into a distinguished
triangle whose second vertex satisfies `P` and whose third vertex satisfies `Q` with cohomology
supported on `S \ U`. Then `P` holds for every object satisfying `Q`. This is the statement at
the standard model of `D(𝒪_X)`. -/
theorem property_of_finite_affine_support_standard (X : Scheme.{u}) [CompactSpace X]
    (P Q : ObjectProperty (DerivedCategory X.Modules))
    (hzero : ∀ E, IsZero E → P E)
    (htri : ∀ T : Pretriangulated.Triangle (DerivedCategory X.Modules),
      T ∈ distTriang _ → P T.obj₂ → P T.obj₃ → P T.obj₁)
    (hstep : ∀ (U : X.Opens), IsAffineOpen U → ∀ (S : Set X), IsClosed S → ∀ E, Q E →
      CohomologySupportedOn X.ringCatSheaf S E →
      ∃ T : Pretriangulated.Triangle (DerivedCategory X.Modules),
        T.obj₁ = E ∧ T ∈ distTriang _ ∧ P T.obj₂ ∧ Q T.obj₃ ∧
        CohomologySupportedOn X.ringCatSheaf (S \ (U : Set X)) T.obj₃) :
    ∀ E, Q E → P E := by
  classical
  obtain ⟨ι, hι, V, hV, hcover⟩ :=
    DCAG.AlgebraicGeometry.ModuleLimits.exists_finite_affineOpen_cover X
  let _ : Fintype ι := Fintype.ofFinite ι
  intro E hE
  refine property_of_support_subset_iUnion X P Q hzero htri hstep
    (Finset.univ.image V) ?_ Set.univ isClosed_univ ?_ E hE ?_
  · intro W hW
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hW
    exact hV a
  · intro x _
    obtain ⟨a, ha⟩ := hcover x
    exact Set.mem_iUnion₂.mpr ⟨V a, Finset.mem_image.mpr ⟨a, by simp, rfl⟩, ha⟩
  · intro n x hx
    exact (hx (Set.mem_univ x)).elim

end DCAG.DerivedQCoh
