/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexSyntomicDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.FaithfullyFlatDescent
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.SyntomicBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.QuasiIsoFromDerivedIso
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import SchemeTheory.LocalCohomology.BaseChangeGeneralSupport.ComparisonMap
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally

/-!
# Descent of dualizing complexes

Let `f : X ⟶ Y` be a flat morphism of locally Noetherian schemes and `K` a complex on `Y` with
quasi-coherent cohomology.  If `f` is surjective and locally of finite presentation and `Lf^* K` is
a dualizing complex, then `K` is one.  If `f` is syntomic and `K` is a dualizing complex, then
`Lf^* K` is one.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedPullbackIsoMapDerivedCategory`: the derived pullback
  along a flat morphism is the pullback in each degree.
* `AlgebraicGeometry.Scheme.Modules.restrictedDerivedPullbackModelIso`: the derived pullback on
  affine opens is extension of scalars.

## Main results

* `DCAG.Duality.isDualizingComplex_of_isDualizingComplex_derivedPullback`: the first statement, one
  half of [Stacks, Tag 0E4N].
* `DCAG.Duality.isDualizingComplex_derivedPullback_of_syntomic`: the second statement, the other
  half for syntomic morphisms.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 0A86](https://stacks.math.columbia.edu/tag/0A86)
* [Stacks Project, Tag 0E4N](https://stacks.math.columbia.edu/tag/0E4N)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedExtensionScalars
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- For affine opens `U` of `Y` and `V ≤ f⁻¹(U)` of `X`, the map `V ⟶ U` is the map on spectra of
`f.appLE U V`. -/
theorem IsAffineOpen.isoSpec_hom_specMap_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) :
    hV.isoSpec.hom ≫ Spec.map (f.appLE U V hVU) = f.resLE U V hVU ≫ hU.isoSpec.hom := by
  rw [hU.isoSpec_hom, hV.isoSpec_hom]
  exact Scheme.Opens.toSpecΓ_SpecMap_appLE f U V hVU

namespace Scheme.Modules

attribute [local instance] AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat
  AlgebraicGeometry.preservesFiniteColimits_modulesPullback
  AlgebraicGeometry.Scheme.Modules.instAdditivePullback

/-- For a commutative square `i ≫ f = g ≫ j` with open immersions `i` and `j`, the restriction
along `i` of a pullback along `f` is the pullback along `g` of the restriction along `j`. -/
def pullbackRestrictionSquareIso {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ f = g ≫ j) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor i ≅
      Scheme.Modules.restrictFunctor j ⋙ Scheme.Modules.pullback g :=
  Functor.isoWhiskerLeft _ (Scheme.Modules.restrictFunctorIsoPullback i) ≪≫
    Scheme.Modules.pullbackComp i f ≪≫
    eqToIso (congrArg Scheme.Modules.pullback h) ≪≫
    (Scheme.Modules.pullbackComp g j).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback j).symm _

/-- The isomorphism `pullbackRestrictionSquareIso` on derived categories, for flat `f` and `g`. -/
def derivedPullbackRestrictionSquareIso {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : X' ⟶ Y')
    [Flat f] [Flat g] (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) :
    (Scheme.Modules.pullback f).mapDerivedCategory ⋙
        (Scheme.Modules.restrictFunctor i).mapDerivedCategory ≅
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory ⋙
        (Scheme.Modules.pullback g).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (pullbackRestrictionSquareIso f g i j h) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

/-- The derived pullback along a flat morphism is the pullback in each degree. -/
def derivedPullbackIsoMapDerivedCategory {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    derivedPullback f.toLRSHom.toShHom ≅ (Scheme.Modules.pullback f).mapDerivedCategory :=
  letI : PreservesFiniteLimits (modulePullback f.toLRSHom.toShHom) :=
    preservesFiniteLimits_modulePullback_of_isFlat _ fun x ↦ Flat.stalkMap f x
  letI : PreservesFiniteColimits (modulePullback f.toLRSHom.toShHom) :=
    preservesFiniteColimits_modulePullback _
  SpecField.derivedPullbackMapDerivedIso f.toLRSHom.toShHom

/-- For affine opens `U` of `Y` and `V ≤ f⁻¹(U)` of `X`, the pullback to `V` of the sheaf on `U` of
a module `M` is the sheaf of `Γ(X, V) ⊗ M` ([Stacks, Tag 01I9]). -/
def affineModelPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) :
    (tilde.functor Γ(Y, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) ⋙
        Scheme.Modules.pullback (f.resLE U V hVU) ≅
      ModuleCat.extendScalars (f.appLE U V hVU).hom ⋙
        (tilde.functor Γ(X, V) ⋙ Scheme.Modules.restrictFunctor hV.isoSpec.hom) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (pullbackRestrictionSquareIso (Spec.map (f.appLE U V hVU)) (f.resLE U V hVU)
        hV.isoSpec.hom hU.isoSpec.hom (hU.isoSpec_hom_specMap_appLE f hV hVU)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullbackTildeIso Γ(Y, U) Γ(X, V) (f.appLE U V hVU)) _ ≪≫
    Functor.associator _ _ _

/-- The isomorphism `affineModelPullbackIso` on derived categories. -/
def affineModelPullbackDerivedIso {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) :
    (tilde.functor Γ(Y, U) ⋙
          Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory ⋙
        (Scheme.Modules.pullback (f.resLE U V hVU)).mapDerivedCategory ≅
      (derivedExtensionScalarsGeneral.{u, u, u} (f.appLE U V hVU).hom).functor ⋙
        (tilde.functor Γ(X, V) ⋙
          Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory :=
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (f.appLE U V hVU).hom) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _ (f.flat_appLE hU hV hVU)
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (affineModelPullbackIso f hU hV hVU) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
    (Functor.isoWhiskerRight
      (DCAG.LocalCohomology.derivedExtensionScalarsIsoMapDerivedCategory.{u, u, u}
        (f.appLE U V hVU).hom) _).symm

/-- If the complex `M` over `Γ(Y, U)` gives `K` on `U`, its extension of scalars to `Γ(X, V)` gives
`Lf^* K` on `V`, for affine opens `U` and `V ≤ f⁻¹(U)`. -/
def restrictedDerivedPullbackModelIso {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (K : DerivedCategory Y.Modules)
    (M : DerivedCategory (ModuleCat.{u} Γ(Y, U)))
    (eM : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(Y, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj M) :
    (Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj
        ((derivedPullback f.toLRSHom.toShHom).obj K) ≅
      (tilde.functor Γ(X, V) ⋙
        Scheme.Modules.restrictFunctor hV.isoSpec.hom).mapDerivedCategory.obj
          ((derivedExtensionScalarsGeneral.{u, u, u} (f.appLE U V hVU).hom).functor.obj M) :=
  (Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.mapIso
      ((derivedPullbackIsoMapDerivedCategory f).app K) ≪≫
    (derivedPullbackRestrictionSquareIso f (f.resLE U V hVU) V.ι U.ι
      (f.resLE_comp_ι hVU).symm).app K ≪≫
    (Scheme.Modules.pullback (f.resLE U V hVU)).mapDerivedCategory.mapIso eM ≪≫
    (affineModelPullbackDerivedIso f hU hV hVU).app M

end Scheme.Modules

end AlgebraicGeometry

namespace DCAG.Duality

variable {X Y : Scheme.{u}}

/-! ### Affine opens -/

/-- If the complex `M` over `Γ(X, U)` gives `K` on the affine open `U`, then `K` is given by a
dualizing complex on `U` if and only if `M` is one. -/
theorem hasDualizingModelOn_iff_isDualizingComplex_of_model [IsLocallyNoetherian X]
    (K : DerivedCategory X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (M : DerivedCategory (ModuleCat.{u} Γ(X, U)))
    (e : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj M) :
    HasDualizingModelOn K U hU ↔
      letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
      Dualizing.IsDualizingComplex M := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine ⟨fun h ↦ ?_, fun hM ↦ ⟨M, hM, ⟨e⟩⟩⟩
  obtain ⟨N, hN, ⟨eN⟩⟩ := h
  exact Dualizing.isDualizingComplex_of_iso (nonempty_iso_of_nonempty_iso_tilde hU eN e).some hN

/-- For `K` with quasi-coherent cohomology and affine opens `U` and `V ≤ f⁻¹(U)`, one complex over
`Γ(Y, U)` decides whether `K` is given by a dualizing complex on `U`, and its extension of scalars
whether `Lf^* K` is on `V`. -/
theorem exists_model_hasDualizingModelOn_iff [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (K : DerivedCategory Y.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor Y.Modules i).obj K).IsQuasicoherent) :
    letI : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    ∃ M : DerivedCategory (ModuleCat.{u} Γ(Y, U)),
      (HasDualizingModelOn K U hU ↔ Dualizing.IsDualizingComplex M) ∧
        (HasDualizingModelOn ((derivedPullback f.toLRSHom.toShHom).obj K) V hV ↔
          letI : IsNoetherianRing Γ(X, V) :=
            IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
          Dualizing.IsDualizingComplex
            ((derivedExtensionScalarsGeneral.{u, u, u}
              (f.appLE U V hVU).hom).functor.obj M)) := by
  obtain ⟨M, ⟨eM⟩⟩ := exists_nonempty_iso_tilde_of_isQuasicoherent hU hK
  exact ⟨M, hasDualizingModelOn_iff_isDualizingComplex_of_model K hU M eM,
    hasDualizingModelOn_iff_isDualizingComplex_of_model _ hV _
      (Scheme.Modules.restrictedDerivedPullbackModelIso f hU hV hVU K M eM)⟩

/-! ### The condition at the points -/

/-- A complex is a dualizing complex if and only if every point has an affine neighbourhood on
which it is given by one ([Stacks, Tag 0A86]). -/
theorem isDualizingComplex_iff_forall_exists_hasDualizingModelOn [IsLocallyNoetherian X]
    {K : DerivedCategory X.Modules} :
    IsDualizingComplex K ↔
      ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ HasDualizingModelOn K U.1 U.2 := by
  classical
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU, h U hU⟩
  · choose U hx hU using h
    refine isDualizingComplex_of_hasDualizingModelOn_cover (fun x ↦ (U x).1)
      (fun x ↦ (U x).2) (top_unique fun x _ ↦ ?_) hU
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩

/-- Let `f` be surjective.  If at every point of `X` there are affine opens `V` and `U` for which
the condition for `L` on `V` implies that for `K` on `U`, then `K` is a dualizing complex if `L`
is. -/
theorem isDualizingComplex_of_affineLocalDescent [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Surjective f] {K : DerivedCategory Y.Modules} {L : DerivedCategory X.Modules}
    (h : ∀ x : X, ∃ (U : Y.affineOpens) (V : X.affineOpens), x ∈ V.1 ∧ f x ∈ U.1 ∧
      (HasDualizingModelOn L V.1 V.2 → HasDualizingModelOn K U.1 U.2))
    (hL : IsDualizingComplex L) : IsDualizingComplex K := by
  refine isDualizingComplex_iff_forall_exists_hasDualizingModelOn.2 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Surjective.surj (f := f) y
  obtain ⟨U, V, -, hy, himp⟩ := h x
  exact ⟨U, hy, himp (hL V.1 V.2)⟩

/-- If at every point of `X` there are affine opens `V` and `U` for which the condition for `K` on
`U` implies that for `L` on `V`, then `L` is a dualizing complex if `K` is. -/
theorem isDualizingComplex_of_affineLocalAscent [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) {K : DerivedCategory Y.Modules} {L : DerivedCategory X.Modules}
    (h : ∀ x : X, ∃ (U : Y.affineOpens) (V : X.affineOpens), x ∈ V.1 ∧ f x ∈ U.1 ∧
      (HasDualizingModelOn K U.1 U.2 → HasDualizingModelOn L V.1 V.2))
    (hK : IsDualizingComplex K) : IsDualizingComplex L := by
  refine isDualizingComplex_iff_forall_exists_hasDualizingModelOn.2 fun x ↦ ?_
  obtain ⟨U, V, hx, -, himp⟩ := h x
  exact ⟨V, hx, himp (hK U.1 U.2)⟩

/-! ### Affine pairs with surjective restriction -/

/-- Every point of `X` has an affine neighbourhood `V` in the preimage of an affine open `U` of
`Y`. -/
private theorem exists_affineOpens_le_preimage (f : X ⟶ Y) (x : X) :
    ∃ (U : Y.affineOpens) (V : X.affineOpens), V.1 ≤ f ⁻¹ᵁ U.1 ∧ x ∈ V.1 ∧ f x ∈ U.1 := by
  obtain ⟨-, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ f ⁻¹ᵁ U from hyU) (U.isOpen.preimage f.continuous)
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hVU, hxV, hyU⟩

/-- For `f` flat, surjective and locally of finite presentation, every point of `X` has an affine
neighbourhood `V` that `f` maps onto an affine open `U` of `Y`. -/
theorem exists_affineOpens_surjective_resLE (f : X ⟶ Y) [Flat f]
    [LocallyOfFinitePresentation f] [Surjective f] (x : X) :
    ∃ (U : Y.affineOpens) (V : X.affineOpens) (hVU : V.1 ≤ f ⁻¹ᵁ U.1),
      x ∈ V.1 ∧ f x ∈ U.1 ∧ Function.Surjective (f.resLE U.1 V.1 hVU).base := by
  classical
  obtain ⟨Ua, Va, hVpre, hxV, hyU⟩ := exists_affineOpens_le_preimage f x
  let F : Va.1.toScheme ⟶ Y := Va.1.ι ≫ f
  have : Flat F := MorphismProperty.comp_mem @Flat _ _ inferInstance inferInstance
  have : LocallyOfFinitePresentation F :=
    MorphismProperty.comp_mem @LocallyOfFinitePresentation _ _ inferInstance inferInstance
  have hImage : IsOpen (Set.range F.base) := by
    simpa using Scheme.Hom.isOpenMap F Set.univ isOpen_univ
  have hfxO : f x ∈ (⟨Set.range F.base, hImage⟩ : Y.Opens) := ⟨⟨x, hxV⟩, rfl⟩
  obtain ⟨s, hsle, hys⟩ := Ua.2.exists_basicOpen_le ⟨f x, hfxO⟩ hyU
  have hbo : X.basicOpen (f.appLE Ua.1 Va.1 hVpre s) = Va.1 ⊓ f ⁻¹ᵁ Y.basicOpen s :=
    Scheme.basicOpen_appLE f Va.1 Ua.1 hVpre s
  have hmem : ∀ z : X, z ∈ Va.1 → f z ∈ Y.basicOpen s →
      z ∈ X.basicOpen (f.appLE Ua.1 Va.1 hVpre s) := fun z h1 h2 ↦ by rw [hbo]; exact ⟨h1, h2⟩
  have hle : X.basicOpen (f.appLE Ua.1 Va.1 hVpre s) ≤ f ⁻¹ᵁ Y.basicOpen s := by
    rw [hbo]; exact inf_le_right
  have hfs : f x ∈ Y.basicOpen s := by simpa using hys
  refine ⟨⟨Y.basicOpen s, Ua.2.basicOpen s⟩,
    ⟨X.basicOpen (f.appLE Ua.1 Va.1 hVpre s), Va.2.basicOpen _⟩, hle,
    hmem x hxV hfs, hfs, ?_⟩
  intro y
  obtain ⟨z, hz⟩ := Set.mem_range.mp (hsle y.2)
  have hzW : F.base z ∈ Y.basicOpen s := by rw [hz]; exact y.2
  refine ⟨⟨z.1, hmem z.1 z.2 hzW⟩, Subtype.ext ?_⟩
  rw [Scheme.Hom.coe_resLE_apply]
  exact hz

/-- If `f` maps the affine open `V` onto the affine open `U`, the map `Γ(Y, U) → Γ(X, V)` is
surjective on spectra. -/
theorem surjective_comap_appLE (f : X ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hsurj : Function.Surjective (f.resLE U V hVU).base) :
    Function.Surjective (PrimeSpectrum.comap (f.appLE U V hVU).hom) := by
  intro p
  obtain ⟨q, hq⟩ := hsurj (hU.isoSpec.inv p)
  refine ⟨hV.isoSpec.hom q, ?_⟩
  have e : hU.isoSpec.hom (hU.isoSpec.inv p) = p :=
    Scheme.inv_hom_apply hU.isoSpec p
  have h : (Spec.map (f.appLE U V hVU)) (hV.isoSpec.hom q) = p := by
    rw [← Scheme.Hom.comp_apply hV.isoSpec.hom (Spec.map (f.appLE U V hVU)) q,
      hU.isoSpec_hom_specMap_appLE f hV hVU,
      Scheme.Hom.comp_apply (f.resLE U V hVU) hU.isoSpec.hom q, hq, e]
  exact h

/-! ### Descent -/

/-- Let `f` be flat, surjective and locally of finite presentation, and let `K` have quasi-coherent
cohomology.  If `Lf^* K` is a dualizing complex, then `K` is one.  This is one half of [Stacks, Tag
0E4N]. -/
theorem isDualizingComplex_of_isDualizingComplex_derivedPullback [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f] [LocallyOfFinitePresentation f] [Surjective f]
    (K : DerivedCategory Y.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor Y.Modules i).obj K).IsQuasicoherent)
    (hL : IsDualizingComplex ((derivedPullback f.toLRSHom.toShHom).obj K)) :
    IsDualizingComplex K := by
  refine isDualizingComplex_of_affineLocalDescent f (fun x ↦ ?_) hL
  obtain ⟨U, V, hVU, hx, hy, hs⟩ := exists_affineOpens_surjective_resLE f x
  refine ⟨U, V, hx, hy, fun hmodel ↦ ?_⟩
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  have : IsNoetherianRing Γ(X, V.1) := IsLocallyNoetherian.component_noetherian V
  obtain ⟨M, h1, h2⟩ := exists_model_hasDualizingModelOn_iff f U.2 V.2 hVU K hK
  exact h1.2 (Dualizing.isDualizingComplex_of_faithfullyFlat.{u, u, u}
    (f.appLE U.1 V.1 hVU).hom
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
      ⟨f.flat_appLE U.2 V.2 hVU, surjective_comap_appLE f U.2 V.2 hVU hs⟩)
    M (h2.1 hmodel))

/-! ### Pullback along a syntomic morphism -/

/-- Let `f` be syntomic, and let `K` have quasi-coherent cohomology.  If `K` is a dualizing
complex, then `Lf^* K` is one.  This is the other half of [Stacks, Tag 0E4N], case (1). -/
theorem isDualizingComplex_derivedPullback_of_syntomic [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) (hf : Syntomic f) (K : DerivedCategory Y.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor Y.Modules i).obj K).IsQuasicoherent)
    (hKd : IsDualizingComplex K) :
    IsDualizingComplex ((derivedPullback f.toLRSHom.toShHom).obj K) := by
  have : Flat f := ((syntomic_iff_flat_and_isLocalCompleteIntersectionMorphism f).mp hf).1
  have hsyn := ((syntomic_tfae f).out 1 2).mp hf
  refine isDualizingComplex_of_affineLocalAscent f (fun x ↦ ?_) hKd
  obtain ⟨U, V, hVU, hxV, hyU⟩ := exists_affineOpens_le_preimage f x
  refine ⟨U, V, hxV, hyU, fun hmodel ↦ ?_⟩
  have : IsNoetherianRing Γ(Y, U.1) := IsLocallyNoetherian.component_noetherian U
  have : IsNoetherianRing Γ(X, V.1) := IsLocallyNoetherian.component_noetherian V
  obtain ⟨M, h1, h2⟩ := exists_model_hasDualizingModelOn_iff f U.2 V.2 hVU K hK
  have hlci : RingHom.IsLocalCompleteIntersection (f.appLE U V hVU).hom :=
    ((RingHom.syntomic_iff_flat_and_isLocalCompleteIntersection _).mp
      (hsyn V V.2 U U.2 hVU)).2
  exact h2.2 (Dualizing.isDualizingComplex_derivedExtensionScalars_of_isLocalCompleteIntersection
    _ hlci M (h1.1 hmodel))

end DCAG.Duality
