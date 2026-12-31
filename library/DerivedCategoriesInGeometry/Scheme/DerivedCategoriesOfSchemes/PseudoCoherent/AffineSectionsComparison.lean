/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineSectionsComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineDerivedPresentation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedSectionsLocality
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import SchemeTheory.ConstructionsOfSchemes.FromSpecImageTop
import Preliminaries.Tags.StacksAttribute

/-!
# Derived sections over an affine open

Let `X` be a scheme, `U` an affine open and `E` an object of `D(𝒪_X)`. Then
`RΓ(Spec Γ(X, U), E|_U) ≅ RΓ(U, E)`, naturally in `E`. For `E` with quasi-coherent cohomology and
`f : X ⟶ S` locally of finite type, it follows that `E` is `m`-pseudo-coherent relative to `S` if
and only if the complexes `RΓ(U, E)` are so relative to `Γ(S, V)`, for the affine opens
`U ⊆ f⁻¹(V)`.

## Main definitions

* `AlgebraicGeometry.IsAffineOpen.derivedSectionsSpecFunctor`
* `AlgebraicGeometry.IsAffineOpen.derivedSectionsSpecIso`

## Main results

* `AlgebraicGeometry.affineDerivedSectionsPresentation`
* `AlgebraicGeometry.derivedSectionsPseudoCoherentComparison'`

## References

* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
* [Stacks Project, Tag 08BS](https://stacks.math.columbia.edu/tag/08BS)
* [Stacks Project, Tag 09VF](https://stacks.math.columbia.edu/tag/09VF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace Scheme.Modules

/-! ### Restriction and K-injectivity -/

/-- Pushforward along an open immersion preserves K-injective complexes. -/
public theorem isKInjective_mapHomologicalComplex_pushforward {Y Z : Scheme.{u}} (k : Y ⟶ Z)
    [IsOpenImmersion k] (I : CochainComplex Y.Modules ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((pushforward k).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  have : PreservesFiniteLimits (pullback k) :=
    preservesFiniteLimits_of_natIso (restrictFunctorIsoPullback k)
  have : PreservesFiniteColimits (pullback k) :=
    preservesFiniteColimits_of_natIso (restrictFunctorIsoPullback k)
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact (pushforward k) (pullback k)
    (pullbackPushforwardAdjunction k) I

/-- Restriction along an isomorphism of schemes preserves K-injective complexes. -/
public theorem isKInjective_mapHomologicalComplex_restrictFunctor_of_isIso {Y Z : Scheme.{u}}
    (k : Y ⟶ Z) [IsIso k] (I : CochainComplex Z.Modules ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((restrictFunctor k).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  have := isKInjective_mapHomologicalComplex_pushforward (inv k) I
  CochainComplex.isKInjective_of_iso
    ((NatIso.mapHomologicalComplex
      (pushforwardIsoRestrictInv (inv k) ≪≫ restrictFunctorCongr (IsIso.inv_inv (f := k)))
        (ComplexShape.up ℤ)).app I)

/-- Restriction to an open subscheme preserves K-injective complexes ([Stacks, Tag 08BS]). -/
public theorem isKInjective_mapHomologicalComplex_restrictFunctor_ι {X : Scheme.{u}}
    (U : X.Opens) (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  let : (RingedSpace.restrictModules X.toRingedSpace U).PreservesZeroMorphisms :=
    ⟨fun _ _ ↦ by ext _ _; rfl⟩
  let : (show StrictlyPerfect.OXMod.{u, u} X.toRingedSpace ⥤
        StrictlyPerfect.OXMod.{u, u} (X.toRingedSpace.restrict U.isOpenEmbedding) from
      restrictFunctor U.ι).PreservesZeroMorphisms := ⟨fun _ _ ↦ by ext _ _; rfl⟩
  (CochainComplex.isKInjective_iff_of_iso
    ((NatIso.mapHomologicalComplex (RingedSpace.restrictModulesIsoRestrictFunctor X U)
      (ComplexShape.up ℤ)).app I)).1
    (@ExtensionByZeroModules.isKInjective_jStar _ U X.ringCatSheaf I ‹_›)

end Scheme.Modules

/-! ### Sections of a restriction to the spectrum of an affine open -/

/-- The restriction map of the structure sheaf from an open to itself is the identity. -/
public lemma Scheme.presheaf_map_eq_id {Z : Scheme.{u}} {V : Z.Opens} (c : op V ⟶ op V) :
    Z.presheaf.map c = 𝟙 _ := by
  rw [Subsingleton.elim c (𝟙 _), CategoryTheory.Functor.map_id]

/-- For equal opens `W` and `U`, sections over `W` with scalars restricted to `Γ(X, U)` are sections
over `U`. -/
public def evaluationRestrictScalarsIso {X : Scheme.{u}} {W U : X.Opens} (h : W = U) :
    ∀ (r : ↥Γ(X, U) →+* ↥Γ(X, W)), r = (X.presheaf.map (eqToHom h).op).hom →
      (SheafOfModules.evaluation X.ringCatSheaf (op W) ⋙ ModuleCat.restrictScalars r ≅
        SheafOfModules.evaluation X.ringCatSheaf (op U)) := by
  subst h
  intro r hr
  have hid : r = RingHom.id _ := by
    rw [hr, Scheme.presheaf_map_eq_id]
    exact CommRingCat.hom_id
  exact Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsId' r hid) ≪≫ Functor.rightUnitor _

namespace IsAffineOpen

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

/-- The ring map `Γ(X, U) ⟶ Γ(Spec Γ(X, U)) ≅ Γ(X, U)` along `hU.fromSpec` is the restriction map of
the structure sheaf. -/
public lemma fromSpec_scalars_eq :
    ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec Γ(X, U)))) ≫
        (hU.fromSpec.appIso (⊤ : (Spec Γ(X, U)).Opens)).inv =
      X.presheaf.map (eqToHom hU.fromSpec_image_top).op := by
  rw [Scheme.Hom.id_appTop, Category.comp_id, Iso.comp_inv_eq, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE, Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc,
    ← CategoryTheory.Functor.map_comp, Scheme.presheaf_map_eq_id, Category.comp_id]

/-- The global sections of the restriction of a module to `Spec Γ(X, U)` are its sections over `U`.
-/
public def restrictFromSpecGlobalSectionsIso :
    Scheme.Modules.restrictFunctor hU.fromSpec ⋙ globalSectionsOver (𝟙 (Spec Γ(X, U))) ≅
      DCAG.Cohomology.sectionsFunctor X U :=
  evaluationRestrictScalarsIso (W := hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens))
    hU.fromSpec_image_top
    ((hU.fromSpec.appIso (⊤ : (Spec Γ(X, U)).Opens)).inv.hom.comp
      ((Scheme.ΓSpecIso Γ(X, U)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec Γ(X, U)))).hom)
    (by rw [← CommRingCat.hom_comp, hU.fromSpec_scalars_eq])

/-- Restriction to `U` followed by restriction along `Spec Γ(X, U) ≅ U` is restriction along
`hU.fromSpec`. -/
public def restrictCompIso :
    Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.inv ≅
      Scheme.Modules.restrictFunctor hU.fromSpec :=
  (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).symm

/-- The global sections of `M|_U` on `Spec Γ(X, U)` are the sections of `M` over `U`, naturally in
`M`. -/
public def sectionsCompIso :
    (Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.inv) ⋙
        globalSectionsOver (𝟙 (Spec Γ(X, U))) ≅
      DCAG.Cohomology.sectionsFunctor X U :=
  Functor.isoWhiskerRight hU.restrictCompIso (globalSectionsOver (𝟙 (Spec Γ(X, U)))) ≪≫
    hU.restrictFromSpecGlobalSectionsIso

/-- The functor `RΓ(Spec Γ(X, U), (-)|_U)`. -/
public abbrev derivedSectionsSpecFunctor :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, U)) :=
  (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory ⋙
    (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapDerivedCategory ⋙
      derivedGlobalSectionsOver (𝟙 (Spec Γ(X, U)))

/-- The isomorphism `sectionsCompIso` on homotopy categories. -/
public def homotopySectionsCompIso :
    ((Scheme.Modules.restrictFunctor U.ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapHomotopyCategory
            (ComplexShape.up ℤ)) ⋙
        (globalSectionsOver (𝟙 (Spec Γ(X, U)))).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (DCAG.Cohomology.sectionsFunctor X U).mapHomotopyCategory (ComplexShape.up ℤ) :=
  Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
        (Iso.refl (Scheme.Modules.restrictFunctor U.ι ⋙
          Scheme.Modules.restrictFunctor hU.isoSpec.inv)) (ComplexShape.up ℤ))
      ((globalSectionsOver (𝟙 (Spec Γ(X, U)))).mapHomotopyCategory (ComplexShape.up ℤ)) ≪≫
    Functor.mapHomotopyCategoryCompIso hU.sectionsCompIso (ComplexShape.up ℤ)

/-- The canonical morphism from the termwise sections over `U` to `RΓ(Spec Γ(X, U), (-)|_U)`. -/
public def derivedSectionsSpecUnit :
    (DCAG.Cohomology.sectionsFunctor X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ hU.derivedSectionsSpecFunctor :=
  Functor.whiskerRight hU.homotopySectionsCompIso.inv DerivedCategory.Qh ≫
    Functor.whiskerLeft
      ((Scheme.Modules.restrictFunctor U.ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapHomotopyCategory (ComplexShape.up ℤ))
      (derivedGlobalSectionsOverUnit (𝟙 (Spec Γ(X, U)))) ≫
    Functor.whiskerLeft
      ((Scheme.Modules.restrictFunctor U.ι).mapHomotopyCategory (ComplexShape.up ℤ))
      (Functor.whiskerRight
        (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapDerivedCategoryFactorsh.inv
        (derivedGlobalSectionsOver (𝟙 (Spec Γ(X, U))))) ≫
    Functor.whiskerRight
      (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryFactorsh.inv
      ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapDerivedCategory ⋙
        derivedGlobalSectionsOver (𝟙 (Spec Γ(X, U))))

/-- The functor `RΓ(Spec Γ(X, U), (-)|_U)` is a right derived functor of the sections over `U`. -/
public theorem isRightDerivedFunctor_derivedSectionsSpecUnit :
    hU.derivedSectionsSpecFunctor.IsRightDerivedFunctor hU.derivedSectionsSpecUnit
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) := by
  apply DCAG.Cohomology.Localization.rightDerived_of_kInjectives
  intro I hI
  have := Scheme.Modules.isKInjective_mapHomologicalComplex_restrictFunctor_ι U I
  have := Scheme.Modules.isKInjective_mapHomologicalComplex_restrictFunctor_of_isIso
    hU.isoSpec.inv (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex _).obj I)
  have : IsIso ((derivedGlobalSectionsOverUnit (𝟙 (Spec Γ(X, U)))).app
      (((Scheme.Modules.restrictFunctor U.ι).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapHomotopyCategory
          (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I))) :=
    DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective
      (homotopyGlobalSectionsOver (𝟙 (Spec Γ(X, U))))
      (derivedGlobalSectionsOver (𝟙 (Spec Γ(X, U))))
      (derivedGlobalSectionsOverUnit (𝟙 (Spec Γ(X, U))))
      (((Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
  dsimp only [derivedSectionsSpecUnit]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

/-- The natural isomorphism `RΓ(Spec Γ(X, U), (-)|_U) ≅ RΓ(U, -)`. -/
public def derivedSectionsSpecIso :
    hU.derivedSectionsSpecFunctor ≅ derivedSectionsUnbounded X U :=
  haveI := hU.isRightDerivedFunctor_derivedSectionsSpecUnit
  Functor.rightDerivedNatIso hU.derivedSectionsSpecFunctor (derivedSectionsUnbounded X U)
    hU.derivedSectionsSpecUnit (derivedSectionsUnboundedUnit X U)
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) (Iso.refl _)

/-- For every `E` in `D(𝒪_X)`, `RΓ(Spec Γ(X, U), E|_U) ≅ RΓ(U, E)`. -/
public theorem nonempty_iso_derivedSectionsSpec (E : DerivedCategory X.Modules) :
    Nonempty (hU.derivedSectionsSpec E ≅ (derivedSectionsUnbounded X U).obj E) :=
  ⟨hU.derivedSectionsSpecIso.app E⟩

end IsAffineOpen

/-! ### Relative pseudo-coherence and derived sections -/

section Comparison

variable {X S : Scheme.{u}}

/-- If `E` has quasi-coherent cohomology, then `E|_U` is the object associated with `RΓ(U, E)`, for
every affine open `U`. -/
public theorem affineDerivedSectionsPresentation (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) :
    AffineDerivedSectionsPresentation E :=
  fun _ hU ↦ ⟨hU.derivedSectionsSpec E, hU.nonempty_iso_derivedTilde_derivedSectionsSpec E hE,
    hU.nonempty_iso_derivedSectionsSpec E⟩

/-- Let `f : X ⟶ S` be locally of finite type and `E` an object of `D_QCoh(𝒪_X)`. The following are
equivalent: `E` is `m`-pseudo-coherent relative to `S`; for some affine open coverings of `S` and of
the inverse images, the complexes `RΓ(U, E)` are `m`-pseudo-coherent relative to `Γ(S, V)`; the same
for all affine opens `U ⊆ f⁻¹(V)`. -/
@[stacks 09VF]
public theorem derivedSectionsPseudoCoherentComparison' (f : X ⟶ S) [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) (m : ℤ) :
    DerivedSectionsPseudoCoherentComparison' f E hE m := by
  have hpres := affineDerivedSectionsPresentation E hE
  tfae_have 1 → 3 := fun h U hU V hV e ↦
    (hpres.isPseudoCoherentFromOnAffinePair_iff f m hU hV e).1
      ((Scheme.Hom.isPseudoCoherentFrom_iff_forall_affinePair f E m).1 h ⟨U, hU⟩ ⟨V, hV⟩ e)
  tfae_have 3 → 2 := exists_affineCover_derivedSectionsPseudoCoherentOn' f E m
  tfae_have 2 → 1 := by
    rintro ⟨ι, V, hVtop, hcov⟩
    refine ⟨ι, V, hVtop, fun i ↦ ?_⟩
    obtain ⟨κ, U, hUtop, hmem⟩ := hcov i
    refine ⟨κ, U, hUtop, fun j ↦ ?_⟩
    obtain ⟨hle, hpc⟩ := hmem j
    exact ⟨hle, (hpres.isPseudoCoherentFromOnAffinePair_iff f m (U j).2 (V i).2 hle).2 hpc⟩
  tfae_finish

end Comparison

end AlgebraicGeometry

end
