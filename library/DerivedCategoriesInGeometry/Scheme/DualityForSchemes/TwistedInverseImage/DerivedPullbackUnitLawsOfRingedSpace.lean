/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/
DerivedPullbackUnitLawsOfRingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.DerivedIdentityFunctorComparison
public import Preliminaries.DerivedCategories.HomotopyCategoryTransition
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact

/-!
# Derived pullback along the identity of a ringed space

For composable morphisms `f`, `g` of ringed spaces there is the isomorphism
`Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of [Stacks, Tag 0D5S].  If one of the morphisms is an identity, it is the
whiskered isomorphism `L(𝟙)^* ≅ 𝟭`.  The same holds for pullback and pushforward of sheaves of
modules, and for pullback on homotopy categories of complexes.  All derived categories are arbitrary
models.

## Main definitions

* `DCAG.DerivedPullback.Composition.derivedPullbackIdIsoOfRingedSpace`: the isomorphism
  `L(𝟙 X)^* ≅ 𝟭`.

## Main results

* `DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical_id_comp_anyModel`,
  `DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical_comp_id_anyModel`: the unit laws
  for derived pullback.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open RingedSpaceModuleAdjunction (ModuleSheaves modulePullback modulePushforward
  modulePullbackId modulePushforwardId modulePushforwardComp
  modulePullbackPushforwardAdjunction preservesFiniteColimits_modulePullback)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPullbackComparison
  pullbackOnHomotopy)

universe w₁ w₂ w₃ u

namespace DCAG.DerivedPullback.Composition

/-! ### Pullback of modules along an identity morphism -/

section Degreewise

variable {X Y Z : RingedSpace.{u, u}}

/-- **The left unit law for the composition of pushforwards of modules.** -/
theorem modulePushforwardComp_id_comp (g : Y ⟶ Z) :
    modulePushforwardComp (𝟙 Y) g =
      isoWhiskerRight (modulePushforwardId Y) (modulePushforward g) ≪≫
        leftUnitor (modulePushforward g) :=
  Iso.ext (NatTrans.ext (funext fun _ ↦ rfl))

/-- **The right unit law for the composition of pushforwards of modules.** -/
theorem modulePushforwardComp_comp_id (f : X ⟶ Y) :
    modulePushforwardComp f (𝟙 Y) =
      isoWhiskerLeft (modulePushforward f) (modulePushforwardId Y) ≪≫
        rightUnitor (modulePushforward f) :=
  Iso.ext (NatTrans.ext (funext fun _ ↦ rfl))

/-- **The left unit law for the composition of pullbacks of modules.** -/
theorem modulePullbackComp_id_comp (g : Y ⟶ Z) :
    modulePullbackComp (𝟙 Y) g =
      isoWhiskerLeft (modulePullback g) (modulePullbackId Y) ≪≫
        rightUnitor (modulePullback g) :=
  Adjunction.leftAdjointCompIso_comp_id (modulePullbackPushforwardAdjunction g)
    (modulePullbackPushforwardAdjunction (𝟙 Y)) _ _ (modulePushforwardComp_id_comp g)

/-- **The right unit law for the composition of pullbacks of modules.** -/
theorem modulePullbackComp_comp_id (f : X ⟶ Y) :
    modulePullbackComp f (𝟙 Y) =
      isoWhiskerRight (modulePullbackId Y) (modulePullback f) ≪≫
        leftUnitor (modulePullback f) :=
  Adjunction.leftAdjointCompIso_id_comp (modulePullbackPushforwardAdjunction (𝟙 Y))
    (modulePullbackPushforwardAdjunction f) _ _ (modulePushforwardComp_comp_id f)

/-- Morphisms of complexes that agree in each degree have equal classes in the homotopy category. -/
private theorem quotient_map_eq_of_f_eq {C : Type*} [Category C] [Preadditive C]
    {c : ComplexShape ℤ} {K L : HomologicalComplex C c} {φ ψ : K ⟶ L} (h : ∀ i, φ.f i = ψ.f i) :
    (HomotopyCategory.quotient C c).map φ = (HomotopyCategory.quotient C c).map ψ :=
  congrArg _ (HomologicalComplex.hom_ext _ _ h)

/-- **The left unit law for the composition of pullbacks on homotopy categories of complexes.** -/
theorem pullbackOnHomotopyCompIso_id_comp (g : Y ⟶ Z)
    (K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ)) :
    (pullbackOnHomotopyCompIso (𝟙 Y) g).hom.app K =
      (mapHomotopyCategoryToId (modulePullback (𝟙 Y)) (modulePullbackId Y)).app
        (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) := by
  refine Eq.trans (mapHomotopyCategoryCompIso_hom_app _ (ComplexShape.up ℤ) K) ?_
  refine Eq.trans ?_ (mapHomotopyCategoryToId_app_quotient (modulePullback (𝟙 Y))
    (modulePullbackId Y)
    (((modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.as)).symm
  refine quotient_map_eq_of_f_eq fun i ↦ ?_
  simpa using NatTrans.congr_app (congrArg Iso.hom (modulePullbackComp_id_comp g)) (K.as.X i)

/-- **The right unit law for the composition of pullbacks on homotopy categories of complexes.** -/
theorem pullbackOnHomotopyCompIso_comp_id (f : X ⟶ Y)
    (K : HomotopyCategory (ModuleSheaves Y) (ComplexShape.up ℤ)) :
    (pullbackOnHomotopyCompIso f (𝟙 Y)).hom.app K =
      ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map
        ((mapHomotopyCategoryToId (modulePullback (𝟙 Y)) (modulePullbackId Y)).app K) := by
  have hR : ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map
          ((mapHomotopyCategoryToId (modulePullback (𝟙 Y)) (modulePullbackId Y)).app K) =
      (HomotopyCategory.quotient (ModuleSheaves X) (ComplexShape.up ℤ)).map
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex (modulePullbackId Y).hom
              (ComplexShape.up ℤ)).app K.as ≫
            (Functor.mapHomologicalComplexIdIso (ModuleSheaves Y)
              (ComplexShape.up ℤ)).hom.app K.as)) :=
    CategoryTheory.Functor.congr_map ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ))
      (mapHomotopyCategoryToId_app_quotient (modulePullback (𝟙 Y)) (modulePullbackId Y) K.as)
  rw [hR]
  refine Eq.trans (mapHomotopyCategoryCompIso_hom_app _ (ComplexShape.up ℤ) K) ?_
  refine quotient_map_eq_of_f_eq fun i ↦ ?_
  simpa using NatTrans.congr_app (congrArg Iso.hom (modulePullbackComp_comp_id f)) (K.as.X i)

end Degreewise

/-! ### Derived pullback along an identity morphism -/

section Identity

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{w₁} (ModuleSheaves X)]

omit [HasDerivedCategory (ModuleSheaves X)] in
/-- Pullback of modules along the identity of a ringed space is left exact. -/
theorem preservesFiniteLimits_modulePullback_id :
    PreservesFiniteLimits (modulePullback (𝟙 X)) :=
  preservesFiniteLimits_of_natIso (modulePullbackId X).symm

/-- **Derived pullback along the identity of a ringed space is isomorphic to the identity.** -/
abbrev derivedPullbackIdIsoOfRingedSpace :
    derivedPullback (𝟙 X) ≅ 𝟭 (DerivedCategory (ModuleSheaves X)) :=
  haveI := preservesFiniteLimits_modulePullback_id X
  haveI := preservesFiniteColimits_modulePullback (𝟙 X)
  CategoryTheory.leftDerivedToIdIso (modulePullback (𝟙 X)) (modulePullbackId X)
    (derivedPullback (𝟙 X)) (derivedPullbackComparison (𝟙 X))

/-- On the class of a complex, the isomorphism `L(𝟙 X)^* ≅ 𝟭` is the comparison `L(𝟙 X)^* ⟶ (𝟙 X)^*`
followed by the class of the degreewise isomorphism `(𝟙 X)^* ≅ 𝟭`. -/
theorem derivedPullbackComparison_id_comp_map_mapHomotopyCategoryToId
    (M : HomotopyCategory (ModuleSheaves X) (ComplexShape.up ℤ)) :
    (derivedPullbackComparison (𝟙 X)).app M ≫
        DerivedCategory.Qh.map
          ((mapHomotopyCategoryToId (modulePullback (𝟙 X)) (modulePullbackId X)).app M) =
      (derivedPullbackIdIsoOfRingedSpace X).hom.app (DerivedCategory.Qh.obj M) := by
  have := preservesFiniteLimits_modulePullback_id X
  have := preservesFiniteColimits_modulePullback (𝟙 X)
  exact CategoryTheory.leftDerivedToIdIso_hom_app_Qh (modulePullback (𝟙 X))
    (modulePullbackId X) (derivedPullback (𝟙 X)) (derivedPullbackComparison (𝟙 X)) M

end Identity

/-! ### The unit laws for derived pullback -/

section Derived

variable {X Y Z : RingedSpace.{u, u}}
  [HasDerivedCategory.{w₁} (ModuleSheaves X)] [HasDerivedCategory.{w₂} (ModuleSheaves Y)]
  [HasDerivedCategory.{w₃} (ModuleSheaves Z)]

/-- **The left unit law for the composition of derived pullbacks**, [Stacks, Tag 0D5S]: the
isomorphism `Lg^* ⋙ L(𝟙 Y)^* ≅ L(𝟙 Y ≫ g)^*` is the whiskered isomorphism `L(𝟙 Y)^* ≅ 𝟭`. -/
theorem derivedPullbackCompIsoCanonical_id_comp_anyModel (g : Y ⟶ Z) :
    derivedPullbackCompIsoCanonical (𝟙 Y) g =
      isoWhiskerLeft (derivedPullback g) (derivedPullbackIdIsoOfRingedSpace Y) ≪≫
        rightUnitor (derivedPullback g) := by
  refine Iso.ext (Functor.leftDerived_ext (LF := derivedPullback (𝟙 Y ≫ g))
    (α := derivedPullbackComparison (𝟙 Y ≫ g))
    (W := HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ)) _ _ _ ?_)
  ext K
  have hL : (derivedPullbackCompIsoCanonical (𝟙 Y) g).hom.app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison (𝟙 Y ≫ g)).app K =
      (derivedPullback (𝟙 Y)).map ((derivedPullbackComparison g).app K) ≫
        (derivedPullbackComparison (𝟙 Y)).app
            (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
          DerivedCategory.Qh.map ((pullbackOnHomotopyCompIso (𝟙 Y) g).hom.app K) :=
    Functor.leftDerived_fac_app _ _
      (HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ)) _ _ K
  have hfac : (derivedPullbackComparison (𝟙 Y)).app
          (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((pullbackOnHomotopyCompIso (𝟙 Y) g).hom.app K) =
      (derivedPullbackIdIsoOfRingedSpace Y).hom.app
        (DerivedCategory.Qh.obj
          (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) := by
    rw [pullbackOnHomotopyCompIso_id_comp g K]
    exact derivedPullbackComparison_id_comp_map_mapHomotopyCategoryToId Y _
  refine Eq.trans ?_ (congrArg (fun z ↦ z ≫ (derivedPullbackComparison g).app K)
    (Category.comp_id ((derivedPullbackIdIsoOfRingedSpace Y).hom.app
      ((derivedPullback g).obj (DerivedCategory.Qh.obj K))))).symm
  exact hL.trans (hfac ▸ (derivedPullbackIdIsoOfRingedSpace Y).hom.naturality _)

/-- `Lf^*` of the comparison `L(𝟙 Y)^* ⟶ (𝟙 Y)^*` followed by `Lf^*` of the class of the degreewise
isomorphism `(𝟙 Y)^* ≅ 𝟭` is `Lf^*` of the isomorphism `L(𝟙 Y)^* ≅ 𝟭`. -/
private theorem map_derivedPullbackComparison_id_comp (f : X ⟶ Y)
    (K : HomotopyCategory (ModuleSheaves Y) (ComplexShape.up ℤ)) :
    (derivedPullback f).map ((derivedPullbackComparison (𝟙 Y)).app K) ≫
        (derivedPullback f).map
          (DerivedCategory.Qh.map
            ((mapHomotopyCategoryToId (modulePullback (𝟙 Y)) (modulePullbackId Y)).app K)) =
      (derivedPullback f).map
        ((derivedPullbackIdIsoOfRingedSpace Y).hom.app (DerivedCategory.Qh.obj K)) :=
  Eq.trans ((derivedPullback f).map_comp _ _).symm
    (CategoryTheory.Functor.congr_map (derivedPullback f)
      (derivedPullbackComparison_id_comp_map_mapHomotopyCategoryToId Y K))

/-- **The right unit law for the composition of derived pullbacks**, [Stacks, Tag 0D5S]: the
isomorphism `L(𝟙 Y)^* ⋙ Lf^* ≅ L(f ≫ 𝟙 Y)^*` is the whiskered isomorphism `L(𝟙 Y)^* ≅ 𝟭`. -/
theorem derivedPullbackCompIsoCanonical_comp_id_anyModel (f : X ⟶ Y) :
    derivedPullbackCompIsoCanonical f (𝟙 Y) =
      isoWhiskerRight (derivedPullbackIdIsoOfRingedSpace Y) (derivedPullback f) ≪≫
        leftUnitor (derivedPullback f) := by
  refine Iso.ext (Functor.leftDerived_ext (LF := derivedPullback (f ≫ 𝟙 Y))
    (α := derivedPullbackComparison (f ≫ 𝟙 Y))
    (W := HomotopyCategory.quasiIso (ModuleSheaves Y) (ComplexShape.up ℤ)) _ _ _ ?_)
  ext K
  have hL : (derivedPullbackCompIsoCanonical f (𝟙 Y)).hom.app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison (f ≫ 𝟙 Y)).app K =
      (derivedPullback f).map ((derivedPullbackComparison (𝟙 Y)).app K) ≫
        (derivedPullbackComparison f).app
            (((modulePullback (𝟙 Y)).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
          DerivedCategory.Qh.map ((pullbackOnHomotopyCompIso f (𝟙 Y)).hom.app K) :=
    Functor.leftDerived_fac_app _ _
      (HomotopyCategory.quasiIso (ModuleSheaves Y) (ComplexShape.up ℤ)) _ _ K
  have hfac : (derivedPullbackComparison f).app
          (((modulePullback (𝟙 Y)).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((pullbackOnHomotopyCompIso f (𝟙 Y)).hom.app K) =
      (derivedPullback f).map
          (DerivedCategory.Qh.map
            ((mapHomotopyCategoryToId (modulePullback (𝟙 Y)) (modulePullbackId Y)).app K)) ≫
        (derivedPullbackComparison f).app K := by
    rw [pullbackOnHomotopyCompIso_comp_id f K]
    exact ((derivedPullbackComparison f).naturality _).symm
  have hmap := map_derivedPullbackComparison_id_comp f K
  refine Eq.trans ?_ (congrArg (fun z ↦ z ≫ (derivedPullbackComparison f).app K)
    (Category.comp_id ((derivedPullback f).map
      ((derivedPullbackIdIsoOfRingedSpace Y).hom.app (DerivedCategory.Qh.obj K))))).symm
  exact hL.trans (hfac ▸ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmap))

end Derived

end DCAG.DerivedPullback.Composition

end
