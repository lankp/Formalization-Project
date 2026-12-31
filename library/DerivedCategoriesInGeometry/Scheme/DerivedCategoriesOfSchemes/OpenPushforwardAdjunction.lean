/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenPushforwardAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; names,
docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EventualExtVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDevissage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationHomology
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Derived pushforward along an open immersion on all and on quasi-coherent modules

Let `j : U ⟶ X` be the inclusion of an open subscheme.  The derived pushforward
`Rj_* : D(𝒪_U) ⥤ D(𝒪_X)` is fully faithful and right adjoint to restriction, and so is, for `j`
quasi-compact, the right derived functor `Φ : D(QCoh(𝒪_U)) ⥤ D(QCoh(𝒪_X))` of `j_*` on
quasi-coherent modules.  If `E` and `Rj_*(E|_U)` are supported on a closed set `T`, then the third
vertex of the triangle `E ⟶ Rj_*(E|_U) ⟶ G` is supported on `T ∖ U`.  These are steps of the proof
of [Stacks, Tag 09T6].

A right derived functor is defined by a unit on the homotopy category or on the category of
complexes.  The two are compared here, for functors with enough K-injective complexes.

## Main definitions

* `DCAG.DerivedQCoh.modulesRestrict` and `DCAG.DerivedQCoh.quasicoherentRestrict`: restriction to an
  open subscheme, on all and on quasi-coherent modules.
* `DCAG.DerivedQCoh.cochainUnitOfHomotopyUnit`: the unit on complexes of a unit on the homotopy
  category.
* `DCAG.DerivedQCoh.derivedFunctorIsoOfHomotopyUnit`: right derived functors for the two kinds of
  units are isomorphic.
* `DCAG.DerivedQCoh.derivedQuasicoherentPushforward`: the right derived functor of `f_*` on
  quasi-coherent modules.
* `DCAG.DerivedQCoh.derivedQuasicoherentRestrictPushforwardAdjunction`: the derived adjunction of
  restriction and pushforward on quasi-coherent modules.
* `DCAG.DerivedQCoh.derivedQuasicoherentRestrictCompι`: restriction commutes with
  `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)`.

## Main results

* `DCAG.DerivedQCoh.isRightDerivedFunctor_cochainUnitOfHomotopyUnit`: a right derived functor on the
  homotopy category is one on complexes.
* `DCAG.DerivedQCoh.exists_derivedRestriction_triangle`: the triangle `E ⟶ Rj_*(E|_U) ⟶ G`.
* `DCAG.DerivedQCoh.fullyFaithful_derivedPushforward` and
  `DCAG.DerivedQCoh.fullyFaithful_derivedQuasicoherentPushforward`: `Rj_*` and `Φ` are fully
  faithful.

## Implementation notes

The derived categories are taken in the locally small model.  The categories `X.Modules` and
`SheafOfModules X.ringCatSheaf`, and the two forms `U.toScheme.ringCatSheaf` and
`resRing U X.ringCatSheaf` of the structure sheaf of `U`, are definitionally equal, but instances
are found for each separately.

## References

* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated ExtensionByZeroModules TopologicalSpace

universe w u

namespace DCAG.DerivedQCoh

attribute [local instance] Scheme.Modules.restrictFunctor_preservesFiniteLimits

/-! ### Restriction of modules to an open subscheme -/

/-- Restriction of modules to an open subscheme, on the categories
`SheafOfModules X.ringCatSheaf`. -/
def modulesRestrict {X : Scheme.{u}} (U : X.Opens) :
    SheafOfModules.{u} X.ringCatSheaf ⥤ SheafOfModules.{u} U.toScheme.ringCatSheaf :=
  Scheme.Modules.restrictFunctor U.ι

/-- Restriction of modules to an open subscheme is additive. -/
instance modulesRestrict_additive {X : Scheme.{u}} (U : X.Opens) :
    (modulesRestrict U).Additive :=
  inferInstanceAs ((Scheme.Modules.restrictFunctor U.ι).Additive)

/-- Restriction of modules to an open subscheme is left exact. -/
instance modulesRestrict_preservesFiniteLimits {X : Scheme.{u}} (U : X.Opens) :
    PreservesFiniteLimits (modulesRestrict U) :=
  Scheme.Modules.restrictFunctor_preservesFiniteLimits U.ι

/-- Restriction of modules to an open subscheme is right exact. -/
instance modulesRestrict_preservesFiniteColimits {X : Scheme.{u}} (U : X.Opens) :
    PreservesFiniteColimits (modulesRestrict U) :=
  inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι))

/-- Restriction of modules to an open subscheme is additive, with values in modules over
`resRing U X.ringCatSheaf`. -/
instance modulesRestrict_additive_resRing {X : Scheme.{u}} (U : X.Opens) :
    (modulesRestrict U : SheafOfModules.{u} X.ringCatSheaf ⥤
      SheafOfModules.{u} (resRing U X.ringCatSheaf)).Additive :=
  inferInstanceAs ((Scheme.Modules.restrictFunctor U.ι).Additive)

/-- Restriction of modules to an open subscheme is left exact, with values in modules over
`resRing U X.ringCatSheaf`. -/
instance modulesRestrict_preservesFiniteLimits_resRing {X : Scheme.{u}} (U : X.Opens) :
    PreservesFiniteLimits (modulesRestrict U : SheafOfModules.{u} X.ringCatSheaf ⥤
      SheafOfModules.{u} (resRing U X.ringCatSheaf)) :=
  Scheme.Modules.restrictFunctor_preservesFiniteLimits U.ι

/-- Restriction of modules to an open subscheme is right exact, with values in modules over
`resRing U X.ringCatSheaf`. -/
instance modulesRestrict_preservesFiniteColimits_resRing {X : Scheme.{u}} (U : X.Opens) :
    PreservesFiniteColimits (modulesRestrict U : SheafOfModules.{u} X.ringCatSheaf ⥤
      SheafOfModules.{u} (resRing U X.ringCatSheaf)) :=
  inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι))

/-- Restriction of modules to an open subscheme is the functor `ExtensionByZeroModules.jStar`. -/
theorem modulesRestrict_eq_jStar {X : Scheme.{u}} (U : X.Opens) :
    (modulesRestrict U : SheafOfModules.{u} X.ringCatSheaf ⥤
      SheafOfModules.{u} (resRing U X.ringCatSheaf)) = jStar U X.ringCatSheaf :=
  (DCAG.Duality.OpenImmersion.jStar_eq_restrictFunctor X U).symm

/-! ### Units on the homotopy category and on complexes -/

section Bridge

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  (G : A ⥤ B) [G.Additive] (R : DerivedCategory A ⥤ DerivedCategory B)
  (β : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ R)

/-- **The natural transformation of functors on complexes of a natural transformation `β` of
functors on the homotopy category**, for the functor that `G` induces. -/
def cochainUnitOfHomotopyUnit :
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ R :=
  (DCAG.DerivedModel.mapHomotopyCategoryCompQhIso G).inv ≫
    Functor.whiskerLeft (HomotopyCategory.quotient A (ComplexShape.up ℤ)) β ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (DerivedCategory.quotientCompQhIso A).hom R

/-- The value of `cochainUnitOfHomotopyUnit` at a complex. -/
lemma cochainUnitOfHomotopyUnit_app (K : CochainComplex A ℤ) :
    (cochainUnitOfHomotopyUnit G R β).app K =
      (DCAG.DerivedModel.mapHomotopyCategoryCompQhIso G).inv.app K ≫
        β.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) ≫
        R.map ((DerivedCategory.quotientCompQhIso A).hom.app K) := by
  simp [cochainUnitOfHomotopyUnit]

variable [IsGrothendieckAbelian.{w} A]
  (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
    I.IsKInjective ∧ QuasiIso f)
  [R.IsRightDerivedFunctor β (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]

include hA in
/-- **A total right derived functor for a unit on the homotopy category is one for the unit on
complexes**, if every complex has a quasi-isomorphism to a K-injective one. -/
theorem isRightDerivedFunctor_cochainUnitOfHomotopyUnit :
    R.IsRightDerivedFunctor (cochainUnitOfHomotopyUnit G R β)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) := by
  have hInv : DCAG.Injectives.KInjectiveResolution.InvertsQuasiIsoOfIsKInjective
      (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) := by
    intro K L s hK hL hs
    exact Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).2
        (DCAG.Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
          G s hK hL hs))
  refine (DCAG.Injectives.KInjectiveResolution.isRightDerivedFunctor_iff_isIso_app_of_isKInjective
    DerivedCategory.Q R _ hInv).2 fun K hK ↦ ?_
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hA).2
    DerivedCategory.Qh R β K hK
  rw [cochainUnitOfHomotopyUnit_app]
  infer_instance

include hA in
/-- **Total right derived functors of `G` for a unit on complexes and for a unit on the homotopy
category are isomorphic**, if every complex has a quasi-isomorphism to a K-injective one. -/
def derivedFunctorIsoOfHomotopyUnit (R' : DerivedCategory A ⥤ DerivedCategory B)
    (α : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ R')
    [R'.IsRightDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))] :
    R' ≅ R :=
  haveI := isRightDerivedFunctor_cochainUnitOfHomotopyUnit G R β hA
  Functor.rightDerivedNatIso R' R α (cochainUnitOfHomotopyUnit G R β)
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (Iso.refl _)

end Bridge

/-! ### Derived pushforward of modules -/

/-- A total right derived functor of `f_*` for a unit on complexes is isomorphic to
`DCAG.Duality.derivedPushforward f`. -/
def derivedPushforwardIsoOfCochainUnit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (Rf : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules)
    (ηf : (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ Rf)
    [Rf.IsRightDerivedFunctor ηf (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))] :
    Rf ≅ DCAG.Duality.derivedPushforward f :=
  derivedFunctorIsoOfHomotopyUnit (Scheme.Modules.pushforward f)
    (DCAG.Duality.derivedPushforward f)
    ((DCAG.Duality.homotopyPushforward f).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))
    (AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X) Rf ηf

/-- **Derived pushforward along an open immersion of schemes is fully faithful.** -/
theorem fullyFaithful_derivedPushforward {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] :
    Nonempty (DCAG.Duality.derivedPushforward j).FullyFaithful :=
  ⟨(DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction
    j).fullyFaithfulROfIsIsoCounit⟩

/-- **Let `U ⊆ X` be open and `E` an object of `D(𝒪_X)`.  If `E` and `Rj_*(E|_U)` have cohomology
supported on a closed set `T`, then the third vertex of a distinguished triangle on `E ⟶ Rj_*(E|_U)`
has cohomology supported on `T ∖ U`** (compare the proof of [Stacks, Tag 09T6]). -/
theorem exists_derivedRestriction_triangle (X : Scheme.{u}) (U : X.Opens) (T : Set X)
    (hT : IsClosed T) (E : DerivedCategory X.Modules)
    (hE : AlgebraicGeometry.CohomologySupportedOn X.ringCatSheaf T E)
    (hPush : AlgebraicGeometry.CohomologySupportedOn X.ringCatSheaf T
      ((DCAG.Duality.derivedPushforward U.ι).obj
        ((DCAG.Duality.OpenImmersion.derivedRestrict U.ι).obj E))) :
    ∃ S : Triangle (DerivedCategory X.Modules),
      S.obj₁ = E ∧
        S.obj₂ = (DCAG.Duality.derivedPushforward U.ι).obj
          ((DCAG.Duality.OpenImmersion.derivedRestrict U.ι).obj E) ∧
        S ∈ distTriang _ ∧
        AlgebraicGeometry.CohomologySupportedOn X.ringCatSheaf (T \ U)
          S.obj₃ := by
  let a := DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction U.ι
  have hres : IsIso ((DCAG.Duality.OpenImmersion.derivedRestrict U.ι).map (a.unit.app E)) :=
    isIso_of_comp_hom_eq_id _ (a.left_triangle_components E)
  obtain ⟨G, g, δ, hDist, hG⟩ :=
    @exists_cocone_supportedOn_inter_compl _ X.ringCatSheaf T hT U (modulesRestrict U)
      (modulesRestrict_eq_jStar U) (modulesRestrict_additive_resRing U)
      (modulesRestrict_preservesFiniteLimits_resRing U)
      (modulesRestrict_preservesFiniteColimits_resRing U) _ _ (a.unit.app E) hE hPush hres
  exact ⟨Triangle.mk (a.unit.app E) g δ, rfl, rfl, hDist,
    fun i x hx ↦ hG i x fun h ↦ hx ⟨h.1, h.2⟩⟩

/-! ### Derived pushforward of quasi-coherent modules -/

section QuasiCoherent

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- Every complex of quasi-coherent modules has a quasi-isomorphism to a K-injective one ([Stacks,
Tag 079P]). -/
theorem exists_quasiIso_isKInjective_quasicoherentModules (Z : Scheme.{u})
    (K : CochainComplex (Scheme.QuasicoherentModules Z) ℤ) :
    ∃ (I : CochainComplex (Scheme.QuasicoherentModules Z) ℤ) (g : K ⟶ I),
      I.IsKInjective ∧ QuasiIso g :=
  ⟨_, (DCAG.Injectives.kInjectiveResolutionInclusion
    (Scheme.QuasicoherentModules Z)).app K, inferInstance, inferInstance⟩

/-- If pushforward of modules along `f` is fully faithful, then so is pushforward of quasi-coherent
modules. -/
theorem fullyFaithful_quasicoherentPushforward [(Scheme.Modules.pushforward f).Full]
    [(Scheme.Modules.pushforward f).Faithful] :
    Nonempty (quasicoherentPushforward f).FullyFaithful :=
  have : (pushforwardSheafOfModules f).Full :=
    inferInstanceAs ((Scheme.Modules.pushforward f).Full)
  have : (pushforwardSheafOfModules f).Faithful :=
    inferInstanceAs ((Scheme.Modules.pushforward f).Faithful)
  ⟨Functor.FullyFaithful.ofCompFaithful
    ((Functor.FullyFaithful.ofFullyFaithful
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙
        pushforwardSheafOfModules f)).ofIso (quasicoherentPushforwardCompιIso f).symm)⟩

/-- **The total right derived functor `D(QCoh(𝒪_X)) ⥤ D(QCoh(𝒪_Y))`** of pushforward of
quasi-coherent modules, for `f` quasi-compact and quasi-separated. -/
abbrev derivedQuasicoherentPushforward :
    DerivedCategory (Scheme.QuasicoherentModules X) ⥤
      DerivedCategory (Scheme.QuasicoherentModules Y) :=
  haveI := DCAG.Duality.hasRightDerivedFunctor_of_isGrothendieckAbelian
    ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ))

/-- The unit of the total right derived functor `derivedQuasicoherentPushforward`. -/
abbrev derivedQuasicoherentPushforwardUnit :
    (quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedQuasicoherentPushforward f :=
  haveI := DCAG.Duality.hasRightDerivedFunctor_of_isGrothendieckAbelian
    ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ))

/-- The functor `derivedQuasicoherentPushforward` is a total right derived functor of pushforward of
quasi-coherent modules. -/
instance derivedQuasicoherentPushforward_isRightDerivedFunctor :
    (derivedQuasicoherentPushforward f).IsRightDerivedFunctor
      (derivedQuasicoherentPushforwardUnit f)
      (HomotopyCategory.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ)) :=
  have := DCAG.Duality.hasRightDerivedFunctor_of_isGrothendieckAbelian
    ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  inferInstance

/-- A total right derived functor of `f_*` on quasi-coherent modules for a unit on complexes is
isomorphic to `derivedQuasicoherentPushforward f`. -/
def derivedQuasicoherentPushforwardIsoOfCochainUnit
    (Φ : DerivedCategory (Scheme.QuasicoherentModules X) ⥤
      DerivedCategory (Scheme.QuasicoherentModules Y))
    (ηΦ : (quasicoherentPushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ Φ)
    [Φ.IsRightDerivedFunctor ηΦ
      (HomologicalComplex.quasiIso (Scheme.QuasicoherentModules X) (ComplexShape.up ℤ))] :
    Φ ≅ derivedQuasicoherentPushforward f :=
  derivedFunctorIsoOfHomotopyUnit (quasicoherentPushforward f)
    (derivedQuasicoherentPushforward f) (derivedQuasicoherentPushforwardUnit f)
    (exists_quasiIso_isKInjective_quasicoherentModules X) Φ ηΦ

end QuasiCoherent

/-! ### Restriction of quasi-coherent modules to an open subscheme -/

section QuasicoherentRestrict

variable {X : Scheme.{u}} (U : X.Opens)

/-- **Restriction of quasi-coherent modules to an open subscheme.** -/
def quasicoherentRestrict :
    Scheme.QuasicoherentModules X ⥤ Scheme.QuasicoherentModules U.toScheme :=
  (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).lift
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙ modulesRestrict U) fun M ↦
      have : M.obj.IsQuasicoherent := M.property
      Scheme.Modules.isQuasicoherent_restrictFunctor U.ι M.obj

/-- Restriction of quasi-coherent modules followed by the inclusion is the restriction of
modules. -/
def quasicoherentRestrictCompι :
    quasicoherentRestrict U ⋙ (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙ modulesRestrict U :=
  ObjectProperty.liftCompιIso _ _ _

/-- Restriction of quasi-coherent modules is additive. -/
instance quasicoherentRestrict_additive : (quasicoherentRestrict U).Additive :=
  have : (quasicoherentRestrict U ⋙
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι).Additive :=
    Functor.additive_of_iso (quasicoherentRestrictCompι U).symm
  Functor.additive_of_comp_faithful _
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι

/-- Restriction of quasi-coherent modules is left exact. -/
instance quasicoherentRestrict_preservesFiniteLimits :
    PreservesFiniteLimits (quasicoherentRestrict U) :=
  have : PreservesFiniteLimits (quasicoherentRestrict U ⋙
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι) :=
    preservesFiniteLimits_of_natIso (quasicoherentRestrictCompι U).symm
  preservesFiniteLimits_of_reflects_of_preserves _
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι

/-- Restriction of quasi-coherent modules is right exact. -/
instance quasicoherentRestrict_preservesFiniteColimits :
    PreservesFiniteColimits (quasicoherentRestrict U) :=
  have : PreservesFiniteColimits (quasicoherentRestrict U ⋙
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι) :=
    preservesFiniteColimits_of_natIso (quasicoherentRestrictCompι U).symm
  preservesFiniteColimits_of_reflects_of_preserves _
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι

variable [QuasiCompact U.ι] [QuasiSeparated U.ι]

/-- **Restriction is left adjoint to pushforward on quasi-coherent modules.** -/
def quasicoherentRestrictPushforwardAdjunction :
    quasicoherentRestrict U ⊣ quasicoherentPushforward U.ι :=
  (Scheme.Modules.restrictAdjunction U.ι).restrictFullyFaithful
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).fullyFaithfulι
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).fullyFaithfulι
    (quasicoherentRestrictCompι U).symm (quasicoherentPushforwardCompιIso U.ι).symm

/-- **Restriction is left adjoint to derived pushforward on `D(QCoh)`** (see also [Stacks, Tag
09T5]). -/
def derivedQuasicoherentRestrictPushforwardAdjunction :
    (quasicoherentRestrict U).mapDerivedCategory ⊣ derivedQuasicoherentPushforward U.ι :=
  DCAG.SmallDerivedCategory.derivedAdjunction (quasicoherentRestrictPushforwardAdjunction U)
    (Iso.refl _) (derivedQuasicoherentPushforwardUnit U.ι)
    (exists_quasiIso_isKInjective_quasicoherentModules U.toScheme)

/-- **The derived pushforward `D(QCoh(𝒪_U)) ⥤ D(QCoh(𝒪_X))` from an open subscheme is fully
faithful.** -/
theorem fullyFaithful_derivedQuasicoherentPushforward :
    Nonempty (derivedQuasicoherentPushforward U.ι).FullyFaithful := by
  obtain ⟨ff⟩ := fullyFaithful_quasicoherentPushforward U.ι
  have := ff.full
  have := ff.faithful
  have : IsIso (derivedQuasicoherentRestrictPushforwardAdjunction U).counit :=
    DCAG.SmallDerivedCategory.isIso_derivedAdjunction_counit
      (quasicoherentRestrictPushforwardAdjunction U) (Iso.refl _)
      (derivedQuasicoherentPushforwardUnit U.ι)
      (exists_quasiIso_isKInjective_quasicoherentModules U.toScheme)
  exact ⟨(derivedQuasicoherentRestrictPushforwardAdjunction U).fullyFaithfulROfIsIsoCounit⟩

/-- **Restriction commutes with the functors induced by the inclusion of the quasi-coherent
modules**: for `U ⊆ X` open the square

```
D(QCoh(𝒪_X)) ----> D(QCoh(𝒪_U))
     |                  |
     v                  v
  D(𝒪_X) ----------> D(𝒪_U)
```

commutes. -/
def derivedQuasicoherentRestrictCompι :
    (quasicoherentRestrict U).mapDerivedCategory ⋙
        (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι.mapDerivedCategory ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⋙
        (modulesRestrict U).mapDerivedCategory :=
  (Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso (quasicoherentRestrict U)
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι).symm ≪≫
    Cohomology.PerfectComplexTriangles.mapDerivedCategoryIsoOfNatIso _ _
      (quasicoherentRestrictCompι U) ≪≫
    Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι (modulesRestrict U)

end QuasicoherentRestrict

end DCAG.DerivedQCoh

end
