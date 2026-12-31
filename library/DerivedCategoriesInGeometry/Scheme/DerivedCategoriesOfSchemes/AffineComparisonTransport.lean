/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineComparisonTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EventualExtVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDevissage
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationHomology
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Complexes of quasi-coherent modules on an affine scheme

For an affine scheme `X`, the functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence. This is known
for the spectrum of a ring and is invariant under isomorphisms of schemes.

## Main definitions

* `DCAG.DerivedQCoh.liftObjectPropertyEquivalence`: the restriction of an equivalence to full
  subcategories.
* `DCAG.DerivedQCoh.modulesRestrictionEquivalence`: the equivalence of the categories of modules
  given by an isomorphism of schemes.

## Main results

* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_isAffine`

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 08D9](https://stacks.math.columbia.edu/tag/08D9)
-/

-- The locally small derived categories of sheaves of modules.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe v u

namespace DCAG.DerivedQCoh

attribute [local instance] Scheme.Modules.restrictFunctor_preservesFiniteLimits

/-! ### Restricting an equivalence to full subcategories -/

/-- An equivalence `e : A ≌ B` that maps `P` to `Q`, and whose inverse maps `Q` to `P`, restricts to
an equivalence of the full subcategories. -/
def liftObjectPropertyEquivalence {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B]
    (e : A ≌ B) (P : ObjectProperty A) (Q : ObjectProperty B)
    (hF : ∀ X, P X → Q (e.functor.obj X)) (hG : ∀ Y, Q Y → P (e.inverse.obj Y)) :
    P.FullSubcategory ≌ Q.FullSubcategory :=
  CategoryTheory.Equivalence.mk (Q.lift (P.ι ⋙ e.functor) fun X ↦ hF X.obj X.property)
    (P.lift (Q.ι ⋙ e.inverse) fun Y ↦ hG Y.obj Y.property)
    (Functor.fullyFaithfulCancelRight P.ι (Functor.isoWhiskerLeft P.ι e.unitIso))
    (Functor.fullyFaithfulCancelRight Q.ι (Functor.isoWhiskerLeft Q.ι e.counitIso))

/-! ### Restriction of modules along a morphism of schemes -/

/-- Restriction of modules along an open immersion of schemes, as a functor between categories of
sheaves of modules. -/
def modulesRestrictAlong {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    SheafOfModules.{u} Y.ringCatSheaf ⥤ SheafOfModules.{u} X.ringCatSheaf :=
  Scheme.Modules.restrictFunctor f

/-- Restriction along an open immersion is additive. -/
instance modulesRestrictAlong_additive {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (modulesRestrictAlong f).Additive :=
  inferInstanceAs ((Scheme.Modules.restrictFunctor f).Additive)

/-- Restriction along an open immersion is left exact. -/
instance modulesRestrictAlong_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesFiniteLimits (modulesRestrictAlong f) :=
  Scheme.Modules.restrictFunctor_preservesFiniteLimits f

/-- Restriction along an open immersion is right exact. -/
instance modulesRestrictAlong_preservesFiniteColimits {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesFiniteColimits (modulesRestrictAlong f) :=
  inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor f))

/-- The equivalence of the categories of modules given by an isomorphism of schemes. -/
def modulesRestrictionEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    SheafOfModules.{u} X.ringCatSheaf ≌ SheafOfModules.{u} Y.ringCatSheaf :=
  CategoryTheory.Equivalence.mk (modulesRestrictAlong e.inv) (modulesRestrictAlong e.hom)
    (Scheme.Modules.restrictFunctorId.symm ≪≫
      (Scheme.Modules.restrictFunctorCongr e.hom_inv_id).symm ≪≫
      Scheme.Modules.restrictFunctorComp e.hom e.inv)
    ((Scheme.Modules.restrictFunctorComp e.inv e.hom).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.inv_hom_id ≪≫ Scheme.Modules.restrictFunctorId)

/-! ### Transport of the comparison equivalence -/

/-- If an exact functor maps objects with the property `P` to objects with the property `Q`, then
the induced functor maps `D_P` to `D_Q`. -/
private theorem derivedCategoryB_obj_mapDerivedCategory
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (P : ObjectProperty C) (Q : ObjectProperty D) [Q.IsClosedUnderIsomorphisms]
    (h : ∀ X, P X → Q (F.obj X)) (K : DerivedCategory C)
    (hK : DerivedCategoryB.derivedCategoryB P K) :
    DerivedCategoryB.derivedCategoryB Q (F.mapDerivedCategory.obj K) := fun n ↦
  Q.prop_of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso F n).app K).symm
    (h _ (hK n))

/-- The restriction of a quasi-coherent module along an open immersion is quasi-coherent. -/
private theorem isQuasicoherent_modulesRestrictAlong {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (M : SheafOfModules.{u} B.ringCatSheaf)
    (hM : SheafOfModules.isQuasicoherent B.ringCatSheaf M) :
    SheafOfModules.isQuasicoherent A.ringCatSheaf ((modulesRestrictAlong f).obj M) :=
  have : M.IsQuasicoherent := hM
  Scheme.Modules.isQuasicoherent_restrictFunctor f M

/-- An exact equivalence of the categories of modules of two schemes that preserves quasi-coherent
modules transports the equivalence `D(QCoh(𝒪_Y)) ⥤ D_QCoh(𝒪_Y)`. -/
private theorem derivedQuasicoherentComparison_isEquivalence_of_equivalence {X Y : Scheme.{u}}
    (E : SheafOfModules.{u} X.ringCatSheaf ≌ SheafOfModules.{u} Y.ringCatSheaf)
    [E.functor.Additive] [E.inverse.Additive] [PreservesFiniteLimits E.functor]
    [PreservesFiniteColimits E.functor] [PreservesFiniteLimits E.inverse]
    [PreservesFiniteColimits E.inverse]
    (hF : ∀ M, SheafOfModules.isQuasicoherent X.ringCatSheaf M →
      SheafOfModules.isQuasicoherent Y.ringCatSheaf (E.functor.obj M))
    (hG : ∀ M, SheafOfModules.isQuasicoherent Y.ringCatSheaf M →
      SheafOfModules.isQuasicoherent X.ringCatSheaf (E.inverse.obj M))
    [(derivedQuasicoherentComparison.{u} Y).IsEquivalence] :
    (derivedQuasicoherentComparison.{u} X).IsEquivalence := by
  let Eq := liftObjectPropertyEquivalence E (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf) hF hG
  have hEqf : Eq.functor.Additive := Functor.additive_of_preserves_binary_products _
  let ED := CategoryTheory.Equivalence.mapDerivedCategory E
  let EDq := liftObjectPropertyEquivalence ED
    (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf))
    (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf))
    (derivedCategoryB_obj_mapDerivedCategory E.functor _ _ hF)
    (derivedCategoryB_obj_mapDerivedCategory E.inverse _ _ hG)
  let e1 : Eq.functor.mapDerivedCategory ⋙ derivedQuasicoherentComparison.{u} Y ≅
      derivedQuasicoherentComparison.{u} X ⋙ EDq.functor :=
    Functor.fullyFaithfulCancelRight
      (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).ι
      (Functor.isoWhiskerLeft Eq.functor.mapDerivedCategory
          (derivedQuasicoherentComparisonCompι.{u} Y) ≪≫
        (DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso Eq.functor
          (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι).symm ≪≫
        DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryIsoOfNatIso
          (Eq.functor ⋙ (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι)
          ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⋙ E.functor) (Iso.refl _) ≪≫
        DCAG.Cohomology.PerfectComplexTriangles.mapDerivedCategoryCompIso
          (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι E.functor ≪≫
        Functor.isoWhiskerRight (derivedQuasicoherentComparisonCompι.{u} X).symm
          E.functor.mapDerivedCategory)
  have : Eq.functor.mapDerivedCategory.IsEquivalence :=
    (CategoryTheory.Equivalence.mapDerivedCategory Eq).isEquivalence_functor
  have : (derivedQuasicoherentComparison.{u} X ⋙ EDq.functor).IsEquivalence :=
    Functor.isEquivalence_of_iso e1
  exact Functor.isEquivalence_of_comp_right (derivedQuasicoherentComparison.{u} X) EDq.functor

/-- Let `X ≅ Y`. If `D(QCoh(𝒪_Y)) ⥤ D_QCoh(𝒪_Y)` is an equivalence, then so is
`D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)`. -/
theorem derivedQuasicoherentComparison_isEquivalence_of_schemeIso {X Y : Scheme.{u}} (e : X ≅ Y)
    [(derivedQuasicoherentComparison.{u} Y).IsEquivalence] :
    (derivedQuasicoherentComparison.{u} X).IsEquivalence := by
  let E := modulesRestrictionEquivalence e
  have hEf : E.functor.Additive := modulesRestrictAlong_additive e.inv
  have hEi : E.inverse.Additive := modulesRestrictAlong_additive e.hom
  have hEfl : PreservesFiniteLimits E.functor :=
    modulesRestrictAlong_preservesFiniteLimits e.inv
  have hEfc : PreservesFiniteColimits E.functor :=
    modulesRestrictAlong_preservesFiniteColimits e.inv
  have hEil : PreservesFiniteLimits E.inverse :=
    modulesRestrictAlong_preservesFiniteLimits e.hom
  have hEic : PreservesFiniteColimits E.inverse :=
    modulesRestrictAlong_preservesFiniteColimits e.hom
  exact derivedQuasicoherentComparison_isEquivalence_of_equivalence E
    (isQuasicoherent_modulesRestrictAlong e.inv) (isQuasicoherent_modulesRestrictAlong e.hom)

/-- For an affine scheme `X`, the functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence. -/
theorem derivedQuasicoherentComparison_isEquivalence_of_isAffine (X : Scheme.{u}) [IsAffine X] :
    (derivedQuasicoherentComparison.{u} X).IsEquivalence :=
  have := derivedQuasicoherentComparison_isEquivalence (Γ(X, ⊤))
  derivedQuasicoherentComparison_isEquivalence_of_schemeIso X.isoSpec

end DCAG.DerivedQCoh

end
