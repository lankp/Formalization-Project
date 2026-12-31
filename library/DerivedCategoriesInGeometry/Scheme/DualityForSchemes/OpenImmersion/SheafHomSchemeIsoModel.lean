/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/SheafHomSchemeIsoModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShortComplexDiagramHomology
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomPushforward
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The derived internal Hom under an isomorphism of schemes

For an isomorphism of schemes `g : A ⟶ B`, restriction along `g` commutes with the derived internal
Hom: `RSheafHom(K, L)|_A ≅ RSheafHom(K|_A, L|_A)`.

## Main definitions

* `DCAG.SheafOfModules.schemeIsoOpensEquivalence`: the equivalence `Opens A ≌ Opens B`.
* `DCAG.SheafOfModules.schemeIsoPhi`: the isomorphism of structure sheaves over it.
* `DCAG.SheafOfModules.derivedSheafHomSchemeIsoIso`: the isomorphism above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]

/-- The equivalence between the opens of `A` and the opens of `B` given by the images under `g` and
its inverse. -/
def schemeIsoOpensEquivalence : (ringedSite A.sheaf).C ≌ (ringedSite B.sheaf).C where
  functor := Scheme.Hom.opensFunctor g
  inverse := Scheme.Hom.opensFunctor (inv g)
  unitIso := NatIso.ofComponents
    (fun U ↦
      eqToIso (((Scheme.Hom.inv_image (asIso g) ((Scheme.Hom.opensFunctor g).obj U)).trans
        (Scheme.Hom.preimage_image_eq g U)).symm))
    (by intros; subsingleton)
  counitIso := NatIso.ofComponents
    (fun V ↦ eqToIso (by
      simp only [Functor.comp_obj, Functor.id_obj]
      rw [show (Scheme.Hom.opensFunctor (inv g)).obj V = g ⁻¹ᵁ V from
        Scheme.Hom.inv_image (asIso g) V,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso]
      exact top_inf_eq V))
    (by intros; subsingleton)

/-- The image functor of `g` is continuous for the topologies of open covers. -/
instance schemeIsoFunctorIsContinuous :
    (schemeIsoOpensEquivalence g).functor.IsContinuous
      (ringedSite A.sheaf).J (ringedSite B.sheaf).J :=
  inferInstanceAs ((Scheme.Hom.opensFunctor g).IsContinuous
    (Opens.grothendieckTopology ↥A) (Opens.grothendieckTopology ↥B))

/-- The image functor of the inverse of `g` is continuous for the topologies of open covers. -/
instance schemeIsoInverseIsContinuous :
    (schemeIsoOpensEquivalence g).inverse.IsContinuous
      (ringedSite B.sheaf).J (ringedSite A.sheaf).J :=
  inferInstanceAs ((Scheme.Hom.opensFunctor (inv g)).IsContinuous
    (Opens.grothendieckTopology ↥B) (Opens.grothendieckTopology ↥A))

/-- The morphism of sheaves of rings of restriction along `g`, for the ringed sites of `A` and `B`.
It is reducible, so that pushforward along it is seen to be restriction along `g`. -/
abbrev schemeIsoPhi :
    (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite A.sheaf).O) ⟶
      ((schemeIsoOpensEquivalence g).functor.sheafPushforwardContinuous RingCat.{u}
        (ringedSite A.sheaf).J (ringedSite B.sheaf).J).obj
          (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite B.sheaf).O) :=
  ⟨Functor.whiskerRight
    ({ app := fun U ↦ (Scheme.Hom.appIso g U.unop).inv } :
      A.presheaf ⟶ (Scheme.Hom.opensFunctor g).op ⋙ B.presheaf)
    (forget₂ CommRingCat RingCat)⟩

/-- The morphism of sheaves of rings of restriction along an isomorphism is invertible. -/
instance isIso_schemeIsoPhi : IsIso (schemeIsoPhi g) := by
  have happ : ∀ U : (Opens ↥A)ᵒᵖ,
      IsIso (((sheafToPresheaf (Opens.grothendieckTopology ↥A) RingCat.{u}).map
        (schemeIsoPhi g)).app U) := fun U ↦
    inferInstanceAs (IsIso ((forget₂ CommRingCat RingCat).map
      (Scheme.Hom.appIso g U.unop).inv))
  have h : IsIso ((sheafToPresheaf (Opens.grothendieckTopology ↥A)
      RingCat.{u}).map (schemeIsoPhi g)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (sheafToPresheaf (Opens.grothendieckTopology ↥A) RingCat.{u})

/-- The derived internal Hom commutes with restriction along an isomorphism of schemes. -/
def derivedSheafHomSchemeIsoIso (K L : DerivedCategory (StructureSheafModules B.sheaf)) :
    (Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite B.sheaf)).obj (op K)).obj L) ≅
      ((RingedSite.derivedSheafHomBifunctor (ringedSite A.sheaf)).obj
        (op ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj K))).obj
          ((Scheme.Modules.restrictFunctor g).mapDerivedCategory.obj L) :=
  have := RingedSite.preservesFiniteLimits_pushforward_of_equivalence.{u} (X := ringedSite B.sheaf)
    (Y := ringedSite A.sheaf) (schemeIsoOpensEquivalence g) (schemeIsoPhi g)
  have := RingedSite.preservesFiniteColimits_pushforward_of_equivalence.{u}
    (X := ringedSite B.sheaf) (Y := ringedSite A.sheaf) (schemeIsoOpensEquivalence g)
    (schemeIsoPhi g)
  RingedSite.equivalenceDerivedSheafHomIso (X := ringedSite B.sheaf) (Y := ringedSite A.sheaf)
    (schemeIsoOpensEquivalence g) (schemeIsoPhi g) K L

end DCAG.SheafOfModules

end
