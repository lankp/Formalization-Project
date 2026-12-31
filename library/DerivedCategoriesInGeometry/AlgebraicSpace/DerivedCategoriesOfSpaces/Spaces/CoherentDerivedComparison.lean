/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDerivedComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge

/-!
# The comparison of `D(Coh(𝒪_F))` with `D_Coh(𝒪_F)`

Let `F` be an algebraic space over a scheme `S`.  The coherent `𝒪_F`-modules form an abelian
category with an exact inclusion into all `𝒪_F`-modules.  Its derived functor gives the canonical
functor `D(Coh(𝒪_F)) ⥤ D_Coh(𝒪_F)`.

## Main definitions

* `AlgebraicGeometry.Space.CoherentDerivedCategory`: the full subcategory `D_Coh(𝒪_F)` of `D(𝒪_F)`
* `AlgebraicGeometry.Space.coherentDerivedComparison`: the functor `D(Coh(𝒪_F)) ⥤ D_Coh(𝒪_F)`
* `AlgebraicGeometry.Space.coherentDerivedComparisonCompιIso`: its composite with the inclusion is
  the derived functor of `Coh(𝒪_F) ⥤ Mod(𝒪_F)`

## Main results

* `AlgebraicGeometry.Space.isCoherent_isClosedUnderKernels`
* `AlgebraicGeometry.Space.isCoherent_isClosedUnderCokernels`
* `AlgebraicGeometry.Space.isCoherent_isClosedUnderFiniteProducts`

## References

* [Stacks Project, Tag 08GJ](https://stacks.math.columbia.edu/tag/08GJ)
* [Stacks Project, Tag 07UC](https://stacks.math.columbia.edu/tag/07UC)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### `Coh(𝒪_F)` is abelian and its inclusion into `Mod(𝒪_F)` is exact -/

/-- A module isomorphic to a coherent `𝒪_F`-module is coherent. -/
instance isCoherent_isClosedUnderIsomorphisms :
    (isCoherent.{u, u} B S hS F hF).IsClosedUnderIsomorphisms where
  of_iso {_M N} e hM :=
    let : SheafOfModules.IsCoherentOnSite N :=
      DCAG.SheafOfModules.isCoherentOnSite_of_iso e hM.toIsCoherentOnSite
    isCoherent_of_isCoherentOnSite B S hS F hF N

/-- The kernel of a map of coherent `𝒪_F`-modules is coherent. -/
instance isCoherent_isClosedUnderKernels :
    (isCoherent.{u, u} B S hS F hF).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    refine (isCoherent.{u, u} B S hS F hF).prop_of_iso
      (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hk) ?_
    let : SheafOfModules.IsCoherentOnSite (kernel f) :=
      DCAG.SheafOfModules.isCoherentOnSite_kernel hM.toIsCoherentOnSite
        hN.toIsCoherentOnSite f
    exact isCoherent_of_isCoherentOnSite B S hS F hF (kernel f)

/-- The cokernel of a map of coherent `𝒪_F`-modules is coherent. -/
instance isCoherent_isClosedUnderCokernels :
    (isCoherent.{u, u} B S hS F hF).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hM, hN⟩
    refine (isCoherent.{u, u} B S hS F hF).prop_of_iso
      (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hk) ?_
    let : SheafOfModules.IsCoherentOnSite (cokernel f) :=
      DCAG.SheafOfModules.isCoherentOnSite_cokernel f hM.toIsCoherentOnSite
        hN.toIsCoherentOnSite
    exact isCoherent_of_isCoherentOnSite B S hS F hF (cokernel f)

/-- The product of two coherent `𝒪_F`-modules is coherent. -/
instance isCoherent_isClosedUnderBinaryProducts :
    (isCoherent.{u, u} B S hS F hF).IsClosedUnderBinaryProducts :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' (by
    rintro _ ⟨G, hG⟩
    refine ObjectProperty.prop_of_iso _ (HasLimit.isoOfNatIso (diagramIsoPair G)).symm ?_
    have : HasBinaryBiproduct (G.obj ⟨WalkingPair.left⟩) (G.obj ⟨WalkingPair.right⟩) :=
      HasBinaryBiproduct.of_hasBinaryProduct _ _
    let : SheafOfModules.IsCoherentOnSite
        (G.obj ⟨WalkingPair.left⟩ ⨯ G.obj ⟨WalkingPair.right⟩) :=
      DCAG.SheafOfModules.isCoherentOnSite_prod
        (hG ⟨WalkingPair.left⟩).toIsCoherentOnSite (hG ⟨WalkingPair.right⟩).toIsCoherentOnSite
    exact isCoherent_of_isCoherentOnSite B S hS F hF _)

/-- A finite product of coherent `𝒪_F`-modules is coherent. -/
instance isCoherent_isClosedUnderFiniteProducts :
    (isCoherent.{u, u} B S hS F hF).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The inclusion `Coh(𝒪_F) ⥤ Mod(𝒪_F)` is left exact. -/
instance preservesFiniteLimits_ι_coherentModules :
    PreservesFiniteLimits (isCoherent.{u, u} B S hS F hF).ι :=
  have : ∀ ⦃X Y : CoherentModules.{u, u} B S hS F hF⦄ (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (isCoherent.{u, u} B S hS F hF).ι :=
    fun {_ _} f ↦ ObjectProperty.preservesKernels_ι _ f
  Functor.preservesFiniteLimits_of_preservesKernels _

/-- The inclusion `Coh(𝒪_F) ⥤ Mod(𝒪_F)` is right exact. -/
instance preservesFiniteColimits_ι_coherentModules :
    PreservesFiniteColimits (isCoherent.{u, u} B S hS F hF).ι :=
  have : ∀ ⦃X Y : CoherentModules.{u, u} B S hS F hF⦄ (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (isCoherent.{u, u} B S hS F hF).ι :=
    fun {_ _} f ↦ ObjectProperty.preservesCokernels_ι _ f
  have : HasFiniteProducts (Modules.{u} B S hS F hF) := Abelian.has_finite_products
  have : HasFiniteProducts (CoherentModules.{u, u} B S hS F hF) := inferInstance
  have : HasFiniteBiproducts (CoherentModules.{u, u} B S hS F hF) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have : HasFiniteCoproducts (CoherentModules.{u, u} B S hS F hF) :=
    hasFiniteCoproducts_of_hasFiniteBiproducts _
  have : HasCokernels (Modules.{u} B S hS F hF) := inferInstance
  have : HasCokernels (CoherentModules.{u, u} B S hS F hF) := inferInstance
  have : HasCoequalizers (CoherentModules.{u, u} B S hS F hF) :=
    Preadditive.hasCoequalizers_of_hasCokernels
  Functor.preservesFiniteColimits_of_preservesCokernels _

/-- The inclusion `Coh(𝒪_F) ⥤ Mod(𝒪_F)` is additive. -/
instance additive_ι_coherentModules :
    (isCoherent.{u, u} B S hS F hF).ι.Additive :=
  have : HasFiniteProducts (Modules.{u} B S hS F hF) := Abelian.has_finite_products
  have : HasFiniteProducts (CoherentModules.{u, u} B S hS F hF) := inferInstance
  Functor.additive_of_preserves_binary_products _

/-! ### The comparison functor -/

/-- The category `D_Coh(𝒪_F)`, the full subcategory of `D(𝒪_F)` of the objects with coherent
cohomology. -/
noncomputable abbrev CoherentDerivedCategory :=
  (DerivedCategoryB.derivedCategoryB (isCoherent.{u, u} B S hS F hF)).FullSubcategory

/-- The derived functor of the inclusion `Coh(𝒪_F) ⥤ Mod(𝒪_F)` takes values in `D_Coh(𝒪_F)`. -/
@[stacks 08GJ "well-definedness"]
theorem coherentDerivedComparison_mem (K : DerivedCategory (CoherentModules.{u, u} B S hS F hF)) :
    DerivedCategoryB.derivedCategoryB (isCoherent.{u, u} B S hS F hF)
      ((isCoherent.{u, u} B S hS F hF).ι.mapDerivedCategory.obj K) := by
  set P := isCoherent.{u, u} B S hS F hF
  intro n
  exact P.prop_of_iso ((P.ι.mapDerivedCategoryHomologyIso n).app K).symm
    (P.prop_ι_obj ((DerivedCategory.homologyFunctor _ n).obj K))

/-- The canonical functor `D(Coh(𝒪_F)) ⥤ D_Coh(𝒪_F)`. -/
@[stacks 08GJ]
noncomputable def coherentDerivedComparison :
    DerivedCategory (CoherentModules.{u, u} B S hS F hF) ⥤
      CoherentDerivedCategory.{u} B S hS F hF :=
  (DerivedCategoryB.derivedCategoryB (isCoherent.{u, u} B S hS F hF)).lift
    (isCoherent.{u, u} B S hS F hF).ι.mapDerivedCategory
    (coherentDerivedComparison_mem B S hS F hF)

/-- The functor `D(Coh(𝒪_F)) ⥤ D_Coh(𝒪_F)` followed by the inclusion into `D(𝒪_F)` is the derived
functor of the inclusion `Coh(𝒪_F) ⥤ Mod(𝒪_F)`. -/
@[stacks 08GJ "canonical comparison"]
noncomputable def coherentDerivedComparisonCompιIso :
    coherentDerivedComparison B S hS F hF ⋙
        (DerivedCategoryB.derivedCategoryB (isCoherent.{u, u} B S hS F hF)).ι ≅
      (isCoherent.{u, u} B S hS F hF).ι.mapDerivedCategory :=
  ObjectProperty.liftCompιIso _ _ _

end AlgebraicGeometry.Space
