/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.QuasiCoherentAdjoint.HomologyCoproducts
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelianEssentiallySmall

/-!
# Direct sums in the quasi-coherent derived category of an algebraic space

Let `F` be an algebraic space over a scheme `S`.  The derived category `D_QCoh(𝒪_F)` of
`𝒪_F`-modules with quasi-coherent cohomology has direct sums.

## Main results

* `AlgebraicGeometry.Space.isClosedUnderCoproducts_quasicoherentDerivedCategory`
* `AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory`: for modules in an arbitrary
  universe, if direct sums of quasi-coherent modules are quasi-coherent
* `AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse`: for modules in
  the universe of the structure sheaf

## References

* [Stacks Project, Tag 08F3](https://stacks.math.columbia.edu/tag/08F3)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

universe u m

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
    [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- An object of `D(𝒪_F)` isomorphic to one with quasi-coherent cohomology has quasi-coherent
cohomology. -/
instance derivedCategoryB_isQuasicoherentOnSite_isClosedUnderIsomorphisms :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)))).IsClosedUnderIsomorphisms where
  of_iso e h n :=
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor (Modules.{u, m} B S hS F hF) n).mapIso e) (h n)

variable [IsGrothendieckAbelian.{m} (Modules.{u, m} B S hS F hF)]

/-- The `𝒪_F`-modules have coproducts. -/
local instance hasColimitsOfShape_discrete_modules (I : Type m) :
    HasColimitsOfShape (Discrete I) (Modules.{u, m} B S hS F hF) :=
  (IsGrothendieckAbelian.hasColimits (C := Modules.{u, m} B S hS F hF)).has_colimits_of_shape _

/-- If `I`-indexed direct sums of quasi-coherent `𝒪_F`-modules are quasi-coherent, then
`D_QCoh(𝒪_F)` is closed under `I`-indexed direct sums in `D(𝒪_F)`. -/
theorem isClosedUnderCoproducts_quasicoherentDerivedCategory (I : Type m)
    (hsum : ∀ M : I → Modules.{u, m} B S hS F hF,
      (∀ i, (M i).IsQuasicoherentOnSite) → (∐ M).IsQuasicoherentOnSite) :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)))).IsClosedUnderColimitsOfShape
      (Discrete I) := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨G, hG⟩
  refine ObjectProperty.prop_of_iso _
    (HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := G))).symm (fun n ↦ ?_)
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    (DCAG.Duality.isoCoproductHomologyDerived (Modules.{u, m} B S hS F hF)
      (fun i ↦ G.obj ⟨i⟩) n).symm (hsum _ fun i ↦ hG ⟨i⟩ n)

/-- If direct sums of quasi-coherent `𝒪_F`-modules are quasi-coherent, then `D_QCoh(𝒪_F)` has direct
sums. -/
theorem hasCoproducts_quasicoherentDerivedCategory
    (hsum : ∀ (I : Type m) (M : I → Modules.{u, m} B S hS F hF),
      (∀ i, (M i).IsQuasicoherentOnSite) → (∐ M).IsQuasicoherentOnSite) :
    HasCoproducts.{m} (QuasicoherentDerivedCategory.{u, m} B S hS F hF) := fun I ↦
  have := isClosedUnderCoproducts_quasicoherentDerivedCategory B S hS F hF I (hsum I)
  inferInstanceAs (HasColimitsOfShape (Discrete I)
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, m}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)))).FullSubcategory)

omit [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
  [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]
  [IsGrothendieckAbelian.{m} (Modules.{u, m} B S hS F hF)]

/-- Let `F` be an algebraic space over a scheme `S`.  Then `D_QCoh(𝒪_F)` has direct sums. -/
@[stacks 08F3]
theorem hasCoproducts_quasicoherentDerivedCategory_ringUniverse :
    HasCoproducts.{u} (QuasicoherentDerivedCategory.{u, u} B S hS F hF) := by
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS F)
    infer_instance
  have : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS F hF) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  exact hasCoproducts_quasicoherentDerivedCategory B S hS F hF
    fun _ M hM ↦ isQuasicoherentOnSite_sigmaObj B S hS F hF M hM

end AlgebraicGeometry.Space
