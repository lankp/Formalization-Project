/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensDerivedComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineOpensQuasiCoherentReflection
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
import Preliminaries.Tags.StacksAttribute

/-!
# `D_QCoh(𝒪_X) ≌ D_QCoh(X_{affine, Zar}, 𝒪)` for a scheme

Let `X` be a scheme. Restriction to the affine opens is an equivalence between the derived category
of `𝒪_X`-modules and that of modules on the affine opens with the Zariski topology. It matches the
complexes with quasi-coherent cohomology. This is the equivalence of (1) and (3) in
[Stacks, Tag 0GZZ].

## Main definitions

* `AlgebraicGeometry.Scheme.affineOpensDerivedRestrictionEquivalence`: restriction to the
  affine opens is an equivalence of the unbounded derived categories of `𝒪_X`-modules, with its
  `CommShift` and `IsTriangulated` instances, so it is an exact equivalence of triangulated
  categories.
* `AlgebraicGeometry.Scheme.affineOpensQuasicoherentDerivedCategory`: the category
  `D_QCoh(X_{affine, Zar}, 𝒪)`.
* `AlgebraicGeometry.Scheme.quasicoherentDerivedAffineOpensEquivalence`: the equivalence
  `D_QCoh(𝒪_X) ≌ D_QCoh(X_{affine, Zar}, 𝒪)` induced by derived restriction.
* `AlgebraicGeometry.Scheme.quasicoherentDerivedAffineOpensEquivalenceOfIsQuasicoherent`: the
  same equivalence with the source read over Mathlib's quasi-coherence predicate, which is the
  spelling of `DCAG.Duality.quasiCoherentDerivedCategory`.

## Main results

* `AlgebraicGeometry.Scheme.derivedCategoryB_isQuasicoherentOnSite_affineOpensRestriction_iff`:
  a complex of `𝒪_X`-modules has quasi-coherent cohomology if and only if its restriction to
  the affine opens does.
* `AlgebraicGeometry.Scheme.isQuasicoherent_eq_isQuasicoherentOnSite_ringCatSheaf`: on the Zariski
  site of a scheme Mathlib's quasi-coherence and `SheafOfModules.IsQuasicoherentOnSite`, local
  presentations on the slices of the site, are the same object property.
* `AlgebraicGeometry.Scheme.isClosedUnderIsomorphisms_derivedCategoryB_affineOpens`:
  `D_QCoh(X_{affine, Zar}, 𝒪)` is closed under isomorphisms in `D(X_{affine, Zar}, 𝒪)`.

## References

* [Stacks, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks, Tag 0GZX](https://stacks.math.columbia.edu/tag/0GZX)
* [Stacks, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks, Tag 07A8](https://stacks.math.columbia.edu/tag/07A8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-! ### Exactness of restriction to the affine opens -/

/-- Restriction of sheaves of modules to the affine opens is additive. -/
instance Scheme.additive_affineOpensModuleRestriction :
    X.affineOpensModuleRestriction.Additive where
  map_add := rfl

/-- Restriction of sheaves of modules to the affine opens is an equivalence, the underlying
functor of `AlgebraicGeometry.Scheme.affineOpensModuleRestrictionEquivalence`. -/
theorem Scheme.isEquivalence_affineOpensModuleRestriction :
    X.affineOpensModuleRestriction.IsEquivalence :=
  X.affineOpensModuleRestrictionEquivalence.isEquivalence_functor

/-- Restriction to the affine opens is left exact, being an equivalence. -/
instance Scheme.preservesFiniteLimits_affineOpensModuleRestriction :
    PreservesFiniteLimits X.affineOpensModuleRestriction :=
  have := X.isEquivalence_affineOpensModuleRestriction
  inferInstance

/-- Restriction to the affine opens is right exact, being an equivalence. -/
instance Scheme.preservesFiniteColimits_affineOpensModuleRestriction :
    PreservesFiniteColimits X.affineOpensModuleRestriction :=
  have := X.isEquivalence_affineOpensModuleRestriction
  inferInstance

/-! ### The two quasi-coherence predicates on the Zariski site of a scheme -/

/-- On the Zariski site of a scheme Mathlib's `SheafOfModules.isQuasicoherent` is the
quasi-coherence `SheafOfModules.isQuasicoherentOnSite` defined on any ringed site ([Stacks, Tag
03DL] (6)). -/
theorem Scheme.isQuasicoherent_eq_isQuasicoherentOnSite_ringCatSheaf :
    SheafOfModules.isQuasicoherent X.ringCatSheaf =
      SheafOfModules.isQuasicoherentOnSite.{u, u, u, u} X.ringCatSheaf :=
  funext fun M ↦ propext (SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite M)

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      X.affineZariskiRingedSite.O))]

/-! ### The equivalence of the ambient derived categories -/

/-- Restriction to the affine opens induces an equivalence of the unbounded derived
categories of `𝒪_X`-modules,

`D(𝒪_X) ≌ D(X_{affine, Zar}, 𝒪)`. -/
def Scheme.affineOpensDerivedRestrictionEquivalence :
    DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ≌
      DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
          X.affineZariskiRingedSite.O)) :=
  have : X.affineOpensModuleRestrictionEquivalence.functor.Additive :=
    inferInstanceAs X.affineOpensModuleRestriction.Additive
  CategoryTheory.Equivalence.mapDerivedCategory
    X.affineOpensModuleRestrictionEquivalence

/-- The functor of `AlgebraicGeometry.Scheme.affineOpensDerivedRestrictionEquivalence` is the one
that restriction to the affine opens induces on derived categories. -/
@[simp]
theorem Scheme.affineOpensDerivedRestrictionEquivalence_functor :
    X.affineOpensDerivedRestrictionEquivalence.functor =
      X.affineOpensModuleRestriction.mapDerivedCategory :=
  rfl

/-- Derived restriction to the affine opens commutes with the shift. -/
instance Scheme.instCommShiftAffineOpensDerivedRestrictionEquivalenceFunctor :
    X.affineOpensDerivedRestrictionEquivalence.functor.CommShift ℤ :=
  inferInstanceAs (X.affineOpensModuleRestriction.mapDerivedCategory.CommShift ℤ)

/-- Derived restriction to the affine opens is a triangulated functor, so
`AlgebraicGeometry.Scheme.affineOpensDerivedRestrictionEquivalence` is an exact equivalence of
triangulated categories. -/
instance Scheme.isTriangulated_affineOpensDerivedRestrictionEquivalence_functor :
    X.affineOpensDerivedRestrictionEquivalence.functor.IsTriangulated :=
  inferInstanceAs X.affineOpensModuleRestriction.mapDerivedCategory.IsTriangulated

/-! ### Matching up the quasi-coherent cohomology -/

/-- A complex of `𝒪_X`-modules has quasi-coherent cohomology sheaves if and only if its restriction
to the affine opens has. -/
theorem Scheme.derivedCategoryB_isQuasicoherentOnSite_affineOpensRestriction_iff
    (K : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) :
    DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite (DCAG.SheafOfModules.Tensor.ringSheaf
            X.affineZariskiRingedSite.O))
        (X.affineOpensDerivedRestrictionEquivalence.functor.obj K) ↔
      DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite X.ringCatSheaf) K := by
  have hcomp := fun n : ℤ ↦
    (CategoryTheory.Functor.mapDerivedCategoryHomologyIso
      X.affineOpensModuleRestriction n).app K
  have hiso : (SheafOfModules.isQuasicoherentOnSite
      (DCAG.SheafOfModules.Tensor.ringSheaf
          X.affineZariskiRingedSite.O)).IsClosedUnderIsomorphisms :=
    inferInstance
  exact ⟨fun h n ↦ X.isQuasicoherentOnSite_of_affineOpensModuleRestriction _
      (hiso.of_iso (hcomp n) (h n)),
    fun h n ↦ hiso.of_iso (hcomp n).symm
      (X.isQuasicoherentOnSite_affineOpensModuleRestriction _ (h n))⟩

/-- Category (3) of [Stacks, Tag 0GZZ]: `D_QCoh(X_{affine, Zar}, 𝒪)`, the full subcategory
of the unbounded derived category of modules on the affine Zariski site of `X` all of whose
cohomology sheaves are quasi-coherent. -/
abbrev Scheme.affineOpensQuasicoherentDerivedCategory :=
  (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherentOnSite
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O))).FullSubcategory

omit [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)] in
/-- `D_QCoh(X_{affine, Zar}, 𝒪)` is closed under isomorphisms in `D(X_{affine, Zar}, 𝒪)`: a
cohomology sheaf of an object isomorphic to a given one is isomorphic to the corresponding
cohomology sheaf, and quasi-coherence is closed under isomorphisms. -/
theorem Scheme.isClosedUnderIsomorphisms_derivedCategoryB_affineOpens :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite
        (DCAG.SheafOfModules.Tensor.ringSheaf
            X.affineZariskiRingedSite.O))).IsClosedUnderIsomorphisms :=
  ⟨fun {_ _} e hK n ↦
    (inferInstance : (SheafOfModules.isQuasicoherentOnSite
        (DCAG.SheafOfModules.Tensor.ringSheaf
            X.affineZariskiRingedSite.O)).IsClosedUnderIsomorphisms).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (hK n)⟩

/-- Restriction to the affine opens is an equivalence `D_QCoh(𝒪_X) ≌ D_QCoh(X_{affine, Zar}, 𝒪)`. -/
@[stacks 0GZZ "(1) and (3)"]
def Scheme.quasicoherentDerivedAffineOpensEquivalence :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherentOnSite X.ringCatSheaf)).FullSubcategory ≌
      X.affineOpensQuasicoherentDerivedCategory :=
  have := X.isClosedUnderIsomorphisms_derivedCategoryB_affineOpens
  X.affineOpensDerivedRestrictionEquivalence.congrFullSubcategory
    (funext fun K ↦ propext
      (X.derivedCategoryB_isQuasicoherentOnSite_affineOpensRestriction_iff K))

/-- The equivalence `AlgebraicGeometry.Scheme.quasicoherentDerivedAffineOpensEquivalence` with
Mathlib's quasi-coherence on the source. -/
def Scheme.quasicoherentDerivedAffineOpensEquivalenceOfIsQuasicoherent :
    (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory ≌
      X.affineOpensQuasicoherentDerivedCategory := by
  rw [X.isQuasicoherent_eq_isQuasicoherentOnSite_ringCatSheaf]
  exact X.quasicoherentDerivedAffineOpensEquivalence

end Derived

end AlgebraicGeometry
