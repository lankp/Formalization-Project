/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/VanishingOfDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Preliminaries.CohomologyOnSites.Cech.RightDerivedSheafToPresheaf
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.SitesAndSheaves.VanishingOnCovering

/-!
# Morphisms of sheaves that vanish on a covering family

A morphism of sheaves is zero if it is zero on the sections over the objects of a covering family.
A left exact functor maps the projection from the cycles of a complex to its homology to zero in
every degree in which the image of the complex has no homology. Both are steps in the vanishing
results of Stacks 0H13 and 0H14.

## Main results

* `CategoryTheory.Sheaf.hom_eq_zero_of_isCoveringFamily`: the statement on sheaves.
* `DCAG.Cohomology.DerivedSectionsVanishing.map_homologyπ_eq_zero`: the statement on complexes.

## References

* [Stacks Project, Tag 0H13](https://stacks.math.columbia.edu/tag/0H13)
* [Stacks Project, Tag 0H14](https://stacks.math.columbia.edu/tag/0H14)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ u₁ v₂ u₂

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A : Type u₂} [Category.{v₂} A] [HasZeroMorphisms A]

/-- A morphism of sheaves is zero on the sections over `X` if it is zero on the sections over the
members of a covering of `X`. -/
theorem hom_app_eq_zero_of_covering {F G : Sheaf J A} (φ : F ⟶ G) {X : C} (R : Presieve X)
    (hR : Sieve.generate R ∈ J X)
    (h : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, R f → φ.hom.app (op Y) = 0) :
    φ.hom.app (op X) = 0 := by
  have hsep : Presieve.IsSeparatedFor (G.obj ⋙ coyoneda.obj (op (F.obj.obj (op X)))) R := by
    rw [Presieve.isSeparatedFor_iff_generate]
    exact (G.property _ _ hR).isSeparatedFor
  refine hsep.ext fun {Y} {f} hf ↦ ?_
  have hnat : F.obj.map f.op ≫ φ.hom.app (op Y) = φ.hom.app (op X) ≫ G.obj.map f.op :=
    φ.hom.naturality f.op
  have hcomp : φ.hom.app (op X) ≫ G.obj.map f.op = 0 := by
    rw [← hnat, h hf, comp_zero]
  simp [Functor.comp_map, hcomp]

/-- A morphism of sheaves is zero if it is zero on the sections over the objects of a covering
family. -/
theorem hom_eq_zero_of_isCoveringFamily {F G : Sheaf J A} (φ : F ⟶ G) {P : ObjectProperty C}
    (hP : J.IsCoveringFamily P) (h : ∀ Y : C, P Y → φ.hom.app (op Y) = 0) :
    φ = 0 := by
  rw [Sheaf.hom_ext_iff]
  ext X
  obtain ⟨R, hR, hRP⟩ := hP X.unop
  have hX : φ.hom.app (op X.unop) = 0 :=
    hom_app_eq_zero_of_covering φ R hR fun {Y} {_} hf ↦ h Y (hRP hf)
  simpa using hX

end CategoryTheory.Sheaf

namespace DCAG.Cohomology.DerivedSectionsVanishing

open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

section Comparison

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]

/-- Let `F` be left exact and additive. If the complex `F K` has no homology in degree `q`, then `F`
maps the projection from the cycles of `K` to its homology in degree `q` to zero. -/
theorem map_homologyπ_eq_zero (K : CochainComplex A ℤ) (q : ℤ)
    (h : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology q)) :
    F.map (K.homologyπ q) = 0 := by
  have key : cyclesComparison F K q ≫ F.map (K.homologyπ q) =
      cyclesComparison F K q ≫ 0 := by
    rw [comp_zero, ← homologyπ_comp_homologyComparison F K q,
      h.eq_of_tgt (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q) 0,
      zero_comp]
  exact (cancel_epi (cyclesComparison F K q)).1 key

end Comparison

end DCAG.Cohomology.DerivedSectionsVanishing
