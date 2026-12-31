/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/FormalGlueingCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoverAffineAtlas
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.Descent.Germ.Flat
public import SchemeTheory.Descent.Germ.OfSchemeHom
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Flat germs of morphisms of schemes

## Main results

* `AlgebraicGeometry.Space.flatAt_of_isFlat_germ`: a morphism of schemes whose germ at a point is
  flat is flat at this point

## References

* [Stacks Project, Tag 0AF1](https://stacks.math.columbia.edu/tag/0AF1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

/-- For an open immersion `j : W ⟶ A` and a morphism `h : A ⟶ T` of schemes, `j ≫ h` is flat on
stalks at `w` if and only if `h` is flat on stalks at `j w`. -/
private theorem flat_stalkMap_comp_iff {W A T : Scheme.{u}} (j : W ⟶ A)
    [_root_.AlgebraicGeometry.IsOpenImmersion j] (h : A ⟶ T) (w : W) :
    ((j ≫ h).stalkMap w).hom.Flat ↔ (h.stalkMap (j w)).hom.Flat := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.Flat.comp_iff_of_bijective_left
    (ConcreteCategory.bijective_of_isIso (j.stalkMap w))

/-- If the germ of a morphism of schemes at a point is flat, then the morphism is flat at this
point. -/
theorem flatAt_of_isFlat_germ {A T : Scheme.{u}} (f : A ⟶ T) (a : A)
    (h : MorphismOfGerms.IsFlat (_root_.AlgebraicGeometry.MorphismOfGerms.ofSchemeHom f a)) :
    _root_.AlgebraicGeometry.IsFlatAt f.toLRSHom.toShHom a := by
  obtain ⟨r, hr, hflat⟩ := h
  let r₀ : _root_.AlgebraicGeometry.MorphismOfGerms.Representative ⟨A, a⟩ ⟨T, f a⟩ :=
    { source := ⊤
      mem_source := by simp
      hom := A.topIso.hom ≫ f
      map_point := rfl }
  obtain ⟨W, haW, hWr, hWr₀, hEq⟩ :=
    (_root_.AlgebraicGeometry.MorphismOfGerms.mk_eq_mk_iff (g := r₀)).mp (hr.trans rfl)
  have hk := (flat_stalkMap_comp_iff (A.homOfLE hWr) r.hom ⟨a, haW⟩).2 (by
    rw [Scheme.homOfLE_apply' hWr a haW]
    exact hflat)
  rw [hEq] at hk
  have hk' := (flat_stalkMap_comp_iff (A.homOfLE hWr₀) r₀.hom ⟨a, haW⟩).1 hk
  rw [Scheme.homOfLE_apply' hWr₀ a haW] at hk'
  exact (flat_stalkMap_comp_iff A.topIso.hom f ⟨a, hWr₀ haW⟩).1 hk'

end AlgebraicGeometry.Space
