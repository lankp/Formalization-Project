/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DenseOpenSchemeLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Size.UniversallyClosedCutoff
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.AffineEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification

/-!
# Open subspaces of decent algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isDecentSpace_of_isOpenSubspace`: an open subspace of a decent algebraic
  space is decent

## References

* [Stacks Project, Tag 03I8](https://stacks.math.columbia.edu/tag/03I8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open subspace of a decent algebraic space is decent. -/
theorem isDecentSpace_of_isOpenSubspace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) {G : Subfunctor X} (hG : IsOpenSubspace B S hS G) :
    IsDecentSpace B S hS G.toFunctor := by
  intro y
  obtain ⟨p, hpx, hmono, hqc⟩ := hdec (pointsMap B S hS G.toFunctor G.ι y)
  obtain ⟨g, hg⟩ := (exists_comp_ι_eq_iff_class_mem B S hS hX hG p).2 (hpx ▸ ⟨y, rfl⟩)
  change g ≫ G.ι = fieldMorphism B S hS X p at hg
  have hfield : fieldMorphism B S hS G.toFunctor
      (FieldValuedPoint.map B S hS _ g (FieldValuedPoint.tautological B S hS p)) = g :=
    (fieldMorphism_map_yoneda B S hS _ g _).trans
      ((congrArg (· ≫ g) (yoneda.map_id _)).trans (Category.id_comp g))
  refine ⟨FieldValuedPoint.map B S hS _ g (FieldValuedPoint.tautological B S hS p), ?_, ?_, ?_⟩
  · refine pointsMap_injective_of_mono B S hS G.ι ?_
    rw [← pointsMap_class, ← pointsMap_comp_apply, hg, ← hpx]
    exact FieldValuedPoint.pointsMap_eq_class B S hS p _
  · rw [hfield]
    have : Mono (g ≫ G.ι) := hg ▸ hmono
    exact mono_of_mono g G.ι
  · rw [hfield]
    exact IsQuasiCompact.of_comp_mono B S hS g G.ι (hg ▸ hqc)

end AlgebraicGeometry.Space

end
