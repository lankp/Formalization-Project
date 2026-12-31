/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFullyFaithful/TowerHoms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Natural
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic

/-!
# Isomorphisms on sections of sheaves of modules
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.Algebraization

/-- The restriction of sections to an equal open is an isomorphism. -/
instance isIso_presheaf_map_eqToHom {Z : Scheme.{u}} (M : Z.Modules) {U V : Z.Opens}
    (e : U = V) : IsIso (M.presheaf.map (eqToHom e).op) :=
  inferInstanceAs (IsIso (M.presheaf.mapIso (eqToIso e).op).hom)

/-- An isomorphism of sheaves of modules is bijective on sections. -/
theorem bijective_app_of_isIso {Z : Scheme.{u}} {M N : Z.Modules} (φ : M ⟶ N) [IsIso φ]
    (W : Z.Opens) : Function.Bijective (φ.app W) := by
  have : IsIso (φ.app W) := by
    change IsIso (((Scheme.Modules.toPresheaf Z).map φ).app (.op W))
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

end DCAG.Algebraization
