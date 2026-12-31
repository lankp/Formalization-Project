/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness

/-!
# Supports of submodules and quotient modules on an algebraic space

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_toSheaf_subset_of_mono`: the support of a submodule lies
  in that of the module.
* `AlgebraicGeometry.Space.supportOfSheaf_toSheaf_subset_of_epi`: the support of a quotient lies in
  that of the module.

## References

* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

/-- For an injective morphism $F \to G$ of modules on an algebraic space, $\operatorname{Supp} F
\subseteq \operatorname{Supp} G$ ([Stacks, Tag 04KB]). -/
theorem supportOfSheaf_toSheaf_subset_of_mono {F G : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ G)
    [Mono φ] :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) ⊆
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj G) := by
  intro y hy
  obtain ⟨p, hp, hnt⟩ :=
    (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F y).mp hy
  have := hnt
  exact (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X G y).mpr
    ⟨p, hp, (injective_geometricModuleStalkMap_of_mono B S hS X p φ).nontrivial⟩

/-- For a surjective morphism $F \to G$ of modules on an algebraic space, $\operatorname{Supp} G
\subseteq \operatorname{Supp} F$ ([Stacks, Tag 04KB]). -/
theorem supportOfSheaf_toSheaf_subset_of_epi {F G : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ G)
    [Epi φ] :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj G) ⊆
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) := by
  intro y hy
  obtain ⟨p, hp, hnt⟩ :=
    (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X G y).mp hy
  have := hnt
  exact (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F y).mpr
    ⟨p, hp, (surjective_geometricModuleStalkMap_of_epi B S hS X p φ).nontrivial⟩

end AlgebraicGeometry.Space
