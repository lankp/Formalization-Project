/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleStalkConservative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The stalks of modules at geometric points

Let $X$ be an algebraic space over $S$ and $R$ a sheaf of rings on its small étale site. A morphism
of $R$-modules is an isomorphism, a monomorphism or an epimorphism if it is one on the stalks at all
geometric points.

## Main definitions

* `AlgebraicGeometry.Space.geometricModuleStalkFunctor`: the stalk of $R$-modules at a geometric
  point.

## Main results

* `AlgebraicGeometry.Space.isIso_of_isIso_geometricModuleStalk`: isomorphisms are detected on
  stalks.
* `AlgebraicGeometry.Space.mono_of_mono_geometricModuleStalk`: monomorphisms are detected on stalks.
* `AlgebraicGeometry.Space.epi_of_epi_geometricModuleStalk`: epimorphisms are detected on stalks.

## References

* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (R : Sheaf (SmallEtale.topology B S hS X) RingCat.{u})

/-- The stalk at a geometric point $x$ of a sheaf of $R$-modules, a module over the stalk of $R$ at
$x$. -/
noncomputable abbrev geometricModuleStalkFunctor (x : GeometricPoint B S hS X) :
    SheafOfModules.{u} R ⥤
      ModuleCat.{u} (((etaleSitePoint B S hS X x hX).presheafFiber
        (A := RingCat.{u})).obj R.obj) :=
  DCAG.sheafModuleFiber (etaleSitePoint B S hS X x hX) R

/-- A morphism of sheaves of $R$-modules is an isomorphism if it is one on the stalks at all
geometric points. -/
theorem isIso_of_isIso_geometricModuleStalk {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (hf : ∀ x : GeometricPoint B S hS X,
      IsIso ((geometricModuleStalkFunctor B S hS X hX R x).map f)) :
    IsIso f := by
  refine DCAG.isIso_of_isIso_sheafModuleFiber R
    (isConservativeFamilyOfPoints_etaleSitePoint B S hS X hX) f ?_
  rintro ⟨Φ, hΦ⟩
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
  exact hf x

/-- A morphism of sheaves of $R$-modules is a monomorphism if it is one on the stalks at all
geometric points. -/
theorem mono_of_mono_geometricModuleStalk {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (hf : ∀ x : GeometricPoint B S hS X,
      Mono ((geometricModuleStalkFunctor B S hS X hX R x).map f)) :
    Mono f := by
  refine DCAG.mono_of_mono_sheafModuleFiber R
    (isConservativeFamilyOfPoints_etaleSitePoint B S hS X hX) f ?_
  rintro ⟨Φ, hΦ⟩
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
  exact hf x

/-- A morphism of sheaves of $R$-modules is an epimorphism if it is one on the stalks at all
geometric points. -/
theorem epi_of_epi_geometricModuleStalk {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (hf : ∀ x : GeometricPoint B S hS X,
      Epi ((geometricModuleStalkFunctor B S hS X hX R x).map f)) :
    Epi f := by
  refine DCAG.epi_of_epi_sheafModuleFiber R
    (isConservativeFamilyOfPoints_etaleSitePoint B S hS X hX) f ?_
  rintro ⟨Φ, hΦ⟩
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).1 hΦ
  exact hf x

end AlgebraicGeometry.Space

end
