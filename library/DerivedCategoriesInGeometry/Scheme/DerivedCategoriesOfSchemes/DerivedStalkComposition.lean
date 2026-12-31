/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedStalkComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkNatTrans
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp

/-!
# The derived stalk of a composite of derived pullbacks

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes and `x : X`. The stalk of `Lf^* Lg^* K` at
`x` is `K_z ⊗ᴸ 𝒪_{X,x}` with `z = g(f(x))`, by the formulas for `f` and `g`.

## Main definitions

* `AlgebraicGeometry.derivedStalkExtensionCompIso`: derived extension of scalars along the maps of
  stalks of `g` and `f` is the one along the map of stalks of `f ≫ g`.
* `AlgebraicGeometry.derivedPullbackStalkCompIso`: the stalk of `Lf^* Lg^* K` by the formulas for
  `f` and `g`.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open CochainComplex.DerivedExtensionScalars
open DCAG.DerivedPullback.Composition
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedExtensionScalarsComp

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)

/-- Derived extension of scalars along the maps of stalks of `g` and `f` is the one along the map of
stalks of `f ≫ g`. -/
def derivedStalkExtensionCompIso :
    (totalDerivedExtensionScalars.{u, u, u} (g.stalkMap (f x)).hom).functor ⋙
        (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).functor ≅
      (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).functor :=
  derivedExtensionScalarsCompIso (g.stalkMap (f x)).hom (f.stalkMap x).hom ≪≫
    eqToIso (congrArg (fun φ ↦ (totalDerivedExtensionScalars.{u, u, u} φ).functor)
      (DCAG.ModuleSkyscraper.stalkMap_hom_comp f g x).symm)

/-- The stalk of `Lf^* Lg^* K` at `x` is `K_z ⊗ᴸ 𝒪_{X,x}` with `z = g(f(x))`, by the formulas for
`f` and `g`. -/
def derivedPullbackStalkCompIso :
    derivedPullback g.toLRSHom.toShHom ⋙ derivedPullback f.toLRSHom.toShHom ⋙
        derivedStalkFunctor x ≅
      derivedStalkFunctor (g (f x)) ⋙
        (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).functor :=
  Functor.isoWhiskerLeft _ (derivedPullbackStalkIso f x) ≪≫
    Functor.isoWhiskerRight (derivedPullbackStalkIso g (f x))
      (totalDerivedExtensionScalars.{u, u, u} (f.stalkMap x).hom).functor ≪≫
    Functor.isoWhiskerLeft _ (derivedStalkExtensionCompIso f g x)

/-- **The coherence of the derived stalk formula with the composition formula of Tag 0D5S,
reduced to one equation on the K-flat class.**

Suppose that at every K-flat complex `P` of `𝒪_Z`-modules the two-step stalk computation
`derivedPullbackStalkCompIso`, read backwards along the Tag 0D5S composition isomorphism and
composed with the comparison of derived against degreewise extension of scalars along the germ
map of `f ≫ g`, is the comparison of the derived pullback along `f ≫ g` followed by the underived
stalk formula of Stacks 0098 — that is, that it satisfies the equation which characterizes
`AlgebraicGeometry.derivedPullbackStalkIso` for `f ≫ g`.  Then the two stalk computations agree
as isomorphisms of functors on the whole unbounded derived category.

The hypothesis is a statement about degreewise data; see the implementation notes. -/
theorem derivedPullbackStalkIso_comp_of_kFlat
    (hcomp : ∀ P : CochainComplex Z.Modules ℤ,
      DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Z.toSheafedSpace P →
      (derivedStalkFunctor x).map
            ((derivedPullbackCompIsoCanonical f.toLRSHom.toShHom
              g.toLRSHom.toShHom).inv.app (DerivedCategory.Q.obj P)) ≫
          (derivedPullbackStalkCompIso f g x).hom.app (DerivedCategory.Q.obj P) ≫
          (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).functor.map
            ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z
              ((f ≫ g) x)).mapDerivedCategoryFactors.hom.app P) ≫
          (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).comparison.app
            (((DCAG.ModuleSkyscraper.modulesStalkFunctor Z
              ((f ≫ g) x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) =
        (derivedStalkFunctor x).map (pullbackComparisonOnComplex (f ≫ g) P) ≫
          (DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategoryFactors.hom.app
            (((Scheme.Modules.pullback (f ≫ g)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ≫
          DerivedCategory.Q.map
            ((NatIso.mapHomologicalComplex
              (DCAG.ModuleSkyscraper.pullbackStalkIso (f ≫ g) x).symm
              (ComplexShape.up ℤ)).hom.app P)) :
    (Functor.isoWhiskerRight
          (derivedPullbackCompIsoCanonical f.toLRSHom.toShHom g.toLRSHom.toShHom)
          (derivedStalkFunctor x)).inv ≫ (derivedPullbackStalkCompIso f g x).hom =
      (derivedPullbackStalkIso (f ≫ g) x).hom :=
  derivedPullbackStalkIso_hom_eq_of_kFlat_of_iso (f ≫ g) x _ _ hcomp

/-- **The coherence, as an equality of isomorphisms.**  Under the hypothesis of
`derivedPullbackStalkIso_comp_of_kFlat`, the two-step derived stalk computation of an iterated
derived pullback is the Tag 0D5S composition isomorphism followed by the one-step computation.

This is the form a consumer reasoning about the derived base change map of Stacks 08HY applies:
the composition isomorphism appears there in the adjoint description of the map, and this says
what the derived stalk does to it. -/
theorem derivedPullbackStalkCompIso_hom_eq_of_kFlat
    (hcomp : ∀ P : CochainComplex Z.Modules ℤ,
      DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Z.toSheafedSpace P →
      (derivedStalkFunctor x).map
            ((derivedPullbackCompIsoCanonical f.toLRSHom.toShHom
              g.toLRSHom.toShHom).inv.app (DerivedCategory.Q.obj P)) ≫
          (derivedPullbackStalkCompIso f g x).hom.app (DerivedCategory.Q.obj P) ≫
          (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).functor.map
            ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z
              ((f ≫ g) x)).mapDerivedCategoryFactors.hom.app P) ≫
          (totalDerivedExtensionScalars.{u, u, u} ((f ≫ g).stalkMap x).hom).comparison.app
            (((DCAG.ModuleSkyscraper.modulesStalkFunctor Z
              ((f ≫ g) x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) =
        (derivedStalkFunctor x).map (pullbackComparisonOnComplex (f ≫ g) P) ≫
          (DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategoryFactors.hom.app
            (((Scheme.Modules.pullback (f ≫ g)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P) ≫
          DerivedCategory.Q.map
            ((NatIso.mapHomologicalComplex
              (DCAG.ModuleSkyscraper.pullbackStalkIso (f ≫ g) x).symm
              (ComplexShape.up ℤ)).hom.app P)) :
    (derivedPullbackStalkCompIso f g x).hom =
      (Functor.isoWhiskerRight
          (derivedPullbackCompIsoCanonical f.toLRSHom.toShHom g.toLRSHom.toShHom)
          (derivedStalkFunctor x)).hom ≫ (derivedPullbackStalkIso (f ≫ g) x).hom :=
  (Iso.inv_comp_eq _).1 (derivedPullbackStalkIso_comp_of_kFlat f g x hcomp)

end AlgebraicGeometry

end
