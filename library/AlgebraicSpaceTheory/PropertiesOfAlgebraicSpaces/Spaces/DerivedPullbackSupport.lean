/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedPullbackSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackGeometricStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Supports of derived pullbacks on algebraic spaces

Let $g \colon X' \to X$ be a morphism of algebraic spaces. If $E$ in $D(X)$ is supported on $Y
\subseteq |X|$, then $Lg^*E$ is supported on $|g|^{-1}(Y)$.

## Main results

* `AlgebraicGeometry.Space.mem_supportOfSheaf_iff_nontrivial_moduleStalk`: a point lies in the
  support of a module if and only if a geometric stalk over it is nonzero.
* `AlgebraicGeometry.Space.isZero_geometricDerivedStalk_iff`: a derived stalk is zero if and only if
  the stalks of all cohomology sheaves are.
* `AlgebraicGeometry.Space.cohomologySupportedOn_smallEtaleDerivedModulePullback`: the support of
  $Lg^*E$.

## References

* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A point of an algebraic space lies in the support of a module if and only if the stalk of the
module at some geometric point over it is nonzero. -/
theorem mem_supportOfSheaf_iff_nontrivial_moduleStalk (X : AlgebraicSpaces B S hS)
    (F : Modules.{u, u} B S hS X.1 X.2) (x : points B S hS X.1) :
    x ∈ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) ↔
      ∃ xbar : GeometricPoint B S hS X.1, xbar.LiesOver x ∧
        Nontrivial (DCAG.moduleStalk (etaleSitePoint B S hS X.1 xbar X.2)
          (smallEtaleRingedTopos B S hS X).O F) := by
  refine (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F x).trans
    (exists_congr fun xbar ↦ and_congr_right fun _ ↦ ?_)
  let e := (geometricModuleStalkAddEquiv B S hS X xbar F).symm.trans
    (DCAG.moduleStalkLargeAddEquiv (etaleSitePoint B S hS X.1 xbar X.2)
      (smallEtaleRingedTopos B S hS X).O F)
  exact ⟨fun _ ↦ e.injective.nontrivial, fun _ ↦ e.symm.injective.nontrivial⟩

/-- The derived geometric stalk of $K$ is zero if and only if the stalks of all cohomology sheaves
of $K$ are zero. -/
theorem isZero_geometricDerivedStalk_iff {X : AlgebraicSpaces B S hS}
    (xbar : GeometricPoint B S hS X.1) (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    IsZero ((geometricDerivedStalk B S hS xbar).obj K) ↔
      ∀ i : ℤ, Subsingleton (DCAG.moduleStalk (etaleSitePoint B S hS X.1 xbar X.2)
        (smallEtaleRingedTopos B S hS X).O
          ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj K)) := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  refine forall_congr' fun i ↦ ?_
  rw [← ModuleCat.isZero_iff_subsingleton]
  exact (((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 xbar X.2)
    (smallEtaleRingedTopos B S hS X).O).mapDerivedCategoryHomologyFunctorIso i).app K
    ).isZero_iff

/-- If $E$ in $D(X)$ is supported on $Y \subseteq |X|$, then $Lg^*E$ is supported on $|g|^{-1}(Y)$
for every morphism $g \colon X' \to X$. -/
theorem cohomologySupportedOn_smallEtaleDerivedModulePullback {X' X : AlgebraicSpaces B S hS}
    (g : X' ⟶ X) {Y : Set (points B S hS X.1)} (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : CohomologySupportedOn B S hS X.1 X.2 Y E) :
    CohomologySupportedOn B S hS X'.1 X'.2 (pointsMap B S hS X'.1 g.hom ⁻¹' Y)
      ((smallEtaleDerivedModulePullback B S hS g).obj E) := by
  intro i x hx
  by_contra hxY
  obtain ⟨xbar, hxbar, hnt⟩ := (mem_supportOfSheaf_iff_nontrivial_moduleStalk X' _ x).1 hx
  have hlies : (geometricPointMap g.hom xbar).LiesOver (pointsMap B S hS X'.1 g.hom x) := by
    rw [GeometricPoint.LiesOver, geometricPointMap_image, hxbar]
  have h₀ : IsZero ((geometricDerivedStalk B S hS (geometricPointMap g.hom xbar)).obj E) := by
    refine (isZero_geometricDerivedStalk_iff _ E).2 fun j ↦ ?_
    rw [← not_nontrivial_iff_subsingleton]
    intro hj
    exact hxY (hE j ((mem_supportOfSheaf_iff_nontrivial_moduleStalk X _ _).2 ⟨_, hlies, hj⟩))
  have h₁ : IsZero ((geometricDerivedStalk B S hS xbar).obj
      ((smallEtaleDerivedModulePullback B S hS g).obj E)) :=
    (((geometricStalkDerivedExtension g xbar).functor.map_isZero h₀)).of_iso
      ((derivedPullbackGeometricStalkIso g xbar).app E).symm
  exact (not_subsingleton_iff_nontrivial.2 hnt) ((isZero_geometricDerivedStalk_iff xbar _).1 h₁ i)

end AlgebraicGeometry.Space
