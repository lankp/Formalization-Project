/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedSupportEtaleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero

/-!
# Supports and restriction along an étale morphism of algebraic spaces

Let $g \colon Y \to X$ be an étale morphism of algebraic spaces and $E$ in $D(X)$. The restriction
$E|_Y$ is zero if and only if the cohomology of $E$ is supported outside the image of $|Y|$.

## Main results

* `AlgebraicGeometry.Space.isZero_etaleModulePullback_mapDerivedCategory_of_disjoint`: $E|_Y = 0$ if
  $E$ is supported on a set which the image of $|Y|$ does not meet.
* `AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback`: the
  converse.
* `AlgebraicGeometry.Space.isZero_etaleModulePullback_iff_disjoint_supportOfSheaf`: the case of a
  module.

## References

* [Stacks Project, Tag 08GF](https://stacks.math.columbia.edu/tag/08GF)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- Let $g \colon Y \to X$ be étale and $E$ in $D(X)$ supported on $T \subseteq |X|$. If the image
of $|Y|$ does not meet $T$, then $E|_Y = 0$. -/
theorem isZero_etaleModulePullback_mapDerivedCategory_of_disjoint
    {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)
    (T : Set (points B S hS X.1))
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : CohomologySupportedOn B S hS X.1 X.2 T E)
    (hdisj : Disjoint (Set.range (pointsMap B S hS Y.1 g.hom)) T) :
    IsZero ((etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategory.obj E) := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  intro n
  refine IsZero.of_iso ?_
    (((etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategoryHomologyIso n).app E)
  change IsZero ((etaleModulePullback.{u, u} B S hS g hg).obj
    ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) n).obj E))
  have hsupp := supportOfSheaf_toSheaf_etaleModulePullback B S hS g hg
    ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) n).obj E)
  exact (supportOfSheaf_eq_empty_iff_isZero B S hS Y _).mp
    (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      Set.disjoint_left.mp hdisj ⟨p, rfl⟩ (hE n (hsupp.subset hp)))

/-- Let $g \colon Y \to X$ be étale and $E$ in $D(X)$ supported on the complement of the image of
$|Z|$, for a morphism $Z \to X$. If the image of $|Y|$ lies in that of $|Z|$, then $E|_Y = 0$. -/
theorem isZero_etaleModulePullback_mapDerivedCategory_of_range_subset
    {X Y : AlgebraicSpaces B S hS} {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : Z ⟶ X.1}
    (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : CohomologySupportedOn B S hS X.1 X.2
      (Set.range (pointsMap B S hS Z i))ᶜ E)
    (hrange : Set.range (pointsMap B S hS Y.1 g.hom) ⊆ Set.range (pointsMap B S hS Z i)) :
    IsZero ((etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategory.obj E) :=
  isZero_etaleModulePullback_mapDerivedCategory_of_disjoint B S hS g hg _ E hE
    (Set.disjoint_right.mpr fun _ ha hb ↦ ha (hrange hb))

/-- For an étale morphism $g \colon Y \to X$ and a module $M$ on $X$, $M|_Y = 0$ if and only if the
image of $|Y|$ does not meet the support of $M$. -/
theorem isZero_etaleModulePullback_iff_disjoint_supportOfSheaf
    {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    IsZero ((etaleModulePullback.{u, u} B S hS g hg).obj M) ↔
      Disjoint (supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M))
        (Set.range (pointsMap B S hS Y.1 g.hom)) := by
  rw [← supportOfSheaf_eq_empty_iff_isZero B S hS Y,
    supportOfSheaf_toSheaf_etaleModulePullback B S hS g hg M, Set.preimage_eq_empty_iff]

/-- Let $g \colon Y \to X$ be étale and $E$ in $D(X)$. If $E|_Y = 0$, then $E$ is supported on the
complement of the image of $|Y|$. -/
theorem cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback
    {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : IsZero ((etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategory.obj E)) :
    CohomologySupportedOn B S hS X.1 X.2
      (Set.range (pointsMap B S hS Y.1 g.hom))ᶜ E := fun i ↦
  Set.subset_compl_iff_disjoint_right.2
    ((isZero_etaleModulePullback_iff_disjoint_supportOfSheaf B S hS g hg _).1
      ((Functor.map_isZero
          (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i) hE).of_iso
        (((etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategoryHomologyIso i).app E).symm))

end AlgebraicGeometry.Space
