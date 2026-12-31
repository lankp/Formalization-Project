/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleAbelianDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import SchemeTheory.EtaleCohomology.Sheafification.SmallEtaleAbelian
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Étale sheaves of abelian groups have enough injectives

## Main results

* `DCAG.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale`: étale sheaves of abelian groups on
  a scheme form a Grothendieck abelian category.

## References

* [Stacks Project, Tag 01DU](https://stacks.math.columbia.edu/tag/01DU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.EtaleCohomology

/-- Étale sheaves of abelian groups form a Grothendieck abelian category. -/
instance isGrothendieckAbelian_sheaf_smallEtale (X : Scheme.{u}) :
    IsGrothendieckAbelian.{max (u + 1) v}
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology _

/-- `isGrothendieckAbelian_sheaf_smallEtale` for groups in the universe of the objects of the site.
-/
theorem isGrothendieckAbelian_sheaf_smallEtale_objectUniverse (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  isGrothendieckAbelian_sheaf_smallEtale.{u, u + 1} X

/-- Étale sheaves of abelian groups have enough injectives. -/
instance enoughInjectives_sheaf_smallEtale (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) :=
  inferInstance

/-- `enoughInjectives_sheaf_smallEtale` for groups in the universe of the objects of the site. -/
instance enoughInjectives_sheaf_smallEtale_objectUniverse (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  enoughInjectives_sheaf_smallEtale.{u, u + 1} X

end DCAG.EtaleCohomology
