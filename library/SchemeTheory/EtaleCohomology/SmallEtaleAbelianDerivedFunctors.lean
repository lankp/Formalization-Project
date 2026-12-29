/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleAbelianDerivedFunctors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.EtaleCohomology.Sheafification.SmallEtaleAbelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# Derived direct and inverse image on abelian sheaves of the small étale site

Let `f : X ⟶ Y` be a morphism of schemes. Direct image `f_*` and inverse image `f⁻¹` on
abelian sheaves for the small étale topology are adjoint, and `f⁻¹` is exact. This file builds
the two functors they induce on the **unbounded** derived categories: the inverse image is
exact, so it is simply applied degreewise, while the direct image has to be derived, and the
derived functor exists because abelian sheaves on the small étale site form a Grothendieck
abelian category, where every unbounded complex has a K-injective resolution. The two derived
functors are again adjoint.

Boundedness is nowhere assumed: the right derived functor is a left Kan extension along the
localization `K(X_étale) ⥤ D(X_étale)` of the whole homotopy category, not the restriction of
such a Kan extension to bounded below complexes.

## Main results

* `DCAG.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale` and
  `DCAG.EtaleCohomology.enoughInjectives_sheaf_smallEtale` — abelian sheaves on the
  small étale site form a Grothendieck abelian category and have enough injectives.

## Implementation notes

Coefficients are `AddCommGrpCat.{max (u + 1) v}` for a scheme universe `u` and an arbitrary `v`;
`Ab.{u + 1}` is the case `v = 0`. The small étale site of a scheme in `Scheme.{u}` has its objects
in `Type (u + 1)`, so with this cutoff the coefficient category has the colimits computing the left
Kan extension along base change.

The existence of the unbounded derived direct image and the derived adjunction are instances of
`DCAG.DerivedFunctor.hasPointwiseRightDerivedFunctor_of_exists_isKInjective` and
`DCAG.DerivedFunctor.derivedAdjunction`, applied with the K-injective resolutions of Tag 079P.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.EtaleCohomology

variable {X Y : Scheme.{u}}

/-- Abelian sheaves on the small étale site of a scheme form a Grothendieck abelian category. -/
public instance isGrothendieckAbelian_sheaf_smallEtale (X : Scheme.{u}) :
    IsGrothendieckAbelian.{max (u + 1) v}
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology _

/-- Abelian sheaves on the small étale site of `X : Scheme.{u}` with coefficients in
`AddCommGrpCat.{u + 1}` form a Grothendieck abelian category relative to `u + 1`. -/
public theorem isGrothendieckAbelian_sheaf_smallEtale_objectUniverse (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  isGrothendieckAbelian_sheaf_smallEtale.{u, u + 1} X

/-- Abelian sheaves on the small étale site of a scheme have enough injectives, being a
Grothendieck abelian category. -/
public instance enoughInjectives_sheaf_smallEtale (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) :=
  inferInstance

/-- Abelian sheaves on the small étale site of a scheme have enough injectives when the
coefficients lie in the universe of the objects of the site. -/
public instance enoughInjectives_sheaf_smallEtale_objectUniverse (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
  enoughInjectives_sheaf_smallEtale.{u, u + 1} X

end DCAG.EtaleCohomology

end
