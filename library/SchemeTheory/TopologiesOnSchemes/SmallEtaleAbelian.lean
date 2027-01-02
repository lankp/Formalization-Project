/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.Abelian
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall

/-!
# Sheafification on the small étale sites

The small étale site and the small affine étale site of a scheme are essentially small, so
presheaves with values in a concrete category in the universe of the morphisms have a
sheafification.

## Main results

For each of the two sites, in the namespaces `AlgebraicGeometry.SmallEtale` and
`AlgebraicGeometry.SmallAffineEtale`:

* `hasSheafify`: the sheafification exists.
* `wEqualsLocallyBijective`: a morphism of presheaves becomes an isomorphism exactly if it is
  locally bijective.
* `instAbelianSheaf`, `isGrothendieckAbelian_sheaf`: the sheaves of abelian groups form a
  Grothendieck abelian category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u' u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace SmallEtale

section Concrete

variable {A : Type u'} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

/-- Presheaves on the small étale site have a sheafification. -/
noncomputable instance hasSheafify : HasSheafify (topology B S hS) A :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- On the small étale site the morphisms that sheafification inverts are the locally bijective
ones. -/
instance wEqualsLocallyBijective : (topology B S hS).WEqualsLocallyBijective A :=
  .ofEssentiallySmall.{u} _

end Concrete

/-- The sheaves of abelian groups on the small étale site form an abelian category. -/
noncomputable instance instAbelianSheaf :
    Abelian (Sheaf (topology B S hS) AddCommGrpCat.{u}) :=
  CategoryTheory.sheafIsAbelian

/-- The sheaves of abelian groups on the small étale site form a Grothendieck abelian category. -/
instance isGrothendieckAbelian_sheaf :
    IsGrothendieckAbelian.{u} (Sheaf (topology B S hS) AddCommGrpCat.{u}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

end SmallEtale

namespace SmallAffineEtale

section Concrete

variable {A : Type u'} [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

/-- Presheaves on the small affine étale site have a sheafification. -/
noncomputable instance hasSheafify : HasSheafify (topology B S hS) A :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- On the small affine étale site the morphisms that sheafification inverts are the locally
bijective ones. -/
instance wEqualsLocallyBijective : (topology B S hS).WEqualsLocallyBijective A :=
  .ofEssentiallySmall.{u} _

end Concrete

/-- The sheaves of abelian groups on the small affine étale site form an abelian category. -/
noncomputable instance instAbelianSheaf :
    Abelian (Sheaf (topology B S hS) AddCommGrpCat.{u}) :=
  CategoryTheory.sheafIsAbelian

/-- The sheaves of abelian groups on the small affine étale site form a Grothendieck abelian
category. -/
instance isGrothendieckAbelian_sheaf :
    IsGrothendieckAbelian.{u} (Sheaf (topology B S hS) AddCommGrpCat.{u}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

end SmallAffineEtale

end AlgebraicGeometry
