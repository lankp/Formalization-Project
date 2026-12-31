/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/ModuleStalkDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.ModulesOnSites.Sites.Point.ModuleStalkSheafExact

/-!
# The derived stalk at a point of a site

Let `Φ` be a point of a site and `O` a sheaf of commutative rings with stalk `O_Φ`.

## Main definitions

* `DCAG.derivedModuleFiber`: the functor `D(O) ⥤ D(O_Φ)` that the exact stalk functor induces.

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG

universe w v u d e

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [instance] preservesFiniteLimits_sheafModuleFiberOfCommRing

/-- The stalk functor of sheaves of modules at a point of a site preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsSheafModuleFiberOfCommRing :
    PreservesFiniteColimits (sheafModuleFiberOfCommRing Φ O) :=
  ((exactFunctor_iff _).mp (exactFunctor_sheafModuleFiberOfCommRing Φ O)).2

/-- The stalk functor of sheaves of modules at a point of a site is additive. -/
instance instAdditiveSheafModuleFiberOfCommRing :
    (sheafModuleFiberOfCommRing Φ O).Additive :=
  Functor.additive_of_preserves_binary_products _

variable [HasDerivedCategory.{d} (SheafOfModules.{w} (commRingSheafToRingSheaf O))]
  [HasDerivedCategory.{e}
    (ModuleCat.{w} ((Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj))]

/-- The derived stalk `D(O) ⥤ D(O_Φ)` at a point `Φ` of a site. It is an abbreviation, so that the
instances for functors between derived categories apply to it. -/
noncomputable abbrev derivedModuleFiber :
    DerivedCategory (SheafOfModules.{w} (commRingSheafToRingSheaf O)) ⥤
      DerivedCategory (ModuleCat.{w} ((Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj)) :=
  (sheafModuleFiberOfCommRing Φ O).mapDerivedCategory

end DCAG
