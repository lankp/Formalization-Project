/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/Sheaf/AbelianSheavesOnSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Injective abelian sheaves on a topological space

The category of sheaves of abelian groups on a topological space `X` has enough injectives,
and the injective embeddings can be chosen functorially. This is Tag 01DG.

Both statements come from the fact that abelian sheaves on `X` form a Grothendieck abelian
category: the site of opens of `X` is essentially small, so sheafification exists and
`Sheaf.isGrothendieckAbelian_of_essentiallySmall` applies, and a Grothendieck abelian category
has enough injectives. For the functorial statement one uses, in addition, the functorial
factorization of the monomorphisms by their right lifting property: factoring the zero map
`A ⟶ 0` functorially gives a monomorphism `A ⟶ Z A` whose cofibre has the right lifting
property against all monomorphisms, and for a map to the zero object that property is exactly
injectivity of `Z A`.

## Main definitions

No new definitions are introduced.

## Main results

* `DCAG.Injectives.abelianSheaf_enoughInjectives`: every abelian sheaf on `X` embeds into an
  injective abelian sheaf.

## Implementation notes

Abelian sheaves on `X` are represented by `TopCat.Sheaf AddCommGrpCat X`. The two assertions
of the source are recorded separately, the first as an instance so that it is available to
instance search.

## References

* [Stacks Project, Tag 01DG](https://stacks.math.columbia.edu/tag/01DG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped ZeroObject

universe u v

namespace DCAG.Injectives

/-- **Stacks 01DG.** The category of abelian sheaves on a topological space has enough
injectives. -/
@[stacks 01DG "enough injectives"]
instance abelianSheaf_enoughInjectives (X : TopCat.{u}) :
    EnoughInjectives (TopCat.Sheaf AddCommGrpCat.{max u v} X) := by
  let : Limits.PreservesLimits (forget AddCommGrpCat.{max u v}) :=
    AddCommGrpCat.forget_preservesLimits
  let : ∀ U : Opens X, Small.{u} ((Opens.grothendieckTopology X).Cover U)ᵒᵖ :=
    fun _ => inferInstance
  let J := Opens.grothendieckTopology X
  let : HasSheafify J AddCommGrpCat.{max u v} :=
    hasSheafifyEssentiallySmallSite J AddCommGrpCat
  let : Abelian (TopCat.Sheaf AddCommGrpCat.{max u v} X) := sheafIsAbelian
  exact @IsGrothendieckAbelian.enoughInjectives.{max u v, max u v, max (u + 1) (v + 1)}
    _ _ _ (Sheaf.isGrothendieckAbelian_of_essentiallySmall J AddCommGrpCat)

end DCAG.Injectives
