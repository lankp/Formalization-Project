/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstantCoefficients.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Stalks of inverse images

## Main definitions

* `AlgebraicGeometry.sheafFiberIsoOfAdjOfFiberIso`: the stalk of the inverse image of a sheaf.

## Main results

* `AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_commRingCat`: sheafification of
  presheaves of commutative rings inverts the locally bijective morphisms and no other.

## References

* [Stacks Project, Tag 05VB](https://stacks.math.columbia.edu/tag/05VB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.SheafOfModules

/-- A morphism of presheaves of commutative rings induces an isomorphism of the associated sheaves
if and only if it is locally bijective. -/
lemma wEqualsLocallyBijective_commRingCat.{z, u', v'}
    {C : Type u'} [Category.{v'} C] (J : GrothendieckTopology C)
    [UnivLE.{u', z}] [UnivLE.{v', z}] :
    J.WEqualsLocallyBijective CommRingCat.{z} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v', z, u', z + 1, z} J

end AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry

section

universe z uC vC uD vD uA vA

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}

/-- Let `G` be a continuous functor of sites, and let `p` and `q` be points of its source and target
such that the fibre functor of `q` restricts to that of `p`. Then the stalk at `q` of the inverse
image of a sheaf is its stalk at `p`. -/
def sheafFiberIsoOfAdjOfFiberIso {D : Type uD} [Category.{vD} D]
    {K : GrothendieckTopology D} (p : J.Point.{z}) (q : K.Point.{z}) (G : C ⥤ D)
    [G.IsContinuous J K] (e : G ⋙ q.fiber ≅ p.fiber)
    {A : Type uA} [Category.{vA} A] [HasProducts.{z} A] [HasColimitsOfSize.{z, z} A]
    {L : Sheaf J A ⥤ Sheaf K A} (adj : L ⊣ G.sheafPushforwardContinuous A J K) :
    L ⋙ q.sheafFiber ≅ p.sheafFiber := by
  let ee := Functor.flipping.functor.mapIso
    (Functor.isoWhiskerRight (NatIso.op e.symm) (piConst (C := A)).flip)
  let e' : q.skyscraperSheafFunctor ⋙ G.sheafPushforwardContinuous A J K ≅
      p.skyscraperSheafFunctor := NatIso.ofComponents
    (fun M ↦ (fullyFaithfulSheafToPresheaf J A).preimageIso (ee.app M))
    (by intro M N f; ext U; exact congrArg (fun k ↦ k.app U) (ee.hom.naturality f))
  exact ((conjugateIsoEquiv (adj.comp q.skyscraperSheafAdjunction)
    p.skyscraperSheafAdjunction).symm e').symm

end

end AlgebraicGeometry

end

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w r
