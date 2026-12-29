/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FilteredCardIndex/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.CategoryTheory.Subobject.Basic
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Subobject.Comma
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Subobject.WellPowered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# A filtered colimit is a directed colimit indexed by a preorder in `Type u`

A colimit over a filtered, essentially `w`-small category is also a colimit over a nonempty
directed preorder in `Type w`, and every object of the new diagram is an object of the old one.
The second half of the file specialises this to diagrams of quasi-coherent, finite, finitely
presented algebra sheaves on a scheme.

## Main results

* `DCAG.FilteredCardIndex.exists_directed_index_of_isFiltered`: a colimit over a filtered,
  essentially `w`-small index is a colimit over a nonempty directed preorder in `Type w`,
  preserving any property of the objects of the diagram.

## References

* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
* [Stacks Project, Tag 0032](https://stacks.math.columbia.edu/tag/0032)
* [Alexander Grothendieck and Jean-Louis Verdier, *Exposé I : Préfaisceaux*, SGA 4 I 8.1.6]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe w v₂ u₂ v₁ u₁ u

namespace DCAG.FilteredCardIndex

section General

variable {C : Type u₁} [Category.{v₁} C]

/-- The objects of a full subcategory of a `w`-small category form a `w`-small type: the
inclusion on objects is injective, the property being a `Prop`. -/
instance small_fullSubcategory [Small.{w} C] (P : ObjectProperty C) :
    Small.{w} P.FullSubcategory :=
  small_of_injective (f := fun B : P.FullSubcategory => B.obj)
    fun _ _ h => ObjectProperty.FullSubcategory.ext h

/-- If `D` is a filtered, essentially `w`-small category and `A` is the colimit of a diagram
`G : D ⥤ C` under the cocone `t`, then `A` is also the colimit of a diagram indexed by a nonempty
directed preorder lying in `Type w`, and every object of the new diagram is an object of the old
one — so any property `P` holding throughout `G` holds throughout the new diagram. -/
theorem exists_directed_index_of_isFiltered {D : Type u₂} [Category.{v₂} D]
    [IsFiltered D] [EssentiallySmall.{w} D] {G : D ⥤ C} {A : C}
    (t : G ⟶ (Functor.const D).obj A) (ht : IsColimit (Cocone.mk A t))
    (P : C → Prop) (hP : ∀ d, P (G.obj d)) :
    ∃ (I : Type w) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (F : I ⥤ C) (s : F ⟶ (Functor.const I).obj A) (_ : IsColimit (Cocone.mk A s)),
      ∀ i, P (F.obj i) := by
  have : IsFiltered (SmallModel.{w} D) := IsFiltered.of_equivalence (equivSmallModel.{w} D)
  obtain ⟨α, _, _, _, F₀, _⟩ := IsFiltered.exists_directed (SmallModel.{w} D)
  let e : SmallModel.{w} D ≌ D := (equivSmallModel.{w} D).symm
  refine ⟨α, inferInstance, inferInstance, inferInstance, F₀ ⋙ e.functor ⋙ G,
    (((Cocone.mk A t).whisker e.functor).whisker F₀).ι, ?_, fun i => hP _⟩
  exact (Functor.Final.isColimitWhiskerEquiv F₀ _).symm (ht.whiskerEquivalence e)

end General

end DCAG.FilteredCardIndex

end
