/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/UniverseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily

/-!
# Points of a site in a larger universe

## Main definitions

* `CategoryTheory.Functor.Elements.uliftEquiv`: a functor `F` to types and its lift to a larger
  universe have equivalent categories of elements.
* `CategoryTheory.GrothendieckTopology.Point.ulift`: a point of a site as a point in a larger
  universe.

## Main results

* `CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.ulift`,
  `CategoryTheory.GrothendieckTopology.IsConservativeFamily.ulift`: the lift of a small
  conservative family of points to a larger universe is conservative.
-/

@[expose] public section

universe w' w v u t

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace Functor.Elements

variable (F : C ⥤ Type w)

/-- The comparison functor of `CategoryTheory.Functor.Elements.uliftEquiv`: an element of `F` is an
element of the lift `F ⋙ uliftFunctor`. -/
def ulift : F.Elements ⥤ (F ⋙ uliftFunctor.{w'}).Elements where
  obj x := .mk (F := F ⋙ uliftFunctor.{w'}) (obj := x.obj) (ULift.up x.val)
  map f := Functor.Elements.homMk f.hom (congrArg ULift.up f.map_val)

/-- The functor from the category of elements of the lift `F ⋙ uliftFunctor` to that of `F`. -/
def uliftInv : (F ⋙ uliftFunctor.{w'}).Elements ⥤ F.Elements where
  obj x := .mk (F := F) (obj := x.obj) x.val.down
  map f := Functor.Elements.homMk f.hom (congrArg ULift.down f.map_val)

/-- A functor `F` to types and its lift to a larger universe have equivalent categories of elements.
-/
def uliftEquiv : F.Elements ≌ (F ⋙ uliftFunctor.{w'}).Elements :=
  CategoryTheory.Equivalence.mk (ulift.{w'} F) (uliftInv.{w'} F) (eqToIso rfl) (eqToIso rfl)

/-- The category of elements of `F ⋙ uliftFunctor` is cofiltered when that of `F` is. -/
instance [IsCofiltered F.Elements] : IsCofiltered (F ⋙ uliftFunctor.{w'}).Elements :=
  IsCofiltered.of_equivalence (uliftEquiv.{w'} F)

/-- The category of elements of `F ⋙ uliftFunctor.{w'}` is `max w w'`-initially small when that
of `F` is `w`-initially small. -/
instance [InitiallySmall.{w} F.Elements] :
    InitiallySmall.{max w w'} (F ⋙ uliftFunctor.{w'}).Elements :=
  have : InitiallySmall.{max w w'} F.Elements :=
    initiallySmall_of_initial_of_essentiallySmall (fromInitialModel.{w} F.Elements)
  initiallySmall_of_initial_of_initiallySmall (uliftEquiv.{w'} F).functor

end Functor.Elements

variable {J : GrothendieckTopology C}

/-- A point of a site as a point in a larger universe: the fibre functor is composed with
`uliftFunctor`. -/
@[simps fiber]
def GrothendieckTopology.Point.ulift (Φ : GrothendieckTopology.Point.{w} J) :
    GrothendieckTopology.Point.{max w w'} J where
  fiber := Φ.fiber ⋙ uliftFunctor.{w'}
  jointly_surjective R hR x := by
    obtain ⟨Y, f, hf, y, hy⟩ := Φ.jointly_surjective R hR x.down
    exact ⟨Y, f, hf, ULift.up y, congrArg ULift.up hy⟩

open GrothendieckTopology in
/-- If a family of points in the universe `max w w'` contains the lifts of the points of a small
conservative family in the universe `w`, then it is conservative. -/
theorem ObjectProperty.IsConservativeFamilyOfPoints.ulift
    {P : ObjectProperty (Point.{w} J)} [ObjectProperty.Small.{w} P]
    [LocallySmall.{w} C] [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    [LocallySmall.{max w w'} C] [HasSheafify J (Type (max w w'))]
    (hP : P.IsConservativeFamilyOfPoints)
    {Q : ObjectProperty (Point.{max w w'} J)} (hQ : ∀ Φ : Subtype P, Q (Φ.1.ulift.{w'})) :
    Q.IsConservativeFamilyOfPoints := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro X S hS
  refine J.superset_covering
    (S := Sieve.ofArrows (fun j : Σ Z : C, { g : Z ⟶ X // S.arrows g } ↦ j.1)
      (fun j ↦ j.2.1)) ?_ ?_
  · rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun j ↦ j.2.2
  · rw [hP.jointly_reflect_ofArrows_mem_of_small]
    intro Φ x
    obtain ⟨Z, g, hg, y, hy⟩ := hS ⟨_, hQ ⟨Φ.obj, Φ.property⟩⟩ (ULift.up x)
    exact ⟨⟨Z, g, hg⟩, y.down, congrArg ULift.down hy⟩

namespace GrothendieckTopology

/-- The lift to a larger universe of a small conservative family of points is conservative. -/
theorem IsConservativeFamily.ulift {ι : Type t} [Small.{w} ι] {p : ι → Point.{w} J}
    [LocallySmall.{w} C] [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    [LocallySmall.{max w w'} C] [HasSheafify J (Type (max w w'))]
    (hp : IsConservativeFamily p) :
    IsConservativeFamily (fun i ↦ (p i).ulift.{w'}) := by
  rw [isConservativeFamily_iff_ofObj]
  refine ((isConservativeFamily_iff_ofObj p).1 hp).ulift.{w'} (fun Φ ↦ ?_)
  obtain ⟨i, hi⟩ := (ObjectProperty.ofObj_iff p _).1 Φ.2
  rw [← hi]
  exact ObjectProperty.ofObj_apply _ i

end GrothendieckTopology

end CategoryTheory
