/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/FiniteDisjointSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing

/-!
# Sections of a sheaf of modules over a disjoint union

Restriction to the members of a covering family is injective on sections of a sheaf of modules,
and if the members are disjoint and each is a subobject of the target it is also surjective.
Together these two statements say that the sections over a disjoint union of the members of a
covering family are the product of the sections over the members, which is the sheaf condition
for that decomposition.

The two halves cost different hypotheses, and it is worth keeping them apart.  Injectivity is
separatedness and needs nothing but the covering property.  Surjectivity needs the family to be
compatible with itself: a section of the target over each member has to restrict to one section
on each object mapping into two members over the base, and that is what disjointness buys.  The
disjointness hypothesis is stated as the assertion that the empty sieve covers any object mapping
compatibly into two distinct members, which is the site-level statement that their intersection
is empty; the sheaf condition then makes the sections over such an object trivial, so the two
restrictions agree there for free.

Neither statement needs the family to be finite, and neither needs a coproduct to exist in the
site: what is used of a disjoint union is exactly that its pieces cover it, are subobjects of
it, and meet in nothing.  Finiteness matters only to the consumer, which needs the disjoint
union to be an object of the site.

The conclusions are stated as surjectivity and injectivity of the map which restricts a section
to all the members at once, which is the shape
`SheafOfModules.jointlyDetectsRange_of_detectsRange` consumes.

## Main results

* `SheafOfModules.injective_restrict`: **restriction to the members of a covering family is
  injective on sections.**

## Implementation notes

The sheaf condition of a `SheafOfModules` is a condition on its underlying presheaf of abelian
groups, so elementwise statements go through the presheaf of types obtained by composing with
the forgetful functor; `SheafOfModules.isSheaf_sections` records that composite as a sheaf, and
all the element-level reasoning happens in `CategoryTheory.Presieve.IsSheafFor` for it.  The
values and restriction maps of that composite are definitionally the values and restriction maps
of the sheaf of modules, so no translation lemma is needed between them.

Compatibility of a family of sections indexed by the members is `Presieve.Arrows.Compatible`,
the form in which `CategoryTheory.Presieve.isSheafFor_arrows_iff` states the sheaf condition for
a presieve of arrows.  That avoids choosing a factorisation for every arrow of the generated
sieve, which is the only reason the disjointness hypothesis can be stated for the members
themselves rather than for arbitrary arrows below them.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The presheaf of sets of sections of a sheaf of modules is a sheaf: the sheaf condition of a
sheaf of modules is one on its underlying presheaf of abelian groups, and the forgetful functor
to sets preserves it. -/
lemma isSheaf_sections (M : SheafOfModules.{m} R) :
    Presheaf.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}) :=
  ((sheafCompose J (CategoryTheory.forget AddCommGrpCat.{m})).obj
    ⟨M.val.presheaf, M.isSheaf⟩).2

/-- The sections of a sheaf of modules satisfy the sheaf condition for a covering family of
arrows. -/
lemma isSheafFor_ofArrows (M : SheafOfModules.{m} R) {W : C} {I : Type w} {V : I → C}
    (a : ∀ i, V i ⟶ W) (ha : Sieve.ofArrows V a ∈ J W) :
    Presieve.IsSheafFor (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})
      (Presieve.ofArrows V a) := by
  rw [Presieve.isSheafFor_iff_generate]
  exact M.isSheaf_sections.isSheafFor _ ha

/-- The restrictions of a single section to the members of a family are a compatible family. -/
lemma compatible_restrict (M : SheafOfModules.{m} R) {W : C} {I : Type w} {V : I → C}
    (a : ∀ i, V i ⟶ W) (n : M.val.obj (op W)) :
    Presieve.Arrows.Compatible (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}) a
      (fun i ↦ M.val.restrictₛₗ (a i).op n) := by
  intro i j Z gi gj hcomm
  change M.val.map gi.op (M.val.map (a i).op n) = M.val.map gj.op (M.val.map (a j).op n)
  rw [← M.val.map_comp_apply, ← M.val.map_comp_apply, ← op_comp, ← op_comp, hcomm]

/-- **Restriction to the members of a covering family is injective on the sections of a sheaf of
modules.**  Two sections with the same restrictions are amalgamations of the same compatible
family, and an amalgamation is unique.  No disjointness and no finiteness are involved: this is
separatedness. -/
theorem injective_restrict (M : SheafOfModules.{m} R) {W : C} {I : Type w} {V : I → C}
    (a : ∀ i, V i ⟶ W) (ha : Sieve.ofArrows V a ∈ J W) :
    Function.Injective
      fun n : M.val.obj (op W) ↦ fun i ↦ M.val.restrictₛₗ (a i).op n := by
  intro n n' h
  obtain ⟨t, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff _ a).1
    (M.isSheafFor_ofArrows a ha) (fun i ↦ M.val.restrictₛₗ (a i).op n)
    (M.compatible_restrict a n)
  exact (huniq n (fun _ ↦ rfl)).trans (huniq n' (fun i ↦ (congrFun h i).symm)).symm

end SheafOfModules

end
