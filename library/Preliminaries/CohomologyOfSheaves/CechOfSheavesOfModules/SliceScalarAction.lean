/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechOfSheavesOfModules/SliceScalarAction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.ModuleValuedAlternatingComplex

/-!
# The action of $R(V)$ on the sections over a smaller open set

Let $R$ be a sheaf of rings on a topological space, $I$ a sheaf of $R$-modules and $W \subseteq V$
open sets.  `DCAG.Cohomology.CechSheaf.sectionsModuleOfLE` makes $I(W)$ a module over $R(V)$ by the
restriction of $I$ to the site of open subsets of $V$.  This is the action of $R(W)$ through the
restriction map $R(V) \to R(W)$.

## Main definitions

* `DCAG.Cohomology.CechSheaf.topSliceHom`: the morphism from $V$ to $W$ in the opposite of the
  category of open subsets of $V$.

## Main results

* `DCAG.Cohomology.CechSheaf.hom_map_topSliceHom`: it induces the restriction map $R(V) \to R(W)$.
* `DCAG.Cohomology.CechSheaf.smul_sectionsModuleOfLE`: $a \in R(V)$ acts on $I(W)$ as $a|_W$.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe uX uR uM v

namespace DCAG.Cohomology.CechSheaf

/-- If $f = g : S \to T$, then $r \in S$ acts on the restriction of scalars of a $T$-module along
$f$ as $g(r)$. -/
theorem smul_restrictScalars_of_hom_eq {S T : Type*} [Ring S] [Ring T] {f g : S →+* T}
    (hfg : f = g) (M : ModuleCat.{v} T) (r : S) (m : ToType M) :
    letI : Module S (ToType M) := ((ModuleCat.restrictScalars f).obj M).isModule
    r • m = g r • m := by
  subst hfg
  rfl

noncomputable section

variable {X : Type uX} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{uR}}
  (V : Opens X) (I : SheafOfModules.{uM} R) {W : Opens X} (h : W ≤ V)

/-- The morphism from $V$ to $W \subseteq V$ in the opposite of the category of open subsets of $V$.
It is an abbreviation, so that its uniqueness applies. -/
abbrev topSliceHom (h : W ≤ V) :
    op (Over.mk (𝟙 V)) ⟶ op (Over.mk (homOfLE h)) :=
  (Over.mkIdTerminal (X := V)).op.to (op (Over.mk (homOfLE h)))

/-- The morphism `topSliceHom V h` induces the restriction map $R(V) \to R(W)$. -/
theorem hom_map_topSliceHom :
    ((R.over V).obj.map (topSliceHom V h)).hom = (R.obj.map (homOfLE h).op).hom := by
  rw [(Over.mkIdTerminal (X := V)).op.hom_ext (topSliceHom V h)
    (Over.homMk (homOfLE h) (Subsingleton.elim _ _) :
      (Over.mk (homOfLE h) : Over V) ⟶ Over.mk (𝟙 V)).op]
  rfl

/-- For $W = V$ the morphism `topSliceHom` induces the identity of $R(W)$. -/
theorem hom_map_topSliceHom_self (W : Opens X) :
    ((R.over W).obj.map (topSliceHom W (le_refl W))).hom = RingHom.id (SectionRing R W) := by
  rw [hom_map_topSliceHom W (le_refl W)]
  exact congrArg RingCat.Hom.hom (R.obj.map_id (op W))

/-- An element $a \in R(V)$ acts on $I(W)$ as $a|_W \in R(W)$. -/
theorem smul_sectionsModuleOfLE (a : SectionRing R V)
    (x : ToType ((abSections I).obj (op W))) :
    letI := sectionsModuleOfLE V I h
    letI := sectionsModuleOfLE W I (le_refl W)
    a • x = ((R.obj.map (homOfLE h).op).hom a) • x :=
  (smul_restrictScalars_of_hom_eq (hom_map_topSliceHom V h) (I.val.obj (op W)) a x).trans
    (smul_restrictScalars_of_hom_eq (hom_map_topSliceHom_self W) (I.val.obj (op W))
      ((R.obj.map (homOfLE h).op).hom a) x).symm

end

end DCAG.Cohomology.CechSheaf

end
