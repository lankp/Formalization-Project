/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ComponentIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The components of an isomorphism of complexes of abelian groups

An isomorphism `A ≅ B` of complexes of abelian groups is in each degree an isomorphism of groups.

## Main definitions

* `DCAG.Homology.componentIso`: the isomorphism in degree `n`.

## Main results

* `DCAG.Homology.componentIso_inv_hom_apply`, `DCAG.Homology.componentIso_hom_inv_apply`: its two
  directions are inverse to each other on elements.
* `DCAG.Homology.componentIso_hom_injective`: it is injective.
-/

@[expose] public section

open CategoryTheory

universe u

namespace DCAG.Homology

/-- The isomorphism in degree `n` of an isomorphism of complexes of abelian groups. An abbreviation,
so that it unfolds to its components. -/
abbrev componentIso {c : ComplexShape ℤ} {A B : HomologicalComplex AddCommGrpCat.{u} c}
    (e : A ≅ B) (n : ℤ) : A.X n ≅ B.X n :=
  (HomologicalComplex.eval AddCommGrpCat c n).mapIso e

/-- In each degree `e.inv` followed by `e.hom` is the identity on elements. -/
lemma componentIso_inv_hom_apply {c : ComplexShape ℤ}
    {A B : HomologicalComplex AddCommGrpCat.{u} c} (e : A ≅ B) (n : ℤ) (x : B.X n) :
    (e.hom.f n).hom ((e.inv.f n).hom x) = x :=
  (componentIso e n).inv_hom_id_apply x

/-- In each degree `e.hom` followed by `e.inv` is the identity on elements. -/
lemma componentIso_hom_inv_apply {c : ComplexShape ℤ}
    {A B : HomologicalComplex AddCommGrpCat.{u} c} (e : A ≅ B) (n : ℤ) (x : A.X n) :
    (e.inv.f n).hom ((e.hom.f n).hom x) = x :=
  (componentIso e n).hom_inv_id_apply x

/-- In each degree `e.hom` is injective. -/
lemma componentIso_hom_injective {c : ComplexShape ℤ}
    {A B : HomologicalComplex AddCommGrpCat.{u} c} (e : A ≅ B) (n : ℤ) :
    Function.Injective (e.hom.f n).hom := by
  intro x y h
  simpa only [componentIso_hom_inv_apply] using congrArg (e.inv.f n).hom h

end DCAG.Homology
