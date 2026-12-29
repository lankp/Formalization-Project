/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/RecoveryA/GlobalSectionsToCech.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Topology.Category.TopCat.Opens
public import Preliminaries.CohomologyOfSheaves.Cech.TotalComplexRefinement
import Preliminaries.Tags.StacksAttribute

/-!
# Global sections and the total Čech complex

Let `X` be a topological space and let `U : ι → Opens X` be a family of open subsets. Applying
the Čech construction of the family degreewise to a complex of abelian presheaves on `X` and
totalizing gives the total Čech complex, and a global section of a presheaf restricts to a
Čech cochain of degree zero. This file builds the resulting map from the complex of global
sections to the total Čech complex, and shows that it is compatible with the restriction map
attached to a refinement of the family.

## Main definitions

* `DCAG.Cech.globalSectionsCechRestriction` and
  `DCAG.Cech.globalSectionsCechRestrictionInt`: restriction of a global section into Čech
  degree `n`, for the nonnegatively graded and for the integer-indexed Čech complex.

## Main results

* `DCAG.Cech.ιTotalZero_comm`, `DCAG.Cech.ιTotalZero_naturality` and
  `DCAG.Cech.ιTotalZero_comp`: the three compatibilities of a degreewise map into the
  degree-zero row of a double complex with the total differential, with a totalized map, and
  with naturality, over an arbitrary preadditive category.

## Implementation notes

The Čech construction itself is not redefined here: `cechComplexFunctorInt`,
`cechBicomplexFunctor`, `cechTotalComplexFunctor` and `CechRefinementTransformation` are taken
from `Preliminaries.CohomologyOfSheaves.Cech.TotalComplexRefinement`, where they are
available for an arbitrary category with finite products; the present file instantiates them at
`TopologicalSpace.Opens X`. Consequently a complex of abelian presheaves is written out as a
complex in `(Opens X)ᵒᵖ ⥤ AddCommGrpCat`, which is also what `TopCat.Presheaf Ab X` denotes:
spelling it through `TopCat.Presheaf` would introduce a second, parallel `Preadditive`
instance on the same category and every identification across it would then have to be made
by hand.

The space and the coefficient universes are independent, and the index type of the family
lies in the coefficient universe, as the Čech product API requires.

Two kinds of identification recur. Degree `0` and degree `1` of the integer-indexed Čech
complex are degree `0` and degree `1` of the nonnegatively graded one; these are named
`cechExtendXIsoZero` and `cechExtendXIsoOne` so that the comparison isomorphism is one fixed
term wherever it occurs, rather than a fresh instance of `HomologicalComplex.extendXIso`
carrying its own proof. And degree-zero row of the Čech bicomplex of a complex `K` is the
family of Čech complexes of the terms of `K`; this identification is discharged once, at the
point of use, by stating the three facts that `globalSectionsToCech` needs — compatibility
with differentials, naturality, and compatibility with a totalized map — for abstract data in
`ιTotalZero_comm`, `ιTotalZero_naturality` and `ιTotalZero_comp`.

## References

* [Stacks Project, Tag 07M9](https://stacks.math.columbia.edu/tag/07M9)
* [Stacks Project, Tag 08BM](https://stacks.math.columbia.edu/tag/08BM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite

universe u v

namespace DCAG.Cech

variable (X : TopCat.{u}) {ι : Type v} (U : ι → TopologicalSpace.Opens X)

/-- The Čech-complex functor of a family of opens preserves zero morphisms. -/
instance cechComplexFunctor_preservesZeroMorphisms :
    (CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{v}) U).PreservesZeroMorphisms :=
  ⟨by
    intro P Q
    apply HomologicalComplex.Hom.ext
    funext n
    simp only [HomologicalComplex.zero_f]
    change Limits.Pi.map (fun i ↦ (0 : P.obj _ ⟶ Q.obj _)) = 0
    ext j
    simp⟩

/-- Restrict a global section to each intersection in Čech degree `n`. -/
noncomputable def globalSectionsCechRestriction
    (P : (TopologicalSpace.Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}) (n : ℕ) :
    P.obj (op ⊤) ⟶ ((CategoryTheory.cechComplexFunctor U).obj P).X n :=
  Pi.lift (fun _ ↦ P.map (homOfLE le_top).op)

/-- Restricting a global section to each piece commutes with restriction along a morphism of
formal coproducts. -/
private lemma pi_lift_restrict_comp_evalOp_map
    (P : (TopologicalSpace.Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v})
    {A B : FormalCoproduct.{v} (TopologicalSpace.Opens X)} (f : A ⟶ B) :
    (Pi.lift (fun _ : B.I ↦ P.map (homOfLE le_top).op)) ≫
        ((FormalCoproduct.evalOp _ AddCommGrpCat.{v}).obj P).map f.op =
      Pi.lift (fun _ : A.I ↦ P.map (homOfLE le_top).op) := by
  change (Pi.lift _) ≫ (Pi.lift _) = Pi.lift _
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc, ← P.map_comp]
  congr 1

/-- A global section restricted into Čech degree zero is a cocycle: its Čech differential
vanishes. -/
@[reassoc]
lemma globalSectionsCechRestriction_d (P : (TopologicalSpace.Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}) :
    globalSectionsCechRestriction X U P 0 ≫ ((CategoryTheory.cechComplexFunctor U).obj P).d 0 1 =
      0 := by
  let E := (FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk ι U).cech).obj P
  have hd : AlgebraicTopology.AlternatingCofaceMapComplex.objD E 0 = E.δ 0 - E.δ 1 := by
    simp [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two,
      sub_eq_add_neg]
  have hcomp : ∀ r : P.obj (op ⊤) ⟶ E.obj (SimplexCategory.mk 0), r ≫ E.δ 0 = r ≫ E.δ 1 →
      r ≫ AlgebraicTopology.AlternatingCofaceMapComplex.objD E 0 = 0 := by
    intro r hr
    rw [hd, Preadditive.comp_sub, sub_eq_zero, hr]
  refine hcomp (globalSectionsCechRestriction X U P 0) ?_
  exact (pi_lift_restrict_comp_evalOp_map X P _).trans
    (pi_lift_restrict_comp_evalOp_map X P _).symm

/-- The compatibility with differentials of a map into Čech degree zero of a double complex,
stated for abstract data so that the identification of the two descriptions of the degree-zero
row happens once, where the lemma is applied. -/
lemma ιTotalZero_comm {A : Type u} [Category.{v} A] [Preadditive A]
    (M : HomologicalComplex₂ A (up ℤ) (up ℤ)) [M.HasTotal (up ℤ)]
    (L : CochainComplex A ℤ) (r : ∀ n : ℤ, L.X n ⟶ (M.X 0).X n)
    (hr : ∀ n : ℤ, r n ≫ (M.d 0 1).f n = 0)
    (hd : ∀ n : ℤ, L.d n (n + 1) ≫ r (n + 1) = r n ≫ (M.X 0).d n (n + 1)) (n : ℤ) :
    (r n ≫ M.ιTotal (up ℤ) 0 n n (by simp)) ≫ (M.total (up ℤ)).d n (n + 1) =
      L.d n (n + 1) ≫ r (n + 1) ≫ M.ιTotal (up ℤ) 0 (n + 1) (n + 1) (by simp) := by
  rw [Category.assoc, HomologicalComplex₂.ιTotal_d_up_ℤ]
  simp only [Int.negOnePow_zero, one_smul, Preadditive.comp_add, ← Category.assoc]
  have hr' : r n ≫ (M.d 0 (0 + 1)).f n = 0 := by rw [zero_add]; exact hr n
  rw [hr', zero_comp, zero_add, hd]

/-- Naturality of a map into Čech degree zero of a double complex, stated for abstract
data. -/
lemma ιTotalZero_naturality {A : Type u} [Category.{v} A] [Preadditive A]
    (M N : HomologicalComplex₂ A (up ℤ) (up ℤ)) [M.HasTotal (up ℤ)] [N.HasTotal (up ℤ)]
    (φ : M ⟶ N) (L L' : CochainComplex A ℤ) (ψ : L ⟶ L')
    (r : ∀ n : ℤ, L.X n ⟶ (M.X 0).X n) (s : ∀ n : ℤ, L'.X n ⟶ (N.X 0).X n)
    (h : ∀ n : ℤ, ψ.f n ≫ s n = r n ≫ (φ.f 0).f n) (n : ℤ) :
    ψ.f n ≫ s n ≫ N.ιTotal (up ℤ) 0 n n (by simp) =
      (r n ≫ M.ιTotal (up ℤ) 0 n n (by simp)) ≫
        (HomologicalComplex₂.total.map φ (up ℤ)).f n := by
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc, h]

end DCAG.Cech
