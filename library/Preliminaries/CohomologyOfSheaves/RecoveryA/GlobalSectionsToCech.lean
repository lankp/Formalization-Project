/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/RecoveryA/GlobalSectionsToCech.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Opens
public import Preliminaries.CohomologyOfSheaves.Cech.TotalComplexRefinement
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
import Preliminaries.Tags.StacksAttribute

/-!
# Global sections and the total Čech complex

Let `X` be a topological space and `U : ι → Opens X` a family of opens. A global section of an
abelian presheaf restricts to a Čech cochain of degree zero, and this is a cocycle. This file proves
the lemmas for the resulting map from the complex of global sections to the total Čech complex.

## Main definitions

* `DCAG.Cech.globalSectionsCechRestriction`: the restriction of a global section to the Čech
  cochains.

## Main results

* `DCAG.Cech.ιTotalZero_comm`, `DCAG.Cech.ιTotalZero_naturality`: a map to the row of degree zero of
  a double complex is compatible with the total differential and with maps of double complexes.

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

/-- The restriction of a global section to the intersections of `n + 1` members of the family. -/
noncomputable def globalSectionsCechRestriction
    (P : (TopologicalSpace.Opens X)ᵒᵖ ⥤ AddCommGrpCat.{v}) (n : ℕ) :
    P.obj (op ⊤) ⟶ ((CategoryTheory.cechComplexFunctor U).obj P).X n :=
  Pi.lift (fun _ ↦ P.map (homOfLE le_top).op)

/-- The restriction of a global section is compatible with morphisms of formal coproducts. -/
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

/-- The restriction of a global section to the Čech cochains of degree zero is a cocycle. -/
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

/-- A map `r` of a complex `L` to the row of degree zero of a double complex `M` with `r ≫ d = 0`
commutes with the differential of the total complex. -/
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

/-- A commutative square of maps to the rows of degree zero of two double complexes gives a
commutative square of maps to the total complexes. -/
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
