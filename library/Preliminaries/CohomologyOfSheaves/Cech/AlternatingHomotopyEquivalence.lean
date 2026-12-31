/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Cech/AlternatingHomotopyEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplex
public import Preliminaries.CohomologyOfSheaves.Cech.ChainHomotopy
import Preliminaries.Tags.StacksAttribute

/-!
# The alternating Čech complex is homotopy equivalent to the Čech complex

Fix a linearly ordered index set `I`, a family `U : I → Opens X` of open subsets of a
topological space and an abelian presheaf `F`. Signed sorting of the index tuples is a
projection `π` from the usual Čech cochains onto the alternating ones, and `c` is the
inclusion of the ordered cochains back; the composite `c ∘ π` is an endomorphism of the usual
Čech complex which is the identity on the alternating subcomplex.

That endomorphism is homotopic to the identity.  Nothing is assumed about the family `U`.

## Main definitions

* `DCAG.Cech.cechComparisonProjection`: the endomorphism `c ∘ π` of the usual Čech complex.
* `DCAG.Cech.cechComplexToAlternating`: the same as a map to the alternating Čech complex.

## Main results

* `DCAG.Cech.cechComparisonProjection_homotopic_id`: `c ∘ π` is homotopic to the identity.
* `DCAG.Cech.alternatingCechInclusion_homotopyEquivalence`: the canonical inclusion of the
  alternating Čech complex into the usual one is a homotopy equivalence, with `c ∘ π` as a
  homotopy inverse.

## References

* [Stacks Project, Tag 01FM](https://stacks.math.columbia.edu/tag/01FM)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace DCAG.Cech

open DCAG.Cech.ChainHomotopy

universe u v w

variable {X : TopCat.{u}} {I : Type v} [LinearOrder I]
  (U : I → Opens X) (F : TopCat.Presheaf Ab.{w} X)

/-- The comparison `c` from ordered to usual Čech cochains, composed with the
projection `π` from usual to ordered cochains. -/
noncomputable def cechComparisonProjection :
    cechComplex U F ⟶ cechComplex U F :=
  CochainComplex.ofHom
    (fun p ↦ AddCommGrpCat.ofHom
      ((CechCochains.ofOrd U F p).comp (CechCochains.toOrd U F p)))
    (fun p ↦ by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro s
      simp only [cechComplex_d]
      exact (CechCochains.ofOrd_ordD U F p (CechCochains.toOrd U F p s)).symm)

private noncomputable def cochainHomotopyComponent (i j : ℕ) :
    (cechComplex U F).X i ⟶ (cechComplex U F).X j :=
  if h : j + 1 = i then h ▸ AddCommGrpCat.ofHom (cochainHomotopy U F j) else 0

private theorem cochainHomotopyComponent_succ (j : ℕ) :
    cochainHomotopyComponent U F (j + 1) j =
      AddCommGrpCat.ofHom (cochainHomotopy U F j) := by
  simp only [cochainHomotopyComponent, dite_true]

/-- The endomorphism `c ∘ π` is homotopic to the identity on the usual Čech
complex. -/
@[stacks 01FM "c after projection is homotopic to the identity"]
theorem cechComparisonProjection_homotopic_id :
    Nonempty (Homotopy (cechComparisonProjection U F)
      (𝟙 (cechComplex U F))) := by
  refine ⟨Homotopy.symm
    { hom := cochainHomotopyComponent U F
      zero := fun _ _ h ↦ dite_eq_right h
      comm := ?_ }⟩
  intro i
  rw [Homotopy.dNext_cochainComplex, cochainHomotopyComponent_succ]
  cases i with
  | zero =>
    rw [Homotopy.prevD_zero_cochainComplex, add_zero]
    simp only [cechComplex_d]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    change s = cochainHomotopy U F 0 (CechCochains.cechD U F 0 s) +
      CechCochains.ofOrd U F 0 (CechCochains.toOrd U F 0 s)
    rw [cochainHomotopy_zero, zero_add, comparison_zero]
  | succ p =>
    rw [Homotopy.prevD_succ_cochainComplex, cochainHomotopyComponent_succ]
    simp only [cechComplex_d]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    change s = cochainHomotopy U F (p + 1) (CechCochains.cechD U F (p + 1) s) +
      CechCochains.cechD U F p (cochainHomotopy U F p s) +
        CechCochains.ofOrd U F (p + 1) (CechCochains.toOrd U F (p + 1) s)
    rw [cochainHomotopy_identity, sub_add_cancel]

/-- The projection `c ∘ π` as a map from the Čech complex to the alternating Čech complex. -/
noncomputable def cechComplexToAlternating : cechComplex U F ⟶ alternatingCechComplex U F :=
  CochainComplex.ofHom
    (fun p ↦ AddCommGrpCat.ofHom
      (((CechCochains.ofOrd U F p).comp (CechCochains.toOrd U F p)).codRestrict
        (CechCochains.alternatingSubgroup U F p)
        (fun s ↦ CechCochains.isAlternating_ofOrd U F p (CechCochains.toOrd U F p s))))
    (fun p ↦ by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro s
      apply Subtype.ext
      simp only [alternatingCechComplex_d, cechComplex_d]
      exact (CechCochains.ofOrd_ordD U F p (CechCochains.toOrd U F p s)).symm)

/-- The canonical inclusion of alternating Čech cochains into the usual Čech complex is a
homotopy equivalence: the signed-sorting projection is a homotopy inverse. -/
@[stacks 01FM "the canonical inclusion is a homotopy equivalence"]
theorem alternatingCechInclusion_homotopyEquivalence
    (G : TopCat.Presheaf Ab.{max v w} X) :
    (HomologicalComplex.homotopyEquivalences AddCommGrpCat (ComplexShape.up ℕ))
      (alternatingCechInclusion U G) := by
  let e : HomotopyEquiv (alternatingCechComplex U G) (cechComplex U G) :=
    { hom := alternatingCechInclusion U G
      inv := cechComplexToAlternating U G
      homotopyHomInvId := Homotopy.ofEq (by
        apply HomologicalComplex.Hom.ext
        funext p
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro s
        apply Subtype.ext
        change CechCochains.ofOrd U G p (CechCochains.toOrd U G p s.1) = s.1
        exact CechCochains.ofOrd_toOrd_of_isAlternating U G p s.1 s.2)
      homotopyInvHomId := by
        convert (cechComparisonProjection_homotopic_id U G).some using 1
        apply HomologicalComplex.Hom.ext
        funext p
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro s
        rfl }
  exact e.homotopyEquivalences_hom

end DCAG.Cech
