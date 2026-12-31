/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/TotalComplexQuasiIsoShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.TotalComplexShift
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso

/-!
# Quasi-isomorphisms of double complexes in a quarter plane

## Main results

* `DCAG.TotalComplexQuasiIso.quasiIso_total_map_of_lowerBound`: a morphism of double complexes that
  is a quasi-isomorphism on each column induces a quasi-isomorphism of the total complexes, if both
  double complexes are zero in the degrees `(p, q)` with `p < a` or `q < b`.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex ComplexShape

namespace DCAG.TotalComplexQuasiIso

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Let `f` be a morphism of double complexes that are zero in the degrees `(p, q)` with `p < a` or
`q < b`. If `f` is a quasi-isomorphism on each column, then it induces a quasi-isomorphism of the
total complexes. -/
lemma quasiIso_total_map_of_lowerBound
    {Z Z' : HomologicalComplex₂ A (up ℤ) (up ℤ)} (f : Z ⟶ Z') (a b : ℤ)
    (hq : ∀ p q, q < b → IsZero ((Z.X p).X q)) (hp : ∀ p, p < a → IsZero (Z.X p))
    (hq' : ∀ p q, q < b → IsZero ((Z'.X p).X q)) (hp' : ∀ p, p < a → IsZero (Z'.X p))
    [Z.HasTotal (up ℤ)] [Z'.HasTotal (up ℤ)]
    (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (HomologicalComplex₂.total.map f (up ℤ)) := by
  have hshift : QuasiIso (HomologicalComplex₂.total.map
      ((HomologicalComplex₂.shiftFunctor₂ A b).map f) (up ℤ)) := by
    refine quasiIso_total_map _ a (fun p q hq0 ↦ ?_) (fun p hpa ↦ ?_)
      (fun p q hq0 ↦ ?_) (fun p hpa ↦ ?_) (fun p ↦ ?_)
    · exact (hq p (q + b) (by lia)).of_iso (Z.shiftFunctor₂XXIso p q b (q + b) rfl)
    · exact Functor.map_isZero (shiftFunctor (CochainComplex A ℤ) b) (hp p hpa)
    · exact (hq' p (q + b) (by lia)).of_iso (Z'.shiftFunctor₂XXIso p q b (q + b) rfl)
    · exact Functor.map_isZero (shiftFunctor (CochainComplex A ℤ) b) (hp' p hpa)
    · exact (CochainComplex.quasiIso_shift_iff (f.f p) b).2 (hf p)
  rw [← CochainComplex.quasiIso_shift_iff _ b]
  have heq : (shiftFunctor (CochainComplex A ℤ) b).map
        (HomologicalComplex₂.total.map f (up ℤ)) =
      (Z.totalShift₂Iso b).inv ≫ HomologicalComplex₂.total.map
        ((HomologicalComplex₂.shiftFunctor₂ A b).map f) (up ℤ) ≫ (Z'.totalShift₂Iso b).hom := by
    rw [HomologicalComplex₂.totalShift₂Iso_hom_naturality f b, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  rw [heq]
  infer_instance

end DCAG.TotalComplexQuasiIso

end
