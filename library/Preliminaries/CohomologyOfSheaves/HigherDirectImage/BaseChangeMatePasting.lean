/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/BaseChangeMatePasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap

/-!
# The base change mate as an adjoint mate

`DCAG.Cohomology.BaseChange.mate` is the base change map `F ⋙ G ⟶ G' ⋙ F'` of a commutative square
whose horizontal arrows are left adjoints. It is a mate in the sense of `CategoryTheory.mateEquiv`:
across the horizontal adjunctions, of the comparison of the composite right adjoints; and, when `F`
and `F'` have left adjoints, across the vertical adjunctions, of the comparison of the composite
left adjoints.

## Main results

* `DCAG.Cohomology.BaseChange.mate_eq_mateEquiv_symm`: the mate across the horizontal adjunctions.
* `DCAG.Cohomology.BaseChange.mate_eq_mateEquiv_vertical`: the mate across the vertical adjunctions.
* `DCAG.Cohomology.BaseChange.homEquiv_symm_mate_app`: the adjoint of the base change map.

## References

* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.Cohomology.BaseChange

section Mate

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {G : B ⥤ D} {P : D ⥤ B} (adjg : G ⊣ P)
  {G' : A ⥤ C} {P' : C ⥤ A} (adjg' : G' ⊣ P')
  (F : A ⥤ B) (F' : C ⥤ D) (e : P' ⋙ F ≅ F' ⋙ P)

/-- The base change mate is the mate of the comparison of the composite right adjoints, in the
inverse direction of `CategoryTheory.mateEquiv`. -/
theorem mate_eq_mateEquiv_symm :
    mate adjg adjg' F F' e =
      (mateEquiv adjg' adjg).symm (TwoSquare.mk P' F' F P e.hom) := by
  ext M
  simp [mate, mateEquiv]

variable {F F'} {Lf : B ⥤ A} (adjf : Lf ⊣ F) {Lf' : D ⥤ C} (adjf' : Lf' ⊣ F')

/-- If the vertical functors have left adjoints, the base change mate is the mate across the
vertical adjunctions of the comparison `α` of the composite left adjoints whose conjugate is `e`. -/
theorem mate_eq_mateEquiv_vertical (α : TwoSquare G Lf Lf' G')
    (hα : conjugateEquiv (adjf.comp adjg') (adjg.comp adjf') α = e.hom) :
    mate adjg adjg' F F' e = mateEquiv adjf adjf' α := by
  rw [mate_eq_mateEquiv_symm]
  have h : mateEquiv adjg' adjg (mateEquiv adjf adjf' α) = TwoSquare.mk P' F' F P e.hom := by
    rw [← hα]
    exact iterated_mateEquiv_conjugateEquiv adjf adjf' adjg adjg' α
  rw [← h, Equiv.symm_apply_apply]

/-- Under the adjunction of the right vertical functor, the base change map at `K` corresponds to
the comparison of the composite left adjoints followed by `G'` applied to the counit of the left
vertical adjunction. -/
theorem homEquiv_symm_mate_app (α : TwoSquare G Lf Lf' G')
    (hα : conjugateEquiv (adjf.comp adjg') (adjg.comp adjf') α = e.hom) (K : A) :
    (adjf'.homEquiv _ _).symm ((mate adjg adjg' F F' e).app K) =
      α.app (F.obj K) ≫ G'.map (adjf.counit.app K) := by
  rw [mate_eq_mateEquiv_vertical adjg adjg' e adjf adjf' α hα, Adjunction.homEquiv_counit]
  exact mateEquiv_counit adjf adjf' α K

end Mate

end DCAG.Cohomology.BaseChange

end
