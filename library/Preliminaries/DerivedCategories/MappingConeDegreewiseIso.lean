/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/MappingConeDegreewiseIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The degrees in which a mapping cone is one of its two summands

Let `φ : F ⟶ G` be a morphism of cochain complexes. In degree `p` the mapping cone of `φ` is
`F^{p+1} ⊕ G^p`.

## Main results

* `CochainComplex.mappingCone.isIso_inr_f`: if `F^{p+1} = 0`, then `G ⟶ cone(φ)` is an isomorphism
  in degree `p`.
* `CochainComplex.mappingCone.isIso_inl_v`: if `G^{p-1} = 0`, then `F^p ⟶ cone(φ)^{p-1}` is an
  isomorphism.

## References

* [SGA 4, Exposé XVII, 1.1.1]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace CochainComplex.mappingCone

variable {C : Type u} [Category.{v} C] [Preadditive C] {F G : CochainComplex C ℤ} (φ : F ⟶ G)
  [HasHomotopyCofiber φ]

/-- If `F^{p+1} = 0`, then `G ⟶ cone(φ)` is an isomorphism in degree `p`. -/
@[sga "4 XVII 1.1.1" "Clause"]
theorem isIso_inr_f (p : ℤ) (hp : IsZero (F.X (p + 1))) : IsIso ((inr φ).f p) := by
  refine ⟨(snd φ).v p p (add_zero p), inr_f_snd_v φ p, ext_to φ p (p + 1) rfl ?_ ?_⟩
  · rw [Category.assoc, inr_f_fst_v φ p (p + 1) rfl, comp_zero, Category.id_comp]
    exact (hp.eq_of_tgt _ _).symm
  · rw [Category.assoc, inr_f_snd_v φ p, Category.comp_id, Category.id_comp]

/-- If `G^q = 0` for `q = p - 1`, then the inclusion `F^p ⟶ cone(φ)^q` is an isomorphism. -/
theorem isIso_inl_v (p q : ℤ) (hpq : p + (-1) = q) (hq : IsZero (G.X q)) :
    IsIso ((inl φ).v p q hpq) := by
  have hqp : q + 1 = p := by lia
  refine ⟨(fst φ).1.v q p hqp, inl_v_fst_v φ p q hqp, ext_to φ q p hqp ?_ ?_⟩
  · rw [Category.assoc, inl_v_fst_v φ p q hqp, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, inl_v_snd_v φ p q hpq, comp_zero, Category.id_comp]
    exact (hq.eq_of_tgt _ _).symm

end CochainComplex.mappingCone

end
