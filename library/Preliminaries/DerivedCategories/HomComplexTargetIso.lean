/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomComplexTargetIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Hom complexes and isomorphisms of the target

## Main definitions

* `CochainComplex.HomComplex.targetIso`: an isomorphism `M ≅ M'` induces an isomorphism
  `Hom(K, M) ≅ Hom(K, M')` of the Hom complexes.
* `CochainComplex.HomComplex.cochainTargetEquiv`: the isomorphism on cochains of degree `n`.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace CochainComplex.HomComplex

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] (K : CochainComplex V ℤ)
  {M M' : CochainComplex V ℤ}

/-- The isomorphism of the groups of cochains of degree `n` from `K` to `M` and to `M'` that
`e : M ≅ M'` induces. -/
def cochainTargetEquiv (e : M ≅ M') (n : ℤ) : Cochain K M n ≃+ Cochain K M' n where
  toFun z := z.comp (Cochain.ofHom e.hom) (add_zero n)
  invFun z := z.comp (Cochain.ofHom e.inv) (add_zero n)
  left_inv z := by
    ext
    simp [← HomologicalComplex.comp_f]
  right_inv z := by
    ext
    simp [← HomologicalComplex.comp_f]
  map_add' z z' := by
    ext
    simp

/-- The isomorphism `Hom(K, M) ≅ Hom(K, M')` of Hom complexes that `e : M ≅ M'` induces. -/
def targetIso (e : M ≅ M') : K.HomComplex M ≅ K.HomComplex M' :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (cochainTargetEquiv K e n).toAddCommGrpIso)
    fun _ m _ ↦ by
      ext z
      exact δ_comp_ofHom z e.hom m

/-- In degree `n` the map `targetIso` is the composition with `e.hom`. -/
theorem targetIso_hom_apply (e : M ≅ M') (n : ℤ) (z : Cochain K M n) :
    AddCommGrpCat.Hom.hom ((targetIso K e).hom.f n) z =
      z.comp (Cochain.ofHom e.hom) (add_zero n) :=
  rfl

/-- On components the map `targetIso` is the composition with the components of `e.hom`. -/
theorem targetIso_hom_apply_v (e : M ≅ M') (n : ℤ) (z : Cochain K M n)
    (p q : ℤ) (hpq : p + n = q) :
    (AddCommGrpCat.Hom.hom ((targetIso K e).hom.f n) z).v p q hpq =
      z.v p q hpq ≫ e.hom.f q := by
  rw [targetIso_hom_apply]
  simp

end CochainComplex.HomComplex

end
