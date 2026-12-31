/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomologyOfZeroDifferentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The homology of a complex with zero differentials

## Main definitions

* `DCAG.HomologicalComplex.homologyIsoX`: if the two differentials at degree `j` are zero, then
  `H_j(K)` is isomorphic to `K_j`.
* `DCAG.CochainComplex.intHomologyIsoX`: the case of a cochain complex indexed by `ℤ` with zero
  differentials.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.HomologicalComplex

variable {ι : Type*} {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {c : ComplexShape ι}

/-- If the two differentials at degree `j` are zero, then `H_j(K)` is isomorphic to `K_j`. -/
noncomputable def homologyIsoX (K : _root_.HomologicalComplex C c) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) (h₁ : K.d i j = 0) (h₂ : K.d j k = 0)
    [K.HasHomology j] : K.homology j ≅ K.X j :=
  have : (K.sc' i j k).HasHomology := by subst hi hk; assumption
  K.homologyIsoSc' i j k hi hk ≪≫
    (ShortComplex.LeftHomologyData.ofZeros (K.sc' i j k) h₁ h₂).homologyIso

end DCAG.HomologicalComplex

namespace DCAG.CochainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- If all differentials of `K` are zero, then `H^n(K)` is isomorphic to `K^n`. -/
noncomputable def intHomologyIsoX (K : _root_.CochainComplex C ℤ)
    (hd : ∀ n : ℤ, K.d n (n + 1) = 0) (n : ℤ) [K.HasHomology n] :
    K.homology n ≅ K.X n :=
  DCAG.HomologicalComplex.homologyIsoX K (n - 1) n (n + 1) (by simp) (by simp)
    (by
      have h := hd (n - 1)
      rwa [show n - 1 + 1 = n from by lia] at h) (hd n)

end DCAG.CochainComplex

end
