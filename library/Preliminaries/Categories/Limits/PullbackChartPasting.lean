/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Limits/PullbackChartPasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# A chart of a fibre product from a chart of one of its factors
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

/-- If `W` is the fibre product of `k ≫ t` and `s`, and `H` is the fibre product of `t` and `s`,
then `W` is the fibre product of `k` and the first projection of `H`. -/
theorem isPullback_chart_into_pullback {C : Type*} [Category* C]
    {W X T U F H : C} {pX : W ⟶ X} {pU : W ⟶ U} {k : X ⟶ T} {t : T ⟶ F} {s : U ⟶ F}
    {qT : H ⟶ T} {qU : H ⟶ U} (hW : IsPullback pX pU (k ≫ t) s) (hH : IsPullback qT qU t s) :
    IsPullback pX
      (hH.flip.lift pU (pX ≫ k) (by simpa only [Category.assoc] using hW.w.symm)) k qT :=
  (IsPullback.of_right' hW.flip hH.flip).flip

end CategoryTheory.Limits
