/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/IdealSheafComapMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Ideal sheaves along a closed immersion

For a closed immersion `f`, the pullback of the pushforward of an ideal sheaf is the ideal sheaf.
For other morphisms only `(I.map f).comap f ≤ I` holds.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isClosedImmersion`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- For a closed immersion `f : X ⟶ Y` and an ideal sheaf `I` on `X`, the pullback along `f` of the
pushforward of `I` is `I`. -/
theorem comap_map_of_isClosedImmersion {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y)
    [IsClosedImmersion f] : (I.map f).comap f = I := by
  have hpb : IsPullback I.subschemeι (𝟙 I.subscheme) f (I.subschemeι ≫ f) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have hker : (pullback.fst f (I.subschemeι ≫ f)).ker = I := by
    rw [← Scheme.Hom.ker_comp_of_isIso hpb.isoPullback.hom, hpb.isoPullback_hom_fst,
      I.ker_subschemeι]
  simpa only [ker_fst_of_isClosedImmersion, map] using hker

end AlgebraicGeometry.Scheme.IdealSheafData
