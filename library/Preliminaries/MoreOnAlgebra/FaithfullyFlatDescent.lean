/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/FaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.Unramified.Basic

/-!
# Descent of formal smoothness along a faithfully flat intermediate algebra

Let `R → B → C` be commutative ring maps with `C` faithfully flat over `B`. If `R → C` and
`B → C` are formally smooth, then `R → B` is formally smooth. Proved here is
the part on Kähler differentials.

## Main results

* `injective_mapBaseChange`: `C ⊗[B] Ω[B⁄R] → Ω[C⁄R]` is injective as soon as `H¹(L_{C/B})`
  vanishes, e.g. when `B → C` is formally smooth.
* `formallyUnramified_of_faithfullyFlat`: formal unramifiedness of `R → B`, assuming it for
  `R → C` and with no extra hypotheses.

## References

* [Stacks Project, Tag 02K6](https://stacks.math.columbia.edu/tag/02K6)
* [Stacks Project, Tag 02KM](https://stacks.math.columbia.edu/tag/02KM)
* [Stacks Project, Tag 031I](https://stacks.math.columbia.edu/tag/031I)
* [Stacks Project, Tag 058B](https://stacks.math.columbia.edu/tag/058B)
-/

@[expose] public section

open TensorProduct

universe u v w

namespace DCAG.RingTheory.FormallySmoothDescent

variable (R : Type u) (B : Type v) (C : Type w) [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]

/-- If `H¹(L_{C/B})` vanishes, the Jacobi–Zariski sequence of `R → B → C` starts with an
injection `C ⊗[B] Ω[B⁄R] → Ω[C⁄R]`: the connecting map into `C ⊗[B] Ω[B⁄R]` has subsingleton
source, so the kernel of `KaehlerDifferential.mapBaseChange` is trivial. -/
theorem injective_mapBaseChange [Subsingleton (Algebra.H1Cotangent B C)] :
    Function.Injective (KaehlerDifferential.mapBaseChange R B C) := by
  have hδ : Algebra.H1Cotangent.δ R B C = 0 := by
    ext x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  rw [← LinearMap.ker_eq_bot,
    (Algebra.H1Cotangent.exact_δ_mapBaseChange R B C).linearMap_ker_eq, hδ,
    LinearMap.range_zero]

/-- Descent of formal unramifiedness. If `C` is faithfully flat over `B`, `H¹(L_{C/B})`
vanishes (e.g. `B → C` is formally smooth) and `R → C` is formally unramified, then `R → B` is
formally unramified: `C ⊗[B] Ω[B⁄R]` injects into the trivial module `Ω[C⁄R]`, and faithful
flatness reflects triviality. -/
theorem formallyUnramified_of_faithfullyFlat [Module.FaithfullyFlat B C]
    [Subsingleton (Algebra.H1Cotangent B C)] [Algebra.FormallyUnramified R C] :
    Algebra.FormallyUnramified R B :=
  have : Subsingleton (C ⊗[B] Ω[B⁄R]) := (injective_mapBaseChange R B C).subsingleton
  ⟨Module.FaithfullyFlat.lTensor_reflects_triviality B C Ω[B⁄R]⟩

end DCAG.RingTheory.FormallySmoothDescent
