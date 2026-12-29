/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FinitePresentationDegreeMinusOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.CohomologyOfSheaves.ImmersionIndependence
public import Preliminaries.CohomologyOfSheaves.FiniteTypeDegreeZero
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finitely presented modules are exactly the `(-1)`-pseudo-coherent ones

Let `X` be a ringed space and let `ℱ` be a sheaf of `𝒪_X`-modules. Stacks 09V9(2) says that `ℱ`,
viewed as an object of the derived category of `𝒪_X`-modules through the degree-zero single
functor, is `(-1)`-pseudo-coherent if and only if `ℱ` is an `𝒪_X`-module of finite presentation.

## Main results

* `SheafOfModules.IsFinitePresentation.of_iso`: finite presentation is invariant under
  isomorphism.

In the namespace `AlgebraicGeometry.RingedSpace`:

## References

* [The Stacks Project, Lemma 36.60.11 (09V9)](https://stacks.math.columbia.edu/tag/09V9)
* [The Stacks Project, Lemma 20.47.4 (08DN)](https://stacks.math.columbia.edu/tag/08DN)
* [The Stacks Project, Definition 20.46.4 (08CB)](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect AlgebraicGeometry

namespace SheafOfModules

universe u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ Y, HasSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules isomorphic to one of finite presentation is of finite presentation. -/
public theorem IsFinitePresentation.of_iso {M N : SheafOfModules.{u} R}
    (h : M.IsFinitePresentation) (e : M ≅ N) : N.IsFinitePresentation := by
  obtain ⟨σ, hσ⟩ := h.exists_quasicoherentData
  exact ⟨σ.ofIsIso e.hom, inferInstance⟩

end SheafOfModules

end
