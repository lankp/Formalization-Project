/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/HullExtensionUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Reflexive.HullExtension

/-!
# Uniqueness of the extension of a generic map to the reflexive hull

Let `X` be an integral scheme with generic point `η`.  A section of a torsion-free
quasi-coherent `𝒪_X`-module is determined by its germ at `η`, and a module has no nonzero
sections over an open set avoiding `η`.  Consequently a morphism of `𝒪_X`-modules whose target
is torsion free is determined by the map it induces on the stalks at `η`.

On an integral locally Noetherian normal scheme the reflexive hull `ℱ^∨∨` of a coherent module
is reflexive, hence torsion free, so the extension of a linear map of generic stalks provided by
[Stacks, Tag 0AY7] is unique.

## Main results

* `AlgebraicGeometry.subsingleton_sections_of_notMem_genericPoint`: an open set missing the
  generic point carries no nonzero sections.
* `AlgebraicGeometry.injective_generic_germ_of_isTorsionFree`: a section of a torsion-free
  quasi-coherent module is determined by its germ at the generic point.

## References

* [Stacks Project, Tag 0AY7](https://stacks.math.columbia.edu/tag/0AY7)
* [Stacks Project, Tag 0AY2](https://stacks.math.columbia.edu/tag/0AY2)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveEquivalence
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- A section of a torsion-free quasi-coherent module on an integral scheme is determined by
its germ at the generic point. -/
theorem injective_generic_germ_of_isTorsionFree [IsIntegral X]
    (F : X.Modules) [F.IsQuasicoherent] (hF : IsTorsionFree F) {U : X.Opens}
    (hη : genericPoint X ∈ U) :
    Function.Injective (F.presheaf.germ U (genericPoint X) hη) := by
  have : Nonempty U := ⟨⟨genericPoint X, hη⟩⟩
  intro a b hab
  apply sub_eq_zero.mp
  refine hF U _ ((torsion_section_tfae X F U (a - b)).out 3 2 |>.mp ?_)
  simpa only [map_sub, sub_eq_zero] using hab

end AlgebraicGeometry

end
