/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalRing/ProjectiveDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.FiniteResolution
public import Preliminaries.CommutativeAlgebra.Module.Kaplansky
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Free resolutions over a Noetherian local ring

## Main results

* `ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_free_finite`: a finite module over a
  Noetherian local ring has projective dimension `≤ d` if and only if it has a resolution of length
  `d` by finite free modules.

## References

* [Stacks Project, Tag 00LQ](https://stacks.math.columbia.edu/tag/00LQ)
* [Stacks Project, Tag 0593](https://stacks.math.columbia.edu/tag/0593)
* [Stacks Project, Tag 0CXC](https://stacks.math.columbia.edu/tag/0CXC)
* [Stacks Project, Tag 0CXD](https://stacks.math.columbia.edu/tag/0CXD)
* [Stacks Project, Tag 0CXE](https://stacks.math.columbia.edu/tag/0CXE)
* [Stacks Project, Tag 0CXF](https://stacks.math.columbia.edu/tag/0CXF)
-/

@[expose] public section

universe v u

namespace DCAG.LocalRing.ProjectiveIsFree

open CategoryTheory Limits

/-- Over a local ring the projective modules are the free modules. See also [SGA, 3 VIA 2.1.3]. -/
private lemma isProjective_eq_free (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R] :
    isProjective (ModuleCat.{v} R) = fun N : ModuleCat.{v} R ↦ Module.Free R N := by
  ext N
  constructor
  · intro _
    exact Module.free_of_projective_of_isLocalRing
  · intro _
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis R N)

end DCAG.LocalRing.ProjectiveIsFree

namespace DCAG.LocalRing.FiniteFreeResolution

open CategoryTheory Limits

/-- Over a local ring the projective modules with a property `P` are the free modules with `P`. See
also [EGA, 0 17.2.2], [SGA, 3 VIA 2.1.3]. -/
private lemma projective_and_eq_free_and (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R]
    (P : ObjectProperty (ModuleCat.{v} R)) :
    (fun N : ModuleCat.{v} R ↦ Projective N ∧ P N)
      = fun N : ModuleCat.{v} R ↦ Module.Free R N ∧ P N := by
  ext N
  rw [← congr_fun (DCAG.LocalRing.ProjectiveIsFree.isProjective_eq_free R) N]

open CategoryTheory Limits in
/-- A finite module `M` over a Noetherian local ring has projective dimension at most `d` if and
only if it has a resolution `0 → F_d → ⋯ → F₀ → M → 0` by finite free modules. -/
@[stacks 0CXF, ega "0 17.2.2",
  ega "0 17.2.1" "partial"]
theorem _root_.ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_free_finite
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    (M : ModuleCat.{v} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔
      ∃ F : ObjectProperty.LeftResolution
          (fun N : ModuleCat.{v} R ↦ Module.Free R N ∧ Module.Finite R N) M,
        ∀ i, d < i → IsZero (F.complex.X i) := by
  rw [← projective_and_eq_free_and R _]
  exact ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite M d

end DCAG.LocalRing.FiniteFreeResolution
