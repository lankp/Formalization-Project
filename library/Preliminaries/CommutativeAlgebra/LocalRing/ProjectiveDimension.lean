/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalRing/ProjectiveDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Projective

public import Preliminaries.CommutativeAlgebra.Module.Kaplansky
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.FiniteResolution
import Preliminaries.Tags.EgaSgaAttribute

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

/-- Over a commutative local ring `R`, the projective objects of `ModuleCat R` are exactly the
free modules: an equality of classes of objects, by `Module.Projective.of_free` one way and by
Kaplansky's theorem `Module.free_of_projective_of_isLocalRing` (Stacks 0593) the other. -/
@[sga "3 VIA 2.1.3" "more general"]
private lemma isProjective_eq_free (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R] :
    isProjective (ModuleCat.{v} R) = fun N : ModuleCat.{v} R => Module.Free R N := by
  ext N
  constructor
  · intro _
    exact Module.free_of_projective_of_isLocalRing
  · intro _
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis R N)

@[expose] public section

end

end DCAG.LocalRing.ProjectiveIsFree

@[expose] public section

end

namespace DCAG.LocalRing.FiniteFreeResolution

open CategoryTheory Limits

/-- Over a commutative local ring `R`, the projective objects of `ModuleCat R` are exactly the free
modules — `Module.Projective.of_free` one way and Kaplansky's theorem
`Module.free_of_projective_of_isLocalRing` (Stacks 0593) the other — so for any class of objects
`P`, the projective objects satisfying `P` are exactly the free ones satisfying `P`. -/
@[ega "0 17.2.2" "more general", sga "3 VIA 2.1.3" "more general"]
private lemma projective_and_eq_free_and (R : Type u) [CommRing R] [IsLocalRing R] [Small.{v} R]
    (P : ObjectProperty (ModuleCat.{v} R)) :
    (fun N : ModuleCat.{v} R => Projective N ∧ P N)
      = fun N : ModuleCat.{v} R => Module.Free R N ∧ P N := by
  ext N
  rw [← congr_fun (DCAG.LocalRing.ProjectiveIsFree.isProjective_eq_free R) N]

@[expose] public section

open CategoryTheory Limits in
/-- **Stacks 0CXF.** Let `R` be a local Noetherian ring, let `M` be a finite `R`-module and let
`d : ℕ`. Then `M` has projective dimension at most `d` — equivalently, by Stacks 0CXC, 0CXD and
0CXE, `M` has a resolution of length `d` by projectives, by frees, or by finite projectives — if
and only if `M` has a resolution `0 → F_d → ⋯ → F₀ → M → 0` by *finite free* modules, that is, a
left resolution `F` of `M` by free modules that are finite over `R`, with `F.complex.X i = 0` for
`i > d`. -/
@[stacks 0CXF "Condition (7) is added to Lemmas 0CXC, 0CXD and 0CXE by stating its equivalence
with item 1 of 0CXC's `TFAE`. A resolution `0 → F_d → ⋯ → F₀ → M → 0` by finite frees is an
`ObjectProperty.LeftResolution` for the class of finite free modules (00LQ), the notion 00O7 uses,
vanishing in degrees `> d`.", ega "0 17.2.2",
  ega "0 17.2.1" "partial"]
public theorem _root_.ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_free_finite
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
    (M : ModuleCat.{v} R) [Module.Finite R M] (d : ℕ) :
    HasProjectiveDimensionLE M d ↔
      ∃ F : ObjectProperty.LeftResolution
          (fun N : ModuleCat.{v} R => Module.Free R N ∧ Module.Finite R N) M,
        ∀ i, d < i → IsZero (F.complex.X i) := by
  rw [← projective_and_eq_free_and R _]
  exact ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite M d

end

end DCAG.LocalRing.FiniteFreeResolution

@[expose] public section

end
