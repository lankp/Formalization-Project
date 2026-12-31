/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentSummand.lean and
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/Summands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Direct summands of pseudo-coherent objects

Let `A` and `B` be objects of the derived category of modules on a ringed space. If `A ⊞ B` is
`m`-pseudo-coherent, then so are `A` and `B`; the same holds for pseudo-coherence.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_biprod`: `m`-pseudo-coherence.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_of_biprod`: pseudo-coherence.

## References

* [Stacks Project, Tag 08CE](https://stacks.math.columbia.edu/tag/08CE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  {A B : DerivedCategory (OXMod.{u, u} X)}

/-- If the cohomology of `A ⊞ B` vanishes in degree `j`, then so do those of `A` and `B`. -/
private theorem isZero_homology_of_biprod {j : ℤ}
    (h : IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) j).obj (A ⊞ B))) :
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) j).obj A) ∧
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) j).obj B) :=
  ⟨h.of_mono ((DerivedCategory.homologyFunctor _ j).map biprod.inl),
    h.of_mono ((DerivedCategory.homologyFunctor _ j).map biprod.inr)⟩

/-- If `A ⊞ B` is `m`-pseudo-coherent and its cohomology vanishes in degrees above `b`, then `A` and
`B` are `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_biprod_of_isZero_homology_gt (m b : ℤ)
    (hsum : IsPseudoCoherentFrom (A ⊞ B) m)
    (hb : ∀ j : ℤ, b < j →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) j).obj (A ⊞ B))) :
    IsPseudoCoherentFrom A m ∧ IsPseudoCoherentFrom B m := by
  have h (j : ℤ) (hj : max m b + 1 ≤ j) := isZero_homology_of_biprod (hb j (by lia))
  have descend : ∀ (i : ℤ) (_ : i ≤ max m b + 1), m ≤ i →
      IsPseudoCoherentFrom A i ∧ IsPseudoCoherentFrom B i := by
    refine Int.leInductionDown (fun _ ↦
      ⟨isPseudoCoherentFrom_of_isZero_homology_ge _ _ fun j hj ↦ (h j hj).1,
        isPseudoCoherentFrom_of_isZero_homology_ge _ _ fun j hj ↦ (h j hj).2⟩)
      fun i _ ih hmi ↦ ?_
    obtain ⟨hA, hB⟩ := ih (by lia)
    rw [← sub_add_cancel i 1] at hA hB
    exact ⟨isPseudoCoherentFrom_obj₃_of_distinguished (i - 1) (binaryBiproductTriangle B A)
        (binaryBiproductTriangle_distinguished B A) hB
        ((hsum.mono hmi).of_iso (biprod.braiding A B)),
      isPseudoCoherentFrom_obj₃_of_distinguished (i - 1) (binaryBiproductTriangle A B)
        (binaryBiproductTriangle_distinguished A B) hA (hsum.mono hmi)⟩
  exact descend m (by lia) le_rfl

variable [∀ V : Opens X.carrier,
  HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict V.isOpenEmbedding))]

/-- If `A ⊞ B` is `m`-pseudo-coherent, then so are `A` and `B`. -/
@[stacks 08CE "m-pseudo-coherent, both summands", sga "6 I 2.12" "n-pc: sum ⇒ F',F''"]
theorem isPseudoCoherentFrom_of_biprod (m : ℤ) (h : IsPseudoCoherentFrom (A ⊞ B) m) :
    IsPseudoCoherentFrom A m ∧ IsPseudoCoherentFrom B m := by
  have key (x : X.carrier) : ∃ U : Opens X.carrier, x ∈ U ∧
      IsPseudoCoherentFrom ((derivedRestrictModules X U).obj A) m ∧
        IsPseudoCoherentFrom ((derivedRestrictModules X U).obj B) m := by
    obtain ⟨U, hxU, b, hb⟩ := exists_isZero_homology_gt_derivedRestrict (A ⊞ B) m h x
    have := preservesBinaryBiproduct_of_preservesBiproduct (derivedRestrictModules X U) A B
    let e := (derivedRestrictModules X U).mapBiprod A B
    exact ⟨U, hxU, isPseudoCoherentFrom_of_biprod_of_isZero_homology_gt m b
      ((isPseudoCoherentFrom_derivedRestrictModules _ m h U).of_iso e)
      fun j hj ↦ (hb j hj).of_iso ((DerivedCategory.homologyFunctor _ j).mapIso e.symm)⟩
  exact ⟨isPseudoCoherentFrom_of_local_restrict A m fun x ↦ (key x).imp fun _ h ↦ ⟨h.1, h.2.1⟩,
    isPseudoCoherentFrom_of_local_restrict B m fun x ↦ (key x).imp fun _ h ↦ ⟨h.1, h.2.2⟩⟩

/-- If `A ⊞ B` is pseudo-coherent, then so are `A` and `B`. -/
@[stacks 08CE "pseudo-coherent, both summands"]
theorem isPseudoCoherent_of_biprod (A B : DerivedCategory (OXMod.{u, u} X))
    (h : IsPseudoCoherent (A ⊞ B)) : IsPseudoCoherent A ∧ IsPseudoCoherent B := by
  simp only [isPseudoCoherent_iff_forall, ← forall_and] at h ⊢
  exact fun m ↦ isPseudoCoherentFrom_of_biprod m (h m)

end AlgebraicGeometry.RingedSpace

end
