/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistFlatness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The twisting sheaf on `Proj 𝒜` is invertible on the nose, and the twist is exact

This file proves that the twisting sheaf `𝒪(dn)` on `Proj 𝒜` is invertible when the open `W_d`
of Tag 01MU is all of `Proj 𝒜`, i.e. when `Proj 𝒜` is covered by the standard opens `D₊(fg)`
with `deg f = deg g + d`. That holds for every `d` as soon as `𝒜` is generated in degree one over
`𝒜 0`, and it holds for `d` the common degree of any standard-open cover. The twist functor is
then an equivalence, so it carries short exact sequences of `𝒪_{Proj 𝒜}`-modules to short exact
sequences.

## Main results

* `DCAG.AlgebraicGeometry.TwistFlatness.iSup_ratioOpen`: the standard opens indexed by
  `DCAG.AlgebraicGeometry.GoodOpenClose.RatioIndex 𝒜 d` have union `W_d`.
* `DCAG.AlgebraicGeometry.TwistFlatness.isInvertible_twistingSheaf_of_ratioLocus_eq_top`:
  `𝒪(dn)` is invertible on all of `Proj 𝒜` when `W_d = Proj 𝒜`.
* `DCAG.AlgebraicGeometry.TwistFlatness.isInvertible_twistingSheaf_of_adjoin_degree_one`:
  **every** `𝒪(n)` is invertible when `𝒜` is generated in degree one.

## Implementation notes

The statements are in the `DCAG.SheafOfModules.IsInvertible` spelling that
`DCAG.AlgebraicGeometry.ProjTwistFunctor.twistFunctor` consumes. No tag attribute is attached.

## References

* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 05ND](https://stacks.math.columbia.edu/tag/05ND)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

namespace DCAG.AlgebraicGeometry.TwistFlatness

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### Invertibility of the twisting sheaf on the whole of `Proj 𝒜` -/

/-- The standard opens indexed by `DCAG.AlgebraicGeometry.GoodOpenClose.RatioIndex 𝒜 d` have
the open `W_d` of Tag 01MU for their union. -/
theorem iSup_ratioOpen (d : ℕ) :
    (⨆ i, GoodOpenClose.ratioOpen 𝒜 d i) = ProjShared.ratioLocus 𝒜 d := by
  simp only [GoodOpenClose.ratioOpen, ProjShared.ratioLocus, iSup_sigma, iSup_prod]

/-- **The twisting sheaf `𝒪(dn)` is invertible on all of `Proj 𝒜`** as soon as the open `W_d`
of Tag 01MU is everything, i.e. as soon as `Proj 𝒜` is covered by the standard opens `D₊(fg)`
with `deg f = deg g + d`. -/
@[ega "II 3.2.5" "Second assertion"]
theorem isInvertible_twistingSheaf_of_ratioLocus_eq_top (d : ℕ)
    (h : ProjShared.ratioLocus 𝒜 d = ⊤) (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒜).presheaf
      (AlgebraicGeometry.Proj 𝒜).ringCatSheaf.2 (twistingSheaf 𝒜 ((d : ℤ) * n)) := by
  have hY : (⨆ i, GoodOpenClose.ratioOpen 𝒜 d i) = ⊤ := (iSup_ratioOpen 𝒜 d).trans h
  refine (DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
    (AlgebraicGeometry.Proj 𝒜).presheaf (AlgebraicGeometry.Proj 𝒜).ringCatSheaf.2
    (twistingSheaf 𝒜 ((d : ℤ) * n))).mpr ?_
  exact DCAG.SheafDescent.isInvertible_of_trivialization
    (AlgebraicGeometry.Proj 𝒜).presheaf (AlgebraicGeometry.Proj 𝒜).ringCatSheaf.2
    (twistingSheaf 𝒜 ((d : ℤ) * n))
    ((Opens.coversTop_iff _ (GoodOpenClose.ratioOpen 𝒜 d)).mpr
      (TopologicalSpace.IsOpenCover.mk hY))
    fun i => GoodOpenClose.ratioTriv 𝒜 i.2.1.2 i.2.2.2 (mul_comm (n : ℤ) (d : ℤ))

/-- **Every twisting sheaf on `Proj 𝒜` is invertible when `𝒜` is generated in degree one** over
its degree-zero part. -/
theorem isInvertible_twistingSheaf_of_adjoin_degree_one
    (hgen : Algebra.adjoin (𝒜 0) (Set.range fun f : 𝒜 1 => (f : S)) = ⊤) (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible (AlgebraicGeometry.Proj 𝒜).presheaf
      (AlgebraicGeometry.Proj 𝒜).ringCatSheaf.2 (twistingSheaf 𝒜 n) := by
  simpa using isInvertible_twistingSheaf_of_ratioLocus_eq_top 𝒜 1
    (ProjShared.ratioLocus_eq_top_of_adjoin_degree_one 𝒜 hgen 1) n

end DCAG.AlgebraicGeometry.TwistFlatness

end
