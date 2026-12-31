/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf

/-!
# The structure sheaf of `Proj` as a sheaf of rings

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistFunctor.projRingSheaf`: the sheaf of rings `𝒪_{Proj 𝒜}`, over
  which the twists `ℱ(d)` are modules.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

namespace DCAG.AlgebraicGeometry.ProjTwistFunctor

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]

/-- The structure sheaf of `Proj 𝒜` as a sheaf of rings. -/
abbrev projRingSheaf (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    Sheaf (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒜)) RingCat.{u} :=
  (sheafCompose (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒜))
    (forget₂ CommRingCat.{u} RingCat.{u})).obj
    (ProjectiveSpectrum.Proj.structureSheaf 𝒜)

end DCAG.AlgebraicGeometry.ProjTwistFunctor

end
