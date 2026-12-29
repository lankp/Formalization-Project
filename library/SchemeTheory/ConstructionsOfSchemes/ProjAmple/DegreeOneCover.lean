/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjAmple/DegreeOneCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic

/-!
# Twists and ampleness on a `Proj` covered by standard opens of degree-one elements

Let `S = ⨁_{n ≥ 0} 𝒮 n` be a nonnegatively graded ring whose `Proj` is covered by the standard
opens `D₊(g)` of *some* homogeneous elements `g` of degree one. This is strictly weaker than
`S` being generated in degree one over `𝒮 0` — the degree-one elements need not generate — and
it is already enough for the whole package of [Stacks, Tag 01MU] at `d = 1`:

* the locus `W₁` of [Stacks, Tag 01MU] is all of `Proj 𝒮`, because `D₊(g) ⊆ W₁` for `g` of
  degree one;
* hence every twist `𝒪(n)` is invertible and every multiplication map
  `𝒪(n) ⊗ 𝒪(m) → 𝒪(n + m)` is an isomorphism;
* and `𝒪(1)` is ample as soon as `Proj 𝒮` is quasi-compact, which a finite such cover supplies
  because a standard open of a degree-one element is affine.

The hypothesis is the one satisfied by the weighted examples of [Stacks, Tag 01VO] and
[Stacks, Tag 01VP], where `S` is *not* generated in degree one, so that the route through
`Algebra.adjoin (𝒮 0) (𝒮 1) = ⊤` is unavailable.

## Main results

* `DCAG.ProjDegreeOneCover.isAmple_twistingModule_one`: **`𝒪(1)` is ample.**

## Implementation notes

Invertibility is produced by
`DCAG.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_twistingSheaf_of_ratioLocus_eq_top`
at `d = 1`, whose conclusion is stated at `(Proj 𝒮).presheaf` and `(Proj 𝒮).ringCatSheaf.2`
while ampleness is stated at `(Proj 𝒮).toRingedSpace.presheaf` and
`(structureSheafRing (Proj 𝒮).toRingedSpace).property`. The two spellings are not crossed by
`inferInstance`, so the invertibility term is applied by name at the expected type, exactly as
in the implementation notes of `library/SchemeTheory/ConstructionsOfSchemes/ProjAmple/Basic.lean`;
for the
same reason `isAmple_twistingModule_one` names its invertibility argument explicitly rather
than taking it as an instance.

## References

* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
  (isInvertible_twistingSheaf_of_ratioLocus_eq_top twistMultiplicationMap)
open DCAG.AlgebraicGeometry.TwistTensor (isIso_twistMultiplicationMap_of_ratioLocus_eq_top)

universe u

namespace DCAG.ProjDegreeOneCover

variable {S σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- A cover of `Proj 𝒮` by standard opens of degree-one elements, in the pointwise form the
ampleness argument produces, is the supremum condition
`DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover`. -/
public theorem degreeOneCover_of_forall_exists
    (hcov : ∀ x : ProjectiveSpectrum.top 𝒮, ∃ g ∈ 𝒮 1, x ∈ ProjectiveSpectrum.basicOpen 𝒮 g) :
    DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover 𝒮 := by
  refine top_le_iff.mp fun x _ => ?_
  obtain ⟨g, hg, hxg⟩ := hcov x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hxg⟩

/-- **`𝒪(1)` is an ample invertible sheaf on `Proj 𝒮`** when `Proj 𝒮` is quasi-compact and every
point lies in the standard open of some degree-one element. The graded ring need not be
generated in degree one. -/
public theorem isAmple_twistingModule_one (hcpt : CompactSpace (AlgebraicGeometry.Proj 𝒮))
    (hcov : ∀ x : ProjectiveSpectrum.top 𝒮, ∃ g ∈ 𝒮 1, x ∈ ProjectiveSpectrum.basicOpen 𝒮 g) :
    @AlgebraicGeometry.Scheme.Modules.IsAmple (AlgebraicGeometry.Proj 𝒮)
      (DCAG.ProjTwistSection.twistingModule 𝒮 1)
      (DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf 𝒮
        (degreeOneCover_of_forall_exists 𝒮 hcov) 1) :=
  @DCAG.ProjAmple.isAmple_twistingModule_one _ _ _ _ _ 𝒮 _
    (DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf 𝒮
      (degreeOneCover_of_forall_exists 𝒮 hcov) 1) hcpt hcov

end DCAG.ProjDegreeOneCover

end
