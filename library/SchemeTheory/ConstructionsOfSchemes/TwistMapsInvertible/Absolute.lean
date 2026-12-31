/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistMapsInvertible/Absolute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Trivialization
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Local

/-!
# The twists on an absolute `Proj` are invertible when the ring is generated in degree one

Let `S` be a nonnegatively graded commutative ring. If the ratio locus `W_d` is all of `Proj S`, in
particular if `S` is generated in degree one over `S₀`, then every twist `𝒪(nd)` on `Proj S` is
invertible.

## Main results

* `DCAG.AlgebraicGeometry.TwistMapsInvertible.exists_mem_restrict_isoUnit_twistingSheaf`: Every
  point of the ratio locus `W_d` has a standard open neighbourhood on which the twist `𝒪(nd)` is
  trivial.
* `exists_mem_restrict_isoUnit_twistingSheaf_of_adjoin`: For a graded ring generated in degree one
  over its part of degree zero, every twist is trivial near every point.
* `DCAG.AlgebraicGeometry.TwistMapsInvertible.isInvertibleModule_twistingSheaf_of_adjoin`: Every
  twist on `Proj S` is invertible if `S` is generated in degree one over `S₀`.

## References

* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus

namespace DCAG.AlgebraicGeometry.TwistMapsInvertible

universe u w

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Every point of the ratio locus `W_d` has a standard open neighbourhood on which the twist
`𝒪(nd)` is trivial. -/
theorem exists_mem_restrict_isoUnit_twistingSheaf {d : ℕ} {n c : ℤ} (hc : (n : ℤ) * d = c)
    {x : AlgebraicGeometry.Proj 𝒜} (hx : x ∈ ProjShared.ratioLocus 𝒜 d) :
    ∃ V : (AlgebraicGeometry.Proj 𝒜).Opens, x ∈ V ∧
      Nonempty (Scheme.Modules.restrict (Y := AlgebraicGeometry.Proj 𝒜)
          (twistingSheaf 𝒜 c) V.ι ≅
        SheafOfModules.unit V.toScheme.ringCatSheaf) := by
  obtain ⟨e, f, g, hf, hg, hfx, hgx⟩ := (ProjShared.mem_ratioLocus_iff 𝒜 d x).mp hx
  exact ⟨ProjectiveSpectrum.basicOpen 𝒜 (f * g),
    fun hmul ↦ (x.isPrime.mem_or_mem hmul).elim hfx hgx,
    ⟨restrictIsoUnitOfOverIsoUnit _ _ (ratioOverIsoUnit 𝒜 hf hg hc)⟩⟩

/-- For a graded ring generated in degree one over its part of degree zero, every twist is trivial
near every point. -/
theorem exists_mem_restrict_isoUnit_twistingSheaf_of_adjoin
    (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤) (n : ℤ)
    (x : AlgebraicGeometry.Proj 𝒜) :
    ∃ V : (AlgebraicGeometry.Proj 𝒜).Opens, x ∈ V ∧
      Nonempty (Scheme.Modules.restrict (Y := AlgebraicGeometry.Proj 𝒜)
          (twistingSheaf 𝒜 n) V.ι ≅
        SheafOfModules.unit V.toScheme.ringCatSheaf) :=
  exists_mem_restrict_isoUnit_twistingSheaf 𝒜 (d := 1) (n := n) (c := n) (by simp)
    ((ProjTwistMono.ratioLocus_eq_top_of_adjoin_coe_degree_one 𝒜 hgen 1).ge
      (TopologicalSpace.Opens.mem_top x))

/-- Every twist on `Proj S` is invertible if `S` is generated in degree one over `S₀`. See also
[EGA, II 2.6.1], [EGA, II 3.2.5]. -/
theorem isInvertibleModule_twistingSheaf_of_adjoin
    (hgen : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤) (n : ℤ) :
    DCAG.Ample.IsInvertibleModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 n) :=
  isInvertibleModule_of_forall_exists_restrict_isoUnit _
    (exists_mem_restrict_isoUnit_twistingSheaf_of_adjoin 𝒜 hgen n)

end DCAG.AlgebraicGeometry.TwistMapsInvertible
