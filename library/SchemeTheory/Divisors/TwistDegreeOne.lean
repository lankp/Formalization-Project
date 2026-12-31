/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/TwistDegreeOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.CommutativeAlgebra.Blowup.ReesGrading
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Twisting sheaves of a ring generated in degree one

Let `𝒮` be a graded ring generated in degree one over its part of degree zero.

## Main results

* `DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top`,
  `DCAG.AlgebraicGeometry.ProjDegreeOne.coversTop_basicOpen_degreeOne`: the standard opens of the
  elements of degree one cover `Proj 𝒮`.
* `DCAG.AlgebraicGeometry.ProjDegreeOne.isAffineOpen_basicOpen_degreeOne`: they are affine.
* `DCAG.AlgebraicGeometry.ProjDegreeOne.isInvertible_twistingSheaf`: the sheaves `𝒪(n)` are
  invertible.
* `DCAG.Blowup.iSup_basicOpen_reesGrading_one_eq_top`, `DCAG.Blowup.isInvertible_blowUpTwist`: the
  same for the blowup of an ideal in an affine scheme.

## References

* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 02NS](https://stacks.math.columbia.edu/tag/02NS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTrivialization (projRingSheaf
  twistingSheafOverBasicOpenIsoUnit)

universe u w

namespace DCAG.Algebra

/-- Generation as an algebra passes up a scalar tower: if `s` generates `A` over `R` and the
structure map `R → A` factors through `B`, then `s` generates `A` over `B` as well. -/
theorem adjoin_eq_top_of_isScalarTower {R B A : Type*} [CommRing R] [CommRing B]
    [CommRing A] [Algebra R B] [Algebra B A] [Algebra R A] [IsScalarTower R B A] (s : Set A)
    (h : Algebra.adjoin R s = ⊤) : Algebra.adjoin B s = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have key : ∀ y ∈ Algebra.adjoin R s, y ∈ Algebra.adjoin B s := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin hy
    | algebraMap r =>
        rw [IsScalarTower.algebraMap_apply R B A r]
        exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  exact key x (h.ge Algebra.mem_top)

end DCAG.Algebra

namespace DCAG.AlgebraicGeometry.ProjDegreeOne

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- A homogeneous element of degree one has affine standard open. -/
theorem isAffineOpen_basicOpen_degreeOne (f : S) (hf : f ∈ 𝒮 1) :
    IsAffineOpen (Proj.basicOpen 𝒮 f) :=
  Proj.isAffineOpen_basicOpen 𝒮 f hf one_pos

/-- The standard opens of the degree-one elements cover `Proj 𝒮` when `𝒮` is generated in degree one
over its degree-zero part. -/
theorem iSup_basicOpen_degreeOne_eq_top
    (h : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) :
    ⨆ f : 𝒮 1, Proj.basicOpen 𝒮 (f : S) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' 𝒮 (fun f : 𝒮 1 ↦ (f : S)) (fun f ↦ ⟨1, f.2⟩) ?_
  convert h using 2
  ext x
  simp

/-- The covering of the terminal object of the site of opens of `Proj 𝒮` by the standard opens
of the degree-one elements. -/
theorem coversTop_basicOpen_degreeOne
    (h : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) :
    (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒮)).CoversTop
      (fun f : 𝒮 1 ↦ ProjectiveSpectrum.basicOpen 𝒮 (f : S)) :=
  (Opens.coversTop_iff _ _).mpr
    (TopologicalSpace.IsOpenCover.mk (iSup_basicOpen_degreeOne_eq_top 𝒮 h))

/-- The trivialization of `𝒪(n)` on the standard open of a degree-one element: the
trivialization `twistingSheafOverBasicOpenIsoUnit` at `d = 1`, with the exponent `n * (1 : ℕ)`
rewritten to `n`. -/
@[ega "II 3.2.5" "special case"]
def twistingSheafOverBasicOpenDegreeOneIsoUnit (f : S) (hf : f ∈ 𝒮 1) (n : ℤ) :
    (twistingSheaf 𝒮 n).over (ProjectiveSpectrum.basicOpen 𝒮 f) ≅
      SheafOfModules.unit ((projRingSheaf 𝒮).over (ProjectiveSpectrum.basicOpen 𝒮 f)) :=
  (show n * ((1 : ℕ) : ℤ) = n by simp) ▸ twistingSheafOverBasicOpenIsoUnit 𝒮 hf n

/-- Every twisting sheaf on `Proj 𝒮` is invertible when `𝒮` is generated in degree one over its
degree-zero part. -/
theorem isInvertible_twistingSheaf
    (h : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible
      (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj (projRingSheaf 𝒮).property
      (twistingSheaf 𝒮 n) :=
  DCAG.SheafOfModules.isInvertible_of_coversTop_iso_unit _ _ _
    (coversTop_basicOpen_degreeOne 𝒮 h)
    (fun f ↦ twistingSheafOverBasicOpenDegreeOneIsoUnit 𝒮 (f : S) f.2 n)

end DCAG.AlgebraicGeometry.ProjDegreeOne

namespace DCAG.Blowup

open DCAG.AlgebraicGeometry.ProjDegreeOne

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The standard opens of the degree-one elements of the Rees algebra cover the affine blowup
`DCAG.Blowup.blowUpSpec I`. -/
theorem iSup_basicOpen_reesGrading_one_eq_top :
    ⨆ f : reesGrading I 1, Proj.basicOpen (reesGrading I) (f : reesAlgebra I) = ⊤ :=
  iSup_basicOpen_degreeOne_eq_top _ (adjoin_reesGradingZero_reesGrading_one_eq_top I)

/-- Every twist on the affine blowup is invertible: every twisting sheaf `𝒪(n)` on
`DCAG.Blowup.blowUpSpec I` is invertible. -/
theorem isInvertible_blowUpTwist (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible
      (ProjectiveSpectrum.Proj.structureSheaf (reesGrading I)).obj
      (projRingSheaf (reesGrading I)).property (twistingSheaf (reesGrading I) n) :=
  isInvertible_twistingSheaf _ (adjoin_reesGradingZero_reesGrading_one_eq_top I) n

end DCAG.Blowup

end
