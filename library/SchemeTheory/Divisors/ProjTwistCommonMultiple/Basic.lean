/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCommonMultiple/Basic.lean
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
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Invertible twists of `Proj`

Let `f k` be homogeneous elements of degrees `d k` whose standard opens cover `Proj 𝒮`, and `m` a
common multiple of the `d k`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistCommonMultiple.twistingSheafOverBasicOpenIsoUnitOfMul`: the
  trivialization of `𝒪(m)` over `D₊(f)` for `f` of a degree that divides `m`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistCommonMultiple.isInvertible_twistingSheaf_of_cover`: `𝒪(m)` is
  invertible.

## References

* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTrivialization (projRingSheaf
  twistingSheafOverBasicOpenIsoUnit)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTwistCommonMultiple

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- A family of standard opens covering `Proj 𝒮` covers the terminal object of the site of opens. -/
theorem coversTop_basicOpen {ι : Type*} (f : ι → S)
    (hcover : ⨆ k, Proj.basicOpen 𝒮 (f k) = ⊤) :
    (Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒮)).CoversTop
      (fun k ↦ ProjectiveSpectrum.basicOpen 𝒮 (f k)) :=
  (Opens.coversTop_iff _ _).mpr (TopologicalSpace.IsOpenCover.mk hcover)

/-- The trivialization of `𝒪(m)` on `D₊(f)` for `f` homogeneous of degree `d` and `m = e d`
([Stacks, Tag 01MS]). -/
def twistingSheafOverBasicOpenIsoUnitOfMul {f : S} {d : ℕ} (hf : f ∈ 𝒮 d) {m : ℤ} (e : ℤ)
    (he : e * (d : ℤ) = m) :
    (twistingSheaf 𝒮 m).over (ProjectiveSpectrum.basicOpen 𝒮 f) ≅
      SheafOfModules.unit ((projRingSheaf 𝒮).over (ProjectiveSpectrum.basicOpen 𝒮 f)) :=
  he ▸ twistingSheafOverBasicOpenIsoUnit 𝒮 hf e

/-- If the standard opens of homogeneous elements `f k` of degrees `d k` cover `Proj 𝒮` and `m` is a
multiple of every `d k`, then `𝒪(m)` is invertible. -/
@[ega "II 3.2.5" "Second assertion"]
theorem isInvertible_twistingSheaf_of_cover {ι : Type*} (f : ι → S) (d : ι → ℕ)
    (hf : ∀ k, f k ∈ 𝒮 (d k)) (hcover : ⨆ k, Proj.basicOpen 𝒮 (f k) = ⊤) {m : ℤ} (e : ι → ℤ)
    (he : ∀ k, e k * (d k : ℤ) = m) :
    DCAG.SheafOfModules.IsInvertible
      (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj (projRingSheaf 𝒮).property
      (twistingSheaf 𝒮 m) :=
  DCAG.SheafOfModules.isInvertible_of_coversTop_iso_unit _ _ _
    (coversTop_basicOpen 𝒮 f hcover)
    (fun k ↦ twistingSheafOverBasicOpenIsoUnitOfMul 𝒮 (hf k) (e k) (he k))

end DCAG.AlgebraicGeometry.ProjTwistCommonMultiple

end
