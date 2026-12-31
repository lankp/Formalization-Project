/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjDegreeOpenSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Veronese
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic

/-!
# The twists by multiples of `d` are invertible on `U_d`

Let `S = ⨁_{k ≥ 0} 𝒮 k` be a graded ring and `U_d = ⋃_{f ∈ 𝒮 d} D₊(f) ⊆ Proj 𝒮`. The twists `𝒪(nd)`
are invertible on `U_d`, and the multiplication maps between them are isomorphisms there.

## Main results

* `DCAG.AlgebraicGeometry.ProjDegreeOpenSections.degreeOpen_le_ratioLocus`: `U_d` lies in the open
  `W_d`, the union of the `D₊(fg)` with `deg f = deg g + d`.
* `DCAG.AlgebraicGeometry.ProjDegreeOpenSections.isGoodOpen_degreeOpen`: every twist `𝒪(nd)` is
  invertible on `U_d`, and the multiplication maps are isomorphisms on `U_d`.

## References

* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open scoped DirectSum

namespace DCAG.AlgebraicGeometry.ProjDegreeOpenSections

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-! ### The degree `d` open is a good open -/

/-- `U_d` lies in the ratio locus `W_d`. -/
theorem degreeOpen_le_ratioLocus (d : ℕ) :
    Proj.degreeOpen 𝒮 d ≤ ProjShared.ratioLocus 𝒮 d :=
  iSup_le fun f ↦ ProjShared.basicOpen_le_ratioLocus 𝒮 dvd_rfl f.2

/-- Every twist `𝒪(dn)` is invertible on `U_d`, and every multiplication map between these twists is
an isomorphism on `U_d`. -/
theorem isGoodOpen_degreeOpen (d : ℕ) : IsGoodOpen 𝒮 d (Proj.degreeOpen 𝒮 d) :=
  GoodOpenClose.isGoodOpen_of_le_ratioLocus 𝒮 d (degreeOpen_le_ratioLocus 𝒮 d)

end DCAG.AlgebraicGeometry.ProjDegreeOpenSections
