/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjShiftedSectionScalar.lean and
StacksFrontier/AlgebraicGeometry/Constructions/ProjShiftedSectionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Functions on `Proj 𝒮` from elements of degree zero

The structure morphism `π : Proj 𝒮 ⟶ Spec 𝒮₀` induces a ring map `𝒮₀ ⟶ Γ(Proj 𝒮, 𝒪)`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeZeroPullbackHom`: this ring map.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.pullbackDegreeZero`: its values, as sections of the
  structure sheaf that acts on associated module sheaves.

## References

* [Stacks Project, Tag 01MR](https://stacks.math.columbia.edu/tag/01MR)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u w

namespace DCAG.AlgebraicGeometry.ProjShiftedSections

attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The function `π^♯(a)` on `Proj 𝒮` attached to an element `a` of degree zero, as a section of
`ProjectiveSpectrum.Proj.structureSheaf 𝒮`.  Its value at every point is `a / 1`. -/
def pullbackDegreeZero (a : 𝒮 0) :
    (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj
      (op (⊤ : Opens (ProjectiveSpectrum.top 𝒮))) :=
  (AlgebraicGeometry.Proj.toSpecZero 𝒮).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (𝒮 0))).inv a)

/-- The ring map `𝒮₀ ⟶ Γ(Proj 𝒮, 𝒪)` of the structure morphism `Proj 𝒮 ⟶ Spec 𝒮₀`. -/
def degreeZeroPullbackHom :
    CommRingCat.of (𝒮 0) ⟶ Γ(AlgebraicGeometry.Proj 𝒮, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (𝒮 0))).inv ≫ (AlgebraicGeometry.Proj.toSpecZero 𝒮).appTop

end DCAG.AlgebraicGeometry.ProjShiftedSections
