/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingAffineIntersection/Consumers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.FromAmple
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic

/-!
# Affine nonvanishing loci

Let `L` be an invertible module on a scheme. A nonvanishing locus contained in an affine open is
affine, since it is the intersection of the two.

## Main results

* `DCAG.NonvanishingAffineIntersection.isAffineOpen_of_le_affineOpen`: this statement.
* `DCAG.NonvanishingAffineIntersection.isBasisAffineNonvanishing_of_isBasisNonvanishing`: if the
  nonvanishing loci of sections of positive powers of `L` form a basis of the topology, then so do
  the affine ones ([Stacks, Tag 01PX]).
* `DCAG.NonvanishingAffineIntersection.exists_affine_nvOpen_containing_finite_le`: in this case a
  finite set in an affine open `U` lies in an affine nonvanishing locus contained in `U`.

## References

* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01PX](https://stacks.math.columbia.edu/tag/01PX)
* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample DCAG.GradedSections

universe u

namespace DCAG.NonvanishingAffineIntersection

/-! ### Nonvanishing loci in affine opens -/

/-- A nonvanishing locus of a global section of an invertible module that is contained in an affine
open is affine. -/
theorem isAffineOpen_of_le_affineOpen {X : Scheme.{u}} (M : X.Modules) [IsInvertibleModule X M]
    (s : Γ(M, ⊤)) {U : X.Opens} (hU : IsAffineOpen U)
    (hsU : DCAG.NonvanishingOpen.nonvanishingOpen X M s ≤ U) :
    IsAffineOpen (DCAG.NonvanishingOpen.nonvanishingOpen X M s) := by
  rw [← inf_eq_right.mpr hsU]
  exact isAffineOpen_inf_nonvanishingOpen M s hU

/-- Every nonvanishing locus of a section of a positive power of an invertible module that is
contained in an affine open is affine. -/
theorem isAffineOfLeAffine (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L] :
    DCAG.AmpleTheory.IsAffineOfLeAffine X L :=
  fun _ _ s _ hU hsU ↦ isAffineOpen_of_le_affineOpen _ s hU hsU

/-- If the nonvanishing loci of sections of positive powers of `L` form a basis of the topology,
then so do the affine ones ([Stacks, Tag 01PX]). -/
@[stacks 01PX]
theorem isBasisAffineNonvanishing_of_isBasisNonvanishing (X : Scheme.{u}) (L : X.Modules)
    [IsInvertibleModule X L] (h : DCAG.AmpleTheory.IsBasisNonvanishing X L) :
    DCAG.AmpleTheory.IsBasisAffineNonvanishing X L :=
  DCAG.AmpleTheory.isBasisAffineNonvanishing_of_isBasisNonvanishing X L h
    (isAffineOfLeAffine X L)

/-! ### Homogeneous elements of the section ring -/

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- The intersection of an affine open and the nonvanishing locus of a homogeneous element of the
section ring is affine. -/
theorem isAffineOpen_inf_nvOpen {d : ℕ} (a : powSections L d) {U : X.Opens}
    (hU : IsAffineOpen U) :
    IsAffineOpen (U ⊓ DCAG.AmpleFiniteAvoidance.nvOpen L a) :=
  isAffineOpen_inf_nonvanishingOpen _ _ hU

/-- The nonvanishing locus of a homogeneous element of the section ring is affine if it is contained
in an affine open. -/
theorem isAffineOpen_nvOpen_of_le_affineOpen {d : ℕ} (a : powSections L d) {U : X.Opens}
    (hU : IsAffineOpen U) (haU : DCAG.AmpleFiniteAvoidance.nvOpen L a ≤ U) :
    IsAffineOpen (DCAG.AmpleFiniteAvoidance.nvOpen L a) :=
  isAffineOpen_of_le_affineOpen _ _ hU haU

/-! ### Finite sets -/

/-- Let the nonvanishing loci of sections of positive powers of `L` form a basis of the topology. A
finite set `E` in an affine open `U ⊆ W` lies in an affine `X_a ⊆ W` for some `a` of positive degree
in the section ring. -/
theorem exists_affine_nvOpen_containing_finite_le
    (hb : DCAG.AmpleTheory.IsBasisNonvanishing X L) {E : Set X} (hE : E.Finite)
    {U W : X.Opens} (hU : IsAffineOpen U) (hEU : E ⊆ (U : Set X)) (hUW : U ≤ W) :
    ∃ (d : ℕ) (a : powSections L d), 1 ≤ d ∧ E ⊆ (DCAG.AmpleFiniteAvoidance.nvOpen L a : Set X) ∧
      DCAG.AmpleFiniteAvoidance.nvOpen L a ≤ W ∧
      IsAffineOpen (DCAG.AmpleFiniteAvoidance.nvOpen L a) := by
  obtain ⟨d, a, hd, hEa, haU⟩ :=
    DCAG.AmpleFiniteAvoidance.exists_nvOpen_containing_finite_le L hb hE U hEU
  exact ⟨d, a, hd, hEa, haU.trans hUW, isAffineOpen_nvOpen_of_le_affineOpen L a hU haU⟩

end DCAG.NonvanishingAffineIntersection
