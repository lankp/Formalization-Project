/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleFiniteAvoidance/FromAmple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTheory.Basic
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Finite sets in nonvanishing loci

## Main results

* `DCAG.AmpleFiniteAvoidance.exists_nvLocus_containing_finite`: for an ample module `L`, every
  finite set of points lies in the nonvanishing locus of a homogeneous element of the section ring
  of positive degree.
* `DCAG.AmpleFiniteAvoidance.exists_nvOpen_containing_finite_le`: if these loci form a basis of the
  topology, then such a locus can be found in a given open neighbourhood of the finite set.

## References

* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace DirectSum
open DCAG.Ample DCAG.GradedSections DCAG.SectionProduct

universe u

namespace DCAG.AmpleFiniteAvoidance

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

/-- Every global section of `L^{⊗ n}` has the nonvanishing locus of an element of the section ring
of degree `n`. -/
theorem exists_powSections_nvLocus_eq (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    ∃ a : powSections L n, nvLocus L a = nonvanishingLocus (tensorPowModule X L (n : ℤ)) s := by
  have heq : (MonoidalCategory.tensorPow L n : X.Modules) = tensorPowModule X L (n : ℤ) :=
    DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L n
  let e : (MonoidalCategory.tensorPow L n : X.Modules) ≅ tensorPowModule X L (n : ℤ) :=
    eqToIso (C := X.Modules) heq
  obtain ⟨a, ha⟩ := (DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
    (MonoidalCategory.tensorPow L n)).surjective (e.inv.app ⊤ s)
  refine ⟨a, ?_⟩
  rw [nvLocus, show globalSection X (MonoidalCategory.tensorPow L n) a = e.inv.app ⊤ s from
    ha]
  exact nonvanishingLocus_congr e.symm s

/-- On a scheme with an ample invertible module `L`, every finite set of points lies in `X_a` for
some `a` in the section ring of positive degree. -/
theorem exists_nvLocus_containing_finite (hL : IsAmple X L) {E : Set X} (hE : E.Finite) :
    ∃ (d : ℕ) (a : powSections L d), 1 ≤ d ∧ E ⊆ nvLocus L a := by
  obtain ⟨d, a, hd, hEa, -⟩ :=
    exists_homogeneous_forall_mem_nvLocus L hE Set.univ fun x _ ↦ by
      obtain ⟨n, hn, s, -, hxs⟩ :=
        DCAG.AmpleTheory.IsAmple.exists_affine_nonvanishingOpen X L hL x
      obtain ⟨b, hb⟩ := exists_powSections_nvLocus_eq L n s
      exact ⟨n, b, hn, by rw [hb]; exact hxs, Set.subset_univ _⟩
  exact ⟨d, a, hd, hEa⟩

/-- If the nonvanishing loci of global sections of positive powers of `L` form a basis of the
topology, then a finite set in an open `W` lies in some `X_a ⊆ W` with `a` of positive degree. -/
theorem exists_nvOpen_containing_finite_le (hb : DCAG.AmpleTheory.IsBasisNonvanishing X L)
    {E : Set X} (hE : E.Finite) (W : X.Opens) (hEW : E ⊆ (W : Set X)) :
    ∃ (d : ℕ) (a : powSections L d), 1 ≤ d ∧ E ⊆ (nvOpen L a : Set X) ∧ nvOpen L a ≤ W := by
  obtain ⟨d, a, hd, hEa, haW⟩ :=
    exists_homogeneous_forall_mem_nvLocus L hE (W : Set X) fun x hx ↦ by
      obtain ⟨n, hn, s, hxs, hsW⟩ := hb x W (hEW hx)
      obtain ⟨c, hc⟩ := exists_powSections_nvLocus_eq L n s
      refine ⟨n, c, hn, by rw [hc]; exact hxs, ?_⟩
      rw [hc]
      exact fun y hy ↦ hsW hy
  exact ⟨d, a, hd, by rwa [coe_nvOpen], by rw [← SetLike.coe_subset_coe, coe_nvOpen]; exact haW⟩

end DCAG.AmpleFiniteAvoidance
