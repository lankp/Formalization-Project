/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleReducedDimensionOne/Sections.lean and
StacksFrontier/AlgebraicGeometry/AmpleReducedDimensionOne/Assembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one, reduced to the
declarations that this library needs; proofs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.AffineLocus
public import SchemeTheory.Varieties.ClosedCoverGlue.Sections
public import SchemeTheory.Varieties.IrreducibleComponentSubscheme.Basic

/-!
# Gluing ample invertible sheaves on the irreducible components

On a reduced, separated and Noetherian scheme of dimension at most one there is an invertible sheaf,
ample on every irreducible component, with a section whose nonvanishing locus is affine and contains
the intersections of the components.

## Main results

* `DCAG.AmpleReducedDimensionOne.exists_isAffineOpen_nonvanishingOpen_isAmple_components`: the
  invertible sheaf and the section.

## References

* [Stacks, Tag 09NX]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AmpleReducedDimensionOne

/-- Let `L` be an ample invertible sheaf and `E` a finite set of points. A positive power of `L` is
ample and has a section whose nonvanishing locus is affine and contains `E`. -/
theorem exists_power_section_isAmple_of_finite {Y : Scheme.{u}} (L : Y.Modules)
    [DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property L]
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple Y L) {E : Set Y} (hE : E.Finite) :
    ∃ (m : ℕ) (_ : 1 ≤ m)
      (s : (AlgebraicGeometry.Scheme.Modules.tensorPowerModules L (m : ℤ)).sections),
      IsAffineOpen (nonvanishingOpen (X := Y.toRingedSpace)
          (AlgebraicGeometry.Scheme.Modules.tensorPowerModules L (m : ℤ)) s) ∧
        E ⊆ (nonvanishingOpen (X := Y.toRingedSpace)
          (AlgebraicGeometry.Scheme.Modules.tensorPowerModules L (m : ℤ)) s : Set Y) ∧
        AlgebraicGeometry.Scheme.Modules.IsAmple Y
          (AlgebraicGeometry.Scheme.Modules.tensorPowerModules L (m : ℤ)) := by
  obtain ⟨m, hm, s, haff, hEs, -⟩ :=
    exists_sections_finite_subset_nonvanishingOpen_le_of_isAmple L hL hE ⊤ fun _ _ ↦ trivial
  exact ⟨m, hm, s, haff, hEs,
    (AlgebraicGeometry.isAmple_iff_tensorPower_isAmple _ L m hm).mp hL⟩

variable (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]

/-- Every irreducible component of a separated Noetherian scheme of dimension at most one has an
ample invertible sheaf with a section, whose nonvanishing locus is affine and contains the points of
the component that are on other components. -/
theorem exists_componentSections [X.IsSeparated] (hdim : topologicalKrullDim (X : Type u) ≤ 1) :
    ∃ (L : ∀ C : irreducibleComponents (X : Type u), (componentScheme X C).Modules)
      (_ : ∀ C, DCAG.SheafOfModules.IsInvertible
            (componentScheme X C).presheaf (componentScheme X C).ringCatSheaf.2 (L C))
      (s : ∀ C, (L C).sections),
      (∀ C, IsAffineOpen (nonvanishingOpen (X := (componentScheme X C).toRingedSpace)
          (L C) (s C))) ∧
        (∀ C, AlgebraicGeometry.Scheme.Modules.IsAmple (componentScheme X C) (L C)) ∧
        (∀ C, (componentι X C).base ⁻¹' componentOverlap X ⊆
          (nonvanishingOpen (X := (componentScheme X C).toRingedSpace) (L C) (s C) : Set _)) := by
  classical
  choose L₀ hL₀ hample₀ using fun C : irreducibleComponents (X : Type u) ↦
    DCAG.ComponentIntersection.exists_isAmple_subscheme_vanishingIdeal_irreducibleComponent X C.2
      hdim
  have hinst : ∀ C, DCAG.SheafOfModules.IsInvertible
      (componentScheme X C).toRingedSpace.presheaf
      (structureSheafRing (componentScheme X C).toRingedSpace).property (L₀ C) := hL₀
  choose m hm s haff hEs using fun C : irreducibleComponents (X : Type u) ↦
    exists_power_section_isAmple_of_finite (L₀ C) (hample₀ C)
      (finite_preimage_componentOverlap X hdim C)
  exact ⟨fun C ↦ AlgebraicGeometry.Scheme.Modules.tensorPowerModules (L₀ C) ((m C : ℕ) : ℤ),
    fun C ↦ inferInstance, s, haff, fun C ↦ (hEs C).2, fun C ↦ (hEs C).1⟩

/-- A reduced, separated and Noetherian scheme of dimension at most one has an invertible sheaf `M`,
ample on every irreducible component, with a section whose nonvanishing locus is affine and contains
the intersections of the components. -/
theorem exists_isAffineOpen_nonvanishingOpen_isAmple_components
    [AlgebraicGeometry.IsReduced X] [X.IsSeparated] (hdim : topologicalKrullDim X ≤ 1) :
    ∃ (M : X.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
      (t : M.sections),
      IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) M t) ∧
        componentOverlap X ⊆ (nonvanishingOpen (X := X.toRingedSpace) M t : Set X) ∧
        ∀ C : irreducibleComponents X, ∃ (L : (componentScheme X C).Modules)
          (_ : DCAG.SheafOfModules.IsInvertible
            (componentScheme X C).presheaf (componentScheme X C).ringCatSheaf.2 L)
          (_ : (modulePullback (componentι X C).toLRSHom.toShHom).obj M ≅ L),
          AlgebraicGeometry.Scheme.Modules.IsAmple (componentScheme X C) L := by
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  obtain ⟨L, hL, s, haff, hample, hEs⟩ := exists_componentSections X hdim
  obtain ⟨M, hM, t, he⟩ :=
    DCAG.ClosedCoverGlue.exists_invertible_with_sections_of_closed_cover_discrete_intersections
      X (componentScheme X) (componentι X) (exists_componentι_eq X) L s
      fun C D hCD z hz ↦ hEs C (mem_componentOverlap_of_mem_range X hCD z hz)
  have hpre (C : irreducibleComponents X) :
      componentι X C ⁻¹ᵁ nonvanishingOpen (X := X.toRingedSpace) M t
        = nonvanishingOpen (X := (componentScheme X C).toRingedSpace) (L C) (s C) :=
    (he C).elim (preimage_nonvanishingOpen_eq_of_iso (componentι X C) M t (L C) (s C))
  refine ⟨M, hM, t, isAffineOpen_of_isAffineOpen_preimage_components X _ fun C ↦ hpre C ▸ haff C,
    fun x hx ↦ ?_, fun C ↦ ⟨L C, hL C, (he C).choose, hample C⟩⟩
  obtain ⟨C, z, rfl⟩ := exists_componentι_eq X x
  exact (hpre C).ge (hEs C hx)

end DCAG.AmpleReducedDimensionOne
