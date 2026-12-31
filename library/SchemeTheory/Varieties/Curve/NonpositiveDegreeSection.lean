/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/NonpositiveDegreeSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.PullbackSections.Nonvanishing
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.IrreducibleComponentSubscheme.Basic

/-!
# The nonvanishing locus of a global section of an invertible module

A global section whose nonvanishing locus is nonempty is nonzero, and on a reduced scheme every
nonzero section of an invertible module has nonempty nonvanishing locus. An invertible module with a
nowhere vanishing global section is trivial.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `nonvanishingLocus_sectionsOfTop_eq`: the nonvanishing locus of a global section, defined with the
  stalks of the module on the underlying ringed space, is `DCAG.Ample.nonvanishingLocus`.
* `eval_top_ne_zero_of_mem_nonvanishingLocus`: a section with a nonempty nonvanishing locus is
  nonzero.
* `nonempty_nonvanishingLocus_of_ne_zero`: on a reduced scheme the nonvanishing locus of a
  nonzero global section of an invertible module is nonempty.
* `isTrivial_of_nonvanishingLocus_eq_univ`: an invertible module with a nowhere vanishing global
  section is isomorphic to the structure sheaf.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules (nonvanishingLocus nonvanishingOpen sectionsOfTop
  modulePullbackSection)
open DCAG.SheafOfModules.TensorStalkRingedSpace (grpGerm grpStalk ringStalk)

universe u

namespace AlgebraicGeometry

/-! ### Elementary facts about the nonvanishing locus of a global section -/

section Locus

variable {X : Scheme.{u}}

/-- Let `s` be a global section of a module `L` on a scheme. The nonvanishing locus of the family of
restrictions of `s`, defined on the underlying ringed space, is the nonvanishing locus
`DCAG.Ample.nonvanishingLocus L s` of `s`. -/
theorem nonvanishingLocus_sectionsOfTop_eq (L : X.Modules) (s : Γ(L, ⊤)) :
    nonvanishingLocus (X := X.toRingedSpace) L (sectionsOfTop L s)
      = DCAG.Ample.nonvanishingLocus L s := by
  have h : ((DCAG.NonvanishingSpelling.sectionsEquiv X L).symm s).eval (op ⊤) = s :=
    (DCAG.NonvanishingSpelling.sectionsEquiv X L).apply_symm_apply s
  calc nonvanishingLocus (X := X.toRingedSpace) L (sectionsOfTop L s)
      = nonvanishingLocus (X := X.toRingedSpace) L (sectionsOfTop L
          (((DCAG.NonvanishingSpelling.sectionsEquiv X L).symm s).eval (op ⊤))) := by rw [h]
    _ = nonvanishingLocus (X := X.toRingedSpace) L
          ((DCAG.NonvanishingSpelling.sectionsEquiv X L).symm s) :=
        DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_eval _ _
    _ = DCAG.Ample.nonvanishingLocus L s :=
        DCAG.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq X L s

/-- A global section of a module whose nonvanishing locus contains a point is nonzero. -/
theorem eval_top_ne_zero_of_mem_nonvanishingLocus (L : X.Modules) (s : L.sections) {x : X}
    (hx : x ∈ nonvanishingLocus (X := X.toRingedSpace) L s) : s.eval (op ⊤) ≠ 0 := by
  intro h
  refine hx ?_
  rw [show grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) = 0 from by
    rw [h]; exact map_zero _]
  exact Submodule.zero_mem _

/-- On a reduced scheme the nonvanishing locus of a nonzero global section of an invertible module
is nonempty. -/
theorem nonempty_nonvanishingLocus_of_ne_zero [IsReduced X] (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    (nonvanishingLocus (X := X.toRingedSpace) L (sectionsOfTop L s)).Nonempty := by
  rw [nonvanishingLocus_sectionsOfTop_eq, Set.nonempty_iff_ne_empty]
  intro hempty
  obtain ⟨V, hV, htriv⟩ := DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible
    (X := X.toRingedSpace) X.ringCatSheaf.2 L
  have hres : ∀ x : X, L.presheaf.map (homOfLE (le_top (a := V x))).op s = 0 := by
    intro x
    obtain ⟨t⟩ := htriv x
    have hb : X.basicOpen (DCAG.NonvanishingOpen.trivTop t s) = ⊥ := by
      refine TopologicalSpace.Opens.ext
        ((DCAG.NonvanishingOpen.nonvanishingLocus_inter t s).symm.trans ?_)
      rw [hempty]
      exact Set.empty_inter _
    rw [show L.presheaf.map (homOfLE (le_top (a := V x))).op s
        = DCAG.NonvanishingOpen.trivTop t s • DCAG.NonvanishingOpen.basis t from
      DCAG.NonvanishingOpen.eq_triv_smul_basis t _, (basicOpen_eq_bot_iff _).mp hb, zero_smul]
  refine hs (TopCat.Sheaf.eq_of_locally_eq'
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj L) V ⊤ (fun x ↦ homOfLE le_top)
    (by rw [hV]) s 0 fun x ↦ ?_)
  exact (hres x).trans (map_zero _).symm

/-- An invertible module with a nowhere vanishing global section is isomorphic to the structure
sheaf. -/
theorem isTrivial_of_nonvanishingLocus_eq_univ (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : L.sections)
    (hs : nonvanishingLocus (X := X.toRingedSpace) L s = Set.univ) :
    DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatSheaf.2 L := by
  have _ : ∀ x : X.toRingedSpace.carrier, IsLocalRing (ringStalk X.toRingedSpace x) :=
    fun x ↦ X.isLocalRing x
  have hLs : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L := hL
  have hle : ∀ V : X.Opens, V ≤ nonvanishingOpen (X := X.toRingedSpace) L s := by
    intro V x _
    change x ∈ nonvanishingLocus (X := X.toRingedSpace) L s
    rw [hs]
    exact Set.mem_univ x
  have hiso : IsIso (L.unitHomEquiv.symm s) :=
    DCAG.SheafOfModules.isIso_of_isIso_val_app _ fun A ↦ by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen
        (X := X.toRingedSpace) L s A.unop (hle A.unop)
  exact ⟨(@asIso _ _ _ _ (L.unitHomEquiv.symm s) hiso).symm⟩

end Locus

end AlgebraicGeometry
