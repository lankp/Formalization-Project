/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/NonpositiveDegreeSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import SchemeTheory.Varieties.IrreducibleComponentSubscheme.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.PullbackSections.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.Curve.SectionDegree
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# Sections of an invertible module of nonpositive degree on a connected curve

Let `k` be a field and `X` a proper scheme over `k` which is reduced, connected and
equidimensional of dimension one, and let `ℒ` be an invertible `𝒪_X`-module whose restriction to
every irreducible component of `X` has degree `≤ 0`. Then either `H⁰(X, ℒ) = 0` or `ℒ ≅ 𝒪_X`.

## Main results

The elided prefix throughout is `AlgebraicGeometry`.

* `nonvanishingLocus_sectionsOfTop_eq`: the two spellings of the nonvanishing locus of a global
  section agree.
* `eval_top_ne_zero_of_mem_nonvanishingLocus`: a section with a nonempty nonvanishing locus is
  nonzero.
* `nonempty_nonvanishingLocus_of_ne_zero`: on a reduced scheme the nonvanishing locus of a
  nonzero global section of an invertible module is nonempty.
* `isTrivial_of_nonvanishingLocus_eq_univ`: an invertible module with a nowhere vanishing global
  section is isomorphic to the structure sheaf.

## References

* [Stacks Project, Tag 0E22](https://stacks.math.columbia.edu/tag/0E22)
* [Stacks Project, Tag 0B40](https://stacks.math.columbia.edu/tag/0B40)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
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

/-- **The two spellings of the nonvanishing locus agree.** The locus computed in the stalk
module of [Stacks, Tag 01CB] for the compatible family of restrictions of a global section `s` is
the locus `DCAG.Ample.nonvanishingLocus` of `s` itself. -/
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

/-- **A global section that fails to vanish somewhere is nonzero.** -/
theorem eval_top_ne_zero_of_mem_nonvanishingLocus (L : X.Modules) (s : L.sections) {x : X}
    (hx : x ∈ nonvanishingLocus (X := X.toRingedSpace) L s) : s.eval (op ⊤) ≠ 0 := by
  intro h
  refine hx ?_
  rw [show grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤)) = 0 from by
    rw [h]; exact map_zero _]
  exact Submodule.zero_mem _

/-- **On a reduced scheme the nonvanishing locus of a nonzero global section of an invertible
module is nonempty.** -/
theorem nonempty_nonvanishingLocus_of_ne_zero [IsReduced X] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    (nonvanishingLocus (X := X.toRingedSpace) L (sectionsOfTop L s)).Nonempty := by
  rw [nonvanishingLocus_sectionsOfTop_eq, Set.nonempty_iff_ne_empty]
  intro hempty
  obtain ⟨V, hV, htriv⟩ := DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible
    (X := X.toRingedSpace) X.ringCatSheaf.2 L
  have hres : ∀ x : X, L.presheaf.map (homOfLE (le_top (a := V x))).op s = 0 := by
    intro x
    obtain ⟨t⟩ := htriv x
    have hb : X.basicOpen (DCAG.NonvanishingOpen.trivTop t s) = ⊥ := by
      refine TopologicalSpace.Opens.ext ?_
      rw [← DCAG.NonvanishingOpen.nonvanishingLocus_inter t s, hempty, Set.empty_inter]
      rfl
    rw [show L.presheaf.map (homOfLE (le_top (a := V x))).op s
        = DCAG.NonvanishingOpen.trivTop t s • DCAG.NonvanishingOpen.basis t from
      DCAG.NonvanishingOpen.eq_triv_smul_basis t _, (basicOpen_eq_bot_iff _).mp hb, zero_smul]
  refine hs (TopCat.Sheaf.eq_of_locally_eq'
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj L) V ⊤ (fun x => homOfLE le_top)
    (by rw [hV]) s 0 fun x => ?_)
  exact (hres x).trans (map_zero _).symm

/-- **An invertible module with a nowhere vanishing global section is isomorphic to the structure
sheaf.** -/
theorem isTrivial_of_nonvanishingLocus_eq_univ (L : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : L.sections)
    (hs : nonvanishingLocus (X := X.toRingedSpace) L s = Set.univ) :
    DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatSheaf.2 L := by
  have _ : ∀ x : X.toRingedSpace.carrier, IsLocalRing (ringStalk X.toRingedSpace x) :=
    fun x => X.isLocalRing x
  have hLs : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hL
  have hle : ∀ V : X.Opens, V ≤ nonvanishingOpen (X := X.toRingedSpace) L s := by
    intro V x _
    change x ∈ nonvanishingLocus (X := X.toRingedSpace) L s
    rw [hs]
    exact Set.mem_univ x
  have hiso : IsIso (L.unitHomEquiv.symm s) :=
    DCAG.SheafOfModules.isIso_of_isIso_val_app _ fun A => by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen
        (X := X.toRingedSpace) L s A.unop (hle A.unop)
  exact ⟨(@asIso _ _ _ _ (L.unitHomEquiv.symm s) hiso).symm⟩

end Locus

end AlgebraicGeometry

end
