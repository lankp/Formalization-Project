/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NoetherianDimensionOne/GloballyGenerated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; divided into
modules; proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOnSpaces.Glueing.AlgebraicStructure
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.NoetherianDimensionOne.InverseSections
public import SchemeTheory.Varieties.NoetherianDimensionOne.StalkModule
public import SchemeTheory.Varieties.NoetherianDimensionOne.TwoPatchGlueing

/-!
# Globally generated invertible modules with a prescribed nonvanishing open

Let `U` be a nonempty affine open subset of an integral separated scheme whose complement is finite
and whose local rings at the points outside `U` are Noetherian of dimension one. Then `U` is the
nonvanishing open of a global section of a globally generated invertible module.

## Main results

* `AlgebraicGeometry.exists_isInvertible_generatingSections_nonvanishingOpen_eq`: the existence of
  the invertible module and its section.

## References

* [Stacks Project, Tag 09NB](https://stacks.math.columbia.edu/tag/09NB)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 09NB.** Let `U` be a nonempty affine open subset of an integral separated
scheme whose complement is finite and whose local rings at the points outside `U` are Noetherian of
dimension one. Then `U` is the nonvanishing open of a global section of a globally generated
invertible module. -/
@[stacks 09NB]
theorem exists_isInvertible_generatingSections_nonvanishingOpen_eq
    (X : Scheme.{u}) [IsIntegral X] [X.IsSeparated]
    (U : X.Opens) (hU : IsAffineOpen U) (hU_nonempty : U ≠ ⊥)
    (hfinite : ((U : Set X)ᶜ).Finite)
    (hnoetherian : ∀ x : X, x ∉ U → IsNoetherianRing (X.presheaf.stalk x))
    (hdim : ∀ x : X, x ∉ U → ringKrullDim (X.presheaf.stalk x) = 1) :
    ∃ (L : X.Modules)
      (hL : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property L)
      (s : L.sections),
      Nonempty L.GeneratingSections ∧
        U = (letI := hL
             DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) L s) := by
  open NoetherianDimensionOne in
  by_cases htop : U = ⊤
  · subst U
    exact exists_isInvertible_of_inverse_sections (X := X) (U := ⊤) (V := ⊤) (by simp) 1 1
      (by simp) (fun _ _ h ↦ (h trivial).elim)
  have : Nonempty U := Opens.nonempty_coeSort.mpr ((Opens.ne_bot_iff_nonempty U).mp hU_nonempty)
  let ι := (U : Set X)ᶜ
  have : Finite ι := hfinite.to_subtype
  have : Nonempty ι := by
    by_contra h
    exact htop (top_le_iff.mp fun x _ ↦ by_contra fun hxU ↦ h ⟨⟨x, hxU⟩⟩)
  obtain ⟨V, f, g, hcover, hfg, hg⟩ := exists_inverse_sections X U hU
    (fun i : ι ↦ i.1) (fun i ↦ i.2)
    (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
    (fun i ↦ hnoetherian i.1 i.2) (fun i ↦ hdim i.1 i.2)
  exact exists_isInvertible_of_inverse_sections hcover f g hfg hg

end AlgebraicGeometry

end
