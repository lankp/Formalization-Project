/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/Fibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import Preliminaries.Topology.Sober.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization

/-!
# Cohen–Macaulay morphisms and their fibres

## Main results

* `AlgebraicGeometry.isCohenMacaulay_iff_flat_and_fibers`: a morphism with locally Noetherian fibres
  is Cohen–Macaulay if and only if it is flat and its fibres are Cohen–Macaulay.

## References

* [Stacks Project, Tag 045S](https://stacks.math.columbia.edu/tag/045S)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The local rings of the fibres of a Cohen–Macaulay morphism are Cohen–Macaulay. -/
private theorem fiberPoint_isCohenMacaulay
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (h : Scheme.Hom.IsCohenMacaulay f hf) {x : X} {y : Y}
    (hxy : f x = y) (z : f.fiber y) (hz : f.fiberι y z = x) :
    ∃ hN : IsNoetherianRing ((f.fiber y).presheaf.stalk z),
      @IsCohenMacaulayLocalRing ((f.fiber y).presheaf.stalk z) _ hN _ := by
  cases hxy
  have hza : z = f.asFiber x :=
    (f.fiberι (f x)).isEmbedding.injective (by simpa using hz)
  rw [hza]
  let _ := hf (f x)
  exact ⟨inferInstance, (h x).2⟩

/-- A morphism with locally Noetherian fibres is Cohen–Macaulay if and only if it is flat and every
fibre is a Cohen–Macaulay scheme.  See also [EGA IV, 19.2.9]. -/
@[stacks 045S]
public theorem isCohenMacaulay_iff_flat_and_fibers {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) :
    Scheme.Hom.IsCohenMacaulay f hf ↔
      Flat f ∧ (∀ y : Y, IsCohenMacaulay (f.fiber y)) := by
  refine ⟨fun h ↦ ⟨(Flat.iff_flat_stalkMap f).2 fun x ↦ (h x).1, fun y ↦
    ((isCohenMacaulay_tfae_stalk (f.fiber y)).out 1 2 rfl rfl).mpr
      ⟨hf y, fun z ↦ fiberPoint_isCohenMacaulay f hf h (f.fiberHomeo y z).property z rfl⟩⟩,
    fun ⟨hflat, hfib⟩ x ↦ ⟨(Flat.iff_flat_stalkMap f).mp hflat x, ?_⟩⟩
  let _ := hf (f x)
  obtain ⟨hN, hCM⟩ :=
    (((isCohenMacaulay_tfae_stalk (f.fiber (f x))).out 1 2 rfl rfl).mp
      (hfib (f x))).2 (f.asFiber x)
  have : IsNoetherianRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) := hN
  exact hCM

end AlgebraicGeometry
