/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/Locus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.LocalRing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Cohen–Macaulay locus of a flat morphism

Let `f : X ⟶ S` be flat and locally of finite presentation.

## Main results

* `AlgebraicGeometry.isCohenMacaulayAt_set_eq_fiberLocalRing`: `f` is Cohen–Macaulay at `x` if and
  only if the local ring of its fibre at `x` is Cohen–Macaulay.
* `AlgebraicGeometry.dense_cohenMacaulayAt_fiber`: the Cohen–Macaulay locus is dense in every fibre.

## References

* [Stacks Project, Tag 045U](https://stacks.math.columbia.edu/tag/045U)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A flat morphism locally of finite presentation is Cohen–Macaulay at the points at which the
local ring of the fibre is Cohen–Macaulay. -/
@[stacks 045U "fibre_local_ring_characterization"]
public theorem isCohenMacaulayAt_set_eq_fiberLocalRing
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] :
    let hf : ∀ y : S, IsLocallyNoetherian (f.fiber y) := fun y ↦
      isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f y
    {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x} =
      {x : X | letI := hf (f x)
        IsCohenMacaulayLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x))} := by
  ext x
  simpa only [Set.mem_ofPred_eq, Scheme.Hom.IsCohenMacaulayAt] using
    (and_iff_right (show IsFlatAt f.toLRSHom.toShHom x from Flat.stalkMap f x))

/-- A flat morphism is Cohen–Macaulay at a point of a fibre if the local ring of the fibre is
Cohen–Macaulay. -/
private theorem cohenMacaulayAt_of_fiberPoint {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f]
    (hf : ∀ y : S, IsLocallyNoetherian (f.fiber y)) (x : X) (y : S)
    (hxy : f x = y) (z : f.fiber y) (hz : f.fiberι y z = x)
    (hN : IsNoetherianRing ((f.fiber y).presheaf.stalk z))
    (hCM : @IsCohenMacaulayLocalRing ((f.fiber y).presheaf.stalk z) _ hN inferInstance) :
    Scheme.Hom.IsCohenMacaulayAt f hf x := by
  cases hxy
  have hza : z = f.asFiber x :=
    (f.fiberι (f x)).isEmbedding.injective (by rwa [f.fiberι_asFiber])
  change IsFlatAt f.toLRSHom.toShHom x ∧
    IsCohenMacaulayLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
  exact ⟨Flat.stalkMap f x, by rw [← hza]; exact hCM⟩

/-- Every point of a locally Noetherian scheme is a specialization of a point whose local ring is
Cohen–Macaulay: the generic point of an irreducible component. -/
private theorem exists_specializes_localCohenMacaulay (Y : Scheme.{u})
    [IsLocallyNoetherian Y] (x : Y) :
    ∃ z : Y, z ⤳ x ∧ ∃ hN : IsNoetherianRing (Y.presheaf.stalk z),
      @IsCohenMacaulayLocalRing (Y.presheaf.stalk z) _ hN inferInstance := by
  obtain ⟨_, ⟨U : Y.Opens, hU, rfl⟩, hxU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨q, rfl⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hxU
  let q' : PrimeSpectrum Γ(Y, U) := q
  obtain ⟨m, hm, hmq⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := q'.asIdeal) bot_le
  let p : PrimeSpectrum Γ(Y, U) := ⟨m, hm.1.1⟩
  have hsp : p ⤳ q' := (PrimeSpectrum.le_iff_specializes p q').mp hmq
  let z : Y := hU.fromSpec p
  have hzU : z ∈ U := hU.range_fromSpec.subset ⟨p, rfl⟩
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let _ : Algebra Γ(Y, U) (Y.presheaf.stalk z) := Y.presheaf.algebra_section_stalk ⟨z, hzU⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime (Y.presheaf.stalk z) p.asIdeal := hU.isLocalization_stalk' p hzU
  have hdim : ringKrullDim (Y.presheaf.stalk z) = 0 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Y.presheaf.stalk z),
      Ideal.height_eq_zero_iff.mpr hm, WithBot.coe_zero]
  exact ⟨z, hsp.map hU.fromSpec.continuous, inferInstance,
    (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).mpr
      (Module.isMaximalCohenMacaulay_self_of_ringKrullDim_eq_zero hdim)⟩

/-- The Cohen–Macaulay locus of a flat morphism locally of finite presentation is dense in every
fibre. -/
@[stacks 045U "cm_locus_fibrewise_dense", sga "4 XVIII 2.3" "fibrewise density"]
public theorem dense_cohenMacaulayAt_fiber
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] :
    let hf : ∀ s : S, IsLocallyNoetherian (f.fiber s) := fun s ↦
      isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f s
    ∀ s : S, Dense ((f.fiberι s) ⁻¹' {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x}) := by
  intro hf s
  have : IsLocallyNoetherian (f.fiber s) := hf s
  intro z
  obtain ⟨w, hsp, hN, hCM⟩ := exists_specializes_localCohenMacaulay (f.fiber s) z
  have hws : f (f.fiberι s w) = s := (f.range_fiberι s).subset ⟨w, rfl⟩
  have hw : Scheme.Hom.IsCohenMacaulayAt f hf (f.fiberι s w) :=
    cohenMacaulayAt_of_fiberPoint f hf _ s hws w rfl hN hCM
  have hw' : w ∈ (f.fiberι s) ⁻¹' {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x} := hw
  exact closure_mono (Set.singleton_subset_iff.mpr hw') (specializes_iff_mem_closure.mp hsp)

end AlgebraicGeometry
