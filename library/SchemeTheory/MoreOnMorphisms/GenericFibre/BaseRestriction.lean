/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/BaseRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.ReductionToDomainBase
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Shrinking the base of Stacks Tag 0559 to an affine open

Part of Steps E and F of the proof of Stacks Tag 0559. Step F of that proof clears denominators:
the hypersurface model of the function field of `X` has coefficients in the fraction field of the
base ring `R`, and only after inverting a single nonzero `a : R` does it live over the base. The
assembly of Steps D, E and F
(`AlgebraicGeometry.exists_open_geometricallyIrreducible_of_specModel`) therefore runs over
`Spec (Localization.Away a)`, that is over the basic open `D(a) ⊆ Spec R`, and its conclusion has
to be transported back to `Spec R`.

This module performs that transport in both directions at once. Given a nonempty open
`W ⊆ Spec R` presented as the spectrum of a domain by an isomorphism `e : W ≅ Spec A`, the
morphism `f ∣_ W ≫ e.hom` over `Spec A` inherits every hypothesis of
`AlgebraicGeometry.GeometricallyIrreducibleAfterShrinkingOverDomain`, and a nonempty open of
`Spec A` over which its fibres are geometrically irreducible produces one of `Spec R` over which
the fibres of `f` are.

## The transport

Three things have to move.

* The source. `W` is a nonempty open of the irreducible space `Spec R`, so it contains the
  generic point, and the generic point of `X` lies over the generic point of `Spec R`; hence
  `f ⁻¹ᵁ W` is a nonempty open of the integral scheme `X`, and so is integral.
* The morphism properties. Each of `LocallyOfFiniteType`, `QuasiCompact`, `Flat`,
  `LocallyOfFinitePresentation` and `QuasiSeparated` is Zariski local at the target, giving it
  for `f ∣_ W`, and each is stable under composition with an isomorphism.
* The two fibrewise hypotheses, and the conclusion, which travel along the two reversible
  transports of `AlgebraicGeometry.prop_fiberToSpecResidueField_of_morphismRestrict`, for the
  restriction, and `AlgebraicGeometry.prop_fiberToSpecResidueField_comp_iso_iff`, for the
  isomorphism. The point of `Spec A` to use is the image of the generic point of `W`, which is
  the generic point of `Spec A` because an isomorphism is an open map between irreducible spaces,
  and whose image in `Spec R` is the generic point of `Spec R` for the same reason.

The open of `Spec R` produced at the end is the image under `W.ι` of the preimage under `e.hom`
of the open of `Spec A`; it is open because `W.ι` is an open immersion, and nonempty because
`e.hom` is surjective.

## Main results

* `AlgebraicGeometry.Scheme.Opens.ι_genericPoint`: the generic point of an irreducible open
  subscheme of an irreducible scheme lies over the generic point.
* `AlgebraicGeometry.apply_genericPoint_of_isIso`: an isomorphism matches up generic points.

## Implementation notes

`AlgebraicGeometry.FinitePresentation` is a conjunction rather than a class, so it is taken and
produced as an explicit hypothesis, its three conjuncts being reinstalled as instances.

`MorphismProperty.RespectsIso @GeometricallyIrreducible` is not found by instance search even
though `MorphismProperty.IsStableUnderBaseChange @GeometricallyIrreducible` is, so it is supplied
by hand, as in `AlgebraicGeometry.geometricallyIrreducible_morphismRestrict_iff_forall`.

Nonemptiness of `W` is taken as an explicit hypothesis about the underlying set rather than as an
instance, and the instances about the open subscheme `W.toScheme` are derived from it inside the
proof; points of `W` are bound as points of `W.toScheme` throughout, which is the form the
instances about an open subscheme are stated for.

No Stacks tag is attached: Steps E and F are not themselves tags of the source.

## References

* [Stacks Project, Tag 0559](https://stacks.math.columbia.edu/tag/0559), Steps E and F of the
  first proof
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The generic point of an irreducible open subscheme of an irreducible scheme lies over the
generic point of the scheme. -/
theorem Scheme.Opens.ι_genericPoint {Y : Scheme.{u}} [IrreducibleSpace Y] (W : Y.Opens)
    [IrreducibleSpace W.toScheme] : W.ι (genericPoint W.toScheme) = genericPoint Y :=
  apply_genericPoint_of_isOpenMap W.ι W.ι.isOpenEmbedding.isOpenMap

/-- An isomorphism of schemes with irreducible source and target matches up the generic
points. -/
theorem apply_genericPoint_of_isIso {Y Z : Scheme.{u}} (e : Y ≅ Z) [IrreducibleSpace Y]
    [IrreducibleSpace Z] : e.hom (genericPoint Y) = genericPoint Z :=
  apply_genericPoint_of_isOpenMap e.hom e.hom.homeomorph.isOpenMap

/-- A morphism with irreducible source whose fibre over a generic point `η` of the target is
geometrically irreducible carries the generic point of the source to `η`. The fibre is then
nonempty, so `η` is in the range of the morphism; the closure of the range is therefore the whole
target, and it is also the closure of the image of the generic point. -/
@[ega "0 2.1.8" "special case"]
theorem map_genericPoint_of_geometricallyIrreducible_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IrreducibleSpace X] {η : Y} (hη : IsGenericPoint η Set.univ)
    (hfib : GeometricallyIrreducible (f.fiberToSpecResidueField η)) :
    f (genericPoint X) = η := by
  have hirr : IrreducibleSpace (f.fiber η) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      (f := f.fiberToSpecResidueField η)
  obtain ⟨z⟩ := hirr.toNonempty
  have hmem : η ∈ Set.range f :=
    ⟨f.fiberι η z, show f.fiberι η z ∈ f ⁻¹' {η} by
      rw [← f.range_fiberι η]; exact Set.mem_range_self z⟩
  have hgp : IsGenericPoint (f (genericPoint X)) (closure (Set.range f)) := by
    have h := (genericPoint_spec X).image f.continuous
    rwa [Set.image_univ] at h
  have hcl : closure (Set.range f) = Set.univ :=
    Set.univ_subset_iff.mp (hη ▸ closure_mono (Set.singleton_subset_iff.mpr hmem))
  exact (hcl ▸ hgp).eq hη

/-- The basic open of a nonzero element of a domain contains the generic point of the spectrum;
in particular it is nonempty. -/
theorem genericPoint_mem_basicOpen (R : CommRingCat.{u}) [IsDomain R] {a : R} (ha : a ≠ 0) :
    genericPoint (Spec R) ∈ (PrimeSpectrum.basicOpen a : (Spec R).Opens) := by
  rw [show genericPoint (Spec R) = (⊥ : PrimeSpectrum R) from genericPoint_eq_bot_of_affine R]
  exact (PrimeSpectrum.mem_basicOpen a ⊥).mpr fun h ↦ ha (Ideal.mem_bot.mp h)

end AlgebraicGeometry

end
