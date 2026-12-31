/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/BaseRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreBaseChange
public import SchemeTheory.MoreOnMorphisms.GenericFibre.IntegralSource
public import SchemeTheory.MoreOnMorphisms.GenericFibre.IsoTransport

/-!
# Restriction of the base to a nonempty open subscheme

Lemmas on generic points and on fibres.  They reduce
`AlgebraicGeometry.exists_open_geometricallyIrreducible_restrict` (Tag 0559), that a geometrically
irreducible generic fibre makes the fibres over a nonempty open geometrically irreducible, to an
open subscheme of the base.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_morphismRestrict_iff_forall`: a morphism is
  geometrically irreducible over an open subscheme iff all its fibres there are.
* `AlgebraicGeometry.map_genericPoint_of_geometricallyIrreducible_fiber`: the generic point of the
  source lies over the generic point of the target if the fibre there is geometrically irreducible.

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Geometric irreducibility of a morphism restricted over an open subscheme of its target is
geometric irreducibility of all of its fibres over points of that open. -/
theorem geometricallyIrreducible_morphismRestrict_iff_forall {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) :
    GeometricallyIrreducible (f ∣_ V) ↔
      ∀ v : V.toScheme, GeometricallyIrreducible (f.fiberToSpecResidueField (V.ι v)) := by
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [GeometricallyIrreducible.iff_geometricallyIrreducible_fiber]
  exact forall_congr' fun v ↦
    prop_fiberToSpecResidueField_of_morphismRestrict (P := @GeometricallyIrreducible) f V v

/-- An isomorphism of schemes with irreducible source and target matches up the generic points. -/
theorem apply_genericPoint_of_isIso {Y Z : Scheme.{u}} (e : Y ≅ Z) [IrreducibleSpace Y]
    [IrreducibleSpace Z] : e.hom (genericPoint Y) = genericPoint Z :=
  apply_genericPoint_of_isOpenMap e.hom e.hom.homeomorph.isOpenMap

/-- A morphism with irreducible source whose fibre over a generic point `η` of the target is
geometrically irreducible carries the generic point of the source to `η`. -/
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

/-- The basic open of a nonzero element of a domain contains the generic point of the spectrum; in
particular it is nonempty. -/
theorem genericPoint_mem_basicOpen (R : CommRingCat.{u}) [IsDomain R] {a : R} (ha : a ≠ 0) :
    genericPoint (Spec R) ∈ (PrimeSpectrum.basicOpen a : (Spec R).Opens) := by
  rw [show genericPoint (Spec R) = (⊥ : PrimeSpectrum R) from genericPoint_eq_bot_of_affine R]
  exact (PrimeSpectrum.mem_basicOpen a ⊥).mpr fun h ↦ ha (Ideal.mem_bot.mp h)

end AlgebraicGeometry
