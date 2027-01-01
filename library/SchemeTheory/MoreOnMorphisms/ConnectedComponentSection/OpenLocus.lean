/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/
ClopenLocusConsequences.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.GeneralizationStableLocus
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.LocallyConstructibleLocus

/-!
# The union of the connected components of the fibres meeting a section is open

Let `f : X ⟶ Y` be flat and of finite presentation with geometrically reduced fibres and a section.
The union `X⁰` of the connected components of the fibres that meet the section is locally
constructible and stable under generalization, hence open.

## Main results

* `AlgebraicGeometry.ConnectedAlongSection.locus_mem_nhdsSet_fiberComponent`: the union `X⁰` of the
  components of the fibres that meet a section is a neighbourhood of each of these components, for a
  flat morphism of finite presentation with geometrically reduced fibres ([Stacks, Tag 055Q]).
* `AlgebraicGeometry.ConnectedAlongSection.isOpen_locus`: the union `X⁰` is open ([Stacks, Tag
  055R]).

## References

* [Stacks Project, Lemma 37.29.5 (Tag 055Q)](https://stacks.math.columbia.edu/tag/055Q)
* [Stacks Project, Lemma 37.29.6 (Tag 055R)](https://stacks.math.columbia.edu/tag/055R)
-/

@[expose] public section

open CategoryTheory Topology

universe u

namespace AlgebraicGeometry.ConnectedAlongSection

variable (D : ConnectedAlongSection.{u}) (hfp : FinitePresentation D.f)
  [Flat D.f] [GeometricallyReduced D.f]
include hfp

/-- **Tag 055Q**: for a flat morphism of finite presentation with geometrically reduced fibres and
a section, the locus `X⁰` is a neighbourhood of the connected component of each fibre that meets the
section. -/
@[stacks 055Q]
theorem locus_mem_nhdsSet_fiberComponent (y : D.Y) :
    D.locus ∈ 𝓝ˢ (D.f.fiberι y '' D.fiberComponent y) := by
  have := hfp.1
  have := hfp.2.1
  have := hfp.2.2
  rw [mem_nhdsSet_iff_forall]
  rintro x ⟨z, hz, rfl⟩
  exact mem_nhds_of_isLocallyConstructible_of_specializes_subset D.isLocallyConstructible_locus
    fun _ hx' ↦ D.mem_locus_of_specializes hfp ((D.mem_locus _).mpr ⟨y, z, hz, rfl⟩) hx'

/-- **Tag 055R**: for a flat morphism of finite presentation with geometrically reduced fibres and
a section, the union of the connected components of the fibres that meet the section is open. -/
@[stacks 055R]
theorem isOpen_locus : IsOpen D.locus := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨y, z, hz, rfl⟩ := (D.mem_locus x).1 hx
  exact mem_nhdsSet_iff_forall.mp (D.locus_mem_nhdsSet_fiberComponent hfp y) _ ⟨z, hz, rfl⟩

end AlgebraicGeometry.ConnectedAlongSection
