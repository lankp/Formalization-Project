/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/Section.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Connected components of fibres meeting a section

Let `f : X ⟶ Y` have a section `s`.  For `y : Y`, let `X⁰_y` be the connected component of the fibre
of `f` at `y` that contains the point given by `s`, and `X⁰` the union of the images of the `X⁰_y`
in `X`.

## Main definitions

* `AlgebraicGeometry.ConnectedAlongSection`: a morphism of schemes with a section.
* `AlgebraicGeometry.ConnectedAlongSection.sectionPoint`: the point of a fibre given by the section.
* `AlgebraicGeometry.ConnectedAlongSection.fiberComponent`: the connected component `X⁰_y`.
* `AlgebraicGeometry.ConnectedAlongSection.locus`: the union `X⁰`.

## Main results

* `AlgebraicGeometry.ConnectedAlongSection.mem_locus`: the points of `X⁰`.
* `AlgebraicGeometry.ConnectedAlongSection.fiberι_preimage_locus`: `X⁰` meets the fibre at `y` in
  `X⁰_y`.

## References

* [Stacks Project, Tag 055L](055L)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes with a section. -/
@[stacks 055L "the sectioned morphism"]
structure ConnectedAlongSection where
  /-- The source scheme. -/
  X : Scheme.{u}
  /-- The target scheme. -/
  Y : Scheme.{u}
  /-- The morphism. -/
  f : X ⟶ Y
  /-- The section of `f`. -/
  s : Y ⟶ X
  /-- `s` is a section of `f`. -/
  section_fac : s ≫ f = 𝟙 Y

namespace ConnectedAlongSection

/-- The point of the fibre over `y` given by the section. -/
noncomputable def sectionPoint (D : ConnectedAlongSection) (y : D.Y) : D.f.fiber y :=
  (D.f.fiberHomeo y).symm ⟨D.s y, by
    simp [← Scheme.Hom.comp_apply, D.section_fac]⟩

/-- The connected component `X⁰_y` of the fibre over `y` that contains the point given by the
section. -/
@[stacks 055L "the component X⁰_y", ega "IV 15.6.5", ega "IV 15.6.8"]
noncomputable def fiberComponent (D : ConnectedAlongSection) (y : D.Y) : Set (D.f.fiber y) :=
  connectedComponent (D.sectionPoint y)

/-- The union `X⁰` of the images in `X` of the components `X⁰_y`. -/
@[stacks 055L "the union X⁰", ega "IV 15.6.4"]
noncomputable def locus (D : ConnectedAlongSection) : Set D.X :=
  ⋃ y, D.f.fiberι y '' D.fiberComponent y

/-- The image in `X` of the point of the fibre given by the section is `s y`. -/
@[simp] theorem fiberι_sectionPoint (D : ConnectedAlongSection) (y : D.Y) :
    D.f.fiberι y (D.sectionPoint y) = D.s y := D.f.fiberι_fiberHomeo_symm y _

/-- The point given by the section is in `X⁰_y`. -/
theorem sectionPoint_mem_fiberComponent (D : ConnectedAlongSection) (y : D.Y) :
    D.sectionPoint y ∈ D.fiberComponent y := mem_connectedComponent

/-- A point is in `X⁰` if and only if it is the image of a point of some `X⁰_y`. -/
theorem mem_locus (D : ConnectedAlongSection) (x : D.X) : x ∈ D.locus ↔
    ∃ (y : D.Y) (z : D.f.fiber y), z ∈ D.fiberComponent y ∧ D.f.fiberι y z = x := by
  simp [locus]

/-- The inverse image of `X⁰` in the fibre over `y` is `X⁰_y`. -/
theorem fiberι_preimage_locus (D : ConnectedAlongSection) (y : D.Y) :
    (D.f.fiberι y) ⁻¹' D.locus = D.fiberComponent y := by
  ext z
  rw [Set.mem_preimage, D.mem_locus]
  refine ⟨?_, fun hz ↦ ⟨y, z, hz, rfl⟩⟩
  rintro ⟨y', z', hz', heq⟩
  obtain rfl : y' = y := by
    have hy : D.f (D.f.fiberι y' z') = y' := (D.f.fiberHomeo y' z').2
    rw [heq] at hy
    exact hy.symm.trans (D.f.fiberHomeo y z).2
  obtain rfl := (D.f.fiberι y').isEmbedding.injective heq
  exact hz'

end ConnectedAlongSection

end AlgebraicGeometry
