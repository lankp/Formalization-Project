/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/LocusOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.FibreLocalRing

/-!
# Openness of the Cohen–Macaulay locus

## Main results

* `AlgebraicGeometry.isOpen_setOf_isCohenMacaulayAt`: the Cohen–Macaulay locus of a flat morphism
  locally of finite presentation is open.

## References

* [Stacks Project, Tag 045U](https://stacks.math.columbia.edu/tag/045U)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The Cohen–Macaulay locus of a flat morphism of finite presentation of spectra is open. -/
private theorem isOpen_affine_cm_locus {R T : CommRingCat.{u}} (φ : R ⟶ T) [Flat (Spec.map φ)]
    [LocallyOfFinitePresentation (Spec.map φ)]
    (hf : ∀ y : Spec R, IsLocallyNoetherian ((Spec.map φ).fiber y)) :
    IsOpen {q : Spec T | Scheme.Hom.IsCohenMacaulayAt (Spec.map φ) hf q} := by
  let _ : Algebra R T := φ.hom.toAlgebra
  have : Module.Flat R T := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp ‹_›)
  have : Algebra.FinitePresentation R T := RingHom.finitePresentation_algebraMap.mp
    ((LocallyOfFinitePresentation.SpecMap_iff φ).mp ‹_›)
  convert! (Algebra.isOpen_setOf_isMaximalCohenMacaulay_fiber_and_dense_fiber R T).1 using 1
  ext q
  exact (and_iff_right (Flat.stalkMap (Spec.map φ) q)).trans
    ((isCohenMacaulayLocalRing_fiber_iff_affineFiberPoint (R := R) (T := T) hf q).trans
      (isMaximalCohenMacaulay_affineFiberPoint_iff (R := R) (T := T) hf q))

/-- The Cohen–Macaulay locus of a flat morphism of finite presentation of affine schemes is open. -/
private theorem isOpen_affine_scheme_cm_locus {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine X] [IsAffine S] [Flat f] [LocallyOfFinitePresentation f]
    (hf : ∀ y : S, IsLocallyNoetherian (f.fiber y)) :
    IsOpen {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x} := by
  have : Flat (Spec.map f.appTop) := Flat.SpecMap_iff.mpr f.flat_appTop
  have : LocallyOfFinitePresentation (Spec.map f.appTop) :=
    (LocallyOfFinitePresentation.SpecMap_iff f.appTop).mpr f.finitePresentation_appTop
  have hf' := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation (Spec.map f.appTop)
  convert! (isOpen_affine_cm_locus f.appTop hf').preimage X.isoSpec.hom.continuous using 1
  ext x
  exact (isCohenMacaulayAt_iff_of_comp_eq (Spec.map f.appTop) f X.isoSpec.hom S.isoSpec.hom
    (Scheme.isoSpec_hom_naturality f) hf' hf x).symm

/-- The Cohen–Macaulay locus of a flat morphism locally of finite presentation is open.  See also
[EGA IV, 6.11.3], [EGA IV, 12.1.7]. -/
@[stacks 045U "cm_locus_open"]
public theorem isOpen_setOf_isCohenMacaulayAt
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] :
    let hf : ∀ y : S, IsLocallyNoetherian (f.fiber y) := fun y ↦
      isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f y
    IsOpen {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x} := by
  intro hf
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  obtain ⟨V, hV, hfxV, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f x) (by simp : f x ∈ (⊤ : S.Opens))
  obtain ⟨U, hU, hxU, (hUV : U ≤ f ⁻¹ᵁ V)⟩ :=
    exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) (x := x) hfxV
  have : IsAffine (U : Scheme) := hU
  have : IsAffine (V : Scheme) := hV
  let g := f.resLE V U hUV
  have hg := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation g
  have hfg (z : U) := isCohenMacaulayAt_iff_of_comp_eq f g U.ι V.ι
    (Scheme.Hom.resLE_comp_ι f hUV).symm hf hg z
  exact ⟨U.ι.base '' {z | Scheme.Hom.IsCohenMacaulayAt g hg z},
    Set.image_subset_iff.mpr fun z hz ↦ (hfg z).mpr hz,
    U.ι.isOpenEmbedding.isOpenMap _ (isOpen_affine_scheme_cm_locus g hg),
    ⟨x, hxU⟩, (hfg ⟨x, hxU⟩).mp hx, rfl⟩

end AlgebraicGeometry
