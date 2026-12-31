/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/FibreLocusSchemeBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Varieties.GeometricallyIntegral.ReducedFibre

/-!
# Fibre loci and the fibres of a morphism of spectra

Let `C` be an algebra over a ring `A`, and `p` a prime of `A`.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_fiberToSpecResidueField_iff`,
  `AlgebraicGeometry.geometricallyIntegral_fiberToSpecResidueField_iff`: the fibre of `Spec C ⟶ Spec
  A` over `p` is geometrically irreducible, or geometrically integral, if and only if the algebra
  `κ(p) ⊗[A] C` is.
* `Algebra.mem_geometricallyIrreducibleFibreLocus_iff_fiberToSpecResidueField`: `p` is in the
  geometrically irreducible fibre locus if and only if the fibre over `p` is geometrically
  irreducible.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

section Fibre

variable (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] (p : PrimeSpectrum A)

/-- A property of morphisms that is stable under base change holds for the fibre of `Spec C ⟶ Spec
A` over `p` if and only if it holds for the spectrum of `κ(p) ⊗[A] C` over `κ(p)`. -/
private theorem fiberToSpecResidueField_iff_of_isStableUnderBaseChange
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    P ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField p) ↔
      P (Spec.map (ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber C)))) :=
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := P)
  MorphismProperty.arrow_mk_iso_iff _ (Spec.fiberToSpecResidueFieldIso A C p)

/-- The fibre of `Spec C ⟶ Spec A` over `p` is geometrically irreducible if and only if the algebra
`κ(p) ⊗[A] C` is. -/
theorem geometricallyIrreducible_fiberToSpecResidueField_iff :
    GeometricallyIrreducible
        ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField p) ↔
      Algebra.IsGeometricallyIrreducible p.asIdeal.ResidueField (p.asIdeal.Fiber C) :=
  fiberToSpecResidueField_iff_of_isStableUnderBaseChange A C p _

/-- The fibre of `Spec C ⟶ Spec A` over `p` is geometrically integral if and only if the algebra
`κ(p) ⊗[A] C` is. -/
theorem geometricallyIntegral_fiberToSpecResidueField_iff :
    GeometricallyIntegral
        ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField p) ↔
      Algebra.IsGeometricallyIntegral p.asIdeal.ResidueField (p.asIdeal.Fiber C) :=
  fiberToSpecResidueField_iff_of_isStableUnderBaseChange A C p _

end Fibre

end AlgebraicGeometry

namespace Algebra

variable (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] (p : PrimeSpectrum A)

/-- A prime `p` is in the geometrically irreducible fibre locus of `C` if and only if the fibre of
`Spec C ⟶ Spec A` over `p` is geometrically irreducible. -/
theorem mem_geometricallyIrreducibleFibreLocus_iff_fiberToSpecResidueField :
    p ∈ geometricallyIrreducibleFibreLocus A C ↔
      GeometricallyIrreducible
        ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField p) :=
  have := p.isPrime
  (mem_geometricallyIrreducibleFibreLocus_iff p).trans
    (geometricallyIrreducible_fiberToSpecResidueField_iff A C p).symm

end Algebra

end
