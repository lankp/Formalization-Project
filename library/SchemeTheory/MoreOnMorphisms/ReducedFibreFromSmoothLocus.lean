/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/ReducedFibreFromSmoothLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnFlatness.GeometricallyIntegral.SmoothGenericFibre
public import SchemeTheory.MoreOnMorphisms.Flat.GeometricallyIrreducibleFibreLocus

/-!
# Flat algebras with geometrically integral fibres are projective

## Main results

* `Algebra.projective_of_geometricallyIntegral_fibres`: a flat algebra of finite presentation with
  geometrically integral fibres is projective as a module.
* `Algebra.isConstructible_geometricallyIntegralFibreLocus_of_finiteType`: the geometrically
  integral fibre locus of an algebra of finite type over a Noetherian ring is constructible.

## References

* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
* [Stacks Project, Tag 0579](https://stacks.math.columbia.edu/tag/0579)
* [Stacks Project, Tag 055B](https://stacks.math.columbia.edu/tag/055B)
-/

@[expose] public section

open PrimeSpectrum Topology

open scoped TensorProduct

universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Algebra

/-- Let `C` be an algebra of finite type over a Noetherian ring `A`.  Then the set of primes of `A`
with geometrically integral fibre is constructible. -/
public theorem isConstructible_geometricallyIntegralFibreLocus_of_finiteType
    (A C : Type u) [CommRing A] [IsNoetherianRing A] [CommRing C] [Algebra A C]
    [Algebra.FiniteType A C] :
    IsConstructible (geometricallyIntegralFibreLocus A C) :=
  isConstructible_geometricallyIntegralFibreLocus A C
    (isConstructible_geometricallyIrreducibleFibreLocus_of_finiteType A C)
    (isConstructible_geometricallyReducedFibreLocus_of_finiteType A C)

/-- Let `R → S` be flat and of finite presentation, such that `S ⊗[R] κ(p)` is geometrically
integral over `κ(p)` for each prime `p` of `R`.  Then `S` is a projective `R`-module. -/
@[stacks 05FT]
public theorem projective_of_geometricallyIntegral_fibres {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FinitePresentation R S] [Module.Flat R S]
    (h : ∀ (p : Ideal R) [p.IsPrime],
      letI : Algebra p.ResidueField (S ⊗[R] p.ResidueField) :=
        Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyIntegral p.ResidueField (S ⊗[R] p.ResidueField)) :
    Module.Projective R S :=
  projective_of_geometricallyIntegral_fibres_of_isConstructible
    (fun A C _ _ _ _ _ _ ↦ isConstructible_geometricallyIntegralFibreLocus_of_finiteType A C) h

end Algebra
