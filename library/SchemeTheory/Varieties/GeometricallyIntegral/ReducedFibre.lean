/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/ReducedFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import SchemeTheory.MoreOnMorphisms.IrreducibleLocus
public import SchemeTheory.MoreOnMorphisms.SpreadOut

/-!
# Fibre loci and residue fields

Let `C` be an algebra over a ring `A` and `p` a prime of `A` with residue field `κ(p)`. The fields
over `A` whose structure map has kernel `p` are the field extensions of `κ(p)`. A property of the
rings `C ⊗[A] K`, for all such fields `K`, is therefore one of the base changes of the
`κ(p)`-algebra `κ(p) ⊗[A] C` to field extensions of `κ(p)`.

## Main definitions

* `Algebra.residueFieldLiftOfKerEq`: the homomorphism from `κ(p)` to a field over `A` with
  kernel `p`.
* `Algebra.fibreResidueFieldEquiv`: the isomorphism of `C ⊗[A] K` and `(κ(p) ⊗[A] C) ⊗[κ(p)] K`.

## Main results

* `Algebra.mem_fibreLocus_iff_forall_residueFieldExtension`: the description of a fibre locus by
  field extensions of residue fields.
* `Algebra.mem_geometricallyIrreducibleFibreLocus_iff`: the fibre at `p` is geometrically
  irreducible if and only if the algebra `κ(p) ⊗[A] C` is so over `κ(p)`.

## References

* [Stacks Project, Tag 0384](https://stacks.math.columbia.edu/tag/0384)
* [Stacks Project, Tag 030S](https://stacks.math.columbia.edu/tag/030S)
* [Stacks Project, Tag 030V](https://stacks.math.columbia.edu/tag/030V)
* [Stacks Project, Tag 034N](https://stacks.math.columbia.edu/tag/034N)
* [Stacks Project, Tag 037L](https://stacks.math.columbia.edu/tag/037L)
* [Stacks Project, Tag 0579](https://stacks.math.columbia.edu/tag/0579)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Algebra

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]

section ResidueField

variable {p : Ideal A} [p.IsPrime]

/-- The homomorphism from the residue field of a prime `p` of `A` to a field `K` over `A` whose
structure map has kernel `p`. -/
noncomputable def residueFieldLiftOfKerEq {K : Type u} [Field K] [Algebra A K]
    (hker : RingHom.ker (algebraMap A K) = p) : p.ResidueField →+* K :=
  IsFractionRing.lift (A := A ⧸ p) (K := p.ResidueField) (L := K)
    (g := Ideal.Quotient.lift p (algebraMap A K) fun _ ha ↦ hker.ge ha)
    (by rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_quotient_lift, hker,
      Ideal.map_quotient_self])

/-- The homomorphism from the residue field of `p` to `K` is one of `A`-algebras. -/
theorem residueFieldLiftOfKerEq_algebraMap {K : Type u} [Field K] [Algebra A K]
    (hker : RingHom.ker (algebraMap A K) = p) (a : A) :
    residueFieldLiftOfKerEq hker (algebraMap A p.ResidueField a) = algebraMap A K a := by
  rw [← Ideal.algebraMap_quotient_residueField_mk, residueFieldLiftOfKerEq,
    IsFractionRing.lift_algebraMap]
  exact Ideal.Quotient.lift_mk _ _ _

/-- The structure map from `A` to a field extension of the residue field of `p` has kernel `p`. -/
theorem ker_algebraMap_of_isScalarTower_residueField (K : Type u) [Field K] [Algebra A K]
    [Algebra p.ResidueField K] [IsScalarTower A p.ResidueField K] :
    RingHom.ker (algebraMap A K) = p := by
  have hinj : RingHom.ker (algebraMap p.ResidueField K) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp (RingHom.injective (algebraMap p.ResidueField K))
  rw [IsScalarTower.algebraMap_eq A p.ResidueField K, ← RingHom.comap_ker, hinj,
    ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

/-- For a field extension `K` of the residue field `κ(p)` of `p`, the isomorphism of `C ⊗[A] K` and
`(κ(p) ⊗[A] C) ⊗[κ(p)] K`. -/
noncomputable def fibreResidueFieldEquiv (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]
    (p : Ideal A) [p.IsPrime] (K : Type u) [Field K] [Algebra A K] [Algebra p.ResidueField K]
    [IsScalarTower A p.ResidueField K] :
    C ⊗[A] K ≃+* (p.ResidueField ⊗[A] C) ⊗[p.ResidueField] K :=
  ((TensorProduct.comm A C K).toRingEquiv.trans
      (TensorProduct.cancelBaseChange A p.ResidueField p.ResidueField K C).symm.toRingEquiv).trans
    (TensorProduct.comm p.ResidueField K (p.ResidueField ⊗[A] C)).toRingEquiv

end ResidueField

/-- Let `P` be a property of rings invariant under isomorphism. A prime `p` of `A` lies in the fibre
locus of `P` if and only if `(κ(p) ⊗[A] C) ⊗[κ(p)] K` has the property `P` for every field extension
`K` of the residue field `κ(p)`. -/
theorem mem_fibreLocus_iff_forall_residueFieldExtension
    {P : ∀ (R : Type u) [CommRing R], Prop}
    (hP : ∀ (R S : Type u) [CommRing R] [CommRing S], (R ≃+* S) → (P R ↔ P S))
    (p : PrimeSpectrum A) :
    p ∈ fibreLocus A C P ↔
      ∀ (K : Type u) [Field K] [Algebra p.asIdeal.ResidueField K],
        P ((p.asIdeal.ResidueField ⊗[A] C) ⊗[p.asIdeal.ResidueField] K) := by
  have := p.isPrime
  refine ⟨fun h K _ _ ↦ ?_, fun h K _ _ hker ↦ ?_⟩
  · let : Algebra A K := ((algebraMap p.asIdeal.ResidueField K).comp
      (algebraMap A p.asIdeal.ResidueField)).toAlgebra
    have : IsScalarTower A p.asIdeal.ResidueField K := .of_algebraMap_eq' rfl
    exact (hP _ _ (fibreResidueFieldEquiv A C p.asIdeal K)).mp
      (h K (ker_algebraMap_of_isScalarTower_residueField K))
  · let : Algebra p.asIdeal.ResidueField K := (residueFieldLiftOfKerEq hker).toAlgebra
    have : IsScalarTower A p.asIdeal.ResidueField K :=
      .of_algebraMap_eq fun a ↦ (residueFieldLiftOfKerEq_algebraMap hker a).symm
    exact (hP _ _ (fibreResidueFieldEquiv A C p.asIdeal K)).mpr (h K)

/-- A prime `p` of `A` lies in the geometrically irreducible fibre locus of `C` if and only if
`κ(p) ⊗[A] C` is geometrically irreducible over the residue field `κ(p)`. -/
theorem mem_geometricallyIrreducibleFibreLocus_iff (p : PrimeSpectrum A) :
    p ∈ geometricallyIrreducibleFibreLocus A C ↔
      IsGeometricallyIrreducible p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] C) := by
  have := p.isPrime
  rw [geometricallyIrreducibleFibreLocus_eq_fibreLocus,
    isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  exact mem_fibreLocus_iff_forall_residueFieldExtension
    (fun _ _ _ _ e ↦ irreducibleSpace_primeSpectrum_congr e) p

end Algebra
