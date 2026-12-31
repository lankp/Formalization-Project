/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/OpenLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.FaithfullyFlatModel
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MoreOnFlatness.Flat.ProjectiveOfIntegralFibres
public import SchemeTheory.MoreOnMorphisms.Constructible

/-!
# The geometrically integral fibre locus and projectivity

For an algebra over a ring, the points of the spectrum of the base with geometrically reduced or
geometrically irreducible fibre form two loci. Their intersection is the geometrically integral
fibre locus. If this locus is constructible over Noetherian rings, then a flat algebra of finite
presentation with geometrically integral fibres is a projective module.

## Main definitions

* `Algebra.geometricallyReducedFibreLocus`: the locus of geometrically reduced fibres
* `Algebra.geometricallyIrreducibleFibreLocus`: the locus of geometrically irreducible fibres

## Main results

* `Algebra.geometricallyIntegralFibreLocus_eq_inter`,
  `Algebra.isConstructible_geometricallyIntegralFibreLocus`: the geometrically integral fibre locus
  is the intersection of the two, and constructible if they are
* `Algebra.FiniteTypeSystem.exists_geometricallyIntegral_stage_of_isConstructible`: a geometrically
  integral morphism is geometrically integral at a stage of its approximation
* `Algebra.projective_of_flat_of_geometricallyIntegral_of_isConstructible`,
  `Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible`: projectivity

## References

* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
* [Stacks Project, Tag 05F4](https://stacks.math.columbia.edu/tag/05F4)
* [Stacks Project, Tag 05DY](https://stacks.math.columbia.edu/tag/05DY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat Topology
open scoped TensorProduct

universe u

namespace Algebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section FibreLoci

variable (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]

/-- The set of primes `p` of `A` such that `C ⊗[A] K` is reduced for every field `K` over `A` with
`ker (A → K) = p`. -/
def geometricallyReducedFibreLocus : Set (PrimeSpectrum A) :=
  {p | ∀ (K : Type u) [Field K] [Algebra A K], RingHom.ker (algebraMap A K) = p.asIdeal →
    IsReduced (C ⊗[A] K)}

/-- The set of primes `p` of `A` such that `Spec (C ⊗[A] K)` is irreducible for every field `K` over
`A` with `ker (A → K) = p`. -/
def geometricallyIrreducibleFibreLocus : Set (PrimeSpectrum A) :=
  {p | ∀ (K : Type u) [Field K] [Algebra A K], RingHom.ker (algebraMap A K) = p.asIdeal →
    IrreducibleSpace (PrimeSpectrum (C ⊗[A] K))}

/-- The geometrically integral fibre locus is the intersection of the geometrically irreducible and
the geometrically reduced fibre loci. -/
theorem geometricallyIntegralFibreLocus_eq_inter :
    geometricallyIntegralFibreLocus A C =
      geometricallyIrreducibleFibreLocus A C ∩ geometricallyReducedFibreLocus A C := by
  ext p
  simp only [geometricallyIntegralFibreLocus, geometricallyIrreducibleFibreLocus,
    geometricallyReducedFibreLocus, Set.mem_inter_iff, Set.mem_ofPred_eq,
    isDomain_iff_irreducibleSpace_and_isReduced, imp_and, forall_and]

/-- If the geometrically irreducible and the geometrically reduced fibre loci are constructible,
then so is the geometrically integral fibre locus. -/
theorem isConstructible_geometricallyIntegralFibreLocus
    (hirr : IsConstructible (geometricallyIrreducibleFibreLocus A C))
    (hred : IsConstructible (geometricallyReducedFibreLocus A C)) :
    IsConstructible (geometricallyIntegralFibreLocus A C) :=
  geometricallyIntegralFibreLocus_eq_inter A C ▸ hirr.inter hred

end FibreLoci

namespace FiniteTypeSystem

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (R₀ : Subring A) (S₀ : Type u) [CommRing S₀] [Algebra R₀ S₀] [Algebra S₀ B]
  [IsScalarTower R₀ S₀ B] [Algebra.IsPushout R₀ A S₀ B]

/-- Let `Spec B ⟶ Spec A` be geometrically integral and let the geometrically integral fibre locus
at the stage `i` of the approximation be constructible. Then `Spec S_j ⟶ Spec R_j` is geometrically
integral for some `j ≥ i`. -/
theorem exists_geometricallyIntegral_stage_of_isConstructible (i : Index R₀)
    (hc : IsConstructible (geometricallyIntegralFibreLocus (Base R₀ i) (Ring R₀ S₀ i)))
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap A B)))) :
    ∃ j, i ≤ j ∧
      GeometricallyIntegral (Spec.map (ofHom (algebraMap (Base R₀ j) (Ring R₀ S₀ j)))) := by
  have : Algebra.IsPushout (Base R₀ i) A (Ring R₀ S₀ i) B := ringToRing_isPushout R₀ S₀ i
  have hS := (geometricallyIntegral_iff_forall_isDomain_tensorProduct A B).mp h
  obtain ⟨j, hij, hj⟩ := exists_range_comap_baseMap_subset R₀ i hc
    fun _ hp => mem_geometricallyIntegralFibreLocus_of_mem_rangeComap hS _ hp
  refine ⟨j, hij, ?_⟩
  have : Fact (i ≤ j) := ⟨hij⟩
  have : Algebra.IsPushout (Base R₀ i) (Base R₀ j) (Ring R₀ S₀ i) (Ring R₀ S₀ j) :=
    ringMap_isPushout R₀ S₀
  rw [geometricallyIntegral_iff_forall_mem_geometricallyIntegralFibreLocus]
  exact fun q => mem_geometricallyIntegralFibreLocus_of_isPushout (A := Base R₀ i)
    (C := Ring R₀ S₀ i) q (hj (Set.mem_range_self q))

end FiniteTypeSystem

open Algebra.FiniteTypeSystem in
/-- Suppose that the geometrically integral fibre locus of every flat algebra of finite type over a
Noetherian ring is constructible. If `S` is a flat `R`-algebra of finite presentation such that
`Spec S ⟶ Spec R` is geometrically integral, then `S` is a projective `R`-module. -/
theorem projective_of_flat_of_geometricallyIntegral_of_isConstructible
    (hConstr : ∀ (R₀ S₀ : Type u) [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
      [IsNoetherianRing R₀] [Algebra.FiniteType R₀ S₀] [Module.Flat R₀ S₀],
      IsConstructible (geometricallyIntegralFibreLocus R₀ S₀))
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.FinitePresentation R S]
    [GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))] :
    Module.Projective R S := by
  obtain ⟨R₀, S₀, -, _, _, _, _, -, -, -, -, -, hZ, hS₀, -, hpush, -⟩ :=
    Algebra.exists_subring_finiteType_int_isPushout_isBaseChange (R := R) (S := S) S
  have := hZ
  have := hS₀
  have := hpush
  obtain ⟨i, hi⟩ := exists_flat_stage_self R₀ S₀ (B := S)
  have := hi
  have noeth (k : Index R₀) : IsNoetherianRing (Base R₀ k) :=
    Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨j, hij, hj⟩ :=
    exists_geometricallyIntegral_stage_of_isConstructible R₀ S₀ i (hConstr _ _) ‹_›
  have : Fact (i ≤ j) := ⟨hij⟩
  have : Module.Flat (Base R₀ j) (Ring R₀ S₀ j) :=
    Module.Flat.isBaseChange (Base R₀ i) (Base R₀ j) (Ring R₀ S₀ i) (Ring R₀ S₀ j)
      (ringMap_isPushout R₀ S₀ (i := i) (j := j)).out
  have := hj
  have := Module.Flat.projective_of_finiteType_of_geometricallyIntegral_fibres
    (R := Base R₀ j) (S := Ring R₀ S₀ j)
    (geometricallyIntegral_algebraMap_iff_residueField.mp ‹_›)
  have : Algebra.IsPushout (Base R₀ j) R (Ring R₀ S₀ j) S := ringToRing_isPushout R₀ S₀ j
  exact Module.Projective.of_equiv'
    (Algebra.IsPushout.equiv (Base R₀ j) R (Ring R₀ S₀ j) S).toLinearEquiv

/-- Suppose that the geometrically integral fibre locus of every flat algebra of finite type over a
Noetherian ring is constructible. If `S` is a flat `R`-algebra of finite presentation such that
`S ⊗[R] κ(p)` is geometrically integral over `κ(p)` for every prime `p`, then `S` is a projective
`R`-module. -/
theorem projective_of_geometricallyIntegral_fibres_of_isConstructible
    (hConstr : ∀ (R₀ S₀ : Type u) [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
      [IsNoetherianRing R₀] [Algebra.FiniteType R₀ S₀] [Module.Flat R₀ S₀],
      IsConstructible (geometricallyIntegralFibreLocus R₀ S₀))
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    (h : ∀ (p : Ideal R) [p.IsPrime],
      letI : Algebra p.ResidueField (S ⊗[R] p.ResidueField) :=
        Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyIntegral p.ResidueField (S ⊗[R] p.ResidueField)) :
    Module.Projective R S :=
  have := geometricallyIntegral_algebraMap_iff_residueField.mpr h
  projective_of_flat_of_geometricallyIntegral_of_isConstructible hConstr

end Algebra

end
