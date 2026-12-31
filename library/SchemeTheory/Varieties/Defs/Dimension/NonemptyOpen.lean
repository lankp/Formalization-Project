/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/NonemptyOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.LocalDimension
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Dimension.LocalKrullDim

/-!
# Dimension of a nonempty open subscheme

Let `X` be an irreducible scheme locally of finite type over a field. Every nonempty open subset of
`X` has the same Krull dimension as `X`, and `X` has this dimension at each of its points.

## Main results

* `AlgebraicGeometry.exists_isOpenImmersion_Spec_finiteType`: a scheme locally of finite type over a
  field is covered by the spectra of algebras of finite type.
* `AlgebraicGeometry.topologicalKrullDim_eq_of_isOpen`: the dimension of `X` is that of each
  nonempty open subset.
* `AlgebraicGeometry.topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible`: the dimension of
  `X` is its dimension at each point.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Each point of a scheme locally of finite type over a field `k` lies in an affine open that is
the spectrum of a `k`-algebra of finite type. -/
theorem exists_isOpenImmersion_Spec_finiteType {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    ∃ (R : CommRingCat.{u}) (φ : .of k ⟶ R) (i : Spec R ⟶ X) (y : Spec R),
      IsOpenImmersion i ∧ φ.hom.FiniteType ∧ i ≫ f = Spec.map φ ∧ i y = x := by
  obtain ⟨R, i, hi, y, hy⟩ := X.exists_Spec_apply_eq x
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (i ≫ f)
  have : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstance
  exact ⟨R, φ, i, y, hi, HasRingHomProperty.Spec_iff.mp this, hφ.symm, hy⟩

/-- If the spectrum of an algebra of finite type over a field is irreducible, then it has the same
dimension at each of its points. -/
private theorem topologicalKrullDimAt_primeSpectrum_eq (k : Type u) [Field k] {R : Type u}
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IrreducibleSpace (PrimeSpectrum R)]
    (y : PrimeSpectrum R) :
    topologicalKrullDimAt (PrimeSpectrum R) y = topologicalKrullDim (PrimeSpectrum R) := by
  have hy : {Z ∈ irreducibleComponents (PrimeSpectrum R) | y ∈ Z} = {Set.univ} := by
    ext Z
    simp only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      and_iff_left_iff_imp]
    rintro rfl
    exact Set.mem_univ y
  rw [(PrimeSpectrum.topologicalKrullDimAt_eq_iSup_irreducibleComponents_and_eq_iInf_height k y).1,
    hy, iSup_singleton]
  exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq

/-- Let `X` be an irreducible scheme over a field and `Spec R` an affine open of `X` that is of
finite type over the field. The dimension of `X` at each point of `Spec R` is that of `Spec R`. -/
@[sga "3 VIB 1.5" "partial"]
private theorem topologicalKrullDimAt_eq_topologicalKrullDim_Spec {k : Type u} [Field k]
    {X : Scheme.{u}} [IrreducibleSpace X] {R : CommRingCat.{u}} (φ : .of k ⟶ R)
    (hφ : φ.hom.FiniteType) (i : Spec R ⟶ X) [IsOpenImmersion i] (y : Spec R) :
    topologicalKrullDimAt X (i y) = topologicalKrullDim (Spec R) := by
  let _ : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hφ
  have : Nonempty (Spec R) := ⟨y⟩
  have : IrreducibleSpace (PrimeSpectrum R) := i.isOpenEmbedding.irreducibleSpace
  exact (i.isOpenEmbedding.topologicalKrullDimAt_eq y).trans
    (topologicalKrullDimAt_primeSpectrum_eq k y)

/-- An irreducible scheme locally of finite type over a field has the same dimension at any two
points. -/
@[sga "3 VIB 1.5" "special case"]
private theorem topologicalKrullDimAt_eq_topologicalKrullDimAt {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IrreducibleSpace X]
    (x x' : X) : topologicalKrullDimAt X x = topologicalKrullDimAt X x' := by
  obtain ⟨R, φ, i, y, _, hφ, -, rfl⟩ := exists_isOpenImmersion_Spec_finiteType f x
  obtain ⟨S, ψ, j, z, _, hψ, -, rfl⟩ := exists_isOpenImmersion_Spec_finiteType f x'
  obtain ⟨_, ⟨a, rfl⟩, b, hb⟩ := nonempty_preirreducible_inter
    i.isOpenEmbedding.isOpen_range j.isOpenEmbedding.isOpen_range ⟨_, y, rfl⟩ ⟨_, z, rfl⟩
  rw [topologicalKrullDimAt_eq_topologicalKrullDim_Spec φ hφ i y,
    ← topologicalKrullDimAt_eq_topologicalKrullDim_Spec φ hφ i a, ← hb,
    topologicalKrullDimAt_eq_topologicalKrullDim_Spec ψ hψ j b,
    topologicalKrullDimAt_eq_topologicalKrullDim_Spec ψ hψ j z]

/-- A nonempty open subset of an irreducible scheme locally of finite type over a field has the
same Krull dimension as the whole scheme. -/
@[stacks 0A21 "dimension_nonempty_open", sga "3 VIB 1.5" "more general"]
theorem topologicalKrullDim_eq_of_isOpen
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IrreducibleSpace X] (U : Set X) (hU : IsOpen U)
    (hne : U.Nonempty) :
    topologicalKrullDim X = topologicalKrullDim U := by
  obtain ⟨x, hx⟩ := hne
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt X,
    topologicalKrullDim_eq_iSup_topologicalKrullDimAt U]
  simp_rw [← hU.isOpenEmbedding_subtypeVal.topologicalKrullDimAt_eq,
    topologicalKrullDimAt_eq_topologicalKrullDimAt f _ x, iSup_const]

/-- The dimension of an irreducible scheme locally of finite type over a field equals its
dimension at every point. -/
@[stacks 0A21 "dimension_at_point_irreducible"]
theorem topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IrreducibleSpace X] (x : X) :
    topologicalKrullDim X = topologicalKrullDimAt X x := by
  obtain ⟨⟨U, hxU, hU, hdim⟩, _⟩ := topologicalKrullDimAt_isLeast X x
  exact (topologicalKrullDim_eq_of_isOpen k X f U hU ⟨x, hxU⟩).trans hdim.symm

end AlgebraicGeometry

end
