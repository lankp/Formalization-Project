/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/GeometricIrreducibleComponents/OrbitDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometric.IrreducibleComponentsBaseChange
public import SchemeTheory.Varieties.GeometricIrreducibleComponents.FiniteExtension

/-!
# The Galois orbits of geometric irreducible components

Let `K` be a separable closure of a field `k` and let `X` be locally of finite type over `k`.  The
irreducible components of `X_K` have finite Galois orbits, and the inverse image in `X_K` of an
irreducible component of `X` is the union of one orbit.

## Main results

* `AlgebraicGeometry.finite_range_galoisAction_of_stabilizing`
* `AlgebraicGeometry.preimage_image_fst_eq_iUnion_galoisAction`
* `AlgebraicGeometry.exists_finite_single_orbit_decomposition`

## References

* [Stacks Project, Tag 04KZ](https://stacks.math.columbia.edu/tag/04KZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- If an irreducible component of `X_K` is fixed by the automorphisms of `K` over a finite
extension of `k` in `K`, then its Galois orbit is finite. -/
theorem finite_range_galoisAction_of_stabilizing
    {k K : Type u} [Field k] [Field K] [Algebra k K] (X : Over (Spec (.of k)))
    (Z : (galoisActionOnGeometricIrreducibleComponents k K X).V)
    (E : IntermediateField k K) [FiniteDimensional k E]
    (hfix : ∀ σ : K ≃ₐ[k] K, (∀ x : E, σ x = x) →
      ConcreteCategory.hom
        ((galoisActionOnGeometricIrreducibleComponents k K X).ρ (MulOpposite.op σ)).asHom Z = Z) :
    (Set.range fun σ : MulOpposite (K ≃ₐ[k] K) ↦
      ConcreteCategory.hom
        ((galoisActionOnGeometricIrreducibleComponents k K X).ρ σ).asHom Z).Finite := by
  let _ : MulAction (MulOpposite (K ≃ₐ[k] K))
      (galoisActionOnGeometricIrreducibleComponents k K X).V :=
    Action.instMulAction (galoisActionOnGeometricIrreducibleComponents k K X)
  let r (σ : MulOpposite (K ≃ₐ[k] K)) : E →ₐ[k] K := σ.unop.symm.toAlgHom.comp E.val
  have hfactors : (fun σ : MulOpposite (K ≃ₐ[k] K) ↦ σ • Z).FactorsThrough r := by
    intro σ τ hστ
    have hstab : (σ⁻¹ * τ) • Z = Z := hfix (σ⁻¹ * τ).unop fun x ↦
      (congrArg τ.unop (DFunLike.congr_fun hστ x)).trans (τ.unop.apply_symm_apply x)
    rw [mul_smul, inv_smul_eq_iff] at hstab
    exact hstab.symm
  have : Nonempty (galoisActionOnGeometricIrreducibleComponents k K X).V := ⟨Z⟩
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp hfactors
  change (Set.range fun σ : MulOpposite (K ≃ₐ[k] K) ↦ σ • Z).Finite
  rw [hg]
  exact (Set.finite_range g).subset (Set.range_comp_subset_range r g)

/-- Let `K/k` be a Galois extension.  For an irreducible component `Z` of `X_K`, the inverse image
of the image of `Z` in `X` is the union of the Galois orbit of `Z`. -/
theorem preimage_image_fst_eq_iUnion_galoisAction
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K] (X : Over (Spec (.of k)))
    (Z : (galoisActionOnGeometricIrreducibleComponents k K X).V) :
    (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base ⁻¹'
        ((pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base '' Z.1) =
      ⋃ σ : MulOpposite (K ≃ₐ[k] K),
        (ConcreteCategory.hom
          ((galoisActionOnGeometricIrreducibleComponents k K X).ρ σ).asHom Z).1 := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨σ, rfl⟩ := exists_galoisBaseChangeMap_apply_eq k K X.left X.hom z x hzx
    exact Set.mem_iUnion.mpr ⟨MulOpposite.op σ, z, hz, rfl⟩
  · intro hx
    obtain ⟨σ, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨z, hz, congr($(galoisBaseChangeMap_fst k K X.left X.hom σ.unop) z).symm⟩

/-- **Stacks Project, Tag 04KZ.** Let `K` be a separable closure of `k` and let `X` be locally of
finite type over `k`.  The inverse image in `X_K` of an irreducible component of `X` is a finite
union of irreducible components that form a single Galois orbit. -/
@[stacks 04KZ "finite_single_orbit_decomposition"]
theorem exists_finite_single_orbit_decomposition
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (T : irreducibleComponents X.left) :
    ∃ s : Finset (galoisActionOnGeometricIrreducibleComponents k K X).V,
      s.Nonempty ∧
        ((pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base ⁻¹'
              (T : Set X.left) =
            ⋃ Z ∈ s, Z.1) ∧
          ∀ Z ∈ s, ∀ Z' ∈ s,
            ∃ σ : MulOpposite (K ≃ₐ[k] K),
              ConcreteCategory.hom
                  ((galoisActionOnGeometricIrreducibleComponents k K X).ρ σ).asHom Z = Z' := by
  classical
  let A := galoisActionOnGeometricIrreducibleComponents k K X
  let _ : MulAction (MulOpposite (K ≃ₐ[k] K)) A.V := Action.instMulAction A
  obtain ⟨Z₀, hZ₀, hZT⟩ := surjOn_irreducibleComponents_baseChange k K X.left X.hom T.2
  let Z : A.V := ⟨Z₀, hZ₀⟩
  obtain ⟨E, _, hfix⟩ := exists_finite_subextension_stabilizing_irreducible_component X Z
  have horbit := finite_range_galoisAction_of_stabilizing X Z E hfix
  have hone : (1 : MulOpposite (K ≃ₐ[k] K)) • Z = Z := one_smul _ Z
  refine ⟨horbit.toFinset, ⟨Z, horbit.mem_toFinset.mpr ⟨1, hone⟩⟩, ?_, ?_⟩
  · refine (congrArg _ hZT.symm).trans ((preimage_image_fst_eq_iUnion_galoisAction X Z).trans ?_)
    ext
    simp
  · intro W hW W' hW'
    obtain ⟨σ, rfl⟩ := horbit.mem_toFinset.mp hW
    obtain ⟨τ, rfl⟩ := horbit.mem_toFinset.mp hW'
    refine ⟨τ * σ⁻¹, ?_⟩
    change (τ * σ⁻¹) • (σ • Z) = τ • Z
    rw [mul_smul, inv_smul_smul]

end AlgebraicGeometry
