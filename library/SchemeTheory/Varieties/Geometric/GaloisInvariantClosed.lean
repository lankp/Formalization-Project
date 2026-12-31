/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/GaloisInvariantClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Invariant.Profinite
public import Preliminaries.Tags.StacksAttribute

/-!
# Descent of Galois-invariant closed subsets

Let `K/k` be a Galois extension of fields and let `X` be a scheme over `k`.  The Galois group acts
on `X_K = X ×_{Spec k} Spec K`, and a closed subset of `X_K` that is stable under the action is the
inverse image of a closed subset of `X`.

## Main definitions

* `AlgebraicGeometry.galoisBaseChangeMap`: the endomorphism of `X_K` given by an automorphism of
  `K` over `k`.
* `AlgebraicGeometry.tensorGaloisAut`: the automorphism of `A ⊗[k] K` given by an automorphism of
  `K` over `k`.
* `AlgebraicGeometry.fieldBaseChangeMap`: the morphism `Y_K ⟶ X_K` given by a morphism `Y ⟶ X` over
  `k`.

## Main results

* `AlgebraicGeometry.exists_closed_subset_with_preimage_eq_of_galois_invariant`
* `AlgebraicGeometry.exists_galoisBaseChangeMap_apply_eq`: the Galois group acts transitively on the
  fibres of `X_K ⟶ X`.
* `AlgebraicGeometry.galoisBaseChangeMap_pullbackSpecIso`: for `X = Spec A`, the endomorphism of
  `X_K` is the spectrum of the automorphism of `A ⊗[k] K`.

## References

* [Stacks Project, Tag 038B](https://stacks.math.columbia.edu/tag/038B)
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The endomorphism of `X ×_{Spec k} Spec K` given by an automorphism of `K` over `k`. -/
noncomputable def galoisBaseChangeMap
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (σ : K ≃ₐ[k] K) :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  pullback.map f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    f (Spec.map (CommRingCat.ofHom (algebraMap k K))) (𝟙 X)
    (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)) (𝟙 _)
    (by simp) (by
      have h : (CommRingCat.ofHom (algebraMap k K)) ≫
          CommRingCat.ofHom σ.toRingEquiv.toRingHom =
          CommRingCat.ofHom (algebraMap k K) := by
        ext x
        exact σ.commutes x
      rw [Category.comp_id, ← Spec.map_comp, h])

/-- The endomorphism of `X_K` given by an automorphism of `K` is a morphism over `X`. -/
theorem galoisBaseChangeMap_fst
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (σ : K ≃ₐ[k] K) :
    galoisBaseChangeMap k K X f σ ≫
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  dsimp only [galoisBaseChangeMap, pullback.map]
  rw [pullback.lift_fst, Category.comp_id]

/-- The endomorphism of `X_K` given by an automorphism `σ` of `K` lies over the endomorphism of
`Spec K` given by `σ`. -/
theorem galoisBaseChangeMap_snd
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (σ : K ≃ₐ[k] K) :
    galoisBaseChangeMap k K X f σ ≫
        pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫
        Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) := by
  dsimp only [galoisBaseChangeMap, pullback.map]
  exact pullback.lift_snd _ _ _

section Orbits

open scoped TensorProduct Pointwise

/-- For a Galois extension `K/k`, the projection `X_K ⟶ X` is a closed map. -/
private theorem galoisBaseChangeProjection_isClosedMap
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) :
    IsClosedMap
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr Algebra.IsAlgebraic.isIntegral)
  exact Scheme.Hom.isClosedMap _

/-- Let `q : Y → X` be a map and let `g a` be a family of maps `Y → Y` such that any two points of a
fibre of `q` are related by some `g a`.  A subset `T` of `Y` with `(g a)⁻¹(T) = T` for all `a` is
the inverse image of its image in `X`. -/
private theorem preimage_image_eq_of_fiber_orbits
    {X Y G : Type*} (q : Y → X) (g : G → Y → Y) (T : Set Y)
    (hstable : ∀ a, (g a) ⁻¹' T = T)
    (horbit : ∀ y z, q y = q z → ∃ a, g a y = z) :
    q ⁻¹' (q '' T) = T := by
  refine (Set.subset_preimage_image q T).antisymm' ?_
  rintro y ⟨z, hz, hyz⟩
  obtain ⟨a, rfl⟩ := horbit y z hyz.symm
  exact hstable a ▸ hz

/-- The automorphism of the `A`-algebra `A ⊗[k] K` given by an automorphism of `K` over `k`. -/
noncomputable def tensorGaloisAut
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (σ : K ≃ₐ[k] K) :
    (A ⊗[k] K) ≃ₐ[A] (A ⊗[k] K) :=
  Algebra.TensorProduct.congr .refl σ

/-- The automorphism of `A ⊗[k] K` given by `σ` is the tensor product of the identity of `A` with
`σ`. -/
theorem tensorGaloisAut_apply
    {k K A : Type u} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (σ : K ≃ₐ[k] K) (x : A ⊗[k] K) :
    tensorGaloisAut k K A σ x = Algebra.TensorProduct.map (AlgHom.id A A) σ x := rfl

/-- The homomorphism from the Galois group of `K/k` to the automorphisms of the `A`-algebra
`A ⊗[k] K`. -/
private noncomputable def tensorGaloisAutHom
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] :
    (K ≃ₐ[k] K) →* ((A ⊗[k] K) ≃ₐ[A] (A ⊗[k] K)) where
  toFun := tensorGaloisAut k K A
  map_one' := Algebra.TensorProduct.congr_refl
  map_mul' σ τ := by
    change Algebra.TensorProduct.congr .refl (τ.trans σ) =
      (Algebra.TensorProduct.congr .refl τ).trans (Algebra.TensorProduct.congr .refl σ)
    convert (Algebra.TensorProduct.congr_trans
      (.refl : A ≃ₐ[A] A) (.refl : A ≃ₐ[A] A) τ σ) using 1
    rfl

/-- The Galois group of `K/k` acts on `A ⊗[k] K` by ring automorphisms. -/
private noncomputable instance tensorGaloisAction
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] : MulSemiringAction (K ≃ₐ[k] K) (A ⊗[k] K) :=
  MulSemiringAction.compHom (A ⊗[k] K) (tensorGaloisAutHom k K A)

/-- The coordinates on `A ⊗[k] K` in a chosen basis of `A` over `k`. -/
private noncomputable def tensorGaloisCoordinates
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] :
    (A ⊗[k] K) ≃ₗ[k] (Module.Free.ChooseBasisIndex k A →₀ K) :=
  TensorProduct.equivFinsuppOfBasisLeft (Module.Free.chooseBasis k A)

/-- The Galois group acts on `A ⊗[k] K` coordinate by coordinate. -/
private theorem tensorGaloisCoordinates_aut
    {k K A : Type u} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (σ : K ≃ₐ[k] K) (x : A ⊗[k] K)
    (i : Module.Free.ChooseBasisIndex k A) :
    tensorGaloisCoordinates k K A (tensorGaloisAut k K A σ x) i =
      σ (tensorGaloisCoordinates k K A x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [tensorGaloisAut_apply, Algebra.TensorProduct.map_tmul,
      tensorGaloisCoordinates, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
    exact (map_smul σ _ b).symm
  | add x y hx hy =>
    simp only [tensorGaloisAut_apply, map_add] at *
    simp only [Finsupp.add_apply, hx, hy, map_add]

/-- The coordinates of `a ⊗ 1` are the images in `K` of the coordinates of `a`. -/
private theorem tensorGaloisCoordinates_includeLeft
    {k K A : Type u} [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (a : A) :
    tensorGaloisCoordinates k K A
      (Algebra.TensorProduct.includeLeft (R := k) (A := A) (B := K) (S := A) a) =
      Finsupp.mapRange (algebraMap k K) (by simp) ((Module.Free.chooseBasis k A).repr a) := by
  ext i
  simp [tensorGaloisCoordinates, Algebra.TensorProduct.includeLeft_apply,
    Algebra.algebraMap_eq_smul_one]

/-- The invariants of the Galois action on `A ⊗[k] K` are the image of `A`. -/
private theorem tensorGalois_invariant
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [IsGalois k K]
    (x : A ⊗[k] K)
    (hx : ∀ σ : K ≃ₐ[k] K, σ • x = x) :
    ∃ a : A, algebraMap A (A ⊗[k] K) a = x := by
  classical
  let b := Module.Free.chooseBasis k A
  let c := tensorGaloisCoordinates k K A x
  have hfixed (i : Module.Free.ChooseBasisIndex k A) (σ : K ≃ₐ[k] K) : σ (c i) = c i :=
    (tensorGaloisCoordinates_aut σ x i).symm.trans
      (congrArg (fun y ↦ tensorGaloisCoordinates k K A y i) (hx σ))
  choose p hp using fun i ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed (c i)).mpr (hfixed i)
  let d : Module.Free.ChooseBasisIndex k A →₀ k :=
    Finsupp.onFinset c.support p fun i hi ↦ by simpa [← hp i] using hi
  refine ⟨b.repr.symm d, (tensorGaloisCoordinates k K A).injective ?_⟩
  refine (tensorGaloisCoordinates_includeLeft (K := K) (b.repr.symm d)).trans ?_
  ext i
  simp [b, d, hp, c]

/-- The Galois group acts on `A ⊗[k] K` by `A`-linear maps. -/
private instance tensorGaloisSMulCommClass
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] : SMulCommClass (K ≃ₐ[k] K) A (A ⊗[k] K) where
  smul_comm σ := map_smul (tensorGaloisAut k K A σ)

/-- The Galois group with its Krull topology acts continuously on the discrete ring `A ⊗[k] K`. -/
private theorem tensorGaloisContinuousSMul
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [IsGalois k K]
    [TopologicalSpace (A ⊗[k] K)] [DiscreteTopology (A ⊗[k] K)] :
    ContinuousSMul (K ≃ₐ[k] K) (A ⊗[k] K) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  classical
  let c := tensorGaloisCoordinates k K A x
  let S : Set K := c.support.image c
  let E : IntermediateField k K := IntermediateField.adjoin k S
  have : Finite S := Finset.finite_toSet _
  have : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin fun a _ ↦
      Algebra.IsAlgebraic.isIntegral.isIntegral a
  apply Subgroup.isOpen_mono ?_ E.fixingSubgroup_isOpen
  intro σ hσ
  refine MulAction.mem_stabilizer_iff.mpr ((tensorGaloisCoordinates k K A).injective ?_)
  ext i
  refine (tensorGaloisCoordinates_aut σ x i).trans ?_
  by_cases hi : i ∈ c.support
  · exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ (c i)
      (IntermediateField.subset_adjoin k S (Finset.mem_image_of_mem c hi))
  · rw [Finsupp.notMem_support_iff.mp hi, map_zero]

/-- The Galois group acts transitively on the primes of `A ⊗[k] K` over a given prime of `A`. -/
private theorem exists_comap_tensorGaloisAut_eq
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] [IsGalois k K]
    (p q : PrimeSpectrum (A ⊗[k] K)) (hpq : p.asIdeal.under A = q.asIdeal.under A) :
    ∃ σ : K ≃ₐ[k] K,
      PrimeSpectrum.comap (tensorGaloisAut k K A σ).toRingEquiv.toRingHom p = q := by
  let _ : TopologicalSpace (A ⊗[k] K) := ⊥
  have : DiscreteTopology (A ⊗[k] K) := ⟨rfl⟩
  have := tensorGaloisContinuousSMul k K A
  have : Algebra.IsInvariant A (A ⊗[k] K) (K ≃ₐ[k] K) := ⟨tensorGalois_invariant k K A⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[k] K, q.asIdeal = σ • p.asIdeal :=
    Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite p.asIdeal q.asIdeal hpq
  rw [Ideal.pointwise_smul_eq_comap] at hσ
  exact ⟨σ.symm, PrimeSpectrum.ext hσ.symm⟩

/-- The Galois group fixes the image of `A` in `A ⊗[k] K`. -/
private theorem includeLeft_comp_tensorGaloisAut
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (σ : K ≃ₐ[k] K) :
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := K)) ≫
        CommRingCat.ofHom (tensorGaloisAut k K A σ).toRingEquiv.toRingHom =
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := K)) := by
  apply CommRingCat.hom_ext
  ext x
  exact (tensorGaloisAut k K A σ).commutes x

/-- The map `K → A ⊗[k] K` is equivariant for the Galois group. -/
private theorem includeRight_comp_tensorGaloisAut
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (σ : K ≃ₐ[k] K) :
    CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := K))) ≫
        CommRingCat.ofHom (tensorGaloisAut k K A σ).toRingEquiv.toRingHom =
      CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫
        CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := K))) := by
  apply CommRingCat.hom_ext
  ext x
  exact Algebra.TensorProduct.map_tmul (AlgHom.id A A) (σ : K →ₐ[k] K) 1 x

/-- Compatibility of `galoisBaseChangeMap_pullbackSpecIso` with the projection to `Spec A`. -/
private theorem galoisBaseChangeMap_pullbackSpecIso_fst
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (σ : K ≃ₐ[k] K) :
    galoisBaseChangeMap k K (Spec (.of A))
          (Spec.map (CommRingCat.ofHom (algebraMap k A))) σ ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A)))
          (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      ((pullbackSpecIso k A K).hom ≫
          Spec.map (CommRingCat.ofHom
            (tensorGaloisAut k K A σ).toRingEquiv.toRingHom) ≫
          (pullbackSpecIso k A K).inv) ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A)))
          (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  rw [galoisBaseChangeMap_fst, Category.assoc, Category.assoc, pullbackSpecIso_inv_fst,
    ← Spec.map_comp, includeLeft_comp_tensorGaloisAut, pullbackSpecIso_hom_fst]

/-- Compatibility of `galoisBaseChangeMap_pullbackSpecIso` with the projection to `Spec K`. -/
private theorem galoisBaseChangeMap_pullbackSpecIso_snd
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (σ : K ≃ₐ[k] K) :
    galoisBaseChangeMap k K (Spec (.of A))
          (Spec.map (CommRingCat.ofHom (algebraMap k A))) σ ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
          (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      ((pullbackSpecIso k A K).hom ≫
          Spec.map (CommRingCat.ofHom
            (tensorGaloisAut k K A σ).toRingEquiv.toRingHom) ≫
          (pullbackSpecIso k A K).inv) ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
          (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  rw [galoisBaseChangeMap_snd, Category.assoc, Category.assoc, pullbackSpecIso_inv_snd,
    ← Spec.map_comp, includeRight_comp_tensorGaloisAut, Spec.map_comp, ← Category.assoc,
    pullbackSpecIso_hom_snd]

/-- Under the isomorphism `Spec A ×_{Spec k} Spec K ≅ Spec (A ⊗[k] K)`, the endomorphism given by an
automorphism `σ` of `K` is the spectrum of the automorphism of `A ⊗[k] K` given by `σ`. -/
theorem galoisBaseChangeMap_pullbackSpecIso
    (k K A : Type u) [Field k] [Field K] [CommRing A]
    [Algebra k K] [Algebra k A] (σ : K ≃ₐ[k] K) :
    galoisBaseChangeMap k K (Spec (.of A))
        (Spec.map (CommRingCat.ofHom (algebraMap k A))) σ =
      (pullbackSpecIso k A K).hom ≫
        Spec.map (CommRingCat.ofHom
          (tensorGaloisAut k K A σ).toRingEquiv.toRingHom) ≫
        (pullbackSpecIso k A K).inv :=
  pullback.hom_ext (galoisBaseChangeMap_pullbackSpecIso_fst k K A σ)
    (galoisBaseChangeMap_pullbackSpecIso_snd k K A σ)

/-- Two points of `Spec R ×_{Spec k} Spec K` with the same image in `Spec R` are in one orbit of the
Galois group. -/
private theorem galoisBaseChangeMap_Spec_fiber_orbit
    (k K R : Type u) [Field k] [Field K] [CommRing R] [Algebra k K] [Algebra k R]
    [IsGalois k K]
    (y z : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme))
    (hyz : pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R)))
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) y =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R)))
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) z) :
    ∃ σ : K ≃ₐ[k] K, galoisBaseChangeMap k K (Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) σ y = z := by
  let e := pullbackSpecIso k R K
  have hfst (w) : PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom
      (R := k) (A := R) (B := K)) (e.hom w) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R)))
        (Spec.map (CommRingCat.ofHom (algebraMap k K))) w :=
    congr($(pullbackSpecIso_hom_fst k R K) w)
  let p : PrimeSpectrum (R ⊗[k] K) := e.hom y
  let q : PrimeSpectrum (R ⊗[k] K) := e.hom z
  obtain ⟨σ, hσ⟩ := exists_comap_tensorGaloisAut_eq k K R p q
    (congrArg PrimeSpectrum.asIdeal ((hfst y).trans (hyz.trans (hfst z).symm)))
  have hcomm : galoisBaseChangeMap k K _ _ σ ≫ e.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (tensorGaloisAut k K R σ).toRingEquiv.toRingHom) := by
    simp [galoisBaseChangeMap_pullbackSpecIso, e]
  exact ⟨σ, e.hom.isEmbedding.injective (congr($hcomm y).trans hσ)⟩

/-- The morphism `Y ×_{Spec k} Spec K ⟶ X ×_{Spec k} Spec K` given by a morphism `Y ⟶ X` over
`k`. -/
noncomputable def fieldBaseChangeMap
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (f' : Y ⟶ Spec (.of k)) (i : Y ⟶ X)
    (h : f' = i ≫ f) :
    pullback f' (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
  pullback.map f' (Spec.map (CommRingCat.ofHom (algebraMap k K))) f
    (Spec.map (CommRingCat.ofHom (algebraMap k K))) i (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, h]) (by simp)

/-- The morphism `Y_K ⟶ X_K` lies over `Y ⟶ X`. -/
theorem fieldBaseChangeMap_fst
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (f' : Y ⟶ Spec (.of k)) (i : Y ⟶ X)
    (h : f' = i ≫ f) :
    fieldBaseChangeMap k K f f' i h ≫
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) =
      pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫ i :=
  pullback.lift_fst _ _ _

/-- The morphism `Y_K ⟶ X_K` given by a morphism `Y ⟶ X` over `k` is equivariant for the Galois
group. -/
theorem fieldBaseChangeMap_comp_galoisBaseChangeMap
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (f' : Y ⟶ Spec (.of k)) (i : Y ⟶ X)
    (h : f' = i ≫ f) (σ : K ≃ₐ[k] K) :
    fieldBaseChangeMap k K f f' i h ≫ galoisBaseChangeMap k K X f σ =
      galoisBaseChangeMap k K Y f' σ ≫ fieldBaseChangeMap k K f f' i h := by
  apply pullback.hom_ext <;> simp [fieldBaseChangeMap, galoisBaseChangeMap]

/-- The image of `Y_K ⟶ X_K` is the inverse image of the image of `Y ⟶ X`. -/
theorem range_fieldBaseChangeMap
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (f' : Y ⟶ Spec (.of k)) (i : Y ⟶ X)
    (h : f' = i ≫ f) :
    Set.range (fieldBaseChangeMap k K f f' i h) =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⁻¹' Set.range i := by
  rw [fieldBaseChangeMap, Scheme.Pullback.range_map]
  simp

/-- Every point of `X_K` lies in the image of `(Spec R)_K` for an affine open subscheme `Spec R` of
`X`, where `R` is a `k`-algebra. -/
theorem exists_mem_range_fieldBaseChangeMap
    (k K : Type u) [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (y : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
    ∃ (R : CommRingCat.{u}) (_ : Algebra k R) (i : Spec R ⟶ X) (_ : IsOpenImmersion i)
      (h : Spec.map (CommRingCat.ofHom (algebraMap k R)) = i ≫ f),
      y ∈ Set.range (fieldBaseChangeMap k K f _ i h) := by
  obtain ⟨R, i, hi, a, ha⟩ := Scheme.exists_Spec_apply_eq
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) y)
  let _ : Algebra k R := (Spec.preimage (i ≫ f)).hom.toAlgebra
  have h : Spec.map (CommRingCat.ofHom (algebraMap k R)) = i ≫ f := Spec.map_preimage _
  exact ⟨R, inferInstance, i, hi, h, range_fieldBaseChangeMap k K f _ i h ▸ ⟨a, ha⟩⟩

/-- Two points of `X_K` with the same image in `X` are in one orbit of the Galois group. -/
theorem exists_galoisBaseChangeMap_apply_eq
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    (y z : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme))
    (hyz : pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) y =
      pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) z) :
    ∃ σ : K ≃ₐ[k] K,
      galoisBaseChangeMap k K X f σ y = z := by
  obtain ⟨R, _, i, _, h, y, rfl⟩ := exists_mem_range_fieldBaseChangeMap k K f y
  have hfst (w) := congr($(fieldBaseChangeMap_fst k K f _ i h) w)
  obtain ⟨z, rfl⟩ : z ∈ Set.range (fieldBaseChangeMap k K f _ i h) := by
    rw [range_fieldBaseChangeMap, Set.mem_preimage, ← hyz]
    exact ⟨_, (hfst y).symm⟩
  obtain ⟨σ, rfl⟩ := galoisBaseChangeMap_Spec_fiber_orbit k K R y z
    (i.isOpenEmbedding.injective ((hfst y).symm.trans (hyz.trans (hfst z))))
  exact ⟨σ, congr($(fieldBaseChangeMap_comp_galoisBaseChangeMap k K f _ i h σ) y)⟩

end Orbits

/-- **Stacks Project, Tag 038B.** Let `K/k` be a Galois extension and let `X` be a scheme over `k`.
A closed subset of `X_K` that is stable under the Galois group is the inverse image of a closed
subset of `X`. -/
@[stacks 038B]
theorem exists_closed_subset_with_preimage_eq_of_galois_invariant
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    (Tbar : Set (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme))
    (hTbar : IsClosed Tbar)
    (hstable : ∀ σ : K ≃ₐ[k] K,
      (galoisBaseChangeMap k K X f σ) ⁻¹' Tbar = Tbar) :
    ∃ T : Set X, IsClosed T ∧
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ⁻¹' T = Tbar := by
  let q := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  refine ⟨q '' Tbar, (galoisBaseChangeProjection_isClosedMap k K X f) _ hTbar, ?_⟩
  exact preimage_image_eq_of_fiber_orbits q (fun σ y ↦ galoisBaseChangeMap k K X f σ y) Tbar
    hstable (exists_galoisBaseChangeMap_apply_eq k K X f)

end AlgebraicGeometry
