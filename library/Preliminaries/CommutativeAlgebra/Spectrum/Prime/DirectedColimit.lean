/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Prime/DirectedColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Preliminaries.CommutativeAlgebra.MvPolynomial.DirectedColimit

/-!
# Constructible sets over a directed colimit of rings

Let `(G i)` be a directed system of rings with colimit `A`.

## Main results

* `PrimeSpectrum.BasicConstructibleSetData.toSet_eq_empty_iff`: `V(g₁, …, gₙ) ∖ V(f)` is empty if
  and only if `f` lies in the radical of `(g₁, …, gₙ)`.
* `PrimeSpectrum.exists_ge_preimage_eq_empty_of_isConstructible_of_directed`: a constructible subset
  of `Spec (G i)` with empty preimage in `Spec A` has empty preimage in `Spec (G j)` for some
  `j ≥ i`.
* `PrimeSpectrum.mem_range_comap_tensorProduct_of_mem_range_comap`: the image of a base change of
  `Spec S → Spec R` is the preimage of its image.
* `PrimeSpectrum.exists_ge_surjective_comap_tensorProduct_of_directed`: surjectivity on spectra
  descends to a stage, for a ring map of finite presentation.

## References

* [Stacks Project, Tag 07RR](https://stacks.math.columbia.edu/tag/07RR)
* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
-/

@[expose] public section

universe u v w

open TensorProduct

namespace PrimeSpectrum

/-! ### Emptiness of a basic constructible set -/

/-- The basic constructible set of a tuple `(f, g₁, …, gₙ)` is `V(g₁, …, gₙ) ∖ V(f)`, which is empty
if and only if every prime containing `g₁, …, gₙ` contains `f`, that is, when `f` lies in the
radical of the ideal they generate. -/
theorem BasicConstructibleSetData.toSet_eq_empty_iff {R : Type u} [CommRing R]
    (C : BasicConstructibleSetData R) :
    C.toSet = ∅ ↔ C.f ∈ (Ideal.span (Set.range C.g)).radical := by
  rw [BasicConstructibleSetData.toSet, Set.sdiff_eq_empty, ← zeroLocus_span (Set.range C.g),
    ← zeroLocus_span {C.f}, zeroLocus_subset_zeroLocus_iff, Ideal.span_le,
    Set.singleton_subset_iff, SetLike.mem_coe]

/-! ### Descending emptiness along a directed colimit -/

variable {ι : Type u} [Preorder ι] {G : ι → Type v} [∀ i, CommRing (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} {A : Type w} [CommRing A] {φ : ∀ i, G i →+* A}

/-- Let `A` be the colimit of a directed system `(G i)` of rings. If a constructible subset of
`Spec (G i)` has empty preimage in `Spec A`, then it has empty preimage in `Spec (G j)` for some
`j ≥ i`. See also [EGA, IV 8.3.3]. -/
theorem exists_ge_preimage_eq_empty_of_isConstructible_of_directed [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h]
    (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) = φ i x)
    (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0)
    {i : ι} {Z : Set (PrimeSpectrum (G i))} (hZ : Topology.IsConstructible Z)
    (hempty : comap (φ i) ⁻¹' Z = ∅) :
    ∃ (j : ι) (h : i ≤ j), comap (f i j h) ⁻¹' Z = ∅ := by
  classical
  have : Nonempty ι := ⟨i⟩
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.mpr hZ
  -- At the colimit every basic piece of the data is empty, so its defining element is in the
  -- radical of its defining ideal.
  have hbasic : ∀ C ∈ S, ∃ (j : ι) (h : i ≤ j), (C.map (f i j h)).toSet = ∅ := by
    intro C hC
    have h0 : (C.map (φ i)).toSet = ∅ := by
      rw [← Set.subset_empty_iff, ← hempty]
      refine Set.Subset.trans ?_ (Set.preimage_mono (Set.subset_biUnion_of_mem hC))
      rw [BasicConstructibleSetData.toSet_map]
    rw [BasicConstructibleSetData.toSet_eq_empty_iff] at h0
    obtain ⟨j, hij, hj⟩ := Ring.exists_ge_mem_radical_span_range_of_directed hφ hsurj hzero
      C.g C.f h0
    exact ⟨j, hij, by rw [BasicConstructibleSetData.toSet_eq_empty_iff]; exact hj⟩
  -- Choose a single stage dominating the finitely many stages so obtained.
  choose! jj hjj hjj' using hbasic
  obtain ⟨m, hm⟩ := Finset.exists_le (insert i (S.image jj))
  have him : i ≤ m := hm i (Finset.mem_insert_self _ _)
  refine ⟨m, him, ?_⟩
  rw [ConstructibleSetData.toSet]
  simp only [Set.preimage_iUnion]
  refine Set.iUnion_eq_empty.mpr fun C ↦ Set.iUnion_eq_empty.mpr fun hC ↦ ?_
  have hjm : jj C ≤ m := hm (jj C) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem jj hC))
  -- The data at stage `m` is the image of the data at stage `jj C`, so its set is empty too.
  rw [← BasicConstructibleSetData.toSet_map,
    show f i m him = (f (jj C) m hjm).comp (f i (jj C) (hjj C hC)) from
      RingHom.ext fun x ↦ (DirectedSystem.map_map' f (hjj C hC) hjm x).symm,
    BasicConstructibleSetData.map_comp, BasicConstructibleSetData.toSet_map, hjj' C hC,
    Set.preimage_empty]

/-! ### Descending surjectivity on spectra -/

/-- Let `A` be the colimit of a directed system `(G i)` of rings, let `ψ : G i → C` be of finite
presentation, and let `A → D ← C` agree on `G i`. If `Spec D → Spec A` is surjective, then for some
`j ≥ i` the image of `Spec (G j)` in `Spec (G i)` lies in that of `Spec C`. -/
theorem exists_ge_range_comap_subset_range_comap_of_directed [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h]
    (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) = φ i x)
    (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0)
    {i : ι} {C : Type*} [CommRing C] {ψ : G i →+* C} (hψ : ψ.FinitePresentation)
    {D : Type*} [CommRing D] (χ : A →+* D) (θ : C →+* D)
    (hcomm : χ.comp (φ i) = θ.comp ψ)
    (hD : Function.Surjective (comap χ)) :
    ∃ (j : ι) (h : i ≤ j),
      Set.range (comap (f i j h)) ⊆ Set.range (comap ψ) := by
  have hc : Topology.IsConstructible ((Set.range (comap ψ))ᶜ) :=
    (isConstructible_range_comap hψ).compl
  have hempty : comap (φ i) ⁻¹' (Set.range (comap ψ))ᶜ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hp ?_
    obtain ⟨r, rfl⟩ := hD p
    exact ⟨comap θ r, by
      rw [← comap_comp_apply, ← comap_comp_apply, ← hcomm]⟩
  obtain ⟨j, hij, hj⟩ :=
    exists_ge_preimage_eq_empty_of_isConstructible_of_directed hφ hsurj hzero hc hempty
  refine ⟨j, hij, fun p hp ↦ ?_⟩
  by_contra hnot
  obtain ⟨q, rfl⟩ := hp
  exact absurd (show q ∈ comap (f i j hij) ⁻¹' (Set.range (comap ψ))ᶜ from hnot)
    (hj ▸ Set.notMem_empty q)

/-! ### The image of a base change is the preimage of the image -/

omit [Preorder ι] in
/-- If `Spec B → Spec R` is surjective and `B` and `B'` are isomorphic as `R`-algebras, then
`Spec B' → Spec R` is surjective. -/
theorem surjective_comap_algebraMap_of_algEquiv {R B B' : Type*} [CommRing R] [CommRing B]
    [CommRing B'] [Algebra R B] [Algebra R B'] (e : B ≃ₐ[R] B')
    (h : Function.Surjective (comap (algebraMap R B))) :
    Function.Surjective (comap (algebraMap R B')) := by
  intro p
  obtain ⟨x, hx⟩ := h p
  refine ⟨comap (e.symm : B' →+* B) x, ?_⟩
  rw [← comap_comp_apply, show ((e.symm : B' →+* B).comp (algebraMap R B')) = algebraMap R B from
    RingHom.ext fun r ↦ by simp]
  exact hx

omit [Preorder ι] in
/-- If the image in `Spec R` of a prime `q` of `T` lies in the image of `Spec S`, then `q` lies in
the image of `Spec (T ⊗[R] S)`. -/
theorem mem_range_comap_tensorProduct_of_mem_range_comap {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (q : PrimeSpectrum T)
    (hq : comap (algebraMap R T) q ∈ Set.range (comap (algebraMap R S))) :
    q ∈ Set.range (comap (algebraMap T (T ⊗[R] S))) := by
  classical
  set p := comap (algebraMap R T) q with hp
  rw [← PrimeSpectrum.nontrivial_iff_mem_rangeComap] at hq ⊢
  have hf : p.asIdeal = q.asIdeal.comap (algebraMap R T) := by rw [hp, comap_asIdeal]
  -- The residue field of `q` is an extension of the residue field of `p`, over `R`.
  let e : p.asIdeal.ResidueField →ₐ[R] q.asIdeal.ResidueField :=
    Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R T) hf
  let _ : Algebra p.asIdeal.ResidueField q.asIdeal.ResidueField := e.toRingHom.toAlgebra
  have _ : IsScalarTower R p.asIdeal.ResidueField q.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  -- An extension of fields is free, hence faithfully flat.
  have _ : Module.Free p.asIdeal.ResidueField q.asIdeal.ResidueField :=
    Module.Free.of_divisionRing _ _
  have _ : Module.FaithfullyFlat p.asIdeal.ResidueField q.asIdeal.ResidueField := inferInstance
  have _ := hq
  -- `κ(q) ⊗[T] (T ⊗[R] S) ≅ κ(q) ⊗[R] S ≅ κ(q) ⊗[κ(p)] (κ(p) ⊗[R] S)`.
  have e₁ := (Algebra.TensorProduct.cancelBaseChange R T T q.asIdeal.ResidueField S).toEquiv
  have e₂ := (Algebra.TensorProduct.cancelBaseChange R p.asIdeal.ResidueField
    p.asIdeal.ResidueField q.asIdeal.ResidueField S).toEquiv
  rw [e₁.nontrivial_congr, ← e₂.nontrivial_congr]
  infer_instance

/-- Let `A` be the colimit of a directed system `(G i)` of rings, let `C` be a `G i`-algebra of
finite presentation, and let `A → D ← C` agree on `G i`. If `Spec D → Spec A` is surjective, then
`Spec (G j ⊗_{G i} C) → Spec (G j)` is surjective for some `j ≥ i`. -/
theorem exists_ge_surjective_comap_tensorProduct_of_directed [IsDirectedOrder ι]
    [DirectedSystem G fun i j h ↦ f i j h]
    (hφ : ∀ i j (h : i ≤ j) (x : G i), φ j (f i j h x) = φ i x)
    (hsurj : ∀ a : A, ∃ (i : ι) (x : G i), φ i x = a)
    (hzero : ∀ (i : ι) (x : G i), φ i x = 0 → ∃ (j : ι) (h : i ≤ j), f i j h x = 0)
    {i : ι} {C : Type*} [CommRing C] [Algebra (G i) C]
    (hC : (algebraMap (G i) C).FinitePresentation)
    {D : Type*} [CommRing D] (χ : A →+* D) (θ : C →+* D)
    (hcomm : χ.comp (φ i) = θ.comp (algebraMap (G i) C))
    (hD : Function.Surjective (comap χ)) :
    ∃ (j : ι) (h : i ≤ j),
      letI := (f i j h).toAlgebra
      Function.Surjective (comap (algebraMap (G j) (G j ⊗[G i] C))) := by
  obtain ⟨j, hij, hsub⟩ :=
    exists_ge_range_comap_subset_range_comap_of_directed hφ hsurj hzero hC χ θ hcomm hD
  refine ⟨j, hij, ?_⟩
  let _ := (f i j hij).toAlgebra
  intro q
  refine mem_range_comap_tensorProduct_of_mem_range_comap q ?_
  rw [RingHom.algebraMap_toAlgebra]
  exact hsub ⟨q, rfl⟩

end PrimeSpectrum
