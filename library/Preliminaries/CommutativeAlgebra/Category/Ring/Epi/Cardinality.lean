/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/Ring/Epi/Cardinality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.PicardGroup

/-!
# The cardinality of an epimorphism of rings

## Main results

* `epi_iff_tmul`: a map `R → S` of commutative rings is an epimorphism if and only if
  `g ⊗ 1 = 1 ⊗ g` in `S ⊗[R] S` for all `g : S`.
* `epi_card_le`: if `R → S` is an epimorphism of commutative rings, then `|S| ≤ |R|`.

## References

* [Stacks, Tag 04VY](https://stacks.math.columbia.edu/tag/04VY)
* [Stacks, Tag 04W0](https://stacks.math.columbia.edu/tag/04W0)
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct

/-! ### The tensor-product characterization of an epimorphism -/

/-- The categorical notion of epimorphism of commutative rings is equivalent to the
tensor-product characterization `g ⊗ 1 = 1 ⊗ g` for all `g : S`, where `S` is viewed as an
`R`-algebra via `f`. -/
theorem epi_iff_tmul (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) :
    Epi (CommRingCat.ofHom f) ↔
      (letI := f.toAlgebra; ∀ g : S, (g ⊗ₜ[R] (1 : S) : S ⊗[R] S) = (1 : S) ⊗ₜ[R] g) := by
  let := f.toAlgebra
  have hf : CommRingCat.ofHom (algebraMap R S) = CommRingCat.ofHom f := by
    ext r; rw [RingHom.algebraMap_toAlgebra]
  rw [← hf, CommRingCat.epi_iff_epi, Algebra.isEpi_iff_forall_one_tmul_eq]
  exact forall_congr' fun _ ↦ eq_comm

/-! ### The cardinality bound -/

/-- Let `y : J → N` generate `N` and let `∑_j m_j ⊗ y_j = 0` in `M ⊗_R N`. There are finitely many
`x_i ∈ M` and relations `∑_j a_{i,j} • y_j = 0` with `m_j = ∑_i a_{i,j} • x_i`. -/
theorem equationalCriterion_infinitary
    (R : Type u) [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {J : Type u} (y : J → N)
    (hy : Submodule.span R (Set.range y) = ⊤) (m : J →₀ M)
    (hmn : (m.sum fun j mj ↦ mj ⊗ₜ[R] y j) = 0) :
    ∃ (k : ℕ) (x : Fin k → M) (a : Fin k → (J →₀ R)),
      (∀ j, m j = ∑ i, (a i j) • x i) ∧
      (∀ i, Finsupp.linearCombination R y (a i) = 0) := by
  classical
  let π := Finsupp.linearCombination R y
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hy]
  let e := TensorProduct.finsuppScalarLeft R M J
  have hker : π.rTensor M (e.symm m) = 0 := by
    apply (TensorProduct.comm R N M).injective
    have h : e.symm m = m.sum fun j x ↦ Finsupp.single j 1 ⊗ₜ[R] x := by
      conv_lhs => rw [← m.sum_single, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.finsuppScalarLeft_symm_apply_single ..
    rw [map_zero, ← hmn, h, Finsupp.sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [π]
  obtain ⟨w, hw⟩ := (rTensor_exact M (LinearMap.exact_subtype_ker_map π) hπ _).mp hker
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset w
  let g := s.equivFin
  refine ⟨s.card, fun i ↦ (g.symm i).1.2, fun i ↦ (g.symm i).1.1, fun j ↦ ?_,
    fun i ↦ (g.symm i).1.1.2⟩
  have h := DFunLike.congr_fun (e.eq_symm_apply.mp hw) j
  rw [← h, g.symm.sum_comp (fun p ↦ (p.1.1 : J →₀ R) j • p.1.2),
    Finset.sum_coe_sort s fun p ↦ (p.1 : J →₀ R) j • p.2]
  simp [e, Finsupp.finsetSum_apply]

/-- A factorization `g = ∑ i, ∑ j, X i j • (y i * z j)` such that the entries of `y X` and `X z` lie
in the image of `R` can be made square. -/
private theorem exists_square_factorization {R S I J : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Fintype I] [Fintype J] {g : S} (X : I → J → R) (y : I → S) (z : J → S)
    (U : J → R) (V : I → R) (hg : g = ∑ i, ∑ j, X i j • (y i * z j))
    (hU : ∀ j, algebraMap R S (U j) = ∑ i, X i j • y i)
    (hV : ∀ i, algebraMap R S (V i) = ∑ j, X i j • z j) :
    ∃ (n : ℕ) (X : Matrix (Fin n) (Fin n) R) (y z : Fin n → S) (U V : Fin n → R),
      g = ∑ i, ∑ j, X i j • (y i * z j) ∧ (∀ j, algebraMap R S (U j) = ∑ i, X i j • y i) ∧
        ∀ i, algebraMap R S (V i) = ∑ j, X i j • z j := by
  let e := Fintype.equivFin (I ⊕ J)
  refine ⟨_, fun i j ↦ Sum.elim (fun a ↦ Sum.elim (fun _ ↦ 0) (X a) (e.symm j)) (fun _ ↦ 0)
    (e.symm i), Sum.elim y 0 ∘ e.symm, Sum.elim 0 z ∘ e.symm, Sum.elim 0 U ∘ e.symm,
    Sum.elim V 0 ∘ e.symm, ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · simp [← e.sum_comp, hg]
  · obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [← e.sum_comp, hU]
  · obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [← e.sum_comp, hV]

/-- If `R → S` is an epimorphism, then every `g : S` is `∑ i, ∑ j, X i j • (y i * z j)` for a matrix
`X` over `R` and vectors `y`, `z` over `S` such that the entries of `y X` and `X z` lie in the image
of `R`. -/
theorem Algebra.IsEpi.exists_matrix_factorization (R : Type u) {S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.IsEpi R S] (g : S) :
    ∃ (n : ℕ) (X : Matrix (Fin n) (Fin n) R) (y z : Fin n → S) (U V : Fin n → R),
      g = ∑ i, ∑ j, X i j • (y i * z j) ∧ (∀ j, algebraMap R S (U j) = ∑ i, X i j • y i) ∧
        ∀ i, algebraMap R S (V i) = ∑ j, X i j • z j := by
  classical
  -- the equational criterion for the relation `1 ⊗ g - g ⊗ 1 = 0`
  let v : Option S → S := fun s ↦ s.elim 1 (_root_.id)
  have hv : Submodule.span R (Set.range v) = ⊤ :=
    top_le_iff.mp fun s _ ↦ Submodule.subset_span ⟨some s, rfl⟩
  obtain ⟨k, x, a, hx, ha⟩ := equationalCriterion_infinitary R v hv
    (Finsupp.single none (-g) + Finsupp.single (some g) 1) (by
      rw [Finsupp.sum_add_index' (by simp) (by simp [TensorProduct.add_tmul]),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp [v, TensorProduct.neg_tmul, (Algebra.isEpi_iff_forall_one_tmul_eq R S).mp ‹_› g])
  let K := Finset.univ.biUnion fun i ↦ (a i).some.support
  have hK (i) : ∑ s : K, a i (some s) • (s : S) = -algebraMap R S (a i none) := by
    have h := ha i
    rw [Finsupp.linearCombination_option, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (s := K) _ (Finset.subset_biUnion_of_mem
        (fun i ↦ (a i).some.support) (Finset.mem_univ i)) _ (by simp), ← Finset.sum_coe_sort] at h
    rw [Algebra.algebraMap_eq_smul_one]
    exact (neg_eq_of_add_eq_zero_right h).symm
  refine exists_square_factorization (fun i (s : K) ↦ a i (some s)) x (↑)
    (fun s ↦ if (s : S) = g then 1 else 0) (fun i ↦ -a i none) ?_ (fun s ↦ ?_) fun i ↦ ?_
  · have h := hx none
    simp only [← mul_smul_comm, ← Finset.mul_sum, hK]
    simpa [Algebra.smul_def, mul_comm, neg_eq_iff_eq_neg] using h
  · rw [← hx (some (s : S))]
    simp [Finsupp.single_apply, eq_comm]
  · rw [hK, map_neg]

/-- An element with a factorization `g = ∑ i, ∑ j, X i j • (y i * z j)` is determined by `X`, `y X`
and `X z`. -/
private theorem eq_of_factorization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) R} {U V : Fin n → R} {g g' : S}
    (h : ∃ y z : Fin n → S, g = ∑ i, ∑ j, X i j • (y i * z j) ∧
      (∀ j, algebraMap R S (U j) = ∑ i, X i j • y i) ∧ ∀ i, algebraMap R S (V i) = ∑ j, X i j • z j)
    (h' : ∃ y z : Fin n → S, g' = ∑ i, ∑ j, X i j • (y i * z j) ∧
      (∀ j, algebraMap R S (U j) = ∑ i, X i j • y i) ∧
        ∀ i, algebraMap R S (V i) = ∑ j, X i j • z j) : g = g' := by
  obtain ⟨y, z, rfl, hU, hV⟩ := h
  obtain ⟨y', z', rfl, hU', hV'⟩ := h'
  calc _ = ∑ i, ∑ j, X i j • (y' i * z j) := by
        rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ X i j • (y' i * z j))]
        simp only [← smul_mul_assoc, ← Finset.sum_mul, ← hU, ← hU']
    _ = _ := by simp only [← mul_smul_comm, ← Finset.mul_sum, ← hV, ← hV']

/-- A `k`-linear functional separating `1` from an element outside the image of `algebraMap k A`: if
no `c : k` satisfies `algebraMap k A c = t`, there is `φ : A →ₗ[k] k` with `φ 1 = 0` and
`φ t = 1`. -/
theorem exists_linearMap_one_eq_zero_of_forall_algebraMap_ne (k A : Type u) [Field k]
    [CommRing A] [Algebra k A] [Nontrivial A] {t : A} (ht : ∀ c : k, algebraMap k A c ≠ t) :
    ∃ φ : A →ₗ[k] k, φ 1 = 0 ∧ φ t = 1 := by
  have hnm : t ∉ Submodule.span k {(1 : A)} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    exact ht c (by rwa [Algebra.algebraMap_eq_smul_one])
  obtain ⟨φ, hφ, hφt⟩ :=
    LinearMap.exists_extend_of_notMem (0 : Submodule.span k {(1 : A)} →ₗ[k] k) hnm 1
  exact ⟨φ, by simpa using DFunLike.congr_fun hφ ⟨1, Submodule.mem_span_singleton_self _⟩, hφt⟩

/-- A ring epimorphism `k → A` out of a field `k` is surjective; that it is an epimorphism is stated
as `a ⊗ 1 = 1 ⊗ a` for all `a`. See also [SGA, 3 VIIB 1.3]. -/
theorem surjective_algebraMap_of_tmul_eq (k A : Type u) [Field k] [CommRing A]
    [Algebra k A]
    (hepi : ∀ a : A, (a ⊗ₜ[k] (1 : A) : A ⊗[k] A) = (1 : A) ⊗ₜ[k] a) :
    Function.Surjective (algebraMap k A) := by
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exact fun a ↦ ⟨0, Subsingleton.elim _ _⟩
  · by_contra hns
    obtain ⟨t, ht⟩ : ∃ t : A, ∀ c : k, algebraMap k A c ≠ t := by
      by_contra h; push Not at h; exact hns h
    obtain ⟨φ, hφ1, hφt⟩ := exists_linearMap_one_eq_zero_of_forall_algebraMap_ne k A ht
    have happ := congrArg (TensorProduct.lift ((LinearMap.lsmul k A).comp φ)) (hepi t)
    simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply, hφ1, hφt,
      one_smul, zero_smul] at happ
    exact one_ne_zero happ

/-! ### The finite case: residues modulo the Jacobson radical -/

/-- If `g : A → B` is a ring epimorphism and `I ≤ A` an ideal, then the induced map
`A ⧸ I → B ⧸ (I.map g)` is a ring epimorphism. -/
theorem epi_quotient_baseChange (A B : Type u) [CommRing A] [CommRing B] (g : A →+* B)
    (hg : Epi (CommRingCat.ofHom g)) (I : Ideal A) :
    Epi (CommRingCat.ofHom (Ideal.quotientMap (I.map g) g Ideal.le_comap_map)) := by
  have hqB : Epi (CommRingCat.ofHom (Ideal.Quotient.mk (I.map g))) :=
    ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective
  have hsq : (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
      (CommRingCat.ofHom (Ideal.quotientMap (I.map g) g Ideal.le_comap_map)) =
      (CommRingCat.ofHom g) ≫ (CommRingCat.ofHom (Ideal.Quotient.mk (I.map g))) := by
    ext a
    simp [Ideal.quotientMap_mk]
  exact epi_of_epi_fac hsq

/-- An epimorphism out of an Artinian ring is surjective. -/
theorem surjective_of_epi_of_isArtinianRing (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Epi (CommRingCat.ofHom f)) [IsArtinianRing R] : Function.Surjective f := by
  let := f.toAlgebra
  let N := LinearMap.range (Algebra.linearMap R S)
  -- `S = R + PS` for every prime `P`, as `R ⧸ P → S ⧸ PS` is an epimorphism out of a field
  have hP (P : PrimeSpectrum R) : P.asIdeal • (⊤ : Submodule R (S ⧸ N)) = ⊤ := by
    let : Field (R ⧸ P.asIdeal) := Ideal.Quotient.field _
    let φ := Ideal.quotientMap (P.asIdeal.map f) f Ideal.le_comap_map
    let := φ.toAlgebra
    have hφ := surjective_algebraMap_of_tmul_eq _ _
      ((epi_iff_tmul _ _ φ).mp (epi_quotient_baseChange R S f hf P.asIdeal))
    refine top_le_iff.mp fun q _ ↦ ?_
    obtain ⟨s, rfl⟩ := N.mkQ_surjective q
    obtain ⟨r, hr⟩ := (hφ.comp Ideal.Quotient.mk_surjective) (Ideal.Quotient.mk _ s)
    have hs : s - f r ∈ P.asIdeal • (⊤ : Submodule R S) := by
      rw [Ideal.smul_top_eq_map]
      exact Ideal.Quotient.eq.mp hr.symm
    have h := Submodule.mem_map_of_mem (f := N.mkQ) hs
    have hr₀ : N.mkQ (f r) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr ⟨r, rfl⟩
    rw [Submodule.map_smul'', map_sub, hr₀, sub_zero] at h
    exact Submodule.smul_mono le_rfl le_top h
  have hZ (Z : Multiset (PrimeSpectrum R)) :
      (Z.map PrimeSpectrum.asIdeal).prod • (⊤ : Submodule R (S ⧸ N)) = ⊤ := by
    induction Z using Multiset.induction with
    | empty => simp
    | cons P Z ih => rw [Multiset.map_cons, Multiset.prod_cons, mul_smul, ih, hP]
  -- and a product of primes vanishes
  obtain ⟨Z, hZ₀⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le R (⊥ : Ideal R)
  have h := hZ Z
  rw [le_bot_iff.mp hZ₀, Submodule.bot_smul] at h
  have := (Submodule.subsingleton_iff R).mp (subsingleton_of_bot_eq_top h)
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp this)

/-- For infinite `R` there are at most `|R|` triples of a square matrix and two vectors over `R` of
the same size. -/
private theorem mk_sigma_matrix_prod_le (R : Type u) [Infinite R] :
    Cardinal.mk (Σ n : ℕ, Matrix (Fin n) (Fin n) R × (Fin n → R) × (Fin n → R)) ≤
      Cardinal.mk R := by
  have hR := Cardinal.aleph0_le_mk R
  have hpow (n : ℕ) : Cardinal.mk (Fin n → R) ≤ Cardinal.mk R := by
    simpa using Cardinal.power_nat_le hR
  have hmat (n : ℕ) : Cardinal.mk (Matrix (Fin n) (Fin n) R) ≤ Cardinal.mk R := by
    simpa [Matrix, ← pow_mul] using Cardinal.power_nat_le (n := n * n) hR
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ ↦ Cardinal.mk R) fun n ↦ ?_).trans (by simp [hR])
  simpa using Cardinal.mul_le_of_le hR (hmat n) (Cardinal.mul_le_of_le hR (hpow n) (hpow n))

/-- If `f : R → S` is an epimorphism of commutative rings, then `|S| ≤ |R|`. -/
@[stacks 04W0]
theorem epi_card_le (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Epi (CommRingCat.ofHom f)) :
    Cardinal.mk S ≤ Cardinal.mk R := by
  rcases finite_or_infinite R with hR | hR
  · exact Cardinal.mk_le_of_surjective (surjective_of_epi_of_isArtinianRing R S f hf)
  let := f.toAlgebra
  have : Algebra.IsEpi R S := (Algebra.isEpi_iff_forall_one_tmul_eq R S).mpr fun s ↦
    ((epi_iff_tmul R S f).mp hf s).symm
  have h (g : S) : ∃ t : Σ n : ℕ, Matrix (Fin n) (Fin n) R × (Fin n → R) × (Fin n → R),
      ∃ y z : Fin t.1 → S, g = ∑ i, ∑ j, t.2.1 i j • (y i * z j) ∧
        (∀ j, algebraMap R S (t.2.2.1 j) = ∑ i, t.2.1 i j • y i) ∧
          ∀ i, algebraMap R S (t.2.2.2 i) = ∑ j, t.2.1 i j • z j :=
    have ⟨n, X, y, z, U, V, h⟩ := Algebra.IsEpi.exists_matrix_factorization R g
    ⟨⟨n, X, U, V⟩, y, z, h⟩
  let t g := (h g).choose
  refine (Cardinal.mk_le_of_injective (f := t) fun g g' h' ↦ ?_).trans (mk_sigma_matrix_prod_le R)
  exact eq_of_factorization (h g).choose_spec
    ((show (h g).choose = (h g').choose from h') ▸ (h g').choose_spec)
