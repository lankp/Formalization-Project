/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineSpaceCharts.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineSpaceChartsRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; parts of two files in one; names,
texts.
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.CommutativeAlgebra.Norm.Projective
public import Preliminaries.MoreOnAlgebra.FiniteLocallyFreeRank.Module

/-!
# Elements that span a finite module at a point

Let $C$ be a finite module over a ring $A$ and $w_i$ elements of $C$. For a homomorphism from $A$ to
a field $K$ with kernel $\mathfrak{p}$, the elements $1 \otimes w_i$ span $K \otimes_A C$ if and
only if $\mathfrak{p}$ is not in the support of $C / \langle w_i \rangle$.

## Main results

* `Module.notMem_support_iff_subsingleton_tensorProduct`: $\mathfrak{p}$ is not in the support of
  $C$ if and only if $K \otimes_A C = 0$.
* `Submodule.subsingleton_tensorProduct_quotient_span_iff`: $K \otimes_A (C / \langle w_i \rangle) =
  0$ if and only if the elements $1 \otimes w_i$ span $K \otimes_A C$.
* `Module.exists_fin_span_eq_top`: elements that span a vector space of dimension $d$ include $d$
  elements that span it.
* `Module.bijective_of_surjective_of_isFiniteLocallyFreeOfRank`: a surjection from $A^d$ to a finite
  locally free module of rank $d$ is bijective.
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct

universe u

/-! ### The support and base change to a field -/

section Fibre

variable {A C K : Type*} [CommRing A] [AddCommGroup C] [Module A C] [CommRing K] [Algebra A K]

/-- The kernel of a homomorphism to a field, as a point of the spectrum. -/
def PrimeSpectrum.kerOfIsField (A K : Type*) [CommRing A] [CommRing K] [Algebra A K]
    (hK : IsField K) : PrimeSpectrum A :=
  ⟨RingHom.ker (algebraMap A K), by
    let := hK.toField
    exact RingHom.ker_isPrime _⟩

/-- **The kernel of a homomorphism `A ⟶ K` to a field is not in the support of a finite module `C`
if and only if `K ⊗_A C = 0`.** -/
theorem Module.notMem_support_iff_subsingleton_tensorProduct [Module.Finite A C] (hK : IsField K) :
    PrimeSpectrum.kerOfIsField A K hK ∉ Module.support A C ↔ Subsingleton (K ⊗[A] C) := by
  set p := PrimeSpectrum.kerOfIsField A K hK
  have : p.asIdeal.IsPrime := p.isPrime
  have hunit (a : A) (ha : a ∉ p.asIdeal) : IsUnit (algebraMap A K a) := by
    obtain ⟨b, hb⟩ := hK.mul_inv_cancel (show algebraMap A K a ≠ 0 from ha)
    exact .of_mul_eq_one _ hb
  constructor
  · intro hp
    rw [Module.mem_support_iff_of_finite, IsConcreteLE.not_le_iff_exists] at hp
    obtain ⟨a, ha, hap⟩ := hp
    obtain ⟨u, hu⟩ := hunit a hap
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    induction x with
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul k c =>
      calc k ⊗ₜ[A] c = (a • (k * ↑u⁻¹)) ⊗ₜ[A] c := by
            rw [Algebra.smul_def, ← hu, mul_left_comm, Units.mul_inv, mul_one]
        _ = (k * ↑u⁻¹) ⊗ₜ[A] (a • c) := TensorProduct.smul_tmul _ _ _
        _ = 0 := by rw [Module.mem_annihilator.mp ha c, TensorProduct.tmul_zero]
  · intro h hp
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
    let ι : p.asIdeal.ResidueField →+* K :=
      Ideal.ResidueField.lift p.asIdeal (algebraMap A K) le_rfl fun x hx ↦ hunit x hx
    let := ι.toAlgebra
    have : IsScalarTower A p.asIdeal.ResidueField K := .of_algebraMap_eq fun x ↦
      (Ideal.ResidueField.lift_algebraMap _ _ _ _ x).symm
    have : Nontrivial K := ⟨hK.exists_pair_ne⟩
    have e := AlgebraTensorModule.cancelBaseChange A p.asIdeal.ResidueField K K C
    have h₁ : Nontrivial (K ⊗[p.asIdeal.ResidueField] (p.asIdeal.ResidueField ⊗[A] C)) :=
      (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right _ _).mpr hp
    exact not_nontrivial_iff_subsingleton.mpr h (e.nontrivial_congr.mp h₁)

end Fibre

section Span

variable {A C K : Type*} [CommRing A] [AddCommGroup C] [Module A C] [CommRing K] [Algebra A K]
  {ι : Type*}

/-- For elements `w_i` of `C` the base change of `C ⧸ ⟨w_i⟩` to `K` is zero if and only if the
elements `1 ⊗ w_i` span `K ⊗_A C`. -/
theorem Submodule.subsingleton_tensorProduct_quotient_span_iff (w : ι → C) :
    Subsingleton (K ⊗[A] (C ⧸ Submodule.span A (Set.range w))) ↔
      Submodule.span K (Set.range (TensorProduct.mk A K C 1 ∘ w)) = ⊤ := by
  set N := Submodule.span A (Set.range w)
  have hspan : N.baseChange K = Submodule.span K (Set.range (TensorProduct.mk A K C 1 ∘ w)) := by
    rw [Submodule.baseChange_span, ← Set.range_comp]
  have hex : Function.Exact (LinearMap.lTensor K N.subtype) (LinearMap.lTensor K N.mkQ) :=
    lTensor_exact K (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective
  have hsurj : Function.Surjective (LinearMap.lTensor K N.mkQ) :=
    LinearMap.lTensor_surjective K N.mkQ_surjective
  rw [← hspan]
  constructor
  · intro hsub
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := (hex x).mp (Subsingleton.elim _ _)
    exact ⟨y, hy⟩
  · intro htop
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨z, rfl⟩ : x ∈ N.baseChange K := htop ▸ Submodule.mem_top
    exact hex.apply_apply_eq_zero z

/-- For two base changes `D` and `D'` of `C` to `K` the images of the elements `w_i` of `C` span `D`
if and only if they span `D'`. -/
theorem IsBaseChange.span_range_eq_top_iff {D D' : Type*} [AddCommGroup D] [Module A D]
    [Module K D] [IsScalarTower A K D] [AddCommGroup D'] [Module A D'] [Module K D']
    [IsScalarTower A K D'] {h : C →ₗ[A] D} {h' : C →ₗ[A] D'} (hh : IsBaseChange K h)
    (hh' : IsBaseChange K h') (w : ι → C) :
    Submodule.span K (Set.range (h ∘ w)) = ⊤ ↔ Submodule.span K (Set.range (h' ∘ w)) = ⊤ := by
  let e : D ≃ₗ[K] D' := hh.equiv.symm.trans hh'.equiv
  have he (c : C) : e (h c) = h' c := by
    have h₁ : hh.equiv ((1 : K) ⊗ₜ c) = h c := by rw [hh.equiv_tmul, one_smul]
    simp only [e, LinearEquiv.trans_apply, ← h₁, LinearEquiv.symm_apply_apply,
      hh'.equiv_tmul, one_smul]
  have hr : Set.range (h' ∘ w) = e '' Set.range (h ∘ w) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i ↦ (he (w i)).symm)
  rw [hr, Submodule.span_image_linearEquiv, Submodule.map_eq_top_iff]

end Span

/-- Elements `v_l` of an algebra `M` over `K` span `M` if and only if every element of `M` is of the
form `∑ c_l v_l`. -/
theorem Algebra.surjective_sum_algebraMap_mul_iff {K M : Type*} [CommRing K] [CommRing M]
    [Algebra K M] {ι : Type*} [Fintype ι] (v : ι → M) :
    Function.Surjective (fun c : ι → K ↦ ∑ l, algebraMap K M (c l) * v l) ↔
      Submodule.span K (Set.range v) = ⊤ := by
  rw [span_range_eq_top_iff_surjective_fintypeLinearCombination]
  refine Iff.of_eq (congrArg Function.Surjective (funext fun c ↦ ?_))
  simp [Fintype.linearCombination_apply, Algebra.smul_def]

/-- Elements that span a vector space of dimension `d` include `d` elements that span it. -/
theorem Module.exists_fin_span_eq_top {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (hd : Module.finrank K V = d) [Module.Finite K V] (v : ι → V)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ f : Fin d → ι, Submodule.span K (Set.range (v ∘ f)) = ⊤ := by
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' K v
  let b := Module.Basis.mk hli (by rw [hsp, hv])
  have : Finite κ := Module.Finite.finite_basis b
  have hcard : Nat.card κ = d := by rw [← hd, Module.finrank_eq_nat_card_basis b]
  let e := Finite.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  rw [← Function.comp_assoc, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, hsp,
    hv]

/-! ### Free modules and pushouts -/

/-- A surjective linear map from `A^d` to a finite locally free module of rank `d` is bijective. -/
theorem Module.bijective_of_surjective_of_isFiniteLocallyFreeOfRank {A M : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] {d : ℕ} (h : Module.IsFiniteLocallyFreeOfRank A M d)
    (φ : (Fin d → A) →ₗ[A] M) (hs : Function.Surjective φ) : Function.Bijective φ := by
  have hlf : Module.IsFiniteLocallyFree A M := by
    obtain ⟨ι, f, hspan, hb⟩ := h
    exact ⟨ι, f, hspan, fun i ↦ ⟨.of_basis (hb i).some, .of_basis (hb i).some⟩⟩
  obtain ⟨hfin, hproj⟩ := Module.finite_and_projective_of_isFiniteLocallyFree hlf
  refine Module.bijective_of_surjective_of_rankAtStalk_eq hs fun m hm ↦ ?_
  have : Nontrivial A := ⟨⟨0, 1, fun h01 ↦ hm.ne_top (by
    rw [Ideal.eq_top_iff_one, ← h01]; exact m.zero_mem)⟩⟩
  rw [Module.rankAtStalk_eq_of_isFiniteLocallyFreeOfRank d h, Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_fin_fun, Pi.natCast_apply, Nat.cast_id]

/-- Every element of the pushout `C ⊗_A B` of commutative rings is a sum of products `c b`. -/
theorem CommRingCat.mem_closure_of_isPushout {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {inl : B ⟶ D} {inr : C ⟶ D} (h : IsPushout f g inl inr) (x : D) :
    x ∈ AddSubmonoid.closure (Set.range fun p : C × B ↦ inr p.1 * inl p.2) := by
  algebraize [f.hom, g.hom, inl.hom, inr.hom, inl.hom.comp f.hom]
  have : IsScalarTower A C D := .of_algebraMap_eq fun a ↦ by
    have e := congr($(h.w).hom a)
    exact e
  have hP : Algebra.IsPushout A B C D := (CommRingCat.isPushout_iff_isPushout.mp h.flip).symm
  obtain ⟨y, rfl⟩ := (Algebra.IsPushout.equiv A B C D).surjective x
  induction y with
  | tmul b c =>
    rw [Algebra.IsPushout.equiv_tmul, mul_comm]
    exact AddSubmonoid.subset_closure ⟨(c, b), rfl⟩
  | add y z hy hz => simpa using AddSubmonoid.add_mem _ hy hz

end
