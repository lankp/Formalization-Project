/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ProjectiveOfIntegralFibresQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Flat.GeometricFibresStage
public import Preliminaries.CommutativeAlgebra.Module.Projective.NilpotentIdeal

/-!
# Flat algebras with geometrically integral fibres

Let `S` be a flat `R`-algebra such that the fibre rings `S ⊗_R κ(𝔭)` are geometrically integral.
These results serve to prove by Noetherian induction that `S` is projective over `R` if `R` is
Noetherian and `S` is of finite type.

## Main results

* `AlgebraicGeometry.geometricallyIntegral_algebraMap_iff_residueField`: the condition on the fibres
  is `AlgebraicGeometry.GeometricallyIntegral` for `Spec S → Spec R`.
* `AlgebraicGeometry.GeometricallyIntegral.baseChange_algebraMap`: it is preserved by base change
  `R → A`.
* `associatedPrimes.eq_singleton_ker`: a domain over `S` has one associated prime, the kernel of its
  structure map.
* `Algebra.ker_algebraMap_tensorProduct_residueField`: the kernel of `C → C ⊗ κ(𝔭)` is `𝔭C`.
* `AlgebraicGeometry.GeometricallyIntegral.map_sup_ne_top`: `IC + 𝔮 ≠ C` for an associated prime `𝔮`
  of a fibre and an ideal `I` in the Jacobson radical.
* `Module.Flat.projective_of_projective_tensorProduct_quotient_nilradical`: over a Noetherian ring,
  a flat module that is projective modulo the nilradical is projective.
* `RingHom.ker_lt_ker_of_tower`: a proper quotient of a quotient of `R` has a larger kernel.

## References

* [Stacks Project, Tag 05FS](https://stacks.math.columbia.edu/tag/05FS)
* [Stacks Project, Tag 05DX](https://stacks.math.columbia.edu/tag/05DX)
* [Stacks Project, Tag 05CG](https://stacks.math.columbia.edu/tag/05CG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

open scoped TensorProduct

universe u v

/-! ### The fibre hypothesis -/

namespace AlgebraicGeometry

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The fibre `S ⊗_R K` of a geometrically integral algebra at a field-valued point is a
domain. -/
theorem GeometricallyIntegral.isDomain_tensorProduct
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))) (K : Type u) [Field K]
    [Algebra R K] : IsDomain (S ⊗[R] K) :=
  (Algebra.geometricallyIntegral_iff_forall_isDomain_tensorProduct R S).mp h K

/-- The fibre `S ⊗_R K` of a geometrically integral algebra at a field-valued point is
nonzero. -/
theorem GeometricallyIntegral.nontrivial_tensorProduct
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))) (K : Type u) [Field K]
    [Algebra R K] : Nontrivial (S ⊗[R] K) :=
  let := h.isDomain_tensorProduct K
  inferInstance

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Flipping the tensor factors is an isomorphism of `B`-algebras from `A ⊗[R] B`, with the
algebra structure on the right factor, to `B ⊗[R] A`, with the algebra structure on the left
factor. -/
private noncomputable def commRight (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : (A ⊗[R] B) ≃ₐ[B] (B ⊗[R] A) :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R A B).toRingEquiv) fun b ↦ by
    simp [Algebra.TensorProduct.right_algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply]

/-- For an `R`-algebra `A` and an `A`-algebra `K` over `R`, the base change to `K` of `A ⊗_R S` is
`S ⊗_R K`. -/
private noncomputable def baseChangeTensorEquiv (A K : Type u) [CommRing A] [CommRing K]
    [Algebra R A] [Algebra A K] [Algebra R K] [IsScalarTower R A K] :
    ((A ⊗[R] S) ⊗[A] K) ≃+* (S ⊗[R] K) :=
  ((commRight A (A ⊗[R] S) K).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange R A K K S).toRingEquiv).trans
      (Algebra.TensorProduct.comm R K S).toRingEquiv

/-- For a field `k` over `R` and a field `K` over `k`, the base change to `K` of the fibre
`S ⊗_R k` is the fibre `S ⊗_R K`. -/
private noncomputable def fibreBaseChange (k : Type u) [Field k] [Algebra R k] (K : Type u)
    [Field K] [Algebra k K] [Algebra R K] [IsScalarTower R k K] :
    ((S ⊗[R] k) ⊗[k] K) ≃+* (S ⊗[R] K) :=
  (Algebra.TensorProduct.congr (commRight R S k) AlgEquiv.refl).toRingEquiv.trans
    (baseChangeTensorEquiv k K)

/-- The morphism `Spec S → Spec R` has geometrically integral fibres if and only if `S ⊗_R κ(𝔭)` is
geometrically integral over `κ(𝔭)` for every prime `𝔭` of `R`. -/
theorem geometricallyIntegral_algebraMap_iff_residueField :
    GeometricallyIntegral (Spec.map (ofHom (algebraMap R S))) ↔ ∀ (p : Ideal R) [p.IsPrime],
      letI : Algebra p.ResidueField (S ⊗[R] p.ResidueField) :=
        Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyIntegral p.ResidueField (S ⊗[R] p.ResidueField) := by
  rw [Algebra.geometricallyIntegral_iff_forall_isDomain_tensorProduct]
  constructor
  · intro h p _
    rw [Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct]
    intro k' _ _
    let : Algebra R k' :=
      ((algebraMap p.ResidueField k').comp (algebraMap R p.ResidueField)).toAlgebra
    have : IsScalarTower R p.ResidueField k' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have := h k'
    exact (fibreBaseChange (S := S) p.ResidueField k').toMulEquiv.isDomain _
  · intro h K _ _
    have hp : (RingHom.ker (algebraMap R K)).IsPrime := RingHom.ker_isPrime _
    set p := RingHom.ker (algebraMap R K) with hpdef
    let g : (R ⧸ p) →+* K := Ideal.Quotient.lift p (algebraMap R K) fun _ ha ↦ ha
    have hg : Function.Injective g := by
      rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_quotient_lift, ← hpdef]
      exact Ideal.map_quotient_self _
    let : Algebra p.ResidueField K := (IsFractionRing.lift hg).toAlgebra
    have : IsScalarTower R p.ResidueField K := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap R K r = IsFractionRing.lift hg (algebraMap R p.ResidueField r)
      rw [← Ideal.algebraMap_quotient_residueField_mk, IsFractionRing.lift_algebraMap]
      exact (Ideal.Quotient.lift_mk _ _ _).symm
    have := (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct _ _).mp (h p) K
    exact (fibreBaseChange (S := S) p.ResidueField K).toMulEquiv.symm.isDomain _

/-- If `Spec S → Spec R` has geometrically integral fibres, then so has `Spec (A ⊗_R S) → Spec A`
for every `R`-algebra `A`. -/
theorem GeometricallyIntegral.baseChange_algebraMap
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))) (A : Type u) [CommRing A]
    [Algebra R A] :
    GeometricallyIntegral (Spec.map (ofHom (algebraMap A (A ⊗[R] S)))) := by
  rw [Algebra.geometricallyIntegral_iff_forall_isDomain_tensorProduct]
  intro K _ _
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := h.isDomain_tensorProduct K
  exact (baseChangeTensorEquiv (R := R) (S := S) A K).toMulEquiv.isDomain _

end AlgebraicGeometry

/-- An `S`-algebra `N` which is a domain has exactly one associated prime as an `S`-module,
namely the kernel of its structure map: the annihilator of a nonzero element of `N` is that
kernel, and the annihilator of `0` is not prime. -/
theorem associatedPrimes.eq_singleton_ker (S N : Type*) [CommRing S] [CommRing N] [Algebra S N]
    [IsDomain N] : associatedPrimes S N = {RingHom.ker (algebraMap S N)} := by
  have hcolon : ∀ x : N, x ≠ 0 →
      (⊥ : Submodule S N).colon {x} = RingHom.ker (algebraMap S N) := by
    intro x hx
    ext s
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, RingHom.mem_ker, Algebra.smul_def,
      mul_eq_zero]
    simp [hx]
  have hann : ∀ x : N, x ≠ 0 →
      ((⊥ : Submodule S N).colon {x}).radical = RingHom.ker (algebraMap S N) := fun x hx ↦ by
    rw [hcolon x hx, (RingHom.ker_isPrime (algebraMap S N)).radical]
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨RingHom.ker_isPrime _, 1, (hann 1 one_ne_zero).symm⟩, ?_⟩
  rintro I ⟨hI, x, rfl⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact absurd (by simp) hI.ne_top
  · exact hann x hx

namespace Algebra

/-- For a flat `A`-algebra `C` and a prime `𝔭` of `A` the kernel of `C → C ⊗_A κ(𝔭)` is `𝔭C`. -/
theorem ker_algebraMap_tensorProduct_residueField {A C : Type*} [CommRing A] [CommRing C]
    [Algebra A C] [Module.Flat A C] (p : Ideal A) [p.IsPrime] :
    RingHom.ker (algebraMap C (C ⊗[A] p.ResidueField)) = p.map (algebraMap A C) := by
  set f : (A ⧸ p) →ₗ[A] p.ResidueField :=
    (Algebra.linearMap (A ⧸ p) p.ResidueField).restrictScalars A with hf
  have hinj : Function.Injective (LinearMap.lTensor C f) :=
    Module.Flat.lTensor_preserves_injective_linearMap f
      p.injective_algebraMap_quotient_residueField
  have hfactor : ∀ c : C, algebraMap C (C ⊗[A] p.ResidueField) c
      = LinearMap.lTensor C f (algebraMap C (C ⊗[A] (A ⧸ p)) c) := fun c ↦ by
    simp [Algebra.TensorProduct.algebraMap_apply, hf]
  have hquot : ∀ c : C, algebraMap C (C ⊗[A] (A ⧸ p)) c = 0 ↔ c ∈ p.map (algebraMap A C) := by
    intro c
    rw [show algebraMap C (C ⊗[A] (A ⧸ p)) c
        = Algebra.TensorProduct.quotIdealMapEquivTensorQuot C p (Ideal.Quotient.mk _ c) from rfl,
      map_eq_zero_iff _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C p).injective,
      Ideal.Quotient.eq_zero_iff_mem]
  ext c
  rw [RingHom.mem_ker, hfactor, ← hquot]
  exact ⟨fun hc ↦ hinj (by simpa using hc), fun hc ↦ by simp [hc]⟩

end Algebra

namespace AlgebraicGeometry

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]

/-- For a geometrically integral algebra `C` over `A` and a maximal ideal `𝔪` of `A`, the ideal
`𝔪C` is proper: `C ⧸ 𝔪C ≅ C ⊗_A (A ⧸ 𝔪) ≅ C ⊗_A κ(𝔪)` is a domain, hence nonzero. -/
theorem GeometricallyIntegral.map_maximal_ne_top
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap A C)))) (m : Ideal A) [m.IsMaximal] :
    m.map (algebraMap A C) ≠ ⊤ := by
  let e : (A ⧸ m) ≃ₐ[A] m.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom A (A ⧸ m) m.ResidueField)
      m.bijective_algebraMap_quotient_residueField
  have h2 : Nontrivial (C ⊗[A] (A ⧸ m)) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := C)) e).nontrivial_congr.mpr
      (h.nontrivial_tensorProduct m.ResidueField)
  rw [← Ideal.Quotient.nontrivial_iff]
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C m).nontrivial_congr.mpr h2

/-- Let `C` be a flat `A`-algebra with geometrically integral fibres and let `I` be an ideal of `A`
in the Jacobson radical. If a prime `𝔮` of `C` over `𝔭` is associated to the fibre `C ⊗_A κ(𝔭)`,
then `IC + 𝔮 ≠ C`. -/
theorem GeometricallyIntegral.map_sup_ne_top [Module.Flat A C]
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap A C)))) (I : Ideal A)
    (hI : I ≤ Ideal.jacobson ⊥) (q : PrimeSpectrum C)
    (hq : q.asIdeal ∈ associatedPrimes C
      (C ⊗[A] (PrimeSpectrum.comap (algebraMap A C) q).asIdeal.ResidueField)) :
    I.map (algebraMap A C) ⊔ q.asIdeal ≠ ⊤ := by
  set p := (PrimeSpectrum.comap (algebraMap A C) q).asIdeal with hpdef
  have : p.IsPrime := (PrimeSpectrum.comap (algebraMap A C) q).isPrime
  have : IsDomain (C ⊗[A] p.ResidueField) := h.isDomain_tensorProduct p.ResidueField
  have hqker : q.asIdeal = p.map (algebraMap A C) := by
    rw [← Algebra.ker_algebraMap_tensorProduct_residueField (C := C) p]
    exact Set.eq_of_mem_singleton (by rwa [← associatedPrimes.eq_singleton_ker C])
  obtain ⟨m, hm, hle⟩ := (I ⊔ p).exists_le_maximal (by
    obtain ⟨m, hm, hle⟩ := p.exists_le_maximal ‹p.IsPrime›.ne_top
    have hjm : Ideal.jacobson (⊥ : Ideal A) ≤ m := sInf_le ⟨bot_le, hm⟩
    exact fun hc ↦ hm.ne_top (top_unique (hc.ge.trans (sup_le (hI.trans hjm) hle))))
  refine fun hc ↦ h.map_maximal_ne_top m (top_unique ?_)
  rw [← hc, hqker, ← Ideal.map_sup]
  exact Ideal.map_mono hle

end AlgebraicGeometry

/-! ### Quotients and base change -/

/-- A module with at most one element is projective: the zero splitting works. -/
theorem Module.Projective.of_subsingleton (R : Type u) (M : Type v) [Semiring R]
    [AddCommMonoid M] [Module R M] [Subsingleton M] : Module.Projective R M :=
  Module.projective_def'.mpr ⟨0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- The `A ⧸ J`-linear refinement of `TensorProduct.quotTensorEquivQuotSMul`: for an ideal `J`
of `A` and an `A`-module `M`, the base change `(A ⧸ J) ⊗_A M` is the reduction `M ⧸ JM`, and the
canonical isomorphism between them is linear over `A ⧸ J` and not merely over `A`. -/
noncomputable def TensorProduct.quotTensorEquivQuotSMulBase (A : Type u) [CommRing A]
    (M : Type v) [AddCommGroup M] [Module A M] (J : Ideal A) :
    ((A ⧸ J) ⊗[A] M) ≃ₗ[A ⧸ J] M ⧸ (J • (⊤ : Submodule A M)) :=
  (TensorProduct.quotTensorEquivQuotSMul M J).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

/-- Let `A` be a Noetherian ring and let `C` be a flat `A`-module. If the base change of `C` to
`A ⧸ nilradical A` is projective, then `C` is projective. -/
theorem Module.Flat.projective_of_projective_tensorProduct_quotient_nilradical (A : Type u)
    [CommRing A] [IsNoetherianRing A] (C : Type v) [AddCommGroup C] [Module A C]
    [Module.Flat A C]
    (h : Module.Projective (A ⧸ nilradical A) ((A ⧸ nilradical A) ⊗[A] C)) :
    Module.Projective A C :=
  have := h
  Module.Flat.projective_of_isNilpotent_of_projective_quotient_smul_top
    (IsNoetherianRing.isNilpotent_nilradical A)
    (Module.Projective.of_equiv (TensorProduct.quotTensorEquivQuotSMulBase A C (nilradical A)))

/-- Passing from a quotient `A` of `R` to a proper quotient `D` of `A` strictly enlarges the
kernel over `R`. This is what makes the Noetherian induction of Stacks 05FS decrease: the
induction is over the kernel of `R → A`, and every step replaces `A` by a proper quotient. -/
theorem RingHom.ker_lt_ker_of_tower {R A D : Type u} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Algebra A D] [Algebra R D] [IsScalarTower R A D]
    (hRA : Function.Surjective (algebraMap R A)) (hD : RingHom.ker (algebraMap A D) ≠ ⊥) :
    RingHom.ker (algebraMap R A) < RingHom.ker (algebraMap R D) := by
  have hcomp : RingHom.ker (algebraMap R D)
      = (RingHom.ker (algebraMap A D)).comap (algebraMap R A) := by
    rw [IsScalarTower.algebraMap_eq R A D, RingHom.comap_ker]
  refine lt_of_le_of_ne (hcomp ▸ fun x hx ↦ ?_) fun hEq ↦ hD ?_
  · simp [RingHom.mem_ker.mp hx]
  · rw [← Ideal.map_comap_of_surjective _ hRA (RingHom.ker (algebraMap A D)), ← hcomp, ← hEq,
      Ideal.map_eq_bot_iff_le_ker]
