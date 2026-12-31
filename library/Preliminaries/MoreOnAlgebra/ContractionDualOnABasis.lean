/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/ContractionDualOnABasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.ContractionDeterminant

/-!
# The duality of exterior powers from its values on a basis

Let `E` be a finite free module over a commutative ring. A linear map `⋀ⁿ(E^∨) ⟶ (⋀ⁿ E)^∨` is the
duality pairing, and bijective, if it is given by iterated contraction on the exterior products of
the elements of one basis of `E^∨`.

## Main results

* `Koszul.eq_pairingDual_of_basis`: such a map is the duality pairing.
* `Koszul.bijective_of_listContractionDual_basis`: it is bijective.
* `Koszul.bijective_of_listContractionDual_proj` and
  `Koszul.bijective_of_listContractionDual_proj_rev`: the statement for the coordinates of `Rⁱ`, and
  for the contractions in the opposite order.
* `Koszul.linearMap_ext_of_single`: a linear map on `⋀ⁿ(Rⁱ)` is determined by its values on the
  exterior products of standard basis vectors.
* `Koszul.listContractionDual_proj_single_map`: the values of the pairing on these products are
  compatible with homomorphisms of rings.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
-/

@[expose] public section

open scoped ExteriorAlgebra

namespace Koszul

universe u v

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- Two linear maps on an exterior power that agree on the exterior products of basis vectors agree
on all exterior products. -/
private theorem apply_ιMulti_eq_of_basis {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}
    [Finite ι] (b : Module.Basis ι R M) (n : ℕ) {N : Type*} [AddCommGroup N] [Module R N]
    {f g : ⋀[R]^n M →ₗ[R] N}
    (h : ∀ v : Fin n → ι,
      f (exteriorPower.ιMulti R n fun k ↦ b (v k)) = g (exteriorPower.ιMulti R n fun k ↦ b (v k)))
    (u : Fin n → M) : f (exteriorPower.ιMulti R n u) = g (exteriorPower.ιMulti R n u) :=
  DFunLike.congr_fun (Module.Basis.ext_multilinear (f := (f.compAlternatingMap
    (exteriorPower.ιMulti R n)).toMultilinearMap) (g := (g.compAlternatingMap
    (exteriorPower.ιMulti R n)).toMultilinearMap) (fun _ ↦ b) h) u

/-- A linear map `⋀ⁿ(E^∨) ⟶ (⋀ⁿ E)^∨` that is given by iterated contraction on the exterior products
of the elements of a basis of `E^∨` is the duality pairing. -/
theorem eq_pairingDual_of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι R (Module.Dual R E))
    (n : ℕ) (Φ : ⋀[R]^n (Module.Dual R E) →ₗ[R] Module.Dual R (⋀[R]^n E))
    (hΦ : ∀ v : Fin n → ι, Φ (exteriorPower.ιMulti R n fun k ↦ b (v k)) =
      listContractionDual n (List.ofFn fun k ↦ b (v k))) :
    Φ = exteriorPower.pairingDual R E n := by
  refine eq_pairingDual n Φ fun f ↦ ?_
  have h := apply_ιMulti_eq_of_basis b n (g := exteriorPower.pairingDual R E n)
    (fun v ↦ by simpa [pairingDual_ιMulti] using hΦ v) f
  simpa [pairingDual_ιMulti] using h

/-- Let `E` be finite free. A linear map `⋀ⁿ(E^∨) ⟶ (⋀ⁿ E)^∨` that is given by iterated contraction
on the exterior products of the elements of a basis of `E^∨` is bijective. -/
theorem bijective_of_listContractionDual_basis [Module.Free R E] [Module.Finite R E]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R (Module.Dual R E)) (n : ℕ)
    (Φ : ⋀[R]^n (Module.Dual R E) →ₗ[R] Module.Dual R (⋀[R]^n E))
    (hΦ : ∀ v : Fin n → ι, Φ (exteriorPower.ιMulti R n fun k ↦ b (v k)) =
      listContractionDual n (List.ofFn fun k ↦ b (v k))) :
    Function.Bijective Φ := by
  rw [eq_pairingDual_of_basis b n Φ hΦ]
  exact exteriorPower.bijective_pairingDual R E n

/-- The dual of the standard basis of `Rⁱ` consists of the coordinates. -/
theorem dualBasis_basisFun_eq_proj {ι : Type*} [Finite ι] [DecidableEq ι] (i : ι) :
    (Pi.basisFun R ι).dualBasis i = LinearMap.proj i :=
  LinearMap.ext fun x ↦ by
    simp [Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Pi.basisFun_repr]

/-- A linear map from `⋀ⁿ` of the dual of `Rⁱ` to the dual of `⋀ⁿ(Rⁱ)` that is given by iterated
contraction on the exterior products of coordinates is bijective. -/
theorem bijective_of_listContractionDual_proj {ι : Type*} [Finite ι] (n : ℕ)
    (Φ : ⋀[R]^n (Module.Dual R (ι → R)) →ₗ[R] Module.Dual R (⋀[R]^n (ι → R)))
    (hΦ : ∀ v : Fin n → ι,
      Φ (exteriorPower.ιMulti R n fun k ↦ (LinearMap.proj (v k) : Module.Dual R (ι → R))) =
        listContractionDual n
          (List.ofFn fun k ↦ (LinearMap.proj (v k) : Module.Dual R (ι → R)))) :
    Function.Bijective Φ := by
  classical
  refine bijective_of_listContractionDual_basis (Pi.basisFun R ι).dualBasis n Φ fun v ↦ ?_
  simpa only [dualBasis_basisFun_eq_proj] using hΦ v

/-- Two linear maps on `⋀ⁿ(Rⁱ)` that agree on the exterior products of standard basis vectors are
equal. -/
theorem linearMap_ext_of_single {ι : Type*} [Finite ι] [DecidableEq ι] (n : ℕ)
    {N : Type*} [AddCommGroup N] [Module R N]
    {f g : (⋀[R]^n (ι → R)) →ₗ[R] N}
    (h : ∀ v : Fin n → ι,
      f (exteriorPower.ιMulti R n fun k ↦ Pi.single (v k) (1 : R)) =
        g (exteriorPower.ιMulti R n fun k ↦ Pi.single (v k) (1 : R))) :
    f = g :=
  exteriorPower.linearMap_ext (AlternatingMap.ext fun u ↦
    apply_ιMulti_eq_of_basis (Pi.basisFun R ι) n
      (fun v ↦ by simpa [Pi.basisFun_apply] using h v) u)

/-- Two linear forms on `⋀ⁿ(Rⁱ)` that agree on the exterior products of standard basis vectors are
equal. -/
theorem dual_ext_of_single {ι : Type*} [Finite ι] [DecidableEq ι] (n : ℕ)
    {f g : Module.Dual R (⋀[R]^n (ι → R))}
    (h : ∀ v : Fin n → ι,
      f (exteriorPower.ιMulti R n fun k ↦ Pi.single (v k) (1 : R)) =
        g (exteriorPower.ιMulti R n fun k ↦ Pi.single (v k) (1 : R))) :
    f = g :=
  linearMap_ext_of_single n h

/-- A linear map from `⋀ⁿ` of the dual of `Rⁱ` to the dual of `⋀ⁿ(Rⁱ)` that is given on the exterior
products of coordinates by iterated contraction in the opposite order is bijective. -/
theorem bijective_of_listContractionDual_proj_rev {ι : Type*} [Finite ι] (n : ℕ)
    (Φ : ⋀[R]^n (Module.Dual R (ι → R)) →ₗ[R] Module.Dual R (⋀[R]^n (ι → R)))
    (hΦ : ∀ v : Fin n → ι,
      Φ (exteriorPower.ιMulti R n fun k ↦ (LinearMap.proj (v k) : Module.Dual R (ι → R))) =
        listContractionDual n
          (List.ofFn fun k ↦ (LinearMap.proj (v k.rev) : Module.Dual R (ι → R)))) :
    Function.Bijective Φ := by
  let s : ℤˣ := Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))
  have hb : Function.Bijective (s • Φ) := by
    refine bijective_of_listContractionDual_proj n (s • Φ) fun v ↦ ?_
    have hperm := (exteriorPower.ιMulti R n).map_perm
      (fun k ↦ (LinearMap.proj (v k) : Module.Dual R (ι → R))) Fin.revPerm
    have h := (congrArg Φ hperm).symm.trans (hΦ fun k ↦ v k.rev)
    simp only [Fin.rev_rev] at h
    rw [← h, Units.smul_def, LinearMap.smul_apply, Units.smul_def, map_zsmul]
  have h : (Φ : _ → _) = MulAction.toPerm s⁻¹ ∘ (s • Φ) := by
    ext1 z
    simp [smul_smul, Int.units_mul_self]
  rw [h]
  exact (MulAction.toPerm s⁻¹).bijective.comp hb

/-- A homomorphism of rings sends the value of an iterated contraction by coordinates on an exterior
product of standard basis vectors to the same value over the other ring. -/
theorem listContractionDual_proj_single_map {S : Type*} [CommRing S] (g : R →+* S)
    {ι : Type*} [DecidableEq ι] (n : ℕ) (a b : Fin n → ι) :
    g (listContractionDual n
        (List.ofFn fun k ↦ (LinearMap.proj (a k) : Module.Dual R (ι → R)))
        (exteriorPower.ιMulti R n fun k ↦ Pi.single (b k) (1 : R))) =
      listContractionDual n
        (List.ofFn fun k ↦ (LinearMap.proj (a k) : Module.Dual S (ι → S)))
        (exteriorPower.ιMulti S n fun k ↦ Pi.single (b k) (1 : S)) := by
  rw [listContractionDual_ofFn_ιMulti, listContractionDual_ofFn_ιMulti, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun p q ↦ ?_)
  simp [Pi.single_apply, apply_ite g]

end Koszul
