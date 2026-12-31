/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/PullbackStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; statements,
proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Defs
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# Local rings of fibre products over a field

The local ring of a fibre product of schemes over a field is a localization of the tensor product
over the field of the local rings of the two factors.

## Main results

* `AlgebraicGeometry.exists_isLocalization_stalk_pullback`: the local ring of `X ×ₖ Y` at `z` is a
  localization of `𝒪_{X, x} ⊗ₖ 𝒪_{Y, y}`, where `x` and `y` are the images of `z`.
* `AlgebraicGeometry.exists_isLocalization_stalk_baseChange`: the local ring of `X ×ₖ Spec K` at a
  point over `x` is a localization of `𝒪_{X, x} ⊗ₖ K`.
* `AlgebraicGeometry.nonempty_ringEquiv_stalk_baseChange`: it is `𝒪_{X, x} ⊗ₖ K` if `K` is purely
  inseparable over `k`.
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

/-- The canonical homomorphism from a field `k` to a local ring of `Spec k` is bijective. -/
lemma bijective_algebraMap_stalk_spec (k : Type u) [Field k] (z : Spec (.of k)) :
    let : Algebra k ((Spec (.of k)).presheaf.stalk z) := StructureSheaf.stalkAlgebra k z
    Function.Bijective (algebraMap k ((Spec (.of k)).presheaf.stalk z)) := by
  let y : PrimeSpectrum k := z
  let R := (Spec (.of k)).presheaf.stalk z
  let : Algebra k R := StructureSheaf.stalkAlgebra k z
  have : IsLocalization.AtPrime R y.asIdeal := StructureSheaf.IsLocalization.to_stalk k y
  exact Field.localization_map_bijective (Kₘ := R) (M := y.asIdeal.primeCompl) (by simp)

/-- The homomorphism from `k` to the local ring of a `k`-scheme `Y` at `y` may be formed through
the local ring of `Spec k` at any point equal to the image of `y`. -/
private lemma eqToHom_stalkMap_comp_algebraMap {k : Type u} [Field k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) (y : Y) (z : Spec (.of k)) (h : z = g y) :
    let : Algebra k ((Spec (.of k)).presheaf.stalk z) := StructureSheaf.stalkAlgebra k z
    let : Algebra k ((Spec (.of k)).presheaf.stalk (g y)) := StructureSheaf.stalkAlgebra k (g y)
    (eqToHom (congrArg (Spec (.of k)).presheaf.stalk h) ≫ g.stalkMap y).hom.comp
        (algebraMap k ((Spec (.of k)).presheaf.stalk z)) =
      (g.stalkMap y).hom.comp (algebraMap k ((Spec (.of k)).presheaf.stalk (g y))) := by
  subst h
  simp

/-- A localization `S` of an algebra `T` over `A` is one of each algebra isomorphic to `T`, with the
same homomorphism `g` from `A`. -/
private lemma exists_isLocalization_of_algEquiv {A T T' S : Type*} [CommRing A] [CommRing T]
    [CommRing T'] [CommRing S] [Algebra A T] [Algebra A T'] (e : T ≃ₐ[A] T') {φ : T →+* S}
    {g : A →+* S} (hφ : φ.comp (algebraMap A T) = g) {M : Submonoid T}
    (hM : let := φ.toAlgebra; IsLocalization M S) :
    ∃ (ψ : T' →+* S) (N : Submonoid T'), ψ.comp (algebraMap A T') = g ∧
      let := ψ.toAlgebra
      IsLocalization N S := by
  let := φ.toAlgebra
  have : IsLocalization M S := hM
  exact ⟨φ.comp e.symm.toRingHom, M.map e.toRingEquiv,
    hφ ▸ RingHom.ext fun a ↦ congrArg φ (e.symm.commutes a),
    IsLocalization.isLocalization_of_base_ringEquiv M S e.toRingEquiv⟩

/-- The local ring at a point `z` of a fibre product `X ×ₖ Y` over a field is a localization of
the tensor product over `k` of the local rings of `X` and `Y` at the images of `z`. -/
lemma exists_isLocalization_stalk_pullback {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k)) (z : (pullback f g : Scheme)) :
    let x := pullback.fst f g z
    let y := pullback.snd f g z
    let : Algebra k (X.presheaf.stalk x) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (f x)) := StructureSheaf.stalkAlgebra k (f x)
      ((f.stalkMap x).hom.comp (algebraMap k ((Spec (.of k)).presheaf.stalk (f x)))).toAlgebra
    let : Algebra k (Y.presheaf.stalk y) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (g y)) := StructureSheaf.stalkAlgebra k (g y)
      ((g.stalkMap y).hom.comp (algebraMap k ((Spec (.of k)).presheaf.stalk (g y)))).toAlgebra
    ∃ (φ : X.presheaf.stalk x ⊗[k] Y.presheaf.stalk y →+* (pullback f g).presheaf.stalk z)
      (M : Submonoid (X.presheaf.stalk x ⊗[k] Y.presheaf.stalk y)),
      φ.comp Algebra.TensorProduct.includeLeftRingHom = ((pullback.fst f g).stalkMap z).hom ∧
        let := φ.toAlgebra
        IsLocalization M ((pullback f g).presheaf.stalk z) := by
  intro x y algA algB
  have h : f x = g y := congrArg (fun j : pullback f g ⟶ Spec (.of k) ↦ j z) pullback.condition
  let R := (Spec (.of k)).presheaf.stalk (f x)
  let A := X.presheaf.stalk x
  let B := Y.presheaf.stalk y
  let : Algebra k R := StructureSheaf.stalkAlgebra k (f x)
  let : Algebra R A := (f.stalkMap x).hom.toAlgebra
  let : Algebra R B :=
    (eqToHom (congrArg (Spec (.of k)).presheaf.stalk h) ≫ g.stalkMap y).hom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq' rfl
  have : IsScalarTower k R B :=
    .of_algebraMap_eq' (eqToHom_stalkMap_comp_algebraMap g y (f x) h).symm
  have : TensorProduct.CompatibleSMul k R A B :=
    .of_algebraMap_surjective A B (bijective_algebraMap_stalk_spec k (f x)).surjective
  let e : A ⊗[R] B ≃ₐ[A] A ⊗[k] B := Algebra.TensorProduct.equivOfCompatibleSMul k R A A B
  obtain ⟨φ, hφ, -, M, hM⟩ := BaseChangeStalk.pullback_stalk_isLocalization f g z
  exact exists_isLocalization_of_algEquiv e hφ hM

/-- Let `X` be a scheme over a field `k` and `K` an extension field. The local ring of
`X ×ₖ Spec K` at a point `t` over `x` is a localization of `𝒪_{X, x} ⊗ₖ K`. -/
lemma exists_isLocalization_stalk_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (t : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let x := pullback.fst f g t
    let : Algebra k (X.presheaf.stalk x) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (f x)) := StructureSheaf.stalkAlgebra k (f x)
      ((f.stalkMap x).hom.comp (algebraMap k ((Spec (.of k)).presheaf.stalk (f x)))).toAlgebra
    ∃ (φ : X.presheaf.stalk x ⊗[k] K →+* (pullback f g).presheaf.stalk t)
      (M : Submonoid (X.presheaf.stalk x ⊗[k] K)),
      φ.comp Algebra.TensorProduct.includeLeftRingHom = ((pullback.fst f g).stalkMap t).hom ∧
        let := φ.toAlgebra
        IsLocalization M ((pullback f g).presheaf.stalk t) := by
  intro g x algA
  let y := pullback.snd f g t
  let A := X.presheaf.stalk x
  let B := (Spec (.of K)).presheaf.stalk y
  let : Algebra K B := StructureSheaf.stalkAlgebra K y
  let : Algebra k B :=
    let : Algebra k ((Spec (.of k)).presheaf.stalk (g y)) := StructureSheaf.stalkAlgebra k (g y)
    ((g.stalkMap y).hom.comp (algebraMap k ((Spec (.of k)).presheaf.stalk (g y)))).toAlgebra
  have : IsScalarTower k K B := .of_algebraMap_eq
    (stalkMap_toStalk_apply (CommRingCat.ofHom (algebraMap k K)) y)
  let eB : K ≃ₐ[k] B :=
    .ofBijective (IsScalarTower.toAlgHom k K B) (bijective_algebraMap_stalk_spec K y)
  let e : A ⊗[k] B ≃ₐ[A] A ⊗[k] K := Algebra.TensorProduct.congr .refl eB.symm
  obtain ⟨φ, M, hφ, hM⟩ := exists_isLocalization_stalk_pullback f g t
  exact exists_isLocalization_of_algEquiv e hφ hM

/-- Let `X` be a scheme over a field `k` and `K` a purely inseparable extension field. The local
ring of `X ×ₖ Spec K` at a point `t` over `x` is isomorphic to `𝒪_{X, x} ⊗ₖ K`. -/
lemma nonempty_ringEquiv_stalk_baseChange {k K : Type u} [Field k] [Field K] [Algebra k K]
    [IsPurelyInseparable k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (t : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let x := pullback.fst f g t
    let : Algebra k (X.presheaf.stalk x) :=
      let : Algebra k ((Spec (.of k)).presheaf.stalk (f x)) := StructureSheaf.stalkAlgebra k (f x)
      ((f.stalkMap x).hom.comp (algebraMap k ((Spec (.of k)).presheaf.stalk (f x)))).toAlgebra
    Nonempty (X.presheaf.stalk x ⊗[k] K ≃+* (pullback f g).presheaf.stalk t) := by
  intro g x algA
  obtain ⟨φ, M, hφ, hM⟩ := exists_isLocalization_stalk_baseChange f t
  let := φ.toAlgebra
  have : IsLocalization M ((pullback f g).presheaf.stalk t) := hM
  have hunit : M ≤ IsUnit.submonoid _ := fun m hm ↦ by
    obtain ⟨n, hn, a, ha⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct m
    have h : IsUnit (((pullback.fst f g).stalkMap t).hom a) := by
      rw [← hφ]
      exact (congrArg φ ha).symm ▸
        map_pow φ m n ▸ (IsLocalization.map_units _ (⟨m, hm⟩ : M)).pow n
    exact (isUnit_pow_iff hn.ne').mp
      (ha ▸ ((isUnit_map_iff ((pullback.fst f g).stalkMap t).hom a).mp h).map _)
  exact ⟨(IsLocalization.atUnits _ M hunit).toRingEquiv⟩

end AlgebraicGeometry
