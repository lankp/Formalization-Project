/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import SchemeTheory.ToricSchemes.ConeDuality
public import SchemeTheory.ToricSchemes.FaceInterior
public import SchemeTheory.ToricSchemes.MonoidPoints

/-!
# Limits of one-parameter subgroups in an affine toric variety

An element `a` of $\mathrm{Hom}(M, ℤ)$ gives a one-parameter subgroup `λ_a` of the torus with
character lattice `M`.  In the affine toric variety of a rational cone `σ` the limit
$λ_a(0) = \lim_{t → 0} λ_a(t)$, the value at `0` of an extension of `λ_a` to the affine line, exists
exactly if `a` lies in `σ`.  It is the point where $χ^m$ has the value `1` if $⟨m, a⟩ = 0$ and `0`
otherwise, so it depends only on the face whose interior contains `a`.

## Main definitions

* `DCAG.Toric.oneParameterSubgroup`: the one-parameter subgroup `λ_a`.
* `DCAG.Toric.limitPoint`: the point $λ_a(0)$.

## Main results

* `DCAG.Toric.exists_limit_iff`: the limit exists exactly if `a` lies in the cone.
* `DCAG.Toric.limit_eq`: the limit is the point $λ_a(0)$.
* `DCAG.Toric.limitPoint_eq_iff`: $λ_a(0) = λ_b(0)$ exactly if `a` and `b` lie in the interior of
  the same face.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 1.

## Tags

one-parameter subgroup, toric variety, limit
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct LaurentPolynomial Polynomial

universe u v

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

variable (k) in
/-- The one-parameter subgroup $λ_a : t ↦ (χ^m ↦ t^{⟨m, a⟩})$ of the split torus that is given by an
element `a` of $\mathrm{Hom}(M, ℤ)$. -/
noncomputable def oneParameterSubgroup (a : Module.Dual ℤ M) :
    Spec (.of k[T;T⁻¹]) ⟶ (splitTorus k M).left :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k a.toAddMonoidHom).toRingHom)

variable (k) in
/-- The homomorphism from a submonoid `S` of `M` to `k` that is `1` where `a` vanishes and `0`
where `a` is positive. -/
def limitCharacter {S : AddSubmonoid M} (a : Module.Dual ℤ M) (h : ∀ m ∈ S, 0 ≤ a m) :
    Multiplicative S →* k where
  toFun m := 0 ^ (a (m.toAdd : M)).toNat
  map_one' := by simp
  map_mul' m n := by
    simp [Int.toNat_add (h _ m.toAdd.2) (h _ n.toAdd.2), pow_add]

theorem limitCharacter_apply {S : AddSubmonoid M} {a : Module.Dual ℤ M} (h : ∀ m ∈ S, 0 ≤ a m)
    (m : S) : limitCharacter k a h (.ofAdd m) = if a m = 0 then 1 else 0 := by
  have h1 := h m m.2
  change (0 : k) ^ (a m).toNat = _
  split_ifs with h0
  · simp [h0]
  · exact zero_pow (by lia)

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} {a b : Module.Dual ℤ M}

theorem nonneg_of_one_tmul_mem (h : (1 : K) ⊗ₜ[ℤ] a ∈ σ) : ∀ m ∈ dualMonoid σ, 0 ≤ a m :=
  fun m hm ↦ by simpa using hm _ h

variable (k) in
/-- The point $λ_a(0) = \lim_{t → 0} λ_a(t)$ of the affine toric variety of `σ`, for a lattice point
`a` of `σ`: the value of $χ^m$ at it is `1` if $⟨m, a⟩ = 0$ and `0` if $⟨m, a⟩ > 0$. -/
noncomputable def limitPoint (h : (1 : K) ⊗ₜ[ℤ] a ∈ σ) :
    𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k (dualMonoid σ) :=
  monoidPoint (limitCharacter k a (nonneg_of_one_tmul_mem h))

/-- The morphism of the affine line that extends `λ_a`, in terms of rings. -/
private noncomputable def limitHom (h : ∀ m ∈ dualMonoid σ, 0 ≤ a m) :
    AddMonoidAlgebra k (dualMonoid σ) →ₐ[k] k[X] :=
  AddMonoidAlgebra.lift k k[X] _
    { toFun m := .X ^ (a (m.toAdd : M)).toNat
      map_one' := by simp
      map_mul' m n := by simp [Int.toNat_add (h _ m.toAdd.2) (h _ n.toAdd.2), pow_add] }

/-- The morphism `limitHom` extends `λ_a`. -/
private theorem toLaurent_limitHom (h : ∀ m ∈ dualMonoid σ, 0 ≤ a m)
    (x : AddMonoidAlgebra k (dualMonoid σ)) : (limitHom h x).toLaurent =
      AddMonoidAlgebra.mapDomainAlgHom k k a.toAddMonoidHom
        (AddMonoidAlgebra.mapDomainAlgHom k k (dualMonoid σ).subtype x) := by
  refine congr($(show Polynomial.toLaurentAlg.comp (limitHom h) =
    (AddMonoidAlgebra.mapDomainAlgHom k k a.toAddMonoidHom).comp
      (AddMonoidAlgebra.mapDomainAlgHom k k (dualMonoid σ).subtype) from ?_) x)
  ext m
  have h1 : ((a (m : M)).toNat : ℤ) = a m := Int.toNat_of_nonneg (h m m.2)
  simp [limitHom, h1]

/-- A morphism from the affine line extends `λ_a` exactly if the homomorphism of rings does. -/
private theorem comp_eq_iff {g : Spec (.of k[X]) ⟶ (monoidScheme k (dualMonoid σ)).left} :
    Spec.map (CommRingCat.ofHom Polynomial.toLaurent) ≫ g =
        oneParameterSubgroup k a ≫ (monoidSchemeMap k (dualMonoid σ).subtype).left ↔
      ∀ x, Polynomial.toLaurent ((Spec.preimage g).hom x) =
        AddMonoidAlgebra.mapDomainAlgHom k k a.toAddMonoidHom
          (AddMonoidAlgebra.mapDomainAlgHom k k (dualMonoid σ).subtype x) := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective g
  rw [Spec.preimage_map, monoidSchemeMap_left, oneParameterSubgroup]
  change Spec.map _ ≫ Spec.map f = Spec.map _ ≫ Spec.map _ ↔ _
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  exact ⟨fun h x ↦ congr($h x), fun h ↦ CommRingCat.hom_ext (RingHom.ext h)⟩

/-- The one-parameter subgroup `λ_a` extends to a morphism from the affine line to the affine toric
variety of the rational cone `σ` exactly if `a` lies in `σ`
([KKMS73, Ch. I, §1, Theorem 1']). -/
theorem exists_limit_iff [Module.Free ℤ M] [Module.Finite ℤ M] (hσ : IsRationalCone σ) :
    (∃ g : Spec (.of k[X]) ⟶ (monoidScheme k (dualMonoid σ)).left,
      Spec.map (CommRingCat.ofHom Polynomial.toLaurent) ≫ g =
        oneParameterSubgroup k a ≫ (monoidSchemeMap k (dualMonoid σ).subtype).left) ↔
      (1 : K) ⊗ₜ[ℤ] a ∈ σ := by
  refine ⟨fun ⟨g, hg⟩ ↦ hσ.mem_iff.2 fun m hm ↦ ?_, fun h ↦ ?_⟩
  · have h1 := comp_eq_iff.1 hg (.single ⟨m, hm⟩ 1)
    simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single] at h1
    by_contra h0
    have h2 : a m < 0 := by simpa using h0
    have h3 : Polynomial.toLaurent ((Spec.preimage g).hom (.single ⟨m, hm⟩ 1) *
        .X ^ (-a m).toNat) = 1 := by
      rw [map_mul, h1, map_pow, Polynomial.toLaurent_X]
      change LaurentPolynomial.T (a m) * LaurentPolynomial.T 1 ^ _ = 1
      rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_zero]
      exact congrArg _ (by lia)
    have h4 := congrArg (Polynomial.eval 0)
      (Polynomial.toLaurent_injective (h3.trans (map_one _).symm))
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by lia), mul_zero,
      Polynomial.eval_one] at h4
    exact zero_ne_one h4
  · refine ⟨Spec.map (CommRingCat.ofHom (limitHom (nonneg_of_one_tmul_mem h)).toRingHom),
      comp_eq_iff.2 fun x ↦ ?_⟩
    rw [Spec.preimage_map]
    exact toLaurent_limitHom (nonneg_of_one_tmul_mem h) x

/-- The extension of the one-parameter subgroup `λ_a` to the affine line has the value $λ_a(0)$ at
`0`. -/
theorem limit_eq (h : (1 : K) ⊗ₜ[ℤ] a ∈ σ)
    {g : Spec (.of k[X]) ⟶ (monoidScheme k (dualMonoid σ)).left}
    (hg : Spec.map (CommRingCat.ofHom Polynomial.toLaurent) ≫ g =
        oneParameterSubgroup k a ≫ (monoidSchemeMap k (dualMonoid σ).subtype).left) :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫ g = (limitPoint k h).left := by
  have h1 : Spec.preimage g = CommRingCat.ofHom (limitHom (nonneg_of_one_tmul_mem h)).toRingHom :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦ Polynomial.toLaurent_injective <|
      (comp_eq_iff.1 hg x).trans (toLaurent_limitHom (nonneg_of_one_tmul_mem h) x).symm
  rw [← Spec.map_preimage g, h1, limitPoint, monoidPoint_left]
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
  refine congrArg AlgHom.toRingHom (show
    (Polynomial.aeval (0 : k)).comp (limitHom (nonneg_of_one_tmul_mem h)) =
    AddMonoidAlgebra.lift k k _ (limitCharacter k a (nonneg_of_one_tmul_mem h)) from ?_)
  ext m
  simp [limitHom, limitCharacter]

/-- The points $λ_a(0)$ and $λ_b(0)$ are equal exactly if `a` and `b` vanish at the same elements of
$σ^∨ ∩ M$. -/
theorem limitPoint_eq_iff_forall (ha : (1 : K) ⊗ₜ[ℤ] a ∈ σ) (hb : (1 : K) ⊗ₜ[ℤ] b ∈ σ) :
    limitPoint k ha = limitPoint k hb ↔ ∀ m ∈ dualMonoid σ, (a m = 0 ↔ b m = 0) := by
  rw [limitPoint, limitPoint, monoidPoint_injective.eq_iff]
  refine ⟨fun h m hm ↦ ?_, fun h ↦ MonoidHom.ext fun m ↦ ?_⟩
  · have h2 := congr($h (.ofAdd ⟨m, hm⟩))
    rw [limitCharacter_apply, limitCharacter_apply] at h2
    by_cases h3 : a m = 0 <;> by_cases h4 : b m = 0 <;> simp_all
  · exact (limitCharacter_apply _ m.toAdd).trans (Eq.trans (by simp [h _ m.toAdd.2])
      (limitCharacter_apply _ m.toAdd).symm)

/-- A lattice point of the cone `σ` lies in the interior of the face `τ` exactly if it vanishes at
the elements of $σ^∨ ∩ M$ that vanish on `τ` and at no others. -/
theorem IsRationalCone.one_tmul_mem_relInterior_iff [Module.Free ℤ M] [Module.Finite ℤ M]
    {τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (hσ : IsRationalCone σ) (hτ : τ.IsFaceOf σ) :
    (1 : K) ⊗ₜ[ℤ] a ∈ relInterior τ ↔ (1 : K) ⊗ₜ[ℤ] a ∈ σ ∧
      ∀ m ∈ dualMonoid σ, (a m = 0 ↔ ∀ w ∈ τ, characterPairing K m w = 0) := by
  simp [hσ.mem_relInterior_iff hτ]

/-- For lattice points `a` and `b` of the rational cone `σ` the points $λ_a(0)$ and $λ_b(0)$ are
equal exactly if `a` and `b` lie in the interior of the same face of `σ`
([KKMS73, Ch. I, §1, Theorem 2 (a)]). -/
theorem limitPoint_eq_iff [Module.Free ℤ M] [Module.Finite ℤ M] (hσ : IsRationalCone σ)
    (ha : (1 : K) ⊗ₜ[ℤ] a ∈ σ) (hb : (1 : K) ⊗ₜ[ℤ] b ∈ σ) :
    limitPoint k ha = limitPoint k hb ↔ ∃ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M),
      τ.IsFaceOf σ ∧ (1 : K) ⊗ₜ[ℤ] a ∈ relInterior τ ∧ (1 : K) ⊗ₜ[ℤ] b ∈ relInterior τ := by
  rw [limitPoint_eq_iff_forall]
  constructor
  · intro h
    obtain ⟨τ, hτ, haτ⟩ := hσ.exists_mem_relInterior ha
    refine ⟨τ, hτ, haτ, (hσ.one_tmul_mem_relInterior_iff hτ).2 ⟨hb, fun m hm ↦ ?_⟩⟩
    rw [← h m hm]
    exact ((hσ.one_tmul_mem_relInterior_iff hτ).1 haτ).2 m hm
  · rintro ⟨τ, hτ, haτ, hbτ⟩ m hm
    rw [((hσ.one_tmul_mem_relInterior_iff hτ).1 haτ).2 m hm,
      ((hσ.one_tmul_mem_relInterior_iff hτ).1 hbτ).2 m hm]

end DCAG.Toric
