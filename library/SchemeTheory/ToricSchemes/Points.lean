/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SchemeTheory.ToricSchemes.Translation

/-!
# The points of a split torus

The points of the split torus with character lattice `M` over the field `k` are the homomorphisms
from `M` to the multiplicative group of `k`.  Over an algebraically closed field this group is
divisible.

## Main results

* `DCAG.Toric.torusPoint_surjective`, `DCAG.Toric.torusPoint_mul`: the points of the
  split torus.
* `DCAG.Toric.exists_pow_eq_torusPoint`: every point is an `n`-th power.

## Tags

torus, divisible group
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- Every point of the split torus is given by a homomorphism from `M` to `k`. -/
theorem torusPoint_surjective :
    Function.Surjective (torusPoint : (Multiplicative M →* k) → (𝟙_ _ ⟶ splitTorus k M)) := by
  intro p
  let f : (.of (AddMonoidAlgebra k M) : CommRingCat) ⟶ .of k := Spec.preimage p.left
  have hf : CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)) ≫ f = 𝟙 _ := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans (Eq.trans ?_ (Spec.map_id _).symm)
    exact (congrArg (· ≫ _) (Spec.map_preimage p.left)).trans (Over.w p)
  let φ : AddMonoidAlgebra k M →ₐ[k] k := { f.hom with commutes' a := congr($hf a) }
  refine ⟨(AddMonoidAlgebra.lift k k M).symm φ, ?_⟩
  ext1
  refine Eq.trans ?_ (Spec.map_preimage p.left)
  exact congrArg (fun g : AddMonoidAlgebra k M →ₐ[k] k ↦ Spec.map (CommRingCat.ofHom g.toRingHom))
    ((AddMonoidAlgebra.lift k k M).apply_symm_apply φ)

/-- The product of two points of the split torus is given by the product of the homomorphisms. -/
theorem torusPoint_mul (s t : Multiplicative M →* k) :
    (torusPoint (s * t) : 𝟙_ _ ⟶ splitTorus k M) = torusPoint s * torusPoint t := by
  let a (t : Multiplicative M →* k) : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M :=
    (Algebra.ofId k _).comp (AddMonoidAlgebra.lift k k M t)
  have h1 (t : Multiplicative M →* k) :
      toUnit (splitTorus k M) ≫ torusPoint t = Spec.mapMulEquiv (.toConv (a t)) := by
    ext1
    exact (Spec.map_comp _ _).symm
  have h2 : WithConv.toConv (a (s * t)) = .toConv (a s) * .toConv (a t) := by
    apply WithConv.ofConv_injective
    ext m
    simp [a, AlgHom.convMul_def]
  have h3 (p : 𝟙_ _ ⟶ splitTorus k M) : η[splitTorus k M] ≫ toUnit (splitTorus k M) ≫ p = p := by
    rw [comp_toUnit_assoc, toUnit_unit, Category.id_comp]
  rw [← h3 (torusPoint (s * t)), h1, h2, map_mul, ← h1, ← h1, ← MonObj.comp_mul, h3]

/-- The points of the split torus as a homomorphism of groups. -/
noncomputable def torusPointHom : (Multiplicative M →* k) →* (𝟙_ _ ⟶ splitTorus k M) where
  toFun := torusPoint
  map_one' := by simpa using torusPoint_mul (k := k) (M := M) 1 1
  map_mul' := torusPoint_mul

/-- Over an algebraically closed field every point of the split torus is an `n`-th power. -/
theorem exists_pow_eq_torusPoint [IsAlgClosed k] [Module.Free ℤ M] {n : ℕ} (hn : 0 < n)
    (p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    ∃ q : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M, q ^ n = p := by
  obtain ⟨t, rfl⟩ := torusPoint_surjective p
  let b := Module.Free.chooseBasis ℤ M
  have h1 (i) : ∃ r : kˣ, r ^ n = t.toHomUnits (.ofAdd (b i)) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t (.ofAdd (b i))) hn
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hz
      exact (t.toHomUnits (.ofAdd (b i))).ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
  choose r hr using h1
  let s' : M →+ Additive kˣ := (b.constr ℤ fun i ↦ Additive.ofMul (r i)).toAddMonoidHom
  let s : Multiplicative M →* k := (Units.coeHom k).comp (AddMonoidHom.toMultiplicativeLeft s')
  have h2 : s ^ n = t := by
    have h3 : n • s' = MonoidHom.toAdditiveRight t.toHomUnits := by
      refine AddMonoidHom.toIntLinearMap_injective (b.ext fun i ↦ ?_)
      simpa [s'] using congrArg Additive.ofMul (hr i)
    ext m
    exact congr(((($h3 (Multiplicative.toAdd m)).toMul : kˣ) : k))
  exact ⟨torusPoint s, by rw [← h2]; exact (map_pow torusPointHom s n).symm⟩

/-- A split torus whose character lattice is finitely generated is of finite type. -/
instance locallyOfFiniteType_splitTorus [Module.Finite ℤ M] :
    LocallyOfFiniteType (splitTorus k M).hom := by
  have : AddMonoid.FG M := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))).2 ?_
  exact RingHom.finiteType_algebraMap.2
    (inferInstance : Algebra.FiniteType k (AddMonoidAlgebra k M))

end DCAG.Toric
