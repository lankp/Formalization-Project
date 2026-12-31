/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.MonoidScheme
public import SchemeTheory.ToricSchemes.Points

/-!
# The points of an affine monoid scheme

The points of the spectrum of $k[S]$ with values in the field `k` are the homomorphisms from `S` to
the multiplicative monoid of `k`.  The torus acts on them by multiplication.

## Main definitions

* `DCAG.Toric.monoidPoint`: the point of a homomorphism.

## Main results

* `DCAG.Toric.monoidPoint_injective`, `DCAG.Toric.monoidPoint_surjective`: the points are the
  homomorphisms.
* `DCAG.Toric.torusPoint_smul_monoidPoint`: the action of the torus.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 1.

## Tags

monoid scheme, torus, rational point
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {S : Type u} [AddCommMonoid S] {M : Type u} [AddCommGroup M]

/-- The point of the spectrum of $k[S]$ that is given by a homomorphism `s` from `S` to the
multiplicative monoid of `k`: the value of $χ^m$ at it is $s(m)$. -/
noncomputable def monoidPoint (s : Multiplicative S →* k) :
    𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k S :=
  Over.homMk (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k S s).toRingHom)) <| by
    refine (Spec.map_comp _ _).symm.trans ?_
    rw [← CommRingCat.ofHom_comp]
    exact (congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
      (AddMonoidAlgebra.lift k k S s).comp_algebraMap).trans (Spec.map_id _)

theorem monoidPoint_left (s : Multiplicative S →* k) : (monoidPoint s).left =
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k S s).toRingHom) :=
  rfl

theorem monoidPoint_injective :
    Function.Injective (monoidPoint : (Multiplicative S →* k) → (𝟙_ _ ⟶ monoidScheme k S)) := by
  intro s t h
  have h1 := Spec.map_injective congr(($h).left)
  exact (AddMonoidAlgebra.lift k k S).injective (AlgHom.ext fun x ↦ congr($h1 x))

/-- Every point of the spectrum of $k[S]$ is given by a homomorphism from `S` to `k`. -/
theorem monoidPoint_surjective :
    Function.Surjective (monoidPoint : (Multiplicative S →* k) → (𝟙_ _ ⟶ monoidScheme k S)) := by
  intro p
  let f : (.of (AddMonoidAlgebra k S) : CommRingCat) ⟶ .of k := Spec.preimage p.left
  have hf : CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k S)) ≫ f = 𝟙 _ := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans (Eq.trans ?_ (Spec.map_id _).symm)
    exact (congrArg (· ≫ _) (Spec.map_preimage p.left)).trans (Over.w p)
  let φ : AddMonoidAlgebra k S →ₐ[k] k := { f.hom with commutes' a := congr($hf a) }
  refine ⟨(AddMonoidAlgebra.lift k k S).symm φ, ?_⟩
  ext1
  refine Eq.trans ?_ (Spec.map_preimage p.left)
  exact congrArg (fun g : AddMonoidAlgebra k S →ₐ[k] k ↦ Spec.map (CommRingCat.ofHom g.toRingHom))
    ((AddMonoidAlgebra.lift k k S).apply_symm_apply φ)

/-- The product of two points of the monoid scheme is given by the product of the homomorphisms. -/
theorem monoidPoint_mul (s t : Multiplicative S →* k) :
    (monoidPoint (s * t) : 𝟙_ _ ⟶ monoidScheme k S) = monoidPoint s * monoidPoint t := by
  let a (t : Multiplicative S →* k) : AddMonoidAlgebra k S →ₐ[k] AddMonoidAlgebra k S :=
    (Algebra.ofId k _).comp (AddMonoidAlgebra.lift k k S t)
  have h1 (t : Multiplicative S →* k) :
      toUnit (monoidScheme k S) ≫ monoidPoint t = Spec.mapMulEquiv (.toConv (a t)) := by
    ext1
    exact (Spec.map_comp _ _).symm
  have h2 : WithConv.toConv (a (s * t)) = .toConv (a s) * .toConv (a t) := by
    apply WithConv.ofConv_injective
    ext m
    simp [a, AlgHom.convMul_def]
  have h3 (p : 𝟙_ _ ⟶ monoidScheme k S) :
      η[monoidScheme k S] ≫ toUnit (monoidScheme k S) ≫ p = p := by
    rw [comp_toUnit_assoc, toUnit_unit, Category.id_comp]
  rw [← h3 (monoidPoint (s * t)), h1, h2, map_mul, ← h1, ← h1, ← MonObj.comp_mul, h3]

/-- The image of a point of the torus in the spectrum of $k[S]$. -/
theorem torusPoint_comp_monoidSchemeMap (f : S →+ M) (t : Multiplicative M →* k) :
    torusPoint t ≫ monoidSchemeMap k f = monoidPoint (t.comp f.toMultiplicative) := by
  ext1
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
  refine congrArg AlgHom.toRingHom (show (AddMonoidAlgebra.lift k k M t).comp
    (AddMonoidAlgebra.mapDomainAlgHom k k f) = _ from ?_)
  ext m
  simp

/-- The action of a point of the torus on a point of the spectrum of $k[S]$. -/
theorem torusPoint_smul_monoidPoint (f : S →+ M) (t : Multiplicative M →* k)
    (s : Multiplicative S →* k) :
    letI := monoidSchemeAction k f
    torusPoint t • monoidPoint s = monoidPoint (t.comp f.toMultiplicative * s) := by
  let := monoidSchemeAction k f
  rw [monoidPoint_mul, ← torusPoint_comp_monoidSchemeMap, Hom.mul_def, Hom.smul_def,
    ← lift_whiskerRight_assoc]
  rfl

end DCAG.Toric
