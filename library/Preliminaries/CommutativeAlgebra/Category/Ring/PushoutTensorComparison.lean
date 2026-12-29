/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/Ring/PushoutTensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# A pushout square of commutative rings as a tensor product

`CommRingCat.isPushout_tensorProduct` says that the tensor product square is a pushout.  This
file reads an arbitrary pushout square `R → A`, `R → B`, `A → P`, `B → P` of commutative rings
the other way round: it produces the `R`-linear identification `A ⊗[R] B ≃ P` which multiplies
the two images together, and records its value on a pure tensor.

Also proved is that raising the universe of the rings in a pushout square again gives a pushout
square, and that in a pushout square along a surjection the kernel of the opposite map is the
extension of the kernel of the surjection.

## Main definitions

* `CommRingCat.pushoutTensorLinearEquiv`: the `R`-linear identification `A ⊗[R] B ≃ₗ[R] P`
  attached to a pushout square of commutative rings.

## Main results

* `CommRingCat.pushoutTensorLinearEquiv_tmul`: it sends `a ⊗ₜ b` to the product of the images
  of `a` and `b`.

## Implementation notes

The identification is built from `CategoryTheory.IsPushout.isoIsPushout` against
`CommRingCat.isPushout_tensorProduct`, so it is the canonical comparison and not an arbitrary
isomorphism.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u v r

namespace CommRingCat

/-- The `R`-linear identification `A ⊗[R] B ≃ₗ[R] P` attached to a pushout square of commutative
rings, where `P` is an `R`-algebra through the composite `R → A → P`. -/
noncomputable def pushoutTensorLinearEquiv
    (R A B P : CommRingCat.{r}) (f : R ⟶ A) (g : R ⟶ B)
    (l : A ⟶ P) (r : B ⟶ P) (h : IsPushout f g l r) :
    letI : Algebra R A := f.hom.toAlgebra
    letI : Algebra R B := g.hom.toAlgebra
    letI : Algebra R P := (f ≫ l).hom.toAlgebra
    A ⊗[R] B ≃ₗ[R] P := by
  letI : Algebra R A := f.hom.toAlgebra
  letI : Algebra R B := g.hom.toAlgebra
  letI : Algebra R P := (f ≫ l).hom.toAlgebra
  let ht := CommRingCat.isPushout_tensorProduct R A B
  let E := ht.isoIsPushout A B h
  let e := E.commRingCatIsoToRingEquiv
  have he (a : A) (b : B) : e (a ⊗ₜ[R] b) = l.hom a * r.hom b := by
    have hl := congrArg (fun k : CommRingCat.of A ⟶ P => k.hom a) (ht.inl_isoIsPushout_hom A B h)
    have hr := congrArg (fun k : CommRingCat.of B ⟶ P => k.hom b) (ht.inr_isoIsPushout_hom A B h)
    change e (a ⊗ₜ[R] 1) = l.hom a at hl
    change e (1 ⊗ₜ[R] b) = r.hom b at hr
    rw [← hl, ← hr, ← map_mul]
    simp
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro c x
  change e (c • x) = (f ≫ l).hom c * e x
  rw [Algebra.smul_def, map_mul]
  congr 1
  change e (f.hom c ⊗ₜ[R] 1) = l.hom (f.hom c)
  rw [he, map_one, mul_one]

/-- `CommRingCat.pushoutTensorLinearEquiv` sends `a ⊗ₜ b` to the product of the images of `a` and
`b` in the pushout. -/
theorem pushoutTensorLinearEquiv_tmul
    (R A B P : CommRingCat.{r}) (f : R ⟶ A) (g : R ⟶ B)
    (l : A ⟶ P) (r : B ⟶ P) (h : IsPushout f g l r) (a : A) (b : B) :
    letI : Algebra R A := f.hom.toAlgebra
    letI : Algebra R B := g.hom.toAlgebra
    letI : Algebra R P := (f ≫ l).hom.toAlgebra
    pushoutTensorLinearEquiv R A B P f g l r h (a ⊗ₜ[R] b) = l.hom a * r.hom b := by
  let _ : Algebra R A := f.hom.toAlgebra
  let _ : Algebra R B := g.hom.toAlgebra
  let _ : Algebra R P := (f ≫ l).hom.toAlgebra
  let ht := CommRingCat.isPushout_tensorProduct R A B
  let e := (ht.isoIsPushout A B h).commRingCatIsoToRingEquiv
  have hl := congrArg (fun k : CommRingCat.of A ⟶ P => k.hom a) (ht.inl_isoIsPushout_hom A B h)
  have hr := congrArg (fun k : CommRingCat.of B ⟶ P => k.hom b) (ht.inr_isoIsPushout_hom A B h)
  change e (a ⊗ₜ[R] 1) = l.hom a at hl
  change e (1 ⊗ₜ[R] b) = r.hom b at hr
  change e (a ⊗ₜ[R] b) = _
  rw [← hl, ← hr, ← map_mul]
  simp

end CommRingCat

end
