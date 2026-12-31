/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SyntomicBaseChange/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.LocalRing.ResidueField.FiberBaseChange
public import Preliminaries.CommutativeAlgebra.Syntomic.SyntomicAt

/-!
# Base change of complete intersection fibres

## Main results

* `DCAG.SyntomicBaseChange.isCompleteIntersection_fiber_baseChange_iff`: let `R → A` be of finite
  type, `A' = R' ⊗_R A`, and `q'` a prime of `A'` over the primes `q` of `A`, `p'` of `R'` and `p`
  of `R`. Then `κ(p') ⊗_{R'} A'_{q'}` is a complete intersection if and only if `κ(p) ⊗_R A_q` is.

## References

* [Stacks 02V3](https://stacks.math.columbia.edu/tag/02V3), Lemma 29.30.12.
* [Stacks 00SI](https://stacks.math.columbia.edu/tag/00SI), Lemma 10.135.10.
-/

@[expose] public section

open scoped TensorProduct

open Algebra.TensorProduct (includeRight)

universe u

namespace DCAG.SyntomicBaseChange

private theorem isScalarTower_fiber_map {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (p : Ideal R) [p.IsPrime] (f : A →ₐ[R] B) :
    letI := (Algebra.TensorProduct.map (.id p.ResidueField p.ResidueField) f).toRingHom.toAlgebra
    IsScalarTower p.ResidueField (p.Fiber A) (p.Fiber B) :=
  letI := (Algebra.TensorProduct.map (.id p.ResidueField p.ResidueField) f).toRingHom.toAlgebra
  .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]

/-- A prime `q'` of `A'` over `q` and `p'` is the contraction of a prime of `κ(p') ⊗[R'] A'`, whose
contraction to `κ(p) ⊗[R] A` lies over `q`. -/
private theorem exists_prime_fiber_comap_eq {R R' A A' : Type u}
    [CommRing R] [CommRing R'] [CommRing A] [CommRing A'] [Algebra R R'] [Algebra R A]
    [Algebra R A'] [Algebra R' A'] [Algebra A A'] [IsScalarTower R R' A'] [IsScalarTower R A A']
    [Algebra.IsPushout R R' A A'] (p : Ideal R) [p.IsPrime] (q : Ideal A) (p' : Ideal R')
    [p'.IsPrime] [p'.LiesOver p] (q' : Ideal A') [q'.IsPrime] [q'.LiesOver q] [q'.LiesOver p'] :
    letI := Ideal.residueFieldAlgebra p p'
    haveI := Ideal.isScalarTower_residueField p p'
    letI := Ideal.Fiber.baseChangeAlgebra R R' A A' p p'
    ∃ (Q' : Ideal (p'.Fiber A')) (_ : Q'.IsPrime),
      Q'.comap (includeRight : A' →ₐ[R'] p'.Fiber A') = q' ∧
        (Q'.comap (algebraMap (p.Fiber A) (p'.Fiber A'))).comap
          (includeRight : A →ₐ[R] p.Fiber A) = q := by
  let := Ideal.residueFieldAlgebra p p'
  have := Ideal.isScalarTower_residueField p p'
  let := Ideal.Fiber.baseChangeAlgebra R R' A A' p p'
  obtain ⟨Q', hQ', hQ'q'⟩ :=
    Ideal.Fiber.exists_comap_includeRight_eq q' p' (Ideal.over_def q' p').symm
  refine ⟨Q', hQ', hQ'q', ?_⟩
  have hmem (b : A') : (includeRight b : p'.Fiber A') ∈ Q' ↔ b ∈ q' := by
    simp [← hQ'q']
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap,
    Ideal.Fiber.algebraMap_baseChange_includeRight R R' A A' p p', hmem, Ideal.over_def q' q,
    Ideal.mem_comap]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `R → A` be of finite type, `A' = R' ⊗_R A`, and `q'` a prime of `A'` over the primes `q` of
`A`, `p'` of `R'` and `p` of `R`. Then `κ(p') ⊗_{R'} A'_{q'}` is a complete intersection over
`κ(p')` if and only if `κ(p) ⊗_R A_q` is one over `κ(p)`. -/
theorem isCompleteIntersection_fiber_baseChange_iff
    {R R' A A' : Type u} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
    [Algebra R R'] [Algebra R A] [Algebra R A'] [Algebra R' A'] [Algebra A A']
    [IsScalarTower R R' A'] [IsScalarTower R A A'] [Algebra.IsPushout R R' A A']
    [Algebra.FiniteType R A]
    (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime] [q.LiesOver p]
    (p' : Ideal R') [p'.IsPrime] [p'.LiesOver p]
    (q' : Ideal A') [q'.IsPrime] [q'.LiesOver q] [q'.LiesOver p'] :
    IsCompleteIntersection p'.ResidueField (p'.Fiber (Localization.AtPrime q')) ↔
      IsCompleteIntersection p.ResidueField (p.Fiber (Localization.AtPrime q)) := by
  let := Ideal.residueFieldAlgebra p p'
  have := Ideal.isScalarTower_residueField p p'
  let := Ideal.Fiber.baseChangeAlgebra R R' A A' p p'
  have := Ideal.Fiber.isScalarTower_baseChange R R' A A' p p'
  have := Ideal.Fiber.isPushout_baseChange R R' A A' p p'
  obtain ⟨Q', hQ', hQ'q', hQq⟩ := exists_prime_fiber_comap_eq p q p' q'
  let Q : Ideal (p.Fiber A) := Q'.comap (algebraMap (p.Fiber A) (p'.Fiber A'))
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have : Q'.LiesOver Q := ⟨rfl⟩
  have := Ideal.Fiber.isLocalization_atPrime p Q q hQq (Localization.AtPrime q)
  have := Ideal.Fiber.isLocalization_atPrime p' Q' q' hQ'q' (Localization.AtPrime q')
  let := (Algebra.TensorProduct.map (AlgHom.id p.ResidueField p.ResidueField)
    (IsScalarTower.toAlgHom R A (Localization.AtPrime q))).toRingHom.toAlgebra
  let := (Algebra.TensorProduct.map (AlgHom.id p'.ResidueField p'.ResidueField)
    (IsScalarTower.toAlgHom R' A' (Localization.AtPrime q'))).toRingHom.toAlgebra
  have := isScalarTower_fiber_map p (IsScalarTower.toAlgHom R A (Localization.AtPrime q))
  have := isScalarTower_fiber_map p' (IsScalarTower.toAlgHom R' A' (Localization.AtPrime q'))
  exact Algebra.IsPushout.isCompleteIntersection_localization_atPrime_iff p.ResidueField
    p'.ResidueField (p.Fiber A) (p'.Fiber A') Q Q'
    (p.Fiber (Localization.AtPrime q)) (p'.Fiber (Localization.AtPrime q'))

end DCAG.SyntomicBaseChange
