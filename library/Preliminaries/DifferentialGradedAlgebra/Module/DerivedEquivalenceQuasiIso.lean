/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedEquivalenceQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedEquivalenceBimodule
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.ExtLinear
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleCohomology
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleCompact
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-isomorphisms of differential graded algebras give derived equivalences

Let `φ : (A, d) → (B, d)` be a homomorphism of differential graded algebras that induces an
isomorphism on cohomology. Then $$- \otimes_A^{\mathbf L} B : D(A, \text{d}) \longrightarrow D(B,
\text{d})$$ is an equivalence, with quasi-inverse the restriction `N ↦ N_A`.

The class of `B` in `D(B, d)` is compact and a weak generator, and the map `H^k(A) → Hom(B, B[k])`
is `H^k(φ)` followed by the bijection `H^k(B) ≅ Hom(B, B[k])`. So Tag 09S7 applies to the bimodule
`B`, and `RHom(B, -)` is restriction of scalars.

## Main definitions

* `DifferentialGradedAlgebra.Hom.cohomologyMap`: the map `H^k(A) → H^k(B)`
* `DifferentialGraded.Bimodule.derivedExtensionEquivalence`: the equivalence

## Main results

* `DifferentialGraded.Bimodule.bijective_cohomologyEndomorphismComparison_regular_iff`: the map
  `H^k(A) → Hom(B, B[k])` is bijective if and only if `H^k(φ)` is

## References

* [Stacks Project, Tag 09S6](https://stacks.math.columbia.edu/tag/09S6)
* [Stacks Project, Tag 09S7](https://stacks.math.columbia.edu/tag/09S7)
* [Stacks Project, Tag 0BYX](https://stacks.math.columbia.edu/tag/0BYX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule

universe u

attribute [local implicit_reducible] DifferentialGradedModule.toCochainComplex
  DifferentialGraded.Bimodule.regular

namespace DifferentialGradedAlgebra

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- The image of a cocycle of degree `k` under a homomorphism of differential graded algebras. -/
def Hom.cocycleMap (φ : A.Hom B) (k : ℤ) (a : A.Cocycle k) : B.Cocycle k :=
  ⟨⟨φ.toAlgebraHom a.1, φ.map_grading k a.1 a.1.property⟩, by
    change B.d (φ.toAlgebraHom (a.1 : A.A)) = 0
    rw [← φ.map_d, show A.d (a.1 : A.A) = 0 from a.2, map_zero]⟩

/-- The value of `cocycleMap` on a cocycle is its image. -/
@[simp] theorem Hom.cocycleMap_val (φ : A.Hom B) (k : ℤ) (a : A.Cocycle k) :
    ((φ.cocycleMap k a).1 : B.A) = φ.toAlgebraHom a.1 :=
  rfl

/-- The map `H^k(A) → H^k(B)` induced by a homomorphism of differential graded algebras. -/
def Hom.cohomologyMap (φ : A.Hom B) (k : ℤ) : A.Cohomology k → B.Cohomology k :=
  Quotient.map (φ.cocycleMap k) (by
    rintro a b ⟨c, hc⟩
    refine ⟨⟨φ.toAlgebraHom c, φ.map_grading (k - 1) c c.property⟩, ?_⟩
    change φ.toAlgebraHom (a.1 : A.A) - φ.toAlgebraHom (b.1 : A.A) =
      B.d (φ.toAlgebraHom (c : A.A))
    rw [← map_sub, ← φ.map_d, hc])

/-- The value of `cohomologyMap` on the class of a cocycle is the class of its image. -/
@[simp] theorem Hom.cohomologyMap_mk (φ : A.Hom B) (k : ℤ) (a : A.Cocycle k) :
    φ.cohomologyMap k (Quotient.mk _ a) = Quotient.mk _ (φ.cocycleMap k a) :=
  rfl

end DifferentialGradedAlgebra

namespace DifferentialGraded.Bimodule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- On the bimodule `B`, left multiplication by `a ∈ A^k` is left multiplication by `φ a`. -/
theorem leftMultiplication_regular (φ : A.Hom B) (k : ℤ) (a : A.grading k) :
    (Bimodule.regular φ).leftMultiplication k a =
      regularHomogeneousMul B k ⟨φ.toAlgebraHom a, φ.map_grading k a a.property⟩ := by
  refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
  induction x using DirectSum.Decomposition.inductionOn (regularModule B).grading with
  | zero => simp only [map_zero]
  | @homogeneous p x =>
    rw [leftMultiplication_apply (Bimodule.regular φ) k p a x,
      regularHomogeneousMul_val_apply]
    exact regularBimoduleStructure_action φ k p a x
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The action `B ⟶ B[k]` of a cocycle `a` of `A` on the bimodule `B` is left multiplication by the
cocycle `φ a`. -/
theorem cocycleAction_regular (φ : A.Hom B) (k : ℤ) (a : A.Cocycle k) :
    (Bimodule.regular φ).cocycleAction k a = regularCocycleHom B k (φ.cocycleMap k a) := by
  refine DifferentialGradedModule.Hom.ext ?_
  rw [cocycleAction_toFun, regularCocycleHom_toFun]
  exact congrArg Subtype.val (leftMultiplication_regular ..)

/-- The map `H^k(A) → Hom(B, B[k])` in `D(B, d)` is `H^k(φ)` followed by the map
`H^k(B) → Hom(B, B[k])`. -/
theorem cohomologyEndomorphismComparison_regular (φ : A.Hom B) (k : ℤ) :
    (Bimodule.regular φ).cohomologyEndomorphismComparison k =
      cohomologyToDerivedCategory B k ∘ φ.cohomologyMap k := by
  funext x
  refine Quotient.inductionOn x fun a ↦ ?_
  rw [cohomologyEndomorphismComparison_mk]
  exact congrArg _ (cocycleAction_regular φ k a)

/-- The map `H^k(A) → Hom(B, B[k])` in `D(B, d)` is bijective if and only if `H^k(φ)` is. -/
theorem bijective_cohomologyEndomorphismComparison_regular_iff (φ : A.Hom B) (k : ℤ) :
    Function.Bijective ((Bimodule.regular φ).cohomologyEndomorphismComparison k) ↔
      Function.Bijective (φ.cohomologyMap k) := by
  rw [cohomologyEndomorphismComparison_regular]
  exact (cohomologyToDerivedCategory_bijective B k).of_comp_iff' _

/-- The class of the bimodule `B` in `D(B, d)` is compact. -/
instance isCompactObject_q_regular (φ : A.Hom B) :
    IsCompactObject.{u} ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj
      (Bimodule.regular φ).rightModule) :=
  isCompactObject_q_regularModule B

/-- Let `φ : A → B` be a homomorphism of differential graded algebras that induces an isomorphism on
cohomology. Then extension of scalars `- ⊗_A^𝐋 B` and restriction of scalars are an equivalence
`D(A, d) ≌ D(B, d)`. -/
@[stacks 09S6 "the equivalence with restriction of scalars as quasi-inverse"]
def derivedExtensionEquivalence (φ : A.Hom B)
    (hφ : ∀ k : ℤ, Function.Bijective (φ.cohomologyMap k)) :
    derivedCategory A ≌ derivedCategory B :=
  (derivedTensorEquivalence (Bimodule.regular φ)
      ((ObjectProperty.isWeakTriangulatedGenerator_singleton_iff_forall_hom_eq_zero _).1
        (isWeakTriangulatedGenerator_q_regularModule B))
      fun k ↦ (bijective_cohomologyEndomorphismComparison_regular_iff φ k).2
        (hφ k)).changeInverse
    (DerivedHomData.functorIsoDerivedRestriction φ
      (derivedHomData A B (regularModule B) (regularBimoduleStructure φ)))

/-- The functor of the equivalence is `- ⊗_A^𝐋 B`. -/
@[stacks 09S6 "the functor of the equivalence is extension of scalars"]
theorem derivedExtensionEquivalence_functor (φ : A.Hom B)
    (hφ : ∀ k : ℤ, Function.Bijective (φ.cohomologyMap k)) :
    (derivedExtensionEquivalence φ hφ).functor = derivedTensorFunctor (Bimodule.regular φ) :=
  rfl

end DifferentialGraded.Bimodule

end
