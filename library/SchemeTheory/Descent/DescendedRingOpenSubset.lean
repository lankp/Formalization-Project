/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescendedRingOpenSubset.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.OpenSubsetFaithfullyFlatBaseChange
public import SchemeTheory.Descent.Modules.AlgebraDescentFromPushout

/-!
# The ring of invariants of a descent datum on an algebra

## Main results

* `Algebra.IsPushout.of_bijective_productMap`: if `A ⊗[R] C₀ → C` is bijective for a subalgebra `C₀`
  of `C`, then `C` is the base change of `C₀`.
* `ModuleCat.isPushout_descentInvariants_of_isPushout`: an algebra with descent datum along a
  faithfully flat ring map is the base change of its ring of invariants.

## References

* [Stacks Project, Tag 023N](https://stacks.math.columbia.edu/tag/023N)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct AlgebraicGeometry

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Let `C` be an `A`-algebra and `C₀` an `R`-subalgebra of `C`. If the map `A ⊗[R] C₀ → C`,
`a ⊗ c ↦ a · c`, is bijective, then `C` is the pushout of `A` and `C₀` over `R`. -/
theorem Algebra.IsPushout.of_bijective_productMap (R A C : Type u) [CommRing R] [CommRing A]
    [CommRing C] [Algebra R A] [Algebra A C] [Algebra R C] [IsScalarTower R A C]
    (C₀ : Subalgebra R C)
    (h : Function.Bijective
      (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A C) C₀.val)) :
    Algebra.IsPushout R A C₀ C := by
  have hb : Function.Bijective
      (Algebra.TensorProduct.productLeftAlgHom (R := R) (Algebra.ofId A C) C₀.val) := h
  refine Algebra.IsPushout.of_equiv (AlgEquiv.ofBijective _ hb) ?_
  ext x
  change Algebra.TensorProduct.productLeftAlgHom (R := R) (Algebra.ofId A C) C₀.val
      ((1 : A) ⊗ₜ[R] x) = (x : C)
  simp

namespace ModuleCat

variable {R A C : Type u} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra A C]
    [Algebra R C] [IsScalarTower R A C] {P Q : CommRingCat.{u}}
    {iC : CommRingCat.of C ⟶ P} {iA : CommRingCat.of A ⟶ P}
    {kA : CommRingCat.of A ⟶ Q} {kC : CommRingCat.of C ⟶ Q}

variable (hP : IsPushout (CommRingCat.ofHom (algebraMap R C))
      (CommRingCat.ofHom (algebraMap R A)) iC iA)
    (hQ : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R C)) kA kC)
    (Φ : P ≅ Q)
    (h1 : CommRingCat.ofHom (algebraMap A C) ≫ iC ≫ Φ.hom = kA)
    (h2 : iA ≫ Φ.hom = CommRingCat.ofHom (algebraMap A C) ≫ kC)

include h1 h2 in
/-- Let `R → A` be faithfully flat and `C` an `A`-algebra with an isomorphism
`Φ : C ⊗[R] A ≅ A ⊗[R] C` over `A ⊗[R] A` whose unit is coassociative. Then `C` is the base change
to `A` of its `R`-subalgebra of invariants. -/
theorem isPushout_descentInvariants_of_isPushout [Module.FaithfullyFlat R A]
    (hkey : ∀ c : C,
      LinearMap.lTensor A (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2))
          (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2) c) =
        LinearMap.lTensor A (TensorProduct.mk R A C 1)
          (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2) c)) :
    Algebra.IsPushout R A
      (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C :=
  Algebra.IsPushout.of_bijective_productMap R A C _
    (bijective_productMap_descentInvariants_of_isPushout hP hQ Φ h1 h2 hkey)

end ModuleCat
