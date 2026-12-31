/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/AlgebraDescentFromPushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Modules.AlgebraCocycle

/-!
# Descent data of algebras given by pushout squares

Let `A` be an `R`-algebra and `C` an `A`-algebra. A descent datum on `C` is given by two pushout
squares of commutative rings

```
R ----→ C            R ----→ A
|       |            |       |
↓       ↓            ↓       ↓
A ----→ P            C ----→ Q
```

and an isomorphism `Φ : P ≅ Q` over `A ⊗[R] A`.

## Main definitions

* `CommRingCat.tensorProductIsoOfIsPushout`: the isomorphism of `A ⊗[R] B` with the pushout.
* `ModuleCat.algebraTransitionOfPushout`: the isomorphism `C ⊗[R] A ≃ A ⊗[R] C` given by `Φ`.

## Main results

* `ModuleCat.unitCoassoc_of_cocycle`: the coaction `C ⟶ A ⊗[R] C` is coassociative if the cocycle
  condition holds for a pushout `A ⊗[R] (A ⊗[R] C)`.
* `ModuleCat.bijective_productMap_descentInvariants_of_isPushout`: if `A` is faithfully flat over
  `R` and `c ↦ Φ c` is coassociative, then `C` is the base change of its subalgebra of invariants.

## References

* [Stacks Project, Tag 023G](https://stacks.math.columbia.edu/tag/023G)
* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace CommRingCat

/-- If `f ≫ g = k`, then `g (f x) = k x`. -/
private lemma comp_apply_of_comp_eq {X Y Z : CommRingCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : f ≫ g = k) (x : X) : g.hom (f.hom x) = k.hom x := by
  rw [← h]; rfl

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {P : CommRingCat.{u}} {iA : CommRingCat.of A ⟶ P} {iB : CommRingCat.of B ⟶ P}

/-- The isomorphism of the tensor product `A ⊗[R] B` with a pushout of `A` and `B` over `R`. -/
def tensorProductIsoOfIsPushout
    (h : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R B)) iA iB) :
    CommRingCat.of (A ⊗[R] B) ≅ P :=
  (CommRingCat.isPushout_tensorProduct R A B).isoIsPushout _ _ h

/-- The isomorphism sends `a ⊗ 1` to the image of `a`. -/
lemma tensorProductIsoOfIsPushout_hom_tmul_one
    (h : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R B)) iA iB) (a : A) :
    (tensorProductIsoOfIsPushout h).hom.hom (a ⊗ₜ[R] (1 : B)) = iA.hom a :=
  comp_apply_of_comp_eq
    ((CommRingCat.isPushout_tensorProduct R A B).inl_isoIsPushout_hom _ _ h) a

/-- The isomorphism sends `1 ⊗ b` to the image of `b`. -/
lemma tensorProductIsoOfIsPushout_hom_one_tmul
    (h : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R B)) iA iB) (b : B) :
    (tensorProductIsoOfIsPushout h).hom.hom ((1 : A) ⊗ₜ[R] b) = iB.hom b :=
  comp_apply_of_comp_eq
    ((CommRingCat.isPushout_tensorProduct R A B).inr_isoIsPushout_hom _ _ h) b

/-- The inverse isomorphism sends the image of `a` to `a ⊗ 1`. -/
lemma tensorProductIsoOfIsPushout_inv_left
    (h : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R B)) iA iB) (a : A) :
    (tensorProductIsoOfIsPushout h).inv.hom (iA.hom a) = a ⊗ₜ[R] (1 : B) :=
  comp_apply_of_comp_eq
    ((CommRingCat.isPushout_tensorProduct R A B).inl_isoIsPushout_inv _ _ h) a

/-- The inverse isomorphism sends the image of `b` to `1 ⊗ b`. -/
lemma tensorProductIsoOfIsPushout_inv_right
    (h : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R B)) iA iB) (b : B) :
    (tensorProductIsoOfIsPushout h).inv.hom (iB.hom b) = (1 : A) ⊗ₜ[R] b :=
  comp_apply_of_comp_eq
    ((CommRingCat.isPushout_tensorProduct R A B).inr_isoIsPushout_inv _ _ h) b

end CommRingCat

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

/-- A pure tensor `a ⊗ b` is the product of `a ⊗ 1` and `1 ⊗ b`. -/
private lemma tmul_eq_tmul_one_mul_one_tmul {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (a : A) (b : B) :
    a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The isomorphism `C ⊗[R] A ≃ A ⊗[R] C` of rings given by `Φ`. -/
def ringTransitionOfPushout : (C ⊗[R] A) ≃+* (A ⊗[R] C) :=
  (CommRingCat.tensorProductIsoOfIsPushout hP ≪≫ Φ ≪≫
      (CommRingCat.tensorProductIsoOfIsPushout hQ).symm).commRingCatIsoToRingEquiv

omit [Algebra A C] [IsScalarTower R A C] in
/-- The values of `ringTransitionOfPushout`. -/
lemma ringTransitionOfPushout_apply (x : C ⊗[R] A) :
    ringTransitionOfPushout hP hQ Φ x =
      (CommRingCat.tensorProductIsoOfIsPushout hQ).inv.hom
        (Φ.hom.hom ((CommRingCat.tensorProductIsoOfIsPushout hP).hom.hom x)) := rfl

omit [Algebra A C] [IsScalarTower R A C] in
/-- The isomorphism `ringTransitionOfPushout` sends `c ⊗ a` to `Φ (c * a)`. -/
lemma ringTransitionOfPushout_tmul (c : C) (a : A) :
    ringTransitionOfPushout hP hQ Φ (c ⊗ₜ[R] a) =
      (CommRingCat.tensorProductIsoOfIsPushout hQ).inv.hom
        (Φ.hom.hom (iC.hom c * iA.hom a)) := by
  rw [tmul_eq_tmul_one_mul_one_tmul, map_mul, ringTransitionOfPushout_apply,
    ringTransitionOfPushout_apply,
    CommRingCat.tensorProductIsoOfIsPushout_hom_tmul_one,
    CommRingCat.tensorProductIsoOfIsPushout_hom_one_tmul, ← map_mul, ← map_mul]

variable (h1 : CommRingCat.ofHom (algebraMap A C) ≫ iC ≫ Φ.hom = kA)
    (h2 : iA ≫ Φ.hom = CommRingCat.ofHom (algebraMap A C) ≫ kC)

omit [IsScalarTower R A C] in
include h1 h2 in
/-- If `Φ` is an isomorphism over `A ⊗[R] A`, then so is `ringTransitionOfPushout`. -/
lemma ringTransitionOfPushout_algebraMap_tmul (a b : A) :
    ringTransitionOfPushout hP hQ Φ (algebraMap A C a ⊗ₜ[R] b) =
      a ⊗ₜ[R] algebraMap A C b := by
  have e1 : Φ.hom.hom (iC.hom (algebraMap A C a)) = kA.hom a := by
    exact CommRingCat.comp_apply_of_comp_eq h1 a
  have e2 : Φ.hom.hom (iA.hom b) = kC.hom (algebraMap A C b) := by
    exact CommRingCat.comp_apply_of_comp_eq h2 b
  rw [tmul_eq_tmul_one_mul_one_tmul, map_mul, ringTransitionOfPushout_apply,
    ringTransitionOfPushout_apply,
    CommRingCat.tensorProductIsoOfIsPushout_hom_tmul_one,
    CommRingCat.tensorProductIsoOfIsPushout_hom_one_tmul, e1, e2,
    CommRingCat.tensorProductIsoOfIsPushout_inv_left,
    CommRingCat.tensorProductIsoOfIsPushout_inv_right,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

include h1 h2 in
/-- The isomorphism `C ⊗[R] A ≃ A ⊗[R] C` of `R`-algebras given by an isomorphism `Φ` over
`A ⊗[R] A`. -/
def algebraTransitionOfPushout : (C ⊗[R] A) ≃ₐ[R] (A ⊗[R] C) :=
  { ringTransitionOfPushout hP hQ Φ with
    commutes' := fun r ↦ by
      have := ringTransitionOfPushout_algebraMap_tmul hP hQ Φ h1 h2 (algebraMap R A r) 1
      rw [← IsScalarTower.algebraMap_apply, map_one] at this
      exact this }

/-- The isomorphism `algebraTransitionOfPushout` sends `c ⊗ a` to `Φ (c * a)`. -/
lemma algebraTransitionOfPushout_tmul (c : C) (a : A) :
    algebraTransitionOfPushout hP hQ Φ h1 h2 (c ⊗ₜ[R] a) =
      (CommRingCat.tensorProductIsoOfIsPushout hQ).inv.hom
        (Φ.hom.hom (iC.hom c * iA.hom a)) :=
  ringTransitionOfPushout_tmul hP hQ Φ c a

/-- The isomorphism `algebraTransitionOfPushout` is one over `A ⊗[R] A`. -/
lemma algebraTransitionOfPushout_algebraMap_tmul (a b : A) :
    algebraTransitionOfPushout hP hQ Φ h1 h2 (algebraMap A C a ⊗ₜ[R] b) =
      a ⊗ₜ[R] algebraMap A C b :=
  ringTransitionOfPushout_algebraMap_tmul hP hQ Φ h1 h2 a b

/-- The map `algebraUnitTransition` of `algebraTransitionOfPushout` sends `c` to `Φ c`. -/
lemma algebraUnitTransition_algebraTransitionOfPushout (c : C) :
    algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2) c =
      (CommRingCat.tensorProductIsoOfIsPushout hQ).inv.hom (Φ.hom.hom (iC.hom c)) := by
  rw [algebraUnitTransition_apply, algebraTransitionOfPushout_tmul, map_one, mul_one]

section Coassociativity

variable {Q₃ : CommRingCat.{u}} {i₃ : CommRingCat.of A ⟶ Q₃} {j₃ : Q ⟶ Q₃}

omit [Algebra A C] [IsScalarTower R A C] in
/-- Let `Q₃` be the pushout `A ⊗[R] (A ⊗[R] C)`. A ring map `Λ : A ⊗[R] C ⟶ Q₃` that is `a ↦ a ⊗ 1`
on `A` and `c ↦ 1 ⊗ g c` on `C` is `id ⊗ g`. -/
private lemma tensorProductIsoOfIsPushout_hom_lTensor {j : CommRingCat.of (A ⊗[R] C) ⟶ Q₃}
    (hQ₃ : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R (A ⊗[R] C))) i₃ j)
    (Λ : CommRingCat.of (A ⊗[R] C) ⟶ Q₃) (g : C →ₗ[R] A ⊗[R] C)
    (h₁ : ∀ a : A, Λ.hom (a ⊗ₜ 1) = i₃.hom a) (h₂ : ∀ c : C, Λ.hom (1 ⊗ₜ c) = j.hom (g c))
    (x : A ⊗[R] C) :
    (CommRingCat.tensorProductIsoOfIsPushout hQ₃).hom.hom (LinearMap.lTensor A g x) = Λ.hom x := by
  induction x with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul a c =>
    rw [LinearMap.lTensor_tmul, tmul_eq_tmul_one_mul_one_tmul, map_mul,
      CommRingCat.tensorProductIsoOfIsPushout_hom_tmul_one,
      CommRingCat.tensorProductIsoOfIsPushout_hom_one_tmul, tmul_eq_tmul_one_mul_one_tmul a c,
      map_mul, h₁, h₂]

omit hP Φ [IsScalarTower R A C] [Algebra A C] in
/-- Let `R → A` and `R → C` be ring maps, `Q` the pushout `A ⊗[R] C` and `Q₃` the pushout
`A ⊗[R] Q`. Let `ς : C ⟶ Q` be a ring map, and `Λ, Λ' : Q ⟶ Q₃` the ring maps `id ⊗ ς` and
`id ⊗ (1 ⊗ ·)`. If `ς ≫ Λ = ς ≫ Λ'`, then the map `u : C → A ⊗[R] C` given by `ς` is
coassociative. -/
theorem unitCoassoc_of_cocycle
    (hQ : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R C)) kA kC)
    (hQ₃ : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R A) ≫ kA) i₃ j₃)
    (ς : CommRingCat.of C ⟶ Q)
    {Λ Λ' : Q ⟶ Q₃}
    (hΛ₁ : kA ≫ Λ = i₃) (hΛ₂ : kC ≫ Λ = ς ≫ j₃)
    (hΛ₁' : kA ≫ Λ' = i₃) (hΛ₂' : kC ≫ Λ' = kC ≫ j₃)
    (hcoc : ς ≫ Λ = ς ≫ Λ')
    (u : C →ₗ[R] (A ⊗[R] C))
    (hu : ∀ c : C, u c = (CommRingCat.tensorProductIsoOfIsPushout hQ).inv.hom (ς.hom c)) :
    ∀ c : C,
      LinearMap.lTensor A u (u c) = LinearMap.lTensor A (TensorProduct.mk R A C 1) (u c) := by
  let κ := CommRingCat.tensorProductIsoOfIsPushout hQ
  have hκ₁ (a : A) : κ.hom.hom (a ⊗ₜ 1) = kA.hom a :=
    CommRingCat.tensorProductIsoOfIsPushout_hom_tmul_one hQ a
  have hκ₂ (c : C) : κ.hom.hom (1 ⊗ₜ c) = kC.hom c :=
    CommRingCat.tensorProductIsoOfIsPushout_hom_one_tmul hQ c
  have hκu (c : C) : κ.hom.hom (u c) = ς.hom c := by
    rw [hu]; exact CommRingCat.comp_apply_of_comp_eq κ.inv_hom_id _
  have hQ₃' : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R (A ⊗[R] C))) i₃ (κ.hom ≫ j₃) := by
    refine hQ₃.of_iso (Iso.refl _) (Iso.refl _) κ.symm (Iso.refl _) (by simp) ?_ (by simp)
      (by simp)
    rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc]
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦
      CommRingCat.tensorProductIsoOfIsPushout_inv_left hQ (algebraMap R A r))
  have key (M : Q ⟶ Q₃) (g : C →ₗ[R] A ⊗[R] C) (h₁ : kA ≫ M = i₃)
      (h₂ : ∀ c, M.hom (kC.hom c) = j₃.hom (κ.hom.hom (g c))) (c : C) :
      (CommRingCat.tensorProductIsoOfIsPushout hQ₃').hom.hom (LinearMap.lTensor A g (u c)) =
        M.hom (ς.hom c) := by
    rw [tensorProductIsoOfIsPushout_hom_lTensor hQ₃' (κ.hom ≫ M) g
      (fun a ↦ (congrArg M.hom (hκ₁ a)).trans (CommRingCat.comp_apply_of_comp_eq h₁ a))
      (fun c ↦ (congrArg M.hom (hκ₂ c)).trans (h₂ c))]
    exact congrArg M.hom (hκu c)
  intro c
  refine (ConcreteCategory.bijective_of_isIso
    (CommRingCat.tensorProductIsoOfIsPushout hQ₃').hom).1 ?_
  refine (key Λ u hΛ₁ (fun c ↦ ?_) c).trans (Eq.trans ?_
    (key Λ' (TensorProduct.mk R A C 1) hΛ₁' (fun c ↦ ?_) c).symm)
  · rw [hκu]; exact CommRingCat.comp_apply_of_comp_eq hΛ₂ c
  · exact CommRingCat.comp_apply_of_comp_eq hcoc c
  · rw [TensorProduct.mk_apply, hκ₂]; exact CommRingCat.comp_apply_of_comp_eq hΛ₂' c

/-- The statement `unitCoassoc_of_cocycle` for the unit of `algebraTransitionOfPushout`. -/
theorem unitCoassoc_algebraTransitionOfPushout
    (hP : IsPushout (CommRingCat.ofHom (algebraMap R C))
      (CommRingCat.ofHom (algebraMap R A)) iC iA)
    (hQ : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R C)) kA kC)
    (Φ : P ≅ Q)
    (h1 : CommRingCat.ofHom (algebraMap A C) ≫ iC ≫ Φ.hom = kA)
    (h2 : iA ≫ Φ.hom = CommRingCat.ofHom (algebraMap A C) ≫ kC)
    (hQ₃ : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R A) ≫ kA) i₃ j₃)
    {Λ Λ' : Q ⟶ Q₃}
    (hΛ₁ : kA ≫ Λ = i₃) (hΛ₂ : kC ≫ Λ = (iC ≫ Φ.hom) ≫ j₃)
    (hΛ₁' : kA ≫ Λ' = i₃) (hΛ₂' : kC ≫ Λ' = kC ≫ j₃)
    (hcoc : (iC ≫ Φ.hom) ≫ Λ = (iC ≫ Φ.hom) ≫ Λ') :
    ∀ c : C,
      LinearMap.lTensor A (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2))
          (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2) c) =
        LinearMap.lTensor A (TensorProduct.mk R A C 1)
          (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2) c) :=
  unitCoassoc_of_cocycle hQ hQ₃ (iC ≫ Φ.hom) hΛ₁ hΛ₂ hΛ₁' hΛ₂' hcoc _
    (algebraUnitTransition_algebraTransitionOfPushout hP hQ Φ h1 h2)

end Coassociativity

include h1 h2 in
/-- Let `A` be faithfully flat over `R`, and let `Φ` be an isomorphism over `A ⊗[R] A` such that
`σ c = Φ c` satisfies `(id ⊗ σ) (σ c) = (id ⊗ (1 ⊗ ·)) (σ c)` for all `c`. Then `A ⊗[R] C₀ → C` is
bijective for the `R`-subalgebra `C₀` of invariants. -/
theorem bijective_productMap_descentInvariants_of_isPushout [Module.FaithfullyFlat R A]
    (hkey : ∀ c : C,
      LinearMap.lTensor A (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2))
          (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2) c) =
        LinearMap.lTensor A (TensorProduct.mk R A C 1)
          (algebraUnitTransition R A C (algebraTransitionOfPushout hP hQ Φ h1 h2) c)) :
    Function.Bijective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R A C)
      (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)).val) :=
  bijective_productMap_descentInvariants_of_unitCoassoc R A C _
    (algebraTransitionOfPushout_algebraMap_tmul hP hQ Φ h1 h2) hkey

end ModuleCat
