/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineTripleOverlap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Global functions on fibre products of affine schemes

The maps from the two factors are given separately, since the factors may be equal.

## Main definitions

* `CommRingCat.ringEquivTensorProductOfIsPushout`, `CommRingCat.algEquivTensorProductOfIsPushout`: a
  pushout of commutative rings is the tensor product.
* `AlgebraicGeometry.algEquivTensorAppTopOfIsPullback`: the ring of global functions of a fibre
  product of affine schemes is the tensor product.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u v w t

namespace CommRingCat

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] (u : B →ₐ[A] D) (v : C →ₐ[A] D)
  (h : IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap A C))
    (CommRingCat.ofHom (u : B →+* D)) (CommRingCat.ofHom (v : C →+* D)))

/-- A pushout of commutative rings is isomorphic to the tensor product. -/
noncomputable def ringEquivTensorProductOfIsPushout : B ⊗[A] C ≃+* D :=
  ((CommRingCat.isPushout_tensorProduct A B C).isoPushout ≪≫
    h.isoPushout.symm).commRingCatIsoToRingEquiv

/-- The isomorphism `ringEquivTensorProductOfIsPushout` through the chosen pushout. -/
lemma ringEquivTensorProductOfIsPushout_apply (y : B ⊗[A] C) :
    ringEquivTensorProductOfIsPushout u v h y = h.isoPushout.inv.hom
      ((CommRingCat.isPushout_tensorProduct A B C).isoPushout.hom.hom y) := rfl

/-- The isomorphism between two pushouts of the same morphisms is compatible with the maps to
them. -/
private theorem comp_isoPushout_hom_inv {R S T P Q : CommRingCat} {f : R ⟶ S} {g : R ⟶ T}
    {i₁ : S ⟶ P} {i₂ : T ⟶ P} {j₁ : S ⟶ Q} {j₂ : T ⟶ Q} (hP : IsPushout f g i₁ i₂)
    (hQ : IsPushout f g j₁ j₂) :
    i₁ ≫ hP.isoPushout.hom ≫ hQ.isoPushout.inv = j₁ ∧
      i₂ ≫ hP.isoPushout.hom ≫ hQ.isoPushout.inv = j₂ := by
  simp

/-- The isomorphism `ringEquivTensorProductOfIsPushout` sends `b ⊗ 1` to `u b`. -/
lemma ringEquivTensorProductOfIsPushout_tmul_one (b : B) :
    ringEquivTensorProductOfIsPushout u v h (b ⊗ₜ[A] 1) = u b := by
  rw [ringEquivTensorProductOfIsPushout_apply]
  exact congr($((comp_isoPushout_hom_inv _ h).1).hom b)

/-- The isomorphism `ringEquivTensorProductOfIsPushout` sends `1 ⊗ c` to `v c`. -/
lemma ringEquivTensorProductOfIsPushout_one_tmul (c : C) :
    ringEquivTensorProductOfIsPushout u v h ((1 : B) ⊗ₜ[A] c) = v c := by
  rw [ringEquivTensorProductOfIsPushout_apply]
  exact congr($((comp_isoPushout_hom_inv _ h).2).hom c)

/-- The isomorphism `ringEquivTensorProductOfIsPushout` sends `b ⊗ c` to `u b * v c`. -/
lemma ringEquivTensorProductOfIsPushout_tmul (b : B) (c : C) :
    ringEquivTensorProductOfIsPushout u v h (b ⊗ₜ[A] c) = u b * v c := by
  have hbc : b ⊗ₜ[A] c = (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hbc, map_mul, ringEquivTensorProductOfIsPushout_tmul_one,
    ringEquivTensorProductOfIsPushout_one_tmul]

/-- A pushout of commutative rings is isomorphic to the tensor product as an algebra. -/
noncomputable def algEquivTensorProductOfIsPushout : B ⊗[A] C ≃ₐ[A] D :=
  AlgEquiv.ofRingEquiv (f := ringEquivTensorProductOfIsPushout u v h) fun a ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, ringEquivTensorProductOfIsPushout_tmul_one,
      AlgHom.commutes]

/-- The isomorphism `algEquivTensorProductOfIsPushout` sends `b ⊗ c` to `u b * v c`. -/
lemma algEquivTensorProductOfIsPushout_tmul (b : B) (c : C) :
    algEquivTensorProductOfIsPushout u v h (b ⊗ₜ[A] c) = u b * v c :=
  ringEquivTensorProductOfIsPushout_tmul u v h b c

end CommRingCat

namespace AlgebraicGeometry

/-- The ring of global functions of a fibre product of affine schemes is the tensor product of those
of the factors over that of the base. -/
noncomputable def algEquivTensorAppTopOfIsPullback {X Y Z Pb : Scheme.{u}} [IsAffine X]
    [IsAffine Y] [IsAffine Z] {fst : Pb ⟶ X} {snd : Pb ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g)
    [Algebra Γ(Z, ⊤) Γ(X, ⊤)] [Algebra Γ(Z, ⊤) Γ(Y, ⊤)] [Algebra Γ(Z, ⊤) Γ(Pb, ⊤)]
    (hf : algebraMap Γ(Z, ⊤) Γ(X, ⊤) = f.appTop.hom)
    (hg : algebraMap Γ(Z, ⊤) Γ(Y, ⊤) = g.appTop.hom)
    (hu : ∀ a, fst.appTop.hom (algebraMap Γ(Z, ⊤) Γ(X, ⊤) a) = algebraMap Γ(Z, ⊤) Γ(Pb, ⊤) a)
    (hv : ∀ a, snd.appTop.hom (algebraMap Γ(Z, ⊤) Γ(Y, ⊤) a) = algebraMap Γ(Z, ⊤) Γ(Pb, ⊤) a) :
    Γ(X, ⊤) ⊗[Γ(Z, ⊤)] Γ(Y, ⊤) ≃ₐ[Γ(Z, ⊤)] Γ(Pb, ⊤) := by
  refine CommRingCat.algEquivTensorProductOfIsPushout
    (AlgHom.mk fst.appTop.hom hu) (AlgHom.mk snd.appTop.hom hv) ?_
  rw [hf, hg]
  simpa using isPushout_appTop_of_isPullback h

/-- The isomorphism `algEquivTensorAppTopOfIsPullback` sends `b ⊗ c` to the product of the pullbacks
of `b` and `c`. -/
lemma algEquivTensorAppTopOfIsPullback_tmul {X Y Z Pb : Scheme.{u}} [IsAffine X]
    [IsAffine Y] [IsAffine Z] {fst : Pb ⟶ X} {snd : Pb ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g)
    [Algebra Γ(Z, ⊤) Γ(X, ⊤)] [Algebra Γ(Z, ⊤) Γ(Y, ⊤)] [Algebra Γ(Z, ⊤) Γ(Pb, ⊤)]
    (hf : algebraMap Γ(Z, ⊤) Γ(X, ⊤) = f.appTop.hom)
    (hg : algebraMap Γ(Z, ⊤) Γ(Y, ⊤) = g.appTop.hom)
    (hu : ∀ a, fst.appTop.hom (algebraMap Γ(Z, ⊤) Γ(X, ⊤) a) = algebraMap Γ(Z, ⊤) Γ(Pb, ⊤) a)
    (hv : ∀ a, snd.appTop.hom (algebraMap Γ(Z, ⊤) Γ(Y, ⊤) a) = algebraMap Γ(Z, ⊤) Γ(Pb, ⊤) a)
    (b : Γ(X, ⊤)) (c : Γ(Y, ⊤)) :
    algEquivTensorAppTopOfIsPullback h hf hg hu hv (b ⊗ₜ[Γ(Z, ⊤)] c) =
      fst.appTop.hom b * snd.appTop.hom c :=
  CommRingCat.algEquivTensorProductOfIsPushout_tmul _ _ _ b c

end AlgebraicGeometry
