/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Facts
public import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization

/-!
# Regularity after a base change, on an affine chart

Let `X` be a scheme over a ring `k`, with an étale morphism from the spectrum of a `k`-algebra `A`,
and let `L` be a `k`-algebra. If the base change of `X` to `L` is regular, then so is the ring
`L ⊗_k A`.

## Main results

* `AlgebraicGeometry.IsRegular.isRegularRing_tensorProduct`: the statement above.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace AlgebraicGeometry

/-- The coordinate ring of a regular affine scheme is regular. -/
theorem IsRegular.isRegularRing_of_Spec {A : Type u} [CommRing A] (h : IsRegular (Spec (.of A))) :
    IsRegularRing A := by
  let U : (Spec (.of A)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have h' := (isRegular_tfae_cover (Spec (.of A))).out 1 2
  have : IsRegularRing Γ(Spec (.of A), ⊤) := h'.1 h U
  exact IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv

/-- Let `f : X ⟶ Spec k` be a scheme over `k`, `g : Spec A ⟶ X` an étale morphism over `k` and `L` a
`k`-algebra. If the base change `X'` of `X` to `L` is regular, then so is `L ⊗_k A`. -/
theorem IsRegular.isRegularRing_tensorProduct {k A L : Type u} [CommRing k] [CommRing A]
    [CommRing L] [Algebra k A] [Algebra k L] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)}
    {g : Spec (.of A) ⟶ X} [Etale g] (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    {p : X' ⟶ X} {f' : X' ⟶ Spec (.of L)}
    (sq : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) (h : IsRegular X') :
    IsRegularRing (L ⊗[k] A) := by
  let i₁ := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[k] A))
  let i₂ := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : A →+* L ⊗[k] A))
  have sq₀ : IsPullback i₂ i₁ (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k L A).flip
  rw [← hg] at sq₀
  let v : Spec (.of (L ⊗[k] A)) ⟶ X' :=
    sq.lift (i₂ ≫ g) i₁ ((Category.assoc _ _ _).trans sq₀.w)
  have sq₁ : IsPullback i₂ v g p :=
    IsPullback.of_bot (by simpa only [v, sq.lift_snd] using sq₀)
      (sq.lift_fst _ _ _).symm sq
  have : Etale v := MorphismProperty.of_isPullback sq₁ ‹Etale g›
  exact (isRegular_of_etale v h).isRegularRing_of_Spec

end AlgebraicGeometry
