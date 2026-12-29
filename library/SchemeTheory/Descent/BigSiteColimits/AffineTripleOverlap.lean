/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineTripleOverlap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelDescent

/-!
# The triple self-product of a covering morphism of affine objects

Descent along a single covering morphism `h : W ⟶ U` of a site runs through the first two
differentials of the Čech complex of the one-element covering `{h}`, whose terms are the sections
over `W`, over a double self-product `V` of `W` over `U` and over a triple self-product `V₃`.
`PresheafOfModules.cechDiff₀` and `PresheafOfModules.cechDiff₁` are the two differentials, and
`PresheafOfModules.cechDiff₁_eq_amitsurDiff₁` identifies the second with the degree-one Amitsur
differential as soon as the sections over `V₃` are the base change of the sections over `U` along
the ring of global functions on `V₃`.  Both differentials take the objects `V` and `V₃` and the
five projections between them as data: nothing produces them, and in particular nothing says that
a triple self-product of an affine object over an affine object is again affine or computes its
ring of global functions.

This file produces them.  The triple self-product is built as `W ×_U (W ×_U W)`, so that its ring
of global functions comes out in the right-associated spelling `B ⊗[A] (B ⊗[A] B)` the Amitsur
complex is written in, and its five projections are obtained from the universal property of the
double product.  Affineness is the pairwise statement
`AlgebraicGeometry.FibredSite.isAffineOver_pullback` applied twice, and the ring of global
functions is the pairwise pushout identification applied twice.

The pairwise identification has to be redone here rather than reused, and the reason is the whole
difficulty of a *self*-product.  `AlgebraicGeometry.algebra_isPushout_appTop_of_isPullback`
concludes `Algebra.IsPushout Γ(Z, ⊤) Γ(X, ⊤) Γ(Y, ⊤) Γ(Pb, ⊤)`, which mentions the two ring maps
`Γ(X, ⊤) → Γ(Pb, ⊤)` and `Γ(Y, ⊤) → Γ(Pb, ⊤)` as the instances `Algebra Γ(X, ⊤) Γ(Pb, ⊤)` and
`Algebra Γ(Y, ⊤) Γ(Pb, ⊤)`.  For a self-product `X` and `Y` are the same scheme, so those are one
instance and not two, and the statement no longer says what it says for `X ≠ Y`: it asserts that
the single map induces an isomorphism from the tensor product, which is false.  The two
projections of a self-product are genuinely different maps out of the same ring, so they must be
explicit arguments.  Accordingly the identification below is stated for two given algebra maps
`u` and `v`, with the pushout square taken in `CommRingCat`, where the two legs are morphisms and
not instances, and the conclusion is an algebra equivalence out of the tensor product rather than
`Algebra.IsPushout`.

## Main definitions

* `CommRingCat.ringEquivTensorProductOfIsPushout` and
  `CommRingCat.algEquivTensorProductOfIsPushout`: **a pushout square of commutative rings whose
  two legs out of the base are the structure maps identifies the vertex with the tensor product**,
  the two maps into the vertex being given as algebra maps rather than as instances, so that the
  two may have the same source.
* `AlgebraicGeometry.algEquivTensorAppTopOfIsPullback`: **the ring of global functions on a fibre
  product of affine schemes is the tensor product of those of the two factors over that of the
  base**, in the same two-explicit-maps form.

## Implementation notes

The whole chain is stated for fibre product *squares* rather than for the chosen fibre product of a
pair of morphisms, following `AlgebraicGeometry.FibredSite.algebra_isPushout_gamma_of_isPullback`:
a caller holding two morphisms produces the square from `CategoryTheory.IsPullback.of_hasPullback`
and `AlgebraicGeometry.BigFppfOver.hasPullbacks_of_isFiberedInGroupoids`, while a caller holding a
square already — as the triple product does, its outer square being over the composite `V ⟶ W ⟶ U`
and not over a chosen pullback — uses it directly.

`AlgebraicGeometry.FibredSite.exists_affine_triple_self_product` returns the two objects, the five
projections, the affineness, the two squares and the four commutations in one existential rather
than in several: the later equations speak of the same projections the earlier ones do, and an
existentially quantified morphism cannot be handed to a separate statement.

The algebra structures on the rings of global functions are the caller's own throughout,
identified with the maps induced by the morphisms by hypothesis, so that the conclusions are about
the caller's tensor products; no instance is created here.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u v w t

namespace CommRingCat

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] (u : B →ₐ[A] D) (v : C →ₐ[A] D)
  (h : IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap A C))
    (CommRingCat.ofHom (u : B →+* D)) (CommRingCat.ofHom (v : C →+* D)))

/-- **A pushout square of commutative rings whose two legs out of the base are the structure maps
identifies the vertex with the tensor product.**  The tensor product sits in such a square
(`CommRingCat.isPushout_tensorProduct`), and two vertices of pushout squares on one cospan are
isomorphic.

The two maps into the vertex are the algebra maps `u` and `v` rather than the instances
`Algebra B D` and `Algebra C D`, which is what makes the statement usable when `B` and `C` are the
same ring: a self-product has two different projections, and as instances they would be one. -/
noncomputable def ringEquivTensorProductOfIsPushout : B ⊗[A] C ≃+* D :=
  ((CommRingCat.isPushout_tensorProduct A B C).isoPushout ≪≫
    h.isoPushout.symm).commRingCatIsoToRingEquiv

/-- `CommRingCat.ringEquivTensorProductOfIsPushout` is the comparison with the chosen pushout
followed by the inverse of the given one. -/
lemma ringEquivTensorProductOfIsPushout_apply (y : B ⊗[A] C) :
    ringEquivTensorProductOfIsPushout u v h y = h.isoPushout.inv.hom
      ((CommRingCat.isPushout_tensorProduct A B C).isoPushout.hom.hom y) := rfl

/-- Two pushout squares on one cospan are compared through the chosen pushout compatibly with
both legs. -/
private theorem comp_isoPushout_hom_inv {R S T P Q : CommRingCat} {f : R ⟶ S} {g : R ⟶ T}
    {i₁ : S ⟶ P} {i₂ : T ⟶ P} {j₁ : S ⟶ Q} {j₂ : T ⟶ Q} (hP : IsPushout f g i₁ i₂)
    (hQ : IsPushout f g j₁ j₂) :
    i₁ ≫ hP.isoPushout.hom ≫ hQ.isoPushout.inv = j₁ ∧
      i₂ ≫ hP.isoPushout.hom ≫ hQ.isoPushout.inv = j₂ := by
  simp

/-- `CommRingCat.ringEquivTensorProductOfIsPushout` restricted to the left factor is `u`. -/
lemma ringEquivTensorProductOfIsPushout_tmul_one (b : B) :
    ringEquivTensorProductOfIsPushout u v h (b ⊗ₜ[A] 1) = u b := by
  rw [ringEquivTensorProductOfIsPushout_apply]
  exact congr($((comp_isoPushout_hom_inv _ h).1).hom b)

/-- `CommRingCat.ringEquivTensorProductOfIsPushout` restricted to the right factor is `v`. -/
lemma ringEquivTensorProductOfIsPushout_one_tmul (c : C) :
    ringEquivTensorProductOfIsPushout u v h ((1 : B) ⊗ₜ[A] c) = v c := by
  rw [ringEquivTensorProductOfIsPushout_apply]
  exact congr($((comp_isoPushout_hom_inv _ h).2).hom c)

/-- `CommRingCat.ringEquivTensorProductOfIsPushout` on a pure tensor. -/
lemma ringEquivTensorProductOfIsPushout_tmul (b : B) (c : C) :
    ringEquivTensorProductOfIsPushout u v h (b ⊗ₜ[A] c) = u b * v c := by
  have hbc : b ⊗ₜ[A] c = (b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] c) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hbc, map_mul, ringEquivTensorProductOfIsPushout_tmul_one,
    ringEquivTensorProductOfIsPushout_one_tmul]

/-- `CommRingCat.ringEquivTensorProductOfIsPushout` as an equivalence of algebras over the base of
the pushout square. -/
noncomputable def algEquivTensorProductOfIsPushout : B ⊗[A] C ≃ₐ[A] D :=
  AlgEquiv.ofRingEquiv (f := ringEquivTensorProductOfIsPushout u v h) fun a => by
    rw [Algebra.TensorProduct.algebraMap_apply, ringEquivTensorProductOfIsPushout_tmul_one,
      AlgHom.commutes]

/-- `CommRingCat.algEquivTensorProductOfIsPushout` on a pure tensor. -/
lemma algEquivTensorProductOfIsPushout_tmul (b : B) (c : C) :
    algEquivTensorProductOfIsPushout u v h (b ⊗ₜ[A] c) = u b * v c :=
  ringEquivTensorProductOfIsPushout_tmul u v h b c

end CommRingCat

namespace AlgebraicGeometry

/-- **The ring of global functions on a fibre product of affine schemes is the tensor product of
the rings of global functions of the two factors over that of the base**, with the two maps out of
the factors given explicitly.  This is
`AlgebraicGeometry.isPushout_appTop_of_isPullback` read through
`CommRingCat.algEquivTensorProductOfIsPushout`.

Unlike `AlgebraicGeometry.algebra_isPushout_appTop_of_isPullback` the two maps into the global
functions on the fibre product are not instances, so the two factors are allowed to be the same
scheme; `hu` and `hv` say that they are compatible with the structure map of the base, which is
all that is needed, the maps themselves being those of the two projections. -/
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

/-- `AlgebraicGeometry.algEquivTensorAppTopOfIsPullback` on a pure tensor: the product of the two
restrictions along the projections. -/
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

end
