/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentInvariantsOpenPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Restricting a fibre product to an open of a factor

Let `P = X ×[Z] Y`, let `W₀` be an open of `Y` and `k : V ⟶ P` an open immersion onto the preimage
of `W₀`. Then `V = X ×[Z] W₀`.

## Main definitions

* `AlgebraicGeometry.liftOpenPreimage`: the morphism `V ⟶ W₀`.

## Main results

* `AlgebraicGeometry.isPullback_liftOpenPreimage`: `V` is the fibre product of `X` and `W₀`.
* `AlgebraicGeometry.comp_specMap_appTop_isoSpec_inv_eq`: a morphism from an open of `V` to a scheme
  affine over `Spec Γ(V, ⊤)`, composed with the projection to an affine target of `V`.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- For `q : P ⟶ Y`, an open `W₀` of `Y` and an open immersion `k : V ⟶ P` with image `q⁻¹(W₀)`,
the morphism `V ⟶ W₀` through which `k ≫ q` factors. -/
def liftOpenPreimage {V P Y : Scheme.{u}} (k : V ⟶ P) [IsOpenImmersion k] (q : P ⟶ Y)
    (W₀ : Y.Opens) (hk : Set.range k.base = ((q ⁻¹ᵁ W₀ : P.Opens) : Set P)) :
    V ⟶ W₀.toScheme :=
  (IsOpenImmersion.isoOfRangeEq k (q ⁻¹ᵁ W₀).ι
    (by rw [hk, ← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι])).hom ≫ (q ∣_ W₀)

/-- The composite of `AlgebraicGeometry.liftOpenPreimage` with the inclusion of `W₀` is `k ≫ q`. -/
@[reassoc]
lemma liftOpenPreimage_comp_ι {V P Y : Scheme.{u}} (k : V ⟶ P) [IsOpenImmersion k] (q : P ⟶ Y)
    (W₀ : Y.Opens) (hk : Set.range k.base = ((q ⁻¹ᵁ W₀ : P.Opens) : Set P)) :
    liftOpenPreimage k q W₀ hk ≫ W₀.ι = k ≫ q := by
  rw [liftOpenPreimage, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac]

/-- Let `P` be the fibre product of `X` and `Y` over `Z`, `W₀` an open of `Y` and `k : V ⟶ P` an
open immersion onto the preimage of `W₀`. Then `V` is the fibre product of `X` and `W₀` over `Z`. -/
theorem isPullback_liftOpenPreimage {P X Y Z V : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (H : IsPullback fst snd f g) (W₀ : Y.Opens) (k : V ⟶ P)
    [IsOpenImmersion k] (hk : Set.range k.base = ((snd ⁻¹ᵁ W₀ : P.Opens) : Set P)) :
    IsPullback (k ≫ fst) (liftOpenPreimage k snd W₀ hk) f (W₀.ι ≫ g) := by
  have s : IsPullback (liftOpenPreimage k snd W₀ hk) k W₀.ι snd :=
    (isPullback_morphismRestrict snd W₀).of_iso'
      (IsOpenImmersion.isoOfRangeEq k (snd ⁻¹ᵁ W₀).ι
        (by rw [hk, ← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]))
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (Category.comp_id _).symm
      ((IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _).trans (Category.comp_id _).symm)
      (by simp) (by simp)
  exact (s.paste_vert H.flip).flip

/-- Let `φ : V ⟶ X` be a morphism to an affine scheme, `t : Γ(V, ⊤) ⟶ R` a ring homomorphism, `W`
an open of `V` and `k : W ⟶ Spec R` a morphism over `Spec Γ(V, ⊤)`. Then `k` followed by the
morphism `Spec R ⟶ X` given by `φ` and `t` is the restriction of `φ` to `W`. -/
lemma comp_specMap_appTop_isoSpec_inv_eq {X V : Scheme.{u}} [IsAffine X] (φ : V ⟶ X)
    {R : CommRingCat.{u}} (t : Γ(V, ⊤) ⟶ R) (W : V.Opens) {k : W.toScheme ⟶ Spec R}
    (hk : k ≫ Spec.map t = W.ι ≫ V.toSpecΓ) :
    k ≫ Spec.map (φ.appTop ≫ t) ≫ X.isoSpec.inv = W.ι ≫ φ :=
  calc k ≫ Spec.map (φ.appTop ≫ t) ≫ X.isoSpec.inv
      = (k ≫ Spec.map t) ≫ Spec.map φ.appTop ≫ X.isoSpec.inv := by
        rw [Spec.map_comp]; simp only [Category.assoc]
    _ = W.ι ≫ V.toSpecΓ ≫ Spec.map φ.appTop ≫ X.isoSpec.inv := by
        rw [hk]; simp only [Category.assoc]
    _ = W.ι ≫ φ ≫ X.toSpecΓ ≫ X.isoSpec.inv := by rw [← Scheme.toSpecΓ_naturality_assoc]
    _ = W.ι ≫ φ := by rw [Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

end AlgebraicGeometry

end

end
