/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pullback/AffineOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Sets.OpenCover

/-!
# Affine opens of a fibre product

Let `X' = X ×_S S'`, and let `U` and `V'` be affine opens of `X` and `S'` over an affine open `V` of
`S`. The intersection `U'` of their preimages in `X'` is affine with functions `Γ(X, U) ⊗ Γ(S', V')`
over `Γ(S, V)`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.inf_preimage_of_isPullback`: `U'` is affine.
* `AlgebraicGeometry.isPushout_appLE_of_isPullback`,
  `AlgebraicGeometry.algebra_isPushout_appLE_of_isPullback`: its functions are the pushout, and the
  tensor product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X' X S' S : Scheme.{u}} {f : X' ⟶ X} {p : X ⟶ S} {p' : X' ⟶ S'} {g : S' ⟶ S}
  {V : S.Opens} {U : X.Opens} {V' : S'.Opens} {U' : X'.Opens}

/-- In a cartesian square of schemes, the intersection of the preimages of two affine opens over an
affine open of the base is affine. -/
theorem IsAffineOpen.inf_preimage_of_isPullback (H : IsPullback f p' p g)
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hUV : U ≤ p ⁻¹ᵁ V)
    (hV' : IsAffineOpen V') (hV'V : V' ≤ g ⁻¹ᵁ V)
    (hU' : U' = f ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V') :
    IsAffineOpen U' := by
  have : IsAffine V.toScheme := hV
  have : IsAffine U.toScheme := hU
  have : IsAffine V'.toScheme := hV'
  exact IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE H hV'V hUV hU')

/-- In a cartesian square of schemes, the ring of functions on the intersection of the preimages of
two affine opens over an affine open of the base is the pushout of their rings of functions. -/
theorem isPushout_appLE_of_isPullback (H : IsPullback f p' p g)
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hUV : U ≤ p ⁻¹ᵁ V)
    (hV' : IsAffineOpen V') (hV'V : V' ≤ g ⁻¹ᵁ V)
    (hU' : U' = f ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V') :
    IsPushout (p.appLE V U hUV) (g.appLE V V' hV'V)
      (f.appLE U U' (hU'.le.trans inf_le_left)) (p'.appLE V' U' (hU'.le.trans inf_le_right)) := by
  have : IsAffine V.toScheme := hV
  have : IsAffine U.toScheme := hU
  have : IsAffine V'.toScheme := hV'
  refine (isPushout_appTop_of_isPullback
    (Scheme.Hom.isPullback_resLE H hV'V hUV hU')).of_iso V.topIso U.topIso V'.topIso U'.topIso
      ?_ ?_ ?_ ?_ <;>
    simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

/-- A ring map that agrees with the structure map of an algebra is the structure map. -/
private theorem ofHom_algebraMap_eq {A B : CommRingCat.{u}} [Algebra A B] (φ : A ⟶ B)
    (h : ∀ r, algebraMap A B r = φ.hom r) : CommRingCat.ofHom (algebraMap A B) = φ :=
  CommRingCat.hom_ext (RingHom.ext h)

/-- In a cartesian square of schemes, the ring of functions on the intersection of the preimages of
two affine opens over an affine open of the base is the tensor product of their rings of functions.
-/
theorem algebra_isPushout_appLE_of_isPullback (H : IsPullback f p' p g)
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hUV : U ≤ p ⁻¹ᵁ V)
    (hV' : IsAffineOpen V') (hV'V : V' ≤ g ⁻¹ᵁ V)
    (hU' : U' = f ⁻¹ᵁ U ⊓ p' ⁻¹ᵁ V')
    [Algebra Γ(S, V) Γ(X, U)] [Algebra Γ(S, V) Γ(S', V')] [Algebra Γ(X, U) Γ(X', U')]
    [Algebra Γ(S', V') Γ(X', U')] [Algebra Γ(S, V) Γ(X', U')]
    [IsScalarTower Γ(S, V) Γ(X, U) Γ(X', U')] [IsScalarTower Γ(S, V) Γ(S', V') Γ(X', U')]
    (hp : ∀ r, algebraMap Γ(S, V) Γ(X, U) r = (p.appLE V U hUV).hom r)
    (hg : ∀ r, algebraMap Γ(S, V) Γ(S', V') r = (g.appLE V V' hV'V).hom r)
    (hf : ∀ a, algebraMap Γ(X, U) Γ(X', U') a =
      (f.appLE U U' (hU'.le.trans inf_le_left)).hom a)
    (hp' : ∀ b, algebraMap Γ(S', V') Γ(X', U') b =
      (p'.appLE V' U' (hU'.le.trans inf_le_right)).hom b) :
    Algebra.IsPushout Γ(S, V) Γ(S', V') Γ(X, U) Γ(X', U') := by
  refine (CommRingCat.isPushout_iff_isPushout (R := Γ(S, V)) (S := Γ(X, U)) (R' := Γ(S', V'))
    (S' := Γ(X', U'))).mp ?_
  rw [ofHom_algebraMap_eq _ hg, ofHom_algebraMap_eq _ hp, ofHom_algebraMap_eq _ hp',
    ofHom_algebraMap_eq _ hf]
  exact (isPushout_appLE_of_isPullback H hV hU hUV hV' hV'V hU').flip

end AlgebraicGeometry
