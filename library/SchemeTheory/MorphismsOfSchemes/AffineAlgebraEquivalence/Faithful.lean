/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/Faithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward

/-!
# Faithfulness of the algebra of an affine morphism

A morphism of schemes over `S` with target affine over `S` is determined by its homomorphism of
algebras.

## Main results

* `DCAG.AffineAlgebraEquivalence.eq_of_pushforwardAlgebraMap_eq`: two morphisms `X ⟶ Y` over `S`
  with the same homomorphism `q_* 𝒪_Y ⟶ p_* 𝒪_X` are equal if `Y` is affine over `S`.
* `DCAG.AffineAlgebraEquivalence.faithful_affinePushforwardAlgebraFunctor`,
  `DCAG.AffineAlgebraEquivalence.faithful_affineQuasicoherentPushforwardFunctor`: the functor `X ↦
  f_* 𝒪_X` on schemes affine over `S` is faithful.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.AffineAlgebraEquivalence

/-! ### Restriction of a morphism over the base to an affine open of the base -/

variable {S : Scheme.{u}}

/-- The restriction of a morphism `X ⟶ Y` over `S` to the preimages of an open of `S`. -/
noncomputable abbrev resLEOver {X Y : Over S} (u : X ⟶ Y) (V : S.Opens) :
    (X.hom ⁻¹ᵁ V).toScheme ⟶ (Y.hom ⁻¹ᵁ V).toScheme :=
  u.left.resLE (Y.hom ⁻¹ᵁ V) (X.hom ⁻¹ᵁ V) (preimage_le_preimage_preimage u V)

/-- On global sections, the restriction of `u` to the preimages of `V` is its homomorphism of
algebras on sections over `V`. -/
theorem resLEOver_appTop {X Y : Over S} (u : X ⟶ Y) (V : S.Opens) :
    (resLEOver u V).appTop =
      (Y.hom ⁻¹ᵁ V).topIso.hom ≫ (pushforwardAlgebraMap u).right.hom.app (op V) ≫
        (X.hom ⁻¹ᵁ V).topIso.inv := by
  rw [pushforwardAlgebraMap_app u V (preimage_le_preimage_preimage u V)]
  exact Scheme.Hom.resLE_app_top _ _

/-- Two morphisms over `S` with the same homomorphism of algebras have the same underlying morphism
of schemes, if their target is affine over `S`. -/
theorem left_eq_of_pushforwardAlgebraMap_eq {X Y : Over S} [IsAffineHom Y.hom]
    {u v : X ⟶ Y} (h : pushforwardAlgebraMap u = pushforwardAlgebraMap v) :
    u.left = v.left := by
  refine Scheme.hom_ext_of_forall u.left v.left fun x ↦ ?_
  have hx : X.hom.base x ∈ (⨆ i : S.affineOpens, (i : S.Opens)) := by
    rw [iSup_affineOpens_eq_top S]; trivial
  obtain ⟨V, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨X.hom ⁻¹ᵁ (V : S.Opens), hxV, ?_⟩
  have hU : IsAffineOpen (Y.hom ⁻¹ᵁ (V : S.Opens)) := V.2.preimage Y.hom
  have hres : resLEOver u (V : S.Opens) = resLEOver v (V : S.Opens) := by
    have : IsAffine (Y.hom ⁻¹ᵁ (V : S.Opens)).toScheme := hU
    refine ext_of_isAffine ?_
    rw [resLEOver_appTop, resLEOver_appTop, h]
  rw [← Scheme.Hom.resLE_comp_ι u.left (preimage_le_preimage_preimage u (V : S.Opens)),
    ← Scheme.Hom.resLE_comp_ι v.left (preimage_le_preimage_preimage v (V : S.Opens))]
  exact congrArg (· ≫ _) hres

/-- Two morphisms over `S` with the same homomorphism of algebras are equal, if their target is
affine over `S`. -/
theorem eq_of_pushforwardAlgebraMap_eq {X Y : Over S} [IsAffineHom Y.hom]
    {u v : X ⟶ Y} (h : pushforwardAlgebraMap u = pushforwardAlgebraMap v) : u = v :=
  Over.OverMorphism.ext (left_eq_of_pushforwardAlgebraMap_eq h)

/-! ### Faithfulness of the pushforward functor -/

/-- The functor `X ↦ f_* 𝒪_X` on schemes affine over `S` is faithful. -/
instance faithful_affinePushforwardAlgebraFunctor (S : Scheme.{u}) :
    (affinePushforwardAlgebraFunctor S).Faithful where
  map_injective {X Y} {f g} h := by
    have hX : IsAffineHom (unop X).obj.hom := X.unop.property
    have hfg : f.unop = g.unop :=
      ObjectProperty.hom_ext _ (eq_of_pushforwardAlgebraMap_eq h)
    exact Quiver.Hom.unop_inj hfg

/-- The functor `X ↦ f_* 𝒪_X` from schemes affine over `S` to quasi-coherent `𝒪_S`-algebras is
faithful. -/
instance faithful_affineQuasicoherentPushforwardFunctor (S : Scheme.{u}) :
    (affineQuasicoherentPushforwardFunctor S).Faithful :=
  Functor.Faithful.of_comp_iso (affineQuasicoherentPushforwardFunctorCompι S)

end DCAG.AffineAlgebraEquivalence
