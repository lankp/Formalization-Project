/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineQuadrupleEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms

/-!
# Étale morphisms to a fibre product

## Main results

* `AlgebraicGeometry.Space.isEtale_of_isPullback_of_etaleQuadruple`: let `U`, `V` and `V'` be étale
  over `X`, `Y` and `Y'`. Then $U \times_V V'$ is étale over $X \times_Y Y'$.

## References

* [Stacks, Tag 03FV]
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let $X' = X \times_Y Y'$ and $U' = U \times_V V'$ be fibre products of algebraic spaces, and let
`a`, `b`, `c` be étale morphisms from `U`, `V`, `V'` to `X`, `Y`, `Y'` which commute with the
morphisms of the two squares. Then the induced morphism from $U'$ to $X'$ is étale. -/
theorem isEtale_of_isPullback_of_etaleQuadruple {X Y X' Y' U V V' U' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    {a : U ⟶ X} {b : V ⟶ Y} {c : V' ⟶ Y'} {a' : U' ⟶ X'} {f₀ : U ⟶ V} {g₀ : V' ⟶ V}
    {f₀' : U' ⟶ V'} {g₀' : U' ⟶ U} (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom)
    (hc : IsEtale B S hS c.hom) (hpb : IsPullback g₀' f₀' f₀ g₀) (hfa : f₀ ≫ b = a ≫ f)
    (hgc : g₀ ≫ b = c ≫ g) (hfc : f₀' ≫ c = a' ≫ f') (hga : g₀' ≫ a = a' ≫ g') :
    IsEtale B S hS a'.hom := by
  have hQ := IsPullback.of_hasPullback b f
  let m : U ⟶ pullback b f := pullback.lift f₀ a hfa
  have hm : IsEtale B S hS m.hom :=
    isEtale_of_isEtale_over B S hS U.2 (pullback b f).2 X.2 m.hom a.hom (pullback.snd b f).hom ha
      (isEtale_of_isPullback B S hS (pullback.fst b f) (pullback.snd b f) b f hQ hb)
      (congrArg (fun k ↦ k.hom) (pullback.lift_snd f₀ a hfa))
  have hP := IsPullback.of_hasPullback (pullback.fst b f) g₀
  let ℓ : U' ⟶ pullback (pullback.fst b f) g₀ :=
    pullback.lift (g₀' ≫ m) f₀' (by rw [Category.assoc, pullback.lift_fst, hpb.w])
  have hℓsq : IsPullback g₀' ℓ m (pullback.fst (pullback.fst b f) g₀) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm hP
    rwa [pullback.lift_snd, pullback.lift_fst]
  have hs_w : (pullback.fst (pullback.fst b f) g₀ ≫ pullback.snd b f) ≫ f =
      (pullback.snd (pullback.fst b f) g₀ ≫ c) ≫ g := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, hgc, Category.assoc]
  let s : pullback (pullback.fst b f) g₀ ⟶ X' := sq.lift _ _ hs_w
  have hssq : IsPullback s (pullback.snd (pullback.fst b f) g₀) f' c := by
    refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
    rw [sq.lift_fst, ← hgc]
    exact hP.paste_horiz hQ.flip
  have ha' : a' = ℓ ≫ s := by
    refine sq.hom_ext ?_ ?_
    · rw [← hga, Category.assoc, sq.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, pullback.lift_snd]
    · rw [← hfc, Category.assoc, sq.lift_snd, ← Category.assoc, pullback.lift_snd]
  rw [ha']
  exact isEtale_comp B S hS (isEtale_of_isPullback B S hS g₀' ℓ m _ hℓsq hm)
    (isEtale_of_isPullback B S hS _ s c f' hssq.flip hc)

end AlgebraicGeometry.Space
