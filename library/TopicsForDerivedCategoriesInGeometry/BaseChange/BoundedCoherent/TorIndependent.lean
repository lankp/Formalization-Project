/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization

/-!
# GL26 Lemma 6.10: the faces of the base-change cube are tor-independent squares

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`): a fibered square of algebraic spaces
in which one of the two morphisms to its corner is flat is tor-independent.  In particular, for
`t : T ⟶ S` any morphism and `f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S` flat morphisms of algebraic spaces,
each face of the cube (`diag:fm_cube_pullback`) obtained by base change along `t` is a
tor-independent square.

## Main results

* `isPullback_cubeMap_fst`, `isPullback_cubeMap_snd`: the two faces of the cube through `t'` are
  cartesian (the other four are fibre products by construction).  Pure category theory (pasting of
  pullbacks).
* `isTorIndependentSquare_cube_faces_of_isFlatHom`: the second claim, all six faces are
  tor-independent squares (flatness of `p_i`, `g_i`, `q_i` by base change, Stacks 03MO).

The first claim is `torIndependent_of_isFlat_or_isFlat`
(`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/TorIndependentOfFlat.lean`); here only the case of
a flat first leg is used,
AxiomMath's `torIndependent_of_isFlat_left` (Stacks 08IP on the flat étale local ring maps).

## Implementation notes

### Formal statement

* A **tor-independent square** is `IsTorIndependentSquare fst snd a b`: the square is cartesian in
  `AlgebraicSpaces B S hS` (so, by AxiomMath's `AlgebraicSpaces.isPullback_hom`, Stacks 02X2, a
  fibre product of algebraic spaces) and its two legs `a`, `b` into the corner are Tor independent
  in the sense of Stacks 08IP, AxiomMath's `TorIndependent` (Tor independence of the étale local
  rings at every compatible pair of geometric points).  This is the hypothesis of tor-independent
  base change, Stacks 08IR, as GL26 uses the term.
* The cube is that of
  `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean`: with `g_i
  = pullback.snd f_i t` and
  `t_i = pullback.fst f_i t`, its vertex `Y₁ ×_S Y₂ ×_S T` is `pullback g₁ g₂` and
  `t' = cubeMap f₁ f₂ t`; GL26's `p₁`, `p₂` are `pullback.fst f₁ f₂`, `pullback.snd f₁ f₂`, and its
  `q₁`, `q₂` are `pullback.fst g₁ g₂`, `pullback.snd g₁ g₂`.  The six faces are listed in
  `isTorIndependentSquare_cube_faces_of_isFlatHom`.

The proof uses AxiomMath's `AlgebraicGeometry.Space.torIndependent_of_isFlat_left`: a flat morphism
is Tor independent of every morphism into its target (Stacks 08IP, applied to the flat étale local
ring maps).

## References

* [GL26] Lemma 6.10.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 02X2, 03MO, 08IP, 08IR.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- The first projection of `Y₁ ×_{S'} Y₂` after the morphism
`(Y₁ ×_{S'} T) ×_T (Y₂ ×_{S'} T) ⟶ Y₁ ×_{S'} Y₂` is the first projection followed by
`Y₁ ×_{S'} T ⟶ Y₁`. -/
@[reassoc]
lemma cubeMap_fst :
    cubeMap f₁ f₂ t ≫ pullback.fst f₁ f₂ =
      pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t) ≫ pullback.fst f₁ t := by
  simp [cubeMap, pullback.map]

/-- The second projection of `Y₁ ×_{S'} Y₂` after the morphism
`(Y₁ ×_{S'} T) ×_T (Y₂ ×_{S'} T) ⟶ Y₁ ×_{S'} Y₂` is the second projection followed by
`Y₂ ×_{S'} T ⟶ Y₂`. -/
@[reassoc]
lemma cubeMap_snd :
    cubeMap f₁ f₂ t ≫ pullback.snd f₁ f₂ =
      pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t) ≫ pullback.fst f₂ t := by
  simp [cubeMap, pullback.map]

/-- **The face of the cube over `Y₁`** is cartesian:
`Y₁ ×_S Y₂ ×_S T = (Y₁ ×_S Y₂) ×_{Y₁} (Y₁ ×_S T)`, with projections `t'` and `q₁`.  Pasting of
pullbacks. -/
theorem isPullback_cubeMap_fst :
    IsPullback (cubeMap f₁ f₂ t) (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
      (pullback.fst f₁ f₂) (pullback.fst f₁ t) := by
  have h₁ : IsPullback (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₂ t)
      (pullback.snd f₁ t) := (IsPullback.of_hasPullback _ _).flip
  have h₂ : IsPullback (pullback.fst f₂ t) (pullback.snd f₂ t) f₂ t :=
    IsPullback.of_hasPullback f₂ t
  have h₃ := h₁.paste_horiz h₂
  rw [← cubeMap_snd, ← pullback.condition] at h₃
  exact IsPullback.of_right h₃ (cubeMap_fst f₁ f₂ t) (IsPullback.of_hasPullback f₁ f₂).flip

/-- **The face of the cube over `Y₂`** is cartesian:
`Y₁ ×_S Y₂ ×_S T = (Y₁ ×_S Y₂) ×_{Y₂} (Y₂ ×_S T)`, with projections `t'` and `q₂`.  Pasting of
pullbacks. -/
theorem isPullback_cubeMap_snd :
    IsPullback (cubeMap f₁ f₂ t) (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (pullback.snd f₁ f₂) (pullback.fst f₂ t) := by
  have h₁ : IsPullback (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
      (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ t)
      (pullback.snd f₂ t) := IsPullback.of_hasPullback _ _
  have h₂ : IsPullback (pullback.fst f₁ t) (pullback.snd f₁ t) f₁ t :=
    IsPullback.of_hasPullback f₁ t
  have h₃ := h₁.paste_horiz h₂
  rw [← cubeMap_fst, ← pullback.condition] at h₃
  exact IsPullback.of_right h₃ (cubeMap_snd f₁ f₂ t) (IsPullback.of_hasPullback f₁ f₂)

variable {f₁ f₂}

/-- **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`), second claim.  For `t : T ⟶ S'` any
morphism and `f₁`, `f₂` flat, each of the six faces of the cube (`diag:fm_cube_pullback`) is a
tor-independent square.  With `g_i = pullback.snd f_i t`, `t_i = pullback.fst f_i t`,
`t' = cubeMap f₁ f₂ t`, in this order:

1. the bottom face `Y₁ ×_S Y₂` over `f₁`, `f₂`;
2. the top face `(Y₁ ×_S T) ×_T (Y₂ ×_S T)` over `g₁`, `g₂`;
3. the face `Y₁ ×_S T` over `f₁`, `t`;
4. the face `Y₂ ×_S T` over `f₂`, `t`;
5. the face over `Y₁`: `t'`, `q₁` over `p₁ = pullback.fst f₁ f₂` and `t₁`;
6. the face over `Y₂`: `t'`, `q₂` over `p₂ = pullback.snd f₁ f₂` and `t₂`.

As stated in GL26 (second claim).  The proof uses
`AlgebraicGeometry.Space.torIndependent_of_isFlat_left`.

Source statement: "A fibered square of algebraic spaces in which one of the two morphisms to its
corner is flat is tor-independent. In particular, let $t\colon T \to S$ be a morphism of algebraic
spaces, let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be flat morphisms of algebraic spaces.
Consider the commutative diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$.
Then each face of \eqref{diag:fm_cube_pullback} is a tor-independent square."  This declaration is
the second sentence ("In particular, …"), the six faces listed above. -/
@[paper GL26 "lem:fm_cube_locally_finite_tor_dimension" "(second claim)"]
theorem isTorIndependentSquare_cube_faces_of_isFlatHom (hf₁ : IsFlatHom f₁)
    (hf₂ : IsFlatHom f₂) (t : T ⟶ S') :
    IsTorIndependentSquare (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) f₁ f₂ ∧
      IsTorIndependentSquare (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ t)
        (pullback.snd f₂ t) ∧
      IsTorIndependentSquare (pullback.fst f₁ t) (pullback.snd f₁ t) f₁ t ∧
      IsTorIndependentSquare (pullback.fst f₂ t) (pullback.snd f₂ t) f₂ t ∧
      IsTorIndependentSquare (cubeMap f₁ f₂ t)
        (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.fst f₁ f₂)
        (pullback.fst f₁ t) ∧
      IsTorIndependentSquare (cubeMap f₁ f₂ t)
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ f₂)
        (pullback.fst f₂ t) :=
  ⟨⟨IsPullback.of_hasPullback f₁ f₂, Space.torIndependent_of_isFlat_left f₁ f₂ hf₁⟩,
    ⟨IsPullback.of_hasPullback _ _,
      Space.torIndependent_of_isFlat_left _ _
        (isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ t) hf₁)⟩,
    ⟨IsPullback.of_hasPullback f₁ t, Space.torIndependent_of_isFlat_left f₁ t hf₁⟩,
    ⟨IsPullback.of_hasPullback f₂ t, Space.torIndependent_of_isFlat_left f₂ t hf₂⟩,
    ⟨isPullback_cubeMap_fst f₁ f₂ t,
      Space.torIndependent_of_isFlat_left _ _
        (isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ f₂).flip hf₂)⟩,
    ⟨isPullback_cubeMap_snd f₁ f₂ t,
      Space.torIndependent_of_isFlat_left _ _
        (isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ f₂) hf₁)⟩⟩

end Cube

end DCAG.BaseChange
