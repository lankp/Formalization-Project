/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.TorIndependent

/-!
# The faces of the cube over a point are tor-independent squares

Let `S` be a Noetherian algebraic space, `f_i : Y_i ⟶ S` proper morphisms, and for `p ∈ |S|` let
`t_p : Spec κ(p) ⟶ S` be the canonical morphism.  The *cube* of `t_p` has the fibre square
`Y₁ ×_S Y₂` as one face and its base change along `t_p` as the opposite one.  If `f₁` and `f₂` are
flat, then each of its faces is a tor-independent square ([GL26, Lemma 12.7]).  The same holds for
the cube obtained by base change along any representative `Spec(k) ⟶ S` of `p`.

## Main results

* `isTorIndependentSquare_residueCube`: the statement for `t_p` and for every
  representative of `p`.
* `isTorIndependentSquare_representativeCube`: the same for any representative, without `S`
  Noetherian and `f_i` proper.

## Implementation notes

The cube along any morphism `T ⟶ S` has tor-independent faces if `f₁` and `f₂` are flat
(`BaseChange.isTorIndependentSquare_cube_faces_of_isFlatHom`): a square is tor-independent if one of
its two sides is flat.  The residue field morphism exists because quasi-separated (here: Noetherian)
algebraic spaces are decent (`isDecentSpace_of_isAbsolutelyQuasiSeparated`).

## References

* [GL26] Lemma 12.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 03JX.

## Tags

tor independence, base change, fibre of a point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Openness

open DCAG.BaseChange

open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 12.7** (`lem:residue_cube_tor_independent`), for any representative of a point and
without the setting of §12.2: for flat `f_i : Y_i ⟶ S'` and a representative `t : Spec k ⟶ S'`
of a point, each face of the cube of `t` is a tor-independent square, in the order of
`CubeFacesTorIndependent`.  Lemma 6.10 at `t`. -/
@[paper GL26 "lem:residue_cube_tor_independent" "without S Noetherian and f_i proper"]
theorem isTorIndependentSquare_representativeCube
    (hf₁ : IsFlatHom f₁) (hf₂ : IsFlatHom f₂)
    (x : Representative S') :
    CubeFacesTorIndependent f₁ f₂ x.hom :=
  isTorIndependentSquare_cube_faces_of_isFlatHom hf₁ hf₂ x.hom

/-! ### The residue field morphism `t_p` -/

/-- `t_p : Spec κ(p) ⟶ X` is a monomorphism. -/
theorem mono_fieldMorphism_residueRepresentative
    {X : AlgebraicSpaces B S hS} (hX : IsQuasiSeparatedSpace X) (p : Pts X) :
    Mono (fieldMorphism B S hS X.1 (residueRepresentative hX p)) :=
  (isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hX p).choose_spec.2.1

/-- **Lemma 12.7** (`lem:residue_cube_tor_independent`).  Let `S'` be a Noetherian algebraic
space, `f_i : Y_i ⟶ S'` proper morphisms of algebraic spaces and `p ∈ |S'|`, with residue field
morphism `t_p : Spec κ(p) ⟶ S'` (`residueRepresentative`).  If `f₁` and `f₂` are flat, then each
face of the cube obtained by base change along `t_p` is a tor-independent square; the same holds
for the cube obtained by base change along any representative `Spec k ⟶ S'` of `p`.

Source statement: If $f_1$ and $f_2$ are flat, then each face of the cube above is a tor-independent
square. The same holds for the cube obtained by base change along any representative
$\operatorname{Spec}(k)\to S$ of $p$. -/
@[paper GL26 "lem:residue_cube_tor_independent"]
theorem isTorIndependentSquare_residueCube
    (hS' : IsNoetherianSpace S')
    (_hf₁ : IsProperHom f₁) (_hf₂ : IsProperHom f₂) (hfl₁ : IsFlatHom f₁) (hfl₂ : IsFlatHom f₂)
    (p : Pts S') :
    CubeFacesTorIndependent f₁ f₂ (residueRepresentative hS'.2.1 p).hom ∧
      ∀ x : Representative S', x.Represents p → CubeFacesTorIndependent f₁ f₂ x.hom :=
  ⟨isTorIndependentSquare_representativeCube f₁ f₂ hfl₁ hfl₂ _,
    fun x _ ↦ isTorIndependentSquare_representativeCube f₁ f₂ hfl₁ hfl₂ x⟩

end DCAG.Openness
