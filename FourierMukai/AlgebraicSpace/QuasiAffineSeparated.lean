/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae

/-!
# Quasi-affine morphisms of algebraic spaces are separated

## Main results

* `FourierMukai.AlgebraicSpace.IsQuasiAffineHom.isSeparated`

## References

* [Stacks Project, Tag 03WL](https://stacks.math.columbia.edu/tag/03WL)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A quasi-affine morphism of algebraic spaces is separated. -/
theorem IsQuasiAffineHom.isSeparated {X Y : AlgebraicSpaces B S hS} {f : X ⟶ Y}
    (hf : IsQuasiAffineHom f) : Space.IsSeparated B S hS f.hom := by
  refine (isSeparated_iff_affine B S hS X.2 f.hom).2 fun T hT g ↦ ?_
  obtain ⟨W, hW, ⟨e⟩⟩ := hf ⟨T, hT⟩ g
  have : ((BigFppfOver.toScheme B S hS).obj W).IsSeparated := inferInstance
  have h : Space.IsSeparated B S hS (e.hom ≫ pullback.fst g f.hom) := by
    rw [← yoneda.map_preimage (e.hom ≫ pullback.fst g f.hom)]
    exact (isSeparated_yoneda_map_iff B S hS _).2 inferInstance
  have he : pullback.snd f.hom g =
      ((pullbackSymmetry f.hom g).hom ≫ e.inv) ≫ e.hom ≫ pullback.fst g f.hom := by simp
  rw [he]
  exact isSeparated_comp B S hS _ _ (isSeparated_of_isIso B S hS _) h

end FourierMukai.AlgebraicSpace
