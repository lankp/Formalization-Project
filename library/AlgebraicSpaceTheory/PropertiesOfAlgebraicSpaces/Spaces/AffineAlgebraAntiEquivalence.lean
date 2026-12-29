/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineAlgebraAntiEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp

/-!
# Affine algebraic spaces and quasi-coherent algebras

The algebraic spaces affine over an algebraic space `X` are anti-equivalent to the quasi-coherent
sheaves of commutative `𝒪_X`-algebras, by an anti-equivalence that sends `f : Y ⟶ X` to
`f_* 𝒪_Y` and is compatible with arbitrary base change. This file defines the two categories,
the direct-image algebra and its action on morphisms, and the structures recording an
anti-equivalence of this kind and its compatibility with base change.

## Main definitions

* `AlgebraicGeometry.Space.AffineOver` is the category of algebraic spaces affine over an
  algebraic space `X`, and `AlgebraicGeometry.Space.QuasicoherentAlgebra` the category of
  quasi-coherent sheaves of commutative `𝒪_X`-algebras.
* `AlgebraicGeometry.Space.pushforwardAlgebra` is the direct image `f_* 𝒪_Y` of the structure
  sheaf of an algebraic space over `X`, as a sheaf of algebras on the small étale site of `X`,
  and `AlgebraicGeometry.Space.pushforwardRingMap` is its contravariant action on a morphism
  over `X`.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The two categories -/

/-- Algebraic spaces affine over a fixed algebraic space. -/
abbrev AffineOver (X : AlgebraicSpaces B S hS) :=
  ObjectProperty.FullSubcategory (fun f : Over X ↦ IsAffineHom B S hS f.hom.hom)

/-- Quasi-coherent sheaves of commutative `𝒪_X`-algebras. -/
abbrev QuasicoherentAlgebra (X : AlgebraicSpaces B S hS) :=
  ObjectProperty.FullSubcategory
    (AlgebraSheaf.IsQuasicoherent :
      ObjectProperty (AlgebraSheaf.{u, u} B S hS X.1 X.2))

/-- The inclusion of the quasi-coherent algebras on `X` into all algebra sheaves on `X`. -/
abbrev quasicoherentAlgebraInclusion (X : AlgebraicSpaces B S hS) :
    QuasicoherentAlgebra B S hS X ⥤ AlgebraSheaf.{u, u} B S hS X.1 X.2 :=
  ObjectProperty.ι
    (AlgebraSheaf.IsQuasicoherent :
      ObjectProperty (AlgebraSheaf.{u, u} B S hS X.1 X.2))

/-! ### The direct-image algebra -/

/-- The sheaf of algebras `f_* 𝒪_Y` for an algebraic space `Y` over `X`, with the algebra
structure given by the structure map `f♯ : 𝒪_X ⟶ f_* 𝒪_Y`. -/
def pushforwardAlgebra {X : AlgebraicSpaces B S hS} (f : Over X) :
    AlgebraSheaf.{u, u} B S hS X.1 X.2 :=
  AlgebraSheaf.ofHom (smallEtaleRingedToposHom B S hS f.hom).fSharp

/-- The map on direct-image ring sheaves induced by a morphism over `X`. -/
def pushforwardRingMap {X : AlgebraicSpaces B S hS} {Y Z : Over X} (f : Y ⟶ Z) :
    (pushforwardAlgebra B S hS Z).right ⟶ (pushforwardAlgebra B S hS Y).right :=
  (pushforwardCommRingFunctor
        (smallEtaleRingedToposHom B S hS Z.hom).toToposHom).map
      (smallEtaleRingedToposHom B S hS f.left).fSharp ≫
    (pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS f.left).toToposHom
        (smallEtaleRingedToposHom B S hS Z.hom).toToposHom
        (smallEtaleRingedTopos B S hS Y.left).O).hom ≫
    (smallEtaleRingedToposHom_compRingIso B S hS f.left Z.hom).hom.app
      (smallEtaleRingedTopos B S hS Y.left).O ≫
    eqToHom (congrArg
      (fun q : Y.left ⟶ X ↦
        (pushforwardCommRingFunctor
          (smallEtaleRingedToposHom B S hS q).toToposHom).obj
            (smallEtaleRingedTopos B S hS Y.left).O)
      (Over.w f))

end AlgebraicGeometry.Space

end
