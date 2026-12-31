/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineAlgebraAntiEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Affine morphisms of algebraic spaces and quasi-coherent algebras

## Main definitions

* `AlgebraicGeometry.Space.AffineOver`: the category of algebraic spaces affine over $X$.
* `AlgebraicGeometry.Space.QuasicoherentAlgebra`: the category of quasi-coherent $𝒪_X$-algebras.
* `AlgebraicGeometry.Space.pushforwardAlgebra`, `AlgebraicGeometry.Space.pushforwardRingMap`: the
  algebra $f_*𝒪_Y$ of a morphism $f : Y → X$, and its functoriality in $Y$.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The two categories -/

/-- The category of algebraic spaces affine over an algebraic space $X$. -/
abbrev AffineOver (X : AlgebraicSpaces B S hS) :=
  ObjectProperty.FullSubcategory (fun f : Over X ↦ IsAffineHom B S hS f.hom.hom)

/-- The category of quasi-coherent sheaves of commutative $𝒪_X$-algebras. -/
abbrev QuasicoherentAlgebra (X : AlgebraicSpaces B S hS) :=
  ObjectProperty.FullSubcategory
    (AlgebraSheaf.IsQuasicoherent :
      ObjectProperty (AlgebraSheaf.{u, u} B S hS X.1 X.2))

/-- The inclusion of the quasi-coherent algebras into all sheaves of algebras on $X$. -/
abbrev quasicoherentAlgebraInclusion (X : AlgebraicSpaces B S hS) :
    QuasicoherentAlgebra B S hS X ⥤ AlgebraSheaf.{u, u} B S hS X.1 X.2 :=
  ObjectProperty.ι
    (AlgebraSheaf.IsQuasicoherent :
      ObjectProperty (AlgebraSheaf.{u, u} B S hS X.1 X.2))

/-! ### The direct-image algebra -/

/-- The sheaf of algebras $f_*𝒪_Y$ on the small étale site of $X$, for a morphism $f : Y → X$ of
algebraic spaces. -/
def pushforwardAlgebra {X : AlgebraicSpaces B S hS} (f : Over X) :
    AlgebraSheaf.{u, u} B S hS X.1 X.2 :=
  AlgebraSheaf.ofHom (smallEtaleRingedToposHom B S hS f.hom).fSharp

/-- The ring map $h_*𝒪_Z → g_*𝒪_Y$ of a morphism from $g : Y → X$ to $h : Z → X$ over $X$. -/
def pushforwardRingMap {X : AlgebraicSpaces B S hS} {Y Z : Over X} (f : Y ⟶ Z) :
    (pushforwardAlgebra B S hS Z).right ⟶ (pushforwardAlgebra B S hS Y).right :=
  (pushforwardCommRingFunctor
        (smallEtaleRingedToposHom B S hS Z.hom).toToposHom).map
      (smallEtaleRingedToposHom B S hS f.left).fSharp ≫
    (pushforwardCommRingCompIso (smallEtaleRingedToposHom B S hS f.left).toToposHom
        (smallEtaleRingedToposHom B S hS Z.hom).toToposHom
        (smallEtaleRingedTopos B S hS Y.left).O).hom ≫
    (smallEtaleRingedToposHomCompRingIso B S hS f.left Z.hom).hom.app
      (smallEtaleRingedTopos B S hS Y.left).O ≫
    eqToHom (congrArg
      (fun q : Y.left ⟶ X ↦
        (pushforwardCommRingFunctor
          (smallEtaleRingedToposHom B S hS q).toToposHom).obj
            (smallEtaleRingedTopos B S hS Y.left).O)
      (Over.w f))

end AlgebraicGeometry.Space

end
