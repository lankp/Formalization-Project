/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/FormalGlueingModulesFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import SchemeTheory.Descent.GermSourceAndTarget.Flat

/-!
# Base change maps for modules on algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackSquareComparison`: the isomorphism
  `(g')^* ∘ f^* ≅ (f')^* ∘ g^*` of a commutative square of algebraic spaces
* `AlgebraicGeometry.Space.moduleBaseChangeMap`: the base change map `g^* f_* ⟶ f'_* (g')^*`

## Main results

* `AlgebraicGeometry.Space.openComplement_preimage`: the preimage of an open complement is the open
  complement of the preimage

## References

* [Stacks Project, Tag 0AEZ](https://stacks.math.columbia.edu/tag/0AEZ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open complements and inverse images -/

/-- The preimage of the open complement of a subfunctor is the open complement of its preimage. -/
theorem openComplement_preimage {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (T : Subfunctor G)
    (g : F ⟶ G) :
    (openComplement B S hS T).preimage g = openComplement B S hS (T.preimage g) := by
  ext A x
  simp only [openComplement, Subfunctor.preimage_obj, Set.mem_preimage]
  constructor <;> intro hx A' a ha <;> apply hx A' a <;>
    simpa only [NatTrans.naturality_apply] using ha

/-! ### The two comparisons attached to a commutative square -/

variable {B S hS}

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)

/-- The isomorphism `(g')^* ∘ f^* ≅ (f')^* ∘ g^*` for a commutative square of algebraic spaces. -/
def modulePullbackSquareComparison (comm : g' ≫ f = f' ≫ g) :
    modulePullback B S hS f ⋙ modulePullback B S hS g' ≅
      modulePullback B S hS g ⋙ modulePullback B S hS f' :=
  modulePullbackCompIso B S hS g' f ≪≫
    eqToIso (congrArg (fun k : X' ⟶ Y ↦ modulePullback B S hS k) comm) ≪≫
    (modulePullbackCompIso B S hS f' g).symm

/-- The base change map `g^* f_* ⟶ f'_* (g')^*` for a commutative square of algebraic spaces. -/
def moduleBaseChangeMap (comm : g' ≫ f = f' ≫ g) :
    modulePushforward B S hS f ⋙ modulePullback B S hS g ⟶
      modulePullback B S hS g' ⋙ modulePushforward B S hS f' :=
  (mateEquiv (modulePullbackAdjunction B S hS g')
      (modulePullbackAdjunction B S hS g)).symm
    (TwoSquare.mk _ _ _ _
      ((modulePushforwardCompIso B S hS g' f).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm) ≫
        (modulePushforwardCompIso B S hS f' g).inv))

end Square

end AlgebraicGeometry.Space
