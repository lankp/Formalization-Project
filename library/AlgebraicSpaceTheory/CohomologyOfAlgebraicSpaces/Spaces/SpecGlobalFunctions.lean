/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpecGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The morphism from an algebraic space to the spectrum of its global functions

## References

* [Stacks Project, Tag 05Z1](https://stacks.math.columbia.edu/tag/05Z1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### A small model of the ring of global functions -/

/-- A ring in the universe of the schemes that is isomorphic to the ring of global functions of `F`.
-/
structure GlobalFunctionsModel (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  /-- The modelling ring, in the working universe. -/
  ring : CommRingCat.{u}
  /-- Its spectrum satisfies the size cutoff of the ambient big fppf site. -/
  contains : B.Contains (Spec ring)
  /-- The identification of the modelling ring with the global functions. -/
  equiv : ring ≃+* globalFunctions B S hS F

/-! ### The spectrum of the global functions as an object of the site -/

variable (X : AlgebraicSpaces B S hS) (M : GlobalFunctionsModel B S hS X.obj)
    (hterminal : IsTerminal S)

/-- The spectrum of the global functions of `X`, as a scheme of the site. -/
def specGlobalFunctions : BigFppfOver B S hS :=
  Over.mk (B.inclusion.preimage (hterminal.from (Spec M.ring)) : B.obj M.contains ⟶ B.obj hS)

/-- The scheme of `specGlobalFunctions` is the spectrum of the ring of `M`. -/
lemma toScheme_obj_specGlobalFunctions :
    (BigFppfOver.toScheme B S hS).obj (specGlobalFunctions B S hS X M hterminal) =
      Spec M.ring := rfl

/-- The scheme of `specGlobalFunctions` is affine. -/
instance isAffine_toScheme_obj_specGlobalFunctions :
    IsAffine ((BigFppfOver.toScheme B S hS).obj
      (specGlobalFunctions B S hS X M hterminal)) := by
  rw [toScheme_obj_specGlobalFunctions]
  infer_instance

/-- The homomorphism from the functions on the spectrum to the global functions of `X`. -/
def specGlobalFunctionsGamma :
    Γ((BigFppfOver.toScheme B S hS).obj (specGlobalFunctions B S hS X M hterminal), ⊤) →+*
      globalFunctions B S hS X.obj :=
  M.equiv.toRingHom.comp (Scheme.ΓSpecIso M.ring).hom.hom

/-- The canonical morphism `X ⟶ Spec Γ(X, 𝒪_X)`. -/
def toSpecGlobalFunctions : X ⟶ schemeSpace (specGlobalFunctions B S hS X M hterminal) :=
  (morphismToAffineEquiv B S hS X (specGlobalFunctions B S hS X M hterminal) hterminal).1.symm
    (specGlobalFunctionsGamma B S hS X M hterminal)

/-- The pullback of functions along `X ⟶ Spec Γ(X, 𝒪_X)` is `specGlobalFunctionsGamma`. -/
lemma pullbackToGlobalFunctions_toSpecGlobalFunctions :
    pullbackToGlobalFunctions B S hS X (specGlobalFunctions B S hS X M hterminal)
        (toSpecGlobalFunctions B S hS X M hterminal) =
      specGlobalFunctionsGamma B S hS X M hterminal :=
  (morphismToAffineEquiv B S hS X (specGlobalFunctions B S hS X M hterminal)
    hterminal).1.apply_symm_apply _

/-- The value of a global function at an étale chart `V` of `X` is its pullback along `V ⟶ Spec Γ(X,
𝒪_X)`. -/
lemma toSpecGlobalFunctions_chart (V : SmallEtale B S hS X.obj)
    (s : Γ((BigFppfOver.toScheme B S hS).obj
      (specGlobalFunctions B S hS X M hterminal), ⊤)) :
    (specGlobalFunctionsGamma B S hS X M hterminal s).1 (op V) =
      (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map (yoneda.preimage
        (V.1.hom ≫ (toSpecGlobalFunctions B S hS X M hterminal).hom))))).hom s := by
  rw [← pullbackToGlobalFunctions_toSpecGlobalFunctions B S hS X M hterminal]
  exact (morphismToAffineEquiv B S hS X (specGlobalFunctions B S hS X M hterminal)
    hterminal).2 (toSpecGlobalFunctions B S hS X M hterminal) V s

end AlgebraicGeometry.Space
