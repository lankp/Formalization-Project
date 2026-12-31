/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformProblem/Situation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.ExceptionalChart
public import SchemeTheory.Divisors.LocallyPrincipalAffineComplement
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# The strict-transform problem

Let `S` be a quasi-compact and quasi-separated scheme, `X` a scheme over `S`, `F` a
quasi-coherent module on `X` and `U` a quasi-compact open of `S`.  Let `P` be a property of
morphisms with a module on the source that is invariant under isomorphism and stable under strict
transforms.

## Main definitions

* `AlgebraicGeometry.StrictTransformProblem`: these data.
* `AlgebraicGeometry.StrictTransformProblem.IsSolvable`: there is a `U`-admissible blowup of `S` for
  which the strict transform of `(X, F)` has the property `P`.

## References

* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A quasi-coherent module on a scheme over a quasi-compact and quasi-separated scheme `S`, a
quasi-compact open of `S`, and a property of morphisms with a module on the source that is invariant
under isomorphism and stable under strict transforms. -/
structure StrictTransformProblem where
  /-- The base scheme. -/
  S : Scheme.{u}
  [compactSpace : CompactSpace S]
  [quasiSeparatedSpace : QuasiSeparatedSpace S]
  /-- The scheme carrying the module. -/
  X : Scheme.{u}
  /-- The structure morphism. -/
  f : X ⟶ S
  /-- The module. -/
  F : X.Modules
  [quasicoherent : F.IsQuasicoherent]
  /-- The open outside which the centres are supported. -/
  U : S.Opens
  /-- The open is quasi-compact. -/
  compact_U : IsCompact (U : Set S)
  /-- The property. -/
  P : {Y T : Scheme.{u}} → (Y ⟶ T) → Y.Modules → Prop
  /-- The property is invariant under isomorphism. -/
  invariant_under_iso : ∀ {Y T Y₂ T₂ : Scheme.{u}}
    (g : Y ⟶ T) (g₂ : Y₂ ⟶ T₂) (G : Y.Modules) (G₂ : Y₂.Modules)
    (eY : Y ≅ Y₂) (eT : T ≅ T₂), g ≫ eT.hom = eY.hom ≫ g₂ →
      (G ≅ (Scheme.Modules.pullback eY.hom).obj G₂) → (P g G ↔ P g₂ G₂)
  /-- The property is stable under strict transforms with centre outside the preimage of `U`. -/
  stable : ∀ {Y T : Scheme.{u}} [CompactSpace T] [QuasiSeparatedSpace T]
    (g : Y ⟶ T) (G : Y.Modules) [G.IsQuasicoherent] (p : T ⟶ S)
    (_hV : IsCompact ((p ⁻¹ᵁ U : T.Opens) : Set T)) (I : T.IdealSheafData),
    FinitePresentation I.subschemeι →
      Disjoint ((p ⁻¹ᵁ U : T.Opens) : Set T) (I.support : Set T) →
        P g G → P (DCAG.Blowup.strictTransformMap g I)
          (DCAG.Blowup.strictTransformModule g I G)

attribute [instance] StrictTransformProblem.compactSpace
  StrictTransformProblem.quasiSeparatedSpace StrictTransformProblem.quasicoherent

/-- There is a centre on `S` of finite presentation, with support outside `U`, for which the strict
transform has the property `P`. -/
def StrictTransformProblem.IsSolvable (D : StrictTransformProblem.{u}) : Prop :=
  ∃ I : D.S.IdealSheafData, FinitePresentation I.subschemeι ∧
    Disjoint (D.U : Set D.S) (I.support : Set D.S) ∧
      D.P (DCAG.Blowup.strictTransformMap D.f I)
        (DCAG.Blowup.strictTransformModule D.f I D.F)

end AlgebraicGeometry
