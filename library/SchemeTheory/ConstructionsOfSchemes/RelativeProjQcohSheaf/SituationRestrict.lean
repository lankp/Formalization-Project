/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/SituationRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Restrict
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback

/-!
# Restricting Situation 01NN's graded algebra to an open

Let `S` be a scheme and `A` a quasi-coherent graded `𝒪_S`-algebra in the sheaf-theoretic form of
Situation 01NN. For a morphism `g : X ⟶ S` the inverse image `g^*A` is again such an algebra,
and as a sheaf of graded algebras it is the base-changed algebra `baseAlgebra g A`. For an open
immersion `f : X ⟶ S` the inverse image `f^*A` is isomorphic, as a sheaf of graded algebras, to
the restriction `A|_X`, whose sections over `V` are the sections of `A` over `f ''ᵁ V`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.pullback`: the inverse image of
  `A` along a morphism of base schemes, as graded algebra data of Situation 01NN.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.restrictUnitalHom`: the unit of the
  restriction adjunction as a homomorphism of sheaves of graded algebras `A ⟶ f_*(A|_X)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.restrictPullbackUnitalHom`: the homomorphism of
  sheaves of graded algebras `f^*A ⟶ A|_X`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.restrictPullbackUnitalHom_app` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.isIso_restrictPullbackUnitalHom_app`: in each
  degree `f^*A ⟶ A|_X` is the inverse of the canonical isomorphism
  `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`, so it is an isomorphism.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra (IsCommutative VanishesInNegativeDegrees
  toSheafGradedAlgebra)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S X T : Scheme.{u}}

/-- A local section of a zero object of `X.Modules` vanishes. -/
theorem section_eq_zero_of_isZero {M : X.Modules} (h : IsZero M) (V : X.Opens) (x : Γ(M, V)) :
    x = 0 :=
  (ModuleCat.subsingleton_of_isZero
    ((PresheafOfModules.evaluation _ (op V)).map_isZero
      ((SheafOfModules.forget _).map_isZero h))).allEq x 0

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S X : Scheme.{u}} (A : SheafGradedAlgebra S) (g : X ⟶ S)

/-- The inverse image of Situation 01NN's graded algebra along a morphism `g` of base schemes, as
graded algebra data of Situation 01NN: its pieces are the inverse images of the pieces, with the
multiplication and unit of `DCAG.RingedSpace.pullbackGradedAlgebra`. -/
def pullback : SheafGradedAlgebra X :=
  toSheafGradedAlgebra (DCAG.Conormal.gradedPullback g (situationAlgebra A))
    (fun i j U a b =>
      DCAG.RingedSpace.pullbackGradedAlgebra_mul_comm (ringedSpaceHom g) (situationAlgebra A)
        (fun i' j' V c d => A.mul_comm i' j' V.unop c d) i j U a b)
    (fun n hn U x =>
      section_eq_zero_of_isZero
        (DCAG.Conormal.gradedPullback_isZero g (situationAlgebra A)
          (A.negative_isZero n hn)) U.unop x)
    (fun n =>
      DCAG.Conormal.gradedPullback_isQuasicoherent g (situationAlgebra A)
        (fun m => A.isQuasicoherent m) n)

@[simp] theorem pullback_piece (n : ℤ) :
    (A.pullback g).piece n = (Scheme.Modules.pullback g).obj (A.piece n) := rfl

end DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S X T : Scheme.{u}} (A : SheafGradedAlgebra S)

/-! ### The comparison is a homomorphism of graded algebras -/

/-- The unit of the restriction adjunction, as a homomorphism of sheaves of graded algebras
`A ⟶ f_*(A|_X)`. -/
def restrictUnitalHom (f : X ⟶ S) [IsOpenImmersion f] :
    SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A)
      (DCAG.RingedSpace.pushforwardAlgebra (ringedSpaceHom f)
        (situationAlgebra (A.restrict f))) where
  app n := (Scheme.Modules.restrictAdjunction f).unit.app (A.piece n)
  map_mul i j W x y := (A.mul i j).naturality (f.image_preimage_le W.unop) x y
  map_one W := A.one_res (f.image_preimage_le W.unop)

/-- The homomorphism of sheaves of graded algebras `f^*A ⟶ A|_X` adjoint to `restrictUnitalHom`
under `f^* ⊣ f_*`. -/
def restrictPullbackUnitalHom (f : X ⟶ S) [IsOpenImmersion f] :
    SheafOfModules.GradedAlgebra.UnitalHom (baseAlgebra f (situationAlgebra A))
      (situationAlgebra (A.restrict f)) :=
  DCAG.RingedSpace.transposeUnitalHom (ringedSpaceHom f) (restrictUnitalHom A f)

/-- In each degree, `restrictPullbackUnitalHom` is the inverse of the canonical isomorphism
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`. -/
theorem restrictPullbackUnitalHom_app (f : X ⟶ S) [IsOpenImmersion f] (n : ℤ) :
    (restrictPullbackUnitalHom A f).app n =
      (Scheme.Modules.restrictFunctorIsoPullback f).inv.app (A.piece n) := by
  have hdef : (Scheme.Modules.restrictFunctorIsoPullback f).inv.app (A.piece n) =
      (Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction f)
        (Scheme.Modules.restrictAdjunction f)).hom.app (A.piece n) :=
    Adjunction.leftAdjointUniq_inv_app _ _ _
  have key := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (Scheme.Modules.pullbackPushforwardAdjunction f) (Scheme.Modules.restrictAdjunction f)
    (A.piece n)
  symm
  rw [hdef, show (restrictPullbackUnitalHom A f).app n =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (A.piece n)
        (Scheme.Modules.restrict (A.piece n) f)).symm
        ((Scheme.Modules.restrictAdjunction f).unit.app (A.piece n)) from rfl,
    ← key, Equiv.symm_apply_apply]

/-- Every degreewise component of `restrictPullbackUnitalHom` is an isomorphism. -/
theorem isIso_restrictPullbackUnitalHom_app (f : X ⟶ S) [IsOpenImmersion f] (n : ℤ) :
    IsIso ((restrictPullbackUnitalHom A f).app n) := by
  have h : IsIso ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app (A.piece n)) :=
    inferInstance
  rw [restrictPullbackUnitalHom_app]
  exact h

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
