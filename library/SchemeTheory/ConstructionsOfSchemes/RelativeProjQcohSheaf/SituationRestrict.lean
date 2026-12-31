/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/SituationRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackCompMonoidal
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.SymmetricPullback.Commutes
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.Restrict
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Union
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback

/-!
# The pullback of a quasi-coherent graded algebra

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S` and `g : X ⟶ S` a morphism.  The
pullback `g^*𝒜` is a quasi-coherent graded algebra on `X`.  For an open immersion it is isomorphic
to the restriction of `𝒜`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.pullback`: the algebra `g^*𝒜`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.restrictPullbackUnitalHom`: the homomorphism from
  `f^*𝒜` to the restriction, for an open immersion `f`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.isIso_restrictPullbackUnitalHom_app`: it is an
  isomorphism in every degree.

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

/-- The sections of a zero module are zero. -/
theorem section_eq_zero_of_isZero {M : X.Modules} (h : IsZero M) (V : X.Opens) (x : Γ(M, V)) :
    x = 0 :=
  (ModuleCat.subsingleton_of_isZero
    ((PresheafOfModules.evaluation _ (op V)).map_isZero
      ((SheafOfModules.forget _).map_isZero h))).allEq x 0

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S X : Scheme.{u}} (A : SheafGradedAlgebra S) (g : X ⟶ S)

/-- The pullback `g^*𝒜` of a quasi-coherent graded algebra. -/
def pullback : SheafGradedAlgebra X :=
  toSheafGradedAlgebra (DCAG.Conormal.gradedPullback g (situationAlgebra A))
    (fun i j U a b ↦
      DCAG.RingedSpace.pullbackGradedAlgebra_mul_comm (ringedSpaceHom g) (situationAlgebra A)
        (fun i' j' V c d ↦ A.mul_comm i' j' V.unop c d) i j U a b)
    (fun n hn U x ↦
      section_eq_zero_of_isZero
        (DCAG.Conormal.gradedPullback_isZero g (situationAlgebra A)
          (A.negative_isZero n hn)) U.unop x)
    (fun n ↦
      DCAG.Conormal.gradedPullback_isQuasicoherent g (situationAlgebra A)
        (fun m ↦ A.isQuasicoherent m) n)

/-- The piece of degree `n` of `g^*𝒜` is `g^*𝒜_n`. -/
@[simp] theorem pullback_piece (n : ℤ) :
    (A.pullback g).piece n = (Scheme.Modules.pullback g).obj (A.piece n) := rfl

end DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S X T : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- The unit `𝒜 ⟶ f_*(𝒜|_X)` of the restriction, as a homomorphism of graded algebras. -/
def restrictUnitalHom (f : X ⟶ S) [IsOpenImmersion f] :
    SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A)
      (DCAG.RingedSpace.pushforwardAlgebra (ringedSpaceHom f)
        (situationAlgebra (A.restrict f))) where
  app n := (Scheme.Modules.restrictAdjunction f).unit.app (A.piece n)
  map_mul i j W x y := (A.mul i j).naturality (f.image_preimage_le W.unop) x y
  map_one W := A.one_res (f.image_preimage_le W.unop)

/-- The homomorphism `f^*𝒜 ⟶ 𝒜|_X` of graded algebras adjoint to `restrictUnitalHom A f`. -/
def restrictPullbackUnitalHom (f : X ⟶ S) [IsOpenImmersion f] :
    SheafOfModules.GradedAlgebra.UnitalHom (baseAlgebra f (situationAlgebra A))
      (situationAlgebra (A.restrict f)) :=
  DCAG.RingedSpace.transposeUnitalHom (ringedSpaceHom f) (restrictUnitalHom A f)

/-- The components of `restrictPullbackUnitalHom A f` are the canonical isomorphisms of the pullback
along an open immersion with the restriction. -/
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

/-- The components of `restrictPullbackUnitalHom A f` are isomorphisms. -/
theorem isIso_restrictPullbackUnitalHom_app (f : X ⟶ S) [IsOpenImmersion f] (n : ℤ) :
    IsIso ((restrictPullbackUnitalHom A f).app n) := by
  have h : IsIso ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app (A.piece n)) :=
    inferInstance
  rw [restrictPullbackUnitalHom_app]
  exact h

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
