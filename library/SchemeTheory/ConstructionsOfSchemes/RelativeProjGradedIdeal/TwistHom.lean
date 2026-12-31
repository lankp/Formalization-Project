/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/TwistHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGradedIdeal.NonnegTruncation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Hom
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement

/-!
# The map from a graded algebra to the sections of the twists of its relative `Proj`

Let `𝒜` be a graded algebra on `S` and `p : Proj_S(𝒜) ⟶ S`.  The maps `𝒜_n ⟶ p_*𝒪(n)` for
`n ≥ 0` form a homomorphism of graded algebras `ψ : 𝒜 ⟶ (p_*(⨁ 𝒪(n)))_{≥0}`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjTwists.twistTarget`: the graded algebra `(p_*(⨁ 𝒪(n)))_{≥0}`.
* `DCAG.AlgebraicGeometry.RelativeProjTwists.psiHom`: the homomorphism `ψ`.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.PushforwardGradedAlgebra
open DCAG.AlgebraicGeometry.NonnegTruncation
open scoped ZeroObject

namespace DCAG.AlgebraicGeometry.RelativeProjTwists

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

universe u

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S} (D : TwistData A)
  (hqc : ∀ n : ℤ, (((Scheme.Modules.pushforward (relativeProj A).toBase).obj
    (D.algebra.piece n) : S.Modules)).IsQuasicoherent)

/-- The graded algebra `(p_*(⨁ 𝒪(n)))_{≥0}` on `S`. -/
def twistTarget : SheafGradedAlgebra S :=
  pushforwardNonnegSheafGradedAlgebra (relativeProj A).toBase D.algebra D.mul_comm hqc

/-- The map `ψ` in degree `n`: `𝒜_n ⟶ p_*𝒪(n)` for `n ≥ 0`, and zero for `n < 0`. -/
def psiApp : ∀ n : ℤ, A.piece n ⟶ (twistTarget D hqc).piece n
  | .ofNat n => D.ψ n
  | .negSucc _ => 0

/-- In degree `n ≥ 0`, the map `ψ` is `TwistData.ψ n`. -/
theorem psiApp_ofNat (n : ℕ) : psiApp D hqc (.ofNat n) = D.ψ n := rfl

/-- In negative degrees, the map `ψ` is zero. -/
@[simp] theorem psiApp_negSucc (n : ℕ) : psiApp D hqc (.negSucc n) = 0 := rfl

/-- A local section of `𝒜` of negative degree is zero. -/
theorem eq_zero_of_neg {i : ℤ} (hi : i < 0) (U : S.Opens) (a : Γ(A.piece i, U)) : a = 0 :=
  eq_zero_of_isZero (A.negative_isZero i hi) (op U) a

/-- The homomorphism of graded algebras `ψ : 𝒜 ⟶ (p_*(⨁ 𝒪(n)))_{≥0}`. -/
def psiHom : SheafGradedAlgebraHom A (twistTarget D hqc) where
  app := psiApp D hqc
  app_mul i j U a b := by
    rcases i with p | p
    · rcases j with q | q
      · exact eq_of_heq (D.ψ_mul U p q a b)
      · rw [eq_zero_of_neg (Int.negSucc_lt_zero q) U b]
        simp
    · rw [eq_zero_of_neg (Int.negSucc_lt_zero p) U a]
      simp
  app_one U := D.ψ_one U

/-- In degree `n`, the homomorphism `psiHom` is `psiApp`. -/
@[simp] theorem psiHom_app (n : ℤ) : (psiHom D hqc).app n = psiApp D hqc n := rfl

end DCAG.AlgebraicGeometry.RelativeProjTwists
