/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/QuadrupleUnique.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionPullback

/-!
# Uniqueness of a strict equivalence

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  The isomorphism
`L ≅ L'` that gives a strict equivalence of two quadruples is unique, and so is the isomorphism of
the Laurent algebras.  Hence strict equivalences compose.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.laurent_app_eq_of_app_one`: a homomorphism of
  Laurent algebras is determined by its component of degree one, if that is an isomorphism.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_witness_unique`: the
  uniqueness.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.eq_trans_of_witness`: the composition.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T : Scheme.{u}} {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-- The component of degree `n + 1` of a homomorphism of Laurent algebras, in terms of those of
degrees `n` and `1`. -/
theorem laurent_succIso_comp_app (γ : laurent L ⟶ laurent L') (e : L ⟶ L')
    (hone : γ.app 1 ≫ (oneIsoL L').hom = (oneIsoL L).hom ≫ e) (n : ℤ) :
    (succIso L n).hom ≫ γ.app (n + 1) =
      ((laurent L).piece n ◁ e) ≫ (γ.app n ▷ L') ≫ (succIso L' n).hom := by
  have h : (mulIso L n 1).hom ≫ γ.app (n + 1) =
      (γ.app n ⊗ₘ γ.app 1) ≫ (mulIso L' n 1).hom := by
    rw [← mulSheaf_laurent, ← mulSheaf_laurent]
    exact mulSheaf_comp_app (laurent L) (laurent L') γ n 1
  rw [mulIso_one_right, mulIso_one_right, Category.assoc] at h
  refine (Iso.cancel_iso_hom_left
    (MonoidalCategory.whiskerLeftIso ((laurent L).piece n) (oneIsoL L)) _ _).mp (h.trans ?_)
  rw [MonoidalCategory.whiskerLeftIso_hom, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hone]
  simp only [tensorHom_def', Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc (γ.app n) ((oneIsoL L').hom)]

/-- Two homomorphisms of Laurent algebras that agree in the degrees `1` and `n` agree in degree
`n + 1`. -/
private theorem laurent_app_eq_succ {γ γ' : laurent L ⟶ laurent L'} {e : L ⟶ L'}
    (hone : γ.app 1 ≫ (oneIsoL L').hom = (oneIsoL L).hom ≫ e)
    (hone' : γ'.app 1 ≫ (oneIsoL L').hom = (oneIsoL L).hom ≫ e)
    {n : ℤ} (h : γ.app n = γ'.app n) : γ.app (n + 1) = γ'.app (n + 1) := by
  refine (Iso.cancel_iso_hom_left (succIso L n) _ _).mp ?_
  rw [laurent_succIso_comp_app γ e hone n, laurent_succIso_comp_app γ' e hone' n, h]

/-- Two homomorphisms of Laurent algebras that agree in degree `n + 1` and are the same isomorphism
in degree `1` agree in degree `n`. -/
private theorem laurent_app_eq_of_succ {γ γ' : laurent L ⟶ laurent L'} {e : L ≅ L'}
    (hone : γ.app 1 ≫ (oneIsoL L').hom = (oneIsoL L).hom ≫ e.hom)
    (hone' : γ'.app 1 ≫ (oneIsoL L').hom = (oneIsoL L).hom ≫ e.hom)
    {n : ℤ} (h : γ.app (n + 1) = γ'.app (n + 1)) : γ.app n = γ'.app n := by
  have h2 : ((laurent L).piece n ◁ e.hom) ≫ (γ.app n ▷ L') ≫ (succIso L' n).hom =
      ((laurent L).piece n ◁ e.hom) ≫ (γ'.app n ▷ L') ≫ (succIso L' n).hom := by
    rw [← laurent_succIso_comp_app γ e.hom hone n, ← laurent_succIso_comp_app γ' e.hom hone' n, h]
  have h3 := (Iso.cancel_iso_hom_left
    (MonoidalCategory.whiskerLeftIso ((laurent L).piece n) e) _ _).mp h2
  have h4 := (Iso.cancel_iso_hom_right _ _ (succIso L' n)).mp h3
  refine ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
      (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').map_injective ?_
  exact (bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T) (γ.app n) L').trans
    (h4.trans
      (bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T) (γ'.app n) L').symm)

/-- Two homomorphisms of Laurent algebras with the same isomorphism as component of degree `1` agree
in every degree. -/
theorem laurent_app_eq_of_app_one {γ γ' : laurent L ⟶ laurent L'} {e : L ≅ L'}
    (hone : γ.app 1 ≫ (oneIsoL L').hom = (oneIsoL L).hom ≫ e.hom)
    (hone' : γ'.app 1 ≫ (oneIsoL L').hom = (oneIsoL L).hom ≫ e.hom) (n : ℤ) :
    γ.app n = γ'.app n := by
  have hone1 : γ.app 1 = γ'.app 1 :=
    (Iso.cancel_iso_hom_right _ _ (oneIsoL L')).mp (hone.trans hone'.symm)
  induction n using Int.induction_on with
  | zero => exact laurent_app_eq_of_succ hone hone' (n := 0) (by rwa [zero_add])
  | succ i ih => exact laurent_app_eq_succ hone hone' ih
  | pred i ih =>
    exact laurent_app_eq_of_succ hone hone' (n := -(i : ℤ) - 1) (by rwa [sub_add_cancel])

namespace Quadruple

variable {S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- The component of degree one of `γ` is `β`, up to the isomorphisms `L^{⊗ 1} ≅ L`. -/
private theorem app_one_comp_oneIso {P Q : Quadruple f A d} (β : P.L ≅ Q.L)
    (γ : laurent P.L ≅ laurent Q.L) (h1 : γ.hom.app 1 = (pieceOneIso β).hom) :
    γ.hom.app 1 ≫ (oneIsoL Q.L).hom = (oneIsoL P.L).hom ≫ β.hom := by
  rw [show γ.hom.app 1 = P.oneIso.hom ≫ β.hom ≫ Q.oneIso.inv from h1]
  simp

/-- The pair `(β, γ)` that gives a strict equivalence of two quadruples is unique. -/
theorem strictlyEquivalent_witness_unique {P Q : Quadruple f A d}
    {β β' : P.L ≅ Q.L} {γ γ' : laurent P.L ≅ laurent Q.L}
    (h1 : γ.hom.app 1 = (pieceOneIso β).hom)
    (hψ : ∀ n : ℤ, P.twisting.app n ≫ γ.hom.app n = Q.twisting.app n)
    (h1' : γ'.hom.app 1 = (pieceOneIso β').hom)
    (hψ' : ∀ n : ℤ, P.twisting.app n ≫ γ'.hom.app n = Q.twisting.app n) :
    β = β' ∧ γ = γ' := by
  have := P.epi_app_one
  have hone : γ.hom.app 1 = γ'.hom.app 1 :=
    (cancel_epi (P.twisting.app 1)).mp ((hψ 1).trans (hψ' 1).symm)
  have hβ : β = β' := Iso.ext ((Iso.cancel_iso_hom_left (oneIsoL P.L) _ _).mp
    ((app_one_comp_oneIso β γ h1).symm.trans
      (hone ▸ app_one_comp_oneIso β' γ' h1')))
  subst hβ
  exact ⟨rfl, Iso.ext (SheafOfModules.GradedAlgebra.Hom.ext fun n ↦
      laurent_app_eq_of_app_one (e := β) (app_one_comp_oneIso β γ h1)
        (app_one_comp_oneIso β γ' h1') n)⟩

/-- The isomorphisms of modules that give strict equivalences of `P` with `Q`, of `Q` with `R` and
of `P` with `R` compose. -/
theorem eq_trans_of_witness {P Q R : Quadruple f A d}
    {β : P.L ≅ Q.L} {γ : laurent P.L ≅ laurent Q.L}
    (h1 : γ.hom.app 1 = (pieceOneIso β).hom)
    (hψ : ∀ n : ℤ, P.twisting.app n ≫ γ.hom.app n = Q.twisting.app n)
    {δ : Q.L ≅ R.L} {γ' : laurent Q.L ≅ laurent R.L}
    (h2 : γ'.hom.app 1 = (pieceOneIso δ).hom)
    (hψ' : ∀ n : ℤ, Q.twisting.app n ≫ γ'.hom.app n = R.twisting.app n)
    {ε : P.L ≅ R.L} {γ'' : laurent P.L ≅ laurent R.L}
    (h3 : γ''.hom.app 1 = (pieceOneIso ε).hom)
    (hψ'' : ∀ n : ℤ, P.twisting.app n ≫ γ''.hom.app n = R.twisting.app n) :
    β ≪≫ δ = ε := by
  refine (strictlyEquivalent_witness_unique (β := β ≪≫ δ) (γ := γ ≪≫ γ') ?_ ?_ h3 hψ'').1
  · change γ.hom.app 1 ≫ γ'.hom.app 1 = (pieceOneIso (β ≪≫ δ)).hom
    rw [h1, h2]
    simp
  · intro n
    change P.twisting.app n ≫ γ.hom.app n ≫ γ'.hom.app n = R.twisting.app n
    rw [← Category.assoc, hψ n, hψ' n]

end Quadruple

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
