/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPresentationExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPowerPresentation

/-!
# Products of sections and exact sequences on stalks

## Main results

* `DCAG.GradedAlgebra.homogeneousProd_succ`: the product of `k + 1` sections of degree one is the
  first one times the product of the others.
* `SheafOfModules.SymPresentation.exists_common_germ₂`: a germ at `x` of one presheaf and finitely
  many of another are the germs of sections over one neighbourhood of `x`.
* `SheafOfModules.SymPresentation.eqToHom_val_app`: the isomorphism of the parts of a graded sheaf
  of modules in equal degrees is `DCAG.degCast` on sections.
* `SheafOfModules.SymPresentation.stalkMapL_comp_eq_zero`: if `q ≫ p = 0`, then the composition on
  stalks is zero.
* `SheafOfModules.SymPresentation.range_stalkMapL_eq_ker_stalkMapL`: if `M₂ ⟶ M₁ ⟶ M ⟶ 0` is exact,
  then so is the sequence of stalks at `M₁`.

## References

* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace CategoryTheory.Sheaf
open scoped TensorProduct

universe u v w a

namespace DCAG.GradedAlgebra

/-! ### Peeling the ordered product of degree-one sections on the left -/

/-- The product of `k + 1` sections of degree one is the first one times the product of the others.
-/
theorem homogeneousProd_succ {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    {Pc : ℤ → PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}
    (A : DCAG.GradedAlgebra Pc) (Y : Cᵒᵖ) (k : ℕ)
    (hk : (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ)) (z : Fin (k + 1) → (Pc 1).obj Y) :
    A.homogeneousProd Y (k + 1) z =
      DCAG.degCast (F := fun l : ℤ ↦ ((Pc l).obj Y : Type (max w a))) hk
        ((A.mul 1 (k : ℤ)).app Y (z 0) (A.homogeneousProd Y k fun i ↦ z i.succ)) := by
  refine Eq.trans (A.homogeneousProdLeft_eq_homogeneousProd Y (k + 1) z).symm ?_
  change DCAG.degCast (F := fun l : ℤ ↦ ((Pc l).obj Y : Type (max w a))) hk
      ((A.mul 1 (k : ℤ)).app Y (z 0) (A.homogeneousProdLeft Y k fun i ↦ z i.succ)) = _
  exact congrArg
    (fun y ↦ DCAG.degCast (F := fun l : ℤ ↦ ((Pc l).obj Y : Type (max w a))) hk
      ((A.mul 1 (k : ℤ)).app Y (z 0) y))
    (A.homogeneousProdLeft_eq_homogeneousProd Y k fun i ↦ z i.succ)

end DCAG.GradedAlgebra

namespace SheafOfModules.SymPresentation

/-! ### Two families of germs represented over one open -/

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}

/-- A germ at `x` of one presheaf and finitely many of another are the germs of sections over one
neighbourhood of `x`. -/
theorem exists_common_germ₂ (P Q : TopCat.Presheaf AddCommGrpCat.{u} X) (x : ↥X) (n : ℕ)
    (b : ↑(TopCat.Presheaf.stalk P x)) (m : Fin n → ↑(TopCat.Presheaf.stalk Q x)) :
    ∃ (U : Opens ↥X) (hx : x ∈ U) (t : P.obj (op U)) (s : Fin n → Q.obj (op U)),
      TopCat.Presheaf.germ P U x hx t = b ∧
        ∀ i, TopCat.Presheaf.germ Q U x hx (s i) = m i := by
  obtain ⟨U₁, h₁, t₁, ht₁⟩ := TopCat.Presheaf.exists_germ_eq P b
  obtain ⟨U₂, h₂, s₂, hs₂⟩ := exists_common_germ Q x n m
  refine ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, P.map (homOfLE inf_le_left).op t₁,
    fun i ↦ Q.map (homOfLE inf_le_right).op (s₂ i), ?_, fun i ↦ ?_⟩
  · exact (TopCat.Presheaf.germ_res_apply P (homOfLE inf_le_left) x ⟨h₁, h₂⟩ t₁).trans ht₁
  · exact (TopCat.Presheaf.germ_res_apply Q (homOfLE inf_le_right) x ⟨h₁, h₂⟩ (s₂ i)).trans
      (hs₂ i)

/-! ### Transport along an equality of degrees -/

/-- The isomorphism of the parts of a graded sheaf of modules in equal degrees is `DCAG.degCast` on
sections. -/
theorem eqToHom_val_app {O : Sheaf (Opens.grothendieckTopology ↥X) RingCat.{u}}
    (Y : ℤ → SheafOfModules.{u} O) {i j : ℤ} (h : i = j) (U : (Opens ↥X)ᵒᵖ)
    (y : (Y i).val.obj U) :
    (eqToHom (congrArg Y h)).val.app U y =
      DCAG.degCast (F := fun l : ℤ ↦ ((Y l).val.obj U : Type u)) h y := by
  subst h; rfl

/-! ### The presentation of a symmetric power, in degree `k + 1` -/

variable {M₂ M₁ M : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  {A' B' : GradedAlgebra.{u, u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (ι : M₁ ⟶ A'.piece 1) (κ : M ⟶ B'.piece 1)
  (hA' : GradedAlgebra.IsSymmetricAlgebra A' ι) (hB' : GradedAlgebra.IsSymmetricAlgebra B' κ)
  (q : M₂ ⟶ M₁) (p : M₁ ⟶ M) (hqp : q ≫ p = 0)

/-! ### Exactness -/

include hqp in
/-- If `q ≫ p = 0`, then the composition on stalks is zero. -/
theorem stalkMapL_comp_eq_zero (x : ↥X) (w : ↑(TopCat.Presheaf.stalk M₂.val.presheaf x)) :
    PresheafOfModules.stalkMapL x (valHom p)
      (PresheafOfModules.stalkMapL x (valHom q) w) = 0 := by
  refine (TopCat.Presheaf.exists_germ_eq M₂.val.presheaf w).elim fun U hU ↦
    hU.elim fun hx hU' ↦ hU'.elim fun w₀ hw₀ ↦ ?_
  refine Eq.trans (congrArg (fun y ↦ PresheafOfModules.stalkMapL x (valHom p)
    (PresheafOfModules.stalkMapL x (valHom q) y)) hw₀.symm) ?_
  refine Eq.trans (congrArg (PresheafOfModules.stalkMapL x (valHom p))
    (PresheafOfModules.stalkMapL_germ x (valHom q) U hx w₀)) ?_
  refine Eq.trans (PresheafOfModules.stalkMapL_germ x (valHom p) U hx _) ?_
  refine Eq.trans (congrArg (TopCat.Presheaf.germ M.val.presheaf U x hx) ?_) (map_zero _)
  exact ((comp_val_app_apply q p (op U) w₀).symm.trans
    (congrArg (fun g : M₂ ⟶ M ↦ g.val.app (op U) w₀) hqp)).trans
    (zero_val_app_apply (op U) w₀)

/-- If `M₂ ⟶ M₁ ⟶ M ⟶ 0` is exact, then so is the sequence of stalks at `M₁`. -/
theorem range_stalkMapL_eq_ker_stalkMapL (hS : (ShortComplex.mk q p hqp).Exact) (x : ↥X) :
    LinearMap.range (PresheafOfModules.stalkMapL x (valHom q)) =
      LinearMap.ker (PresheafOfModules.stalkMapL x (valHom p)) := by
  have hstalk := (AlgebraicGeometry.SheafOfModules.exact_iff_stalkFunctor_map_exact
    (ShortComplex.mk q p hqp)).1 hS x
  refine SetLike.ext fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · refine LinearMap.mem_ker.2 ((LinearMap.mem_range.1 ht).elim fun w hw ↦ ?_)
    exact Eq.trans (congrArg (PresheafOfModules.stalkMapL x (valHom p)) hw.symm)
      (stalkMapL_comp_eq_zero q p hqp x w)
  · exact ((ShortComplex.moduleCat_exact_iff _).1 hstalk t (LinearMap.mem_ker.1 ht)).elim
      fun w hw ↦ ⟨w, hw⟩

end SheafOfModules.SymPresentation

end
