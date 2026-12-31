/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentIdealMeet.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumEffective
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# The intersection of quasi-coherent submodules is quasi-coherent

## Main definitions

* `DCAG.SheafOfModules.submoduleInfFst`, `DCAG.SheafOfModules.submoduleInfSnd`: the inclusions of
  `N₁ ⊓ N₂` in `N₁` and `N₂`.
* `AlgebraicGeometry.Space.quasicoherentIdealsInf`: the intersection of two quasi-coherent sheaves
  of ideals.

## Main results

* `DCAG.SheafOfModules.isPullback_submoduleInf`: the intersection of two submodules is their fibre
  product.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isPullback`: a fibre product of quasi-coherent
  modules on an algebraic space is quasi-coherent.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_inf`,
  `AlgebraicGeometry.Space.isQuasicoherentOnSite_idealInf`: the intersection of two quasi-coherent
  submodules of a quasi-coherent module, or of two sheaves of ideals, is quasi-coherent.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModules

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {M : _root_.SheafOfModules.{w} R}

/-- The inclusion of `N₁ ⊓ N₂` in `N₁`. -/
def submoduleInfFst (N₁ N₂ : M.Submodule) :
    (N₁ ⊓ N₂).toSheafOfModules ⟶ N₁.toSheafOfModules :=
  ⟨_root_.PresheafOfModules.Submodule.homOfLE
    (le_of_eq_of_le (_root_.SheafOfModules.Submodule.toSubmodule_inf N₁ N₂) inf_le_left)⟩

/-- The inclusion of `N₁ ⊓ N₂` in `N₂`. -/
def submoduleInfSnd (N₁ N₂ : M.Submodule) :
    (N₁ ⊓ N₂).toSheafOfModules ⟶ N₂.toSheafOfModules :=
  ⟨_root_.PresheafOfModules.Submodule.homOfLE
    (le_of_eq_of_le (_root_.SheafOfModules.Submodule.toSubmodule_inf N₁ N₂) inf_le_right)⟩

/-- The inclusion of `N₁ ⊓ N₂` in `N₁` followed by that of `N₁` is the inclusion of `N₁ ⊓ N₂`. -/
@[reassoc]
theorem submoduleInfFst_ι (N₁ N₂ : M.Submodule) :
    submoduleInfFst N₁ N₂ ≫ N₁.ι = (N₁ ⊓ N₂).ι := rfl

/-- The inclusion of `N₁ ⊓ N₂` in `N₂` followed by that of `N₂` is the inclusion of `N₁ ⊓ N₂`. -/
@[reassoc]
theorem submoduleInfSnd_ι (N₁ N₂ : M.Submodule) :
    submoduleInfSnd N₁ N₂ ≫ N₂.ι = (N₁ ⊓ N₂).ι := rfl

/-- A morphism to `M` that factors through `N₁` and through `N₂` factors through `N₁ ⊓ N₂`. -/
def submoduleInfLift (N₁ N₂ : M.Submodule) {Z : _root_.SheafOfModules.{w} R}
    (a : Z ⟶ N₁.toSheafOfModules) (b : Z ⟶ N₂.toSheafOfModules)
    (hab : a ≫ N₁.ι = b ≫ N₂.ι) : Z ⟶ (N₁ ⊓ N₂).toSheafOfModules :=
  ⟨_root_.DCAG.PresheafOfModules.Submodule.factor (N₁ ⊓ N₂).toSubmodule (a ≫ N₁.ι).val
    (fun U x ↦ by
      change ((a ≫ N₁.ι).val.app U) x ∈ N₁.obj U ⊓ N₂.obj U
      refine Submodule.mem_inf.mpr ⟨(a.val.app U x).2, ?_⟩
      rw [congrArg (fun φ : Z ⟶ M ↦ (φ.val.app U) x) hab]
      exact (b.val.app U x).2)⟩

/-- The factorization through `N₁ ⊓ N₂` followed by the inclusion is the given morphism. -/
theorem submoduleInfLift_ι (N₁ N₂ : M.Submodule) {Z : _root_.SheafOfModules.{w} R}
    (a : Z ⟶ N₁.toSheafOfModules) (b : Z ⟶ N₂.toSheafOfModules)
    (hab : a ≫ N₁.ι = b ≫ N₂.ι) :
    submoduleInfLift N₁ N₂ a b hab ≫ (N₁ ⊓ N₂).ι = a ≫ N₁.ι := rfl

/-- The intersection of two submodules is the fibre product of their inclusions. -/
theorem isPullback_submoduleInf (N₁ N₂ : M.Submodule) :
    IsPullback (submoduleInfFst N₁ N₂) (submoduleInfSnd N₁ N₂) N₁.ι N₂.ι := by
  have hw : submoduleInfFst N₁ N₂ ≫ N₁.ι = submoduleInfSnd N₁ N₂ ≫ N₂.ι := by
    rw [submoduleInfFst_ι, submoduleInfSnd_ι]
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s ↦ submoduleInfLift N₁ N₂ s.fst s.snd s.condition) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m h₁ h₂ ↦ ?_))
  · exact (cancel_mono N₁.ι).1 rfl
  · exact (cancel_mono N₂.ι).1 s.condition
  · refine (cancel_mono (N₁ ⊓ N₂).ι).1 ?_
    rw [submoduleInfLift_ι, ← submoduleInfFst_ι, ← Category.assoc, h₁]

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- A fibre product of quasi-coherent modules on an algebraic space is quasi-coherent. -/
theorem isQuasicoherentOnSite_of_isPullback {P G₁ G₂ G : Modules.{u, u} B S hS F hF}
    {p₁ : P ⟶ G₁} {p₂ : P ⟶ G₂} {f : G₁ ⟶ G} {g : G₂ ⟶ G} (h : IsPullback p₁ p₂ f g)
    (h₁ : G₁.IsQuasicoherentOnSite) (h₂ : G₂.IsQuasicoherentOnSite)
    (hG : G.IsQuasicoherentOnSite) : P.IsQuasicoherentOnSite := by
  have hbip : (G₁ ⊞ G₂).IsQuasicoherentOnSite :=
    SheafOfModules.isQuasicoherentOnSite_biprod h₁ h₂
  have hcart : IsCartesianOnAffineCharts (pullback f g) := by
    refine isCartesianOnAffineCharts_of_isLimit
      (ι := Abelian.PullbackToBiproductIsKernel.pullbackToBiproduct f g)
      (φ := biprod.desc f (-g)) ?_ ?_
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF _ hbip)
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF _ hG)
    · exact (Abelian.PullbackToBiproductIsKernel.pullbackToBiproductFork f g).condition
    · exact Abelian.PullbackToBiproductIsKernel.isLimitPullbackToBiproduct _ _
  exact isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (IsCartesianOnAffineCharts.of_iso h.isoPullback.symm hcart)

/-- The intersection of two quasi-coherent submodules of a quasi-coherent module on an algebraic
space is quasi-coherent. -/
theorem isQuasicoherentOnSite_inf {M : Modules.{u, u} B S hS F hF}
    (hM : M.IsQuasicoherentOnSite) (N₁ N₂ : M.Submodule)
    (h₁ : N₁.toSheafOfModules.IsQuasicoherentOnSite)
    (h₂ : N₂.toSheafOfModules.IsQuasicoherentOnSite) :
    (N₁ ⊓ N₂).toSheafOfModules.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isPullback B S hS F hF
    (DCAG.SheafOfModules.isPullback_submoduleInf N₁ N₂) h₁ h₂ hM

variable (X : AlgebraicSpaces B S hS)

/-- The intersection of two quasi-coherent sheaves of ideals on an algebraic space is
quasi-coherent. -/
theorem isQuasicoherentOnSite_idealInf
    (I₁ I₂ : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (h₁ : I₁.toSheafOfModules.IsQuasicoherentOnSite)
    (h₂ : I₂.toSheafOfModules.IsQuasicoherentOnSite) :
    (I₁ ⊓ I₂).toSheafOfModules.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_inf B S hS X.1 X.2
    (SheafOfModules.isQuasicoherentOnSite_unit (structureRingSheaf B S hS X)) I₁ I₂ h₁ h₂

/-- The intersection of two quasi-coherent sheaves of ideals. -/
def quasicoherentIdealsInf (I₁ I₂ : QuasicoherentIdeals B S hS X) :
    QuasicoherentIdeals B S hS X :=
  ⟨I₁.1 ⊓ I₂.1, isQuasicoherentOnSite_idealInf B S hS X I₁.1 I₂.1 I₁.2 I₂.2⟩

/-- The intersection of quasi-coherent sheaves of ideals as `⊓`. -/
instance quasicoherentIdealsMin : Min (QuasicoherentIdeals B S hS X) :=
  ⟨quasicoherentIdealsInf B S hS X⟩

/-- The sheaf of ideals of `I₁ ⊓ I₂` is the intersection of those of `I₁` and `I₂`. -/
@[simp]
theorem coe_quasicoherentIdealsInf (I₁ I₂ : QuasicoherentIdeals B S hS X) :
    (I₁ ⊓ I₂).1 = I₁.1 ⊓ I₂.1 := rfl

end AlgebraicGeometry.Space
