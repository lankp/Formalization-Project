/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FaithfullyFlatExtendScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseShortExact
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Extension of scalars along a locally faithfully flat morphism
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.PresheafOfModules.ChangeOfRings

namespace DCAG.Sheaves.RingedToposModules

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)

/-- Each object has a covering by objects `V` with `A₂(V)` faithfully flat over `A₁(V)`. -/
def LocallyFaithfullyFlat : Prop :=
  ∀ U : C, ∃ (I : Type (max u v)) (X : I → C) (f : ∀ i, X i ⟶ U),
    Sieve.ofArrows X f ∈ J U ∧ ∀ i, ((θ.app (op (X i))).hom).FaithfullyFlat

/-- If `A₂(V)` is faithfully flat over `A₁(V)`, then `P(V) → A₂(V) ⊗ P(V)` is injective. -/
theorem injective_changeOfRingsAdjunction_unit_app_app (V : Cᵒᵖ)
    (hV : ((θ.app V).hom).FaithfullyFlat) (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    Function.Injective (((changeOfRingsAdjunction θ).unit.app P).app V).hom := by
  let : Algebra (A₁.obj V) (A₂.obj V) := (θ.app V).hom.toAlgebra
  have : Module.FaithfullyFlat (A₁.obj V) (A₂.obj V) := hV
  let : Module (A₁.obj V) (P.obj V) := (P.obj V).isModule
  intro a b hab
  rw (transparency := .default) [changeOfRingsAdjunction_unit_app_apply,
    changeOfRingsAdjunction_unit_app_apply] at hab
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := A₁.obj V) (B := A₂.obj V) _ hab

/-- If `θ` is locally faithfully flat, then `P ⟶ A₂ ⊗ P` is locally injective. -/
theorem isLocallyInjective_changeOfRingsAdjunction_unit_app
    (hθ : LocallyFaithfullyFlat J θ) (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map ((changeOfRingsAdjunction θ).unit.app P)) := by
  constructor
  intro U x y hxy
  obtain ⟨I, X, f, hcov, hff⟩ := hθ U.unop
  apply J.superset_covering
    ((Sieve.generate_le_iff (Presieve.ofArrows X f)
      (Presheaf.equalizerSieve x y)).2 ((Presieve.ofArrows_le_iff).2 ?_)) hcov
  intro i
  rw [Presheaf.equalizerSieve_apply]
  let ψ := (changeOfRingsAdjunction θ).unit.app P
  change (ψ.app U).hom x = (ψ.app U).hom y at hxy
  apply injective_changeOfRingsAdjunction_unit_app_app θ (op (X i)) (hff i) P
  have hrel := congrArg
    ((((changeOfRings θ ⋙ restrictScalars θ).obj P).map (f i).op).hom) hxy
  rwa [← PresheafOfModules.naturality_apply ψ (f i).op x,
    ← PresheafOfModules.naturality_apply ψ (f i).op y] at hrel

section ComparisonPresheaf

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}} (a : O ⟶ A₁)
variable (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A morphism to a presheaf of rings that is a sheaf, as one to the sheaf. -/
abbrev ringMapToCommRingSheaf : ringPresheaf O ⟶ (commRingSheaf J A₁ h₁).obj :=
  Functor.whiskerRight a (forget₂ CommRingCat.{w} RingCat.{w})

variable [Presheaf.IsLocallyInjective J (ringMapToCommRingSheaf J a h₁)]
  [Presheaf.IsLocallySurjective J (ringMapToCommRingSheaf J a h₁)]

/-- Restriction of scalars along a locally bijective morphism of presheaves of rings gives no new
morphisms: if there is one morphism `M ⟶ W` only, then so for the restrictions. -/
theorem subsingleton_hom_forget_restrictScalars
    (M W : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) (hsub : Subsingleton (M ⟶ W)) :
    Subsingleton
      ((SheafOfModules.forget (commRingSheaf J A₁ h₁) ⋙
          PresheafOfModules.restrictScalars (ringMapToCommRingSheaf J a h₁)).obj M ⟶
        (SheafOfModules.forget (commRingSheaf J A₁ h₁) ⋙
          PresheafOfModules.restrictScalars (ringMapToCommRingSheaf J a h₁)).obj W) :=
  @Equiv.subsingleton _ _
    ((PresheafOfModules.sheafificationAdjunction
      (ringMapToCommRingSheaf J a h₁)).fullyFaithfulROfIsIsoCounit.homEquiv
        (X := M) (Y := W)).symm hsub

/-- Let `a : O ⟶ A₁` be locally bijective and `θ ∘ a` locally faithfully flat. Then `M` is zero if
its extension of scalars along `θ` is. -/
theorem isZero_of_isZero_extendScalars_obj_of_locallyFaithfullyFlat_comp
    (hσ : LocallyFaithfullyFlat J (a ≫ θ))
    (M : SheafOfModules.{w} (commRingSheaf J A₁ h₁))
    (h : IsZero ((extendScalars J θ h₁ h₂).obj M)) : IsZero M := by
  set P := (SheafOfModules.forget (commRingSheaf J A₁ h₁) ⋙
    PresheafOfModules.restrictScalars (ringMapToCommRingSheaf J a h₁)).obj M
  set N := (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
    ((changeOfRings (a ≫ θ)).obj P)
  set W := (SheafOfModules.restrictScalars (commRingSheafMap J θ h₁ h₂)).obj N
  have hsubP := subsingleton_hom_forget_restrictScalars J a h₁ M W
    (@Equiv.subsingleton _ _ ((extendRestrictScalarsAdjunction J θ h₁ h₂).homEquiv M N).symm
      ⟨h.eq_of_src⟩)
  set u₂ := (PresheafOfModules.sheafificationAdjunction
    (R := commRingSheaf J A₂ h₂) (𝟙 _)).unit.app ((changeOfRings (a ≫ θ)).obj P)
  have h2 : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf (ringPresheaf O)).map
        ((restrictScalars (a ≫ θ)).map u₂)) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf A₂)).map u₂))
  set g : P ⟶ (SheafOfModules.forget (commRingSheaf J A₁ h₁) ⋙
      PresheafOfModules.restrictScalars (ringMapToCommRingSheaf J a h₁)).obj W :=
    (changeOfRingsAdjunction (a ≫ θ)).unit.app P ≫ (restrictScalars (a ≫ θ)).map u₂
  have fac : (PresheafOfModules.toPresheaf (ringPresheaf O)).map
        ((changeOfRingsAdjunction (a ≫ θ)).unit.app P) ≫
      (PresheafOfModules.toPresheaf (ringPresheaf O)).map ((restrictScalars (a ≫ θ)).map u₂) =
      (PresheafOfModules.toPresheaf (ringPresheaf O)).map g :=
    ((PresheafOfModules.toPresheaf (ringPresheaf O)).map_comp _ _).symm
  have hgli := (Presheaf.isLocallyInjective_iff_of_fac J fac).2
    (isLocallyInjective_changeOfRingsAdjunction_unit_app J (a ≫ θ) hσ P)
  have hinj : ∀ (V : Cᵒᵖ), Function.Injective ((0 : M ⟶ W).val.app V) := fun V x y _ ↦ by
    refine M.isSheaf.isSeparated _ _ (hgli.equalizerSieve_mem x y ?_) x y (fun _ _ hf ↦ by exact hf)
    rw [hsubP.elim g 0, Functor.map_zero]
    exact (AddMonoidHom.zero_apply x).trans (AddMonoidHom.zero_apply y).symm
  have hmono : Mono (0 : M ⟶ W) := SheafOfModules.mono_of_sectionwise_injective _ hinj
  exact (IsZero.iff_id_eq_zero M).mpr ((cancel_mono (0 : M ⟶ W)).1 (by simp))

end ComparisonPresheaf

end DCAG.Sheaves.RingedToposModules
