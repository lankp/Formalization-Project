/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/ToposThickening/ExtensionDifference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom

/-!
# Sheaves of modules annihilated by the kernel of a surjection of sheaves of rings

Let `α : R ⟶ S` be a locally surjective morphism of sheaves of rings on a site.

## Main definitions

* `Deformation.ToposThickening.descendModule`: a sheaf of `R`-modules annihilated by the kernel of
  `α` is the restriction of scalars of a sheaf of `S`-modules.

## References

* [Stacks Project, Tag 08MD](https://stacks.math.columbia.edu/tag/08MD)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits TensorProduct
open AlgebraicGeometry (RingedTopos RingedToposHom)
open DCAG.Sheaves.ToposPushforward (pushforwardCommRingFunctor)

universe v u w v' u' w' e

namespace Deformation.ToposThickening

section ModuleDescent

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R S : Sheaf J RingCat.{w}} (α : R ⟶ S)

/-- The presheaf of rings obtained by dividing a sheaf of rings, section by section, by the
kernel of a map of sheaves of rings. -/
def quotientKerPresheaf : Cᵒᵖ ⥤ RingCat.{w} where
  obj U := RingCat.of (R.obj.obj U ⧸ RingHom.ker (α.hom.app U).hom)
  map {U V} f := RingCat.ofHom (Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (R.obj.map f).hom) (by
      intro a ha
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change (α.hom.app V) (R.obj.map f a) = 0
      have h := ConcreteCategory.congr_hom (α.hom.naturality f) a
      dsimp at h
      rw [h, show α.hom.app U a = 0 from ha, map_zero]))
  map_id U := by
    ext a
    change Ideal.Quotient.mk _ (R.obj.map (𝟙 U) a) = _
    simp
  map_comp f g := by
    ext a
    change Ideal.Quotient.mk _ (R.obj.map (f ≫ g) a) = _
    simp [Functor.map_comp]

/-- The injection of that sectionwise quotient into the target sheaf of rings. -/
def quotientKerInclusion : quotientKerPresheaf α ⟶ S.obj where
  app U := RingCat.ofHom (α.hom.app U).hom.kerLift
  naturality {U V} f := by
    ext a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ConcreteCategory.congr_hom (α.hom.naturality f) a

/-- The sectionwise quotient injects into the target sheaf of rings. -/
lemma quotientKerInclusion_injective (U : Cᵒᵖ) :
    Function.Injective ((quotientKerInclusion α).app U) :=
  (α.hom.app U).hom.kerLift_injective

/-- If the map of sheaves of rings is locally surjective, so is the injection of the
sectionwise quotient. -/
lemma quotientKerInclusion_locallySurjective
    [Presheaf.IsLocallySurjective J α.hom] :
    Presheaf.IsLocallySurjective J (quotientKerInclusion α) :=
  ⟨fun x => J.superset_covering (by rintro V f ⟨a, ha⟩; exact ⟨Ideal.Quotient.mk _ a, ha⟩)
    (Presheaf.imageSieve_mem J α.hom x)⟩

/-- The sheaf of `S`-modules of a sheaf of `R`-modules annihilated by the kernel of a locally
surjective morphism `R ⟶ S`, with the isomorphism between its restriction of scalars and the given
sheaf. -/
noncomputable def descendModule
    [Presheaf.IsLocallySurjective J α.hom]
    (M : SheafOfModules.{w} R)
    (hM : ∀ (U : Cᵒᵖ) (a : R.obj.obj U), α.hom.app U a = 0 →
      ∀ m : M.val.obj U, a • m = 0) :
    Σ N : SheafOfModules.{w} S, (SheafOfModules.restrictScalars α).obj N ≅ M := by
  let hT (U : Cᵒᵖ) : Module.IsTorsionBySet (R.obj.obj U) (M.val.obj U)
      (RingHom.ker (α.hom.app U).hom) := fun m a => hM U a a.property m
  letI (U : Cᵒᵖ) : Module ((quotientKerPresheaf α).obj U) (M.val.presheaf.obj U) := (hT U).module
  let M₀ : PresheafOfModules.{w} (quotientKerPresheaf α) :=
    PresheafOfModules.ofPresheaf M.val.presheaf (by
      intro U V f a m
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact M.val.map_smul f a m)
  letI : Presheaf.IsLocallyInjective J (quotientKerInclusion α) :=
    Presheaf.isLocallyInjective_of_injective J _ (quotientKerInclusion_injective α)
  letI : Presheaf.IsLocallySurjective J (quotientKerInclusion α) :=
    quotientKerInclusion_locallySurjective α
  let N := PresheafOfModules.sheafify (quotientKerInclusion α)
    (M₀ := M₀) (A := (⟨M₀.presheaf, M.isSheaf⟩ : Sheaf J AddCommGrpCat.{w}))
    (𝟙 M₀.presheaf)
  have hm (U : Cᵒᵖ) (r : R.obj.obj U) (m : M.val.obj U) :
      (α.hom.app U r) • (show N.val.obj U from m) = r • m :=
    (((PresheafOfModules.toSheafify (quotientKerInclusion α)
      (M₀ := M₀) (A := (⟨M₀.presheaf, M.isSheaf⟩ : Sheaf J AddCommGrpCat.{w}))
      (𝟙 M₀.presheaf)).app U).hom.map_smul
      (Ideal.Quotient.mk _ r) m).symm
  let e : (SheafOfModules.restrictScalars α).obj N ⟶ M :=
    ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) (fun U r m => hm U r m)⟩
  let e' : M ⟶ (SheafOfModules.restrictScalars α).obj N :=
    ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) (fun U r m => (hm U r m).symm)⟩
  exact ⟨N, {
    hom := e
    inv := e'
    hom_inv_id := by ext; rfl
    inv_hom_id := by ext; rfl }⟩

end ModuleDescent

end Deformation.ToposThickening

end
