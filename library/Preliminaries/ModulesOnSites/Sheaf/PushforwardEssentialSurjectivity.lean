/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardEssentialSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Subterminal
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
public import Mathlib.RingTheory.Radical.NatInt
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
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjointPullPush
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Isomorphisms of sheaves of modules and of sheaves of sets
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe w v u v' u'

namespace DCAG.Sheaves.PushforwardEssentialImage

section ReflectIso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] {R : Sheaf J RingCat.{w}}
  {M N : SheafOfModules.{w} R}

/-- A morphism of sheaves of modules that is an isomorphism of sheaves of sets is an isomorphism. -/
lemma isIso_of_isIso_moduleSheafFunctor_map (φ : M ⟶ N)
    (h : IsIso ((Sheaf.moduleSheafFunctor R).map φ)) : IsIso φ := by
  let _ := h
  have hsi : ∀ (X : Cᵒᵖ) (x : (Sheaf.sectionsFunctor J X).obj (Sheaf.moduleSheaf R M)),
      (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ))
        ((Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map φ) x) = x := fun X x ↦ by
    rw [← (Sheaf.sectionsFunctor J X).map_comp_apply, IsIso.hom_inv_id,
      (Sheaf.sectionsFunctor J X).map_id_apply]
  have his : ∀ (X : Cᵒᵖ) (y : (Sheaf.sectionsFunctor J X).obj (Sheaf.moduleSheaf R N)),
      (Sheaf.sectionsFunctor J X).map ((Sheaf.moduleSheafFunctor R).map φ)
        ((Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) y) = y :=
    fun X y ↦ by
    rw [← (Sheaf.sectionsFunctor J X).map_comp_apply, IsIso.inv_hom_id,
      (Sheaf.sectionsFunctor J X).map_id_apply]
  have hadd : ∀ (X : Cᵒᵖ) (x y : (Sheaf.sectionsFunctor J X).obj (Sheaf.moduleSheaf R N)),
      (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) (x + y) =
        (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) x +
          (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) y :=
    fun X x y ↦ by
    refine (Function.LeftInverse.injective (hsi X)) ?_
    rw [Sheaf.sectionsFunctor_map_moduleSheafFunctor_map_add, his, his, his]
  have hsmul : ∀ (X : Cᵒᵖ) (r : (Sheaf.sectionsFunctor J X).obj (Sheaf.ringSheaf R))
      (y : (Sheaf.sectionsFunctor J X).obj (Sheaf.moduleSheaf R N)),
      (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) (r • y) =
        r • (Sheaf.sectionsFunctor J X).map (inv ((Sheaf.moduleSheafFunctor R).map φ)) y :=
    fun X r y ↦ by
    refine (Function.LeftInverse.injective (hsi X)) ?_
    rw [Sheaf.sectionsFunctor_map_moduleSheafFunctor_map_smul, his, his]
  refine ⟨ofSheafHom (inv ((Sheaf.moduleSheafFunctor R).map φ)) hadd hsmul,
    hom_ext_moduleSheafFunctor ?_, hom_ext_moduleSheafFunctor ?_⟩ <;>
  rw [CategoryTheory.Functor.map_comp, moduleSheafFunctor_map_ofSheafHom,
    CategoryTheory.Functor.map_id] <;> simp

end ReflectIso

end DCAG.Sheaves.PushforwardEssentialImage
