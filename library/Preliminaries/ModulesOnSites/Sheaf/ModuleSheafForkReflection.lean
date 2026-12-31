/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ModuleSheafForkReflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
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
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Equalizers of sheaves of modules and of sheaves of sets
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Sheaves.RingedToposModules

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  {R : Sheaf J RingCat.{w}} {E F H : SheafOfModules.{w} R} {ι : E ⟶ F} {φ ψ : F ⟶ H}

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- A fork of sheaves of modules is one of sheaves of sets. -/
lemma moduleSheafFunctor_fork_condition (w : ι ≫ φ = ι ≫ ψ) :
    (Sheaf.moduleSheafFunctor R).map ι ≫ (Sheaf.moduleSheafFunctor R).map φ =
      (Sheaf.moduleSheafFunctor R).map ι ≫ (Sheaf.moduleSheafFunctor R).map ψ := by
  rw [← Functor.map_comp, ← Functor.map_comp, w]

section Fixed

variable (w : ι ≫ φ = ι ≫ ψ)
  (h : IsLimit (Fork.ofι ((Sheaf.moduleSheafFunctor R).map ι)
    (moduleSheafFunctor_fork_condition w)))

omit [J.HasSheafCompose (forget RingCat.{w})] in
include h in
/-- The arrow of a fork that is an equalizer of sheaves of sets is a monomorphism of sheaves of
sets. -/
lemma mono_moduleSheafFunctor_map_of_isLimitFork :
    Mono ((Sheaf.moduleSheafFunctor R).map ι) :=
  Fork.IsLimit.mono h

/-- The factorization of a fork through an equalizer of sheaves of sets. -/
noncomputable def forkModuleSheafLift (s : Fork φ ψ) :
    (Sheaf.moduleSheafFunctor R).obj s.pt ⟶ (Sheaf.moduleSheafFunctor R).obj E :=
  Fork.IsLimit.lift h ((Sheaf.moduleSheafFunctor R).map s.ι)
    (moduleSheafFunctor_fork_condition s.condition)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- `forkModuleSheafLift` followed by `ι` is the given arrow. -/
@[simp]
lemma forkModuleSheafLift_comp (s : Fork φ ψ) :
    forkModuleSheafLift w h s ≫ (Sheaf.moduleSheafFunctor R).map ι =
      (Sheaf.moduleSheafFunctor R).map s.ι :=
  Fork.IsLimit.lift_ι' h _ _

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- `forkModuleSheafLift` is additive. -/
lemma forkModuleSheafLift_add (s : Fork φ ψ) :
    Sheaf.moduleAddHom R s.pt ≫ forkModuleSheafLift w h s =
      prod.map (forkModuleSheafLift w h s) (forkModuleSheafLift w h s) ≫
        Sheaf.moduleAddHom R E := by
  have := mono_moduleSheafFunctor_map_of_isLimitFork w h
  refine (cancel_mono ((Sheaf.moduleSheafFunctor R).map ι)).mp ?_
  rw [Category.assoc, forkModuleSheafLift_comp, moduleAddHom_comp_moduleSheafFunctor_map,
    Category.assoc, moduleAddHom_comp_moduleSheafFunctor_map, ← Category.assoc, prod.map_map,
    forkModuleSheafLift_comp]

/-- `forkModuleSheafLift` is linear. -/
lemma forkModuleSheafLift_smul (s : Fork φ ψ) :
    Sheaf.moduleSMulHom R s.pt ≫ forkModuleSheafLift w h s =
      prod.map (𝟙 (Sheaf.ringSheaf R)) (forkModuleSheafLift w h s) ≫ Sheaf.moduleSMulHom R E := by
  have := mono_moduleSheafFunctor_map_of_isLimitFork w h
  refine (cancel_mono ((Sheaf.moduleSheafFunctor R).map ι)).mp ?_
  rw [Category.assoc, forkModuleSheafLift_comp, moduleSMulHom_comp_moduleSheafFunctor_map,
    Category.assoc, moduleSMulHom_comp_moduleSheafFunctor_map, ← Category.assoc, prod.map_map,
    Category.comp_id, forkModuleSheafLift_comp]

/-- `forkModuleSheafLift` as a morphism of sheaves of modules. -/
noncomputable def forkLift (s : Fork φ ψ) : s.pt ⟶ E :=
  homEquivSubtype.symm
    ⟨forkModuleSheafLift w h s, forkModuleSheafLift_add w h s, forkModuleSheafLift_smul w h s⟩

/-- The morphism of sheaves of sets of `forkLift` is `forkModuleSheafLift`. -/
@[simp]
lemma moduleSheafFunctor_map_forkLift (s : Fork φ ψ) :
    (Sheaf.moduleSheafFunctor R).map (forkLift w h s) = forkModuleSheafLift w h s := rfl

/-- A fork of sheaves of modules that is an equalizer of sheaves of sets is an equalizer. -/
noncomputable def isLimitForkOfIsLimitForkModuleSheaf : IsLimit (Fork.ofι ι w) := by
  have := mono_moduleSheafFunctor_map_of_isLimitFork w h
  refine Fork.IsLimit.mk _ (forkLift w h) (fun s ↦ ?_) (fun s m hm ↦ ?_)
  · refine hom_ext_moduleSheafFunctor ?_
    rw [Functor.map_comp, moduleSheafFunctor_map_forkLift, Fork.ι_ofι,
      forkModuleSheafLift_comp]
  · rw [Fork.ι_ofι] at hm
    refine hom_ext_moduleSheafFunctor ((cancel_mono ((Sheaf.moduleSheafFunctor R).map ι)).mp ?_)
    rw [moduleSheafFunctor_map_forkLift, forkModuleSheafLift_comp, ← Functor.map_comp, hm]

end Fixed

/-- The functor from sheaves of modules to sheaves of sets reflects equalizers. -/
instance reflectsLimit_parallelPair_moduleSheafFunctor :
    ReflectsLimit (parallelPair φ ψ) (Sheaf.moduleSheafFunctor R) where
  reflects {c} hc :=
    ⟨(isLimitForkOfIsLimitForkModuleSheaf (Fork.condition c)
      (isLimitMapConeForkEquiv (Sheaf.moduleSheafFunctor R) (Fork.condition c)
        (hc.ofIsoLimit ((Cone.functoriality (parallelPair φ ψ)
          (Sheaf.moduleSheafFunctor R)).mapIso (Fork.isoForkOfι c))))).ofIsoLimit
      (Fork.isoForkOfι c).symm⟩

end DCAG.Sheaves.RingedToposModules
