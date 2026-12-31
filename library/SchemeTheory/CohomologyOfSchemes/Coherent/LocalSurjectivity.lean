/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/LocalSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.EpiMono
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
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.Generators.CoherentMonoNeighbourhood

/-!
# Isomorphisms on a stalk

Let `R` be a sheaf of rings on a topological space and `φ : G ⟶ F` a homomorphism of modules, `G` of
finite type and `F` coherent. If `φ` is bijective on the stalk at `x`, then `φ` is an isomorphism on
a neighbourhood of `x`.

## Main results

* `AlgebraicGeometry.exists_isIso_over_of_stalk_isIso`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01B8, 01C0, 01Y3
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A topological space with the constant sheaf of the zero ring, as a ringed space. -/
private def auxiliaryRingedSpace (X : TopCat.{u}) : RingedSpace.{u + 1, u} where
  carrier := X
  presheaf := (Functor.const (Opens X)ᵒᵖ).obj (CommRingCat.of PUnit.{u + 2})
  IsSheaf := by
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf _
    refine ⟨PUnit.unit.{u + 2}, fun i ↦ ?_, fun s _ ↦ ?_⟩ <;>
      · dsimp only [Functor.const_obj_obj] at *
        exact Subsingleton.elim _ _

/-- A homomorphism that is locally surjective over an open `W` is an epimorphism on `W`. -/
private lemma epi_over_of_locallySurjOn {Y : RingedSpace.{u + 1, u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    {F G : SheafOfModules.{u} R} (φ : G ⟶ F) (W : Opens Y)
    (h : DCAG.SheafOfModules.LocallySurjective.LocallySurjOn (X := Y) φ W) :
    Epi (φ.over W) := by
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {V} s ↦ ?_⟩
  intro y hy
  obtain ⟨V', hV'V, ⟨t, ht⟩, hyV'⟩ := h V.left s y hy (V.hom.le hy)
  exact ⟨V', homOfLE hV'V, (Sieve.overEquiv_iff _ _).2 ⟨t, ht⟩, hyV'⟩

variable {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- If `F` is of finite type and `φ : G ⟶ F` is surjective on the stalk at `x`, then `φ` is an
epimorphism on every open in some neighbourhood of `x`. -/
private lemma exists_nbhd_forall_le_epi_over {F G : SheafOfModules.{u} R}
    [F.IsFiniteType] (φ : G ⟶ F) (x : X)
    (hx : Function.Surjective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf R.obj).map φ.val)))) :
    ∃ V : Opens X, x ∈ V ∧ ∀ W ≤ V, Epi (φ.over W) := by
  obtain ⟨V, hxV, hV⟩ := DCAG.SheafOfModules.LocallySurjective.exists_nbhd_locallySurjOn
    (X := auxiliaryRingedSpace X) φ (inferInstance : SheafOfModules.IsFiniteType.{u, u, u} F) x hx
  exact ⟨V, hxV, fun W hW ↦ epi_over_of_locallySurjOn (Y := auxiliaryRingedSpace X) φ W
    fun U t y hyU hyW ↦ hV U t y hyU (hW hyW)⟩

/-- The restriction of a monomorphism on `U` to a smaller open is a monomorphism. -/
private lemma mono_over_of_le {F G : SheafOfModules.{u} R} (φ : G ⟶ F) {U W : Opens X}
    (h : W ≤ U) (hU : Mono (φ.over U)) : Mono (φ.over W) := by
  refine (SheafOfModules.forget (R.over W)).mono_of_mono_map (f := φ.over W) ?_
  refine PresheafOfModules.mono_of_injective (fun {V} ↦ ?_)
  exact PresheafOfModules.injective_of_mono
    ((SheafOfModules.forget (R.over U)).map (φ.over U))
    (op (Over.mk (V.unop.hom ≫ homOfLE h)))

/-- Let `G` be a module of finite type and `F` a coherent module.  If `φ : G ⟶ F` is bijective on
the stalk at `x`, then it is an isomorphism on a neighbourhood of `x`. -/
@[stacks 01Y3 "part (4)"]
theorem exists_isIso_over_of_stalk_isIso {F G : SheafOfModules.{u} R}
    [F.IsCoherent] [G.IsFiniteType] (φ : G ⟶ F) (x : X)
    (hx : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf R.obj).map φ.val))) :
    ∃ U : Opens X, x ∈ U ∧ IsIso (φ.over U) := by
  have hbij : Function.Bijective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf R.obj).map φ.val))) :=
    (ConcreteCategory.isIso_iff_bijective _).1 hx
  obtain ⟨U, hxU, hmono⟩ :=
    DCAG.SheafOfModules.exists_isMono_over_of_stalk_injective φ x hbij.1
  have := SheafOfModules.IsCoherent.isFiniteType (M := F)
  obtain ⟨V, hxV, hV⟩ := exists_nbhd_forall_le_epi_over φ x hbij.2
  refine ⟨U ⊓ V, ⟨hxU, hxV⟩, ?_⟩
  have := mono_over_of_le φ (inf_le_left : U ⊓ V ≤ U) hmono
  have := hV _ (inf_le_right : U ⊓ V ≤ V)
  exact isIso_of_mono_of_epi _

end AlgebraicGeometry
