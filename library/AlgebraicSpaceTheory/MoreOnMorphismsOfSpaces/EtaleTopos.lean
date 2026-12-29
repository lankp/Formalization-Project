/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/EtaleTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleLocalization
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The étale topos of a thickening of algebraic spaces

Let `G ⊂ X` be a thickening of algebraic spaces over a scheme `S`, that is a closed subspace
whose inclusion is surjective on points. Base change of étale scheme charts along the inclusion
exhibits the small étale site of `X` as a *dense subsite* of the small étale site of `G`, and
therefore induces an equivalence between the two categories of sheaves. Through the comparison
of Stacks 03G1 between scheme charts and algebraic spaces étale over a given space, the same
equivalence holds for the spaces-étale sites: the sheaf topos of `X` and the sheaf topos of its
thickening `G` are canonically equivalent.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.mem_topology_iff_exists_mem_range`: a sieve of the small
  étale site of a presheaf is covering exactly when every point of the scheme underlying the
  chart lies in the image of one of its arrows.

## References

* [Stacks Project, Tag 05ZM](https://stacks.math.columbia.edu/tag/05ZM)
* [Stacks Project, Tag 05ZK](https://stacks.math.columbia.edu/tag/05ZK)
* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### A pointwise criterion for the covering sieves of the small étale site -/

/-- **A sieve of the small étale site is covering exactly when its arrows are jointly
surjective on points.** For a sieve of an étale chart `A` of a presheaf `F` on the big fppf
site of `S`, being a covering sieve is equivalent to every point of the scheme underlying `A`
being in the image of the scheme morphism underlying one of the arrows of the sieve. -/
theorem SmallEtale.mem_topology_iff_exists_mem_range
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) {A : SmallEtale B S hS F} (T : Sieve A) :
    T ∈ SmallEtale.topology B S hS F A ↔
      ∀ x : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj A),
        ∃ (V : SmallEtale B S hS F) (g : V ⟶ A), T.arrows g ∧
          x ∈ Set.range ((BigFppfOver.toScheme B S hS).map
            ((SmallEtale.toOver B S hS F).map g)) := by
  classical
  constructor
  · intro hT x
    obtain ⟨R, hR, hRT⟩ := (SmallEtale.mem_topology_iff B S hS F).1 hT
    obtain ⟨E, rfl, hE⟩ := (SmallEtale.mem_precoverage_iff B S hS F).1 hR
    have hEet : Presieve.ofArrows
        (fun i ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (E.X i)))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map (E.f i))) ∈
        Scheme.etalePrecoverage
          ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj A)) := by
      have h := hE.2
      rwa [IsEtaleCovering, PreZeroHypercover.presieve₀_map, PreZeroHypercover.presieve₀,
        Presieve.map_ofArrows] at h
    obtain ⟨i, hi⟩ := (Scheme.ofArrows_mem_etalePrecoverage_iff.1 hEet).1 x
    exact ⟨E.X i, E.f i, hRT _ _ (Presieve.ofArrows.mk i), hi⟩
  · intro hT
    refine (SmallEtale.topology B S hS F).superset_covering ?_
      (SmallEtale.ofArrows_mem_topology B S hS F
        (fun i : Σ V : SmallEtale B S hS F, {g : V ⟶ A // T.arrows g} ↦ i.1)
        (fun i ↦ i.2.1) ?_)
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro V g ⟨i⟩
      exact i.2.2
    · rw [Scheme.ofArrows_mem_etalePrecoverage_iff]
      refine ⟨fun x ↦ ?_, fun i ↦ etale_toScheme_toOver_map B S hS F i.2.1⟩
      obtain ⟨V, g, hg, hx⟩ := hT x
      exact ⟨⟨V, ⟨g, hg⟩⟩, hx⟩

end AlgebraicGeometry.Space

end
