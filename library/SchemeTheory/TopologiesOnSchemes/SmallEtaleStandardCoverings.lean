/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleStandardCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Preliminaries.SitesAndSheaves.Continuous.CoveringPullbacks
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import SchemeTheory.LimitsOfSchemes.Descending.InfiniteProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Standard étale coverings in the small étale site

A standard étale covering is a finite jointly surjective family of étale morphisms of affine
schemes. In the small étale site of a scheme `S`, those of an object `U` with affine total space are
cofinal among its coverings.

## Main definitions

* `AlgebraicGeometry.IsSmallEtaleStandardCovering`: a family in the small étale site that is a
  standard étale covering of schemes.
* `AlgebraicGeometry.smallEtaleStandardHypercover`: the family in the small étale site given by
  étale morphisms to the total space of an object.

## Main results

* `AlgebraicGeometry.IsSmallEtaleStandardCovering.sieve₀_mem_smallEtaleTopology`: such a family
  generates a covering sieve.
* `AlgebraicGeometry.exists_isSmallEtaleStandardCovering_sieve₀_le`: each covering sieve of an
  object with affine total space contains one.

## References

* [Stacks Project, Tag 03X9](https://stacks.math.columbia.edu/tag/03X9)
* [Stacks Project, Tag 03XA](https://stacks.math.columbia.edu/tag/03XA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry

variable (S : Scheme.{u})

/-! ### Standard coverings in the small étale site -/

/-- A family in the small étale site whose target has affine total space and whose family of schemes
is a standard étale covering. -/
def IsSmallEtaleStandardCovering {U : S.Etale} (E : PreZeroHypercover.{v} U) : Prop :=
  ∃ h : IsAffine U.left,
    @IsStandardCovering .etale U.left h E.I₀ (fun i ↦ (E.X i).left) (fun i ↦ (E.f i).left)

/-- The target and the members of a standard étale covering have affine total space. -/
theorem IsSmallEtaleStandardCovering.isAffine {U : S.Etale}
    {E : PreZeroHypercover.{v} U} (h : IsSmallEtaleStandardCovering S E) :
    IsAffine U.left ∧ ∀ i, IsAffine (E.X i).left := by
  obtain ⟨hU, hstd⟩ := h
  let := hU
  exact ⟨hU, hstd.affine_source⟩

/-- A standard étale covering generates a covering sieve. -/
@[sga "4 VII 1.2" "special case"]
theorem IsSmallEtaleStandardCovering.sieve₀_mem_smallEtaleTopology {U : S.Etale}
    (E : PreZeroHypercover.{v} U) (h : IsSmallEtaleStandardCovering S E) :
    E.sieve₀ ∈ Scheme.smallEtaleTopology S U := by
  obtain ⟨hU, hstd⟩ := h
  rw [PreZeroHypercover.sieve₀, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact hstd.jointly_surjective

/-- The family in the small étale site given by étale morphisms to the total space of an object `U`.
-/
def smallEtaleStandardHypercover {U : S.Etale} {I : Type v} {V : I → Scheme.{u}}
    (g : ∀ i, V i ⟶ U.left) (hg : ∀ i, Etale (g i)) : PreZeroHypercover.{v} U where
  I₀ := I
  X i := haveI := hg i; Scheme.Etale.mk (g i ≫ U.hom)
  f i := MorphismProperty.Over.homMk (g i)

/-- The total space of the `i`-th member of `smallEtaleStandardHypercover S g hg` is `V i`. -/
@[simp]
theorem smallEtaleStandardHypercover_X_left {U : S.Etale} {I : Type v}
    {V : I → Scheme.{u}} (g : ∀ i, V i ⟶ U.left) (hg : ∀ i, Etale (g i)) (i : I) :
    ((smallEtaleStandardHypercover S g hg).X i).left = V i := rfl

/-- The morphism of schemes underlying the `i`-th map of `smallEtaleStandardHypercover S g hg`
is `g i`. -/
@[simp]
theorem smallEtaleStandardHypercover_f_left {U : S.Etale} {I : Type v}
    {V : I → Scheme.{u}} (g : ∀ i, V i ⟶ U.left) (hg : ∀ i, Etale (g i)) (i : I) :
    ((smallEtaleStandardHypercover S g hg).f i).left = g i := rfl

/-- The family of a standard étale covering of schemes is a standard étale covering in the small
étale site. -/
theorem isSmallEtaleStandardCovering_smallEtaleStandardHypercover {U : S.Etale}
    [hU : IsAffine U.left] {I : Type v} {V : I → Scheme.{u}} {g : ∀ i, V i ⟶ U.left}
    (hg : IsStandardCovering .etale V g) :
    IsSmallEtaleStandardCovering S (smallEtaleStandardHypercover S g fun i ↦ hg.standard i) :=
  ⟨hU, hg⟩

/-- Each covering sieve of an object with affine total space contains a standard étale covering. -/
theorem exists_isSmallEtaleStandardCovering_sieve₀_le {U : S.Etale}
    (hU : IsAffine U.left) {R : Sieve U} (hR : R ∈ Scheme.smallEtaleTopology S U) :
    ∃ E : PreZeroHypercover.{u} U, IsSmallEtaleStandardCovering S E ∧ E.sieve₀ ≤ R := by
  classical
  have := hU
  have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨𝒰, h𝒰, hp, hle⟩ := (Scheme.mem_smallGrothendieckTopology U R).mp hR
  let : Category.{u} (MorphismProperty.Over (@Etale : MorphismProperty Scheme.{u}) ⊤ S) :=
    inferInstanceAs (Category S.Etale)
  obtain ⟨W, r, hW⟩ := exists_standardCovering_refinement .etale 𝒰.toPreZeroHypercover
    (by simpa [coveringMorphismProperty] using 𝒰.mem₀)
  let E : PreZeroHypercover.{u} U := smallEtaleStandardHypercover S W.f fun j ↦ hW.standard j
  refine ⟨E, isSmallEtaleStandardCovering_smallEtaleStandardHypercover S hW, ?_⟩
  rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, Sieve.generate_le_iff,
    Presieve.ofArrows_le_iff]
  intro i
  let : (𝒰.X (r.s₀ i)).Over S := h𝒰.over (r.s₀ i)
  let : (𝒰.f (r.s₀ i)).IsOver S := h𝒰.isOver_map (r.s₀ i)
  have hfac : r.h₀ i ≫ 𝒰.f (r.s₀ i) = W.f i := r.w₀ i
  let Z : S.Etale := (𝒰.X (r.s₀ i)).asOverProp S (hp (r.s₀ i))
  let c : Z ⟶ U := (𝒰.f (r.s₀ i)).asOverProp S
  have hcR : R.arrows c := hle _ _ ⟨r.s₀ i⟩
  have hw : r.h₀ i ≫ ((Scheme.Etale.forget S).obj Z).hom =
      ((Scheme.Etale.forget S).obj (E.X i)).hom := by
    change r.h₀ i ≫ (𝒰.X (r.s₀ i) ↘ S) = W.f i ≫ U.hom
    rw [← comp_over (𝒰.f (r.s₀ i)) S, ← Category.assoc, hfac]
    rfl
  let g : (Scheme.Etale.forget S).obj (E.X i) ⟶ (Scheme.Etale.forget S).obj Z :=
    CategoryTheory.Over.homMk (r.h₀ i) hw
  let a : E.X i ⟶ Z := (Scheme.Etale.forgetFullyFaithful S).preimage g
  have haleft : a.left = r.h₀ i :=
    congrArg (fun k ↦ k.left) ((Scheme.Etale.forgetFullyFaithful S).map_preimage g)
  have hleft : a.left ≫ 𝒰.f (r.s₀ i) = W.f i :=
    (congrArg (fun k ↦ k ≫ 𝒰.f (r.s₀ i)) haleft).trans hfac
  have heq : a ≫ c = E.f i :=
    (Scheme.Etale.forget S).map_injective (CategoryTheory.Over.OverMorphism.ext hleft)
  exact heq ▸ R.downward_closed hcR a

/-! ### Finite wide pullbacks -/

/-- The small étale site has finite wide pullbacks. -/
instance hasFiniteWidePullbacks_etale : HasFiniteWidePullbacks S.Etale :=
  hasFiniteWidePullbacks_of_hasFiniteLimits _

/-- The category of schemes over `S` has finite wide pullbacks. -/
instance hasFiniteWidePullbacks_over : HasFiniteWidePullbacks (Over S) :=
  hasFiniteWidePullbacks_of_hasFiniteLimits _

end AlgebraicGeometry
