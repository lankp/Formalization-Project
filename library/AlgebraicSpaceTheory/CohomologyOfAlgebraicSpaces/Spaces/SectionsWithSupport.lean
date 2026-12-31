/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionsWithSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Sections of an abelian sheaf with support

## Main definitions

* `SectionSupportedOn`: a section of an abelian sheaf over an étale chart has support in a set of
  points.
* `smallEtaleAbelianPushforward`: the direct image of abelian sheaves along a representable
  morphism.

## Main results

* `eq_zero_of_supportOfSection_eq_empty`: a section with empty support is zero.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04KA, 04KB, 0A4L
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

section Subsheaf

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Sections with support in a subset of the points -/

/-- A section over an étale chart of an abelian sheaf on the small étale site of `X` is supported on
a set `T` of points of `X` if its support maps into `T`. -/
def SectionSupportedOn (T : Set (points B S hS X))
    (F : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v})
    (U : SmallEtale B S hS X) (σ : F.obj.obj (op U)) : Prop :=
  supportOfSection B S hS X F U σ ⊆ pointsMap B S hS _ U.obj.hom ⁻¹' T

variable {B S hS X} {T : Set (points B S hS X)}
    {F G : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{v}}

/-- A section with empty support is zero. -/
theorem eq_zero_of_supportOfSection_eq_empty (U : SmallEtale B S hS X)
    (σ : F.obj.obj (op U)) (hσ : supportOfSection B S hS X F U σ = ∅) : σ = 0 := by
  have htop : ∀ y : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X).obj U)),
      y ∈ (largestOpenZeroLocus B S hS X F U σ).1 := by
    intro y
    by_contra hy
    exact (Set.eq_empty_iff_forall_notMem.1 hσ y) hy
  have h := (largestOpenZeroLocus_restrict_iff B S hS X F U σ U (𝟙 U)).2 fun y ↦ htop _
  rw [op_id, F.obj.map_id] at h
  exact h

end Subsheaf

/-! ### The direct image of abelian sheaves -/

section Pushforward

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- The direct image of abelian sheaves along a representable morphism of algebraic spaces. -/
abbrev smallEtaleAbelianPushforward (i : Z ⟶ X)
    (hr : yoneda.relativelyRepresentable i.hom) :
    Sheaf (SmallEtale.topology B S hS Z.1) AddCommGrpCat.{v} ⥤
      Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{v} :=
  letI := (smallBaseChange_isMorphismOfSites B S hS i hr).toIsContinuous
  (smallBaseChange B S hS i hr).sheafPushforwardContinuous AddCommGrpCat.{v}
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1)

/-- The direct image of abelian sheaves is an additive functor. -/
instance smallEtaleAbelianPushforward_additive (i : Z ⟶ X)
    (hr : yoneda.relativelyRepresentable i.hom) :
    (smallEtaleAbelianPushforward.{v} B S hS i hr).Additive where
  map_add := by
    refine Sheaf.hom_ext ?_
    ext U x
    rfl

end Pushforward

end AlgebraicGeometry.Space

end
