/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LimitSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse

/-!
# Limits of algebraic spaces with affine transition morphisms

## Main definitions

* `AlgebraicGeometry.Space.LimitSituation`: a presheaf `X` as the limit of a directed inverse
  system of quasi-compact and quasi-separated algebraic spaces with affine transition morphisms,
  with a chosen index.

## Main results

* `AlgebraicGeometry.Space.LimitSituation.isAffineHom_π_of_isSiteSmall`: the projections from the
  limit are affine.

## References

* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A presheaf `X` as the limit of a directed inverse system of quasi-compact and quasi-separated
algebraic spaces over `S` with affine transition morphisms, with a chosen index. -/
@[stacks 084R]
structure LimitSituation (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  /-- The index set. -/
  I : Type u
  /-- Its order. -/
  [preorder : Preorder I]
  /-- It is directed. -/
  [isDirected : IsDirected I (· ≤ ·)]
  /-- The inverse system. -/
  system : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- Every stage is an algebraic space over `S`. -/
  isAlgebraicSpace (i : I) : IsAlgebraicSpace B S hS (system.obj (op i))
  /-- Every transition morphism of the inverse system is affine. -/
  transition_affine {i j : Iᵒᵖ} (f : i ⟶ j) : IsAffineHom B S hS (system.map f)
  /-- Every stage is quasi-compact. -/
  quasiCompact (i : I) : IsQuasiCompactSpace B S hS (system.obj (op i))
  /-- Every stage is quasi-separated. -/
  quasiSeparated (i : I) : IsAbsolutelyQuasiSeparated B S hS (system.obj (op i))
  /-- The projections from `X` to the stages. -/
  π : (Functor.const Iᵒᵖ).obj X ⟶ system
  /-- They exhibit `X` as the limit of the system. -/
  isLimit : IsLimit (Cone.mk X π)
  /-- The chosen index. -/
  base : I

/-- An isomorphism is affine. -/
theorem isAffineHom_of_isIso (f : X ⟶ Y) [IsIso f] : IsAffineHom B S hS f := fun Z g ↦
  ⟨Z, g ≫ inv f, 𝟙 _, by
    simpa using IsPullback.of_vert_isIso (fst := g ≫ inv f) (snd := (𝟙 _ : _ ⟶ _)) ⟨by simp⟩⟩

namespace LimitSituation

variable (A : LimitSituation B S hS X)

attribute [instance] preorder isDirected

/-- The index set is not empty. -/
instance : Nonempty A.I := ⟨A.base⟩

/-- The cone with vertex `X`. -/
@[simps pt π]
def cone : Cone A.system := Cone.mk X A.π

/-- The cone with vertex `X` is a limit. -/
def isLimitCone : IsLimit A.cone := A.isLimit

/-- The inverse system has a limit. -/
theorem hasLimit : HasLimit A.system := ⟨⟨A.cone, A.isLimitCone⟩⟩

/-- There are finitely many morphisms between two indices. -/
theorem mk_hom_lt_aleph0 (i j : A.Iᵒᵖ) : #(i ⟶ j) < ℵ₀ :=
  have : Finite (i ⟶ j) := Finite.of_subsingleton
  lt_aleph0_of_finite _

/-- The opposite of the index set has the cardinality of the index set. -/
theorem mk_op : #A.Iᵒᵖ = #A.I := mk_congr (Opposite.equivToOpposite (α := A.I)).symm

/-- The projections from the limit to the stages are affine, if the system is small for the site. -/
theorem isAffineHom_π_of_isSiteSmall (hb : IsSiteSmall B S hS A.system) (i : A.Iᵒᵖ) :
    IsAffineHom B S hS (A.π.app i) := by
  have := A.hasLimit
  have hlim := isAffineHom_limitπ_of_isSiteSmall B S hS A.system hb
    (fun {_ _} f ↦ A.transition_affine f) i
  have he : (A.isLimitCone.conePointUniqueUpToIso (limit.isLimit A.system)).hom ≫
      limit.π A.system i = A.π.app i :=
    A.isLimitCone.conePointUniqueUpToIso_hom_comp (limit.isLimit A.system) i
  have hiso : IsAffineHom B S hS
      (A.isLimitCone.conePointUniqueUpToIso (limit.isLimit A.system)).hom :=
    isAffineHom_of_isIso _
  rw [← he]
  exact isAffineHom_comp B S hS _ _ hiso hlim

end LimitSituation

end Space

end AlgebraicGeometry
