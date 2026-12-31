/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineStage.ExistsAffineStage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineLineFinitePresentation
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors

/-!
# Base change of a system of bases along a morphism to a stage

Let `B = lim B_i` be a directed limit of algebraic spaces over `S` with affine transition morphisms,
and let `T ⟶ B₀` be a morphism to a stage. The base changes `B_i ×_{B₀} T` form a system with limit
`B ×_{B₀} T`. If `T` is quasi-compact and quasi-separated, then so are its members.

## Main definitions

* `AlgebraicGeometry.Space.MorphismDescentSituation.stagesBaseChangeDescentSituation`: for a
  quasi-compact and quasi-separated algebraic space `T` over the chosen stage, the base changes
  `B_i ×_{B₀} T` form a directed system of quasi-compact and quasi-separated algebraic spaces with
  affine transition morphisms and limit `B ×_{B₀} T`.

## References

* [Stacks Project, Tag 084Y](https://stacks.math.columbia.edu/tag/084Y)
* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace MorphismDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I)

/-! ### The stages of a base change of a fixed space over the distinguished stage -/

section BaseChangeSituation

variable {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (t : T ⟶ D.base.obj (op D.initial))

/-- The inverse system `B_i ×_{B₀} T` of the base changes of a space `T` over the chosen stage to
the stages beyond it. -/
noncomputable def stagesBaseChangeSystem : (D.Stages)ᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  baseChangeOverSystem B S hS (stagesBase D) (stagesBaseToInitial D) t

/-- The cone over the system `B_i ×_{B₀} T` with vertex the base change `B ×_{B₀} T` of `T` to the
limit. -/
noncomputable def stagesBaseChangeCone : Cone (stagesBaseChangeSystem D t) :=
  baseChangeOverCone B S hS (stagesBase D) (stagesBaseToInitial D) t
    (stagesBaseCone D) (limit.π D.base (op D.initial)) (stagesBaseCone_π_comp D)

/-- For a quasi-compact and quasi-separated algebraic space `T` over the chosen stage, the base
changes `B_i ×_{B₀} T` form a directed system of quasi-compact and quasi-separated algebraic spaces
with affine transition morphisms and limit `B ×_{B₀} T`. -/
noncomputable def stagesBaseChangeDescentSituation
    (hT : IsAlgebraicSpace B S hS T) (hTqc : IsQuasiCompactSpace B S hS T)
    (hTqs : IsAbsolutelyQuasiSeparated B S hS T) :
    DescentSituation B S hS D.Stages where
  system := stagesBaseChangeSystem D t
  algebraicSpace j := isAlgebraicSpace_pullback B S hS _ _
    (D.base_isAlgebraicSpace j.1) hT (D.base_isAlgebraicSpace D.initial)
  transition_affine {j k} φ := isAffineHom_of_isPullback
    (isPullback_baseChangeOverMap B S hS ((stagesBaseToInitial D).app j)
      ((stagesBaseToInitial D).app k) ((stagesBase D).map φ) (by simp) t).flip
    (D.transition_affine _)
  quasiCompact j := isQuasiCompactSpace_pullback B S hS _ t
    (D.base_isAlgebraicSpace j.1) (D.base_isAlgebraicSpace D.initial)
    (D.isQuasiCompactSpace_base j) hTqc D.base₀_quasiSeparated
  quasiSeparated j := isAbsolutelyQuasiSeparated_pullback B S hS _ t
    (D.base_isAlgebraicSpace j.1) hT (D.base_isAlgebraicSpace D.initial)
    (D.isAbsolutelyQuasiSeparated_base j) hTqs
  limitCone := stagesBaseChangeCone D t
  isLimit := isLimitBaseChangeOverCone B S hS (stagesBase D) (stagesBaseToInitial D) t
    (stagesBaseCone D) (limit.π D.base (op D.initial)) (stagesBaseCone_π_comp D)
    (isLimitStagesBaseCone D)
  limitAlgebraicSpace := isAlgebraicSpace_pullback B S hS _ _
    D.limit_isAlgebraicSpace hT (D.base_isAlgebraicSpace D.initial)
  base := ⟨D.initial, le_refl _⟩

/-- The stage `j` of `stagesBaseChangeDescentSituation` is `B_j ×_{B₀} T`. -/
@[simp]
theorem stagesBaseChangeDescentSituation_system_obj
    (hT : IsAlgebraicSpace B S hS T) (hTqc : IsQuasiCompactSpace B S hS T)
    (hTqs : IsAbsolutelyQuasiSeparated B S hS T) (j : D.Stages) :
    (D.stagesBaseChangeDescentSituation t hT hTqc hTqs).system.obj (op j) =
      pullback (D.baseAtToInitial j.1 j.2) t := rfl

/-- The limit of `stagesBaseChangeDescentSituation` is `B ×_{B₀} T`. -/
@[simp]
theorem stagesBaseChangeDescentSituation_limitCone_pt
    (hT : IsAlgebraicSpace B S hS T) (hTqc : IsQuasiCompactSpace B S hS T)
    (hTqs : IsAbsolutelyQuasiSeparated B S hS T) :
    (D.stagesBaseChangeDescentSituation t hT hTqc hTqs).limitCone.pt =
      pullback (limit.π D.base (op D.initial)) t := rfl

end BaseChangeSituation

end MorphismDescentSituation

end AlgebraicGeometry.Space

end
