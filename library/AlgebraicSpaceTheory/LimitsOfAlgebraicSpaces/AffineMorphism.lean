/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineStageSiteSmall
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap

/-!
# Affineness of a morphism descends to a stage of a limit of bases

Let `B = lim B_i` be a directed inverse limit of algebraic spaces over `S` with affine
transition morphisms, let `f₀ : X₀ ⟶ Y₀` be a morphism of quasi-compact quasi-separated
algebraic spaces over one stage `B₀`, and let `f_i : X_i ⟶ Y_i` and `f : X ⟶ Y` be the base
changes of `f₀` to `B_i` and to `B`, as in `AlgebraicGeometry.Space.MorphismDescentSituation`.
This file proves that if `f` is affine and the inverse system of bases is small for the site,
then `f_i` is affine for some `i ≥ 0`.

## Main definitions

* `AlgebraicGeometry.Space.MorphismDescentSituation.stagesBaseChangeDescentSituation` is the
  inverse system `B_i ×_{B₀} T` of base changes of a fixed quasi-compact quasi-separated
  algebraic space `T` over `B₀`, as a descent situation.

## References

* [Stacks Project, Tag 084Y](https://stacks.math.columbia.edu/tag/084Y)
* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### A morphism between affine algebraic spaces -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks of presheaves on the big fppf site is slow
/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance hasPullbacks_presheaf_AffineMorphism :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high) hasPullback_presheaf_AffineMorphism
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

namespace MorphismDescentSituation

variable {hZ : B.Contains (⊤_ Scheme.{u})} {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS hZ I)

/-! ### The stages of a base change of a fixed space over the distinguished stage -/

section BaseChangeSituation

variable {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (t : T ⟶ D.base.obj (op D.initial))

/-- The inverse system `B_i ×_{B₀} T` of base changes of a fixed space `T` over the
distinguished stage, indexed by the stages at or beyond that one. -/
noncomputable def stagesBaseChangeSystem : (D.Stages)ᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  baseChangeOverSystem B S hS (stagesBase D) (stagesBaseToInitial D) t

/-- The cone over the system `B_i ×_{B₀} T` with vertex the base change `B ×_{B₀} T` of `T` to
the limit. -/
noncomputable def stagesBaseChangeCone : Cone (stagesBaseChangeSystem D t) :=
  baseChangeOverCone B S hS (stagesBase D) (stagesBaseToInitial D) t
    (stagesBaseCone D) (limit.π D.base (op D.initial)) (stagesBaseCone_π_comp D)

/-- **The base changes `B_i ×_{B₀} T`, as a descent situation.** For a quasi-compact
quasi-separated algebraic space `T` over the distinguished stage, the base changes of `T` to
the stages at or beyond that one form a directed inverse system of quasi-compact
quasi-separated algebraic spaces with affine transition morphisms, whose limit is the base
change `B ×_{B₀} T` of `T` to the limit. -/
noncomputable def stagesBaseChangeDescentSituation
    (hT : IsAlgebraicSpace B S hS T) (hTqc : IsQuasiCompactSpace B S hS T)
    (hTqs : IsAbsolutelyQuasiSeparated B S hS hZ T) :
    DescentSituation B S hS hZ D.Stages where
  system := stagesBaseChangeSystem D t
  algebraicSpace j := isAlgebraicSpace_pullback B S hS _ _
    (D.base_isAlgebraicSpace j.1) hT (D.base_isAlgebraicSpace D.initial)
  transition_affine {j k} φ := isAffineHom_of_isPullback
    (isPullback_baseChangeOverMap B S hS ((stagesBaseToInitial D).app j)
      ((stagesBaseToInitial D).app k) ((stagesBase D).map φ) (by simp) t).flip
    (D.transition_affine _)
  quasiCompact j := isQuasiCompactSpace_pullback B S hS hZ _ t
    (D.base_isAlgebraicSpace j.1) (D.base_isAlgebraicSpace D.initial)
    (D.isQuasiCompactSpace_base j) hTqc D.base₀_quasiSeparated
  quasiSeparated j := isAbsolutelyQuasiSeparated_pullback B S hS hZ _ t
    (D.base_isAlgebraicSpace j.1) hT (D.base_isAlgebraicSpace D.initial)
    (D.isAbsolutelyQuasiSeparated_base j) hTqs
  limitCone := stagesBaseChangeCone D t
  isLimit := isLimit_baseChangeOverCone B S hS (stagesBase D) (stagesBaseToInitial D) t
    (stagesBaseCone D) (limit.π D.base (op D.initial)) (stagesBaseCone_π_comp D)
    (isLimitStagesBaseCone D)
  limitAlgebraicSpace := isAlgebraicSpace_pullback B S hS _ _
    D.limit_isAlgebraicSpace hT (D.base_isAlgebraicSpace D.initial)
  base := ⟨D.initial, le_refl _⟩

@[simp]
theorem stagesBaseChangeDescentSituation_system_obj
    (hT : IsAlgebraicSpace B S hS T) (hTqc : IsQuasiCompactSpace B S hS T)
    (hTqs : IsAbsolutelyQuasiSeparated B S hS hZ T) (j : D.Stages) :
    (D.stagesBaseChangeDescentSituation t hT hTqc hTqs).system.obj (op j) =
      pullback (D.baseAtToInitial j.1 j.2) t := rfl

@[simp]
theorem stagesBaseChangeDescentSituation_limitCone_pt
    (hT : IsAlgebraicSpace B S hS T) (hTqc : IsQuasiCompactSpace B S hS T)
    (hTqs : IsAbsolutelyQuasiSeparated B S hS hZ T) :
    (D.stagesBaseChangeDescentSituation t hT hTqc hTqs).limitCone.pt =
      pullback (limit.π D.base (op D.initial)) t := rfl

end BaseChangeSituation

end MorphismDescentSituation

end AlgebraicGeometry.Space

end
