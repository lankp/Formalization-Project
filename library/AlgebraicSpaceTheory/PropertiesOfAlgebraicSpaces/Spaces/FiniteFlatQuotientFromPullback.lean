/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatQuotientFromPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientRepresents
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.Representability
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.PointsLocallySurjective

/-!
# A finite locally free quotient map represents the fppf quotient sheaf

Let `(U, R, s, t, c)` be a groupoid scheme over `S` and `f : U ⟶ M` a finite locally free surjective
morphism whose kernel pair is `(t, s)`.  Then `M` represents the fppf quotient sheaf `U/R` on every
big fppf site of `S` that contains `U`, `R` and `M`.  The existence of such a morphism is
Stacks 07S6, in `AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts`.

## Main definitions

* `AlgebraicGeometry.finiteFlatQuotientOfIsPullback`: `M` as a finite flat quotient of the groupoid.

## Main results

* `AlgebraicGeometry.quotientSheaf_isRepresented_of_isPullback`: `M` represents `U/R`.

## References

* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 03C5](https://stacks.math.columbia.edu/tag/03C5)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Groupoids DCAG.Morphisms

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The comparison `R ⟶ U ×_M U` of a kernel pair `(t, s)` of `f : U ⟶ M` is an isomorphism. -/
private theorem isIso_pullbackLift_of_isPullback {C : Type*} [Category* C] {R U M : C}
    {t s : R ⟶ U} {f : U ⟶ M} [HasPullback f f] (h : IsPullback t s f f) :
    IsIso (pullback.lift t s h.w) := by
  rw [show pullback.lift t s h.w = h.isoPullback.hom from
    pullback.hom_ext (by simp) (by simp)]
  infer_instance

/-- Let `(U, R, s, t, c)` be a groupoid scheme over `S` and `f : U ⟶ M` a finite locally free
surjective morphism whose kernel pair is `(t, s)`. Then on every big fppf site of `S` the functor of
points of `M` is a sheaf, and `f` induces an isomorphism of the quotient sheaf `U/R` with it. This
is Stacks 03C5 for `f`. -/
theorem quotientSheaf_isRepresented_of_isPullback {S : Scheme.{u}} (G : GroupoidScheme S)
    {M : Over S} (f : G.objects ⟶ M)
    (hflf : IsFiniteLocallyFree f.left) (hsurj : Surjective f.left)
    (hpb : IsPullback G.target G.source f f)
    (B : BigFppfSite.{u}) (hS : B.Contains S) :
    let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
    let J := BigFppfOver.topology B S hS
    let j : PreRelation G.arrows G.objects := prod.lift G.target G.source
    ∃ hM : Presheaf.IsSheaf J (points F M),
      ∃ q : quotientSheaf J F j ⟶ (⟨points F M, hM⟩ : Sheaf J (Type u)),
        IsIso q ∧ toQuotientSheaf J F j ≫ q.hom = F.op.whiskerLeft (yoneda.map f) := by
  let F : BigFppfOver B S hS ⥤ Over S := Over.post B.inclusion
  let J := BigFppfOver.topology B S hS
  let j : PreRelation G.arrows G.objects := prod.lift G.target G.source
  have hpb' : IsPullback (PreRelation.target j) (PreRelation.source j) f f := by
    rwa [show PreRelation.target j = G.target from prod.lift_fst _ _,
      show PreRelation.source j = G.source from prod.lift_snd _ _]
  have hπ := (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f.left).mp hflf
  have : Flat f.left := hπ.2.1
  have : LocallyOfFinitePresentation f.left := hπ.2.2
  have hM : Presheaf.IsSheaf J (points F M) :=
    BigFppfOver.isSheaf_post_inclusion_op_comp_yoneda_obj B S hS M
  have hk := isIso_pullbackLift_of_isPullback hpb'
  have : IsIso (pullback.lift _ _ hpb'.w).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (pullback.lift _ _ hpb'.w)))
  obtain ⟨q, hq, hfac⟩ := quotientSheaf_isRepresentedBy_of_locallySurjective J F j f hpb'.w hM
    (isLocallySurjective_points_map_of_fppf B S hS f)
    (isLocallySurjective_points_map_of_fppf B S hS (pullback.lift _ _ hpb'.w))
  exact ⟨hM, q, hq, hfac⟩

/-- A finite locally free surjective morphism `f : U ⟶ M` whose kernel pair is `(t, s)` makes `M` a
finite flat quotient of the groupoid scheme `(U, R, s, t, c)`. -/
def finiteFlatQuotientOfIsPullback {S : Scheme.{u}} (G : GroupoidScheme S)
    {M : Over S} (f : G.objects ⟶ M)
    (hflf : IsFiniteLocallyFree f.left) (hsurj : Surjective f.left)
    (hpb : IsPullback G.target G.source f f) : FiniteFlatQuotient G where
  space := M
  quotientMap := f
  finiteLocallyFree := hflf
  surjective := hsurj
  kernelPair := hpb
  represents := by
    intro B hS _hU _hR _hM
    obtain ⟨hMs, q, hq, hfac⟩ :=
      quotientSheaf_isRepresented_of_isPullback G f hflf hsurj hpb B hS
    exact exists_iso_sheafifyUlift_quotientPresheaf _ _ _ _ hMs q hq hfac

end AlgebraicGeometry

end
