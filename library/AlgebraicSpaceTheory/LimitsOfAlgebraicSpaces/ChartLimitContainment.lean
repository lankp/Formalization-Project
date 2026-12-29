/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartLimitContainment.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemMorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRepresentable

/-!
# Limits of affine charts of an inverse system that stay in the site

Let `D` be an inverse system of presheaves on the big fppf site of `S`. A *cartesian system of
affine charts* of `D` at a stage `i₀` over a scheme-valued point `f₀ : h_{U₀} ⟶ D i₀` is a
diagram `V` of affine objects of the site, indexed by the stages above `i₀`, together with
natural maps `h_{V_j} ⟶ D j` and `h_{V_j} ⟶ h_{U₀}` exhibiting each `h_{V_j}` as the fibre
product `D j ×_{D i₀} h_{U₀}`. The cofiltered limit of the underlying affine schemes always
exists in the category of all schemes; the system *has contained chart limits* when that limit
is contained in the site, for every such chart system.

Under this condition the limit of the charts is a limit in the site, preserved by the underlying
scheme functor, and it represents the base change of the limit projection ([Stacks, Tag 07SF]).
The condition holds when the index category has fewer objects than the cofinality of the site's
cutoff, and it holds for inverse systems of objects of the site whose limit is itself in the
site, whatever the size of the index category.

## Main definitions

* `AlgebraicGeometry.Space.HasContainedChartLimits`: the condition.

## Main results

* `AlgebraicGeometry.Space.HasContainedChartLimits.of_cartesian`: the condition passes along a
  cartesian natural transformation, in particular to base changes and along isomorphisms.

## Implementation notes

The chart system is part of the quantified data, together with its two natural maps, rather than
being the one chosen by `AlgebraicGeometry.Space.affineChartSystem`: then the condition is stable
under the operations above by pasting of cartesian squares, with no identification of chosen
fibre products.

## References

* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Condition

variable {I : Type u} [Category.{u} I]

/-- **The limits of the affine charts of an inverse system stay in the site.** For every stage
`i₀`, every scheme-valued point `f₀ : h_{U₀} ⟶ D i₀` and every diagram `V` of affine objects of
the site indexed by the stages above `i₀` with natural maps `π : h_{V_j} ⟶ D j` and
`b : h_{V_j} ⟶ h_{U₀}` making each `h_{V_j}` the fibre product `D j ×_{D i₀} h_{U₀}`, the diagram
of underlying schemes has a limit whose vertex is contained in the site. -/
def HasContainedChartLimits (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (i₀ : I) (U₀ : BigFppfOver B S hS) (f₀ : yoneda.obj U₀ ⟶ D.obj i₀)
    (V : Over i₀ ⥤ BigFppfOver B S hS) (π : V ⋙ yoneda ⟶ Over.forget i₀ ⋙ D)
    (b : V ⋙ yoneda ⟶ (Functor.const (Over i₀)).obj (yoneda.obj U₀)),
    (∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j))) →
    (∀ j : Over i₀, IsPullback (π.app j) (b.app j) (D.map j.hom) f₀) →
    ∃ c : Cone (V ⋙ BigFppfOver.toScheme B S hS), Nonempty (IsLimit c) ∧ B.Contains c.pt

variable {B S hS}

namespace HasContainedChartLimits

/-- **Contained chart limits pass along a cartesian natural transformation.** If `φ : D' ⟶ D`
has cartesian naturality squares and `D` has contained chart limits, then so does `D'`. -/
theorem of_cartesian {D D' : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (φ : D' ⟶ D)
    (hφ : ∀ {i j : I} (g : i ⟶ j), IsPullback (D'.map g) (φ.app i) (φ.app j) (D.map g))
    (hD : HasContainedChartLimits B S hS D) : HasContainedChartLimits B S hS D' := by
  intro i₀ U₀ f₀ V π b hV hpb
  exact hD i₀ U₀ (f₀ ≫ φ.app i₀) V (π ≫ Functor.whiskerLeft (Over.forget i₀) φ) b hV
    fun j => (hpb j).paste_horiz (hφ j.hom).flip

/-- Contained chart limits are invariant under isomorphism of inverse systems. -/
theorem of_iso {D D' : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : D' ≅ D)
    (hD : HasContainedChartLimits B S hS D) : HasContainedChartLimits B S hS D' :=
  of_cartesian e.hom (fun g => IsPullback.of_vert_isIso ⟨e.hom.naturality g⟩) hD

end HasContainedChartLimits

end Condition

/-! ### Systems of objects of the site with a limit in the site -/

section Representable

variable {B S hS} {I : Type u} [Category.{u} I] [IsCofiltered I]

/-- **An inverse system of objects of the site whose limit is in the site has contained chart
limits.** If `c` is a cone over a cofiltered diagram `T : I ⥤ Sch/S` whose image in schemes is
a limit, then `T ⋙ yoneda` has contained chart limits, whatever the size of `I`: the limit of a
cartesian chart system `V_j = U₀ ×_{T i₀} T_j` over `p : U₀ ⟶ T i₀` is the fibre product
`U₀ ×_{T i₀} c.pt`, an object of the site. -/
theorem HasContainedChartLimits.of_isLimit_toScheme (T : I ⥤ BigFppfOver B S hS) {c : Cone T}
    (hcS : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) :
    HasContainedChartLimits B S hS (T ⋙ yoneda) := by
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  intro i₀ U₀ f₀ V π b hV hpb
  let p : U₀ ⟶ T.obj i₀ := yoneda.preimage f₀
  let pj : ∀ j : Over i₀, V.obj j ⟶ T.obj j.left :=
    fun j => yoneda.preimage (X := V.obj j) (Y := T.obj j.left) (π.app j)
  let qj : ∀ j : Over i₀, V.obj j ⟶ U₀ :=
    fun j => yoneda.preimage (X := V.obj j) (Y := U₀) (b.app j)
  have hpnat : ∀ {j k : Over i₀} (g : j ⟶ k), V.map g ≫ pj k = pj j ≫ T.map g.left :=
    fun {j k} g => yoneda.map_injective (by simpa [pj] using π.naturality g)
  have hqnat : ∀ {j k : Over i₀} (g : j ⟶ k), V.map g ≫ qj k = qj j :=
    fun {j k} g => yoneda.map_injective (by simpa [qj] using b.naturality g)
  have hsite : ∀ j : Over i₀, IsPullback (pj j) (qj j) (T.map j.hom) p := fun j =>
    IsPullback.of_map yoneda (yoneda.map_injective (by simpa [pj, qj, p] using (hpb j).w))
      (by simpa [pj, qj, p] using hpb j)
  let ℓ : ∀ j : Over i₀, pullback (c.π.app i₀) p ⟶ V.obj j := fun j =>
    (hsite j).lift (pullback.fst _ _ ≫ c.π.app j.left) (pullback.snd _ _)
      (by rw [Category.assoc, c.w j.hom, pullback.condition])
  have hℓ₁ : ∀ j, ℓ j ≫ pj j = pullback.fst _ _ ≫ c.π.app j.left := fun j =>
    (hsite j).lift_fst _ _ _
  have hℓ₂ : ∀ j, ℓ j ≫ qj j = pullback.snd _ _ := fun j => (hsite j).lift_snd _ _ _
  have hℓnat : ∀ {j k : Over i₀} (g : j ⟶ k), ℓ j ≫ V.map g = ℓ k := fun {j k} g =>
    (hsite k).hom_ext
      (by rw [Category.assoc, hpnat, ← Category.assoc, hℓ₁, hℓ₁, Category.assoc, c.w g.left])
      (by rw [Category.assoc, hqnat, hℓ₂, hℓ₂])
  let F := BigFppfOver.toScheme B S hS
  let cF : Cone (V ⋙ F) :=
    { pt := F.obj (pullback (c.π.app i₀) p)
      π := { app := fun j => F.map (ℓ j)
             naturality := fun j k g => by
               dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_obj,
                 Functor.comp_map]
               rw [Category.id_comp, ← F.map_comp, hℓnat] } }
  have hcG : IsLimit ((F.mapCone c).whisker (Over.forget i₀)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) (F.mapCone c)).symm hcS
  have hcF : IsLimit cF := by
    have : IsConnected (Over i₀) := IsCofiltered.isConnected _
    refine isLimitOfIsPullbackOfIsConnected (I := Over i₀) (F := V ⋙ F)
      (G := Over.forget i₀ ⋙ T ⋙ F)
      { app := fun j => F.map (pj j)
        naturality := fun j k g => by
          dsimp only [Functor.comp_obj, Functor.comp_map, Over.forget_map]
          rw [← F.map_comp, ← F.map_comp, hpnat] }
      cF ((F.mapCone c).whisker (Over.forget i₀))
      { hom := F.map (pullback.fst _ _)
        w := fun j => by
          dsimp only [Cone.postcompose_obj_π, NatTrans.comp_app, Cone.whisker_π,
            Functor.whiskerLeft_app, Functor.mapCone_π_app, Over.forget_obj, cF]
          rw [← F.map_comp, ← F.map_comp, hℓ₁] } (fun j => ?_) hcG
    have s : IsPullback (ℓ j ≫ qj j) (pullback.fst (c.π.app i₀) p) p
        (c.π.app j.left ≫ T.map j.hom) := by
      rw [hℓ₂, c.w j.hom]
      exact (IsPullback.of_hasPullback (c.π.app i₀) p).flip
    exact (IsPullback.of_right s (hℓ₁ j) (hsite j).flip).map F
  exact ⟨cF, ⟨hcF⟩, (pullback (c.π.app i₀) p).left.property⟩

end Representable

end AlgebraicGeometry.Space

end
