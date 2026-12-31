/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartLimitContainment.lean,
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartLimitsSiteConvention.lean and
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SeparatedDescentChartLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files joined and revised.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedRelationSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.StagesReindex
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Inverse systems whose base changes have their limits in the site

Let `D` be an inverse system of presheaves on the big fppf site of `S`.  The condition
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits` says that for every stage `i` and every
affine object `U` over `D i`, the limit of the schemes that represent the fibre products
`D j ×_{D i} U` lies in the site.  It is stated here for the fibre products themselves, passes to
base changes of `D` and to the stages above one, and holds for a system of schemes whose limit
lies in the site.

## Main results

* `AlgebraicGeometry.Space.siteContainsBaseChangeLimits_iff_forall_isPullback`
* `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits.of_equifibered`
* `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits.comp_overForget`
* `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits.of_isLimit_toScheme`

## References

* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {I : Type u} [Category.{u} I]

/-- Let `F` be a functor that preserves fibre products and `c` a cone over a cofiltered diagram `T`
whose image under `F` is a limit.  For `p : U ⟶ T i` the image under `F` of `c ×_{T i} U` is the
limit of the images of the fibre products `V j = T j ×_{T i} U`. -/
private theorem exists_isLimit_mapCone_pullback {C D : Type*} [Category* C] [Category* D]
    [HasPullbacks C] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] [IsCofiltered I]
    {T : I ⥤ C} {c : Cone T} (hc : IsLimit (F.mapCone c)) {i : I} {U : C} (p : U ⟶ T.obj i)
    {V : Over i ⥤ C} (π : V ⟶ Over.forget i ⋙ T) (b : V ⟶ (Functor.const (Over i)).obj U)
    (h : ∀ j, IsPullback (π.app j) (b.app j) (T.map j.hom) p) :
    ∃ K : Cone V, K.pt = pullback (c.π.app i) p ∧ Nonempty (IsLimit (F.mapCone K)) := by
  let ℓ (j : Over i) : pullback (c.π.app i) p ⟶ V.obj j :=
    (h j).lift (pullback.fst _ _ ≫ c.π.app j.left) (pullback.snd _ _)
      (by rw [Category.assoc, c.w j.hom, pullback.condition])
  have h₁ (j : Over i) : ℓ j ≫ π.app j = pullback.fst _ _ ≫ c.π.app j.left := (h j).lift_fst _ _ _
  have h₂ (j : Over i) : ℓ j ≫ b.app j = pullback.snd _ _ := (h j).lift_snd _ _ _
  let K : Cone V :=
    { pt := pullback (c.π.app i) p
      π := { app := ℓ
             naturality := fun j k g ↦ (h k).hom_ext
               (by have := π.naturality g; dsimp at this; simp [h₁, this, reassoc_of% h₁])
               (by have := b.naturality g; dsimp at this; simp [h₂, this]) } }
  have : IsConnected (Over i) := IsCofiltered.isConnected _
  refine ⟨K, rfl, ⟨isLimitOfIsPullbackOfIsConnected (Functor.whiskerRight π F) (F.mapCone K)
    ((F.mapCone c).whisker (Over.forget i))
    { hom := F.map (pullback.fst _ _)
      w := fun j ↦ by simpa [K] using congrArg F.map (h₁ j).symm } (fun j ↦ ?_)
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) (F.mapCone c)).symm hc)⟩⟩
  have s : IsPullback (ℓ j ≫ b.app j) (pullback.fst (c.π.app i) p) p
      (c.π.app j.left ≫ T.map j.hom) := by
    rw [h₂, c.w j.hom]
    exact (IsPullback.of_hasPullback (c.π.app i) p).flip
  exact (IsPullback.of_right s (h₁ j) (h j).flip).map F

/-- The base changes of `D` along affine objects have their limits in the site if and only if, for
every stage `i`, every affine object `U` over `D i` and every diagram `V` of affine objects that
are the fibre products `D j ×_{D i} U`, the limit of the schemes of `V` lies in the site. -/
theorem siteContainsBaseChangeLimits_iff_forall_isPullback
    {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} : SiteContainsBaseChangeLimits B S hS D ↔
      ∀ (i : I) (U : BigAffineFppf B S hS) (f : yoneda.obj U.obj ⟶ D.obj i)
        (V : Over i ⥤ BigFppfOver B S hS) (π : V ⋙ yoneda ⟶ Over.forget i ⋙ D)
        (b : V ⋙ yoneda ⟶ (Functor.const (Over i)).obj (yoneda.obj U.obj)),
        (∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j))) →
        (∀ j, IsPullback (π.app j) (b.app j) (D.map j.hom) f) → BigFppfOver.LimitInSite V := by
  refine ⟨fun h i U f V π b hV hpb ↦ ?_, fun h i U f W e ↦ ?_⟩
  · refine h i U f (ObjectProperty.lift _ V hV)
      (NatIso.ofComponents (fun j ↦ (hpb j).isoPullback) fun {j k} g ↦ ?_)
    have h₁ := π.naturality g
    have h₂ := b.naturality g
    dsimp at h₁ h₂ ⊢
    ext1 <;> simp [Over.pullback, h₁, h₂]
  · let P := Over.post (X := i) D ⋙ Over.pullback f
    let fst : P ⋙ Over.forget _ ⟶ Over.forget i ⋙ D :=
      { app := fun j ↦ pullback.fst (D.map j.hom) f
        naturality := fun {j k} g ↦ by simp [P, Over.pullback, Over.post] }
    let snd : P ⋙ Over.forget _ ⟶ (Functor.const (Over i)).obj (yoneda.obj U.obj) :=
      { app := fun j ↦ pullback.snd (D.map j.hom) f
        naturality := fun {j k} g ↦ by simp [P, Over.pullback] }
    exact h i U f (W ⋙ BigAffineFppf.inclusion B S hS) (e.hom ≫ fst) (e.hom ≫ snd)
      (fun j ↦ (W.obj j).property) fun j ↦ (IsPullback.of_hasPullback (D.map j.hom) f).of_iso
        (e.app j).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [fst]) (by simp [snd])
          (by simp) (by simp)

namespace SiteContainsBaseChangeLimits

/-- The condition passes to `D'` along a natural transformation `D' ⟶ D` with cartesian squares,
in particular to the base changes of `D`. -/
theorem of_equifibered {D D' : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hD : SiteContainsBaseChangeLimits B S hS D) {φ : D' ⟶ D} (hφ : NatTrans.Equifibered φ) :
    SiteContainsBaseChangeLimits B S hS D' :=
  siteContainsBaseChangeLimits_iff_forall_isPullback.2 fun i U f V π b hV hpb ↦
    siteContainsBaseChangeLimits_iff_forall_isPullback.1 hD i U (f ≫ φ.app i) V
      (π ≫ Functor.whiskerLeft (Over.forget i) φ) b hV fun j ↦
        (hpb j).paste_horiz (hφ j.hom).flip

/-- The condition passes to the inverse system of the stages above a stage `i`. -/
theorem comp_overForget {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hD : SiteContainsBaseChangeLimits B S hS D) (i : I) :
    SiteContainsBaseChangeLimits B S hS (Over.forget i ⋙ D) := by
  refine siteContainsBaseChangeLimits_iff_forall_isPullback.2 fun j U f V π b hV hpb K hK ↦ ?_
  let ε := (Over.iteratedSliceEquiv j).symm
  let π' : (ε.functor ⋙ V) ⋙ yoneda ⟶ Over.forget j.left ⋙ D :=
    { app := fun k ↦ π.app (ε.functor.obj k)
      naturality := fun {k l} t ↦ π.naturality (ε.functor.map t) }
  exact siteContainsBaseChangeLimits_iff_forall_isPullback.1 hD j.left U f (ε.functor ⋙ V) π'
    (Functor.whiskerLeft ε.functor b) (fun k ↦ hV _) (fun k ↦ hpb (ε.functor.obj k))
      (K.whisker ε.functor) (hK.whiskerEquivalence ε)

/-- If the limit of the schemes of a cofiltered diagram `T` of objects of the site lies in the site,
the inverse system of the presheaves represented by `T` satisfies the condition: the limit of the
fibre products `T j ×_{T i} U` is the fibre product of `U` with the limit. -/
theorem of_isLimit_toScheme [IsCofiltered I] (T : I ⥤ BigFppfOver B S hS) {c : Cone T}
    (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c)) :
    SiteContainsBaseChangeLimits B S hS (T ⋙ yoneda) := by
  refine siteContainsBaseChangeLimits_iff_forall_isPullback.2 fun i U f V π b hV hpb K hK ↦ ?_
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  let π' : V ⟶ Over.forget i ⋙ T :=
    { app := fun j ↦ yoneda.preimage (Y := T.obj j.left) (π.app j)
      naturality := fun {j k} t ↦ yoneda.map_injective (by simpa using π.naturality t) }
  let b' : V ⟶ (Functor.const (Over i)).obj U.obj :=
    { app := fun j ↦ yoneda.preimage (b.app j)
      naturality := fun {j k} t ↦ yoneda.map_injective (by simpa using b.naturality t) }
  obtain ⟨K', hK', ⟨hc'⟩⟩ := exists_isLimit_mapCone_pullback (BigFppfOver.toScheme B S hS) hc
    (yoneda.preimage f) π' b' fun j ↦
      IsPullback.of_map yoneda (yoneda.map_injective (by simpa [π', b'] using (hpb j).w))
        (by simpa [π', b'] using hpb j)
  change K.pt.size < B.cutoff
  rw [Scheme.size_congr (hK.conePointUniqueUpToIso hc')]
  exact K'.pt.left.property

end SiteContainsBaseChangeLimits

end AlgebraicGeometry.Space
