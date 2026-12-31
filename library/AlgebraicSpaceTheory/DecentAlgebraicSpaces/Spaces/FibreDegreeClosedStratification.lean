/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FibreDegreeClosedStratification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartFibrePropertyDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# The stratification by the degree of the fibers

Let `g : W ⟶ X` be a morphism from a scheme to an algebraic space that is flat, locally of finite
presentation, separated and locally quasi-finite, with universally bounded fibers.  Then `X` has a
finite chain of closed subsets `∅ = Z₀ ⊆ Z₁ ⊆ … ⊆ Z_{n + 1} = X` such that a base change `W ×_X T
⟶ T` is finite locally free of degree `r` if and only if `T ⟶ X` maps into `Z_{r + 1} \ Z_r`.

## Main results

* `AlgebraicGeometry.Space.exists_closedChain_isFiniteLocallyFreeOfRank`: the statement above
  (Stacks 07S8).

## Implementation notes

`Z_m` is the set of points over which the fiber of `g` has degree less than `m`.  Fibers are
compared with those of the base change of `g` to a scheme, where the degree of the fibers defines
the same chain (Stacks 07RY).  The index is shifted by one: the Stacks Project starts with
`Z₋₁ = ∅`.

## References

* [Stacks Project, Tag 07S8](https://stacks.math.columbia.edu/tag/07S8)
* [Stacks Project, Tag 07RY](https://stacks.math.columbia.edu/tag/07RY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Properties of base changes -/

/-- Two base changes of a morphism along the same morphism have the same properties. -/
private theorem property_iff_of_isPullback_isPullback (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] {Z Y T Q Q' : Scheme.{u}} {g : Z ⟶ Y} {c : T ⟶ Y}
    {fst : Q ⟶ Z} {snd : Q ⟶ T} {fst' : Q' ⟶ Z} {snd' : Q' ⟶ T}
    (h : IsPullback fst snd g c) (h' : IsPullback fst' snd' g c) : P snd ↔ P snd' := by
  rw [← h.isoIsPullback_hom_snd _ _ h']
  exact MorphismProperty.cancel_left_of_respectsIso P _ snd'

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W : BigFppfOver B S hS}
  {g : yoneda.obj W ⟶ X} (hg : yoneda.relativelyRepresentable g)

/-- A base change of `W ⟶ X` to a scheme has the same properties as the chosen one. -/
private theorem property_map_iff_snd_of_isPullback (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] {T Q : BigFppfOver B S hS} {ξ : yoneda.obj T ⟶ X}
    {i : yoneda.obj Q ⟶ yoneda.obj W} {q : Q ⟶ T} (hsq : IsPullback i (yoneda.map q) g ξ) :
    P ((BigFppfOver.toScheme B S hS).map q) ↔
      P ((BigFppfOver.toScheme B S hS).map (hg.snd ξ)) := by
  let e := yoneda.preimageIso (hsq.isoIsPullback _ _ (hg.isPullback ξ))
  have he : e.hom ≫ hg.snd ξ = q := yoneda.map_injective (by simp [e])
  rw [← he, Functor.map_comp]
  exact MorphismProperty.cancel_left_of_respectsIso P _ _

/-- Let `P` be stable under base change.  If the base change of `W ⟶ X` to a scheme `A` has `P`,
then so has the base change to a scheme over `A`. -/
private theorem property_map_snd_comp (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {A C : BigFppfOver B S hS} {a : yoneda.obj A ⟶ X}
    (h : P ((BigFppfOver.toScheme B S hS).map (hg.snd a))) (d : C ⟶ A) :
    P ((BigFppfOver.toScheme B S hS).map (hg.snd (yoneda.map d ≫ a))) :=
  (property_representedPullback_assoc B S hS P g hg a d).2
    (MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback (hg.snd a) d).map (BigFppfOver.toScheme B S hS)) h)

/-- The base change of `W ⟶ X` along an étale morphism from a scheme is an étale chart of `W ⟶ X`.
-/
private theorem property_map_snd_of_holdsOnEveryEtaleChart (P : MorphismProperty Scheme.{u})
    {A : BigFppfOver B S hS} {a : yoneda.obj A ⟶ X}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hP : HoldsOnEveryEtaleChart B S hS P g) :
    P ((BigFppfOver.toScheme B S hS).map (hg.snd a)) :=
  have := inverseImage_isStableUnderBaseChange B S hS (P := @Etale.{u}) inferInstance
  hP _ _ (hg.fst a) a (hg.snd a)
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (hg.isPullback a).flip ha) ha
     (hg.isPullback a).w.symm

/-- The base change of a separated morphism to a scheme is a separated morphism of schemes. -/
private theorem isSeparated_map_snd {A : BigFppfOver B S hS} (a : yoneda.obj A ⟶ X)
    (hsep : IsSeparated B S hS g) :
    _root_.AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map (hg.snd a)) := by
  have : ((MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact (isSeparated_yoneda_map_iff B S hS (hg.snd a)).1
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).diagonal) (hg.isPullback a) hsep)

/-- Let `P` be fpqc local on the target.  The fiber of `W ×_X A ⟶ A` over a point of the scheme `A`
has `P` if and only if the base change of `W ⟶ X` to a field-valued point of `A` at this point has
`P`. -/
private theorem property_fiberToSpecResidueField_iff (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtTarget Scheme.fpqcPrecoverage] {A : BigFppfOver B S hS} (a : yoneda.obj A ⟶ X)
    (p : FieldValuedPoint B S hS (yoneda.obj A)) :
    P (((BigFppfOver.toScheme B S hS).map (hg.snd a)).fiberToSpecResidueField
        (schemePoint B S hS A p)) ↔
      P ((BigFppfOver.toScheme B S hS).map (hg.snd (yoneda.map p.value ≫ a))) := by
  let T := BigFppfOver.toScheme B S hS
  have : Subsingleton (T.obj p.siteObject) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier)))
  obtain ⟨ψ, hψ⟩ := exists_residueFieldHom_comp_fromSpecResidueField (T.map p.value)
    (schemePoint B S hS A p) fun y ↦ congrArg (T.map p.value) (Subsingleton.elim y _)
  have h := (IsPullback.of_hasPullback (pullback.snd (T.map (hg.snd a)) _) (Spec.map ψ)).paste_horiz
    (.of_hasPullback (T.map (hg.snd a)) ((T.obj A).fromSpecResidueField (schemePoint B S hS A p)))
  rw [hψ] at h
  exact (property_iff_fpqc_singleton_pullback P _ (Spec.map ψ)
    (fpqc_singleton_of_fieldSpecHom (Spec.map ψ))).trans
      ((property_iff_of_isPullback_isPullback P h
        ((IsPullback.of_hasPullback (hg.snd a) p.value).map T)).trans
          (property_representedPullback_assoc B S hS P g hg a p.value).symm)

/-! ### The points over which the fiber has a given degree -/

/-- The points of `X` over which the fiber of `W ⟶ X` is finite locally free of degree `r`. -/
private def degreeLocus (r : ℕ) : Set (points B S hS X) :=
  {x | ∀ p : FieldValuedPoint B S hS X, p.class = x → IsFiniteLocallyFreeOfRank
    ((BigFppfOver.toScheme B S hS).map (hg.snd (yonedaEquiv.symm p.value))) r}

/-- The fiber over the point of a field-valued point `Spec k ⟶ X` has degree `r` if and only if
`W ×_X Spec k ⟶ Spec k` has. -/
private theorem class_mem_degreeLocus_iff {r : ℕ} (p : FieldValuedPoint B S hS X) :
    p.class ∈ degreeLocus B S hS hg r ↔ IsFiniteLocallyFreeOfRank
      ((BigFppfOver.toScheme B S hS).map (hg.snd (yonedaEquiv.symm p.value))) r :=
  ⟨fun h ↦ h p rfl, fun h q hq ↦ (property_representedFibre_iff_of_class_eq B S hS
    (IsFiniteLocallyFreeOfRank.property.{u} r)
      (isFiniteLocallyFreeOfRank_isLocalAtTarget_fpqc.{u} r) g hg q p hq).2 h⟩

/-- Let `A ⟶ X` be a morphism from a scheme.  The fiber of `W ⟶ X` over the image of a point of `A`
has degree `r` if and only if the fiber of `W ×_X A ⟶ A` over this point has. -/
private theorem pointsMap_mem_degreeLocus_iff {r : ℕ} {A : BigFppfOver B S hS}
    (a : yoneda.obj A ⟶ X) (w : points B S hS (yoneda.obj A)) :
    pointsMap B S hS _ a w ∈ degreeLocus B S hS hg r ↔ IsFiniteLocallyFreeOfRank
      (((BigFppfOver.toScheme B S hS).map (hg.snd a)).fiberToSpecResidueField
        (pointsToScheme B S hS A w)) r := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep w
  have := isFiniteLocallyFreeOfRank_isLocalAtTarget_fpqc.{u} r
  have hv : yonedaEquiv.symm ((FieldValuedPoint.map B S hS (yoneda.obj A) a p).value) =
      yoneda.map p.value ≫ a := yonedaEquiv.injective
    ((Equiv.apply_symm_apply _ _).trans ((yonedaEquiv_comp _ _).trans
      (congrArg (a.app _) (yonedaEquiv_yoneda_map _))).symm)
  exact (class_mem_degreeLocus_iff B S hS hg (FieldValuedPoint.map B S hS _ a p)).trans
    (hv ▸ (property_fiberToSpecResidueField_iff B S hS hg
      (IsFiniteLocallyFreeOfRank.property.{u} r) a p).symm)

/-- The degree of a fiber is unique. -/
private theorem eq_of_mem_degreeLocus {r s : ℕ} {x : points B S hS X}
    (hr : x ∈ degreeLocus B S hS hg r) (hs : x ∈ degreeLocus B S hS hg s) : r = s := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  exact finiteLocallyFree_rank_unique (k := p.carrier) _ r s (hr p rfl) (hs p rfl)

/-- If the fibers of `W ⟶ X` are universally bounded, then their degrees are bounded. -/
private theorem exists_forall_mem_degreeLocus (hb : HasUniversallyBoundedFibers B S hS W g) :
    ∃ n : ℕ, ∀ x, ∃ r ≤ n, x ∈ degreeLocus B S hS hg r := by
  obtain ⟨n, hn⟩ := hb
  refine ⟨n.toNat, fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  obtain ⟨Q, q, i, r, hr, hq, sq⟩ :=
    hn p.carrier p.siteObject (Iso.refl _) (yonedaEquiv.symm p.value)
  exact ⟨r, by lia, (class_mem_degreeLocus_iff B S hS hg p).2 ((property_map_iff_snd_of_isPullback
    B S hS hg (IsFiniteLocallyFreeOfRank.property.{u} r) sq).1 hq)⟩

/-- Let `W ⟶ X` be flat, locally of finite presentation and separated.  A base change `W ×_X T ⟶ T`
is finite locally free of degree `r` if and only if the fibers of `W ⟶ X` over the image of `T`
have degree `r`. -/
private theorem isFiniteLocallyFreeOfRank_iff_range_subset (hX : IsAlgebraicSpace B S hS X)
    (hflat : IsFlat B S hS g) (hlfp : IsLocallyOfFinitePresentation B S hS g)
    (hsep : IsSeparated B S hS g) (r : ℕ) {T P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {t : T ⟶ X}
    (hT : IsAlgebraicSpace B S hS T) {p : P ⟶ yoneda.obj W} {q : P ⟶ T} (sq : IsPullback p q g t) :
    (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
        (BigFppfOver.toScheme B S hS)).presheaf q ↔
      Set.range (pointsMap B S hS T t) ⊆ degreeLocus B S hS hg r := by
  obtain ⟨A, a, has, hae⟩ := hX.exists_atlas
  obtain ⟨C, c, d, hcd, hcs, hce⟩ :=
    exists_surjective_etale_presentation_lift B S hS hT hX t A a has hae
  have hcs := (presheafSurjective_iff_isSurjective_yoneda B S hS T hT C c).1 hcs
  have hq : yoneda.relativelyRepresentable q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hg
  have hP : IsAlgebraicSpace B S hS P := isAlgebraicSpace_of_iso B S hS sq.isoPullback.symm
    (isAlgebraicSpace_pullback B S hS g t (isAlgebraicSpace_yoneda B S hS W) hT hX)
  let φ := (BigFppfOver.toScheme B S hS).map (hg.snd (yoneda.map d ≫ a))
  have : Flat φ := property_map_snd_comp B S hS hg @Flat.{u}
    (property_map_snd_of_holdsOnEveryEtaleChart B S hS hg _ hae hflat) d
  have : LocallyOfFinitePresentation φ :=
    property_map_snd_comp B S hS hg @LocallyOfFinitePresentation.{u}
      (property_map_snd_of_holdsOnEveryEtaleChart B S hS hg _ hae hlfp) d
  have : _root_.AlgebraicGeometry.IsSeparated φ := isSeparated_map_snd B S hS hg _ hsep
  rw [isFiniteLocallyFreeOfRank_presheaf_iff_of_etaleChart_surjectiveOnPoints B S hS r hP hT hq hce
    hcs, ← hcs.range_comp, ← pointsMap_comp, hcd, Set.range_subset_iff]
  have sqC := (hq.isPullback c).paste_horiz sq
  rw [hcd] at sqC
  refine (property_map_iff_snd_of_isPullback B S hS hg (IsFiniteLocallyFreeOfRank.property.{u} r)
    sqC).trans ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · have : IsFiniteLocallyFreeOfRank φ r := h
    exact (pointsMap_mem_degreeLocus_iff B S hS hg _ w).2
      (IsFiniteLocallyFreeOfRank.of_isPullback (.of_hasPullback φ _))
  · refine rank_of_constant_fiber_rank φ r fun s ↦ ?_
    obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS C s
    exact (pointsMap_mem_degreeLocus_iff B S hS hg _ w).1 (h w)

/-- Let `W ⟶ X` be flat, locally of finite presentation and separated, with universally bounded
fibers.  The points over which the fiber has degree less than `m` form a closed set. -/
private theorem isClosed_degree_lt (hX : IsAlgebraicSpace B S hS X) (hflat : IsFlat B S hS g)
    (hlfp : IsLocallyOfFinitePresentation B S hS g) (hsep : IsSeparated B S hS g)
    (hb : HasUniversallyBoundedFibers B S hS W g) (m : ℕ) :
    IsClosed {x | ∃ r < m, x ∈ degreeLocus B S hS hg r} := by
  obtain ⟨A, a, has, hae⟩ := hX.exists_atlas
  have : Flat ((BigFppfOver.toScheme B S hS).map (hg.snd a)) :=
    property_map_snd_of_holdsOnEveryEtaleChart B S hS hg _ hae hflat
  have : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map (hg.snd a)) :=
    property_map_snd_of_holdsOnEveryEtaleChart B S hS hg _ hae hlfp
  have := isSeparated_map_snd B S hS hg a hsep
  obtain ⟨n, hn⟩ := exists_forall_mem_degreeLocus B S hS hg hb
  have hb : _root_.AlgebraicGeometry.HasUniversallyBoundedFibers
      ((BigFppfOver.toScheme B S hS).map (hg.snd a)) := by
    refine ⟨n, fun s ↦ ?_⟩
    obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS A s
    obtain ⟨r, hr, hw⟩ := hn (pointsMap B S hS _ a w)
    exact ⟨r, by lia, (pointsMap_mem_degreeLocus_iff B S hS hg a w).1 hw⟩
  rw [← (isQuotientMap_pointsMap_of_presheafEtale B S hS a hae
    ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX A a).1
      has)).isCoinducing.isClosed_preimage]
  convert (isClosed_fiber_rank_lt _ hb m).preimage
    (schemePointsHomeomorph B S hS A).continuous using 1
  ext w
  exact exists_congr fun r ↦ and_congr_right fun _ ↦ pointsMap_mem_degreeLocus_iff B S hS hg a w

/-- **Stacks 07S8**.  Let `W ⟶ X` be a morphism from a scheme to an algebraic space that is flat,
locally of finite presentation, separated and locally quasi-finite, with universally bounded
fibers.  Then there is a finite chain of closed subsets of `X`, from `∅` to `X`, such that a base
change `W ×_X T ⟶ T` is finite locally free of degree `r` if and only if `T ⟶ X` maps into the
stratum of index `r`. -/
@[stacks 07S8]
theorem exists_closedChain_isFiniteLocallyFreeOfRank
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (W : BigFppfOver B S hS)
    (g : yoneda.obj W ⟶ X) (hX : IsAlgebraicSpace B S hS X)
    (hflat : IsFlat B S hS g) (hlfp : IsLocallyOfFinitePresentation B S hS g)
    (hsep : IsSeparated B S hS g) (_hlqf : IsLocallyQuasiFinite B S hS g)
    (hbound : HasUniversallyBoundedFibers B S hS W g) :
    ∃ (n : ℕ) (Z : ℕ → Set (points B S hS X)), Z 0 = ∅ ∧ (∀ r, IsClosed (Z r)) ∧ Monotone Z ∧
      Z (n + 1) = Set.univ ∧
      ∀ r : ℕ, r ≤ n → ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X),
        IsAlgebraicSpace B S hS T →
        ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
          IsPullback pr₁ pr₂ g hm →
          ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
              (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
            Set.range (pointsMap B S hS T hm) ⊆ Z (r + 1) \ Z r) := by
  have hg := relativelyRepresentable_of_isAlgebraicSpace B S hS hX g
  obtain ⟨n, hn⟩ := exists_forall_mem_degreeLocus B S hS hg hbound
  refine ⟨n, fun m ↦ {x | ∃ r < m, x ∈ degreeLocus B S hS hg r}, by simp,
    isClosed_degree_lt B S hS hg hX hflat hlfp hsep hbound,
    fun m m' h x ⟨r, hr, hx⟩ ↦ ⟨r, hr.trans_le h, hx⟩, Set.eq_univ_of_forall fun x ↦ ?_,
    fun r _ T hm hT P p q sq ↦ ?_⟩
  · obtain ⟨r, hr, hx⟩ := hn x
    exact ⟨r, by lia, hx⟩
  · have h : {x | ∃ s < r + 1, x ∈ degreeLocus B S hS hg s} \
        {x | ∃ s < r, x ∈ degreeLocus B S hS hg s} = degreeLocus B S hS hg r := by
      ext x
      refine ⟨fun ⟨⟨s, hs, hx⟩, h⟩ ↦ ?_, fun hx ↦ ⟨⟨r, by lia, hx⟩, fun ⟨s, hs, h⟩ ↦
        hs.ne (eq_of_mem_degreeLocus B S hS hg h hx)⟩⟩
      obtain rfl : s = r := by_contra fun hne ↦ h ⟨s, by lia, hx⟩
      exact hx
    rw [h]
    exact isFiniteLocallyFreeOfRank_iff_range_subset B S hS hg hX hflat hlfp hsep r hT sq

end AlgebraicGeometry.Space

end
