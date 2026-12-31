/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticImageValuativePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.UnramifiedMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImmersionFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactSchemeTheoreticImageDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImageRepresentableInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Valuative.Criterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram

/-!
# Points of the scheme-theoretic image and valuation rings

Let `f : X ⟶ Y` be a quasi-compact morphism of algebraic spaces with scheme-theoretic image `Z`, and
let `z` be a point of `Z`. There are a valuation ring `A` with fraction field `K` and compatible
morphisms `Spec K ⟶ X` and `Spec A ⟶ Z` such that the closed point of `Spec A` maps to `z`.

## References

* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 089B](https://stacks.math.columbia.edu/tag/089B)
* [Stacks Project, Tag 0BAQ](https://stacks.math.columbia.edu/tag/0BAQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace Cardinal

universe u

namespace AlgebraicGeometry.Space

/-! ### Points of the image of a morphism of schemes -/

/-- Let `R` be a domain with fraction field `K`. The morphism `Spec K ⟶ Spec R` maps the point to
the generic point. -/
theorem spec_algebraMap_closedPoint_eq_genericPoint
    {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] :
    (Spec.map (CommRingCat.ofHom (algebraMap R K)) : Spec (.of K) ⟶ Spec (.of R))
        (IsLocalRing.closedPoint K) =
      genericPoint (Spec (.of R)) := by
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R K) (IsLocalRing.maximalIdeal K) = _
  rw [genericPoint_eq_bot_of_affine, IsLocalRing.maximalIdeal_eq_bot,
    Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)]
  rfl

/-- Let `g : Spec K ⟶ T` be a morphism from the spectrum of a field and `y` a specialization of its
image. It extends to `Spec A ⟶ T` with a valuation ring `A` of `K` whose closed point maps to `y`,
and its image lies in the closure of the image of `g`. -/
theorem exists_valuationSubring_map_closedPoint_eq {T : Scheme.{u}} {K : Type u} [Field K]
    (g : Spec (.of K) ⟶ T) (y : T) (h : g (IsLocalRing.closedPoint K) ⤳ y) :
    ∃ (A : ValuationSubring K) (m : Spec (.of A) ⟶ T),
      Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ m = g ∧ m (IsLocalRing.closedPoint A) = y ∧
        Set.range m ⊆ closure {g (IsLocalRing.closedPoint K)} := by
  let φ : T.presheaf.stalk y ⟶ CommRingCat.of K :=
    T.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo g
  have hφ : Spec.map φ ≫ T.fromSpecStalk y = g := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk h]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk (f := g)
  obtain ⟨A, hA, hlocal⟩ := IsLocalRing.exists_factor_valuationRing φ.hom
  let ψ : T.presheaf.stalk y ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (φ.hom.codRestrict A.toSubring hA)
  have hm : Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ Spec.map ψ ≫ T.fromSpecStalk y = g := by
    rw [← Spec.map_comp_assoc, ← hφ]
    exact congrArg (fun χ ↦ Spec.map χ ≫ T.fromSpecStalk y) (CommRingCat.hom_ext (by ext; rfl))
  refine ⟨A, Spec.map ψ ≫ T.fromSpecStalk y, hm, ?_, ?_⟩
  · have _ : IsLocalRing ↥A.toSubring := A.isLocalRing
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg (T.fromSpecStalk y)
      (IsLocalRing.comap_closedPoint (φ.hom.codRestrict A.toSubring hA))).trans
        T.fromSpecStalk_closedPoint)
  · rintro _ ⟨p, rfl⟩
    have hg : g (closedPoint K) = (Spec.map ψ ≫ T.fromSpecStalk y) (genericPoint (Spec (.of A))) :=
      (congrArg (fun k : Spec (.of K) ⟶ T ↦ k (closedPoint K)) hm).symm.trans
        ((Scheme.Hom.comp_apply _ _ _).trans
          (congrArg _ spec_algebraMap_closedPoint_eq_genericPoint))
    rw [← specializes_iff_mem_closure, hg]
    exact (genericPoint_specializes p).map (Scheme.Hom.continuous _)

/-- Let `m` be a quasi-compact morphism of schemes. A point of the closure of its image is the image
of a point of its scheme-theoretic image. -/
private theorem exists_image_point_of_mem_closure {T U : Scheme.{u}} (m : T ⟶ U)
    [QuasiCompact m] {x : U} (hx : x ∈ closure (Set.range (m : T → U))) :
    ∃ p : m.image, m.imageι p = x := by
  have hrange : Set.range (m.imageι : m.image → U) = closure (Set.range (m : T → U)) := by
    change Set.range (m.ker.subschemeι : _ → U) = _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  exact Set.mem_range.mp (hrange ▸ hx)

/-! ### Points of a scheme regarded as an algebraic space -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- The bijection between the points of a scheme as an algebraic space and as a scheme preserves
closures. -/
private theorem pointsToScheme_mem_closure_iff {U : BigFppfOver B S hS}
    (C : Set (points B S hS (yoneda.obj U))) (x : points B S hS (yoneda.obj U)) :
    pointsToScheme B S hS U x ∈ closure (pointsToScheme B S hS U '' C) ↔ x ∈ closure C := by
  constructor
  · intro hx
    have hclosed : IsClosed (pointsToScheme B S hS U '' closure C) :=
      (isClosed_pointTopology_yoneda_iff_isClosed_image B S hS U _).1 isClosed_closure
    obtain ⟨p, hp, hxp⟩ :=
      closure_minimal (Set.image_mono subset_closure) hclosed hx
    rwa [(injective_pointsToScheme B S hS U) hxp] at hp
  · intro hx
    have hclosed : IsClosed (pointsToScheme B S hS U ⁻¹'
        closure (pointsToScheme B S hS U '' C)) := by
      rw [isClosed_pointTopology_yoneda_iff_isClosed_image,
        Set.image_preimage_eq _ (surjective_pointsToScheme B S hS U)]
      exact isClosed_closure
    refine closure_minimal (fun c hc ↦ Set.mem_preimage.2 (subset_closure ?_)) hclosed hx
    exact Set.mem_image_of_mem _ hc

/-- A morphism of schemes has the same image on the points of algebraic spaces and of schemes. -/
theorem image_pointsToScheme_range {U V : BigFppfOver B S hS} (h : U ⟶ V) :
    pointsToScheme B S hS V '' Set.range (pointsMap B S hS (yoneda.obj U) (yoneda.map h)) =
      Set.range ((BigFppfOver.toScheme B S hS).map h) := by
  rw [← Set.image_univ, image_pointsToScheme_image_pointsMap, Set.image_univ,
    Set.range_eq_univ.2 (surjective_pointsToScheme B S hS U), Set.image_univ]

/-- The closure of the image of a morphism of schemes is the same for the points of algebraic spaces
and of schemes. -/
private theorem pointsToScheme_mem_closure_range_iff {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (p : points B S hS (yoneda.obj V)) :
    pointsToScheme B S hS V p ∈ closure (Set.range ((BigFppfOver.toScheme B S hS).map h)) ↔
      p ∈ closure (Set.range (pointsMap B S hS (yoneda.obj U) (yoneda.map h))) := by
  rw [← image_pointsToScheme_range B S hS h]
  exact pointsToScheme_mem_closure_iff B S hS _ p

/-! ### Points of the scheme-theoretic image -/

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : X ⟶ Y` be quasi-compact and let `y` be a point of the closure of its image. There are a
quasi-compact morphism of schemes `W ⟶ V`, compatible morphisms `V ⟶ Y` and `W ⟶ X`, and a point of
`V` over `y` in the closure of the image of `W`. -/
private theorem exists_chart_mem_closure_range (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsQuasiCompact B S hS f) {y : points B S hS Y}
    (hy : y ∈ closure (Set.range (pointsMap B S hS X f))) :
    ∃ (V W : BigFppfOver B S hS) (j : W ⟶ V) (g : yoneda.obj V ⟶ Y) (l : yoneda.obj W ⟶ X)
      (v : points B S hS (yoneda.obj V)), QuasiCompact ((BigFppfOver.toScheme B S hS).map j) ∧
        yoneda.map j ≫ g = l ≫ f ∧ pointsMap B S hS (yoneda.obj V) g v = y ∧
        v ∈ closure (Set.range (pointsMap B S hS (yoneda.obj W) (yoneda.map j))) := by
  obtain ⟨V, g, _, hg, v, rfl⟩ := exists_affine_etale_chart_at_point B S hS Y hY y
  have hgE : IsEtale B S hS g := (isEtale_iff_presheaf_of_yoneda B S hS g).2 hg
  have hV := isAlgebraicSpace_yoneda B S hS V
  have hP := isAlgebraicSpace_pullback B S hS g f hV hX hY
  have hVc : IsQuasiCompactSpace B S hS (yoneda.obj V) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS _ hV).2
      (compactSpace_points_yoneda B S hS V)
  obtain ⟨W, a, _, ha, _⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ hP).1 (hf _ hV hVc g)
  obtain ⟨j, hj⟩ := yoneda.map_surjective (a ≫ pullback.fst g f)
  have hsq := (IsPullback.of_hasPullback g f).flip
  refine ⟨V, W, j, g, a ≫ pullback.snd g f, v,
    (quasiCompact_iff_compactSpace (f := (BigFppfOver.toScheme B S hS).map j)).mpr inferInstance,
    by rw [hj, Category.assoc, Category.assoc, pullback.condition], rfl, ?_⟩
  rw [hj, pointsMap_comp, Set.range_comp, Set.range_eq_univ.2
      ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hP W a).mp ha),
    ← Set.preimage_univ (f := pointsMap B S hS (pullback g f) (pullback.snd g f)),
    ← preimage_image_pointsMap_of_isPullback B S hS hsq Set.univ, Set.image_univ,
    ← (isOpenMap_pointsMap_of_isEtale B S hS g hV hY
      hgE).preimage_closure_eq_closure_preimage (continuous_pointsMap B S hS g)]
  exact hy

/-- Let `W ⟶ V` be a morphism of schemes over `f : X ⟶ Y`. A morphism from a reduced scheme to `V`
whose image lies in the closure of that of `W` gives a morphism to the scheme-theoretic image of
`f`. -/
private theorem exists_lift_schemeTheoreticImage (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsQuasiCompact B S hS f) {V W O : BigFppfOver B S hS}
    {j : W ⟶ V} {g : yoneda.obj V ⟶ Y} {l : yoneda.obj W ⟶ X} (hj : yoneda.map j ≫ g = l ≫ f)
    [IsReduced ((BigFppfOver.toScheme B S hS).obj O)] (s : O ⟶ V)
    (hs : Set.range ((BigFppfOver.toScheme B S hS).map s) ⊆
      closure (Set.range ((BigFppfOver.toScheme B S hS).map j))) :
    ∃ h : yoneda.obj O ⟶ (schemeTheoreticImageSubfunctor B S hS f).toFunctor,
      h ≫ (schemeTheoreticImageSubfunctor B S hS f).ι = yoneda.map s ≫ g := by
  have hO := hasEtaleLocalProperty_of_representable B S hS (yoneda.obj O)
    (fun T : Scheme.{u} ↦ IsReduced T) O (Iso.refl _) ‹_›
  refine (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS hY
    (isAlgebraicSpace_yoneda B S hS O) _
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hY) hO _).2 ?_
  rw [range_pointsMap_ι_schemeTheoreticImage_eq_closure_of_isQuasiCompact B S hS f hX hY hf]
  rintro _ ⟨p, rfl⟩
  have hp : pointsMap B S hS _ (yoneda.map s) p ∈
      closure (Set.range (pointsMap B S hS (yoneda.obj W) (yoneda.map j))) := by
    refine (pointsToScheme_mem_closure_range_iff B S hS j _).1 (hs ?_)
    rw [pointsToScheme_pointsMap_yoneda]
    exact ⟨_, rfl⟩
  rw [pointsMap_comp_apply]
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_pointsMap B S hS g)
    (Set.mem_image_of_mem _ hp))
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  rw [← pointsMap_comp_apply, hj, pointsMap_comp_apply]
  exact ⟨_, rfl⟩

/-- Let `j : W ⟶ V` be a quasi-compact morphism of schemes and `v` a point of the closure of its
image. There are a point `w` of `W`, a valuation ring `A` of `κ(w)` and a morphism `Spec A ⟶ V` that
extends `Spec κ(w) ⟶ V`, maps the closed point to `v` and has its image in this closure. -/
private theorem exists_valuationSubring_of_mem_closure_range {V W : Scheme.{u}} (j : W ⟶ V)
    [QuasiCompact j] {v : V} (hv : v ∈ closure (Set.range j)) :
    ∃ (w : W) (A : ValuationSubring (W.residueField w)) (m : Spec (.of A) ⟶ V),
      Spec.map (CommRingCat.ofHom (algebraMap A (W.residueField w))) ≫ m =
          W.fromSpecResidueField w ≫ j ∧ m (closedPoint A) = v ∧
        Set.range m ⊆ closure (Set.range j) := by
  obtain ⟨t, ht⟩ := exists_image_point_of_mem_closure j hv
  obtain ⟨w, hw⟩ := exists_specializes_of_image_point j t
  have hwj : (W.fromSpecResidueField w ≫ j) (closedPoint (W.residueField w)) = j w :=
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg j (Scheme.fromSpecResidueField_apply _ _))
  obtain ⟨A, m, hm, hmc, hmr⟩ := exists_valuationSubring_map_closedPoint_eq
    (W.fromSpecResidueField w ≫ j) v ((specializes_of_eq hwj).trans (ht ▸ hw))
  exact ⟨w, A, m, hm, hmc,
    hmr.trans (closure_mono (Set.singleton_subset_iff.2 ⟨w, hwj.symm⟩))⟩

/-- Let `W ⟶ V` lie over `f : X ⟶ Y`, and let `O ⟶ V` lie over a morphism from `O` to the
scheme-theoretic image of `f`. A commutative square with sides `K ⟶ O` and `W ⟶ V` gives one with
sides `K ⟶ O` and the morphism from `X` to the scheme-theoretic image. -/
private theorem comp_toSchemeTheoreticImage_eq (f : X ⟶ Y) {K O V W : BigFppfOver B S hS}
    {i : K ⟶ W} {j : W ⟶ V} {r : K ⟶ O} {s : O ⟶ V} {g : yoneda.obj V ⟶ Y} {l : yoneda.obj W ⟶ X}
    {h : yoneda.obj O ⟶ (schemeTheoreticImageSubfunctor B S hS f).toFunctor} (hi : i ≫ j = r ≫ s)
    (hj : yoneda.map j ≫ g = l ≫ f)
    (hh : h ≫ (schemeTheoreticImageSubfunctor B S hS f).ι = yoneda.map s ≫ g) :
    (yoneda.map i ≫ l) ≫ toSchemeTheoreticImage B S hS f = yoneda.map r ≫ h := by
  rw [← cancel_mono (schemeTheoreticImageSubfunctor B S hS f).ι, Category.assoc, Category.assoc,
    Category.assoc, toSchemeTheoreticImage_ι, ← hj, hh, ← yoneda.map_comp_assoc, hi,
    yoneda.map_comp_assoc]

/-- A commutative square of schemes with sides `Spec K ⟶ Spec R` and `j : W ⟶ V`, the second one
over `S`, is a commutative square over `S`. -/
private theorem exists_siteObject_comp_eq {V W : BigFppfOver B S hS} (j : W ⟶ V) {R K : Type u}
    [CommRing R] [CommRing K] [Algebra R K] (hR : B.Contains (Spec (.of R)))
    (hK : B.Contains (Spec (.of K))) (m : Spec (.of R) ⟶ (BigFppfOver.toScheme B S hS).obj V)
    (c : Spec (.of K) ⟶ (BigFppfOver.toScheme B S hS).obj W)
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ m =
      c ≫ (BigFppfOver.toScheme B S hS).map j) :
    ∃ i : siteObject B S hS hK (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        m ≫ B.inclusion.map V.hom) ⟶ W,
      i ≫ j = (Over.homMk (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
          B.obj hK ⟶ B.obj hR) : _ ⟶ siteObject B S hS hR (m ≫ B.inclusion.map V.hom)) ≫
        Over.homMk (ObjectProperty.homMk m : B.obj hR ⟶ V.left) rfl := by
  refine ⟨Over.homMk (ObjectProperty.homMk c : B.obj hK ⟶ W.left) (ObjectProperty.hom_ext _ ?_),
    Over.OverMorphism.ext (ObjectProperty.hom_ext _ h.symm)⟩
  change c ≫ B.inclusion.map W.hom = _ ≫ m ≫ _
  rw [← Category.assoc, h, Category.assoc]
  exact congrArg _ (congrArg B.inclusion.map (Over.w j)).symm

/-- Let `f : X ⟶ Y` be a quasi-compact morphism of algebraic spaces with scheme-theoretic image `Z`,
and let `z` be a point of `Z`. There are a valuation ring `A` with fraction field `K` and morphisms
`Spec K ⟶ X` and `Spec A ⟶ Z` that commute with `X ⟶ Z`, such that the closed point of `Spec A` maps
to `z`. -/
@[stacks 089B]
theorem exists_valuativeSquare_toSchemeTheoreticImage (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsQuasiCompact B S hS f)
    (z : points B S hS (schemeTheoreticImageSubfunctor B S hS f).toFunctor) :
    ∃ (q : ValuativeSquare (toSchemeTheoreticImage B S hS f))
      (w : points B S hS (yoneda.obj (siteObject B S hS q.ring_mem q.base))),
      pointsToScheme B S hS (siteObject B S hS q.ring_mem q.base) w = closedPoint q.R ∧
        pointsMap B S hS (yoneda.obj (siteObject B S hS q.ring_mem q.base)) q.special w = z := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨V, W, j, g, l, v, _, hj, hv, hvc⟩ := exists_chart_mem_closure_range B S hS f hX hY hf
    (range_pointsMap_ι_schemeTheoreticImage_eq_closure_of_isQuasiCompact B S hS f hX hY hf ▸
      Set.mem_range_self z)
  obtain ⟨w, A, m, hm, hmc, hmr⟩ := exists_valuationSubring_of_mem_closure_range (T.map j)
    ((pointsToScheme_mem_closure_range_iff B S hS j v).2 hvc)
  have hK := B.residueField_spec_contains W.left.property w
  have hA : B.Contains (Spec (.of A)) := Scheme.size_Spec_lt_of_subring B.aleph0_lt_cutoff
    B.cutoff_isStrongPrelimit A.toSubring hK
  let s : siteObject B S hS hA (m ≫ B.inclusion.map V.hom) ⟶ V :=
    Over.homMk (ObjectProperty.homMk m : B.obj hA ⟶ V.left) rfl
  obtain ⟨i, hi⟩ := exists_siteObject_comp_eq B S hS j (K := (T.obj W).residueField w) hA hK m _ hm
  have _ : IsReduced (T.obj (siteObject B S hS hA (m ≫ B.inclusion.map V.hom))) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of A)))
  obtain ⟨h, hh⟩ := exists_lift_schemeTheoreticImage B S hS f hX hY hf hj s hmr
  obtain ⟨c, hc⟩ := surjective_pointsToScheme B S hS
    (siteObject B S hS hA (m ≫ B.inclusion.map V.hom)) (closedPoint A)
  have hcz : pointsMap B S hS _ h c = z := by
    refine pointsMap_injective_of_mono B S hS (schemeTheoreticImageSubfunctor B S hS f).ι ?_
    rw [← pointsMap_comp_apply, hh, pointsMap_comp_apply, ← hv]
    refine congrArg _ (injective_pointsToScheme B S hS V ?_)
    rw [pointsToScheme_pointsMap_yoneda]
    exact (congrArg m hc).trans hmc
  exact ⟨{ R := A, K := (T.obj W).residueField w, ring_mem := hA, field_mem := hK
           base := m ≫ B.inclusion.map V.hom
           generic := yoneda.map i ≫ l
           special := h
           comm := comp_toSchemeTheoreticImage_eq B S hS f hi hj hh }, c, hc, hcz⟩

end AlgebraicGeometry.Space

end
