/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/RelativeLimitApproximation.lean and
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation/QcqsCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined and revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import Mathlib.LinearAlgebra.Matrix.Rank
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitContainment
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.LimitPreservingOfFinitePresentation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact

/-!
# Morphisms from a limit of algebraic spaces

Let `T = lim T_i` be a cofiltered limit of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms, and `φ : V ⟶ Z` a morphism of algebraic spaces that is locally of
finite presentation.  Then `colim Mor(T_i, V) = Mor(T, V) ×_{Mor(T, Z)} colim Mor(T_i, Z)`: a
morphism `T ⟶ V` over a morphism `T_i ⟶ Z` comes from a `T_j`, and two morphisms `T_i ⟶ V` over
`Z` that agree on `T` agree on a `T_j`.

## Main results

* `AlgebraicGeometry.Space.exists_stage_map_of_siteContainsBaseChangeLimits`
* `AlgebraicGeometry.Space.exists_stage_eq_of_siteContainsBaseChangeLimits`

## References

* [Stacks Project, Tag 0CP4](https://stacks.math.columbia.edu/tag/0CP4)
* [Stacks Project, Tag 04AK](https://stacks.math.columbia.edu/tag/04AK)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {I : Type u} [Category.{u} I]

/-! ### Limits of affine schemes -/

section Affine

variable [IsCofiltered I]
  {T : I ⥤ BigFppfOver B S hS} {c : Cone T} (hc : IsLimit ((BigFppfOver.toScheme B S hS).mapCone c))
  (hT : ∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj (T.obj i)))
  (hc' : IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt)) (i : I)

include hc hT hc'

/-- For a limit of affine schemes and a section `y` of `Y` over `T i`, the sections of `X` over `y`
on `lim T` are the colimit of those on the `T j`. -/
private theorem nonempty_isColimit_sectionFiber
    (hf : RelativelyLimitPreserving.{u, u, u, u} B S hS f) (y : Y.obj (op (T.obj i))) :
    Nonempty (IsColimit ((sectionFiber B S hS f (T.obj i) y).mapCocone (c.overPost i).op)) :=
  hf (T.obj i) y (Over i) (Over.post T) (c.overPost i)
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i)
      ((BigFppfOver.toScheme B S hS).mapCone c)).symm hc) (fun j ↦ hT j.left) hc'

/-- For a limit of affine schemes, a morphism `lim T ⟶ X` over a morphism `T i ⟶ Y` comes from some
`T j`. -/
private theorem exists_map_of_affine (hf : RelativelyLimitPreserving.{u, u, u, u} B S hS f)
    (x : yoneda.obj c.pt ⟶ X) (y : yoneda.obj (T.obj i) ⟶ Y)
    (h : x ≫ f = yoneda.map (c.π.app i) ≫ y) :
    ∃ (j : I) (m : j ⟶ i) (z : yoneda.obj (T.obj j) ⟶ X),
      yoneda.map (c.π.app j) ≫ z = x ∧ z ≫ f = yoneda.map (T.map m) ≫ y := by
  obtain ⟨hy⟩ := nonempty_isColimit_sectionFiber hc hT hc' i hf (yonedaEquiv y)
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit hy ⟨yonedaEquiv x,
    (yonedaEquiv_comp x f).symm.trans <| (congrArg yonedaEquiv h).trans
      (yonedaEquiv_naturality y _).symm⟩
  refine ⟨j.unop.left, j.unop.hom, yonedaEquiv.symm z.1, yonedaEquiv.injective ?_,
    yonedaEquiv.injective ?_⟩
  · rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact congrArg Subtype.val hz
  · rw [← yonedaEquiv_naturality, yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact z.2

/-- For a limit of affine schemes, two morphisms `T i ⟶ X` over `Y` that agree on `lim T` agree on
some `T j`. -/
private theorem exists_eq_of_affine (hf : RelativelyLimitPreserving.{u, u, u, u} B S hS f)
    (x x' : yoneda.obj (T.obj i) ⟶ X) (h : x ≫ f = x' ≫ f)
    (hx : yoneda.map (c.π.app i) ≫ x = yoneda.map (c.π.app i) ≫ x') :
    ∃ (j : I) (m : j ⟶ i), yoneda.map (T.map m) ≫ x = yoneda.map (T.map m) ≫ x' := by
  obtain ⟨hy⟩ := nonempty_isColimit_sectionFiber hc hT hc' i hf (yonedaEquiv (x ≫ f))
  let p (z : yoneda.obj (T.obj i) ⟶ X) (hz : z ≫ f = x ≫ f) :
      (sectionFiber B S hS f (T.obj i) (yonedaEquiv (x ≫ f))).obj
        (op ((Over.post T).obj (Over.mk (𝟙 i)))) :=
    ⟨yonedaEquiv z, by
      rw [← hz, ← yonedaEquiv_comp]
      exact (by simp : yonedaEquiv (z ≫ f) = Y.map (T.map (𝟙 i)).op (yonedaEquiv (z ≫ f)))⟩
  obtain ⟨j, m, hm⟩ := (Types.FilteredColimit.isColimit_eq_iff' hy (p x rfl) (p x' h.symm)).1
    (Subtype.ext <| (yonedaEquiv_naturality x _).trans <| (congrArg yonedaEquiv hx).trans
      (yonedaEquiv_naturality x' _).symm)
  exact ⟨j.unop.left, m.unop.left, yonedaEquiv.injective <| (yonedaEquiv_naturality x _).symm.trans
    <| (congrArg Subtype.val hm).trans (yonedaEquiv_naturality x' _)⟩

end Affine

/-! ### Limits of algebraic spaces -/

/-- If `σ : F ⟶ G` has cartesian squares and `R` is the fibre product of `σ` with itself, then
`R ⟶ G` has cartesian squares. -/
private theorem equifibered_comp_of_isPullback {J C : Type*} [Category* J] [Category* C]
    {F G R : J ⥤ C} {σ : F ⟶ G} (hσ : NatTrans.Equifibered σ) {a b : R ⟶ F}
    (h : ∀ j, IsPullback (a.app j) (b.app j) (σ.app j) (σ.app j)) :
    NatTrans.Equifibered (a ≫ σ) := by
  refine .comp (fun j k g ↦ .of_right (h₁₂ := b.app k) ?_ (a.naturality g) (h k).flip) hσ
  rw [b.naturality g, σ.naturality g]
  exact (h j).flip.paste_horiz (hσ g)

/-- A morphism `σ` of diagrams has a fibre product with itself, formed at each object. -/
private theorem exists_isPullback_app {J C : Type*} [Category* J] [Category* C] [HasPullbacks C]
    {F G : J ⥤ C} (σ : F ⟶ G) :
    ∃ (R : J ⥤ C) (a b : R ⟶ F),
      ∀ j, IsPullback (a.app j) (b.app j) (σ.app j) (σ.app j) :=
  ⟨pullback σ σ, pullback.fst σ σ, pullback.snd σ σ,
    fun j ↦ (IsPullback.of_hasPullback σ σ).map ((evaluation J C).obj j)⟩

section Charts

variable {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i : I} {U : BigAffineFppf B S hS}
  {p : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U) ⟶ D.obj i}

/-- The projections of the charts `D j ×_{D i} U` to the `D j`. -/
private noncomputable def AffineChartSystem.toStages (C : AffineChartSystem B S hS i D U p) :
    C.siteDiagram ⋙ yoneda ⟶ Over.forget i ⋙ D where
  app := C.stageMap
  naturality _ _ g := C.stageMap_naturality g

/-- The charts `D j ×_{D i} U` are cartesian over the `D j`. -/
private theorem AffineChartSystem.equifibered_toStages (C : AffineChartSystem B S hS i D U p) :
    NatTrans.Equifibered C.toStages := fun j k g ↦ by
  have h : IsPullback (yoneda.map (C.siteDiagram.map g) ≫ C.baseMap k) (C.stageMap j) p
      (D.map g.left ≫ D.map k.hom) := by
    rw [C.baseMap_naturality, ← D.map_comp, Over.w g]
    exact (C.isPullback j).flip
  exact .of_right h (C.stageMap_naturality g) (C.isPullback k).flip

/-- Let `p : U ⟶ D i` be étale and surjective and `R j = U j ×_{D j} U j` with the projections `a`
and `b`.  A morphism `ξ : U k ⟶ X` to a sheaf whose composites with `a` and `b` agree on `R l`
descends to `D l`. -/
private theorem exists_stageMap_comp_eq (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i)) {C : AffineChartSystem B S hS i D U p}
    (hs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    {R : Over i ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a b : R ⟶ C.siteDiagram ⋙ yoneda}
    (hR : ∀ j, IsPullback (a.app j) (b.app j) (C.stageMap j) (C.stageMap j)) {k l : Over i}
    (ξ : yoneda.obj (C.siteDiagram.obj k) ⟶ X) (n : l ⟶ k)
    (h : R.map n ≫ a.app k ≫ ξ = R.map n ≫ b.app k ≫ ξ) :
    ∃ z : D.obj l.left ⟶ X, C.stageMap l ≫ z = yoneda.map (C.siteDiagram.map n) ≫ ξ := by
  refine (existsUnique_hom_of_atlas_invariant B S hS (hD l.left).isSheaf hX (C.stageMap l)
    (presheaf_of_isPullback B S hS (C.isPullback l).flip hs)
    (presheaf_of_isPullback B S hS (C.isPullback l).flip he) _ fun T s t hst ↦ ?_).exists
  obtain ⟨q, hq, hq'⟩ : ∃ q, q ≫ a.app l = yoneda.map s ∧ q ≫ b.app l = yoneda.map t :=
    ⟨(hR l).lift _ _ hst.w, (hR l).lift_fst _ _ _, (hR l).lift_snd _ _ _⟩
  have key (e : R ⟶ C.siteDiagram ⋙ yoneda) :
      e.app l ≫ yoneda.map (C.siteDiagram.map n) ≫ ξ = R.map n ≫ e.app k ≫ ξ := by
    rw [← Category.assoc, ← Category.assoc, e.naturality n]
    exact Category.assoc _ _ _
  rw [← hq, ← hq', Category.assoc, Category.assoc, key, key, h]

end Charts

variable [IsCofiltered I] (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Let `f : X ⟶ Y` be relatively limit preserving.  Two morphisms `D i ⟶ X` over `Y` that agree on
`lim D` agree on some `D j`. -/
private theorem exists_eq_of_limit (hf : RelativelyLimitPreserving.{u, u, u, u} B S hS f)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hconv : SiteContainsBaseChangeLimits B S hS D) (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (a : i ⟶ j), IsAffineHom B S hS (D.map a)) {i : I}
    (hqc : IsQuasiCompactSpace B S hS (D.obj i)) (x x' : D.obj i ⟶ X) (h : x ≫ f = x' ≫ f)
    (hx : limit.π D i ≫ x = limit.π D i ≫ x') :
    ∃ (j : I) (m : j ⟶ i), D.map m ≫ x = D.map m ≫ x' := by
  obtain ⟨U, p, hU, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ (hD i)).1 hqc
  let C := affineChartSystem B S hS i D ⟨U, hU⟩ p hAffine
  let L := C.limitBridgeOfLimitInSite (C.limitInSite_of_siteContainsBaseChangeLimits hconv)
  have key (z : D.obj i ⟶ X) : yoneda.map (L.cone.π.app (.mk (𝟙 i))) ≫ C.stageMap (.mk (𝟙 i)) ≫ z =
      L.toLimit ≫ limit.π D i ≫ z := by
    rw [← Category.assoc, ← L.toLimit_comp_limitπ]
    exact Category.assoc _ _ _
  obtain ⟨j, m, hm⟩ := exists_eq_of_affine L.schemeIsLimit C.isAffine_obj L.isAffine_pt
    (.mk (𝟙 i)) hf (C.stageMap (.mk (𝟙 i)) ≫ x) (C.stageMap (.mk (𝟙 i)) ≫ x')
    (by simp [h]) (by simp [key, hx])
  refine ⟨j.left, m.left, hom_ext_of_etale_atlas B S hS (hD j.left).isSheaf hX (C.stageMap j)
    (presheaf_of_isPullback B S hS (C.isPullback j).flip hs)
    (presheaf_of_isPullback B S hS (C.isPullback j).flip
      ((isEtale_iff_presheaf_of_yoneda B S hS p).1 he)) ?_⟩
  simpa only [← Category.assoc, C.stageMap_naturality m] using hm

/-- Let `f : X ⟶ Y` be relatively limit preserving, `U j = D j ×_{D i} U` the charts of an affine
scheme `U` over `D i`, and `R j = U j ×_{D j} U j` with the projections `a` and `b`.  Let
`ξ : U k ⟶ X` be a morphism whose restriction to `lim U j` comes from `lim D` and whose composite
with `f` comes from `D k`.  Then the composites of `ξ` with `a` and `b` agree on some `R l`. -/
private theorem exists_map_fst_comp_eq (hf : RelativelyLimitPreserving.{u, u, u, u} B S hS f)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hconv : SiteContainsBaseChangeLimits B S hS D) (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (a : i ⟶ j), IsAffineHom B S hS (D.map a)) {i : I}
    {U : BigAffineFppf B S hS}
    {p : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U) ⟶ D.obj i}
    {C : AffineChartSystem B S hS i D U p} (L : C.LimitBridge)
    {R : Over i ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a b : R ⟶ C.siteDiagram ⋙ yoneda}
    (hR : ∀ j, IsPullback (a.app j) (b.app j) (C.stageMap j) (C.stageMap j)) {k : Over i}
    (hqs : IsAbsolutelyQuasiSeparated B S hS (D.obj k.left))
    (ξ : yoneda.obj (C.siteDiagram.obj k) ⟶ X) (x : limit D ⟶ X)
    (hx : yoneda.map (L.cone.π.app k) ≫ ξ = L.toLimit ≫ x) (y : D.obj k.left ⟶ Y)
    (hy : ξ ≫ f = C.stageMap k ≫ y) :
    ∃ (l : Over i) (n : l ⟶ k), R.map n ≫ a.app k ≫ ξ = R.map n ≫ b.app k ≫ ξ := by
  have hρ := equifibered_comp_of_isPullback C.equifibered_toStages hR
  have hU (j) := isAlgebraicSpace_yoneda B S hS (C.siteDiagram.obj j)
  have hq := isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (C.isAffine_obj k)
  refine exists_eq_of_limit R hf hX ((hconv.comp_overForget i).of_equifibered hρ)
    (fun j ↦ isAlgebraicSpace_of_iso B S hS (hR j).isoPullback.symm
      (isAlgebraicSpace_pullback B S hS _ _ (hU j) (hU j) (hD j.left)))
    (fun g ↦ IsAffineHom.of_isPullback (hρ g).flip (hAffine _))
    (isQuasiCompactSpace_of_iso B S hS (hR k).isoPullback.symm
      (isQuasiCompactSpace_pullback B S hS _ _ (hU k) (hD k.left) hq hq hqs)) _ _
    ?_ ?_
  · rw [Category.assoc, Category.assoc, hy, ← Category.assoc, (hR k).w, Category.assoc]
  · let t (e : R ⟶ C.siteDiagram ⋙ yoneda) : limit R ⟶ yoneda.obj L.cone.pt :=
      (isLimitOfPreserves yoneda L.isLimit).lift ((Cone.postcompose e).obj (limit.cone R))
    have ht (e) (j) : t e ≫ yoneda.map (L.cone.π.app j) = limit.π R j ≫ e.app j :=
      (isLimitOfPreserves yoneda L.isLimit).fac _ j
    have hab : t a ≫ L.toLimit = t b ≫ L.toLimit :=
      ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) (limit.cone D)).symm
        (limit.isLimit D)).hom_ext fun j ↦ by
          change (_ ≫ _) ≫ limit.π D j.left = (_ ≫ _) ≫ limit.π D j.left
          rw [Category.assoc, Category.assoc, L.toLimit_comp_limitπ, ← Category.assoc,
            ← Category.assoc, ht, ht, Category.assoc, Category.assoc, (hR j).w]
    rw [← Category.assoc, ← ht, Category.assoc, hx, ← Category.assoc, hab, Category.assoc, ← hx,
      ← Category.assoc, ht, Category.assoc]

/-- Let `f : X ⟶ Y` be relatively limit preserving.  A morphism `lim D ⟶ X` over a morphism
`D i ⟶ Y` comes from some `D j`. -/
private theorem exists_map_of_limit (hf : RelativelyLimitPreserving.{u, u, u, u} B S hS f)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (hconv : SiteContainsBaseChangeLimits B S hS D) (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (a : i ⟶ j), IsAffineHom B S hS (D.map a)) {i : I}
    (hqc : IsQuasiCompactSpace B S hS (D.obj i))
    (hqs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i)) (x : limit D ⟶ X)
    (y : D.obj i ⟶ Y) (h : x ≫ f = limit.π D i ≫ y) :
    ∃ (j : I) (m : j ⟶ i) (z : D.obj j ⟶ X), limit.π D j ≫ z = x ∧ z ≫ f = D.map m ≫ y := by
  obtain ⟨U, p, hU, hs, he⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ (hD i)).1 hqc
  replace he := (isEtale_iff_presheaf_of_yoneda B S hS p).1 he
  let C := affineChartSystem B S hS i D ⟨U, hU⟩ p hAffine
  let L := C.limitBridgeOfLimitInSite (C.limitInSite_of_siteContainsBaseChangeLimits hconv)
  obtain ⟨k, m, ξ, hξ, hξf⟩ := exists_map_of_affine L.schemeIsLimit C.isAffine_obj L.isAffine_pt
    (.mk (𝟙 i)) hf (L.toLimit ≫ x) (C.stageMap (.mk (𝟙 i)) ≫ y) (by
      rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, ← L.toLimit_comp_limitπ]
      rfl)
  replace hξf : ξ ≫ f = C.stageMap k ≫ D.map m.left ≫ y := by
    rw [hξf, ← Category.assoc, C.stageMap_naturality m, Category.assoc]
  obtain ⟨R, a, b, hR⟩ := exists_isPullback_app C.toStages
  obtain ⟨l, n, hl⟩ := exists_map_fst_comp_eq D hf hX hconv hD hAffine L hR (hqs k.left) ξ x hξ _
    hξf
  have hs' (j) := presheaf_of_isPullback B S hS (C.isPullback j).flip hs
  have he' (j) := presheaf_of_isPullback B S hS (C.isPullback j).flip he
  obtain ⟨z, hz⟩ := exists_stageMap_comp_eq hX hD hs he hR ξ n hl
  refine ⟨l.left, n.left ≫ m.left, z, ?_, ?_⟩
  · refine hom_ext_of_etale_atlas B S hS (isSheaf_limit B S hS D fun i ↦ (hD i).isSheaf) hX
      L.toLimit (presheaf_of_isPullback B S hS L.isPullback.flip hs)
      (presheaf_of_isPullback B S hS L.isPullback.flip he) ?_
    rw [← Category.assoc, L.toLimit_comp_limitπ l, Category.assoc, hz, ← Category.assoc,
      ← Functor.map_comp, L.cone.w n, hξ]
  · refine hom_ext_of_etale_atlas B S hS (hD l.left).isSheaf hY (C.stageMap l) (hs' l) (he' l) ?_
    rw [← Category.assoc, hz, Category.assoc, hξf, ← Category.assoc, C.stageMap_naturality,
      Category.assoc, D.map_comp, Category.assoc]

/-! ### The results -/

section Results

variable {D} {c : Cone D} (hc : IsLimit c) (hconv : SiteContainsBaseChangeLimits B S hS D)
  (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
  (hqc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
  (hAffine : ∀ {i j : I} (a : i ⟶ j), IsAffineHom B S hS (D.map a))
  {V Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
  (hZ : IsAlgebraicSpace B S hS Z) (φ : V ⟶ Z) (hφ : IsLocallyOfFinitePresentation B S hS φ)

include hc hconv hD hqc hAffine hV hZ hφ

/-- Let `T = lim T_i` be a cofiltered limit of quasi-compact and quasi-separated algebraic spaces
with affine transition morphisms, such that the limits of the affine charts lie in the site, and
`φ : V ⟶ Z` a morphism locally of finite presentation.  A morphism `T ⟶ V` over a morphism
`T_i ⟶ Z` comes from some `T_j`. -/
theorem exists_stage_map_of_siteContainsBaseChangeLimits
    (hqs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i)) (g : c.pt ⟶ V) {i : I}
    (b : D.obj i ⟶ Z) (h : g ≫ φ = c.π.app i ≫ b) :
    ∃ (j : I) (m : j ⟶ i) (t : D.obj j ⟶ V), c.π.app j ≫ t = g ∧ t ≫ φ = D.map m ≫ b := by
  let e := (limit.isLimit D).conePointUniqueUpToIso hc
  have he (j) : e.hom ≫ c.π.app j = limit.π D j :=
    (limit.isLimit D).conePointUniqueUpToIso_hom_comp hc j
  obtain ⟨j, m, t, ht, ht'⟩ := exists_map_of_limit D
    (relativelyLimitPreserving_of_isLocallyOfFinitePresentation B S hS hV hZ hφ) hV.isSheaf
    hZ.isSheaf hconv hD hAffine (hqc i) hqs (e.hom ≫ g) b
    (by rw [Category.assoc, h, ← Category.assoc, he])
  refine ⟨j, m, t, (cancel_epi e.hom).1 ?_, ht'⟩
  rw [← Category.assoc, he, ht]

/-- Let `T = lim T_i` be a cofiltered limit of quasi-compact algebraic spaces with affine transition
morphisms, such that the limits of the affine charts lie in the site, and `φ : V ⟶ Z` a morphism
locally of finite presentation.  Two morphisms `T_i ⟶ V` over `Z` that agree on `T` agree on some
`T_j`. -/
theorem exists_stage_eq_of_siteContainsBaseChangeLimits {i : I} (r s : D.obj i ⟶ V)
    (h : r ≫ φ = s ≫ φ) (hrs : c.π.app i ≫ r = c.π.app i ≫ s) :
    ∃ (j : I) (m : j ⟶ i), D.map m ≫ r = D.map m ≫ s := by
  have he : ((limit.isLimit D).conePointUniqueUpToIso hc).hom ≫ c.π.app i = limit.π D i :=
    (limit.isLimit D).conePointUniqueUpToIso_hom_comp hc i
  exact exists_eq_of_limit D
    (relativelyLimitPreserving_of_isLocallyOfFinitePresentation B S hS hV hZ hφ) hV.isSheaf hconv
    hD hAffine (hqc i) r s h (by rw [← he, Category.assoc, hrs, Category.assoc])

end Results

end AlgebraicGeometry.Space
