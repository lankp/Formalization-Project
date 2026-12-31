/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/Specializations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons

/-!
# Specializations in the fibres of an étale chart

Let `U ⟶ X` be an étale chart of an algebraic space.

## Main results

* `AlgebraicGeometry.Space.eq_of_specializes_of_pointsMap_eq`: if the affine étale charts of `X`
  have finite fibres over `x`, then two points of `U` over `x`, one a specialization of the other,
  are equal
* `AlgebraicGeometry.Space.eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers`: the same for
  all points of a space whose affine étale charts have finite fibres
* `AlgebraicGeometry.Space.exists_specializes_pointsMap_eq_of_isEtale`: if `x' ⤳ x` and the affine
  étale charts of `X` have finite fibres over `x'`, then every point of `U` over `x` is a
  specialization of a point over `x'`
* `AlgebraicGeometry.Space.exists_relationChart_of_diagonalRepresentable`: `U ×_X U` is a scheme
  with étale projections

## References

* [Stacks Project, Tag 03IM](https://stacks.math.columbia.edu/tag/03IM)
* [Stacks Project, Tag 03K2](https://stacks.math.columbia.edu/tag/03K2)
* [Stacks Project, Tag 03K5](https://stacks.math.columbia.edu/tag/03K5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The relation of an étale chart, as an object of the site -/

/-- For an étale chart `U ⟶ X` of an algebraic space there are a scheme `R` over `S` and étale
morphisms `t, s : R ⟶ U` with equal composites to `X`, such that every pair of points of `U` with
the same image in `X` is the pair of images of a point of `R`. -/
theorem exists_relationChart_of_diagonalRepresentable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    ∃ (R : BigFppfOver B S hS) (t s : R ⟶ U),
      Etale ((BigFppfOver.toScheme B S hS).map t) ∧
      Etale ((BigFppfOver.toScheme B S hS).map s) ∧
      yoneda.map t ≫ φ = yoneda.map s ≫ φ ∧
      ∀ a b : points B S hS (yoneda.obj U),
        pointsMap B S hS (yoneda.obj U) φ a = pointsMap B S hS (yoneda.obj U) φ b →
        ∃ r : points B S hS (yoneda.obj R),
          pointsMap B S hS (yoneda.obj R) (yoneda.map t) r = a ∧
          pointsMap B S hS (yoneda.obj R) (yoneda.map s) r = b := by
  have hrep : yoneda.relativelyRepresentable φ :=
    (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := X)).1
      hX.diagonal_representable φ
  refine ⟨hrep.pullback φ, hrep.fst' φ, hrep.snd φ, ?_, hφ.property_snd φ,
    (hrep.isPullback' φ).w, fun a b hab ↦ ?_⟩
  · exact hφ.property φ (yoneda.map (hrep.snd φ)) (hrep.fst' φ) (hrep.isPullback' φ).flip
  · exact exists_points_of_isPullback B S hS (hrep.isPullback' φ) a b hab

/-! ### Specializations along étale and flat morphisms -/

/-- Let `V ⟶ U` be étale. Two points of `V` with the same image in `U`, one a specialization of the
other, are equal. -/
theorem eq_of_specializes_of_pointsMap_yonedaMap_eq {V U : BigFppfOver B S hS} (j : V ⟶ U)
    (hj : Etale ((BigFppfOver.toScheme B S hS).map j))
    (a b : points B S hS (yoneda.obj V))
    (hab : pointsMap B S hS (yoneda.obj V) (yoneda.map j) a =
      pointsMap B S hS (yoneda.obj V) (yoneda.map j) b)
    (hs : b ⤳ a) : a = b := by
  let f := (BigFppfOver.toScheme B S hS).map j
  let e := schemePointsHomeomorph B S hS V
  have hab' : f (e b) = f (e a) := by
    simp only [f, e, schemePointsHomeomorph_apply, ← pointsToScheme_pointsMap_yoneda, hab]
  have _ : LocallyQuasiFinite f := (locallyQuasiFinite_of_etale f).2
  have _ : DiscreteTopology (f ⁻¹' {f (e a)}) :=
    (Scheme.Hom.isDiscrete_preimage_singleton f (f (e a))).to_subtype
  have hs' : (⟨e b, hab'⟩ : f ⁻¹' {f (e a)}) ⤳ ⟨e a, rfl⟩ :=
    (subtype_specializes_iff _ _).2 (hs.map e.continuous)
  exact (e.injective (congrArg Subtype.val (specializes_iff_eq.1 hs'))).symm

/-- Generalizations lift along a flat morphism `t : R ⟶ U`: if `t(r) = w` and `w' ⤳ w`, then
`t(r') = w'` for some `r' ⤳ r`. -/
theorem exists_specializes_pointsMap_yonedaMap_eq {R U : BigFppfOver B S hS} (t : R ⟶ U)
    (ht : Flat ((BigFppfOver.toScheme B S hS).map t))
    (r : points B S hS (yoneda.obj R)) {w w' : points B S hS (yoneda.obj U)}
    (hrt : pointsMap B S hS (yoneda.obj R) (yoneda.map t) r = w) (hs : w' ⤳ w) :
    ∃ r' : points B S hS (yoneda.obj R), r' ⤳ r ∧
      pointsMap B S hS (yoneda.obj R) (yoneda.map t) r' = w' := by
  set eR := schemePointsHomeomorph B S hS R with heR
  set eU := schemePointsHomeomorph B S hS U with heU
  set g := (BigFppfOver.toScheme B S hS).map t with hg
  have hnat : ∀ z : points B S hS (yoneda.obj R),
      eU (pointsMap B S hS (yoneda.obj R) (yoneda.map t) z) = g (eR z) :=
    fun z ↦ pointsToScheme_pointsMap_yoneda B S hS t z
  have hbase : g (eR r) = eU w := by rw [← hnat r, hrt]
  have hFlat : Flat g := ht
  have hspec : eU w' ⤳ g (eR r) := by rw [hbase]; exact hs.map eU.continuous
  obtain ⟨d, hdr, hdt⟩ := Flat.generalizingMap g hspec
  refine ⟨eR.symm d, ?_, ?_⟩
  · have := hdr.map eR.symm.continuous
    rwa [Homeomorph.symm_apply_apply] at this
  · refine eU.injective ?_
    rw [hnat, Homeomorph.apply_symm_apply, hdt]

/-! ### Specializations in a fibre -/

/-- Let `s, t : R → U` be maps to a Kolmogorov space such that `s` is continuous, generalizations
lift along `t`, and points of a fibre of `s` have no proper specializations in it. If `s(r₀)` is a
proper generalization of `t(r₀)`, then there is a sequence `rₙ` with `t(rₙ₊₁) = s(rₙ)` for which the
points `t(rₙ)` are distinct and each is a specialization of the next. -/
private theorem exists_seq_injective_of_specializes {R U : Type*} [TopologicalSpace R]
    [TopologicalSpace U] [T0Space U] {s t : R → U} (hs : Continuous s) (ht : GeneralizingMap t)
    (hfib : ∀ a b, s a = s b → b ⤳ a → a = b) {r₀ : R} (h₀ : s r₀ ⤳ t r₀) (hne : s r₀ ≠ t r₀) :
    ∃ r : ℕ → R, r 0 = r₀ ∧ (∀ n, t (r (n + 1)) = s (r n)) ∧ (∀ n, t (r (n + 1)) ⤳ t (r n)) ∧
      Function.Injective fun n ↦ t (r n) := by
  have hstep : ∀ r : {r // s r ⤳ t r}, ∃ r' : {r // s r ⤳ t r}, t r'.1 = s r.1 ∧ r'.1 ⤳ r.1 := by
    intro r
    obtain ⟨r', hr', ht'⟩ := ht r.2
    exact ⟨⟨r', by rw [ht']; exact hr'.map hs⟩, ht', hr'⟩
  choose next hnext using hstep
  let r (n : ℕ) := next^[n] ⟨r₀, h₀⟩
  have hr (n : ℕ) : r (n + 1) = next (r n) := Function.iterate_succ_apply' next n _
  have hsucc (n : ℕ) : t (r (n + 1)).1 = s (r n).1 := by rw [hr, (hnext _).1]
  have hdesc (n : ℕ) : t (r (n + 1)).1 ⤳ t (r n).1 := by rw [hsucc]; exact (r n).2
  have hne' (n : ℕ) : t (r (n + 1)).1 ≠ t (r n).1 := by
    induction n with
    | zero => rw [hsucc]; exact hne
    | succ n ih =>
      rw [hsucc (n + 1), hsucc n]
      intro h
      have hspec : (r (n + 1)).1 ⤳ (r n).1 := by rw [hr]; exact (hnext _).2
      exact ih (by rw [hfib _ _ h.symm hspec])
  have hchain {m n : ℕ} (h : m ≤ n) : t (r n).1 ⤳ t (r m).1 :=
    Nat.le_induction specializes_rfl (fun k _ ih ↦ (hdesc k).trans ih) n h
  refine ⟨fun n ↦ (r n).1, rfl, hsucc, hdesc, ?_⟩
  have hlt {m n : ℕ} (h : m < n) : t (r m).1 ≠ t (r n).1 := fun heq ↦
    hne' m ((hdesc m).antisymm (by rw [heq]; exact hchain h)).eq
  intro m n h
  rcases lt_trichotomy m n with hmn | hmn | hmn
  exacts [absurd h (hlt hmn), hmn, absurd h.symm (hlt hmn)]

private theorem eq_of_specializes_of_pointsMap_eq_aux {B : BigFppfSite} {S : Scheme}
    (hS : B.Contains S) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {x : points B S hS X}
    (hfinite : ∀ (V : BigFppfOver B S hS),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
        ∀ (ψ : yoneda.obj V ⟶ X),
          (MorphismProperty.inverseImage (@Etale) (BigFppfOver.toScheme B S hS)).presheaf ψ →
            (pointsMap B S hS (yoneda.obj V) ψ ⁻¹' {x}).Finite) {U : BigFppfOver B S hS}
    {φ : yoneda.obj U ⟶ X}
    (hφ : (MorphismProperty.inverseImage (@Etale) (BigFppfOver.toScheme B S hS)).presheaf φ)
    {R : BigFppfOver B S hS} {t s : R ⟶ U} (hrel : yoneda.map t ≫ φ = yoneda.map s ≫ φ)
    {r₀ : points B S hS (yoneda.obj R)}
    (hu : pointsMap B S hS (yoneda.obj U) φ (pointsMap B S hS (yoneda.obj R) (yoneda.map t) r₀) = x)
    {r : ℕ → points B S hS (yoneda.obj R)} (hr0 : r 0 = r₀) (hrt : ∀ (n : ℕ),
      pointsMap B S hS (yoneda.obj R) (yoneda.map t) (r (n + 1)) =
        pointsMap B S hS (yoneda.obj R) (yoneda.map s) (r n)) (hdesc : ∀ (n : ℕ),
      pointsMap B S hS (yoneda.obj R) (yoneda.map t) (r (n + 1)) ⤳
        pointsMap B S hS (yoneda.obj R) (yoneda.map t) (r n))
    (hinj : Function.Injective fun (n : ℕ) ↦ pointsMap B S hS (yoneda.obj R) (yoneda.map t) (r n))
    {V : BigFppfOver B S hS} {j : V ⟶ U} {v : points B S hS (yoneda.obj V)}
    [hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    (hj : (MorphismProperty.inverseImage (@Etale) (BigFppfOver.toScheme B S hS)).presheaf
      (yoneda.map j)) (hjv : pointsMap B S hS (yoneda.obj V) (yoneda.map j) v =
      pointsMap B S hS (yoneda.obj R) (yoneda.map t) (r 0)) :
    False := by
  have hrange (n : ℕ) : pointsMap B S hS (yoneda.obj R) (yoneda.map t) (r n) ∈
      Set.range (pointsMap B S hS (yoneda.obj V) (yoneda.map j)) := by
    induction n with
    | zero => exact ⟨v, hjv⟩
    | succ n ih =>
      exact (hdesc n).mem_open (isOpenMap_pointsMap_of_presheafEtale B S hS _ hj).isOpen_range ih
  have himage (n : ℕ) : pointsMap B S hS (yoneda.obj U) φ
      (pointsMap B S hS (yoneda.obj R) (yoneda.map t) (r n)) = x := by
    induction n with
    | zero => rw [hr0, hu]
    | succ n ih => rw [hrt, ← pointsMap_apply_comm B S hS hrel, ih]
  choose w hw using hrange
  refine (Set.infinite_range_of_injective (f := w) fun m n h ↦ hinj ?_).not_finite
    ((hfinite V hV _ (etale_comp_of_scheme B S hS j φ
      ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      @AlgebraicGeometry.Etale.{u} j).1 hj) hφ)).subset ?_)
  · simpa only [hw] using congrArg (pointsMap B S hS (yoneda.obj V) (yoneda.map j)) h
  · rintro _ ⟨n, rfl⟩
    rw [Set.mem_preimage, pointsMap_comp_apply, hw, himage, Set.mem_singleton_iff]

/-- Let `x` be a point of an algebraic space `X` such that every étale chart by an affine scheme has
a finite fibre over `x`. If two points `u` and `u'` of an étale chart of `X` lie over `x` and `u` is
a specialization of `u'`, then `u = u'` ([Stacks, Tag 03IM]). -/
@[stacks 03IM]
theorem eq_of_specializes_of_pointsMap_eq {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (x : points B S hS X)
    (hfinite : ∀ V : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∀ ψ : yoneda.obj V ⟶ X, (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf ψ →
      (pointsMap B S hS (yoneda.obj V) ψ ⁻¹' {x}).Finite)
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (u u' : points B S hS (yoneda.obj U))
    (hu : pointsMap B S hS (yoneda.obj U) φ u = x)
    (hu' : pointsMap B S hS (yoneda.obj U) φ u' = x)
    (hs : u' ⤳ u) : u = u' := by
  by_contra hne
  obtain ⟨R, t, s, ht, hsEt, hrel, hpair⟩ :=
    exists_relationChart_of_diagonalRepresentable B S hS hX U φ hφ
  obtain ⟨r₀, rfl, rfl⟩ := hpair u u' (hu.trans hu'.symm)
  have _ : T0Space (points B S hS (yoneda.obj U)) :=
    (schemePointsHomeomorph B S hS U).symm.t0Space
  obtain ⟨r, hr0, hrt, hdesc, hinj⟩ := exists_seq_injective_of_specializes
    (continuous_pointsMap B S hS (yoneda.map s))
    (fun r w h ↦ exists_specializes_pointsMap_yonedaMap_eq B S hS t inferInstance r rfl h)
    (fun a b ↦ eq_of_specializes_of_pointsMap_yonedaMap_eq B S hS s hsEt a b) hs (Ne.symm hne)
  obtain ⟨V, j, v, hV, hj, hjv⟩ := exists_isAffine_etaleChart_pointsMap_eq B S hS U
    (pointsMap B S hS (yoneda.obj R) (yoneda.map t) (r 0))
  exact eq_of_specializes_of_pointsMap_eq_aux (B := B) (S := S) (X := X) (x := x) (U := U)
      (φ := φ) (R := R) (t := t) (s := s) (r₀ := r₀) (r := r) (V := V) (j := j) (v := v)
      hS hfinite hφ hrel hu hr0 hrt hdesc hinj hj hjv

/-- Let `X` be an algebraic space whose étale charts by affine schemes have finite fibres, for
example a decent one. Two points of an étale chart of `X` with the same image in `X`, one a
specialization of the other, are equal ([Stacks, Tag 03K5]). -/
@[stacks 03K5]
theorem eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdecent : HasFiniteChartFibersAtEveryPoint B S hS X)
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (u u' : points B S hS (yoneda.obj U))
    (huu' : pointsMap B S hS (yoneda.obj U) φ u = pointsMap B S hS (yoneda.obj U) φ u')
    (hs : u' ⤳ u) : u = u' :=
  eq_of_specializes_of_pointsMap_eq B S hS hX _
    (hdecent (pointsMap B S hS (yoneda.obj U) φ u)) U φ hφ u u' rfl huu'.symm hs

/-! ### Lifting specializations -/

/-- Let `f` be an open map and let `x' ⤳ x` be points of its target such that the fibre over `x'` is
finite. Every point over `x` is a specialization of a point over `x'`. -/
private theorem exists_specializes_of_isOpenMap {U X : Type*} [TopologicalSpace U]
    [TopologicalSpace X] {f : U → X} (hf : IsOpenMap f) {x' : X} {u : U} (hs : x' ⤳ f u)
    (hfin : (f ⁻¹' {x'}).Finite) : ∃ u', u' ⤳ u ∧ f u' = x' := by
  by_contra h
  have hclosed : IsClosed (⋃ a ∈ f ⁻¹' {x'}, closure {a}) :=
    hfin.isClosed_biUnion fun a _ ↦ isClosed_closure
  have hu : u ∈ (⋃ a ∈ f ⁻¹' {x'}, closure {a})ᶜ := by
    rw [Set.mem_compl_iff, Set.mem_iUnion₂]
    exact fun ⟨a, ha, hau⟩ ↦ h ⟨a, specializes_iff_mem_closure.2 hau, ha⟩
  obtain ⟨a, ha, hax⟩ := hs.mem_open (hf _ hclosed.isOpen_compl) (Set.mem_image_of_mem f hu)
  exact ha (Set.mem_biUnion hax (subset_closure rfl))

/-- Let `x' ⤳ x` be points of a presheaf `X` such that every étale chart by an affine scheme has a
finite fibre over `x'`. For every étale chart `U ⟶ X`, every point of `U` over `x` is a
specialization of a point over `x'` ([Stacks, Tag 03K2]). -/
@[stacks 03K2]
theorem exists_specializes_pointsMap_eq_of_isEtale
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {x x' : points B S hS X} (hs : x' ⤳ x)
    (hfinite : ∀ V : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∀ ψ : yoneda.obj V ⟶ X, (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf ψ →
      (pointsMap B S hS (yoneda.obj V) ψ ⁻¹' {x'}).Finite)
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ)
    (u : points B S hS (yoneda.obj U)) (hu : pointsMap B S hS (yoneda.obj U) φ u = x) :
    ∃ u' : points B S hS (yoneda.obj U), u' ⤳ u ∧
      pointsMap B S hS (yoneda.obj U) φ u' = x' := by
  obtain ⟨V, j, v, hV, hj, rfl⟩ := exists_isAffine_etaleChart_pointsMap_eq B S hS U u
  have hψ := etale_comp_of_scheme B S hS j φ
    ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    @AlgebraicGeometry.Etale.{u} j).1 hj) hφ
  rw [← hu, ← pointsMap_comp_apply] at hs
  obtain ⟨v', hv', rfl⟩ := exists_specializes_of_isOpenMap
    (isOpenMap_pointsMap_of_presheafEtale B S hS _ hψ) hs (hfinite V hV _ hψ)
  exact ⟨_, hv'.map (continuous_pointsMap B S hS (yoneda.map j)),
    (pointsMap_comp_apply B S hS _ _ v').symm⟩

end AlgebraicGeometry.Space

end
