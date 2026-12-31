/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/ValuativeLifts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.Valuative.DenseRange

/-!
# Valuative criteria for compactifications

## Main results

* `DCAG.Compactification.valuativeLift_of_chosen_proper_limit_to_common_model`: a morphism from the
  spectrum of a valuation ring to a scheme `Y`, with closed point in an open `T` of `Y`, gives one
  to every scheme that contains a proper modification of a scheme containing `T`.
* `DCAG.Compactification.valuative_pair_not_in_disjoint_image_boundaries`: two morphisms from the
  spectrum of a valuation ring to `X₁` and `X₂` that agree over `S` and factor generically through
  `Z ⟶ X₁ ×_S X₂` do not both map the closed point to sets whose inverse images in the image of `Z`
  are disjoint.
* `DCAG.Compactification.exists_compactification_of_valuative_ambient`: let `U` be an open subscheme
  of a scheme `W` separated and of finite type over a Noetherian scheme `S`, and `A ⟶ U` dense. If
  the valuative criterion for `W` holds for generic points in `A`, then `U` has a compactification
  over `S`.

## References

* [Stacks Project, Tag 0894](https://stacks.math.columbia.edu/tag/0894)
* [Stacks Project, Tag 0BX5](https://stacks.math.columbia.edu/tag/0BX5)
* [Stacks Project, Tag 0F40](https://stacks.math.columbia.edu/tag/0F40)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Compactification

/-- A morphism from the spectrum of a local ring factors through every open that contains the image
of the closed point. -/
theorem valuativeMap_lift_open_of_closedPoint_mem
    {X : Scheme.{u}} {R : Type u} [CommRing R] [IsLocalRing R]
    (U : X.Opens) (h : Spec (.of R) ⟶ X)
    (hx : h.base (IsLocalRing.closedPoint R) ∈ U) :
    ∃ k : Spec (.of R) ⟶ U.toScheme, k ≫ U.ι = h := by
  have hrange : Set.range h.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ (h ⁻¹ᵁ U : (Spec (.of R)).Opens) := by
      rw [Scheme.preimage_eq_top_of_closedPoint_mem h hx]
      trivial
    exact ⟨⟨h.base y, hy⟩, rfl⟩
  exact ⟨IsOpenImmersion.lift U.ι h hrange, IsOpenImmersion.lift_fac _ _ _⟩

/-- A valuative square over a proper morphism has a lift. -/
theorem nonempty_liftStruct_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (E : ValuativeCommSq f) : Nonempty E.commSq.LiftStruct := by
  have hf : IsProper f := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hf
  exact ⟨(hf.1.1.1 E).some.default⟩

/-- Let `b : X' ⟶ X` be proper and `j : X' ⟶ W` a morphism over `S`, compatible with morphisms from
`U` to all three.  A valuative square for `W` with generic point in `U` has a lift if the generic
point extends to a morphism to `X`. -/
theorem valuativeLift_of_proper_common_chart
    {S U X X' W : Scheme.{u}} (fX : X ⟶ S) (fW : W ⟶ S)
    (u : U ⟶ X) (v : U ⟶ W) (v' : U ⟶ X')
    (b : X' ⟶ X) (j : X' ⟶ W) [IsProper b]
    (hvb : v' ≫ b = u) (hvj : v' ≫ j = v)
    (hbf : b ≫ fX = j ≫ fW)
    (D : ValuativeCommSq fW) (g : Spec (.of D.K) ⟶ U)
    (hg : g ≫ v = D.i₁)
    (hX : Spec (.of D.R) ⟶ X)
    (hXgeneric : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ hX = g ≫ u)
    (hXbase : hX ≫ fX = D.i₂) :
    Nonempty D.commSq.LiftStruct := by
  let E : ValuativeCommSq b := {
    R := D.R
    K := D.K
    i₁ := g ≫ v'
    i₂ := hX
    commSq := ⟨by
      calc
        (g ≫ v') ≫ b = g ≫ u := by
          simpa only [Category.assoc] using congrArg (g ≫ ·) hvb
        _ = Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ hX :=
          hXgeneric.symm⟩ }
  obtain ⟨l⟩ := nonempty_liftStruct_of_isProper b E
  refine ⟨{
    l := l.l ≫ j
    fac_left := ?_
    fac_right := ?_ }⟩
  · calc
      Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ (l.l ≫ j) =
          (g ≫ v') ≫ j := by
            simpa [E, Category.assoc] using congrArg (· ≫ j) l.fac_left
      _ = g ≫ v := by
        simpa only [Category.assoc] using congrArg (g ≫ ·) hvj
      _ = D.i₁ := hg
  · calc
      (l.l ≫ j) ≫ fW = l.l ≫ (b ≫ fX) := by simp only [Category.assoc, hbf]
      _ = hX ≫ fX := by
        simpa only [Category.assoc] using congrArg (· ≫ fX) l.fac_right
      _ = D.i₂ := hXbase

/-- Let `T` be an open of `Y` with a morphism to `X`, `b : X' ⟶ X` proper and `j : X' ⟶ W`, all over
`S` and compatible with morphisms from `U`.  A valuative square for `W` with generic point in `U`
has a lift if the generic point extends to a morphism to `Y` that maps the closed point to `T`. -/
theorem valuativeLift_of_chosen_proper_limit_to_common_model
    {S U Y X X' W : Scheme.{u}}
    (Q : Y ⟶ S) (fX : X ⟶ S) (fW : W ⟶ S)
    (T : Y.Opens) (t : T.toScheme ⟶ X)
    (u : U ⟶ X) (v : U ⟶ W) (v' : U ⟶ X')
    (b : X' ⟶ X) (j : X' ⟶ W)
    [IsProper b]
    (ht : t ≫ fX = T.ι ≫ Q)
    (hvb : v' ≫ b = u) (hvj : v' ≫ j = v)
    (hbf : b ≫ fX = j ≫ fW)
    (D : ValuativeCommSq fW) (g : Spec (.of D.K) ⟶ U)
    (hg : g ≫ v = D.i₁)
    (k : Spec (.of D.K) ⟶ T.toScheme) (hk : k ≫ t = g ≫ u)
    (h : Spec (.of D.R) ⟶ Y)
    (hgeneric : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h =
      k ≫ T.ι)
    (hbase : h ≫ Q = D.i₂)
    (hclosed : h.base (IsLocalRing.closedPoint D.R) ∈ T) :
    Nonempty D.commSq.LiftStruct := by
  obtain ⟨hT, hhT⟩ := valuativeMap_lift_open_of_closedPoint_mem T h hclosed
  have hTgeneric : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ hT = k :=
    (cancel_mono T.ι).1 (by rw [Category.assoc, hhT, hgeneric])
  exact valuativeLift_of_proper_common_chart fX fW u v v' b j
    hvb hvj hbf D g hg (hT ≫ t)
    (by rw [← Category.assoc, hTgeneric, hk])
    (by rw [Category.assoc, ht, ← Category.assoc, hhT, hbase])

/-- Let `d : A ⟶ B` be scheme-theoretically dominant and `i : C ⟶ Z` a closed immersion.  A morphism
`B ⟶ Z` whose composite with `d` factors through `C` factors through `C`.  See also
[EGA, IV 11.10.1], [EGA, IV 20.3.8.7]. -/
theorem exists_factor_closedImmersion_of_schemeTheoreticallyDominant
    {A B C Z : Scheme.{u}} (d : A ⟶ B) (h : B ⟶ Z) (i : C ⟶ Z)
    [IsSchemeTheoreticallyDominant d] [IsClosedImmersion i]
    (g : A ⟶ C) (hg : g ≫ i = d ≫ h) :
    ∃ k : B ⟶ C, k ≫ i = h := by
  have hker : i.ker ≤ h.ker := by
    calc
      i.ker ≤ (g ≫ i).ker := g.le_ker_comp i
      _ = (d ≫ h).ker := by rw [hg]
      _ = d.ker.map h := Scheme.Hom.ker_comp d h
      _ = h.ker := by rw [d.ker_eq_bot, Scheme.IdealSheafData.map_bot]
  exact ⟨IsClosedImmersion.lift i h hker, IsClosedImmersion.lift_fac i h hker⟩

/-- The inclusion of the generic point of the spectrum of a valuation ring is scheme-theoretically
dominant. -/
theorem schemeTheoreticallyDominant_genericOfValuativeCommSq
    {X S : Scheme.{u}} (f : X ⟶ S) (D : ValuativeCommSq f) :
    IsSchemeTheoreticallyDominant
      (Spec.map (CommRingCat.ofHom (algebraMap D.R D.K))) := by
  let : CommRing D.R := D.commRing
  let : Field D.K := D.field
  let : ValuationRing D.R := D.valuationRing
  let : IsFractionRing D.R D.K := D.isFractionRing
  have hDominant : IsDominant
      (Spec.map (CommRingCat.ofHom (algebraMap D.R D.K))) := by
    apply isDominant_of_of_appTop_injective
    intro x y hxy
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of D.R)).hom).1
    apply FaithfulSMul.algebraMap_injective D.R D.K
    have h := congrArg (fun z => (Scheme.ΓSpecIso (.of D.K)).hom z) hxy
    have h1 :
        (((Spec.map (CommRingCat.ofHom (algebraMap D.R D.K))).appTop ≫
          (Scheme.ΓSpecIso (.of D.K)).hom) x) =
        (((Spec.map (CommRingCat.ofHom (algebraMap D.R D.K))).appTop ≫
          (Scheme.ΓSpecIso (.of D.K)).hom) y) := by
      simpa only [ConcreteCategory.comp_apply] using h
    rw [Scheme.ΓSpecIso_naturality] at h1
    simpa only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] using h1
  exact IsSchemeTheoreticallyDominant.of_isDominant _

/-- A morphism from the spectrum of a valuation ring factors through a closed immersion if its
restriction to the generic point does. -/
private theorem exists_factor_closedImmersion_of_valuativeCommSq
    {X S C Z : Scheme.{u}} (f : X ⟶ S) (D : ValuativeCommSq f) (i : C ⟶ Z)
    [IsClosedImmersion i] (h : Spec (.of D.R) ⟶ Z) (g : Spec (.of D.K) ⟶ C)
    (hg : g ≫ i = Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h) :
    ∃ k : Spec (.of D.R) ⟶ C, k ≫ i = h :=
  have := schemeTheoreticallyDominant_genericOfValuativeCommSq f D
  exists_factor_closedImmersion_of_schemeTheoreticallyDominant _ h i g hg

/-- A morphism from the spectrum of a valuation ring factors through the scheme-theoretic image of
`a` if its restriction to the generic point factors through `a`. -/
theorem valuative_map_factors_through_image
    {X S Z : Scheme.{u}} (f : X ⟶ S) (D : ValuativeCommSq f)
    (a : Z ⟶ X) (h : Spec (.of D.R) ⟶ X)
    (g : Spec (.of D.K) ⟶ Z)
    (hg : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h = g ≫ a) :
    ∃ k : Spec (.of D.R) ⟶ a.image, k ≫ a.imageι = h := by
  exact exists_factor_closedImmersion_of_valuativeCommSq f D a.imageι h (g ≫ a.toImage)
    (by rw [Category.assoc, Scheme.Hom.toImage_imageι, hg])

/-- Two morphisms from the spectrum of a valuation ring to `X₁` and `X₂` that agree over `S` give a
morphism to the scheme-theoretic image of `a : Z ⟶ X₁ ×_S X₂` if they factor generically through
`a`. -/
theorem valuative_pair_factors_through_image
    {S X₁ X₂ Z : Scheme.{u}} (Q₁ : X₁ ⟶ S) (Q₂ : X₂ ⟶ S)
    (a : Z ⟶ pullback Q₁ Q₂) (D : ValuativeCommSq Q₁)
    (g : Spec (.of D.K) ⟶ Z)
    (h₁ : Spec (.of D.R) ⟶ X₁) (h₂ : Spec (.of D.R) ⟶ X₂)
    (hbase : h₁ ≫ Q₁ = h₂ ≫ Q₂)
    (hgen₁ : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h₁ =
      g ≫ a ≫ pullback.fst Q₁ Q₂)
    (hgen₂ : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h₂ =
      g ≫ a ≫ pullback.snd Q₁ Q₂) :
    ∃ k : Spec (.of D.R) ⟶ a.image,
      k ≫ a.imageι = pullback.lift h₁ h₂ hbase := by
  have hg : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫
      pullback.lift h₁ h₂ hbase = g ≫ a := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst] using hgen₁
    · simpa only [Category.assoc, pullback.lift_snd] using hgen₂
  let D' : ValuativeCommSq (pullback.fst Q₁ Q₂) := {
    R := D.R
    K := D.K
    i₁ := g ≫ a
    i₂ := h₁
    commSq := ⟨hgen₁.symm⟩ }
  exact valuative_map_factors_through_image (pullback.fst Q₁ Q₂) D' a
    (pullback.lift h₁ h₂ hbase) g hg

/-- Let the inverse images of `B₁` and `B₂` in the scheme-theoretic image of `a : Z ⟶ X₁ ×_S X₂` be
disjoint.  Two morphisms from the spectrum of a valuation ring to `X₁` and `X₂` that agree over `S`
and factor generically through `a` do not map the closed point to `B₁` and `B₂`. -/
theorem valuative_pair_not_in_disjoint_image_boundaries
    {S X₁ X₂ Z : Scheme.{u}} (Q₁ : X₁ ⟶ S) (Q₂ : X₂ ⟶ S)
    (a : Z ⟶ pullback Q₁ Q₂) (B₁ : Set X₁) (B₂ : Set X₂)
    (hdisj : Disjoint
      ((a.imageι ≫ pullback.fst Q₁ Q₂).base ⁻¹' B₁)
      ((a.imageι ≫ pullback.snd Q₁ Q₂).base ⁻¹' B₂))
    (D : ValuativeCommSq Q₁) (g : Spec (.of D.K) ⟶ Z)
    (h₁ : Spec (.of D.R) ⟶ X₁) (h₂ : Spec (.of D.R) ⟶ X₂)
    (hbase : h₁ ≫ Q₁ = h₂ ≫ Q₂)
    (hgen₁ : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h₁ =
      g ≫ a ≫ pullback.fst Q₁ Q₂)
    (hgen₂ : Spec.map (CommRingCat.ofHom (algebraMap D.R D.K)) ≫ h₂ =
      g ≫ a ≫ pullback.snd Q₁ Q₂) :
    ¬(h₁.base (IsLocalRing.closedPoint D.R) ∈ B₁ ∧
      h₂.base (IsLocalRing.closedPoint D.R) ∈ B₂) := by
  obtain ⟨k, hk⟩ := valuative_pair_factors_through_image
    Q₁ Q₂ a D g h₁ h₂ hbase hgen₁ hgen₂
  rintro ⟨hbad₁, hbad₂⟩
  let x := k.base (IsLocalRing.closedPoint D.R)
  have hx₁ : (a.imageι ≫ pullback.fst Q₁ Q₂).base x ∈ B₁ := by
    have h := congrArg (fun f : Spec (.of D.R) ⟶ pullback Q₁ Q₂ =>
      (f ≫ pullback.fst Q₁ Q₂).base (IsLocalRing.closedPoint D.R)) hk
    have hbad' : (pullback.lift h₁ h₂ hbase ≫ pullback.fst Q₁ Q₂).base
        (IsLocalRing.closedPoint D.R) ∈ B₁ := by
      simpa only [pullback.lift_fst] using hbad₁
    simpa only [Category.assoc] using h.symm ▸ hbad'
  have hx₂ : (a.imageι ≫ pullback.snd Q₁ Q₂).base x ∈ B₂ := by
    have h := congrArg (fun f : Spec (.of D.R) ⟶ pullback Q₁ Q₂ =>
      (f ≫ pullback.snd Q₁ Q₂).base (IsLocalRing.closedPoint D.R)) hk
    have hbad' : (pullback.lift h₁ h₂ hbase ≫ pullback.snd Q₁ Q₂).base
        (IsLocalRing.closedPoint D.R) ∈ B₂ := by
      simpa only [pullback.lift_snd] using hbad₂
    simpa only [Category.assoc] using h.symm ▸ hbad'
  exact Set.disjoint_left.mp hdisj hx₁ hx₂

/-- A quasi-compact open immersion into a scheme proper over `S` is a compactification. -/
private theorem exists_compactification_of_isProper
    {S U X : Scheme.{u}} (fU : U ⟶ S) (u : U ⟶ X) (f : X ⟶ S) (hcomm : u ≫ f = fU)
    [IsProper f] [IsOpenImmersion u] [QuasiCompact u] :
    ∃ j : AlgebraicGeometry.CompactificationOf (Over.mk fU), QuasiCompact j.immersion := by
  let a : Over.mk fU ⟶ Over.mk f := Over.homMk u hcomm
  have haOpen : IsOpenImmersion a.left := by change IsOpenImmersion u; infer_instance
  refine ⟨⟨StructuredArrow.mk a, ⟨haOpen, show IsProper f from inferInstance⟩⟩, ?_⟩
  simpa [a, AlgebraicGeometry.CompactificationOf.immersion] using
    (inferInstance : QuasiCompact u)

/-- Let `v : U ⟶ W`.  If the valuative criterion for `W` holds for generic points in `A`, then so it
does for the scheme-theoretic image of `v`. -/
private theorem nonempty_liftStruct_image {S A U W : Scheme.{u}} {d : A ⟶ U} {v : U ⟶ W} {F : W ⟶ S}
    (hF : ∀ (D : ValuativeCommSq F) (g : Spec (.of D.K) ⟶ A),
      g ≫ d ≫ v = D.i₁ → Nonempty D.commSq.LiftStruct)
    (D : ValuativeCommSq (v.imageι ≫ F)) (g : Spec (.of D.K) ⟶ A)
    (hg : g ≫ d ≫ v.toImage = D.i₁) : Nonempty D.commSq.LiftStruct := by
  let D' : ValuativeCommSq F :=
    { R := D.R, K := D.K, i₁ := D.i₁ ≫ v.imageι, i₂ := D.i₂
      commSq := ⟨by rw [Category.assoc, D.commSq.w]⟩ }
  obtain ⟨l⟩ := hF D' g (by simp [D', ← hg])
  obtain ⟨k, hk⟩ := exists_factor_closedImmersion_of_valuativeCommSq _ D v.imageι l.l D.i₁
    (by simpa [D'] using l.fac_left.symm)
  refine ⟨{ l := k, fac_left := ?_, fac_right := ?_ }⟩
  · rw [← cancel_mono v.imageι, Category.assoc, hk]
    exact l.fac_left
  · rw [reassoc_of% hk]
    exact l.fac_right

/-- Let `S` be Noetherian, `W` separated and of finite type over `S`, `U` an open subscheme of `W`
and `d : A ⟶ U` with dense image.  If every valuative square for `W` with generic point in `A` has a
lift, then `U` has a compactification over `S`. -/
theorem exists_compactification_of_valuative_ambient
    {S A U W : Scheme.{u}} [IsNoetherian S]
    (fU : U ⟶ S) (d : A ⟶ U) (v : U ⟶ W) (F : W ⟶ S)
    [LocallyOfFiniteType F] [QuasiCompact F] [IsSeparated F]
    [QuasiCompact fU] [QuasiCompact d] [IsOpenImmersion v]
    (hdense : DenseRange d)
    (hcomm : v ≫ F = fU)
    (hvaluative : ∀ (D : ValuativeCommSq F) (g : Spec (.of D.K) ⟶ A),
      g ≫ d ≫ v = D.i₁ → Nonempty D.commSq.LiftStruct) :
    ∃ j : AlgebraicGeometry.CompactificationOf (Over.mk fU),
      QuasiCompact j.immersion := by
  have : QuasiCompact (v ≫ F) := by rwa [hcomm]
  have : QuasiCompact v := QuasiCompact.of_comp v F
  have : IsOpenImmersion v.toImage := isOpenImmersion_toImage v (Or.inl inferInstance)
  have := LocallyOfFiniteType.isLocallyNoetherian F
  have := (quasiCompact_iff_compactSpace F).mp inferInstance
  have : IsNoetherian W := ⟨⟩
  have : QuasiCompact (v.toImage ≫ v.imageι) := by rwa [Scheme.Hom.toImage_imageι]
  have : QuasiCompact v.toImage := QuasiCompact.of_comp v.toImage v.imageι
  have hd : DenseRange (d ≫ v.toImage) := by
    simpa only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp]
      using v.toImage.denseRange.comp hdense v.toImage.continuous
  have : UniversallyClosed (v.imageι ≫ F) :=
    universallyClosed_of_unique_lift_of_denseRange (d ≫ v.toImage) _ hd fun D g hg ↦ by
      obtain ⟨l⟩ := nonempty_liftStruct_image hvaluative D g hg
      have := IsSeparated.valuativeCriterion (v.imageι ≫ F) D
      exact ⟨⟨⟨l⟩, fun x ↦ Subsingleton.elim x l⟩⟩
  have : IsProper (v.imageι ≫ F) := (isProper_iff _).2 ⟨inferInstance, inferInstance, inferInstance⟩
  exact exists_compactification_of_isProper fU v.toImage (v.imageι ≫ F)
    (by rw [Scheme.Hom.toImage_imageι_assoc, hcomm])

end DCAG.Compactification
