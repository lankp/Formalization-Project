/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FiniteOverSmoothAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.EtaleLocalStructure

/-!
# Morphisms of finite type are étale locally finite over smooth affine schemes

Let `f : X ⟶ S` be locally of finite type and let `x` be a point of `X`. The elementary étale
neighbourhoods of `x` and `f x` over which `f` is a finite morphism followed by a smooth morphism
with geometrically integral fibres (Tag 057K) can be chosen affine, together with the smooth scheme.

## Main results

* `AlgebraicGeometry.exists_finite_over_smooth_affine`: étale locally a morphism locally of finite
  type is finite over a smooth one, with affine schemes ([Stacks, Tag 057L]).

## References

* [Stacks Project, Lemma 37.47.3 (Tag 057L)](https://stacks.math.columbia.edu/tag/057L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An open subscheme `U` of a geometrically integral `X` over `S` which surjects onto `S` is
geometrically integral over `S`. -/
private lemma geometricallyIntegral_comp_of_isOpenImmersion {U X S : Scheme.{u}} (i : U ⟶ X)
    (g : X ⟶ S) [IsOpenImmersion i] [GeometricallyIntegral g] [Surjective (i ≫ g)] :
    GeometricallyIntegral (i ≫ g) := by
  rw [GeometricallyIntegral.eq_geometrically]
  intro K _ y Z fst snd hpb
  let j : pullback (i ≫ g) y ⟶ pullback g y :=
    pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : Surjective (pullback.snd (i ≫ g) y) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (i ≫ g) y) ‹_›
  have : Nonempty ↥(pullback (i ≫ g) y) := (pullback.snd (i ≫ g) y).surjective.nonempty
  have : IsIntegral (pullback g y) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback _ _)
  exact (isIntegral_of_isOpenImmersion j).of_isIso hpb.isoPullback.inv

/-- Let `h : Y ⟶ V` be an open morphism and `y` a point of `Y`. There are affine opens `F` of `Y`
containing `y` and `C` of `V` such that `h` maps `F` onto `C`. -/
private lemma exists_isAffineOpen_image_eq {Y V : Scheme.{u}} (h : Y ⟶ V) (hh : IsOpenMap h)
    (y : Y) : ∃ (F : Y.Opens) (C : V.Opens), IsAffineOpen F ∧ IsAffineOpen C ∧ y ∈ F ∧
      F ≤ h ⁻¹ᵁ C ∧ (C : Set V) ⊆ h '' F := by
  obtain ⟨A, hA, hyA, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : V.Opens)) (x := h y) trivial
  obtain ⟨B, hB, hyB, hBA⟩ := exists_isAffineOpen_mem_and_subset (U := h ⁻¹ᵁ A) (x := y) hyA
  obtain ⟨r, hr, hyr⟩ := hA.exists_basicOpen_le (V := ⟨h '' B, hh _ B.isOpen⟩)
    ⟨h y, Set.mem_image_of_mem h hyB⟩ hyA
  have hF : Y.basicOpen (h.appLE A B hBA r) = B ⊓ h ⁻¹ᵁ V.basicOpen r := Scheme.basicOpen_appLE ..
  refine ⟨B ⊓ h ⁻¹ᵁ V.basicOpen r, V.basicOpen r, hF ▸ hB.basicOpen _, hA.basicOpen r,
    ⟨hyB, hyr⟩, inf_le_right, fun c hc ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := hr hc
  exact ⟨b, ⟨hb, hc⟩, rfl⟩

/-- An open neighbourhood of the distinguished point of an étale neighbourhood, as an étale
neighbourhood. -/
private def EtaleNeighborhood.restrict {S : Scheme.{u}} {s : S} (U : EtaleNeighborhood S s)
    (O : U.scheme.Opens) (h : U.point ∈ O) : EtaleNeighborhood S s where
  scheme := O
  point := ⟨U.point, h⟩
  toBase := O.ι ≫ U.toBase
  map_point := U.map_point

private lemma EtaleNeighborhood.isElementary_restrict {S : Scheme.{u}} {s : S}
    {U : EtaleNeighborhood S s} (hU : U.IsElementary) (O : U.scheme.Opens) (h : U.point ∈ O) :
    (U.restrict O h).IsElementary :=
  (U.restrict O h).isElementary_iff.2 <|
    let p : O.toScheme := ⟨U.point, h⟩
    isIso_residueFieldMap_comp O.ι U.toBase p inferInstance (U.isElementary_iff.1 hU)

/-- Let `h` be geometrically integral, and let `F` be an open of its source with image the open `C`.
Then the morphism `F ⟶ C` is geometrically integral. -/
private theorem geometricallyIntegral_resLE {Y V : Scheme.{u}} (h : Y ⟶ V) [GeometricallyIntegral h]
    {F : Y.Opens} {C : V.Opens} (hFC : F ≤ h ⁻¹ᵁ C) (hCF : (C : Set V) ⊆ h '' F) :
    GeometricallyIntegral (h.resLE C F hFC) := by
  have : GeometricallyIntegral (h ∣_ C) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict h C).flip ‹_›
  have hcomp : Y.homOfLE hFC ≫ h ∣_ C = h.resLE C F hFC := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.map_resLE]
  have : Surjective (Y.homOfLE hFC ≫ h ∣_ C) := hcomp ▸ ⟨fun c ↦ by
    obtain ⟨y, hy, hyc⟩ := hCF c.2
    exact ⟨⟨y, hy⟩, C.ι.injective (congr($(h.resLE_comp_ι hFC) ⟨y, hy⟩).trans hyc)⟩⟩
  exact hcomp ▸ geometricallyIntegral_comp_of_isOpenImmersion _ _

/-- A purely transcendental extension of residue fields stays one when source and target are
replaced by open subschemes. -/
private theorem purelyTranscendental_residueField_resLE {Y V : Scheme.{u}} (h : Y ⟶ V)
    {F : Y.Opens} {C : V.Opens} (hFC : F ≤ h ⁻¹ᵁ C) (y' : F.toScheme) (c : C.toScheme) {y : Y}
    {v : V} (hy : F.ι y' = y) (hc : C.ι c = v) (hh : h y = v)
    (hpt : letI : Algebra (V.residueField v) (Y.residueField y) :=
        ((V.residueFieldCongr hh).inv ≫ h.residueFieldMap y).hom.toAlgebra
      PurelyTranscendental (V.residueField v) (Y.residueField y)) :
    ∃ heq : h.resLE C F hFC y' = c,
      letI : Algebra (C.toScheme.residueField c) (F.toScheme.residueField y') :=
        ((C.toScheme.residueFieldCongr heq).inv ≫
          (h.resLE C F hFC).residueFieldMap y').hom.toAlgebra
      PurelyTranscendental (C.toScheme.residueField c) (F.toScheme.residueField y') :=
  have heq : h.resLE C F hFC y' = c := C.ι.injective <|
    congr($(h.resLE_comp_ι hFC) y').trans ((congrArg h hy).trans (hh.trans hc.symm))
  ⟨heq, purelyTranscendental_residueField_of_square h _ F.ι C.ι (h.resLE_comp_ι hFC).symm y' y c v
    hy hc hh heq hpt⟩

/-- The finite-over-smooth local structure of a locally finite-type morphism can be obtained with
all three new schemes affine. -/
@[stacks 057L]
theorem exists_finite_over_smooth_affine {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (x : X) :
    ∃ (n : ℕ) (_ : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n)
      (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x))
      (Y : Scheme.{u}) (h : Y ⟶ V.scheme) (π : U.scheme ⟶ Y),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = π ≫ h ≫ V.toBase) ∧
        SmoothOfRelativeDimension n h ∧
        (∀ s' : V.scheme, GeometricallyIntegral (h.fiberToSpecResidueField s')) ∧
        IsFinite π ∧ (∀ z : U.scheme, π z = π U.point ↔ z = U.point) ∧
        (∃ heq : h (π U.point) = V.point,
          letI : Algebra (V.scheme.residueField V.point) (Y.residueField (π U.point)) :=
            ((V.scheme.residueFieldCongr heq).inv ≫ h.residueFieldMap (π U.point)).hom.toAlgebra
          PurelyTranscendental (V.scheme.residueField V.point)
            (Y.residueField (π U.point))) ∧
        (LocallyOfFinitePresentation f → FinitePresentation π) ∧
        IsAffine V.scheme ∧ IsAffine Y ∧ IsAffine U.scheme := by
  obtain ⟨n, hn, U₀, V₀, Y₀, h₀, π₀, hU₀, hV₀, hcomm₀, _, hfib₀, _, huniq₀, ⟨heq₀, htrans₀⟩,
    hfp₀⟩ := exists_finite_over_smooth f x
  have : Smooth h₀ := SmoothOfRelativeDimension.smooth n h₀
  obtain ⟨F, C, hF, hC, hyF, hFC, hCF⟩ :=
    exists_isAffineOpen_image_eq h₀ h₀.isOpenMap (π₀ U₀.point)
  let U := U₀.restrict (π₀ ⁻¹ᵁ F) hyF
  let V := V₀.restrict C (heq₀ ▸ hFC hyF)
  let π : (π₀ ⁻¹ᵁ F).toScheme ⟶ F := π₀ ∣_ F
  let h : F.toScheme ⟶ C := h₀.resLE C F hFC
  let p : (π₀ ⁻¹ᵁ F).toScheme := ⟨U₀.point, hyF⟩
  have hπ (z) : F.ι (π z) = π₀ z.1 := morphismRestrict_base_coe π₀ F z
  have : GeometricallyIntegral h₀ :=
    (GeometricallyIntegral.iff_geometricallyIntegral_fiber h₀).2 hfib₀
  refine ⟨n, hn, U, V, F, h, π, EtaleNeighborhood.isElementary_restrict hU₀ _ _,
    EtaleNeighborhood.isElementary_restrict hV₀ _ _, ?_,
    smoothOfRelativeDimension_resLE n hFC,
    (GeometricallyIntegral.iff_geometricallyIntegral_fiber h).1
      (geometricallyIntegral_resLE h₀ hFC hCF), inferInstanceAs (IsFinite (π₀ ∣_ F)),
    fun z ↦ ?_, purelyTranscendental_residueField_resLE h₀ hFC (π p) ⟨V₀.point, heq₀ ▸ hFC hyF⟩
      (hπ p) rfl heq₀ htrans₀, fun hf ↦ ?_, hC, hF, hF.preimage π₀⟩
  · change ((π₀ ⁻¹ᵁ F).ι ≫ U₀.toBase) ≫ f = π₀ ∣_ F ≫ h ≫ C.ι ≫ V₀.toBase
    rw [h₀.resLE_comp_ι_assoc hFC, morphismRestrict_ι_assoc, Category.assoc, hcomm₀]
  · refine Iff.trans ?_ ((huniq₀ z.1).trans (Subtype.ext_iff (a2 := p)).symm)
    rw [← hπ z, ← hπ p]
    exact Subtype.ext_iff
  · have := (hfp₀ hf).locallyOfFinitePresentation
    exact (⟨inferInstance, inferInstance, inferInstance⟩ : FinitePresentation (π₀ ∣_ F))

end AlgebraicGeometry
