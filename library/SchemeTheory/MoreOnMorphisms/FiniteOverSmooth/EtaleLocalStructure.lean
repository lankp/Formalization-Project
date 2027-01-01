/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/EtaleLocalStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.FibreDimension
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.Main
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.SmoothFibreIrreducibleOpen
public import SchemeTheory.MoreOnMorphisms.Morphisms.Smooth.Normal

/-!
# Morphisms of finite type are étale locally finite over smooth families

Let `f : X ⟶ S` be locally of finite type and let `x` be a point of `X`. After elementary étale
neighbourhoods of `x` and of `f x`, the morphism `f` is the composition of a finite morphism `π`
with a smooth morphism `h`, whose relative dimension is the local dimension at `x` of the fibre and
whose fibres are geometrically integral. The distinguished point is the only point of its fibre
under `π`, and the residue field at its image is purely transcendental over the residue field of the
base point.

Tag 052E provides such a factorization except that the fibres of `h` need not be geometrically
integral. The connected component of the image of the distinguished point in its fibre under `h` is
geometrically connected, as the base field is algebraically closed in a residue field; it is smooth,
hence geometrically irreducible, and
`AlgebraicGeometry.exists_etaleNeighborhood_geometricallyIntegral` (Tag 057J) applies.

## Main results

* `AlgebraicGeometry.exists_finite_over_smooth`: étale locally near a point a morphism locally of
  finite type is finite over a smooth one with geometrically integral fibres ([Stacks, Tag 057K]).

## References

* [Stacks Project, Lemma 37.47.2 (Tag 057K)](https://stacks.math.columbia.edu/tag/057K)
* [Stacks Project, Lemma 37.47.1 (Tag 052E)](https://stacks.math.columbia.edu/tag/052E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IntermediateField

universe u

namespace AlgebraicGeometry

/-- Let `h` be smooth of relative dimension `n` and of finite presentation, and let `y` be a point
whose residue field is purely transcendental over that of its image `s`. After elementary étale
neighbourhoods of `y` and `s`, the morphism `h` has geometrically integral fibres. -/
private theorem exists_etaleNeighborhoods_geometricallyIntegral_of_finitePresentation
    {Y S : Scheme.{u}} (h : Y ⟶ S) (n : ℕ) [SmoothOfRelativeDimension n h]
    (hfp : FinitePresentation h) (y : Y) (s : S) (hs : h y = s)
    (hpt : letI : Algebra (S.residueField s) (Y.residueField y) :=
        ((S.residueFieldCongr hs).inv ≫ h.residueFieldMap y).hom.toAlgebra
      PurelyTranscendental (S.residueField s) (Y.residueField y)) :
    ∃ (V : EtaleNeighborhood S s) (W : EtaleNeighborhood Y y) (h' : W.scheme ⟶ V.scheme),
      V.IsElementary ∧ W.IsElementary ∧ W.toBase ≫ h = h' ≫ V.toBase ∧ h' W.point = V.point ∧
        SmoothOfRelativeDimension n h' ∧ GeometricallyIntegral h' := by
  have : Smooth h := SmoothOfRelativeDimension.smooth n h
  have : QuasiCompact h := hfp.quasiCompact
  subst hs
  let : Algebra (S.residueField (h y)) (Y.residueField y) :=
    ((S.residueFieldCongr rfl).inv ≫ h.residueFieldMap y).hom.toAlgebra
  have : PurelyTranscendental (S.residueField (h y)) (Y.residueField y) := hpt
  obtain ⟨T, hT, _⟩ := exists_geometricallyIrreducible_open_fibre_of_isAlgClosedIn h y
    (IsAlgClosedIn.of_purelyTranscendental _ _)
  obtain ⟨V, hV, -, W, -, hWGI, hWT⟩ :=
    exists_etaleNeighborhood_geometricallyIntegral h _ T hfp h.isNormal_of_smooth
  obtain ⟨w, hwY, hwV⟩ := Scheme.Pullback.exists_preimage_pullback y V.point V.map_point.symm
  have hwW : w ∈ W := by
    obtain ⟨z, rfl⟩ : w ∈ Set.range ((pullback.snd h V.toBase).fiberι V.point) :=
      ((pullback.snd h V.toBase).range_fiberι V.point).ge hwV
    exact (hWT z).2 ⟨_, hT, (h.fiberι_asFiber y).trans hwY.symm⟩
  let W' : EtaleNeighborhood Y y :=
    { scheme := W, point := ⟨w, hwW⟩, toBase := W.ι ≫ pullback.fst h V.toBase, map_point := hwY }
  refine ⟨V, W', W.ι ≫ pullback.snd h V.toBase, hV, (W'.isElementary_iff).2 ?_, ?_, hwV,
    SmoothOfRelativeDimension.etale_comp n W.ι _, hWGI⟩
  · let w' : W.toScheme := ⟨w, hwW⟩
    exact isIso_residueFieldMap_comp W.ι _ w' inferInstance
      (isIso_residueFieldMap_pullback_fst_of_right h V.toBase w
        ((V.toBase.isIso_residueFieldMap_congr hwV).2 (V.isElementary_iff.1 hV)))
  · change (W.ι ≫ pullback.fst h V.toBase) ≫ h = _
    rw [Category.assoc, Category.assoc, pullback.condition]

/-- The restriction of a morphism smooth of relative dimension `n` to open subschemes of the source
and the target is smooth of relative dimension `n`. -/
theorem smoothOfRelativeDimension_resLE {Y S : Scheme.{u}} {h : Y ⟶ S} (n : ℕ)
    [hsm : SmoothOfRelativeDimension n h] {A : S.Opens} {B : Y.Opens} (hBA : B ≤ h ⁻¹ᵁ A) :
    SmoothOfRelativeDimension n (h.resLE A B hBA) :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{u} n)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension.{u} n)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
  IsZariskiLocalAtSource.resLE (P := @SmoothOfRelativeDimension n) hBA hsm

/-- Let `h` be smooth of relative dimension `n`, and let `y` be a point whose residue field is
purely transcendental over that of its image `s`. After elementary étale neighbourhoods of `y` and
`s`, the morphism `h` has geometrically integral fibres. -/
private theorem exists_etaleNeighborhoods_geometricallyIntegral {Y S : Scheme.{u}} (h : Y ⟶ S)
    (n : ℕ) [hsm : SmoothOfRelativeDimension n h] (y : Y) (s : S) (hs : h y = s)
    (hpt : letI : Algebra (S.residueField s) (Y.residueField y) :=
        ((S.residueFieldCongr hs).inv ≫ h.residueFieldMap y).hom.toAlgebra
      PurelyTranscendental (S.residueField s) (Y.residueField y)) :
    ∃ (V : EtaleNeighborhood S s) (W : EtaleNeighborhood Y y) (h' : W.scheme ⟶ V.scheme),
      V.IsElementary ∧ W.IsElementary ∧ W.toBase ≫ h = h' ≫ V.toBase ∧ h' W.point = V.point ∧
        SmoothOfRelativeDimension n h' ∧ GeometricallyIntegral h' := by
  obtain ⟨A, hA, hsA, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (x := s) trivial
  obtain ⟨B, hB, hyB, hBA⟩ :=
    exists_isAffineOpen_mem_and_subset (U := h ⁻¹ᵁ A) (x := y) (show h y ∈ A from hs ▸ hsA)
  have : IsAffine A.toScheme := hA
  have : IsAffine B.toScheme := hB
  let k : B.toScheme ⟶ A.toScheme := h.resLE A B hBA
  have hk : B.ι ≫ h = k ≫ A.ι := (Scheme.Hom.resLE_comp_ι h hBA).symm
  have : SmoothOfRelativeDimension n k := smoothOfRelativeDimension_resLE n hBA
  have : Smooth k := SmoothOfRelativeDimension.smooth n k
  let a : A.toScheme := ⟨s, hsA⟩
  let b : B.toScheme := ⟨y, hyB⟩
  have hkb : k b = a := Subtype.ext ((Scheme.Hom.coe_resLE_apply h hBA b).trans hs)
  obtain ⟨V, W, h', hV, hW, hc, hpoint, hsm', hGI⟩ :=
    exists_etaleNeighborhoods_geometricallyIntegral_of_finitePresentation k n
      ⟨inferInstance, inferInstance, inferInstance⟩ b a hkb
      (purelyTranscendental_residueField_of_square h k B.ι A.ι hk b y a s rfl rfl hs hkb hpt)
  refine ⟨(EtaleNeighborhood.ofEtale A.ι a).comp V, (EtaleNeighborhood.ofEtale B.ι b).comp W, h',
    (EtaleNeighborhood.isElementary_ofEtale_of_isOpenImmersion A.ι a).comp hV,
    (EtaleNeighborhood.isElementary_ofEtale_of_isOpenImmersion B.ι b).comp hW, ?_, hpoint, hsm',
    hGI⟩
  change (W.toBase ≫ B.ι) ≫ h = h' ≫ V.toBase ≫ A.ι
  rw [Category.assoc, hk, reassoc_of% hc]

/-- **Tag 057K**: étale locally near a point, a morphism locally of finite type is finite over a
smooth family with geometrically integral fibres, whose relative dimension is the local dimension of
the fibre. The finite morphism is of finite presentation if the given morphism is locally of finite
presentation. -/
@[stacks 057K]
theorem exists_finite_over_smooth {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) :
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
        (LocallyOfFinitePresentation f → FinitePresentation π) := by
  obtain ⟨n, hn⟩ := exists_topologicalKrullDimAt_fiber_eq_nat f x
  obtain ⟨Y₀, h₀, U₀, π₀, hsm₀, hU₀, hfin₀, huniq₀, hc₀, ⟨hy₀, hpt₀⟩, hfp₀⟩ :=
    exists_finite_over_smooth_of_locallyOfFiniteType f x n hn
  obtain ⟨V, W, h, hV, hW, hc, hpoint, hsm, hGI⟩ :=
    exists_etaleNeighborhoods_geometricallyIntegral h₀ n (π₀ U₀.point) (f x) hy₀ hpt₀
  obtain ⟨z, hzU, hzW⟩ := Scheme.Pullback.exists_preimage_pullback U₀.point W.point W.map_point.symm
  let π := pullback.snd π₀ W.toBase
  have hWz : IsIso (W.toBase.residueFieldMap (π z)) :=
    (W.toBase.isIso_residueFieldMap_congr hzW).2 (W.isElementary_iff.1 hW)
  have hVres : IsIso (V.toBase.residueFieldMap V.point) := V.isElementary_iff.1 hV
  let U₁ : EtaleNeighborhood U₀.scheme U₀.point :=
    { scheme := pullback π₀ W.toBase, point := z, toBase := pullback.fst π₀ W.toBase
      map_point := hzU }
  have heq : h (π z) = V.point := (congrArg h hzW).trans hpoint
  refine ⟨n, hn, U₀.comp U₁, V, W.scheme, h, π,
    hU₀.comp (U₁.isElementary_iff.2 (isIso_residueFieldMap_pullback_fst_of_right π₀ _ z hWz)), hV,
    ?_, hsm, fun _ ↦ inferInstance,
    inferInstanceAs (IsFinite (pullback.snd π₀ W.toBase)), fun t ↦ ⟨fun ht ↦ ?_, congrArg π⟩,
    ⟨heq, purelyTranscendental_residueField_of_square h₀ h W.toBase V.toBase hc (π z) _ V.point _
      ((congrArg W.toBase hzW).trans W.map_point) V.map_point hy₀ heq hpt₀⟩, fun hf ↦ ?_⟩
  · change (pullback.fst π₀ W.toBase ≫ U₀.toBase) ≫ f = π ≫ h ≫ V.toBase
    rw [Category.assoc, hc₀, pullback.condition_assoc, hc]
  · have ht₀ : π₀ (pullback.fst π₀ W.toBase t) = π₀ U₀.point :=
      (congrArg (fun k : pullback π₀ W.toBase ⟶ Y₀ ↦ k t) pullback.condition).trans
        ((congrArg W.toBase (ht.trans hzW)).trans W.map_point)
    exact pullback_point_ext_of_isIso_residueFieldMap π₀ W.toBase t z
      ((huniq₀.le ht₀ : _ = _).trans hzU.symm) ht hWz
  · have := (hfp₀ hf).locallyOfFinitePresentation
    exact (⟨inferInstance, inferInstance, inferInstance⟩ :
      FinitePresentation (pullback.snd π₀ W.toBase))

end AlgebraicGeometry
