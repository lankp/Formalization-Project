/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Descent.FpqcPlumbing

/-!
# Properties of morphisms that are fpqc local on the base

A property of morphisms of schemes is fpqc local on the base if it is Zariski local on the base,
stable under flat base change, and descends along surjective flat morphisms of affine schemes. This
criterion is applied to quasi-compactness, surjectivity, finite type, closed immersions and open
diagonals.

## Main definitions

* `DCAG.Descent.IsStableUnderFlatBaseChange`: stability under flat base change.

## Main results

* `DCAG.Descent.isLocalAtTarget_fpqcPrecoverage_of_affineDescent`: the criterion.
* `DCAG.Descent.isLocalAtTarget_fpqcPrecoverage`: the criterion with descent along all surjective
  flat quasi-compact morphisms.
* `DCAG.Descent.iff_of_fpqcZeroHypercover_of_affineDescent`: the criterion for the morphisms of a
  class stable under base change.
* `DCAG.Descent.quasiCompact_isLocalAtTarget_fpqc`, `DCAG.Descent.surjective_isLocalAtTarget_fpqc`,
  `DCAG.Descent.locallyOfFiniteType_isLocalAtTarget_fpqc`,
  `DCAG.Descent.finiteType_isLocalAtTarget_fpqc`,
  `DCAG.Descent.isClosedImmersion_isLocalAtTarget_fpqc` and
  `DCAG.Descent.diagonal_isOpenImmersion_isLocalAtTarget_fpqc`: the applications.

## References

* [Stacks Project, Tag 02KP](https://stacks.math.columbia.edu/tag/02KP)
* [Stacks Project, Tag 02KQ](https://stacks.math.columbia.edu/tag/02KQ)
* [Stacks Project, Tag 02KV](https://stacks.math.columbia.edu/tag/02KV)
* [Stacks Project, Tag 02KX](https://stacks.math.columbia.edu/tag/02KX)
* [Stacks Project, Tag 02KZ](https://stacks.math.columbia.edu/tag/02KZ)
* [Stacks Project, Tag 02L6](https://stacks.math.columbia.edu/tag/02L6)
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty AlgebraicGeometry

universe w v u

namespace DCAG.Descent

/-- The map on sections over the whole space is the map on global sections. -/
lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop :=
  Scheme.Hom.appLE_eq_app f

/-- An open immersion followed by a flat morphism is flat. -/
private lemma flat_respectsLeft_isOpenImmersion :
    MorphismProperty.RespectsLeft (@Flat : MorphismProperty Scheme.{u}) @IsOpenImmersion :=
  @IsZariskiLocalAtSource.respectsLeft_isOpenImmersion _ flat_isZariskiLocalAtSource

/-- Quasi-compactness is Zariski local on the target. -/
private lemma quasiCompact_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@QuasiCompact : MorphismProperty Scheme.{u}) :=
  @HasAffineProperty.instIsZariskiLocalAtTarget _ _
    instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat

/-- Being locally of finite type is Zariski local on the target. -/
private lemma locallyOfFiniteType_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.FiniteType)

/-- A property of morphisms of schemes is stable under flat base change if every base change along a
flat morphism of a morphism with the property has it. -/
class IsStableUnderFlatBaseChange (P : MorphismProperty Scheme.{u}) : Prop where
  /-- `P` is stable under base change along any flat morphism. -/
  isStableUnderBaseChangeAlong {A B : Scheme.{u}} (q : A ⟶ B) [Flat q] :
    P.IsStableUnderBaseChangeAlong q

/-- A property stable under base change is stable under flat base change. -/
instance isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    IsStableUnderFlatBaseChange P where
  isStableUnderBaseChangeAlong _ := inferInstance

section Pullback

variable (P : MorphismProperty Scheme.{u})

/-- The base change of `f` along `k ≫ g` has `P` if and only if the base change along `k` of the
base change of `f` along `g` does. -/
lemma pullback_snd_comp_iff [P.RespectsIso] {X Y Z Z' : Scheme.{u}} (f : X ⟶ Y)
    (g : Z ⟶ Y) (k : Z' ⟶ Z) :
    P (pullback.snd (pullback.snd f g) k) ↔ P (pullback.snd f (k ≫ g)) := by
  have h₁ : IsPullback (pullback.fst (pullback.snd f g) k) (pullback.snd (pullback.snd f g) k)
      (pullback.snd f g) k := .of_hasPullback _ _
  have h₂ : IsPullback (pullback.fst f g) (pullback.snd f g) f g := .of_hasPullback _ _
  have h := (h₁.flip.paste_vert h₂.flip).flip
  rw [← h.isoPullback_hom_snd, P.cancel_left_of_respectsIso]

/-- If the base change of `f` along `g` has `P` and `k` is flat, then the base change of `f` along
`k ≫ g` has `P`. -/
private lemma pullback_snd_comp [P.RespectsIso] [IsStableUnderFlatBaseChange P]
    {X Y Z Z' : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) (k : Z' ⟶ Z) [Flat k]
    (h : P (pullback.snd f g)) :
    P (pullback.snd f (k ≫ g)) :=
  have _ := IsStableUnderFlatBaseChange.isStableUnderBaseChangeAlong (P := P) k
  (pullback_snd_comp_iff P f g k).mp (P.pullback_snd _ _ h)

/-- If the base change of `f` along `g` has `P` and `p : V ⟶ Y` is flat, then the base change of `f`
along `p` followed by that along `V ×[Y] Z ⟶ V` has `P`. -/
private lemma pullback_snd_pullback_fst [P.RespectsIso] [IsStableUnderFlatBaseChange P]
    {X Y V Z : Scheme.{u}} (f : X ⟶ Y) (p : V ⟶ Y) [Flat p] (g : Z ⟶ Y)
    (h : P (pullback.snd f g)) :
    P (pullback.snd (pullback.snd f p) (pullback.fst p g)) := by
  rw [pullback_snd_comp_iff P, pullback.condition]
  exact pullback_snd_comp P f g _ h

/-- If the base changes of `f` along the members of a family have `P`, then so does its base change
along the morphism from the disjoint union. -/
private lemma pullback_snd_sigmaDesc [IsZariskiLocalAtTarget P]
    {X V : Scheme.{u}} (f : X ⟶ V) {ι : Type*} [Small.{u} ι] {W : ι → Scheme.{u}}
    (g : ∀ i, W i ⟶ V) (h : ∀ i, P (pullback.snd f (g i))) :
    P (pullback.snd f (Sigma.desc g)) := by
  have key : ∀ i : ι, P (pullback.snd (pullback.snd f (Sigma.desc g)) (Sigma.ι W i)) := by
    intro i
    rw [pullback_snd_comp_iff P, Sigma.ι_comp_desc]
    exact h i
  exact MorphismProperty.IsLocalAtTarget.of_zeroHypercover
    (K := Scheme.zariskiPrecoverage) (sigmaOpenCover W) key

end Pullback

variable (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
  [IsStableUnderFlatBaseChange P]

/-- Let `P` be Zariski local on the base and stable under flat base change, and let it descend along
surjective flat morphisms of affine schemes for morphisms in `C`. A morphism in `C` with affine
target has `P` if its base changes along the members of a quasi-compact flat covering do. -/
private lemma of_quasiCompactCover_of_class (C : MorphismProperty Scheme.{u})
    (hdesc : ∀ {S S' T : Scheme.{u}} [IsAffine S] [IsAffine S'] (g : S' ⟶ S), Surjective g →
      Flat g → ∀ f : T ⟶ S, C f → P (pullback.snd f g) → P f)
    {X V : Scheme.{u}} [IsAffine V] (f : X ⟶ V) (hC : C f)
    (𝒱 : Scheme.Cover.{v} (Scheme.precoverage @Flat) V)
    [qc : QuasiCompactCover 𝒱.toPreZeroHypercover] (h : ∀ i, P (pullback.snd f (𝒱.f i))) :
    P f := by
  have := flat_respectsLeft_isOpenImmersion.{u}
  obtain ⟨𝒲, φ, hfin, hoi⟩ := QuasiCompactCover.exists_hom (P := @Flat) 𝒱
  have _ : ∀ j, Flat (𝒲.cover.f j) := 𝒲.map_prop
  have _ : Finite 𝒲.cover.I₀ := hfin
  have _ : ∀ j, IsAffine (𝒲.cover.X j) := fun j ↦ inferInstanceAs (IsAffine (Spec _))
  have hsurj : Surjective (Sigma.desc fun j ↦ 𝒲.cover.f j) :=
    Surjective.sigmaDesc_of_union_range_eq_univ
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨𝒲.idx x, 𝒲.covers x⟩)
  -- A finite disjoint union of affine schemes is affine, so the collapsed refinement is a
  -- surjective flat morphism of affine schemes and `hdesc` applies to it.
  have _ : IsAffine (∐ fun j ↦ 𝒲.cover.X j) := inferInstance
  refine hdesc (Sigma.desc fun j ↦ 𝒲.cover.f j) hsurj inferInstance f hC ?_
  refine pullback_snd_sigmaDesc P f _ fun j ↦ ?_
  rw [← φ.w₀ j]
  have _ : IsOpenImmersion (φ.h₀ j) := hoi j
  exact pullback_snd_comp P f (𝒱.f (φ.s₀ j)) (φ.h₀ j) (h (φ.s₀ j))

/-- The members of an fpqc covering family are flat. -/
private lemma flat_of_mem₀_fpqcPrecoverage {Y : Scheme.{u}}
    (𝒰 : Precoverage.ZeroHypercover.{w} Scheme.fpqcPrecoverage Y) (i : 𝒰.I₀) : Flat (𝒰.f i) :=
  ((Scheme.presieve₀_mem_precoverage_iff _).mp
    (Scheme.propQCPrecoverage_le_precoverage (P := @Flat) _ 𝒰.mem₀)).2 i

/-- Let `P` be a property of morphisms of schemes that is Zariski local on the base and stable under
flat base change, and let `C` be a class of morphisms stable under base change. Assume that for
every surjective flat morphism `S' ⟶ S` of affine schemes, a morphism `X ⟶ S` in `C` has `P` if its
base change to `S'` does. Then a morphism in `C` has `P` if and only if its base changes along the
members of an fpqc covering of the target do. -/
theorem iff_of_fpqcZeroHypercover_of_affineDescent (C : MorphismProperty Scheme.{u})
    [C.IsStableUnderBaseChange]
    (hdesc : ∀ {S S' T : Scheme.{u}} [IsAffine S] [IsAffine S'] (g : S' ⟶ S), Surjective g →
      Flat g → ∀ f : T ⟶ S, C f → P (pullback.snd f g) → P f)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hC : C f)
    (𝒰 : Precoverage.ZeroHypercover.{w} Scheme.fpqcPrecoverage Y) :
    P f ↔ ∀ i, P (pullback.snd f (𝒰.f i)) := by
  refine ⟨fun hf i ↦ ?_, fun h ↦ ?_⟩
  · have _ : Flat (𝒰.f i) := flat_of_mem₀_fpqcPrecoverage 𝒰 i
    have _ := IsStableUnderFlatBaseChange.isStableUnderBaseChangeAlong (P := P) (𝒰.f i)
    exact P.pullback_snd _ _ hf
  · have key : ∀ i : Y.affineCover.I₀, P (pullback.snd f (Y.affineCover.f i)) := fun i ↦
      of_quasiCompactCover_of_class P C hdesc _ (C.pullback_snd f (Y.affineCover.f i) hC)
        { toPreZeroHypercover := (𝒰.pullback₁ (Y.affineCover.f i)).toPreZeroHypercover
          mem₀ := (𝒰.pullback₁ (Y.affineCover.f i)).mem₀.2 }
        (qc := Scheme.presieve₀_mem_qcPrecoverage_iff.mp
          (𝒰.pullback₁ (Y.affineCover.f i)).mem₀.1)
        fun k ↦ pullback_snd_pullback_fst P f _ (𝒰.f k) (h k)
    exact MorphismProperty.IsLocalAtTarget.of_zeroHypercover
      (K := Scheme.zariskiPrecoverage) Y.affineCover key

/-- Let `P` be a property of morphisms of schemes that is Zariski local on the base and stable under
flat base change. Assume that for every surjective flat morphism `S' ⟶ S` of affine schemes, a
morphism `X ⟶ S` has `P` if its base change to `S'` does. Then `P` is fpqc local on the base. -/
@[stacks 02KP "the fpqc case", sga "3 IV 6.4.1"]
theorem isLocalAtTarget_fpqcPrecoverage_of_affineDescent
    (hdesc : ∀ {S S' T : Scheme.{u}} [IsAffine S] [IsAffine S'] (g : S' ⟶ S), Surjective g →
      Flat g → ∀ f : T ⟶ S, P (pullback.snd f g) → P f) :
    P.IsLocalAtTarget Scheme.fpqcPrecoverage := by
  apply MorphismProperty.IsLocalAtTarget.mk_of_iff_of_zeroHypercover
  intro X Y f 𝒰
  exact iff_of_fpqcZeroHypercover_of_affineDescent P ⊤ (fun g hs hf f _ ↦ hdesc g hs hf f) f
    trivial 𝒰

/-- A property of morphisms of schemes that is Zariski local on the base, stable under flat base
change, and descends along surjective flat quasi-compact morphisms is fpqc local on the base. -/
theorem isLocalAtTarget_fpqcPrecoverage
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    P.IsLocalAtTarget Scheme.fpqcPrecoverage := by
  apply isLocalAtTarget_fpqcPrecoverage_of_affineDescent P
  intro S S' T _ _ g hsurj hflat f hp
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}))
    ⟨⟨hsurj, hflat⟩, inferInstance⟩ hp

/-- A morphism whose base change along a surjective flat quasi-compact morphism is quasi-compact is
quasi-compact. See also [EGA, IV 1.1.4]. -/
@[stacks 02KQ "the descent step"]
instance quasiCompact_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@QuasiCompact : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have := quasiCompact_isZariskiLocalAtTarget.{u}
  have := isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact.{u}
  refine IsZariskiLocalAtTarget.descendsAlong @QuasiCompact (@Surjective ⊓ @Flat ⊓ @QuasiCompact)
    fun {R X Y} f g hf hfst ↦ ?_
  obtain ⟨⟨hs, -⟩, hqc⟩ := hf
  have _ : Surjective f := hs
  have _ : QuasiCompact f := hqc
  have _ : CompactSpace X := (quasiCompact_iff_compactSpace f).mp hqc
  have hc : IsCompact (Set.univ : Set ↥(pullback f g)) := by
    simpa using QuasiCompact.isCompact_preimage (f := pullback.fst f g) Set.univ isOpen_univ
      CompactSpace.isCompact_univ
  have _ : Surjective (pullback.snd f g) := inferInstance
  have hY : CompactSpace Y := by
    constructor
    rw [← Set.image_univ_of_surjective (pullback.snd f g).surjective]
    exact hc.image (pullback.snd f g).continuous
  exact (quasiCompact_iff_compactSpace g).mpr hY

/-- Being quasi-compact is fpqc local on the base. -/
@[stacks 02KQ, sga "4 IV 8.5.5"]
instance quasiCompact_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@QuasiCompact : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := quasiCompact_isZariskiLocalAtTarget.{u}
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@QuasiCompact : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

/-- Being surjective is fpqc local on the base. -/
@[stacks 02KV, sga "4 IV 8.5.5"]
instance surjective_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@Surjective : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@Surjective : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

/-- Being locally of finite type is fpqc local on the base. -/
@[stacks 02KX]
instance locallyOfFiniteType_isLocalAtTarget_fpqc :
    MorphismProperty.IsLocalAtTarget (@LocallyOfFiniteType : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := locallyOfFiniteType_isZariskiLocalAtTarget.{u}
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (@LocallyOfFiniteType : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

/-- Being of finite type is fpqc local on the base. -/
@[stacks 02KZ]
instance finiteType_isLocalAtTarget_fpqc :
    IsLocalAtTarget (@LocallyOfFiniteType ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  .inf _ _

/-- A morphism of affine schemes is a closed immersion if and only if the map on global functions is
surjective. -/
private lemma isClosedImmersion_SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsClosedImmersion (Spec.map φ) ↔ Function.Surjective φ.hom :=
  ⟨fun _ ↦ (RingHom.surjective_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine φ)).mpr
      (IsClosedImmersion.isAffine_surjective_of_isAffine (f := Spec.map φ)).2,
    IsClosedImmersion.spec_of_surjective φ⟩

/-- A morphism whose base change along a surjective flat quasi-compact morphism is a closed
immersion is affine: it is a closed embedding on points. -/
private lemma isAffineHom_of_isClosedImmersion_pullback_fst {S S' Y : Scheme.{u}} (p : S' ⟶ S)
    (g : Y ⟶ S) (hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) p)
    [IsClosedImmersion (pullback.fst p g)] : IsAffineHom g := by
  have _ : UniversallyClosed g :=
    of_pullback_fst_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hp inferInstance
  have _ : UniversallyInjective g :=
    of_pullback_fst_of_descendsAlong (P := @UniversallyInjective)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hp inferInstance
  have h : Topology.IsClosedEmbedding g.base :=
    .of_continuous_injective_isClosedMap g.continuous g.injective g.isClosedMap
  exact isAffineHom_of_isInducing g h.isInducing h.isClosed_range

/-- A morphism whose base change along a surjective flat quasi-compact morphism is a closed
immersion is a closed immersion. See also [SGA, 3 IV 4.7], [SGA, 4 IV 8.5.5]. -/
@[stacks 02L6 "the descent step", ega "IV 2.7.1" "(xii)",
  sga "1 VIII 5.5" "closed-immersion clause"]
instance isClosedImmersion_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong (@IsClosedImmersion : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  have := isStableUnderBaseChange_surjective_inf_flat.{u}
  have := isStableUnderComposition_surjective_inf_flat.{u}
  have := isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact.{u}
  refine IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact @IsClosedImmersion
    (@Surjective ⊓ @Flat) isLocalIso_inf_surjective_le_surjective_inf_flat ?_
  intro R S Y φ g h hfst
  obtain ⟨hs, hfl⟩ := h
  have _ : Surjective (Spec.map φ) := hs
  have _ : Flat (Spec.map φ) := hfl
  have _ : IsClosedImmersion (pullback.fst (Spec.map φ) g) := hfst
  have _ : IsAffineHom g :=
    isAffineHom_of_isClosedImmersion_pullback_fst (Spec.map φ) g ⟨⟨hs, hfl⟩, inferInstance⟩
  have _ : IsAffine Y := isAffine_of_isAffineHom g
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) Y.isoSpec.inv g]
  have heq : pullback.fst (Spec.map φ) (Y.isoSpec.inv ≫ g) =
      pullback.map _ _ _ _ (𝟙 _) Y.isoSpec.inv (𝟙 _) (by simp) (by simp) ≫
        pullback.fst (Spec.map φ) g := (pullback.lift_fst _ _ _).symm
  have hfst' : IsClosedImmersion (pullback.fst (Spec.map φ) (Y.isoSpec.inv ≫ g)) := by
    rw [heq, MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
    exact hfst
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (Y.isoSpec.inv ≫ g)
  rw [← hψ] at hfst' ⊢
  refine of_pullback_fst_Spec_of_codescendsAlong (P := @IsClosedImmersion)
      (Q' := RingHom.FaithfullyFlat) (Q := fun f ↦ Function.Surjective f)
      (P' := @Surjective ⊓ @Flat)
      RingHom.FaithfullyFlat.codescendsAlong_surjective (fun hf ↦ ?_) (fun {_ _ f} ↦ ?_)
      ⟨hs, hfl⟩ hfst'
  · rwa [← flat_and_surjective_SpecMap_iff, and_comm]
  · exact isClosedImmersion_SpecMap_iff f

/-- Being a closed immersion is fpqc local on the base. See also [SGA, 3 VIB 12.1]. -/
@[stacks 02L6, ega "IV 2.7.1" "(xii)", sga "3 VIII 1.7.3" "Closed immersion clause",
  sga "4 IV 8.5.5"]
instance isClosedImmersion_isLocalAtTarget_fpqc :
    (show MorphismProperty Scheme.{u} from @IsClosedImmersion).IsLocalAtTarget
      Scheme.fpqcPrecoverage :=
  have := IsClosedImmersion.isZariskiLocalAtTarget.{u}
  have := IsClosedImmersion.isStableUnderBaseChange.{u}
  isLocalAtTarget_fpqcPrecoverage _

/-- Having an open diagonal is fpqc local on the base. -/
instance diagonal_isOpenImmersion_isLocalAtTarget_fpqc :
    IsLocalAtTarget (MorphismProperty.diagonal @IsOpenImmersion : MorphismProperty Scheme.{u})
      Scheme.fpqcPrecoverage :=
  have := isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact.{u}
  have := isStableUnderFlatBaseChange_of_isStableUnderBaseChange
    (MorphismProperty.diagonal @IsOpenImmersion : MorphismProperty Scheme.{u})
  isLocalAtTarget_fpqcPrecoverage _

end DCAG.Descent
