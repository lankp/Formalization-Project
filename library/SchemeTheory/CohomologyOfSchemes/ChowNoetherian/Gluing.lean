/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowNoetherian/Gluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Dominance
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.MorphismsOfSchemes.LimitMorphismAt.Dominant

/-!
# Gluing proper morphisms along a common dense open

Proper morphisms that are isomorphisms over one dense open glue.

## Main results

* `AlgebraicGeometry.exists_chart_of_image`: let a dense open `U` of `X` be immersed into a proper
  scheme `P` over `S`. The scheme-theoretic image of `U` contains a scheme proper over a given open
  `V` that contains `U`.
* `AlgebraicGeometry.exists_modification_of_dense_charts`: proper morphisms to the members of an
  open covering of `X`, all isomorphisms over a common dense open `U`, glue to a proper morphism to
  `X` which is an isomorphism over `U`.

## References

* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

universe u v

/-- Let `U ⊆ V` be opens of `X` and let `U` be immersed into a proper scheme `P` over `S`.  An open
subscheme of the scheme-theoretic image of `U` in `P` is proper over `V` and contains the inverse
image of `U`. -/
theorem exists_chart_of_image {X S P : Scheme.{u}} (f : X ⟶ S) (q : P ⟶ S) [IsProper q]
    (U V : X.Opens) (hUV : U ≤ V) (a : U.toScheme ⟶ P) [IsImmersion a] [QuasiCompact a] (n : ℕ)
    (j : V.toScheme ⟶ ProjectiveSpace n S) [IsImmersion j] [QuasiCompact j]
    (hj : j ≫ (ProjectiveSpace n S ↘ S) = V.ι ≫ f) (r : P ⟶ ProjectiveSpace n S)
    (hr : r ≫ (ProjectiveSpace n S ↘ S) = q) (har : a ≫ r = X.homOfLE hUV ≫ j) :
    ∃ (W : Scheme.{u}) (e : W ⟶ a.image) (p : W ⟶ V.toScheme) (s : U.toScheme ⟶ W),
      IsOpenImmersion e ∧ IsProper p ∧ s ≫ e = a.toImage ∧ s ≫ p = X.homOfLE hUV ∧
        e ≫ a.imageι ≫ q = p ≫ V.ι ≫ f := by
  have : IsSchemeTheoreticallyDominant a.toImage := a.isSchemeTheoreticallyDominant_toImage
  have hk : j.imageι.ker ≤ (a.imageι ≫ r).ker := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
    have H : (a.toImage ≫ (a.imageι ≫ r)).ker = (a.imageι ≫ r).ker := by
      rw [Scheme.Hom.ker_comp, a.toImage.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    rw [← H, ← Category.assoc, a.toImage_imageι, har]
    exact Scheme.Hom.le_ker_comp _ _
  let r' : a.image ⟶ j.image := IsClosedImmersion.lift j.imageι (a.imageι ≫ r) hk
  have hr' : r' ≫ j.imageι = a.imageι ≫ r := IsClosedImmersion.lift_fac _ _ _
  have hr'base : r' ≫ (j.imageι ≫ (ProjectiveSpace n S ↘ S)) = a.imageι ≫ q := by
    rw [← Category.assoc, hr', Category.assoc, hr]
  have : IsProper (r' ≫ (j.imageι ≫ (ProjectiveSpace n S ↘ S))) := by
    rw [hr'base]; infer_instance
  have : IsProper r' := IsProper.of_comp r' (j.imageι ≫ (ProjectiveSpace n S ↘ S))
  have ha : a.toImage ≫ r' = X.homOfLE hUV ≫ j.toImage := by
    apply (cancel_mono j.imageι).mp
    rw [Category.assoc, hr', ← Category.assoc, a.toImage_imageι, Category.assoc,
      j.toImage_imageι, har]
  refine ⟨pullback r' j.toImage, pullback.fst _ _, pullback.snd _ _,
    pullback.lift a.toImage (X.homOfLE hUV) ha, inferInstance, inferInstance,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  rw [← hr'base, pullback.condition_assoc, Scheme.Hom.toImage_imageι_assoc, hj]

/-- Scheme-theoretic dominance of `a` descends to `b` along an open immersion `c` with `b ≫ c = a`.
-/
private theorem isSchemeTheoreticallyDominant_of_comp_eq {A B C : Scheme.{u}} (b : A ⟶ B)
    (c : B ⟶ C) (a : A ⟶ C) (hbc : b ≫ c = a) [IsOpenImmersion c] [QuasiCompact a]
    [IsSchemeTheoreticallyDominant a] : IsSchemeTheoreticallyDominant b := by
  subst hbc
  exact IsSchemeTheoreticallyDominant.of_comp_isOpenImmersion b c

/-- A property `P` stable under isomorphisms passes from a proper `b` to the base change
`pullback.snd p i`, when `b` and a dominant open immersion `a` are compatible over `p` and `i`. -/
private theorem snd_of_comp_eq_of_isDominant {X Y U V : Scheme.{u}}
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso] (a : V ⟶ Y) (b : V ⟶ U) (i : U ⟶ X)
    (p : Y ⟶ X) [IsOpenImmersion a] [IsDominant a] [IsOpenImmersion i] [IsProper b]
    [IsSeparated p] (h : a ≫ p = b ≫ i) (hb : P b) : P (pullback.snd p i) := by
  have := isIso_pullbackLift_of_isProper_of_isDominant a b i p h
  refine (P.cancel_left_of_respectsIso (pullback.lift a b h) _).mp ?_
  rwa [pullback.lift_snd]

/-- Two morphisms from opens `W` and `W'` of a scheme `O` over `S` to a separated scheme over `S`
agree on the intersection if they agree on a scheme-theoretically dense open of `O` contained in
both. -/
private theorem fst_comp_eq_snd_comp_of_dominant {X S O U W W' : Scheme.{u}} (f : X ⟶ S)
    [IsSeparated f] (r : O ⟶ S) (t : U ⟶ O) [QuasiCompact t] [IsSchemeTheoreticallyDominant t]
    (k : W ⟶ O) (k' : W' ⟶ O) [IsOpenImmersion k] [IsOpenImmersion k'] (p : W ⟶ X) (p' : W' ⟶ X)
    (s : U ⟶ W) (s' : U ⟶ W') (hs : s ≫ k = t) (hs' : s' ≫ k' = t) (hp : k ≫ r = p ≫ f)
    (hp' : k' ≫ r = p' ≫ f) (hsp : s ≫ p = s' ≫ p') :
    pullback.fst k k' ≫ p = pullback.snd k k' ≫ p' := by
  let b := pullback.lift s s' (hs.trans hs'.symm)
  have hb : b ≫ pullback.fst k k' = s := pullback.lift_fst _ _ _
  have hb' : b ≫ pullback.snd k k' = s' := pullback.lift_snd _ _ _
  have := isSchemeTheoreticallyDominant_of_comp_eq b (pullback.fst k k' ≫ k) t
    (by rw [reassoc_of% hb, hs])
  refine eq_of_comp_isSchemeTheoreticallyDominant b _ _ f ?_ ?_
  · rw [Category.assoc, Category.assoc, ← hp, ← hp', pullback.condition_assoc]
  · rw [reassoc_of% hb, reassoc_of% hb', hsp]

/-- Let `V i` be an open covering of `X` whose members contain an open `U`, and let `W i` be an open
covering of a separated scheme `O` over `S` whose members contain `U` and are proper over `V i`.
Then `O` is proper over `X`, by a morphism which is an isomorphism over `U`. -/
private theorem exists_isProper_of_dense_charts {X S O : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (r : O ⟶ S) [IsSeparated r] (U : X.Opens) (t : U.toScheme ⟶ O) [IsOpenImmersion t]
    [QuasiCompact t] [IsSchemeTheoreticallyDominant t] {I : Type u} [Nonempty I]
    (V : I → X.Opens) (hV : IsOpenCover V) (hUV : ∀ i, U ≤ V i) (W : I → Scheme.{u})
    (k : ∀ i, W i ⟶ O) (p : ∀ i, W i ⟶ (V i).toScheme) (s : ∀ i, U.toScheme ⟶ W i)
    [∀ i, IsOpenImmersion (k i)] [∀ i, IsProper (p i)] (hk : ∀ x : O, ∃ i, x ∈ Set.range (k i))
    (hsk : ∀ i, s i ≫ k i = t) (hsp : ∀ i, s i ≫ p i = X.homOfLE (hUV i))
    (hbase : ∀ i, k i ≫ r = p i ≫ (V i).ι ≫ f) :
    ∃ π : O ⟶ X, IsProper π ∧ r = π ≫ f ∧ t ≫ π = U.ι ∧ IsIso (π ∣_ U) := by
  have hsι (i) : s i ≫ p i ≫ (V i).ι = U.ι := by rw [reassoc_of% hsp i, Scheme.homOfLE_ι]
  let C : O.OpenCover :=
    { I₀ := I, X := W, f := k
      mem₀ := (Scheme.presieve₀_mem_precoverage_iff _).mpr ⟨hk, inferInstance⟩ }
  have hcompat (i i' : I) := fst_comp_eq_snd_comp_of_dominant f r t (k i) (k i') (p i ≫ (V i).ι)
    (p i' ≫ (V i').ι) (s i) (s i') (hsk i) (hsk i') (by rw [hbase, Category.assoc])
    (by rw [hbase, Category.assoc]) (by rw [hsι, hsι])
  let π : O ⟶ X := C.glueMorphisms (fun i => p i ≫ (V i).ι) hcompat
  have hkπ (i : I) : k i ≫ π = p i ≫ (V i).ι := C.ι_glueMorphisms _ hcompat i
  have hπ : r = π ≫ f := C.hom_ext _ _ fun i => by
    change k i ≫ r = k i ≫ π ≫ f
    rw [hbase, reassoc_of% hkπ i]
  have htπ : t ≫ π = U.ι := by
    let i : I := Classical.choice inferInstance
    rw [← hsk i, Category.assoc, hkπ, hsι]
  have : IsSeparated (π ≫ f) := hπ ▸ inferInstance
  have : IsSeparated π := IsSeparated.of_comp π f
  have hproper (i : I) : IsProper (pullback.snd π (V i).ι) := by
    have : IsDominant (s i ≫ k i) := hsk i ▸ inferInstance
    have : IsDominant (k i) := IsDominant.of_comp (s i) (k i)
    exact snd_of_comp_eq_of_isDominant (P := @IsProper) (k i) (p i) (V i).ι π (hkπ i) inferInstance
  have : IsIso (pullback.snd π U.ι) :=
    snd_of_comp_eq_of_isDominant (P := MorphismProperty.isomorphisms Scheme) t (𝟙 U.toScheme) U.ι
      π (by rw [htπ, Category.id_comp]) (MorphismProperty.isomorphisms.infer_property _)
  refine ⟨π, (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper)
    (X.openCoverOfIsOpenCover V hV)).mpr hproper, hπ, htπ, ?_⟩
  rw [morphismRestrict]
  infer_instance

/-- Let `V i` be an open covering of `X` whose members contain an open `U`, and let `W i` be opens
of a separated scheme `Z` over `S` which contain `U`, are proper over `V i` and agree over `U`.  The
`W i` glue to a proper morphism to `X` which is an isomorphism over `U`. -/
theorem exists_modification_of_dense_charts {X S Z : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (q : Z ⟶ S) [IsSeparated q] (U : X.Opens) (a : U.toScheme ⟶ Z) [IsOpenImmersion a]
    [QuasiCompact a] [IsSchemeTheoreticallyDominant a] {I : Type u} [Nonempty I]
    (V : I → X.Opens) (hcover : ∀ x : X, ∃ i, x ∈ V i) (hUV : ∀ i, U ≤ V i) (W : I → Scheme.{u})
    (j : ∀ i, W i ⟶ Z) (p : ∀ i, W i ⟶ (V i).toScheme) (s : ∀ i, U.toScheme ⟶ W i)
    [∀ i, IsOpenImmersion (j i)] [∀ i, IsProper (p i)] (hsj : ∀ i, s i ≫ j i = a)
    (hsp : ∀ i, s i ≫ p i = X.homOfLE (hUV i))
    (hbase : ∀ i, j i ≫ q = p i ≫ (V i).ι ≫ f) :
    ∃ (Y : Scheme.{u}) (e : Y ⟶ Z) (π : Y ⟶ X) (t : U.toScheme ⟶ Y),
      IsOpenImmersion e ∧ IsProper π ∧ e ≫ q = π ≫ f ∧ t ≫ e = a ∧ t ≫ π = U.ι ∧
        IsIso (π ∣_ U) := by
  let O : Z.Opens := ⨆ i, (j i).opensRange
  have hjO (i) : Set.range (j i) ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun i => (j i).opensRange) i
  let k (i) : W i ⟶ O.toScheme := IsOpenImmersion.lift O.ι (j i) (hjO i)
  have hk (i) : k i ≫ O.ι = j i := IsOpenImmersion.lift_fac _ _ _
  let i₀ : I := Classical.choice inferInstance
  let t : U.toScheme ⟶ O.toScheme := s i₀ ≫ k i₀
  have ht : t ≫ O.ι = a := by rw [Category.assoc, hk, hsj]
  have : IsOpenImmersion (t ≫ O.ι) := ht ▸ inferInstance
  have : IsOpenImmersion t := IsOpenImmersion.of_comp t O.ι
  have : QuasiCompact (t ≫ O.ι) := ht ▸ inferInstance
  have : QuasiCompact t := QuasiCompact.of_comp t O.ι
  have := isSchemeTheoreticallyDominant_of_comp_eq t O.ι a ht
  have hV : IsOpenCover V := top_le_iff.mp fun x _ => Opens.mem_iSup.mpr (hcover x)
  obtain ⟨π, hπ, hπf, htπ, hiso⟩ := exists_isProper_of_dense_charts f (O.ι ≫ q) U t V hV hUV W k p s
    (fun x => by
      obtain ⟨i, y, hy⟩ := Opens.mem_iSup.mp x.2
      exact ⟨i, y, O.ι.isOpenEmbedding.injective (by rw [← hk i] at hy; exact hy)⟩)
    (fun i => (cancel_mono O.ι).mp (by rw [Category.assoc, hk, hsj, ht])) hsp
    fun i => by rw [reassoc_of% hk i, hbase]
  exact ⟨O.toScheme, O.ι, π, t, inferInstance, hπ, hπf, ht, htπ, hiso⟩

end AlgebraicGeometry
