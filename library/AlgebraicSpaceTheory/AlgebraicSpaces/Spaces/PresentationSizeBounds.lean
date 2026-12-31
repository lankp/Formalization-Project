/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PresentationSizeBounds.lean and
StacksFrontier/AlgebraicGeometry/Spaces/CoveringSieveSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Preliminaries.SetTheory.Coverings
public import Preliminaries.SetTheory.FiniteType
public import Preliminaries.SitesAndSheaves.LocallySurjectiveBaseChange
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve

/-!
# Bounds for the size of a presentation of an algebraic space

Let `h_U ⟶ F` be a locally surjective morphism from a scheme to an algebraic space over
`S`.  Then `F` has a presentation by schemes whose sizes are bounded by those of `U` and of its
kernel pair.  Here `|X|` is the size of a scheme `X`.

## Main results

* `AlgebraicGeometry.Space.exists_atlas_size_le`: a surjective étale chart `V` with `|V| ≤ |U|`.
* `AlgebraicGeometry.Space.exists_bounded_fppf_lift`: a covering of `V` by a scheme of size at most
  `|V|`.
* `AlgebraicGeometry.Space.size_kernelPair_le`: a bound for the kernel pair of a chart.

## References

* [Stacks Project, Tag 0AHK](https://stacks.math.columbia.edu/tag/0AHK)
* [Stacks Project, Tag 0AHL](https://stacks.math.columbia.edu/tag/0AHL)
* [Stacks Project, Tag 04W1](https://stacks.math.columbia.edu/tag/04W1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v u

namespace AlgebraicGeometry

/-- An fppf covering of a scheme is an fpqc covering. -/
theorem isFpqcCovering_of_fppfCovering {T : Scheme.{u}} (E : FppfCovering.{v} T) :
    IsFpqcCovering E.X E.f := by
  refine ⟨E.flat, fun U hU ↦ ?_⟩
  obtain ⟨n, a, V, hV, hcover⟩ := E.exists_finite_affineOpens_cover ⟨U, hU⟩
  refine ⟨n, a, V, hV, fun i ↦ ?_, hcover.symm⟩
  rw [← hcover]
  exact fun x hx ↦ Set.mem_iUnion.mpr ⟨i, hx⟩

/-- Every fppf covering of a quasi-compact scheme is refined by a finite one by affine schemes. -/
theorem exists_isRefinement_finite_isAffine {V : Scheme.{u}} [CompactSpace V]
    (E : FppfCovering.{v} V) :
    ∃ E' : FppfCovering.{0} V, E'.IsRefinement E ∧ Finite E'.ι ∧ ∀ i, IsAffine (E'.X i) := by
  have hc : IsCompactOpenCovered (E.f ·) (Set.univ : Set V) :=
    .of_isOpenMap (fun i ↦ (E.f i).continuous) E.isOpenMap
      (fun v _ ↦ E.jointly_surjective v) isOpen_univ isCompact_univ
  obtain ⟨n, a, A, hA, hcover⟩ := hc.exists_mem_of_isBasis
    (fun i ↦ (E.X i).isBasis_affineOpens) (fun _ _ hA ↦ hA.isCompact)
  change (i : Fin n) → (E.X (a i)).Opens at A
  let E' : FppfCovering.{0} V :=
    { ι := Fin n
      X i := (A i).toScheme
      f i := (A i).ι ≫ E.f (a i)
      flat i := by have := E.flat (a i); infer_instance
      lfp i := by have := E.lfp (a i); infer_instance
      jointly_surjective x := by
        obtain ⟨i, y, hy, hyx⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x)
        exact ⟨i, ⟨y, hy⟩, hyx⟩ }
  exact ⟨E', fun i ↦ ⟨a i, (A i).ι, rfl⟩, inferInstanceAs (Finite (Fin n)), hA⟩

/-- Let `p : W ⟶ U` be locally of finite type, `V` quasi-compact and `f : W ⟶ V`.  If the members of
an fppf covering of `V` factor through `f`, then `|V| ≤ |U|`. -/
theorem size_le_of_compact_of_fppf_factorsThrough {V W U : Scheme.{u}} [CompactSpace V]
    (p : W ⟶ U) [LocallyOfFiniteType p] (f : W ⟶ V) (E : FppfCovering V)
    (g : ∀ i, E.X i ⟶ W) (w : ∀ i, g i ≫ f = E.f i) : V.size ≤ U.size := by
  obtain ⟨E', hr, _, _⟩ := exists_isRefinement_finite_isAffine E
  choose j a ha using hr
  have hK : IsCompact (⋃ i, Set.range (a i ≫ g (j i))) :=
    isCompact_iUnion fun i ↦ isCompact_range (a i ≫ g (j i)).continuous
  obtain ⟨O, hO, hO', hKO, -⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between hK isOpen_univ (Set.subset_univ _)
  let O : W.Opens := ⟨O, hO'⟩
  have : CompactSpace O := isCompact_iff_compactSpace.mp hO
  have hl (i) : Set.range (a i ≫ g (j i)) ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    exact (Set.subset_iUnion_of_subset i subset_rfl).trans hKO
  refine (Scheme.size_le_of_fpqc_factorsThrough (O.ι ≫ f) E'.X E'.f
    (isFpqcCovering_of_fppfCovering E') fun i ↦ ⟨IsOpenImmersion.lift O.ι _ (hl i), ?_⟩).trans
      (Scheme.size_le_of_locallyOfFiniteType (O.ι ≫ p))
  rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, w, ha]

/-- Let `p : W ⟶ U` be étale and surjective, `a : W ⟶ V`, and `A` a quasi-compact open of `U`.  Then
there are quasi-compact opens `L` of `W` and `N` of `V` with `p(L) = A` and `a(L) ⊆ N`. -/
theorem exists_isCompact_opens_image_eq {W U V : Scheme.{u}} (p : W ⟶ U) (a : W ⟶ V)
    [Etale p] [Surjective p] {A : U.Opens} (hA : IsCompact (A : Set U)) :
    ∃ (L : W.Opens) (N : V.Opens) (b : L.toScheme ⟶ N.toScheme), IsCompact (L : Set W) ∧
      IsCompact (N : Set V) ∧ p '' L = A ∧ b ≫ N.ι = L.ι ≫ a := by
  obtain ⟨(L : W.Opens), hL, hLA⟩ :=
    p.isOpenMap.exists_opens_image_eq_of_prespectralSpace p.continuous
    (fun x _ ↦ p.surjective x) A.2 hA
  obtain ⟨N, hN, hN', hLN, -⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (hL.image a.continuous) isOpen_univ (Set.subset_univ _)
  let N : V.Opens := ⟨N, hN'⟩
  have hr : Set.range (L.ι ≫ a) ⊆ Set.range N.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hLN ⟨x.1, x.2, rfl⟩
  exact ⟨L, N, IsOpenImmersion.lift N.ι _ hr, hL, hN, hLA, IsOpenImmersion.lift_fac _ _ _⟩

/-- Let `p : W ⟶ U` be étale and surjective, and `a : W ⟶ V`.  If every quasi-compact open of `V`
has size at most `|U|`, then there are `w : T ⟶ W`, an étale `v : V₀ ⟶ V` and `b : T ⟶ V₀` with
`b ≫ v = w ≫ a` such that `w ≫ p` is étale and surjective and `|T|, |V₀| ≤ |U|`. -/
theorem exists_bounded_etale_neighborhood {W U V : Scheme.{u}} (p : W ⟶ U) (a : W ⟶ V)
    [Etale p] [Surjective p]
    (hsize : ∀ O : V.Opens, IsCompact (O : Set V) → O.toScheme.size ≤ U.size) :
    ∃ (T V₀ : Scheme.{u}) (t : T ⟶ U) (b : T ⟶ V₀) (v : V₀ ⟶ V) (w : T ⟶ W),
      Etale t ∧ Surjective t ∧ Etale v ∧ w ≫ p = t ∧
      b ≫ v = w ≫ a ∧ T.size ≤ U.size ∧ V₀.size ≤ U.size := by
  choose L N b hL hN hLA hb using fun A : U.affineOpens ↦
    exists_isCompact_opens_image_eq p a A.2.isCompact
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
  refine ⟨∐ fun A ↦ (L A).toScheme, ∐ fun A ↦ (N A).toScheme, Sigma.desc fun A ↦ (L A).ι ≫ p,
    Limits.Sigma.map b, Sigma.desc fun A ↦ (N A).ι, Sigma.desc fun A ↦ (L A).ι,
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun A ↦ inferInstance, ?_,
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun A ↦ inferInstance,
    Sigma.hom_ext _ _ fun A ↦ by simp, Sigma.hom_ext _ _ fun A ↦ by simp [hb],
    schemeSize_coproduct_le _ _ U.aleph0_le_size U.mk_affineOpens_le_size fun A ↦ ?_,
    schemeSize_coproduct_le _ _ U.aleph0_le_size U.mk_affineOpens_le_size
      fun A ↦ hsize (N A) (hN A)⟩
  · refine Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    obtain ⟨A, hx⟩ := Opens.mem_iSup.mp (iSup_affineOpens_eq_top U ▸ Opens.mem_top x)
    obtain ⟨y, hy, hyx⟩ := (hLA A).ge hx
    exact Set.mem_iUnion.mpr ⟨A, ⟨y, hy⟩, hyx⟩
  · have : CompactSpace (L A) := isCompact_iff_compactSpace.mp (hL A)
    exact Scheme.size_le_of_locallyOfFiniteType ((L A).ι ≫ p)

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A surjective flat morphism locally of finite presentation generates a covering sieve in the big
fppf site of `S`. -/
theorem singleton_mem_of_fppf {X Y : BigFppfOver B S hS} (f : X ⟶ Y)
    [Flat f.left.hom] [LocallyOfFinitePresentation f.left.hom] [Surjective f.left.hom] :
    Sieve.generate (Presieve.singleton f) ∈ BigFppfOver.topology B S hS Y := by
  rw [GrothendieckTopology.mem_over_iff, ← Presieve.ofArrows_pUnit.{u + 1},
    Sieve.overEquiv_ofArrows]
  refine B.generate_mem_topology (PreZeroHypercover.singleton f.left) ?_
  rw [IsFppfCovering, Precoverage.mem_comap_iff]
  simp

/-- A surjective flat morphism locally of finite presentation of the big fppf site of `S` induces a
locally surjective morphism of the represented presheaves. -/
theorem isLocallySurjective_yoneda_map_of_fppf {X Y : BigFppfOver B S hS} (f : X ⟶ Y)
    [Flat f.left.hom] [LocallyOfFinitePresentation f.left.hom] [Surjective f.left.hom] :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map f) := by
  let J := BigFppfOver.topology B S hS
  refine ⟨fun {T} s ↦ J.superset_covering ?_
    (J.pullback_stable s (singleton_mem_of_fppf B S hS f))⟩
  rintro W a ⟨V, b, c, ⟨⟩, hw⟩
  exact ⟨b, by simpa using hw⟩

/-- If `h_X ⟶ h_Y` is locally surjective, then the members of some fppf covering of `Y` factor
through `X`. -/
theorem exists_fppfCovering_of_isLocallySurjective {X Y : BigFppfOver B S hS} (f : X ⟶ Y)
    (hf : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map f)) :
    ∃ E : FppfCovering.{u + 1} Y.left.obj,
      ∀ j, ∃ a : E.X j ⟶ X.left.obj, a ≫ f.left.hom = E.f j := by
  have hcov := hf.imageSieve_mem (𝟙 Y)
  rw [GrothendieckTopology.mem_over_iff] at hcov
  obtain ⟨E, hE, hER⟩ := CategoryTheory.exists_covering_refining_sieve B.IsCovering B.precoverage
    (fun ⟨E, hEq, hE⟩ ↦ ⟨E, hE, hEq⟩) B.coverings_isSite hcov
  have hEF := B.isFppfCovering_of_isCovering hE
  rw [IsFppfCovering, Precoverage.mem_comap_iff, PreZeroHypercover.presieve₀,
    Presieve.map_ofArrows, Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at hEF
  refine ⟨⟨E.I₀, fun j ↦ (E.X j).obj, fun j ↦ (E.f j).hom,
    fun j ↦ (hEF.2 j).1, fun j ↦ (hEF.2 j).2, hEF.1⟩, fun j ↦ ?_⟩
  obtain ⟨a, ha⟩ := (Sieve.overEquiv_iff _ _).mp (hER _ _ ⟨j⟩)
  exact ⟨a.left.hom, congrArg (fun k ↦ k.left.hom) ha⟩

/-- If `h_X ⟶ h_Y` is locally surjective, then `X ⟶ Y` is surjective. -/
theorem surjective_of_isLocallySurjective {X Y : BigFppfOver B S hS} (f : X ⟶ Y)
    (hf : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map f)) :
    Surjective f.left.hom := by
  obtain ⟨E, hE⟩ := exists_fppfCovering_of_isLocallySurjective B S hS f hf
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨j, x, rfl⟩ := E.jointly_surjective y
  obtain ⟨a, ha⟩ := hE j
  exact ⟨a x, by rw [← Scheme.Hom.comp_apply, ha]⟩

/-- If `h_X ⟶ h_Y` is locally surjective, then `|Y| ≤ |X|`. -/
theorem size_le_of_isLocallySurjective {X Y : BigFppfOver B S hS} (f : X ⟶ Y)
    (hf : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map f)) :
    Y.left.obj.size ≤ X.left.obj.size := by
  obtain ⟨E, hE⟩ := exists_fppfCovering_of_isLocallySurjective B S hS f hf
  exact Scheme.size_le_of_fpqc_factorsThrough f.left.hom E.X E.f
    (isFpqcCovering_of_fppfCovering E) hE

variable {B S hS} in
/-- Let `a : W ⟶ V` be a morphism of the big fppf site of `S` with `h_W ⟶ h_V` locally surjective,
and `p : W ⟶ U` locally of finite type.  Then every quasi-compact open of `V` has size at most
`|U|`. -/
theorem size_opens_le_of_isLocallySurjective {W V : BigFppfOver B S hS} (a : W ⟶ V)
    (ha : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map a))
    {U : Scheme.{u}} (p : W.left.obj ⟶ U) [LocallyOfFiniteType p] (O : V.left.obj.Opens)
    (hO : IsCompact (O : Set V.left.obj)) : O.toScheme.size ≤ U.size := by
  obtain ⟨E, hE⟩ := exists_fppfCovering_of_isLocallySurjective B S hS a ha
  choose g hg using hE
  have : CompactSpace O := isCompact_iff_compactSpace.mp hO
  let E' : FppfCovering O.toScheme :=
    { ι := E.ι
      X i := (E.f i ⁻¹ᵁ O).toScheme
      f i := E.f i ∣_ O
      flat i := by have := E.flat i; infer_instance
      lfp i := by have := E.lfp i; infer_instance
      jointly_surjective x := by
        obtain ⟨i, y, hy⟩ := E.jointly_surjective x.1
        exact ⟨i, ⟨y, show E.f i y ∈ O from hy ▸ x.2⟩,
          Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hy)⟩ }
  have hl (i) : Set.range ((E.f i ⁻¹ᵁ O).ι ≫ g i) ⊆ Set.range (a.left.hom ⁻¹ᵁ O).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (g i ≫ a.left.hom) x.1 ∈ O
    rw [hg i]
    exact x.2
  refine size_le_of_compact_of_fppf_factorsThrough ((a.left.hom ⁻¹ᵁ O).ι ≫ p) (a.left.hom ∣_ O) E'
    (fun i ↦ IsOpenImmersion.lift _ _ (hl i)) fun i ↦ ?_
  rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc,
    Category.assoc, hg, morphismRestrict_ι]

variable {B S hS} in
/-- Let `p : W ⟶ U` and `a : W ⟶ V` be morphisms of the big fppf site of `S`, with `p` étale and
surjective and `h_W ⟶ h_V` locally surjective.  Then there are `w : T ⟶ W`, an étale `v : V' ⟶ V`
and `b : T ⟶ V'` with `b ≫ v = w ≫ a` such that `w ≫ p` is étale and surjective and `|V'| ≤ |U|`. -/
theorem exists_etale_size_le_of_isLocallySurjective {W U V : BigFppfOver B S hS} (p : W ⟶ U)
    (a : W ⟶ V) [Etale p.left.hom] [Surjective p.left.hom]
    (ha : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map a)) :
    ∃ (T V' : BigFppfOver B S hS) (w : T ⟶ W) (v : V' ⟶ V) (b : T ⟶ V'),
      Etale (w ≫ p).left.hom ∧ Surjective (w ≫ p).left.hom ∧ Etale v.left.hom ∧
      b ≫ v = w ≫ a ∧ V'.left.obj.size ≤ U.left.obj.size := by
  obtain ⟨T, V₀, t, b, v, w, ht, hts, hv, hwp, hbv, hT, hV⟩ :=
    exists_bounded_etale_neighborhood p.left.hom a.left.hom
      (size_opens_le_of_isLocallySurjective a ha p.left.hom)
  let T' : BigFppfOver B S hS := Over.mk
    ((⟨w⟩ : B.obj (hT.trans_lt U.left.property) ⟶ W.left) ≫ W.hom)
  let V' : BigFppfOver B S hS := Over.mk
    ((⟨v⟩ : B.obj (hV.trans_lt U.left.property) ⟶ V.left) ≫ V.hom)
  have hbv' : (⟨b⟩ : T'.left ⟶ V'.left) ≫ (⟨v⟩ : V'.left ⟶ V.left) =
      (⟨w⟩ : T'.left ⟶ W.left) ≫ a.left :=
    ObjectProperty.hom_ext _ hbv
  refine ⟨T', V', Over.homMk ⟨w⟩, Over.homMk ⟨v⟩, Over.homMk ⟨b⟩ ?_, ?_, ?_, hv,
    Over.OverMorphism.ext hbv', hV⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.hom) hbv').trans
      ((Category.assoc _ _ _).trans (congrArg _ (Over.w a))))
  · exact show Etale (w ≫ p.left.hom) from hwp ▸ ht
  · exact show Surjective (w ≫ p.left.hom) from hwp ▸ hts

/-- If `h_U ⟶ F` is a locally surjective morphism to an algebraic space over `S`, then `F` has a
surjective étale chart `h_V ⟶ F` with `|V| ≤ |U|`.  See [Stacks, Tag 04W1]. -/
theorem exists_atlas_size_le {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {U : BigFppfOver B S hS} (f : yoneda.obj U ⟶ F)
    (hf : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f) :
    ∃ (V : BigFppfOver B S hS) (q : yoneda.obj V ⟶ F),
      V.left.obj.size ≤ U.left.obj.size ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) q ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) q := by
  let J := BigFppfOver.topology B S hS
  obtain ⟨V, q, hqs, hqe⟩ := hF.exists_atlas
  have hw := hqe.rep.isPullback' f
  have : Etale (hqe.rep.snd f).left.hom := hqe.property f _ _ hw
  have : Surjective (hqe.rep.snd f).left.hom := hqs.property f _ _ hw
  obtain ⟨T, V', w, v, b, _, _, hv, hbv, hsize⟩ := exists_etale_size_le_of_isLocallySurjective
    (hqe.rep.snd f) (hqe.rep.fst' f) (Presheaf.isLocallySurjective_of_isPullback J hw (hf := hf))
  have hqe' := etale_comp_of_scheme B S hS v q hv hqe
  have hfac : yoneda.map b ≫ yoneda.map v ≫ q = yoneda.map (w ≫ hqe.rep.snd f) ≫ f := by
    rw [← Functor.map_comp_assoc, hbv, Functor.map_comp_assoc, hw.w, Functor.map_comp_assoc]
  have := isLocallySurjective_yoneda_map_of_fppf B S hS (w ≫ hqe.rep.snd f)
  exact ⟨V', yoneda.map v ≫ q, hsize, presheafSurjective_of_relativelyRepresentable _ hqe'.rep
    (Presheaf.isLocallySurjective_of_isLocallySurjective_fac J hfac), hqe'⟩

/-- If `f : W ⟶ V` is a morphism of the big fppf site of `S` with `h_W ⟶ h_V` locally surjective,
then there is `w : T ⟶ W` with `|T| ≤ |V|` such that `h_T ⟶ h_V` is still locally surjective.  See
[Stacks, Tag 04W1]. -/
theorem exists_bounded_fppf_lift {W V : BigFppfOver B S hS} (f : W ⟶ V)
    (hf : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map f)) :
    ∃ (T : BigFppfOver B S hS) (t : T ⟶ V) (w : T ⟶ W),
      w ≫ f = t ∧ T.left.obj.size ≤ V.left.obj.size ∧
      Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map t) := by
  obtain ⟨C, hC⟩ := exists_fppfCovering_of_isLocallySurjective B S hS f hf
  obtain ⟨E, hEC, hsize⟩ := exists_fppf_refinement_schemeSize_le V.left.obj C
  choose j a ha using hEC
  choose b hb using hC
  let w : ∐ E.X ⟶ W.left.obj := Sigma.desc fun i ↦ a i ≫ b (j i)
  have hw : w ≫ f.left.hom = Sigma.desc E.f := Sigma.hom_ext _ _ fun i ↦ by simp [w, hb, ha]
  have : IsZariskiLocalAtSource (@Flat.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{u})
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation.{u})
  let T : BigFppfOver B S hS := Over.mk
    ((⟨w⟩ : B.obj (hsize.trans_lt V.left.property) ⟶ W.left) ≫ W.hom)
  let w' : T ⟶ W := Over.homMk ⟨w⟩
  have : Flat (w' ≫ f).left.hom :=
    show Flat (w ≫ f.left.hom) from hw ▸ IsZariskiLocalAtSource.sigmaDesc E.flat
  have : LocallyOfFinitePresentation (w' ≫ f).left.hom :=
    show LocallyOfFinitePresentation (w ≫ f.left.hom) from
      hw ▸ IsZariskiLocalAtSource.sigmaDesc E.lfp
  have : Surjective (w' ≫ f).left.hom :=
    show Surjective (w ≫ f.left.hom) from hw ▸ Surjective.sigmaDesc_of_union_range_eq_univ
      (Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr (E.jointly_surjective x))
  exact ⟨T, w' ≫ f, w', rfl, hsize, isLocallySurjective_yoneda_map_of_fppf B S hS (w' ≫ f)⟩

/-- If `h_R` is the kernel pair of `f : h_U ⟶ F` and `a : T ⟶ U`, then the kernel pair of `h_a ≫ f`
is represented by `(R ×[U] T) ×[U] T`. -/
theorem isPullback_baseChange_kernelPair {C : Type*} [Category.{u} C] [HasPullbacks C]
    {F : Cᵒᵖ ⥤ Type u} {R U T : C} {s t : R ⟶ U} {f : yoneda.obj U ⟶ F}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) f f) (a : T ⟶ U) :
    IsPullback (yoneda.map (pullback.fst (pullback.fst t a ≫ s) a ≫ pullback.snd t a))
      (yoneda.map (pullback.snd (pullback.fst t a ≫ s) a))
      (yoneda.map a ≫ f) (yoneda.map a ≫ f) := by
  have h₁ := ((IsPullback.of_hasPullback t a).map yoneda).paste_horiz hR
  simp only [← yoneda.map_comp] at h₁
  have h₂ := ((IsPullback.of_hasPullback (pullback.fst t a ≫ s) a).map yoneda).paste_horiz h₁.flip
  simpa only [← yoneda.map_comp] using h₂

/-- In the big fppf site of `S`, `|X ×[Z] Y| ≤ max |X| |Y|`. -/
theorem size_pullback_le {X Y Z : BigFppfOver B S hS} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (pullback f g).left.obj.size ≤ max X.left.obj.size Y.left.obj.size := by
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape (Over.forget (B.obj hS)) B.inclusion
  have hpb := (IsPullback.of_hasPullback f g).map (BigFppfOver.toScheme B S hS)
  exact (Scheme.size_congr hpb.isoPullback).trans_le (Scheme.size_pullback_le _ _)

/-- Let `h_D` and `h_Q` be the kernel pairs of `f : h_U ⟶ F` and `g : h_V ⟶ F`, and let `a : T ⟶ U`
and `t : T ⟶ V` have the same composite to `F`.  If `h_T ⟶ h_V` is locally surjective, then
`|Q| ≤ max |D| |T|`.  See [Stacks, Tag 04W1]. -/
theorem size_kernelPair_le {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {D U Q V T : BigFppfOver B S hS} {s d : D ⟶ U} {r q : Q ⟶ V}
    {f : yoneda.obj U ⟶ F} {g : yoneda.obj V ⟶ F}
    (hD : IsPullback (yoneda.map s) (yoneda.map d) f f)
    (hQ : IsPullback (yoneda.map r) (yoneda.map q) g g)
    (a : T ⟶ U) (t : T ⟶ V) (hw : yoneda.map a ≫ f = yoneda.map t ≫ g)
    (ht : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (yoneda.map t)) :
    Q.left.obj.size ≤ max D.left.obj.size T.left.obj.size := by
  let J := BigFppfOver.topology B S hS
  let cD := pullback.fst d a ≫ s
  let cQ := pullback.fst q t ≫ r
  have hP := isPullback_baseChange_kernelPair hD a
  rw [hw] at hP
  let e : pullback cD a ≅ pullback cQ t := yoneda.preimageIso
    (hP.isoPullback ≪≫ (isPullback_baseChange_kernelPair hQ t).isoPullback.symm)
  have hbc {X : BigFppfOver B S hS} (u : X ⟶ V) :
      Presheaf.IsLocallySurjective J (yoneda.map (pullback.fst u t)) :=
    Presheaf.isLocallySurjective_of_isPullback J
      ((IsPullback.of_hasPullback u t).map yoneda) (hf := ht)
  have hs : Presheaf.IsLocallySurjective J (yoneda.map (pullback.fst cQ t ≫ pullback.fst q t)) := by
    have := hbc q
    have := hbc cQ
    rw [yoneda.map_comp]
    infer_instance
  calc Q.left.obj.size
    _ ≤ (pullback cQ t).left.obj.size := size_le_of_isLocallySurjective B S hS _ hs
    _ = (pullback cD a).left.obj.size :=
      Scheme.size_congr ((BigFppfOver.toScheme B S hS).mapIso e.symm)
    _ ≤ max D.left.obj.size T.left.obj.size := (size_pullback_le B S hS cD a).trans
      (max_le (size_pullback_le B S hS d a) (le_max_right _ _))

end Space

end AlgebraicGeometry
