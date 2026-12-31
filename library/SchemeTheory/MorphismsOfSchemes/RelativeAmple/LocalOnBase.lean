/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmple/LocalOnBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleComposition.Basic
public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative ampleness is local on the base

Let `f : X ⟶ S` be a quasi-compact morphism of schemes and `L` an invertible module on `X`. If `L`
is ample on the preimages of the members of an affine open cover of `S`, it is ample relative to
`f`.

## Main results

* `DCAG.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple`: relative ampleness
  from an affine open cover of the base.
* `DCAG.RelativeAmpleLocalOnBase.isAmple_pullbackModule_iff`: ampleness on an open subscheme by
  sections of the tensor powers over the open.
* `DCAG.RelativeAmpleLocalOnBase.exists_section_nonvanishingLocusOn_eq`: a section over a basic open
  of a quasi-compact and quasi-separated open `Y` has the nonvanishing locus of a section over `Y`.
* `DCAG.RelativeAmpleLocalOnBase.isAmple_of_basicOpen_cover`: ampleness from a cover by basic opens
  with ample intersections.
* `DCAG.NonvanishingLocusRestrict.nonvanishingLocusOn_res`,
  `DCAG.NonvanishingLocusRestrict.nonvanishingLocusOn_smul`: the nonvanishing loci of a restriction
  and of a multiple of a section.

## References

* [Stacks Project, Tag 01VJ](https://stacks.math.columbia.edu/tag/01VJ)
* [Stacks Project, Tag 01PY](https://stacks.math.columbia.edu/tag/01PY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.Ample
open DCAG.NonvanishingLocusRestrict (nonvanishingLocusOn mem_nonvanishingLocusOn_iff
  nonvanishingLocusOn_subset)

universe u

namespace DCAG.NonvanishingLocusRestrict

variable {X : Scheme.{u}} (M : X.Modules)

/-- For opens `V ≤ W`, the nonvanishing locus of the restriction to `V` of a section over `W` is the
intersection of its nonvanishing locus with `V`. -/
theorem nonvanishingLocusOn_res {V W : X.Opens} (h : V ≤ W) (m : Γ(M, W)) :
    nonvanishingLocusOn M V ((M.presheaf.map (homOfLE h).op).hom m) =
      (V : Set X) ∩ nonvanishingLocusOn M W m := by
  have key : ∀ (y : X) (hy : y ∈ V),
      (M.presheaf.germ V y hy).hom ((M.presheaf.map (homOfLE h).op).hom m) =
        (M.presheaf.germ W y (h hy)).hom m :=
    fun y hy => TopCat.Presheaf.germ_res_apply (C := Ab.{u}) M.presheaf (homOfLE h) y hy m
  refine Set.ext fun y => ⟨fun hy => ⟨hy.1, h hy.1, ?_⟩, fun hy => ⟨hy.1, ?_⟩⟩
  · exact fun hc => hy.2 ((key y hy.1).symm ▸ hc)
  · exact fun hc => hy.2.2 ((key y hy.1) ▸ hc)

/-- The nonvanishing locus of `r • m`, for a function `r` and a section `m` over an open, is the
intersection of the basic open of `r` with the nonvanishing locus of `m`. -/
theorem nonvanishingLocusOn_smul {V : X.Opens} (r : Γ(X, V)) (m : Γ(M, V)) :
    nonvanishingLocusOn M V (r • m) =
      (X.basicOpen r : Set X) ∩ nonvanishingLocusOn M V m := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨hy, hg⟩
    rw [DCAG.ModuleStalk.germ_smul M y V hy r m,
      DCAG.ModuleStalk.smul_mem_maximalSmul_iff, not_or, not_not] at hg
    exact ⟨(X.mem_basicOpen r y hy).mpr hg.1, hy, hg.2⟩
  · rintro ⟨hb, hy, hg⟩
    refine ⟨hy, ?_⟩
    rw [DCAG.ModuleStalk.germ_smul M y V hy r m,
      DCAG.ModuleStalk.smul_mem_maximalSmul_iff, not_or, not_not]
    exact ⟨(X.mem_basicOpen r y hy).mp hb, hg⟩

end DCAG.NonvanishingLocusRestrict

namespace DCAG.RelativeAmpleLocalOnBase

/-! ### Quasi-separatedness from ampleness -/

/-- An open covered by affine opens with quasi-compact pairwise intersections is quasi-separated. -/
theorem isQuasiSeparated_of_affine_cover {X : Scheme.{u}} (Y : X.Opens) {ι : Type*}
    (A : ι → X.Opens) (hAaff : ∀ i, IsAffineOpen (A i)) (hAY : ∀ i, A i ≤ Y)
    (hcov : ∀ y ∈ Y, ∃ i, y ∈ A i)
    (hint : ∀ i j, IsCompact ((A i : Set X) ∩ (A j : Set X))) :
    IsQuasiSeparated (Y : Set X) := by
  have himg : ∀ i, Y.ι ''ᵁ (Y.ι ⁻¹ᵁ A i) = A i := by
    intro i
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr (hAY i)
  rw [isQuasiSeparated_iff_quasiSeparatedSpace _ Y.isOpen]
  refine Scheme.quasiSeparatedSpace_of_isOpenCover (X := Y.toScheme) (fun i => Y.ι ⁻¹ᵁ A i)
    (TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun y _ => ?_))
    (fun i => (Y.ι.isAffineOpen_iff_of_isOpenImmersion).mp (by rw [himg i]; exact hAaff i))
    ?_
  · obtain ⟨i, hi⟩ := hcov (Y.ι.base y) y.2
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i j
    have hsub : ((Y.ι ⁻¹ᵁ A i : Y.toScheme.Opens) : Set Y.toScheme) ∩ (Y.ι ⁻¹ᵁ A j) =
        Y.ι.base ⁻¹' ((A i : Set X) ∩ (A j : Set X)) := rfl
    rw [hsub, Y.ι.isOpenEmbedding.isEmbedding.isCompact_iff,
      Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι,
      Set.inter_eq_self_of_subset_left (Set.inter_subset_left.trans (hAY i))]
    exact hint i j

/-- The intersection of an affine open with the basic open of a function on a larger open is affine.
-/
theorem isAffineOpen_inf_basicOpen {X : Scheme.{u}} {A Y : X.Opens} (hA : IsAffineOpen A)
    (hAY : A ≤ Y) (g : Γ(X, Y)) : IsAffineOpen (A ⊓ X.basicOpen g) := by
  have h := hA.basicOpen (X.presheaf.map (homOfLE hAY).op g)
  rwa [Scheme.basicOpen_res] at h

/-! ### Ampleness on an open subscheme, read on the ambient scheme -/

section Translate

open DCAG.AmplePullbackPart1 (sectionOfRestrictGlobalSection)
open DCAG.NonvanishingLocusRestrict (restrictSection
  restrictSection_sectionOfRestrictGlobalSection mem_nonvanishingLocus_restrictSection_iff
  mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection)
open DCAG.SectionPowerOpen (nonvanishingOpenOn isAffineOpen_nonvanishingOpenOn_iff)

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L] (A : X.Opens)

/-- The restriction of `L` to an open `A` is ample if and only if `A` is quasi-compact and every
point of `A` lies in an affine nonvanishing open of a section over `A` of a positive tensor power of
`L`. -/
theorem isAmple_pullbackModule_iff :
    IsAmple A.toScheme (DCAG.AmpleLocallyClosed.pullbackModule A.ι L) ↔
      CompactSpace A.toScheme ∧ ∀ y ∈ A, ∃ n : ℕ, 1 ≤ n ∧
        ∃ s : Γ(tensorPowModule X L (n : ℤ), A),
          IsAffineOpen (nonvanishingOpenOn (tensorPowModule X L (n : ℤ)) A s) ∧
            y ∈ nonvanishingOpenOn (tensorPowModule X L (n : ℤ)) A s := by
  refine Iff.trans (Iff.trans (isAmple_iff A.toScheme _)
    (DCAG.RelativeVeryAmple.isAmpleForPowers_congr_nat
      (pow' := fun m : ℤ => DCAG.AmpleLocallyClosed.pullbackModule A.ι (tensorPowModule X L m))
      fun n : ℕ => (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso A.ι L n).symm))
    (Iff.trans (isAmpleForPowers_iff A.toScheme _) ?_)
  refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h x => ?_⟩
  · obtain ⟨n, hn, t, U', hU', hyU', hU'aff⟩ := h ⟨y, hy⟩
    refine ⟨n, hn, sectionOfRestrictGlobalSection A (tensorPowModule X L (n : ℤ)) t, ?_, ?_⟩
    · rw [isAffineOpen_nonvanishingOpenOn_iff,
        restrictSection_sectionOfRestrictGlobalSection]
      have he : DCAG.NonvanishingOpen.nonvanishingOpen A.toScheme
          (DCAG.AmpleLocallyClosed.pullbackModule A.ι (tensorPowModule X L (n : ℤ))) t = U' :=
        Opens.ext (by rw [DCAG.NonvanishingOpen.coe_nonvanishingOpen, hU'])
      rw [he]
      exact hU'aff
    · refine (mem_nonvanishingLocus_iff_of_sectionOfRestrictGlobalSection A _ t ⟨y, hy⟩).mp ?_
      rw [← hU']
      exact hyU'
  · obtain ⟨n, hn, s, haff, hmem⟩ := h (A.ι.base x) x.2
    exact ⟨n, hn, restrictSection A _ s,
      DCAG.NonvanishingOpen.nonvanishingOpen A.toScheme _ _, rfl,
      (mem_nonvanishingLocus_restrictSection_iff A _ s x).mpr hmem,
      (isAffineOpen_nonvanishingOpenOn_iff _ A s).mp haff⟩

end Translate

/-! ### Extending a section from a basic open -/

section Extend

open DCAG.NonvanishingLocusRestrict (nonvanishingLocusOn nonvanishingLocusOn_subset
  nonvanishingLocusOn_res nonvanishingLocusOn_smul)

/-- Let `M` be quasi-coherent, `Y` a quasi-compact and quasi-separated open and `g` a function on
`Y`. For every section of `M` over the basic open of `g` there is a section over `Y` with the same
nonvanishing locus. -/
theorem exists_section_nonvanishingLocusOn_eq {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] {Y : X.Opens} (hYcpt : IsCompact (Y : Set X))
    (hqs : IsQuasiSeparated (Y : Set X)) (g : Γ(X, Y)) (s : Γ(M, X.basicOpen g)) :
    ∃ u : Γ(M, Y), nonvanishingLocusOn M Y u = nonvanishingLocusOn M (X.basicOpen g) s := by
  have hbo : Y ⊓ X.basicOpen g = X.basicOpen g := inf_eq_right.mpr (X.basicOpen_le g)
  obtain ⟨w, k, hk⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_res_eq_pow_smul_of_isCompact M g hqs Y hYcpt le_rfl
      (M.presheaf.map (homOfLE (inf_le_right : Y ⊓ X.basicOpen g ≤ X.basicOpen g)).op s)
  have hD : X.basicOpen (X.presheaf.map
      (homOfLE (inf_le_left : Y ⊓ X.basicOpen g ≤ Y)).op g) = Y ⊓ X.basicOpen g := by
    rw [Scheme.basicOpen_res]
    exact inf_eq_left.mpr inf_le_right
  have h := nonvanishingLocusOn_res M (inf_le_left : Y ⊓ X.basicOpen g ≤ Y) (g • w)
  have hs := nonvanishingLocusOn_res M (inf_le_right : Y ⊓ X.basicOpen g ≤ X.basicOpen g) s
  have hg := nonvanishingLocusOn_smul M g w
  refine ⟨g • w, ?_⟩
  rw [Scheme.Modules.map_smul M (homOfLE (inf_le_left : Y ⊓ X.basicOpen g ≤ Y)) g w, hk, smul_smul,
    ← pow_succ', nonvanishingLocusOn_smul, X.basicOpen_pow _ (Nat.succ_pos k), hD, hs, hg, hbo,
    ← Set.inter_assoc, ← Set.inter_assoc, Set.inter_self] at h
  rw [hg, ← h]
  exact Set.inter_eq_self_of_subset_right (nonvanishingLocusOn_subset M (X.basicOpen g) s)

end Extend

/-! ### Gluing ampleness along a cover by basic opens -/

section Glue

open DCAG.NonvanishingLocusRestrict (nonvanishingLocusOn)
open DCAG.SectionPowerOpen (nonvanishingOpenOn)

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L] (Y : X.Opens)

/-- An open covered by basic opens whose pairwise intersections are quasi-separated is
quasi-separated. -/
theorem isQuasiSeparated_of_basicOpen_cover {ι : Type*} (b : ι → Γ(X, Y))
    (hcov : ∀ y ∈ Y, ∃ i, y ∈ X.basicOpen (b i))
    (hqs : ∀ i j, IsQuasiSeparated ((X.basicOpen (b i) ⊓ X.basicOpen (b j) : X.Opens) : Set X)) :
    IsQuasiSeparated (Y : Set X) := by
  refine isQuasiSeparated_of_affine_cover Y
    (ι := Σ i : ι, {A : X.Opens // IsAffineOpen A ∧ A ≤ X.basicOpen (b i)})
    (fun p => p.2.1) (fun p => p.2.2.1)
    (fun p => p.2.2.2.trans (X.basicOpen_le (b p.1))) ?_ ?_
  · intro y hy
    obtain ⟨i, hi⟩ := hcov y hy
    obtain ⟨-, ⟨A, hA, rfl⟩, hyA, hAB⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hi (X.basicOpen (b i)).isOpen
    exact ⟨⟨i, ⟨A, hA, hAB⟩⟩, hyA⟩
  · rintro ⟨i, A₁, hA₁, hA₁B⟩ ⟨j, A₂, hA₂, hA₂B⟩
    have h1 : IsAffineOpen (A₁ ⊓ X.basicOpen (b j)) :=
      isAffineOpen_inf_basicOpen hA₁ (hA₁B.trans (X.basicOpen_le (b i))) (b j)
    have h2 : IsAffineOpen (A₂ ⊓ X.basicOpen (b i)) :=
      isAffineOpen_inf_basicOpen hA₂ (hA₂B.trans (X.basicOpen_le (b j))) (b i)
    have heq : ((A₁ : X.Opens) : Set X) ∩ ((A₂ : X.Opens) : Set X) =
        ((A₁ ⊓ X.basicOpen (b j) : X.Opens) : Set X) ∩
          ((A₂ ⊓ X.basicOpen (b i) : X.Opens) : Set X) :=
      Set.ext fun z => ⟨fun hz => ⟨⟨hz.1, hA₂B hz.2⟩, hz.2, hA₁B hz.1⟩,
        fun hz => ⟨hz.1.1, hz.2.1⟩⟩
    rw [heq]
    exact hqs i j _ _ (fun z hz => ⟨hA₁B hz.1, hz.2⟩) (A₁ ⊓ X.basicOpen (b j)).isOpen
      h1.isCompact (fun z hz => ⟨hz.2, hA₂B hz.1⟩) (A₂ ⊓ X.basicOpen (b i)).isOpen h2.isCompact

/-- Let `Y` be a quasi-compact open covered by basic opens. If `L` is ample on them and on their
pairwise intersections, it is ample on `Y`. -/
theorem isAmple_of_basicOpen_cover (hYc : CompactSpace Y.toScheme) {ι : Type*} (b : ι → Γ(X, Y))
    (hcov : ∀ y ∈ Y, ∃ i, y ∈ X.basicOpen (b i))
    (hample : ∀ i, IsAmple (X.basicOpen (b i)).toScheme
      (DCAG.AmpleLocallyClosed.pullbackModule (X.basicOpen (b i)).ι L))
    (hample₂ : ∀ i j, IsAmple (X.basicOpen (b i) ⊓ X.basicOpen (b j)).toScheme
      (DCAG.AmpleLocallyClosed.pullbackModule (X.basicOpen (b i) ⊓ X.basicOpen (b j)).ι L)) :
    IsAmple Y.toScheme (DCAG.AmpleLocallyClosed.pullbackModule Y.ι L) := by
  have hYcpt : IsCompact (Y : Set X) := isCompact_iff_compactSpace.mpr hYc
  have hqs : IsQuasiSeparated (Y : Set X) :=
    isQuasiSeparated_of_basicOpen_cover Y b hcov fun i j ↦
      (isQuasiSeparated_iff_quasiSeparatedSpace _
        (X.basicOpen (b i) ⊓ X.basicOpen (b j)).isOpen).mpr
        (DCAG.AmplePullbackPart1.quasiSeparatedSpace_of_isAmple _ (hample₂ i j))
  rw [isAmple_pullbackModule_iff]
  refine ⟨hYc, fun y hy => ?_⟩
  obtain ⟨i, hyi⟩ := hcov y hy
  obtain ⟨n, hn, s, haff, hmem⟩ :=
    ((isAmple_pullbackModule_iff L (X.basicOpen (b i))).mp (hample i)).2 y hyi
  have : (tensorPowModule X L (n : ℤ)).IsQuasicoherent :=
    DCAG.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule L (n : ℤ)
  obtain ⟨u, hu⟩ := exists_section_nonvanishingLocusOn_eq (tensorPowModule X L (n : ℤ))
    hYcpt hqs (b i) s
  refine ⟨n, hn, u, ?_, ?_⟩
  · have he : nonvanishingOpenOn (tensorPowModule X L (n : ℤ)) Y u
        = nonvanishingOpenOn (tensorPowModule X L (n : ℤ)) (X.basicOpen (b i)) s := Opens.ext hu
    rw [he]
    exact haff
  · change y ∈ nonvanishingLocusOn (tensorPowModule X L (n : ℤ)) Y u
    rw [hu]
    exact hmem

end Glue

/-! ### Relative ampleness is local on the base -/

/-- Let `L` be ample on `f⁻¹(V)`. For a function `r` on an affine open `W` of `S` whose basic open
is contained in `V`, the module `L` is ample on the basic open of the inverse image of `r`. -/
private theorem isAmple_basicOpen_app_of_le {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    (L : X.Modules) [IsInvertibleModule X L] {V W : S.Opens} (hW : IsAffineOpen W)
    (hV : IsAmple (f ⁻¹ᵁ V).toScheme (DCAG.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ V).ι L))
    (r : Γ(S, W)) (hr : S.basicOpen r ≤ V) :
    IsAmple (X.basicOpen (f.app W r)).toScheme
      (DCAG.AmpleLocallyClosed.pullbackModule (X.basicOpen (f.app W r)).ι L) := by
  have hpre : X.basicOpen (f.app W r) = f ⁻¹ᵁ S.basicOpen r := (f.preimage_basicOpen r).symm
  refine DCAG.RelativeAmpleComposition.isAmple_restrict_of_le (Z := f ⁻¹ᵁ V) ?_ L hV
    (isCompact_iff_compactSpace.mp ?_)
  · rw [hpre]
    exact fun z hz => hr hz
  · rw [hpre]
    exact f.isCompact_preimage (hW.basicOpen r).isCompact

/-- **Stacks 01VJ, (3) ⟹ (1).** Let `f : X ⟶ S` be a quasi-compact morphism of schemes and `L` an
invertible module on `X`. If every point of `S` has an affine open neighbourhood `V` such that `L`
is ample on `f⁻¹(V)`, then `L` is ample relative to `f`. -/
@[stacks 01VJ "(3) implies (1): relative ampleness may be checked on an affine open covering",
  ega "II 4.6.4" "Sufficiency",
  ega "II 8.10.6" "partial"]
theorem isRelativelyAmple_of_forall_exists_isAmple {X S : Scheme.{u}} (f : X ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] (hf : QuasiCompact f)
    (hcov : ∀ x : S, ∃ V : S.Opens, IsAffineOpen V ∧ x ∈ V ∧
      IsAmple (f ⁻¹ᵁ V).toScheme (DCAG.AmpleLocallyClosed.pullbackModule (f ⁻¹ᵁ V).ι L)) :
    DCAG.RelativeAmple.IsRelativelyAmple f L := by
  classical
  have := hf
  choose V hVaff hxV hVample using hcov
  refine ⟨hf, fun W hW => ?_⟩
  have hbasic : ∀ x : S, ∃ c : Γ(S, W), (x ∈ W → x ∈ S.basicOpen c) ∧ S.basicOpen c ≤ V x := by
    intro x
    by_cases hx : x ∈ W
    · obtain ⟨c, hcV, hxc⟩ := hW.exists_basicOpen_le (⟨x, hxV x⟩ : V x) hx
      exact ⟨c, fun _ => hxc, hcV⟩
    · exact ⟨0, fun h => absurd h hx, by simp⟩
  choose c hcmem hcle using hbasic
  have hmul (x z : S) : X.basicOpen (f.app W (c x)) ⊓ X.basicOpen (f.app W (c z)) =
      X.basicOpen (f.app W (c x * c z)) := by
    rw [map_mul, Scheme.basicOpen_mul]
  refine isAmple_of_basicOpen_cover L (f ⁻¹ᵁ W)
    (DCAG.RelativeAmpleComposition.compactSpace_preimage_of_isCompact f W hW.isCompact)
    (fun x : S => f.app W (c x)) (fun y hy => ⟨f.base y, ?_⟩)
    (fun x => isAmple_basicOpen_app_of_le f L hW (hVample x) (c x) (hcle x)) fun x z => ?_
  · rw [← f.preimage_basicOpen]
    exact hcmem (f.base y) hy
  · rw [hmul x z]
    refine isAmple_basicOpen_app_of_le f L hW (hVample x) (c x * c z) (le_trans ?_ (hcle x))
    rw [Scheme.basicOpen_mul]
    exact inf_le_left

end DCAG.RelativeAmpleLocalOnBase

end
