/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeTheoreticSupport/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport
import Mathlib.AlgebraicGeometry.Stalk
import SchemeTheory.Divisors.AssociatedPoints
import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic

/-!
# The scheme-theoretic support of a coherent module

Let `F` be a coherent module on a locally Noetherian scheme.

## Main definitions

* `AlgebraicGeometry.annihilatorIdeal`: the ideal sheaf of functions that annihilate `F`. Its
  closed subscheme is the scheme-theoretic support.

## Main results

* `AlgebraicGeometry.ideal_annihilatorIdeal`: its ideal on an affine open is the annihilator of the
  sections.
* `AlgebraicGeometry.exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal`: `F` is the
  pushforward of a coherent module on its scheme-theoretic support.
* `AlgebraicGeometry.supp_eq_support_annihilatorIdeal`: the support of `F` is that of the ideal
  sheaf.
* `AlgebraicGeometry.supp_eq_univ_of_pushforward_iso_annihilatorIdeal`: a module on the
  scheme-theoretic support with pushforward `F` has full support.
* `AlgebraicGeometry.hasNoEmbeddedPoints_subscheme_annihilatorIdeal`: if `F` has no embedded
  associated points, the scheme-theoretic support has no embedded points.

## References

* [Stacks Project, Tag 02OM](https://stacks.math.columbia.edu/tag/02OM)
* [Stacks Project, Tag 02M8](https://stacks.math.columbia.edu/tag/02M8)
* [Stacks Project, Tag 00L2](https://stacks.math.columbia.edu/tag/00L2)
* [Stacks Project, Tag 087T](https://stacks.math.columbia.edu/tag/087T)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.CoherenceCriteria
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The annihilators of the sections of a coherent module are compatible with restriction to a basic
open. -/
theorem annihilator_map_basicOpen
    (F : X.Modules) [F.IsCoherent] (U : X.affineOpens) (f : Γ(X, U.1)) :
    Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
        (Module.annihilator Γ(X, U.1) Γ(F, U.1)) =
      Module.annihilator Γ(X, X.basicOpen f) Γ(F, X.basicOpen f) := by
  obtain ⟨_, _⟩ := isQuasicoherent_isFiniteType_of_isCoherent F
  exact Scheme.Modules.map_annihilator_sections_basicOpen F U f

/-- The annihilators of the sections of a coherent module on a locally Noetherian scheme form an
ideal sheaf; the closed subscheme it cuts out is the scheme-theoretic support of the module. -/
@[stacks 02OM "the ideal sheaf cutting out the support",
  ega "IV 4.6.16",
  ega "IV 4.6.18",
  sga "4 XVII 6.3.4" "special case"]
noncomputable def annihilatorIdeal [IsLocallyNoetherian X] (F : X.Modules) [F.IsCoherent] :
    X.IdealSheafData where
  ideal U := Module.annihilator Γ(X, U.1) Γ(F, U.1)
  map_ideal_basicOpen U f := annihilator_map_basicOpen F U f

/-- The ideal of `annihilatorIdeal F` on an affine open is the annihilator of the sections
there. -/
@[simp]
theorem ideal_annihilatorIdeal [IsLocallyNoetherian X] (F : X.Modules) [F.IsCoherent]
    (U : X.affineOpens) :
    (annihilatorIdeal F).ideal U = Module.annihilator Γ(X, U.1) Γ(F, U.1) :=
  rfl

/-- A section of the structure sheaf that vanishes on the scheme-theoretic support annihilates the
module. -/
theorem annihilatorIdeal_smul_eq_zero [IsLocallyNoetherian X] (F : X.Modules) [F.IsCoherent]
    (U : X.Opens) (a : Γ(X, U)) (ha : ((annihilatorIdeal F).subschemeι.app U).hom a = 0)
    (m : Γ(F, U)) : a • m = 0 := by
  apply F.isSheaf.section_ext (U := op U)
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  refine ⟨V, hVU, hxV, ?_⟩
  set i := (annihilatorIdeal F).subschemeι
  have hpre : i ⁻¹ᵁ V ≤ i ⁻¹ᵁ U := fun z hz ↦ hVU hz
  have hmap : i.appLE V (i ⁻¹ᵁ V) le_rfl (X.presheaf.map (homOfLE hVU).op a) = 0 := by
    have h₁ : i.appLE U (i ⁻¹ᵁ U) le_rfl a = 0 := by
      simpa [Scheme.Hom.appLE] using ha
    have hrestrict : i.appLE U (i ⁻¹ᵁ V) hpre a = 0 := by
      have hcomp := congrArg (fun f ↦ f.hom a)
        (i.appLE_map (U := U) (V := i ⁻¹ᵁ U) le_rfl (homOfLE hpre).op)
      rw [CommRingCat.hom_comp, RingHom.comp_apply, h₁] at hcomp
      simpa [Scheme.Hom.appLE] using hcomp.symm
    have hlocal := congrArg (fun f ↦ f.hom a)
      (i.map_appLE (U := V) (U' := U) (V := i ⁻¹ᵁ V) le_rfl (homOfLE hVU).op)
    simpa [Scheme.Hom.appLE] using hlocal.trans hrestrict
  have hmemAnn : X.presheaf.map (homOfLE hVU).op a ∈
      Module.annihilator Γ(X, V) Γ(F, V) := by
    rw [← ideal_annihilatorIdeal F ⟨V, hV⟩, ← (annihilatorIdeal F).ker_subschemeι_app ⟨V, hV⟩]
    simpa [Scheme.Hom.appLE] using hmap
  calc F.presheaf.map (homOfLE hVU).op (a • m)
      = X.presheaf.map (homOfLE hVU).op a • F.presheaf.map (homOfLE hVU).op m :=
        F.map_smul (homOfLE hVU) a m
    _ = 0 := Module.mem_annihilator.mp hmemAnn _
    _ = F.presheaf.map (homOfLE hVU).op 0 := by simp

/-- A coherent module on a locally Noetherian scheme is the direct image of a coherent module on its
scheme-theoretic support ([Stacks, Tag 02OM]). -/
@[stacks 02OM "existence of the coherent module on the support"]
theorem exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] :
    ∃ G : (annihilatorIdeal F).subscheme.Modules, G.IsCoherent ∧
      Nonempty ((Scheme.Modules.pushforward (annihilatorIdeal F).subschemeι).obj G ≅ F) :=
  exists_isCoherent_pushforward_iso_of_smul_eq_zero (annihilatorIdeal F).subschemeι F
    (annihilatorIdeal_smul_eq_zero F)

/-- On an affine open, the zero locus of the annihilator of the module of sections is the support of
that module. -/
@[sga "2 III 1.2" "special case"]
private theorem mem_zeroLocus_annihilator_iff [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (U : X.affineOpens) {x : X} (hxU : x ∈ U.1) :
    x ∈ X.zeroLocus (U := U.1) (Module.annihilator Γ(X, U.1) Γ(F, U.1)) ↔
      U.2.primeIdealOf ⟨x, hxU⟩ ∈ Module.support Γ(X, U.1) Γ(F, U.1) := by
  have _ : Module.Finite Γ(X, U.1) Γ(F, U.1) := moduleFinite_sections F U
  set p := U.2.primeIdealOf ⟨x, hxU⟩
  have hpoint : U.2.fromSpec p = x := U.2.fromSpec_primeIdealOf ⟨x, hxU⟩
  have hbasic (s : Γ(X, U.1)) : x ∈ X.basicOpen s ↔ p ∈ PrimeSpectrum.basicOpen s :=
    (congrArg (· ∈ X.basicOpen s) hpoint.symm).to_iff.trans
      (SetLike.ext_iff.mp (U.2.fromSpec_preimage_basicOpen s) p)
  rw [Scheme.mem_zeroLocus_iff, Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]
  simp only [SetLike.mem_coe, Set.subset_def]
  refine ⟨fun h s hs ↦ ?_, fun h s hs hx ↦ ?_⟩
  · by_contra hsp
    exact h s hs ((hbasic s).2 ((PrimeSpectrum.mem_basicOpen s p).2 hsp))
  · exact (PrimeSpectrum.mem_basicOpen s p).1 ((hbasic s).1 hx) (h s hs)

/-- The support of a coherent module is the support of its annihilator ideal sheaf ([Stacks, Tag
02OM]). -/
@[ega "III 4.1.10" "partial"]
theorem supp_eq_support_annihilatorIdeal [IsLocallyNoetherian X] (F : X.Modules) [F.IsCoherent] :
    SheafOfModules.supp F = ((annihilatorIdeal F).support : Set X) := by
  have _ : F.IsQuasicoherent := (isQuasicoherent_isFiniteType_of_isCoherent F).1
  ext x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have h₃ : x ∈ (annihilatorIdeal F).support ↔
      x ∈ X.zeroLocus (U := U) ((annihilatorIdeal F).ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.mem_support_iff_of_mem hxU
  exact (Scheme.Modules.mem_support_sections_iff_mem_supp F ⟨U, hU⟩ x hxU).symm.trans
    ((mem_zeroLocus_annihilator_iff F ⟨U, hU⟩ hxU).symm.trans h₃.symm)

/-- A module on the scheme-theoretic support of a coherent module `ℱ` whose direct image is `ℱ` has
full support ([Stacks, Tag 02OM]). -/
theorem supp_eq_univ_of_pushforward_iso_annihilatorIdeal [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (G : (annihilatorIdeal F).subscheme.Modules)
    (e : (Scheme.Modules.pushforward (annihilatorIdeal F).subschemeι).obj G ≅ F) :
    SheafOfModules.supp G = Set.univ := by
  set i := (annihilatorIdeal F).subschemeι
  ext z
  simp only [Set.mem_univ, iff_true]
  rw [SheafOfModules.mem_supp_iff_nontrivial_stalk
    (X := TopCat.of (annihilatorIdeal F).subscheme)
    (R := (annihilatorIdeal F).subscheme.ringCatSheaf) (F := G)]
  have hx : i.base z ∈ SheafOfModules.supp F := by
    rw [supp_eq_support_annihilatorIdeal F, ← (annihilatorIdeal F).range_subschemeι]
    exact ⟨z, rfl⟩
  have hF : Nontrivial (((Scheme.Modules.toPresheaf X).obj F).stalk (i.base z)) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk F (i.base z)).mp hx
  set T := Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (i.base z)
  have _ : Nontrivial (T.obj F) := hF
  set ψ := (T.mapIso e.symm).hom
  have _ : IsIso ψ := inferInstance
  have hpush :
      Nontrivial ((i.base _* (Scheme.Modules.toPresheaf _).obj G).stalk (i.base z)) := by
    change Nontrivial (T.obj ((Scheme.Modules.pushforward i).obj G))
    obtain ⟨a, b, hab⟩ := exists_pair_ne (T.obj F)
    exact ⟨ConcreteCategory.hom ψ a, ConcreteCategory.hom ψ b,
      fun heq ↦ hab ((ConcreteCategory.bijective_of_isIso ψ).1 heq)⟩
  set P := (Scheme.Modules.toPresheaf (annihilatorIdeal F).subscheme).obj G
  set α := P.stalkPushforward Ab i.base z
  have _ : IsIso α := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    Ab i.isClosedEmbedding.isInducing P z
  obtain ⟨a, b, hab⟩ := hpush
  exact ⟨ConcreteCategory.hom α a, ConcreteCategory.hom α b,
    fun heq ↦ hab ((ConcreteCategory.bijective_of_isIso α).1 heq)⟩

/-! ### Absence of embedded points on the scheme-theoretic support -/

/-- Over a Noetherian ring the two notions of associated prime agree. -/
private theorem associatedPrime_mem_iff_stacks {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] {p : Ideal R} :
    p ∈ associatedPrimes R M ↔ IsStrictlyAssociatedPrime R M p := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  exact ⟨fun ⟨hp, m, hm⟩ ↦ ⟨hp, m, by simpa only [Submodule.colon_span] using hm.symm⟩,
    fun ⟨hp, m, hm⟩ ↦ ⟨hp, m, by simpa only [Submodule.colon_span] using hm.symm⟩⟩

/-- If a coherent module on a locally Noetherian scheme has no embedded associated points, then its
sections over an affine open have no embedded associated primes. -/
private theorem sections_hasNoEmbeddedAssociatedPrimes [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsQuasicoherent] (hF : HasNoEmbeddedAssociatedPoints F)
    (U : X.Opens) (hU : IsAffineOpen U) :
    HasNoEmbeddedAssociatedPrimes Γ(X, U) Γ(F, U) := by
  have _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  intro p hp q hq hqp
  have hpStack : IsStrictlyAssociatedPrime Γ(X, U) Γ(F, U) p := associatedPrime_mem_iff_stacks.mp hp
  have hqStack : IsStrictlyAssociatedPrime Γ(X, U) Γ(F, U) q := associatedPrime_mem_iff_stacks.mp hq
  set xp : PrimeSpectrum Γ(X, U) := ⟨p, hpStack.1⟩
  set xq : PrimeSpectrum Γ(X, U) := ⟨q, hqStack.1⟩
  have hxU : hU.fromSpec xp ∈ U := hU.range_fromSpec.subset ⟨xp, rfl⟩
  have hyU : hU.fromSpec xq ∈ U := hU.range_fromSpec.subset ⟨xq, rfl⟩
  have hpx : hU.primeIdealOf ⟨hU.fromSpec xp, hxU⟩ = xp :=
    hU.fromSpec.isOpenEmbedding.injective (by rw [hU.fromSpec_primeIdealOf])
  have hqx : hU.primeIdealOf ⟨hU.fromSpec xq, hyU⟩ = xq :=
    hU.fromSpec.isOpenEmbedding.injective (by rw [hU.fromSpec_primeIdealOf])
  have hxAssoc : DCAG.Divisors.IsAssociatedPoint F (hU.fromSpec xp) :=
    (isAssociatedPrime_sections_iff_isAssociatedPoint_of_isLocallyNoetherian F U hU hxU).mp
      (by rw [hpx]; exact hpStack)
  have hyAssoc : DCAG.Divisors.IsAssociatedPoint F (hU.fromSpec xq) :=
    (isAssociatedPrime_sections_iff_isAssociatedPoint_of_isLocallyNoetherian F U hU hyU).mp
      (by rw [hqx]; exact hqStack)
  have hspec : hU.fromSpec xq ⤳ hU.fromSpec xp :=
    ((PrimeSpectrum.le_iff_specializes xq xp).mp hqp).map hU.fromSpec.continuous
  by_contra hne
  exact hF (hU.fromSpec xp) ⟨hxAssoc, hU.fromSpec xq, hyAssoc, hspec, fun hyx ↦
    hne (congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective hyx))⟩

/-- If a coherent module on a locally Noetherian scheme has no embedded associated points, then the
ring of functions of its scheme-theoretic support over an affine open has no embedded associated
primes. -/
private theorem hasNoEmbeddedAssociatedPrimes_sections_subscheme [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (hF : HasNoEmbeddedAssociatedPoints F) {U : X.Opens}
    (hU : IsAffineOpen U) :
    HasNoEmbeddedAssociatedPrimes
      Γ((annihilatorIdeal F).subscheme, (annihilatorIdeal F).subschemeι ⁻¹ᵁ U)
      Γ((annihilatorIdeal F).subscheme, (annihilatorIdeal F).subschemeι ⁻¹ᵁ U) := by
  have _ : F.IsQuasicoherent := (isQuasicoherent_isFiniteType_of_isCoherent F).1
  have _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have _ : IsLocallyNoetherian (annihilatorIdeal F).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (annihilatorIdeal F).subschemeι
  have _ : IsNoetherianRing
      Γ((annihilatorIdeal F).subscheme, (annihilatorIdeal F).subschemeι ⁻¹ᵁ U) :=
    IsLocallyNoetherian.component_noetherian ⟨_, hU.preimage (annihilatorIdeal F).subschemeι⟩
  have _ : Module.Finite Γ(X, U) Γ(F, U) := moduleFinite_sections F ⟨U, hU⟩
  exact AlgebraicGeometry.hasNoEmbeddedAssociatedPrimes_of_ringEquiv
    (((annihilatorIdeal F).subschemeObjIso ⟨U, hU⟩).commRingCatIsoToRingEquiv.trans
      (Ideal.quotientEquivAlgOfEq Γ(X, U) (ideal_annihilatorIdeal F ⟨U, hU⟩)))
    (hasNoEmbeddedAssociatedPrimes_quotient_annihilator Γ(X, U) Γ(F, U)
      (sections_hasNoEmbeddedAssociatedPrimes F hF U hU))

/-- If a coherent module on a locally Noetherian scheme has no embedded associated points, then the
closed subscheme cut out by its annihilator has no embedded points ([Stacks, Tag 02OM]). -/
@[stacks 02OM "absence of embedded points on the support"]
theorem hasNoEmbeddedPoints_subscheme_annihilatorIdeal [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsCoherent] (hF : HasNoEmbeddedAssociatedPoints F) :
    HasNoEmbeddedPoints (annihilatorIdeal F).subscheme := by
  set Z := (annihilatorIdeal F).subscheme
  set ι := (annihilatorIdeal F).subschemeι
  have _ : IsLocallyNoetherian Z := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian ι
  rintro z ⟨hz, y, hy, hspec, hne⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ι z)) isOpen_univ
  have hV : IsAffineOpen (ι ⁻¹ᵁ U) := hU.preimage ι
  have hyV : y ∈ ι ⁻¹ᵁ U := (hspec.map ι.continuous).mem_open U.2 hxU
  have _ : IsNoetherianRing Γ(Z, ι ⁻¹ᵁ U) := IsLocallyNoetherian.component_noetherian ⟨_, hV⟩
  have _ : (SheafOfModules.unit Z.ringCatSheaf).IsQuasicoherent :=
    (isQuasicoherent_isFiniteType_of_isCoherent (SheafOfModules.unit Z.ringCatSheaf)).1
  have hass {w : Z} (hw : w ∈ ι ⁻¹ᵁ U)
      (h : DCAG.Divisors.IsAssociatedPoint (SheafOfModules.unit Z.ringCatSheaf) w) :
      (hV.primeIdealOf ⟨w, hw⟩).asIdeal ∈ associatedPrimes Γ(Z, ι ⁻¹ᵁ U) Γ(Z, ι ⁻¹ᵁ U) :=
    associatedPrime_mem_iff_stacks.mpr
      ((isAssociatedPrime_sections_iff_isAssociatedPoint_of_isLocallyNoetherian
        (SheafOfModules.unit Z.ringCatSheaf) (ι ⁻¹ᵁ U) hV hw).mpr h)
  have hle : (hV.primeIdealOf ⟨y, hyV⟩).asIdeal ≤ (hV.primeIdealOf ⟨z, hxU⟩).asIdeal := by
    refine (PrimeSpectrum.le_iff_specializes _ _).mpr
      (hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp ?_)
    simpa only [IsAffineOpen.fromSpec_primeIdealOf] using hspec
  have hpoint := congrArg hV.fromSpec (PrimeSpectrum.ext
    (hasNoEmbeddedAssociatedPrimes_sections_subscheme F hF hU (hass hxU hz) (hass hyV hy) hle))
  exact hne (by simpa only [IsAffineOpen.fromSpec_primeIdealOf] using hpoint)

/-- A coherent module without embedded associated points on a locally Noetherian scheme is the
direct image of a coherent module with full support on a closed subscheme without embedded points
([Stacks, Tag 02OM]). -/
@[stacks 02OM "the descended module on a support without embedded points"]
theorem exists_isCoherent_pushforward_iso_of_hasNoEmbeddedAssociatedPoints [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (hF : HasNoEmbeddedAssociatedPoints F) :
    HasNoEmbeddedPoints (annihilatorIdeal F).subscheme ∧
      ∃ G : (annihilatorIdeal F).subscheme.Modules, G.IsCoherent ∧
        SheafOfModules.supp G = Set.univ ∧
        Nonempty ((Scheme.Modules.pushforward (annihilatorIdeal F).subschemeι).obj G ≅ F) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_isCoherent_pushforward_iso_subschemeι_annihilatorIdeal F
  exact ⟨hasNoEmbeddedPoints_subscheme_annihilatorIdeal F hF,
    G, hG, supp_eq_univ_of_pushforward_iso_annihilatorIdeal F G e, ⟨e⟩⟩

end AlgebraicGeometry

end
