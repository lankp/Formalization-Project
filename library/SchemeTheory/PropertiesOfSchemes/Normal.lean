/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/Normal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
public import SchemeTheory.PropertiesOfSchemes.FunctionField.SectionsIntersectionStalks

/-!
# Normal schemes

A scheme is normal if its local rings are normal domains.

## Main definitions

* `AlgebraicGeometry.IsNormal`: normal schemes.

## Main results

* `AlgebraicGeometry.isNormal_tfae`: normality is equivalent to normality of the rings of sections
  of all affine opens, or of those of an affine open cover, and is local on an open cover ([Stacks,
  Tag 033J]).
* `AlgebraicGeometry.isNormal_iff_forall_affineOpen_normal`: an integral scheme is normal if and
  only if the rings of sections of the nonempty affine opens are normal domains ([Stacks, Tag
  033L]).
* `AlgebraicGeometry.isReduced_of_isNormal`: a normal scheme is reduced ([Stacks, Tag 033K]).
* `AlgebraicGeometry.normal_globalSections`: the global sections of an integral normal scheme form a
  normal domain ([Stacks, Tag 0358]).
* `AlgebraicGeometry.isNormal_iff_exists_iso_coproduct`: a scheme whose quasi-compact opens have
  finitely many irreducible components is normal if and only if it is a disjoint union of integral
  normal schemes ([Stacks, Tag 0357]).

## References

* [Stacks Project, Tag 033I](https://stacks.math.columbia.edu/tag/033I)
* [Stacks Project, Tag 033J](https://stacks.math.columbia.edu/tag/033J)
* [Stacks Project, Tag 033K](https://stacks.math.columbia.edu/tag/033K)
* [Stacks Project, Tag 033L](https://stacks.math.columbia.edu/tag/033L)
* [Stacks Project, Tag 0357](https://stacks.math.columbia.edu/tag/0357)
* [Stacks Project, Tag 0358](https://stacks.math.columbia.edu/tag/0358)
* [Grothendieck and Dieudonné, *Éléments de géométrie algébrique*][EGA], 0, 4.1.4
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme is normal if its local rings are normal domains ([Stacks, Tag 033I]). -/
@[stacks 033I] class IsNormal (X : Scheme.{u}) : Prop where
  /-- Every local ring of a normal scheme is a domain. -/
  stalk_isDomain (x : X) : IsDomain (X.presheaf.stalk x)
  /-- Every local ring of a normal scheme is normal. -/
  stalk_normal (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x)

attribute [instance] IsNormal.stalk_isDomain

/-- A scheme is normal if and only if its local rings are normal domains. -/
@[simp] theorem isNormal_iff_stalk_normal (X : Scheme.{u}) :
    IsNormal X ↔
      ∀ x : X, ∃ _h : IsDomain (X.presheaf.stalk x),
        IsIntegrallyClosed (X.presheaf.stalk x) :=
  ⟨fun hX x ↦ ⟨hX.stalk_isDomain x, hX.stalk_normal x⟩,
    fun hX ↦ ⟨fun x ↦ (hX x).choose, fun x ↦ (hX x).choose_spec⟩⟩

/-- A ring isomorphic to a normal domain is a normal domain. -/
private theorem normal_of_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : ∃ _ : IsDomain R, IsIntegrallyClosed R) :
    ∃ _ : IsDomain S, IsIntegrallyClosed S := by
  obtain ⟨_, _⟩ := h
  have : IsDomain S := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, .of_equiv e⟩

/-- The stalk at the point of an affine open given by a prime of its ring of sections is the
localization at that prime. -/
private theorem nonempty_localization_equiv_stalk {X : Scheme.{u}} (U : X.affineOpens)
    (y : PrimeSpectrum Γ(X, U)) (x : X) (hx : U.2.fromSpec y = x) :
    Nonempty (Localization.AtPrime y.asIdeal ≃+* X.presheaf.stalk x) := by
  subst hx
  let x' : U.1 := ⟨U.2.fromSpec y, (U.2.isoSpec.inv y).2⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x') :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf x'
  have : IsLocalization.AtPrime (X.presheaf.stalk x') y.asIdeal :=
    U.2.isLocalization_stalk' y x'.2
  exact ⟨(IsLocalization.algEquiv y.asIdeal.primeCompl _ _).toRingEquiv⟩

/-- If the ring of sections of an affine open is normal, then so are the stalks at its points. -/
private theorem normalStalk_of_normalAffineSections {X : Scheme.{u}}
    (U : X.affineOpens) (x : U.1)
    (hU : IsNormalRing Γ(X, U)) :
    ∃ _h : IsDomain (X.presheaf.stalk x),
      IsIntegrallyClosed (X.presheaf.stalk x) := by
  let y := U.2.primeIdealOf x
  have : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨e⟩ := nonempty_localization_equiv_stalk U y x (U.2.fromSpec_primeIdealOf x)
  exact normal_of_equiv e ⟨(hU y.asIdeal).1, (hU y.asIdeal).2⟩

/-- The ring of sections of an affine open of a normal scheme is normal. -/
private theorem normalAffineSections_of_normal {X : Scheme.{u}}
    (hX : IsNormal X) (U : X.affineOpens) :
    IsNormalRing Γ(X, U) := by
  rw [isNormalRing_iff]
  intro p hp
  obtain ⟨e⟩ := nonempty_localization_equiv_stalk U ⟨p, hp⟩ _ rfl
  obtain ⟨hd, hc⟩ := normal_of_equiv e.symm ⟨hX.stalk_isDomain _, hX.stalk_normal _⟩
  exact ⟨hd, hc⟩

/-- An open subscheme of a normal scheme is normal. -/
private theorem isNormal_open_of_isNormal {X : Scheme.{u}}
    (hX : IsNormal X) (U : X.Opens) :
    IsNormal U.toScheme :=
  (isNormal_iff_stalk_normal _).2 fun x ↦ normal_of_equiv
    (U.stalkIso x).commRingCatIsoToRingEquiv.symm ⟨hX.stalk_isDomain x.1, hX.stalk_normal x.1⟩

/-- For a scheme `X` the following are equivalent: `X` is normal; the rings of sections of all
affine opens are normal; those of the members of some affine open cover are normal; `X` has an open
cover by normal schemes ([Stacks, Tag 033J]). -/
@[stacks 033J "equivalent conditions"]
theorem isNormal_tfae (X : Scheme.{u}) :
    List.TFAE [
      IsNormal X,
      ∀ U : X.affineOpens, IsNormalRing Γ(X, U),
      ∃ (I : Type u) (U : I → X.affineOpens),
        IsOpenCover (fun i ↦ (U i : X.Opens)) ∧
          ∀ i, IsNormalRing Γ(X, U i),
      ∃ (I : Type u) (U : I → X.Opens),
        IsOpenCover U ∧ ∀ i, IsNormal (U i).toScheme] := by
  classical
  tfae_have 1 → 2 := normalAffineSections_of_normal
  tfae_have 2 → 3 := fun hX ↦ ⟨X.affineOpens, id, .mk (iSup_affineOpens_eq_top X), hX⟩
  tfae_have 3 → 1 := by
    rintro ⟨I, U, hU, hN⟩
    refine (isNormal_iff_stalk_normal X).2 fun x ↦ ?_
    obtain ⟨i, hxi⟩ := hU.exists_mem x
    exact normalStalk_of_normalAffineSections (U i) ⟨x, hxi⟩ (hN i)
  tfae_have 1 → 4 := fun hX ↦
    ⟨PUnit, fun _ ↦ ⊤, .mk (by simp), fun _ ↦ isNormal_open_of_isNormal hX ⊤⟩
  tfae_have 4 → 1 := by
    rintro ⟨I, U, hU, hN⟩
    refine (isNormal_iff_stalk_normal X).2 fun x ↦ ?_
    obtain ⟨i, hxi⟩ := hU.exists_mem x
    let xi : U i := ⟨x, hxi⟩
    exact normal_of_equiv ((U i).stalkIso xi).commRingCatIsoToRingEquiv
      ((isNormal_iff_stalk_normal _).mp (hN i) xi)
  tfae_finish

/-- Stacks Project, Tag 033J. Every open subscheme of a normal scheme is normal. -/
@[stacks 033J "open subschemes"]
instance isNormal_open {X : Scheme.{u}} [IsNormal X]
    (U : X.Opens) : IsNormal U.toScheme :=
  isNormal_open_of_isNormal (inferInstance : IsNormal X) U

/-- A normal scheme is reduced ([Stacks, Tag 033K]). -/
@[stacks 033K]
instance isReduced_of_isNormal (X : Scheme.{u}) [IsNormal X] : IsReduced X :=
  isReduced_of_isReduced_stalk X

/-- An integral scheme is normal if and only if the ring of sections of every nonempty affine open
is a normal domain ([Stacks, Tag 033L]). -/
@[stacks 033L]
theorem isNormal_iff_forall_affineOpen_normal (X : Scheme.{u}) [IsIntegral X] :
    IsNormal X ↔
      ∀ U : X.affineOpens, ∀ _hU : Nonempty U.1,
        letI : IsDomain Γ(X, U.1) := IsIntegral.component_integral U.1
        IsIntegrallyClosed Γ(X, U.1) := by
  rw [isNormal_iff_stalk_normal]
  constructor
  · intro hX U hU
    apply IsIntegrallyClosed.of_localization_maximal
    intro P hP hPmax
    obtain ⟨e⟩ := nonempty_localization_equiv_stalk U ⟨P, hPmax.isPrime⟩ _ rfl
    obtain ⟨_, _⟩ := normal_of_equiv e.symm (hX _)
    assumption
  · intro hX x
    let U : X.affineOpens :=
      ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange,
        isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x))⟩
    let xU : U.1 := ⟨x, X.affineCover.covers x⟩
    let y := U.2.primeIdealOf xU
    have : Nonempty U.1 := ⟨xU⟩
    have : IsIntegrallyClosed Γ(X, U.1) := hX U ⟨xU⟩
    have : y.asIdeal.IsPrime := y.isPrime
    obtain ⟨e⟩ := nonempty_localization_equiv_stalk U y x (U.2.fromSpec_primeIdealOf xU)
    have : IsDomain (Localization.AtPrime y.asIdeal) :=
      IsLocalization.isDomain_localization y.asIdeal.primeCompl_le_nonZeroDivisors
    exact normal_of_equiv e ⟨inferInstance,
      isIntegrallyClosed_of_isLocalization _ y.asIdeal.primeCompl
        y.asIdeal.primeCompl_le_nonZeroDivisors⟩

/-- On an integral scheme, a rational function that lies in every local ring is a global section. -/
private lemma exists_global_of_mem_all_stalks (X : Scheme.{u}) [IsIntegral X]
    (z : X.functionField)
    (hz : ∀ x : X, ∃ a : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField a = z) :
    ∃ a : Γ(X, ⊤), X.presheaf.Γgerm (genericPoint X) a = z :=
  let : Nonempty (⊤ : X.Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
  exists_germToFunctionField_eq_of_forall_mem_range X ⊤ z fun x ↦ hz x.1

/-- The global sections of an integral normal scheme form a normal domain ([Stacks, Tag 0358]). -/
@[stacks 0358, ega "II 8.8.6.1"]
theorem normal_globalSections (X : Scheme.{u}) [IsIntegral X] [IsNormal X] :
    IsIntegrallyClosed Γ(X, ⊤) := by
  classical
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
  let φ : FractionRing Γ(X, ⊤) →+* X.functionField :=
    IsFractionRing.lift (g := (X.germToFunctionField ⊤).hom)
      (X.germToFunctionField_injective ⊤)
  have hφ (a : Γ(X, ⊤)) : φ (algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤)) a) =
      X.presheaf.Γgerm (genericPoint X) a :=
    IsFractionRing.lift_algebraMap (X.germToFunctionField_injective ⊤) a
  rw [isIntegrallyClosed_iff (FractionRing Γ(X, ⊤))]
  intro z hz
  have hz' : _root_.IsIntegral Γ(X, ⊤) (φ z) := by
    change (algebraMap Γ(X, ⊤) X.functionField).IsIntegralElem (φ z)
    simpa only [show φ.comp (algebraMap Γ(X, ⊤) (FractionRing Γ(X, ⊤))) =
      algebraMap Γ(X, ⊤) X.functionField from by ext a; exact hφ a] using
      RingHom.IsIntegralElem.map hz φ
  have hz_stalk : ∀ x : X, ∃ a : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField a = φ z := by
    intro x
    let : Algebra Γ(X, ⊤) (X.presheaf.stalk x) :=
      (X.presheaf.germ ⊤ x trivial).hom.toAlgebra
    have : IsScalarTower Γ(X, ⊤) (X.presheaf.stalk x) X.functionField :=
      functionField_isScalarTower X ⊤ ⟨x, trivial⟩
    exact (isIntegrallyClosed_iff X.functionField).mp (IsNormal.stalk_normal x) hz'.tower_top
  obtain ⟨a, ha⟩ := exists_global_of_mem_all_stalks X (φ z) hz_stalk
  exact ⟨a, φ.injective ((hφ a).trans ha)⟩

/-- Let `R` be a normal ring with finitely many minimal primes. Every point of `Spec R` has an
irreducible open neighbourhood. -/
private theorem exists_isOpen_isIrreducible_primeSpectrum {R : Type u} [CommRing R]
    [_root_.IsReduced R] [Finite (minimalPrimes R)]
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (p : PrimeSpectrum R) :
    ∃ W : Set (PrimeSpectrum R), IsOpen W ∧ p ∈ W ∧ IsIrreducible W := by
  obtain ⟨n, A, _, hA, -, ⟨e⟩⟩ :=
    ((isIntegrallyClosed_tfae_of_finite_minimalPrimes (R := R) (Set.toFinite _)).out 1 3).mp hR
  let : TopologicalSpace (Fin n) := ⊥
  let : DiscreteTopology (Fin n) := ⟨rfl⟩
  let e' : PrimeSpectrum R ≃ₜ (Σ i, PrimeSpectrum (A i)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv e).trans (PrimeSpectrum.sigmaToPiHomeo A).symm
  let i := (e' p).1
  have : IsDomain (A i) := hA i
  have hi : IsIrreducible (Sigma.fst ⁻¹' {i} : Set (Σ j, PrimeSpectrum (A j))) := by
    rw [← Set.range_sigmaMk, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum (A i))).image _
      continuous_sigmaMk.continuousOn
  exact ⟨e'.symm '' (Sigma.fst ⁻¹' {i}), e'.symm.isOpenMap _ (isOpen_sigma_fst_preimage _),
    ⟨e' p, rfl, e'.symm_apply_apply p⟩, hi.image e'.symm e'.symm.continuous.continuousOn⟩

/-- Let `X` be a normal scheme whose quasi-compact opens have finitely many irreducible components.
Every point has an irreducible open neighbourhood. -/
private theorem exists_open_irreducible_nhds {X : Scheme.{u}}
    [IsNormal X]
    (hX : ∀ (U : X.Opens), IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsIrreducible V := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let R := Γ(X, U)
  let e := hU.isoSpec.hom.homeomorph
  have hfin : (irreducibleComponents (PrimeSpectrum R)).Finite := by
    refine ((hX U hU.isCompact).image (e '' ·)).subset fun Z hZ ↦ ?_
    obtain ⟨z, hz⟩ := hZ.1.nonempty
    exact ⟨e ⁻¹' Z, preimage_mem_irreducibleComponents hZ e.isOpenEmbedding
      ⟨z, hz, e.surjective z⟩, Set.image_preimage_eq Z e.surjective⟩
  have : Finite (irreducibleComponents (PrimeSpectrum R)) := hfin.to_subtype
  have : Finite (minimalPrimes R) := Finite.of_equiv (irreducibleComponents (PrimeSpectrum R))
    ((minimalPrimes.equivIrreducibleComponents R).toEquiv).symm
  obtain ⟨W, hW, hxW, hWirr⟩ := exists_isOpen_isIrreducible_primeSpectrum
    (normalAffineSections_of_normal ‹_› ⟨U, hU⟩) (hU.primeIdealOf ⟨x, hxU⟩)
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  exact ⟨hU.fromSpec.base '' W, hU.fromSpec.isOpenEmbedding.isOpenMap _ hW,
    ⟨_, hxW, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩,
    hWirr.image _ hU.fromSpec.isOpenEmbedding.continuous.continuousOn⟩

/-- Two irreducible components of a space that meet one irreducible open subset are equal ([EGA, 0
2.1.6]). -/
theorem component_eq_of_open_irreducible_nhd {X : Type*} [TopologicalSpace X]
    (Z W : Set X) (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X)
    (V : Set X) (hVopen : IsOpen V) (hVirr : IsIrreducible V)
    (hZV : (Z ∩ V).Nonempty) (hWV : (W ∩ V).Nonempty) : Z = W := by
  obtain ⟨C, hC, hVC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible V hVirr
  have aux (A : Set X) (hA : A ∈ irreducibleComponents X) (hAV : (A ∩ V).Nonempty) : A = C := by
    have hAdense : A ⊆ closure (A ∩ V) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen hA.1.2 hVopen hAV
    have hAC : A ⊆ C := hAdense.trans (closure_minimal
      (Set.inter_subset_right.trans hVC) (isClosed_of_mem_irreducibleComponents C hC))
    exact Set.Subset.antisymm hAC (hA.2 hC.1 hAC)
  exact (aux Z hZ hZV).trans (aux W hW hWV).symm

/-- If every point has an irreducible open neighbourhood, then the irreducible components are open.
-/
private theorem component_open_of_local_irreducible {X : Type*} [TopologicalSpace X]
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (hLocal : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsIrreducible V) : IsOpen Z := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hVopen, hxV, hVirr⟩ := hLocal x
  obtain ⟨C, hC, hVC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible V hVirr
  have hZeq : Z = C := component_eq_of_open_irreducible_nhd Z C hZ hC V hVopen hVirr
    ⟨x, hx, hxV⟩ ⟨x, hVC hxV, hxV⟩
  exact ⟨V, by simpa [hZeq] using hVC, hVopen, hxV⟩

/-- A scheme with an open cover by normal schemes is normal. -/
theorem isNormal_of_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover)
    (h𝒰 : ∀ i, IsNormal (𝒰.X i)) : IsNormal X := by
  refine (isNormal_iff_stalk_normal X).2 fun x ↦ ?_
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
  exact normal_of_equiv (asIso ((𝒰.f i).stalkMap y)).commRingCatIsoToRingEquiv.symm
    ((isNormal_iff_stalk_normal (𝒰.X i)).mp (h𝒰 i) y)

/-- If every point has an irreducible open neighbourhood, different irreducible components are
disjoint. -/
private lemma pairwise_disjoint_irreducibleComponents {Y : Type*} [TopologicalSpace Y]
    (h : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ IsIrreducible V) :
    Pairwise fun C D : irreducibleComponents Y ↦ Disjoint (C : Set Y) D := by
  intro C D hCD
  refine Set.disjoint_left.mpr fun y hC hD ↦ hCD (Subtype.ext ?_)
  obtain ⟨V, hV, hyV, hVirr⟩ := h y
  exact component_eq_of_open_irreducible_nhd (C : Set Y) (D : Set Y) C.2 D.2 V hV hVirr
    ⟨y, hC, hyV⟩ ⟨y, hD, hyV⟩

/-- A scheme whose quasi-compact opens have finitely many irreducible components is normal if and
only if it is a disjoint union of integral normal schemes ([Stacks, Tag 0357]). -/
@[stacks 0357]
theorem isNormal_iff_exists_iso_coproduct
    {X : Scheme.{u}}
    (hX : ∀ (U : X.Opens), IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    IsNormal X ↔
      ∃ (ι : Type u) (Y : ι → Scheme.{u})
          (_ : ∀ i, IsNormal (Y i)) (_ : ∀ i, IsIntegral (Y i)),
        Nonempty (X ≅ ∐ Y) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, Y, hnormalY, _, ⟨e⟩⟩ ↦
    isNormal_of_openCover ((sigmaOpenCover Y).pushforwardIso e.inv) hnormalY⟩
  have hLocal := exists_open_irreducible_nhds hX
  let U (C : irreducibleComponents X) : X.Opens :=
    ⟨C, component_open_of_local_irreducible C C.property hLocal⟩
  have hcover : ⨆ C, (U C).ι.opensRange = ⊤ := by
    simp only [Scheme.Opens.opensRange_ι]
    exact top_unique fun x _ ↦ Opens.mem_iSup.mpr
      ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
  have hdisj : Pairwise fun C D ↦ Disjoint (U C).ι.opensRange (U D).ι.opensRange := by
    simp only [Scheme.Opens.opensRange_ι]
    exact fun C D h ↦ Opens.coe_disjoint.mp (pairwise_disjoint_irreducibleComponents hLocal h)
  obtain ⟨hcol⟩ : Nonempty (IsColimit (Cofan.mk X fun C ↦ (U C).ι)) :=
    nonempty_isColimit_cofanMk_of _ hcover hdisj
  have hnormal (C) : IsNormal (U C).toScheme := isNormal_open (U C)
  have hintegral (C) : IsIntegral (U C).toScheme := by
    have := hnormal C
    have : IrreducibleSpace (U C) := Subtype.irreducibleSpace C.2.1
    exact isIntegral_of_irreducibleSpace_of_isReduced (U C).toScheme
  exact ⟨irreducibleComponents X, fun C ↦ (U C).toScheme, hnormal, hintegral,
    ⟨hcol.coconePointUniqueUpToIso (colimit.isColimit _)⟩⟩

/-- A disjoint union of normal schemes is normal. -/
theorem isNormal_sigma {ι : Type u} [Small.{u} ι] (Y : ι → Scheme.{u})
    (hY : ∀ i, IsNormal (Y i)) : IsNormal (∐ Y) :=
  isNormal_of_openCover (sigmaOpenCover Y) hY

end AlgebraicGeometry
