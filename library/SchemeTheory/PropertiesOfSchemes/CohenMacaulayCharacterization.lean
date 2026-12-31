/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/CohenMacaulayCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Localization
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
public import SchemeTheory.PropertiesOfSchemes.Serre

/-!
# Characterizations of Cohen–Macaulay schemes

## Main results

* `AlgebraicGeometry.isCohenMacaulay_tfae_stalk`: a scheme is Cohen–Macaulay if and only if it is
  locally Noetherian and its local rings, or its local rings at closed points, are Cohen–Macaulay
  ([Stacks, Tag 02IP]).
* `AlgebraicGeometry.isCohenMacaulay_iff_forall_hasPropertySk`: a locally Noetherian scheme is
  Cohen–Macaulay if and only if it satisfies `(S_k)` for every `k` ([Stacks, Tag 0342]).

## References

* [Stacks Project, Tag 02IP](https://stacks.math.columbia.edu/tag/02IP)
* [Stacks Project, Tag 02IQ](https://stacks.math.columbia.edu/tag/02IQ)
* [Stacks Project, Tag 0342](https://stacks.math.columbia.edu/tag/0342)
* [Stacks Project, Tag 0B3D](https://stacks.math.columbia.edu/tag/0B3D)
-/

@[expose] public section

open CategoryTheory IsLocalRing RingTheory.Sequence TopologicalSpace

universe u

namespace AlgebraicGeometry

section Transport

/-- The two definitions of the depth of a local ring agree. -/
private lemma localRingDepth_eq_depthSup (R : Type*) [CommRing R] [IsLocalRing R] :
    localRingDepth R = Module.depthSup R (maximalIdeal R) R := by
  unfold localRingDepth Module.depthSup
  apply le_antisymm
  · refine iSup_le fun s ↦ ?_
    apply le_sSup
    exact ⟨s.val, rfl, s.property⟩
  · refine sSup_le fun n hn ↦ ?_
    obtain ⟨rs, hlen, hmem, hreg⟩ := hn
    rw [← hlen]
    exact le_iSup_of_le ⟨rs, hmem, hreg⟩ le_rfl

/-- A local ring is Cohen–Macaulay if and only if it is a maximal Cohen–Macaulay module over itself.
-/
private alias localCohenMacaulay_iff_maximal := isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay

/-- A local ring has depth equal to its dimension if and only if it is a maximal Cohen–Macaulay
module over itself. -/
private lemma localCohenMacaulayPropForm_iff_maximal (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    IsCohenMacaulayLocalRingPropForm R ↔ Module.IsMaximalCohenMacaulay R R := by
  change (localRingDepth R : WithBot ℕ∞) = ringKrullDim R ↔ _
  rw [localRingDepth_eq_depthSup, ← depth_eq_depthSup_of_isLocalRing,
    Module.IsMaximalCohenMacaulay]

/-- The two definitions of Cohen–Macaulay local rings agree. -/
private lemma isCohenMacaulayLocalRing_iff_propForm (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    IsCohenMacaulayLocalRing R ↔ IsCohenMacaulayLocalRingPropForm R :=
  (localCohenMacaulay_iff_maximal R).trans (localCohenMacaulayPropForm_iff_maximal R).symm

/-- For isomorphic local rings, one has depth equal to its dimension if and only if the other has.
-/
private lemma propForm_ringEquiv_iff {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) :
    IsCohenMacaulayLocalRingPropForm A ↔ IsCohenMacaulayLocalRingPropForm B :=
  ((localCohenMacaulayPropForm_iff_maximal A).trans
    (Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e)).trans
      (localCohenMacaulayPropForm_iff_maximal B).symm

/-- For isomorphic local rings, one is Cohen–Macaulay if and only if the other is. -/
private alias localCohenMacaulay_ringEquiv := isCohenMacaulayLocalRing_iff_of_ringEquiv

/-- A localization of a Noetherian ring at a prime `P` has depth equal to its dimension if and only
if `Localization.AtPrime P` has. -/
private lemma localPropForm_iff_of_isLocalizationAtPrime {R S : Type*} [CommRing R]
    [CommRing S] (P : Ideal R) [P.IsPrime] [Algebra R S] [IsLocalRing S]
    [IsLocalization.AtPrime S P] [IsNoetherianRing R] [IsNoetherianRing S] :
    IsCohenMacaulayLocalRingPropForm S ↔
      IsCohenMacaulayLocalRingPropForm (Localization.AtPrime P) := by
  let e := IsLocalization.algEquiv P.primeCompl S (Localization.AtPrime P)
  let : IsNoetherianRing (Localization.AtPrime P) :=
    isNoetherianRing_of_ringEquiv S e.toRingEquiv
  exact propForm_ringEquiv_iff e.toRingEquiv

/-- The stalk at a point of a Noetherian affine open is Cohen–Macaulay if and only if the
localization at the corresponding prime is. -/
private lemma stalk_iff_localization {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsNoetherianRing Γ(X, U)] (x : U) :
    (∃ h : IsNoetherianRing (X.presheaf.stalk x),
      @IsCohenMacaulayLocalRing (X.presheaf.stalk x) _ h _) ↔
      IsCohenMacaulayLocalRingPropForm (Localization.AtPrime (hU.primeIdealOf x).asIdeal) := by
  let P := (hU.primeIdealOf x).asIdeal
  let : IsLocalization.AtPrime (X.presheaf.stalk x) P := hU.isLocalization_stalk x
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  rw [exists_prop_of_true this, isCohenMacaulayLocalRing_iff_propForm,
    localPropForm_iff_of_isLocalizationAtPrime (R := Γ(X, U)) P]

/-- The ring of sections of a Noetherian affine open is Cohen–Macaulay if and only if the stalks at
its points are. -/
private lemma affine_sections_iff_stalks {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] :
    IsCohenMacaulayRing Γ(X, U) ↔ ∀ x : U,
      ∃ h : IsNoetherianRing (X.presheaf.stalk x),
        @IsCohenMacaulayLocalRing (X.presheaf.stalk x) _ h _ := by
  refine ⟨fun h x ↦ (stalk_iff_localization hU x).mpr (h _), fun h P hP ↦ ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : U, hU.primeIdealOf x = ⟨P, hP⟩ :=
    ⟨hU.isoSpec.inv ⟨P, hP⟩, congr($(hU.isoSpec.inv_hom_id).base ⟨P, hP⟩)⟩
  obtain rfl : (hU.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hx
  exact (stalk_iff_localization hU x).mp (h x)

/-- Let `p ≤ q` be primes of a ring and let the localization `B` at `q` be Noetherian and
Cohen–Macaulay. Then so is the localization `A` at `p`. -/
private lemma isCohenMacaulayLocalRing_of_le {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] {p q : Ideal R} [p.IsPrime] [q.IsPrime] (h : p ≤ q)
    [IsLocalRing A] [IsLocalRing B] [IsLocalization.AtPrime A p] [IsLocalization.AtPrime B q]
    [IsNoetherianRing A] [IsNoetherianRing B] (hB : IsCohenMacaulayLocalRing B) :
    IsCohenMacaulayLocalRing A := by
  have hdisj : Disjoint (q.primeCompl : Set R) (p : Set R) :=
    Set.disjoint_left.mpr fun a ha hap ↦ ha (h hap)
  let P : Ideal B := p.map (algebraMap R B)
  have : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl B p ‹_› hdisj
  have hP : P.comap (algebraMap R B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl B ‹_› hdisj
  have hPc : (P.comap (algebraMap R B)).primeCompl = p.primeCompl := by simp [hP]
  let : Algebra R (Localization.AtPrime P) := OreLocalization.instAlgebra
  have : IsLocalization p.primeCompl (Localization.AtPrime P) :=
    hPc ▸ IsLocalization.isLocalization_isLocalization_atPrime_isLocalization q.primeCompl
      (Localization.AtPrime P) P
  have hCM := Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime
    ((localCohenMacaulay_iff_maximal B).mp hB) P (Localization.AtPrime P)
  exact (localCohenMacaulay_iff_maximal A).mpr
    ((Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime P) A).toRingEquiv).mp hCM)

/-- Let `x` specialize to `y` on a locally Noetherian scheme. If the local ring at `y` is
Cohen–Macaulay, then so is that at `x`. -/
private lemma stalk_of_specializes {X : Scheme.{u}} [IsLocallyNoetherian X] {x y : X}
    (hxy : x ⤳ y) (hy : IsCohenMacaulayLocalRing (X.presheaf.stalk y)) :
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  have hxU : x ∈ U := hxy.mem_open U.2 hyU
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hyU⟩
  have hspec : (⟨x, hxU⟩ : U) ⤳ ⟨y, hyU⟩ := (subtype_specializes_iff _ _).mpr hxy
  exact isCohenMacaulayLocalRing_of_le (p := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal)
    (q := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal)
    ((PrimeSpectrum.le_iff_specializes _ _).mpr (hspec.map hU.isoSpec.hom.continuous)) hy

end Transport

/-- For a scheme `X` the following are equivalent: `X` is Cohen–Macaulay; `X` is locally Noetherian
and its local rings are Cohen–Macaulay; `X` is locally Noetherian and its local rings at closed
points are Cohen–Macaulay ([Stacks, Tag 02IP]). -/
@[stacks 02IP]
theorem isCohenMacaulay_tfae_stalk (X : Scheme.{u}) :
    List.TFAE [
      IsCohenMacaulay X,
      IsLocallyNoetherian X ∧
        (∀ x : X, ∃ h : IsNoetherianRing (X.presheaf.stalk x),
          @IsCohenMacaulayLocalRing (X.presheaf.stalk x) _ h _),
      IsLocallyNoetherian X ∧
        (∀ x : X, x ∈ closedPoints X →
          ∃ h : IsNoetherianRing (X.presheaf.stalk x),
            @IsCohenMacaulayLocalRing (X.presheaf.stalk x) _ h _)] := by
  tfae_have 1 → 2 := fun hX ↦ by
    choose U hxU hN hR using (isCohenMacaulay_iff X).mp hX
    refine ⟨(isLocallyNoetherian_iff_of_iSup_eq_top (S := U)
      (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩)).2 hN, fun x ↦ ?_⟩
    have := hN x
    exact (affine_sections_iff_stalks (U x).2).mp (hR x) ⟨x, hxU x⟩
  tfae_have 2 → 1 := fun ⟨hX, hS⟩ ↦ by
    refine (isCohenMacaulay_iff X).mpr fun x ↦ ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
    have : IsNoetherianRing Γ(X, U) := hX.component_noetherian ⟨U, hU⟩
    exact ⟨⟨U, hU⟩, hxU, this, (affine_sections_iff_stalks hU).mpr fun y ↦ hS y.1⟩
  tfae_have 2 → 3 := fun hX ↦ ⟨hX.1, fun x _ ↦ hX.2 x⟩
  tfae_have 3 → 2 := fun ⟨hX, hS⟩ ↦ by
    refine ⟨hX, fun x ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := exists_specializes_closedPoint X x
    exact ⟨inferInstance, stalk_of_specializes hxy (hS y hy).2⟩
  tfae_finish

section Serre

/-- If `x ≤ d` and `min n d ≤ x` for every natural number `n`, then `x = d`. -/
private lemma eq_of_forall_min_nat_le (d : WithBot ℕ∞) (x : ℕ∞)
    (hx : (x : WithBot ℕ∞) ≤ d) (h : ∀ n : ℕ, min (n : WithBot ℕ∞) d ≤ x) :
    (x : WithBot ℕ∞) = d := by
  apply le_antisymm hx
  rcases eq_or_ne d ⊥ with rfl | hd_bot
  · exact bot_le
  lift d to ℕ∞ using (by simpa using hd_bot) with d
  induction d using ENat.recTopCoe with
  | top =>
    apply WithBot.coe_le_coe.mpr
    by_contra hx
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (by
      intro he; apply hx; simpa [he])
    have hm := h (m + 1)
    have hm' : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) :=
      WithBot.coe_le_coe.mp (by simpa using hm)
    exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self m)) hm'
  | coe n => simpa using h n

/-- The depth of a local ring is at most its dimension. -/
private lemma depth_self_le_ringKrullDim (R : Type*) [CommRing R] [IsLocalRing R] :
    (Module.depth R (maximalIdeal R) R : WithBot ℕ∞) ≤ ringKrullDim R := by
  rw [← Module.supportDim_self_eq_ringKrullDim]
  exact Module.depth_le_supportDim R _ R (by simpa using (maximalIdeal.isMaximal R).ne_top)

/-- A Noetherian local ring is Cohen–Macaulay if and only if its depth equals its dimension. -/
private lemma localCohenMacaulay_iff_depth_eq (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    IsCohenMacaulayLocalRing R ↔
      (Module.depth R (maximalIdeal R) R : WithBot ℕ∞) = ringKrullDim R :=
  localCohenMacaulay_iff_maximal R

/-- A Noetherian local ring is Cohen–Macaulay if and only if its depth is at least the minimum of
`k` and its dimension for every `k`. -/
private lemma localCohenMacaulay_iff_all_sk (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    IsCohenMacaulayLocalRing R ↔
      ∀ k : ℕ, min (k : WithBot ℕ∞) (ringKrullDim R) ≤
        (Module.depth R (maximalIdeal R) R : WithBot ℕ∞) := by
  rw [localCohenMacaulay_iff_depth_eq]
  constructor
  · intro h k; rw [h]; exact min_le_right _ _
  · exact eq_of_forall_min_nat_le (ringKrullDim R)
      (Module.depth R (maximalIdeal R) R) (depth_self_le_ringKrullDim R)

/-- A locally Noetherian scheme is Cohen–Macaulay if and only if it satisfies `(S_k)` for every `k`
([Stacks, Tag 0342]). -/
@[stacks 0342]
theorem isCohenMacaulay_iff_forall_hasPropertySk
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    IsCohenMacaulay X ↔ ∀ k : ℕ, HasPropertySk X k := by
  have htfae := isCohenMacaulay_tfae_stalk X
  constructor
  · intro hCM k x
    have hxCM := (htfae.out 1 2).mp hCM
    obtain ⟨hN, hlocalCM⟩ := hxCM.2 x
    let : IsNoetherianRing (X.presheaf.stalk x) := hN
    exact (localCohenMacaulay_iff_all_sk (X.presheaf.stalk x)).mp hlocalCM k
  · intro hSk
    apply (htfae.out 1 2).mpr
    refine ⟨inferInstance, fun x ↦ ?_⟩
    exact ⟨inferInstance, (localCohenMacaulay_iff_all_sk (X.presheaf.stalk x)).mpr
      fun k ↦ hSk k x⟩

end Serre

end AlgebraicGeometry
