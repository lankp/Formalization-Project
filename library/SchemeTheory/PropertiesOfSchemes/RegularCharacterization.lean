/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/RegularCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
public import SchemeTheory.PropertiesOfSchemes.Regular

/-!
# Characterizations of regular schemes

## Main results

* `AlgebraicGeometry.isRegular_tfae`: a scheme is regular if and only if it is locally Noetherian
  and its local rings, or its local rings at closed points, are regular ([Stacks, Tag 02IT]).
* `AlgebraicGeometry.isRegular_tfae_cover`: regularity can be checked on all affine opens, on an
  affine open cover, and on an open cover ([Stacks, Tag 02IU]).
* `AlgebraicGeometry.IsRegular.restrict`: an open subscheme of a regular scheme is regular.

## References

* [Stacks Project, Tag 02IT](https://stacks.math.columbia.edu/tag/02IT)
* [Stacks Project, Tag 02IU](https://stacks.math.columbia.edu/tag/02IU)
* [Stacks Project, Tag 0B3C](https://stacks.math.columbia.edu/tag/0B3C)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If the ring of sections of an affine open is regular, then so are the stalks at its points. -/
private lemma regular_stalk_of_regular_affine {X : Scheme.{u}} (U : X.affineOpens)
    (hU : IsRegularRing Γ(X, U)) {x : X} (hxU : x ∈ U.val) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  exact IsRegularRing.isRegularLocalRing_of_isLocalization
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal (X.presheaf.stalk x)

/-- The stalks of a regular scheme are regular. -/
private lemma regular_stalk_of_isRegular (X : Scheme.{u})
    (hX : IsRegular X) (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) :=
  let ⟨U, hxU, hU⟩ := hX x
  regular_stalk_of_regular_affine U hU hxU

/-- If the stalks of a locally Noetherian scheme are regular, then so are the rings of sections of
the affine opens. -/
private lemma regular_affine_of_regular_stalk (X : Scheme.{u})
    [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x))
    (U : X.affineOpens) : IsRegularRing Γ(X, U) := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  rw [isRegularRing_iff]
  intro p hp
  let z : PrimeSpectrum Γ(X, U) := ⟨p, hp⟩
  let x : X := U.2.fromSpec z
  have hx : x ∈ U.val := by
    change z ∈ U.2.fromSpec ⁻¹ᵁ (U : X.Opens)
    rw [U.2.fromSpec_preimage_self]
    trivial
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := U.2.isLocalization_stalk' z hx
  have := hX x
  exact IsRegularLocalRing.of_ringEquiv
    ((IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (X.presheaf.stalk x)).toRingEquiv).symm

/-- Let `p ≤ q` be primes of a Noetherian ring. If the localization at `q` is regular, then so is
that at `p`. -/
lemma regular_atPrime_of_le {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p q : Ideal R) [p.IsPrime] [q.IsPrime] (hpq : p ≤ q)
    (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsRegularRing (Localization.AtPrime q) :=
    ((IsLocalRing.isRegularRing_tfae (R := Localization.AtPrime q)).out 1 3).mp hq
  let e := IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime q) q
  let Q : Ideal (Localization.AtPrime q) := (e.symm ⟨p, inferInstance, hpq⟩).1
  have : Q.IsPrime := (e.symm ⟨p, inferInstance, hpq⟩).2
  have : IsRegularLocalRing (Localization.AtPrime Q) :=
    IsRegularRing.isRegularLocalRing_of_isLocalization Q (Localization.AtPrime Q)
  have hQ : Q.comap (algebraMap R (Localization.AtPrime q)) = p :=
    congr_arg Subtype.val (e.apply_symm_apply ⟨p, inferInstance, hpq⟩)
  let : Algebra R (Localization.AtPrime Q) := inferInstance
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    q.primeCompl (Localization.AtPrime Q) Q
  have : IsRegularLocalRing
      (Localization.AtPrime (Q.comap (algebraMap R (Localization.AtPrime q)))) :=
    @IsRegularLocalRing.of_ringEquiv (Localization.AtPrime Q) _ inferInstance _ _
      (IsLocalization.algEquiv
      (Q.comap (algebraMap R (Localization.AtPrime q))).primeCompl
        (Localization.AtPrime Q) (Localization.AtPrime
          (Q.comap (algebraMap R (Localization.AtPrime q))))).toRingEquiv
  exact IsRegularLocalRing.of_ringEquiv
    (Localization.localRingEquiv
      (Q.comap (algebraMap R (Localization.AtPrime q))) p (RingEquiv.refl R) (by
        change Q.comap (algebraMap R (Localization.AtPrime q)) = p.comap (RingHom.id R)
        simpa using hQ))

/-- If the local ring of a locally Noetherian scheme at `y` is regular, then so is the local ring at
every point that specializes to `y`. -/
private lemma isRegularLocalRing_stalk_of_specializes {X : Scheme.{u}} [IsLocallyNoetherian X]
    {x y : X} (hxy : x ⤳ y) [IsRegularLocalRing (X.presheaf.stalk y)] :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨V, hy⟩ : ∃ V : X.affineOpens, y ∈ V.val := by
    rw [← Opens.mem_iSup, iSup_affineOpens_eq_top]; trivial
  have hx : x ∈ V.val := hxy.mem_open V.1.2 hy
  let p := V.2.primeIdealOf ⟨x, hx⟩
  let q := V.2.primeIdealOf ⟨y, hy⟩
  have hpq : p ≤ q := (PrimeSpectrum.le_iff_specializes _ _).mpr
    ((Topology.IsInducing.subtypeVal.specializes_iff.mp hxy).map V.2.isoSpec.hom.continuous)
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
  let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := V.2.isLocalization_stalk ⟨x, hx⟩
  have := V.2.isLocalization_stalk ⟨y, hy⟩
  have hq : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl _ (X.presheaf.stalk y)).toRingEquiv.symm
  have := regular_atPrime_of_le p.asIdeal q.asIdeal hpq hq
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      (X.presheaf.stalk x)).toRingEquiv

/-- For a scheme `X` the following are equivalent: `X` is regular; `X` is locally Noetherian and its
local rings are regular; `X` is locally Noetherian and its local rings at closed points are regular
([Stacks, Tag 02IT]). -/
@[stacks 02IT]
theorem isRegular_tfae (X : Scheme.{u}) :
    List.TFAE [
      IsRegular X,
      IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x),
      IsLocallyNoetherian X ∧
        (∀ x : X, x ∈ closedPoints X → IsRegularLocalRing (X.presheaf.stalk x))] := by
  tfae_have 1 → 2 := fun h ↦
    ⟨(isLocallyNoetherian_iff_of_iSup_eq_top (S := fun x ↦ (h x).choose)
      (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, (h x).choose_spec.1⟩)).2
        fun x ↦ (h x).choose_spec.2.toIsNoetherian, regular_stalk_of_isRegular X h⟩
  tfae_have 2 → 3 := fun ⟨hN, hreg⟩ ↦ ⟨hN, fun x _ ↦ hreg x⟩
  tfae_have 3 → 1 := by
    rintro ⟨_, hclosed⟩
    have hstalk (x : X) : IsRegularLocalRing (X.presheaf.stalk x) := by
      obtain ⟨y, hy, hxy⟩ := exists_specializes_closedPoint X x
      have := hclosed y hy
      exact isRegularLocalRing_stalk_of_specializes hxy
    intro x
    obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.val := by
      rw [← Opens.mem_iSup, iSup_affineOpens_eq_top]; trivial
    exact ⟨U, hxU, regular_affine_of_regular_stalk X hstalk U⟩
  tfae_finish

section Cover

/-- The stalk of an open subscheme at a point is regular if and only if that of the scheme is. -/
private lemma isRegularLocalRing_restrict_stalk_iff {X : Scheme.{u}} (U : X.Opens) (x : U) :
    IsRegularLocalRing (U.toScheme.presheaf.stalk x) ↔
      IsRegularLocalRing (X.presheaf.stalk x.1) :=
  ⟨fun _ ↦ .of_ringEquiv (U.stalkIso x).commRingCatIsoToRingEquiv,
    fun _ ↦ .of_ringEquiv (U.stalkIso x).commRingCatIsoToRingEquiv.symm⟩

/-- A scheme is regular if the rings of sections of its affine opens are. -/
private lemma isRegular_of_forall_affineOpen (X : Scheme.{u})
    (h : ∀ U : X.affineOpens, IsRegularRing Γ(X, U)) : IsRegular X := by
  intro x
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.val := by
    rw [← Opens.mem_iSup, iSup_affineOpens_eq_top]; trivial
  exact ⟨U, hxU, h U⟩

/-- The rings of sections of all affine opens are regular if and only if the scheme is locally
Noetherian with regular stalks. -/
private lemma forall_affineOpen_isRegularRing_iff (X : Scheme.{u}) :
    (∀ U : X.affineOpens, IsRegularRing Γ(X, U)) ↔
      IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
  ⟨fun h ↦ ((isRegular_tfae X).out 1 2 rfl rfl).mp (isRegular_of_forall_affineOpen X h),
    fun ⟨_, hstalk⟩ ↦ regular_affine_of_regular_stalk X hstalk⟩

/-- The rings of sections of the members of some affine open cover are regular if and only if the
scheme is locally Noetherian with regular stalks. -/
private lemma exists_affine_cover_isRegularRing_iff (X : Scheme.{u}) :
    (∃ (I : Type u) (U : I → X.affineOpens),
        (⨆ i, (U i).val) = ⊤ ∧ ∀ i, IsRegularRing Γ(X, U i)) ↔
      IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := by
  constructor
  · rintro ⟨I, U, hcover, hreg⟩
    refine ⟨(isLocallyNoetherian_iff_of_iSup_eq_top hcover).2 fun i ↦ (hreg i).toIsNoetherian,
      fun x ↦ ?_⟩
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp
      (show x ∈ (⨆ i, (U i).val : X.Opens) by simp [hcover])
    exact regular_stalk_of_regular_affine (U i) (hreg i) hxi
  · rintro ⟨_, hstalk⟩
    exact ⟨X.affineOpens, id, iSup_affineOpens_eq_top X,
      regular_affine_of_regular_stalk X hstalk⟩

/-- A scheme has an open cover by regular schemes if and only if it is locally Noetherian with
regular stalks. -/
private lemma exists_open_cover_isRegular_iff (X : Scheme.{u}) :
    (∃ (I : Type u) (U : I → X.Opens),
        (⨆ i, U i) = ⊤ ∧ ∀ i, IsRegular (U i).toScheme) ↔
      IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := by
  constructor
  · rintro ⟨I, U, hcover, hreg⟩
    have hi i := ((isRegular_tfae (U i).toScheme).out 1 2 rfl rfl).mp (hreg i)
    let 𝒰 := X.openCoverOfIsOpenCover U hcover
    have hNoethEach : ∀ i : 𝒰.I₀, IsLocallyNoetherian (𝒰.X i) := fun i ↦ by
      simpa [𝒰, Scheme.openCoverOfIsOpenCover] using (hi i).1
    refine ⟨(isLocallyNoetherian_iff_openCover 𝒰).2 hNoethEach, fun x ↦ ?_⟩
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (show x ∈ (⨆ i, U i : X.Opens) by simp [hcover])
    exact (isRegularLocalRing_restrict_stalk_iff (U i) ⟨x, hxi⟩).mp ((hi i).2 ⟨x, hxi⟩)
  · rintro ⟨_, hstalk⟩
    refine ⟨X.affineOpens, fun U ↦ (U : X.Opens), iSup_affineOpens_eq_top X, fun U ↦ ?_⟩
    exact ((isRegular_tfae (U : X.Opens).toScheme).out 2 1 rfl rfl).mp
      ⟨inferInstance, fun x ↦ (isRegularLocalRing_restrict_stalk_iff _ x).mpr (hstalk x.1)⟩

/-- For a scheme `X` the following are equivalent: `X` is regular; the rings of sections of all
affine opens are regular; those of the members of some affine open cover are regular; `X` has an
open cover by regular schemes ([Stacks, Tag 02IU]). -/
@[stacks 02IU "equivalent conditions"]
theorem isRegular_tfae_cover (X : Scheme.{u}) :
    List.TFAE [
      IsRegular X,
      ∀ U : X.affineOpens, IsRegularRing Γ(X, U),
      ∃ (I : Type u) (U : I → X.affineOpens),
        (⨆ i, (U i).val) = ⊤ ∧ ∀ i, IsRegularRing Γ(X, U i),
      ∃ (I : Type u) (U : I → X.Opens),
        (⨆ i, U i) = ⊤ ∧ ∀ i, IsRegular (U i).toScheme] := by
  refine List.tfae_of_forall
    (b := IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil] at hP
  rcases hP with rfl | rfl | rfl | rfl | hP
  · exact (isRegular_tfae X).out 1 2 rfl rfl
  · exact forall_affineOpen_isRegularRing_iff X
  · exact exists_affine_cover_isRegularRing_iff X
  · exact exists_open_cover_isRegular_iff X
  · cases hP

/-- An open subscheme of a regular scheme is regular ([Stacks, Tag 02IU]). -/
@[stacks 02IU "open subschemes"]
theorem IsRegular.restrict {X : Scheme.{u}} (hX : IsRegular X) (U : X.Opens) :
    IsRegular U.toScheme := by
  have hLocX := ((isRegular_tfae X).out 1 2 rfl rfl).mp hX
  have := hLocX.1
  exact ((isRegular_tfae U.toScheme).out 2 1 rfl rfl).mp
    ⟨inferInstance, fun x ↦ (isRegularLocalRing_restrict_stalk_iff U x).mpr (hLocX.2 x.1)⟩

end Cover

/-- A regular scheme is locally Noetherian. -/
theorem isLocallyNoetherian_of_isRegular {X : Scheme.{u}} (hX : IsRegular X) :
    IsLocallyNoetherian X :=
  (((isRegular_tfae X).out 1 2 rfl rfl).mp hX).1

end AlgebraicGeometry
