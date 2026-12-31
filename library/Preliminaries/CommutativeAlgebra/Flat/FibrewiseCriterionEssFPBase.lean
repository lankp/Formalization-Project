/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FibrewiseCriterionEssFPBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFP

/-!
# The fibrewise criterion for flatness: finite presentation of the middle ring

## Main results

* `Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal`: in the
  fibrewise criterion it suffices that `S` is essentially of finite type over `R`; then `S` is
  essentially of finite presentation.

## References

* [Stacks Project, Tag 05UV](https://stacks.math.columbia.edu/tag/05UV)
-/

@[expose] public section

namespace DCAG.Flatness.FibrewiseCriterionEssFP

universe u v w

open IsLocalRing

/-! ### The two ideals -/

/-- If `B ⧸ I` is Noetherian then every ideal `J` of `B` contains a finitely generated ideal `J₀`
with `J ≤ J₀ + I`. -/
private theorem exists_fg_le_sup_of_isNoetherianRing_quotient {B : Type*} [CommRing B]
    (I J : Ideal B) [IsNoetherianRing (B ⧸ I)] : ∃ J₀ ≤ J, J₀.FG ∧ J ≤ J₀ ⊔ I := by
  classical
  obtain ⟨s, hs⟩ :=
    (isNoetherianRing_iff.mp ‹IsNoetherianRing (B ⧸ I)›).noetherian (J.map (Ideal.Quotient.mk I))
  have hlift : ∀ g ∈ (s : Set (B ⧸ I)), ∃ c ∈ J, Ideal.Quotient.mk I c = g := by
    intro g hg
    refine (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ?_
    rw [← hs]; exact Ideal.subset_span hg
  choose! c hcJ hcmk using hlift
  refine ⟨Ideal.span (c '' (s : Set (B ⧸ I))), Ideal.span_le.mpr ?_,
    Submodule.fg_span (s.finite_toSet.image c), fun x hx ↦ ?_⟩
  · rintro _ ⟨g, hg, rfl⟩; exact hcJ g hg
  · have hmap : J.map (Ideal.Quotient.mk I)
        ≤ (Ideal.span (c '' (s : Set (B ⧸ I)))).map (Ideal.Quotient.mk I) := by
      rw [← hs, Ideal.span_le]
      intro g hg
      rw [← hcmk g hg]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨g, hg, rfl⟩)
    have hmem := hmap (Ideal.mem_map_of_mem _ hx)
    rwa [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hmem

/-- Let `B` be an `R`-algebra with `𝔪B` inside the Jacobson radical and `B ⧸ 𝔪B`
Noetherian, and let `J` be an ideal of `B`. If `B ⧸ J'` is flat over `R` for every finitely
generated `J' ≤ J` with `J ≤ J' + 𝔪B`, then `J` is finitely generated. -/
private theorem fg_of_forall_flat_quotient {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {𝔪 : Ideal R} (hjac : 𝔪.map (algebraMap R B) ≤ (⊥ : Ideal B).jacobson)
    [IsNoetherianRing (B ⧸ 𝔪.map (algebraMap R B))] (J : Ideal B)
    (hflat : ∀ J' ≤ J, J'.FG → J ≤ J' ⊔ 𝔪.map (algebraMap R B) → Module.Flat R (B ⧸ J')) :
    J.FG := by
  obtain ⟨J₀, hJ₀le, hJ₀fg, hJle⟩ :=
    exists_fg_le_sup_of_isNoetherianRing_quotient (𝔪.map (algebraMap R B)) J
  suffices hJ : J = J₀ from hJ ▸ hJ₀fg
  refine le_antisymm (fun x hx ↦ ?_) hJ₀le
  have hxle : Ideal.span {x} ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hfg : (J₀ ⊔ Ideal.span {x}).FG :=
    Submodule.FG.sup hJ₀fg (Submodule.fg_span_singleton x)
  have := hflat _ (sup_le hJ₀le hxle) hfg (hJle.trans (sup_le_sup_right le_sup_left _))
  have hEq : J₀ ⊔ Ideal.span {x} = J₀ :=
    Ideal.eq_of_le_sup_map_of_flat_quotient hfg le_sup_left 𝔪 hjac
      (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hJle hx))))
  exact hEq ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton x))

/-! ### Essential finite presentation -/

/-- If `B` is essentially of finite presentation over `R` and `B → S` is surjective with finitely
generated kernel, then `S` is essentially of finite presentation over `R`. -/
private theorem essentiallyOfFinitePresentation_of_surjective_of_fg_ker {R B S : Type*}
    [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra B S] [Algebra R S]
    [IsScalarTower R B S] (hB : (algebraMap R B).EssentiallyOfFinitePresentation)
    (hsurj : Function.Surjective (algebraMap B S))
    (hfg : (RingHom.ker (algebraMap B S)).FG) :
    (algebraMap R S).EssentiallyOfFinitePresentation := by
  rw [IsScalarTower.algebraMap_eq R B S]
  exact RingHom.EssentiallyOfFinitePresentation.comp hB (.of_surjective _ hsurj hfg)

/-- If `R ⧸ I` is Noetherian and `σ` is finite then `R[σ] ⧸ I·R[σ]` is Noetherian. See also
[EGA, IV 1.4.1]. -/
private theorem isNoetherianRing_quotient_map_mvPolynomial {R : Type*} [CommRing R] {σ : Type*}
    [Finite σ] (I : Ideal R) [IsNoetherianRing (R ⧸ I)] :
    IsNoetherianRing (MvPolynomial σ R ⧸ I.map (algebraMap R (MvPolynomial σ R))) := by
  classical
  have : IsNoetherianRing (MvPolynomial σ (R ⧸ I)) := MvPolynomial.isNoetherianRing
  rw [MvPolynomial.algebraMap_eq]
  exact isNoetherianRing_of_ringEquiv (MvPolynomial σ (R ⧸ I))
    (MvPolynomial.quotientEquivQuotientMvPolynomial I).toRingEquiv

/-- If `P ⧸ I` is Noetherian and `Pₘ` is a localization of `P`, then `Pₘ ⧸ I·Pₘ` is
Noetherian. -/
private theorem isNoetherianRing_quotient_map_of_isLocalization {P Pₘ : Type*} [CommRing P]
    [CommRing Pₘ] [Algebra P Pₘ] (M : Submonoid P) [IsLocalization M Pₘ] (I : Ideal P)
    [IsNoetherianRing (P ⧸ I)] : IsNoetherianRing (Pₘ ⧸ I.map (algebraMap P Pₘ)) :=
  IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (P ⧸ I) M) _
    ‹IsNoetherianRing (P ⧸ I)›

/-- Let `S` be a local ring, essentially of finite type over `R`, let `g : P → S` be a ring map
whose image contains the finite type subalgebra of which `S` is a localization, and let `q` be the
preimage of the maximal ideal. Then `P_q → S` is surjective. -/
private theorem surjective_lift_atPrime {R S P : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S] [CommRing P] (g : P →+* S)
    (hg : ∀ a : Algebra.EssFiniteType.subalgebra R S, ∃ p, g p = a) (q : Ideal P) [q.IsPrime]
    (hq : ∀ y : P, y ∈ q.primeCompl ↔ IsUnit (g y)) :
    Function.Surjective (IsLocalization.lift (M := q.primeCompl) (S := Localization.AtPrime q)
      (g := g) fun y ↦ (hq y).mp y.2) := by
  intro s
  obtain ⟨⟨a, t⟩, hs⟩ := IsLocalization.surj (Algebra.EssFiniteType.submonoid R S) s
  obtain ⟨p, hp⟩ := hg a
  obtain ⟨w, hw⟩ := hg t
  have ht : IsUnit (g w) := by
    rw [hw]
    simpa [Algebra.EssFiniteType.submonoid, IsUnit.submonoid] using t.2
  refine ⟨IsLocalization.mk' _ p ⟨w, (hq w).mpr ht⟩, (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_⟩
  rw [hp, hw, mul_comm]
  exact hs.symm

/-- A local homomorphism `R → S` of local rings, essentially of finite type, factors as `R → B → S`
with `B` local and essentially of finite presentation over `R`, `B → S` surjective, `𝔪B` contained
in the maximal ideal of `B`, and `B ⧸ 𝔪B` Noetherian. -/
private theorem exists_essFP_surjective_of_essFiniteType (R : Type u) (S : Type v) [CommRing R]
    [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.EssFiniteType R S] :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra R B) (_ : Algebra B S)
      (_ : IsScalarTower R B S),
      (algebraMap R B).EssentiallyOfFinitePresentation ∧
      Function.Surjective (algebraMap B S) ∧
      (maximalIdeal R).map (algebraMap R B) ≤ maximalIdeal B ∧
      IsNoetherianRing (B ⧸ (maximalIdeal R).map (algebraMap R B)) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R (Algebra.EssFiniteType.subalgebra R S))
  let P := MvPolynomial (Fin n) R
  let ψ : P →ₐ[R] S := (Algebra.EssFiniteType.subalgebra R S).val.comp f
  let q : Ideal P := (maximalIdeal S).comap ψ.toRingHom
  have hq (y : P) : y ∈ q.primeCompl ↔ IsUnit (ψ.toRingHom y) := not_not
  let L := Localization.AtPrime q
  let algLS : Algebra L S := (IsLocalization.lift (M := q.primeCompl) (S := L) (g := ψ.toRingHom)
    fun y ↦ (hq y).mp y.2).toAlgebra
  have towerRLS : IsScalarTower R L S := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R P L r]
    exact (ψ.commutes r).symm.trans (IsLocalization.lift_eq _ _).symm
  have hRL : IsLocalHom (algebraMap R L) := ⟨fun r hr ↦ isUnit_of_map_unit (algebraMap R S) r
    (IsScalarTower.algebraMap_apply R L S r ▸ hr.map _)⟩
  have : IsNoetherianRing (R ⧸ maximalIdeal R) :=
    isNoetherianRing_of_ringEquiv (IsLocalRing.ResidueField R) (RingEquiv.refl _)
  have := isNoetherianRing_quotient_map_mvPolynomial (R := R) (σ := Fin n) (maximalIdeal R)
  have hN : IsNoetherianRing (L ⧸ (maximalIdeal R).map (algebraMap R L)) := by
    rw [IsScalarTower.algebraMap_eq R P L, ← Ideal.map_map]
    exact isNoetherianRing_quotient_map_of_isLocalization q.primeCompl _
  exact ⟨L, inferInstance, inferInstance, inferInstance, algLS, towerRLS,
    .of_isLocalization (C := P) q.primeCompl, surjective_lift_atPrime ψ.toRingHom
      (fun a ↦ (hf a).imp fun _ h ↦ congrArg Subtype.val h) q hq,
    ((IsLocalRing.local_hom_TFAE (algebraMap R L)).out 1 3).mp hRL, hN⟩

/-! ### The fibre over the closed point -/

/-- Let `R → T → S → S'` be local homomorphisms with `T → S` surjective and `ker (T → S) ⊆ 𝔪T`, and
let `T` and `S'` be essentially of finite presentation over `R`. Let `M ≠ 0` be a finitely presented
`S'`-module that is flat over `R` with `M/𝔪M` flat over `S/𝔪S`. Then `T` is flat over `R`. -/
private theorem flat_of_flat_fibre_of_surjective {R T S S' M : Type*} [CommRing R] [CommRing T]
    [CommRing S] [CommRing S'] [IsLocalRing R] [IsLocalRing T] [IsLocalRing S] [IsLocalRing S']
    [Algebra R T] [Algebra T S] [Algebra R S] [IsScalarTower R T S] [IsLocalHom (algebraMap R T)]
    [Algebra S S'] [Algebra R S'] [IsScalarTower R S S'] [IsLocalHom (algebraMap S S')]
    [AddCommGroup M] [Module R M] [Module S M] [Module S' M]
    [IsScalarTower R S M] [IsScalarTower S S' M]
    [Module.FinitePresentation S' M] [Nontrivial M] [Module.Flat R M]
    [hfibre : Module.Flat (S ⧸ (maximalIdeal R).map (algebraMap R S))
      (M ⧸ ((maximalIdeal R).map (algebraMap R S) • (⊤ : Submodule S M)))]
    (hT : (algebraMap R T).EssentiallyOfFinitePresentation)
    (hS' : (algebraMap R S').EssentiallyOfFinitePresentation)
    (hsurj : Function.Surjective (algebraMap T S))
    (hker : RingHom.ker (algebraMap T S) ≤ (maximalIdeal R).map (algebraMap R T)) :
    Module.Flat R T := by
  let : Algebra T S' := ((algebraMap S S').comp (algebraMap T S)).toAlgebra
  have : IsScalarTower T S S' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R T S' := .to₁₂₄ R T S S'
  let : Module T M := Module.compHom M (algebraMap T S)
  have : IsScalarTower T S M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower T S' M := .to₁₃₄ T S S' M
  have : IsScalarTower R T M := .to₁₂₄ R T S M
  rw [IsScalarTower.algebraMap_eq R T S, ← Ideal.map_map] at hfibre
  have := Module.Flat.quotient_smul_top_of_surjective (M := M) hsurj _ hker
  have : IsLocalHom (algebraMap T S) := Function.Surjective.isLocalHom _ hsurj
  have : IsLocalHom (algebraMap T S') :=
    RingHom.isLocalHom_comp (algebraMap S S') (algebraMap T S)
  exact (Module.flat_algebra_and_flat_of_flat_quotient_maximalIdeal (S' := S') (M := M) hT hS').1

/-- Let `R → S → S'` and `M` be as in the fibrewise criterion with `S'` essentially of finite
presentation over `R`. Let `B → S` be a surjection from a local `R`-algebra essentially of finite
presentation, with `𝔪B` contained in the maximal ideal of `B`, and let `J ≤ ker (B → S)` be finitely
generated with `ker (B → S) ≤ J + 𝔪B`. Then `B ⧸ J` is flat over `R`. -/
private theorem flat_quotient_of_flat_fibre {R B S S' M : Type*} [CommRing R] [CommRing B]
    [CommRing S] [CommRing S'] [IsLocalRing R] [IsLocalRing B] [IsLocalRing S] [IsLocalRing S']
    [Algebra R B] [Algebra B S] [Algebra R S] [IsScalarTower R B S]
    [Algebra S S'] [Algebra R S'] [IsScalarTower R S S'] [IsLocalHom (algebraMap S S')]
    [AddCommGroup M] [Module R M] [Module S M] [Module S' M]
    [IsScalarTower R S M] [IsScalarTower S S' M]
    [Module.FinitePresentation S' M] [Nontrivial M] [Module.Flat R M]
    [Module.Flat (S ⧸ (maximalIdeal R).map (algebraMap R S))
      (M ⧸ ((maximalIdeal R).map (algebraMap R S) • (⊤ : Submodule S M)))]
    (hB : (algebraMap R B).EssentiallyOfFinitePresentation)
    (hS' : (algebraMap R S').EssentiallyOfFinitePresentation)
    (hsurj : Function.Surjective (algebraMap B S))
    (hmle : (maximalIdeal R).map (algebraMap R B) ≤ maximalIdeal B)
    (J : Ideal B) (hJfg : J.FG) (hJle : J ≤ RingHom.ker (algebraMap B S))
    (hJsup : RingHom.ker (algebraMap B S) ≤ J ⊔ (maximalIdeal R).map (algebraMap R B)) :
    Module.Flat R (B ⧸ J) := by
  have : Nontrivial (B ⧸ J) := Submodule.Quotient.nontrivial_iff.mpr fun h ↦
    RingHom.ker_ne_top (algebraMap B S) (top_le_iff.mp (h ▸ hJle))
  have : IsLocalRing (B ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let f : B ⧸ J →+* S := Ideal.Quotient.lift J (algebraMap B S) fun a ha ↦ hJle ha
  let : Algebra (B ⧸ J) S := f.toAlgebra
  have : IsScalarTower R (B ⧸ J) S := .of_algebraMap_eq (IsScalarTower.algebraMap_apply R B S)
  have : IsLocalHom (algebraMap R B) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap R B)).out 3 1).mp hmle
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap R (B ⧸ J)) :=
    RingHom.isLocalHom_comp (Ideal.Quotient.mk J) (algebraMap R B)
  refine flat_of_flat_fibre_of_surjective (S := S) (S' := S') (M := M)
    (essentiallyOfFinitePresentation_of_surjective_of_fg_ker hB Ideal.Quotient.mk_surjective
      (by rwa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker])) hS'
    (fun s ↦ (hsurj s).imp' (Ideal.Quotient.mk J) fun _ h ↦ h) fun x hx ↦ ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hJsup hx)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hy, zero_add,
    show algebraMap R (B ⧸ J) = (Ideal.Quotient.mk J).comp (algebraMap R B) from rfl,
    ← Ideal.map_map]
  exact Ideal.mem_map_of_mem _ hz

end DCAG.Flatness.FibrewiseCriterionEssFP

open IsLocalRing DCAG.Flatness.FibrewiseCriterionEssFP in
/-- Let `R → S → S'` be local homomorphisms of local rings with `S'` essentially of finite
presentation and `S` essentially of finite type over `R`, and let `M ≠ 0` be an `S'`-module of
finite presentation. If `M/𝔪M` is flat over `S/𝔪S` and `M` is flat over `R`, then `S` is essentially
of finite presentation and flat over `R`, and `M` is flat over `S`. See also [EGA, IV 11.3.10],
[SGA, 1 I 5.9], [SGA, 3 VIB 1.3.0], [SGA, 3 VIB 12.7], [SGA, 3 X 3.5], [SGA, 1 IV 5.9],
[SGA, 3 VIB 2.5]. -/
@[stacks 05UV]
theorem
    Module.essentiallyOfFinitePresentation_and_flat_and_flat_of_flat_quotient_maximalIdeal
    {R S S' M : Type*} [CommRing R] [CommRing S] [CommRing S']
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [IsLocalHom (algebraMap R S)] [IsLocalHom (algebraMap S S')]
    [AddCommGroup M] [Module R M] [Module S M] [Module S' M]
    [IsScalarTower R S M] [IsScalarTower S S' M]
    [Algebra.EssFiniteType R S] [Module.FinitePresentation S' M] [Nontrivial M] [Module.Flat R M]
    [Module.Flat (S ⧸ (maximalIdeal R).map (algebraMap R S))
      (M ⧸ ((maximalIdeal R).map (algebraMap R S) • (⊤ : Submodule S M)))]
    (hS' : (algebraMap R S').EssentiallyOfFinitePresentation) :
    (algebraMap R S).EssentiallyOfFinitePresentation ∧ Module.Flat R S ∧ Module.Flat S M := by
  have hS : (algebraMap R S).EssentiallyOfFinitePresentation := by
    obtain ⟨B, instB, instLocB, instRB, instBS, instTower, hB, hsurj, hmle, hNoeth⟩ :=
      exists_essFP_surjective_of_essFiniteType R S
    let := instB; let := instLocB; let := instRB; let := instBS; let := instTower
    have := hNoeth
    exact essentiallyOfFinitePresentation_of_surjective_of_fg_ker hB hsurj
      (fg_of_forall_flat_quotient (𝔪 := maximalIdeal R)
        (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hmle) _
        fun J hJle hJfg hJsup ↦ flat_quotient_of_flat_fibre (M := M) hB hS' hsurj hmle J hJfg hJle
          hJsup)
  exact ⟨hS, Module.flat_algebra_and_flat_of_flat_quotient_maximalIdeal (S' := S') (M := M) hS hS'⟩
