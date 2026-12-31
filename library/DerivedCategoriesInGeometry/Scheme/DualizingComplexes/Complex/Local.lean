/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Complex/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the category of finite-length
modules added; names, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Linear autoequivalences of finite-length modules

Let `A` be a Noetherian local ring with maximal ideal `𝔪`.  Every `A`-linear self-equivalence `F` of
the category of `A`-modules of finite length is isomorphic to the identity functor.

For each `n` there is an isomorphism `A / 𝔪^(n+1) ≅ F(A / 𝔪^(n+1))`, compatible with the projections
`A / 𝔪^(n+2) → A / 𝔪^(n+1)`.  A module `X` of finite length killed by `𝔪^(n+1)` is
`Hom(A / 𝔪^(n+1), X)`, which gives `X ≅ F(X)`.

## Main definitions

* `Dualizing.FiniteLengthModules`: the category of modules of finite length.

## Main results

* `IsFiniteLength.exists_maximalIdeal_pow_le_annihilator`: a module of finite length over a local
  ring is killed by a power of the maximal ideal.
* `IsLocalRing.nonempty_linearEquiv_residueField`: a simple module over a local ring is isomorphic
  to the residue field.
* `Dualizing.FiniteLengthModules.nonempty_iso_id_of_linear`: a linear self-equivalence of
  `FiniteLengthModules A` is isomorphic to the identity functor.

## References

* [Stacks Project, Tag 0A7P](https://stacks.math.columbia.edu/tag/0A7P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u v

/-- A module of finite length over a local ring is killed by a power of the maximal ideal. -/
theorem IsFiniteLength.exists_maximalIdeal_pow_le_annihilator {A : Type*} [CommRing A]
    [IsLocalRing A] {M : Type*} [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M) :
    ∃ n : ℕ, maximalIdeal A ^ n ≤ Module.annihilator A M := by
  induction hM with
  | of_subsingleton => exact ⟨0, by simp [Module.annihilator_eq_top_iff.mpr ‹_›]⟩
  | @of_simple_quotient M _ _ N _ _ ih =>
      obtain ⟨n, hn⟩ := ih
      have hQ : maximalIdeal A ≤ Module.annihilator A (M ⧸ N) :=
        (IsLocalRing.eq_maximalIdeal IsSimpleModule.annihilator_isMaximal).ge
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Ideal.mul_le]
      intro r hr s hs
      rw [Module.mem_annihilator]
      intro x
      have hsx : s • x ∈ N :=
        (Submodule.Quotient.mk_eq_zero N).mp (Module.mem_annihilator.mp (hQ hs) (N.mkQ x))
      rw [mul_smul]
      exact congrArg Subtype.val (Module.mem_annihilator.mp (hn hr) ⟨s • x, hsx⟩)

/-- A simple module over a local ring is isomorphic to the residue field. -/
theorem IsLocalRing.nonempty_linearEquiv_residueField (A : Type*) [CommRing A] [IsLocalRing A]
    (M : Type*) [AddCommGroup M] [Module A M] [IsSimpleModule A M] :
    Nonempty (M ≃ₗ[A] ResidueField A) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A M)
  rw [IsLocalRing.eq_maximalIdeal hI] at e
  exact ⟨e⟩

namespace Dualizing

/-- The category of `A`-modules of finite length, in any universe above that of `A`. -/
@[sga "2 IV 4.2"]
abbrev FiniteLengthModules (A : Type u) [CommRing A] :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{max v u} A ↦ IsFiniteLength A M)

namespace FiniteLengthModules

/-! ### Annihilators -/

section Annihilator

variable {A : Type u} [CommRing A]

/-- `r • 𝟙 X = 0` if and only if `r` annihilates `X`. -/
private lemma smul_id_eq_zero_iff (X : FiniteLengthModules.{u, u} A) (r : A) :
    r • 𝟙 X = 0 ↔ r ∈ Module.annihilator A X.obj := by
  rw [Module.mem_annihilator]
  refine ⟨fun h x ↦ congrArg (fun f : X ⟶ X ↦ f.hom.hom x) h, fun h ↦ ?_⟩
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext h

/-- A linear self-equivalence preserves annihilators. -/
private lemma annihilator_functor_obj
    (F : FiniteLengthModules.{u, u} A ≌ FiniteLengthModules.{u, u} A) [F.functor.Linear A]
    (X : FiniteLengthModules.{u, u} A) :
    Module.annihilator A (F.functor.obj X).obj = Module.annihilator A X.obj := by
  ext r
  rw [← smul_id_eq_zero_iff, ← smul_id_eq_zero_iff, ← F.functor.map_id, ← F.functor.map_smul,
    F.functor.map_eq_zero_iff]

/-- A module of finite length is killed by some `𝔪^(n+1)`. -/
private lemma exists_maximalIdeal_pow_succ_le_annihilator [IsLocalRing A]
    (X : FiniteLengthModules.{u, u} A) :
    ∃ n : ℕ, maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj := by
  obtain ⟨n, hn⟩ := X.property.exists_maximalIdeal_pow_le_annihilator
  exact ⟨n, (Ideal.pow_le_pow_right n.le_succ).trans hn⟩

end Annihilator

/-! ### The residue field -/

/-- The quotient of a local ring by its maximal ideal is a simple module. -/
private lemma isSimpleModule_quotient_maximalIdeal (A : Type u) [CommRing A] [IsLocalRing A] :
    IsSimpleModule A (A ⧸ maximalIdeal A) :=
  isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal A))

/-- A simple module over a local ring is isomorphic to the residue field, as an object of the
category of modules. -/
private lemma nonempty_iso_quotient_maximalIdeal (A : Type u) [CommRing A] [IsLocalRing A]
    (M : ModuleCat.{u} A) [IsSimpleModule A M] :
    Nonempty (M ≅ ModuleCat.of A (A ⧸ maximalIdeal A)) :=
  (IsLocalRing.nonempty_linearEquiv_residueField A M).map fun e ↦ e.toModuleIso

/-- The residue field as a module of finite length. -/
private abbrev residueField (A : Type u) [CommRing A] [IsLocalRing A] :
    FiniteLengthModules.{u, u} A :=
  ⟨ModuleCat.of A (A ⧸ maximalIdeal A), by
    have := isSimpleModule_quotient_maximalIdeal A
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩⟩

/-! ### Closure properties of finite length -/

section Closure

variable (A : Type u) [CommRing A]

/-- Submodules of modules of finite length have finite length. -/
private instance instIsClosedUnderSubobjects :
    ObjectProperty.IsClosedUnderSubobjects
      ((fun M : ModuleCat.{u} A ↦ IsFiniteLength A M) : ObjectProperty (ModuleCat.{u} A)) where
  prop_of_mono f _ hY :=
    IsFiniteLength.of_injective hY ((ModuleCat.mono_iff_injective f).mp inferInstance)

/-- Quotients of modules of finite length have finite length. -/
private instance instIsClosedUnderQuotients :
    ObjectProperty.IsClosedUnderQuotients
      ((fun M : ModuleCat.{u} A ↦ IsFiniteLength A M) : ObjectProperty (ModuleCat.{u} A)) where
  prop_of_epi f _ hX :=
    IsFiniteLength.of_surjective hX ((ModuleCat.epi_iff_surjective f).mp inferInstance)

/-- The zero module has finite length. -/
private instance instContainsZero :
    ObjectProperty.ContainsZero
      ((fun M : ModuleCat.{u} A ↦ IsFiniteLength A M) : ObjectProperty (ModuleCat.{u} A)) where
  exists_zero := ⟨ModuleCat.of A (Fin 0 → A), ModuleCat.isZero_iff_subsingleton.2 inferInstance,
    IsFiniteLength.of_subsingleton⟩

/-- A finite product of modules of finite length has finite length. -/
private lemma isFiniteLength_product {J : Type} [Finite J] (f : J → ModuleCat.{u} A)
    (hf : ∀ j, IsFiniteLength A (f j)) : IsFiniteLength A (∏ᶜ f : ModuleCat.{u} A) := by
  have (j : J) : IsNoetherian A (f j) := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hf j)).1
  have (j : J) : IsArtinian A (f j) := (isFiniteLength_iff_isNoetherian_isArtinian.mp (hf j)).2
  have hpi : IsFiniteLength A (∀ j, f j) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  let e : ∏ᶜ f ≅ ModuleCat.of A (∀ j, f j) :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit (Discrete.functor f))
      (ModuleCat.HasLimit.productLimitCone f).isLimit
  exact IsFiniteLength.of_injective hpi ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)

/-- Binary products of modules of finite length have finite length. -/
private instance instIsClosedUnderBinaryProducts :
    ObjectProperty.IsClosedUnderLimitsOfShape
      ((fun M : ModuleCat.{u} A ↦ IsFiniteLength A M) : ObjectProperty (ModuleCat.{u} A))
      (Discrete WalkingPair) := by
  refine ⟨?_⟩
  rintro X ⟨p⟩
  let f : WalkingPair → ModuleCat.{u} A := fun j ↦ p.diag.obj ⟨j⟩
  have hdiag : Discrete.functor f = p.diag := Discrete.functor_ext (fun _ ↦ rfl)
  let q := p.toLimitPresentation.changeDiag (eqToIso hdiag)
  let e : X ≅ (∏ᶜ f : ModuleCat.{u} A) :=
    IsLimit.conePointUniqueUpToIso q.isLimit (limit.isLimit (Discrete.functor f))
  exact IsFiniteLength.of_injective (f := e.hom.hom)
    (isFiniteLength_product A f (fun j ↦ p.prop_diag_obj ⟨j⟩))
    ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)

/-- Finite products of modules of finite length have finite length. -/
private instance instIsClosedUnderFiniteProducts :
    ObjectProperty.IsClosedUnderFiniteProducts
      ((fun M : ModuleCat.{u} A ↦ IsFiniteLength A M) : ObjectProperty (ModuleCat.{u} A)) :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- A self-equivalence of the category of modules of finite length is additive. -/
private lemma additive_functor
    (F : FiniteLengthModules.{u, u} A ≌ FiniteLengthModules.{u, u} A) : F.functor.Additive :=
  Functor.additive_of_preserves_binary_products F.functor

end Closure

/-! ### Simple objects -/

/-- A simple object of the category of modules of finite length is a simple module. -/
private lemma isSimpleModule_obj {A : Type u} [CommRing A]
    (X : FiniteLengthModules.{u, u} A) [Simple X] : IsSimpleModule A X.obj := by
  let P : ObjectProperty (ModuleCat.{u} A) := fun M ↦ IsFiniteLength A M
  have : Simple X.obj := by
    refine ⟨fun {Y} f _ ↦ ?_⟩
    let g : (⟨Y, P.prop_of_mono f X.property⟩ : P.FullSubcategory) ⟶ X := P.homMk f
    have : Mono g := P.ι.mono_of_mono_map (inferInstanceAs (Mono f))
    refine (P.isIso_hom_iff g).trans ((Simple.mono_isIso_iff_nonzero g).trans ?_)
    exact ⟨fun h hf ↦ h (ObjectProperty.hom_ext _ hf),
      fun h hg ↦ h (congrArg InducedCategory.Hom.hom hg)⟩
  exact isSimpleModule_of_simple X.obj

/-- A self-equivalence carries the residue field to a copy of itself. -/
private lemma nonempty_functor_obj_residueField_iso (A : Type u) [CommRing A] [IsLocalRing A]
    (F : FiniteLengthModules.{u, u} A ≌ FiniteLengthModules.{u, u} A) :
    Nonempty (F.functor.obj (residueField A) ≅ residueField A) := by
  let P : ObjectProperty (ModuleCat.{u} A) := fun M ↦ IsFiniteLength A M
  have := isSimpleModule_quotient_maximalIdeal A
  have : Simple (P.ι.obj (residueField A)) :=
    inferInstanceAs (Simple (ModuleCat.of A (A ⧸ maximalIdeal A)))
  have : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : Simple (residueField A) := Functor.simple_of_simple_obj P.ι (residueField A)
  have : Simple (F.functor.obj (residueField A)) := simple_obj F.functor (residueField A)
  have := isSimpleModule_obj (F.functor.obj (residueField A))
  obtain ⟨e⟩ := nonempty_iso_quotient_maximalIdeal A (F.functor.obj (residueField A)).obj
  exact ⟨P.isoMk e⟩

/-! ### Cyclic modules -/

section Cyclic

variable (A : Type u) [CommRing A]

/-- A linear map `A / I → A / J` with `I ≤ J` is a multiple of the projection. -/
private lemma exists_eq_smul_factorₐ {I J : Ideal A} (hIJ : I ≤ J)
    (f : (A ⧸ I) →ₗ[A] (A ⧸ J)) :
    ∃ r : A, f = r • (Ideal.Quotient.factorₐ A hIJ).toLinearMap := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f 1)
  refine ⟨r, ?_⟩
  apply Submodule.linearMap_qext
  apply LinearMap.ext_ring
  change f 1 = r • Ideal.Quotient.factorₐ A hIJ 1
  rw [map_one (Ideal.Quotient.factorₐ A hIJ), ← hr, Algebra.smul_def, mul_one,
    Ideal.Quotient.algebraMap_eq]

variable [IsLocalRing A]

/-- A finite module `M` over a local ring is cyclic if all linear maps from `M` to the residue field
are multiples of a nonzero one. -/
private lemma exists_span_singleton_eq_top (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] (g : M →ₗ[A] (A ⧸ maximalIdeal A)) (hg : g ≠ 0)
    (hgen : ∀ h : M →ₗ[A] (A ⧸ maximalIdeal A), ∃ r : A, h = r • g) :
    ∃ e : M, Submodule.span A {e} = ⊤ := by
  have := isSimpleModule_quotient_maximalIdeal A
  obtain ⟨e, he⟩ := g.surjective_of_ne_zero hg 1
  refine ⟨e, ?_⟩
  by_contra hspan
  obtain ⟨S, hS, hle⟩ := (eq_top_or_exists_le_coatom (Submodule.span A {e})).resolve_left hspan
  have : IsSimpleModule A (M ⧸ S) := isSimpleModule_iff_isCoatom.mpr hS
  obtain ⟨i⟩ := nonempty_iso_quotient_maximalIdeal A (ModuleCat.of A (M ⧸ S))
  let h : M →ₗ[A] (A ⧸ maximalIdeal A) := i.hom.hom.comp S.mkQ
  have hh : Function.Surjective h :=
    ((ModuleCat.epi_iff_surjective i.hom).mp inferInstance).comp S.mkQ_surjective
  have hhe : h e = 0 := by
    have hq : S.mkQ e = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (hle (Submodule.mem_span_singleton_self e))
    simp [h, hq]
  obtain ⟨r, hr⟩ := hgen h
  have hr1 : r • (1 : A ⧸ maximalIdeal A) = 0 := by simpa [hr, he] using hhe
  refine LinearMap.ne_zero_of_surjective hh (hr.trans (LinearMap.ext fun x ↦ ?_))
  rw [LinearMap.smul_apply, LinearMap.zero_apply, ← mul_one (g x), ← mul_smul_comm, hr1, mul_zero]

variable (F : FiniteLengthModules.{u, u} A ≌ FiniteLengthModules.{u, u} A) [F.functor.Linear A]
  {I : Ideal A} (hI : I ≤ maximalIdeal A) (hfin : IsFiniteLength A (A ⧸ I))

include hI in
/-- For `Q = A / I` with `I ≤ 𝔪`, all linear maps from `F(Q)` to the residue field are multiples of
a nonzero one. -/
private lemma exists_generator_hom_residueField :
    ∃ g : (F.functor.obj ⟨ModuleCat.of A (A ⧸ I), hfin⟩).obj →ₗ[A] (A ⧸ maximalIdeal A),
      g ≠ 0 ∧ ∀ h : (F.functor.obj ⟨ModuleCat.of A (A ⧸ I), hfin⟩).obj →ₗ[A] (A ⧸ maximalIdeal A),
        ∃ r : A, h = r • g := by
  let P : ObjectProperty (ModuleCat.{u} A) := fun M ↦ IsFiniteLength A M
  let Q : P.FullSubcategory := ⟨ModuleCat.of A (A ⧸ I), hfin⟩
  obtain ⟨e⟩ := nonempty_functor_obj_residueField_iso A F
  let q : Q ⟶ residueField A :=
    P.homMk (ModuleCat.ofHom (Ideal.Quotient.factorₐ A hI).toLinearMap)
  have hq : q ≠ 0 := fun h ↦
    LinearMap.ne_zero_of_surjective (f := (Ideal.Quotient.factorₐ A hI).toLinearMap)
      (Ideal.Quotient.factor_surjective hI)
      (congrArg (fun f : Q ⟶ residueField A ↦ f.hom.hom) h)
  refine ⟨(F.functor.map q ≫ e.hom).hom.hom, fun h ↦ hq ?_, fun h ↦ ?_⟩
  · have h0 : F.functor.map q ≫ e.hom = 0 := P.hom_ext (ModuleCat.hom_ext h)
    exact F.functor.zero_of_map_zero q ((Preadditive.IsIso.comp_right_eq_zero _ e.hom).mp h0)
  · let h' : F.functor.obj Q ⟶ residueField A := P.homMk (ModuleCat.ofHom h)
    obtain ⟨f, hf⟩ := F.functor.map_surjective (h' ≫ e.inv)
    obtain ⟨r, hr⟩ := exists_eq_smul_factorₐ A hI f.hom.hom
    have hfq : f = r • q := P.hom_ext (ModuleCat.hom_ext hr)
    have hh' : h' = r • (F.functor.map q ≫ e.hom) := by
      rw [← Linear.smul_comp, ← F.functor.map_smul, ← hfq, hf, Category.assoc, e.inv_hom_id,
        Category.comp_id]
    exact ⟨r, congrArg (fun t : F.functor.obj Q ⟶ residueField A ↦ t.hom.hom) hh'⟩

include hI in
/-- `F(A / I) ≅ A / I` for an ideal `I ≤ 𝔪` with `A / I` of finite length. -/
private lemma nonempty_iso_functor_obj_quotient :
    Nonempty ((⟨ModuleCat.of A (A ⧸ I), hfin⟩ : FiniteLengthModules.{u, u} A) ≅
      F.functor.obj ⟨ModuleCat.of A (A ⧸ I), hfin⟩) := by
  let P : ObjectProperty (ModuleCat.{u} A) := fun M ↦ IsFiniteLength A M
  let Q : P.FullSubcategory := ⟨ModuleCat.of A (A ⧸ I), hfin⟩
  obtain ⟨g, hg, hgen⟩ := exists_generator_hom_residueField A F hI hfin
  have : IsNoetherian A (F.functor.obj Q).obj :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (F.functor.obj Q).property).1
  obtain ⟨x, hx⟩ := exists_span_singleton_eq_top A (F.functor.obj Q).obj g hg hgen
  let t : A →ₗ[A] (F.functor.obj Q).obj := LinearMap.toSpanSingleton A (F.functor.obj Q).obj x
  have hker : LinearMap.ker t = I := by
    rw [← Submodule.annihilator_span_singleton, hx, Submodule.annihilator_top,
      annihilator_functor_obj F Q]
    exact Ideal.annihilator_quotient
  have ht : Function.Surjective t := by
    rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton, hx]
  exact ⟨P.isoMk ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (t.quotKerEquivOfSurjective ht)).toModuleIso⟩

end Cyclic

/-! ### The quotients by the powers of the maximal ideal -/

section PowerQuotient

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- The quotients `A / 𝔪^(n+1)` of a Noetherian local ring have finite length. -/
private lemma isFiniteLength_quotient_maximalIdeal_pow (n : ℕ) :
    IsFiniteLength A (A ⧸ maximalIdeal A ^ (n + 1)) := by
  have : Nontrivial (A ⧸ maximalIdeal A ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      (Ideal.pow_le_self n.succ_ne_zero))
  have : IsLocalRing (A ⧸ maximalIdeal A ^ (n + 1)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsArtinianRing (A ⧸ maximalIdeal A ^ (n + 1)) := by
    refine (isArtinianRing_iff_isNilpotent_maximalIdeal _).mpr ⟨n + 1, ?_⟩
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1)))
        Ideal.Quotient.mk_surjective,
      ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨isNoetherian_quotient _,
    isArtinian_of_surjective_algebraMap
      (Ideal.Quotient.mk_surjective (I := maximalIdeal A ^ (n + 1)))⟩

/-- The module `A / 𝔪^(n+1)` of finite length. -/
private abbrev powerQuotient (n : ℕ) : FiniteLengthModules.{u, u} A :=
  ⟨ModuleCat.of A (A ⧸ maximalIdeal A ^ (n + 1)), isFiniteLength_quotient_maximalIdeal_pow A n⟩

/-- The projection `A / 𝔪^(n+1) → A / 𝔪^(m+1)` for `m ≤ n`. -/
private def powerQuotientMap {m n : ℕ} (h : m ≤ n) : powerQuotient A n ⟶ powerQuotient A m :=
  ObjectProperty.homMk (ModuleCat.ofHom
    (Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))).toLinearMap)

/-- The projections `A / 𝔪^(n+1) → A / 𝔪^(m+1)` are surjective. -/
private lemma powerQuotientMap_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (powerQuotientMap A h).hom.hom :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))

/-- The projections `A / 𝔪^(n+1) → A / 𝔪^(m+1)` compose. -/
private lemma powerQuotientMap_comp {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    powerQuotientMap A hnk ≫ powerQuotientMap A hmn = powerQuotientMap A (hmn.trans hnk) := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext
  rfl

/-- The projection `A / 𝔪^(n+1) → A / 𝔪^(n+1)` is the identity. -/
private lemma powerQuotientMap_refl (n : ℕ) :
    powerQuotientMap A (le_refl n) = 𝟙 (powerQuotient A n) := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext
  rfl

variable {A} in
/-- If `r` times the projection `A / 𝔪^(n+1) → A / 𝔪^(m+1)` is surjective, then `r` is a unit. -/
private lemma isUnit_of_surjective_smul_powerQuotientMap {m n : ℕ} (h : m ≤ n) (r : A)
    (hr : Function.Surjective (r • powerQuotientMap A h).hom.hom) : IsUnit r := by
  by_contra hunit
  obtain ⟨z, hz⟩ := hr (1 : A ⧸ maximalIdeal A ^ (m + 1))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hz' : Ideal.Quotient.mk (maximalIdeal A ^ (m + 1)) (r * a) = 1 := hz
  have hsub : r * a - 1 ∈ maximalIdeal A :=
    Ideal.pow_le_self m.succ_ne_zero ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hz')
  have hra : r * a ∈ maximalIdeal A :=
    (maximalIdeal A).mul_mem_right a ((mem_maximalIdeal r).mpr hunit)
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr
    (by simpa using sub_mem hra hsub))

/-! ### Compatible isomorphisms -/

variable (F : FiniteLengthModules.{u, u} A ≌ FiniteLengthModules.{u, u} A)

/-- The image under `F` of the projection `A / 𝔪^(n+2) → A / 𝔪^(n+1)` is surjective. -/
private lemma functor_map_powerQuotientMap_surjective (n : ℕ) :
    Function.Surjective (F.functor.map (powerQuotientMap A n.le_succ)).hom.hom := by
  let P : ObjectProperty (ModuleCat.{u} A) := fun M ↦ IsFiniteLength A M
  have : Epi (powerQuotientMap A n.le_succ) := P.ι.epi_of_epi_map
    ((ModuleCat.epi_iff_surjective _).mpr (powerQuotientMap_surjective A n.le_succ))
  have : P.ι.PreservesEpimorphisms := P.preservesEpimorphisms_ι_of_isNormalMonoCategory
  exact (ModuleCat.epi_iff_surjective _).mp
    (inferInstanceAs (Epi (P.ι.map (F.functor.map (powerQuotientMap A n.le_succ)))))

/-- For isomorphisms `α : A / 𝔪^(n+1) ≅ F(A / 𝔪^(n+1))` and `β : A / 𝔪^(n+2) ≅ F(A / 𝔪^(n+2))`, the
map `A / 𝔪^(n+2) → A / 𝔪^(n+1)` induced by `F` of the projection is a unit times the projection. -/
private lemma exists_unit_smul_powerQuotientMap (n : ℕ)
    (α : powerQuotient A n ≅ F.functor.obj (powerQuotient A n))
    (β : powerQuotient A (n + 1) ≅ F.functor.obj (powerQuotient A (n + 1))) :
    ∃ v : Aˣ, β.hom ≫ F.functor.map (powerQuotientMap A n.le_succ) ≫ α.inv =
      (v : A) • powerQuotientMap A n.le_succ := by
  let P : ObjectProperty (ModuleCat.{u} A) := fun M ↦ IsFiniteLength A M
  let t := β.hom ≫ F.functor.map (powerQuotientMap A n.le_succ) ≫ α.inv
  obtain ⟨r, hr⟩ := exists_eq_smul_factorₐ A
    (Ideal.pow_le_pow_right (Nat.add_le_add_right n.le_succ 1)) t.hom.hom
  have ht : t = r • powerQuotientMap A n.le_succ := P.hom_ext (ModuleCat.hom_ext hr)
  have hβ : Function.Surjective β.hom.hom.hom :=
    (ModuleCat.epi_iff_surjective β.hom.hom).mp inferInstance
  have hα : Function.Surjective α.inv.hom.hom :=
    (ModuleCat.epi_iff_surjective α.inv.hom).mp inferInstance
  have hsurj : Function.Surjective t.hom.hom :=
    hα.comp ((functor_map_powerQuotientMap_surjective A F n).comp hβ)
  have hunit : IsUnit r :=
    isUnit_of_surjective_smul_powerQuotientMap n.le_succ r (ht ▸ hsurj)
  exact ⟨hunit.unit, ht⟩

variable [F.functor.Linear A]

/-- `A / 𝔪^(n+1) ≅ F(A / 𝔪^(n+1))`. -/
private lemma nonempty_powerQuotient_iso (n : ℕ) :
    Nonempty (powerQuotient A n ≅ F.functor.obj (powerQuotient A n)) :=
  nonempty_iso_functor_obj_quotient A F (Ideal.pow_le_self n.succ_ne_zero)
    (isFiniteLength_quotient_maximalIdeal_pow A n)

/-- An isomorphism `A / 𝔪^(n+1) ≅ F(A / 𝔪^(n+1))` lifts to an isomorphism
`A / 𝔪^(n+2) ≅ F(A / 𝔪^(n+2))`. -/
private lemma exists_powerQuotient_iso_succ (n : ℕ)
    (α : powerQuotient A n ≅ F.functor.obj (powerQuotient A n)) :
    ∃ β : powerQuotient A (n + 1) ≅ F.functor.obj (powerQuotient A (n + 1)),
      β.hom ≫ F.functor.map (powerQuotientMap A n.le_succ) =
        powerQuotientMap A n.le_succ ≫ α.hom := by
  obtain ⟨β⟩ := nonempty_powerQuotient_iso A F (n + 1)
  obtain ⟨v, hv⟩ := exists_unit_smul_powerQuotientMap A F n α β
  let s : powerQuotient A (n + 1) ≅ powerQuotient A (n + 1) :=
    { hom := ((v⁻¹ : Aˣ) : A) • 𝟙 _
      inv := (v : A) • 𝟙 _
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  refine ⟨s ≪≫ β, (cancel_mono α.inv).mp ?_⟩
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id, hv]
  simp [s, smul_smul]

/-- Compatible isomorphisms `A / 𝔪^(n+1) ≅ F(A / 𝔪^(n+1))`. -/
private noncomputable def powerQuotientIso (n : ℕ) :
    powerQuotient A n ≅ F.functor.obj (powerQuotient A n) :=
  Nat.rec (Classical.choice (nonempty_powerQuotient_iso A F 0))
    (fun n α ↦ Classical.choose (exists_powerQuotient_iso_succ A F n α)) n

/-- The isomorphisms `powerQuotientIso` are compatible with the projections. -/
private lemma powerQuotientIso_hom_comp_map {m n : ℕ} (h : m ≤ n) :
    (powerQuotientIso A F n).hom ≫ F.functor.map (powerQuotientMap A h) =
      powerQuotientMap A h ≫ (powerQuotientIso A F m).hom := by
  induction n, h using Nat.le_induction with
  | base => simp [powerQuotientMap_refl]
  | succ n h ih =>
      have hsucc : (powerQuotientIso A F (n + 1)).hom ≫
          F.functor.map (powerQuotientMap A n.le_succ) =
            powerQuotientMap A n.le_succ ≫ (powerQuotientIso A F n).hom :=
        Classical.choose_spec (exists_powerQuotient_iso_succ A F n (powerQuotientIso A F n))
      rw [← powerQuotientMap_comp A h n.le_succ, F.functor.map_comp, reassoc_of% hsucc, ih,
        Category.assoc]

/-! ### The comparison of a module with its image -/

variable {A}

/-- A module of finite length killed by `𝔪^(n+1)` is `Hom(A / 𝔪^(n+1), X)`. -/
private noncomputable def powerHomEquiv (n : ℕ) (X : FiniteLengthModules.{u, u} A)
    (hX : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj) :
    X.obj ≃ₗ[A] (powerQuotient A n ⟶ X) := by
  let ev : (powerQuotient A n ⟶ X) →ₗ[A] X.obj :=
    { toFun := fun f ↦ f.hom.hom (1 : A ⧸ maximalIdeal A ^ (n + 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine (LinearEquiv.ofBijective ev ⟨fun f g hfg ↦ ?_, fun x ↦ ?_⟩).symm
  · apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    exact LinearMap.ext_ring hfg
  · let t : A →ₗ[A] X.obj := LinearMap.toSpanSingleton A X.obj x
    have ht : maximalIdeal A ^ (n + 1) ≤ LinearMap.ker t :=
      fun r hr ↦ Module.mem_annihilator.mp (hX hr) x
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom (Submodule.liftQ _ t ht)), one_smul A x⟩

/-- The inverse of `powerHomEquiv` is the evaluation at `1`. -/
private lemma powerHomEquiv_symm_apply (n : ℕ) (X : FiniteLengthModules.{u, u} A)
    (hX : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj) (f : powerQuotient A n ⟶ X) :
    (powerHomEquiv n X hX).symm f = f.hom.hom (1 : A ⧸ maximalIdeal A ^ (n + 1)) :=
  rfl

/-- `powerHomEquiv` is compatible with the projections `A / 𝔪^(n+1) → A / 𝔪^(m+1)`. -/
private lemma powerQuotientMap_comp_powerHomEquiv {m n : ℕ} (h : m ≤ n)
    (X : FiniteLengthModules.{u, u} A)
    (hm : maximalIdeal A ^ (m + 1) ≤ Module.annihilator A X.obj)
    (hn : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj) (x : X.obj) :
    powerQuotientMap A h ≫ powerHomEquiv m X hm x = powerHomEquiv n X hn x := by
  apply (powerHomEquiv n X hn).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change (powerHomEquiv m X hm x).hom.hom (1 : A ⧸ maximalIdeal A ^ (m + 1)) = x
  rw [← powerHomEquiv_symm_apply m X hm, LinearEquiv.symm_apply_apply]

/-- `powerHomEquiv` is natural in the module. -/
private lemma powerHomEquiv_naturality (n : ℕ) {X Y : FiniteLengthModules.{u, u} A}
    (hX : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj)
    (hY : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A Y.obj) (f : X ⟶ Y) (x : X.obj) :
    powerHomEquiv n Y hY (f.hom.hom x) = powerHomEquiv n X hX x ≫ f := by
  apply (powerHomEquiv n Y hY).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg f.hom.hom ((powerHomEquiv n X hX).symm_apply_apply x).symm

/-- The linear equivalence `X ≃ F(X)` for `X` killed by `𝔪^(n+1)`: it is
`Hom(A / 𝔪^(n+1), X) ≃ Hom(F(A / 𝔪^(n+1)), F(X)) ≃ Hom(A / 𝔪^(n+1), F(X))`. -/
private noncomputable def powerComparison (n : ℕ) (X : FiniteLengthModules.{u, u} A)
    (hX : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj) :
    X.obj ≃ₗ[A] (F.functor.obj X).obj :=
  have : F.functor.Additive := additive_functor A F
  (powerHomEquiv n X hX).trans <|
    (LinearEquiv.ofBijective (F.functor.mapLinearMap A)
      ⟨F.functor.map_injective, F.functor.map_surjective⟩).trans <|
    (Linear.homCongr A (powerQuotientIso A F n).symm (Iso.refl (F.functor.obj X))).trans
      (powerHomEquiv n (F.functor.obj X)
        (hX.trans (annihilator_functor_obj F X).ge)).symm

/-- The value of `powerComparison`. -/
private lemma powerComparison_apply (n : ℕ) (X : FiniteLengthModules.{u, u} A)
    (hX : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj) (x : X.obj) :
    powerComparison F n X hX x =
      ((powerQuotientIso A F n).hom ≫ F.functor.map (powerHomEquiv n X hX x)).hom.hom
        (1 : A ⧸ maximalIdeal A ^ (n + 1)) :=
  rfl

/-- `powerComparison` does not depend on the power of `𝔪`. -/
private lemma powerComparison_eq_of_le {m n : ℕ} (h : m ≤ n) (X : FiniteLengthModules.{u, u} A)
    (hm : maximalIdeal A ^ (m + 1) ≤ Module.annihilator A X.obj)
    (hn : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj) :
    powerComparison F m X hm = powerComparison F n X hn := by
  apply LinearEquiv.ext
  intro x
  rw [powerComparison_apply, powerComparison_apply,
    ← powerQuotientMap_comp_powerHomEquiv h X hm hn x, F.functor.map_comp, ← Category.assoc,
    powerQuotientIso_hom_comp_map A F h]
  simp [Category.assoc, powerQuotientMap]

/-- `powerComparison` is natural in the module. -/
private lemma powerComparison_naturality (n : ℕ) {X Y : FiniteLengthModules.{u, u} A}
    (hX : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj)
    (hY : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A Y.obj) (f : X ⟶ Y) (x : X.obj) :
    powerComparison F n Y hY (f.hom.hom x) =
      (F.functor.map f).hom.hom (powerComparison F n X hX x) := by
  rw [powerComparison_apply, powerComparison_apply, powerHomEquiv_naturality n hX hY f x,
    F.functor.map_comp, ← Category.assoc]
  exact LinearMap.comp_apply _ _ _

/-- The isomorphism `X ≅ F(X)`. -/
private noncomputable def comparisonIso (X : FiniteLengthModules.{u, u} A) : X ≅ F.functor.obj X :=
  ObjectProperty.isoMk
    ((fun M : ModuleCat.{u} A ↦ IsFiniteLength A M) : ObjectProperty (ModuleCat.{u} A))
    (powerComparison F _ X (exists_maximalIdeal_pow_succ_le_annihilator X).choose_spec).toModuleIso

/-- The isomorphism `X ≅ F(X)` is natural. -/
private lemma comparisonIso_naturality {X Y : FiniteLengthModules.{u, u} A} (f : X ⟶ Y) :
    f ≫ (comparisonIso F Y).hom = (comparisonIso F X).hom ≫ F.functor.map f := by
  have hX := (exists_maximalIdeal_pow_succ_le_annihilator X).choose_spec
  have hY := (exists_maximalIdeal_pow_succ_le_annihilator Y).choose_spec
  let n := max (exists_maximalIdeal_pow_succ_le_annihilator X).choose
    (exists_maximalIdeal_pow_succ_le_annihilator Y).choose
  have hXn : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A X.obj :=
    (Ideal.pow_le_pow_right (Nat.add_le_add_right (le_max_left _ _) 1)).trans hX
  have hYn : maximalIdeal A ^ (n + 1) ≤ Module.annihilator A Y.obj :=
    (Ideal.pow_le_pow_right (Nat.add_le_add_right (le_max_right _ _) 1)).trans hY
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext x
  change powerComparison F _ Y hY (f.hom.hom x) =
    (F.functor.map f).hom.hom (powerComparison F _ X hX x)
  rw [powerComparison_eq_of_le F (le_max_left _ _) X hX hXn,
    powerComparison_eq_of_le F (le_max_right _ _) Y hY hYn]
  exact powerComparison_naturality F n hXn hYn f x

end PowerQuotient

/-- **[Stacks, Tag 0A7P].**  Every linear self-equivalence of the category of modules of finite
length over a Noetherian local ring is isomorphic to the identity functor. -/
@[stacks 0A7P]
theorem nonempty_iso_id_of_linear (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (F : FiniteLengthModules.{u, u} A ≌ FiniteLengthModules.{u, u} A) [F.functor.Linear A] :
    Nonempty (F.functor ≅ 𝟭 (FiniteLengthModules.{u, u} A)) :=
  ⟨(NatIso.ofComponents (comparisonIso F) (comparisonIso_naturality F)).symm⟩

end FiniteLengthModules

end Dualizing
