/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/QuasiFiniteUniversallyBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFromBasis
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FiniteFactorization
public import Preliminaries.Categories.PullbackCancelMono

/-!
# Quasi-finite morphisms have universally bounded fibres

## Main results

* `AlgebraicGeometry.hasUniversallyBoundedFibers_of_locallyQuasiFinite`: a locally quasi-finite
  morphism of finite type with quasi-compact source has universally bounded fibres.
* `AlgebraicGeometry.exists_finrank_fibre_bound_of_affine_pair`: the bound for the restriction to an
  affine open.
* `AlgebraicGeometry.boundsFiberDegrees_of_openCover_of_finrank_le`: the bound from a finite open
  cover of the source.
* `AlgebraicGeometry.finrank_le_of_isPullback_of_isFinite`: the bound for a finite morphism of
  affine schemes.
* `AlgebraicGeometry.finrank_le_of_surjective_appTop`,
  `AlgebraicGeometry.isAffine_and_finrank_le_of_isOpenImmersion`,
  `AlgebraicGeometry.finrank_le_sum_of_openCover`: the dimension of the ring of global sections of a
  scheme over a field, for a surjection of the rings, an open subscheme and an open cover.

## References

* [Stacks Project, Tag 03JA](https://stacks.math.columbia.edu/tag/03JA)
* [Stacks Project, Tag 03GU](https://stacks.math.columbia.edu/tag/03GU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace AlgebraicGeometry

/-- For a morphism `Z' ⟶ Z` over a field `K`, the structure map of the `K`-algebra `Γ(Z', ⊤)` is
that of `Γ(Z, ⊤)` followed by pullback of sections. -/
theorem appTop_algebraMap_comp {K : Type u} [Field K] {Z Z' : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) (ι : Z' ⟶ Z) :
    letI : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    letI : Algebra K ↑Γ(Z', ⊤) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (ι ≫ p).appTop).hom.toAlgebra
    ∀ a : K, ι.appTop.hom (algebraMap K ↑Γ(Z, ⊤) a) = algebraMap K ↑Γ(Z', ⊤) a := by
  intro a
  change (((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop) ≫ ι.appTop).hom _ =
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (ι ≫ p).appTop).hom _
  rw [Scheme.Hom.comp_appTop, Category.assoc]

/-- Pullback of global sections along a morphism over a field `K`, as a `K`-linear map. -/
private noncomputable def appTopLinearMap {K : Type u} [Field K] {Z Z' : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) (ι : Z' ⟶ Z) :
    letI : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    letI : Algebra K ↑Γ(Z', ⊤) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (ι ≫ p).appTop).hom.toAlgebra
    ↑Γ(Z, ⊤) →ₗ[K] ↑Γ(Z', ⊤) := by
  let : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  let : Algebra K ↑Γ(Z', ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ (ι ≫ p).appTop).hom.toAlgebra
  exact (AlgHom.mk (ι.appTop.hom : _ →+* _) (appTop_algebraMap_comp p ι)).toLinearMap

/-- If a morphism `Z' ⟶ Z` over a field `K` is surjective on global sections and `Γ(Z, ⊤)` has
dimension at most `n`, so has `Γ(Z', ⊤)`. -/
theorem finrank_le_of_surjective_appTop {K : Type u} [Field K] {Z Z' : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) (ι : Z' ⟶ Z) (hι : Function.Surjective ι.appTop.hom) (n : ℕ)
    (h : letI : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
      Module.Finite K ↑Γ(Z, ⊤) ∧ Module.finrank K ↑Γ(Z, ⊤) ≤ n) :
    letI : Algebra K ↑Γ(Z', ⊤) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (ι ≫ p).appTop).hom.toAlgebra
    Module.Finite K ↑Γ(Z', ⊤) ∧ Module.finrank K ↑Γ(Z', ⊤) ≤ n := by
  let : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  let : Algebra K ↑Γ(Z', ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ (ι ≫ p).appTop).hom.toAlgebra
  obtain ⟨hfin, hle⟩ := h
  let L := appTopLinearMap p ι
  have hLsurj : Function.Surjective L := hι
  refine ⟨Module.Finite.of_surjective L hLsurj, ?_⟩
  calc Module.finrank K ↑Γ(Z', ⊤) ≤ Module.finrank K ↑Γ(Z, ⊤) := by
        have hr := LinearMap.finrank_range_le L
        rwa [LinearMap.range_eq_top.mpr hLsurj, finrank_top] at hr
    _ ≤ n := hle

/-- An open subscheme of an affine scheme over a field `K` whose ring has dimension at most `n` is
affine, and its ring has dimension at most `n`. -/
theorem isAffine_and_finrank_le_of_isOpenImmersion {K : Type u} [Field K] {Z Z' : Scheme.{u}}
    [IsAffine Z] (p : Z ⟶ Spec (.of K)) (ι : Z' ⟶ Z) [IsOpenImmersion ι] (n : ℕ)
    (h : letI : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
      Module.Finite K ↑Γ(Z, ⊤) ∧ Module.finrank K ↑Γ(Z, ⊤) ≤ n) :
    IsAffine Z' ∧
      letI : Algebra K ↑Γ(Z', ⊤) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (ι ≫ p).appTop).hom.toAlgebra
      Module.Finite K ↑Γ(Z', ⊤) ∧ Module.finrank K ↑Γ(Z', ⊤) ≤ n := by
  let : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  have hfin : Module.Finite K ↑Γ(Z, ⊤) := h.1
  have : IsArtinianRing ↑Γ(Z, ⊤) := IsArtinianRing.of_finite K ↑Γ(Z, ⊤)
  have : IsLocallyArtinian Z := IsLocallyArtinian.of_isImmersion Z.isoSpec.hom
  have : IsClosedImmersion ι := IsClosedImmersion.of_isPreimmersion ι (isClosed_discrete _)
  exact ⟨isAffine_of_isAffineHom ι, finrank_le_of_surjective_appTop p ι
    (Scheme.Hom.app_surjective ι ⊤ (isAffineOpen_top Z)) n h⟩

/-- The dimension of the ring of global sections of a scheme over a field is at most the sum of
bounds for the members of a finite open cover. -/
theorem finrank_le_sum_of_openCover {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) (𝒰 : Z.OpenCover) [Fintype 𝒰.I₀] (n : 𝒰.I₀ → ℕ)
    (h : ∀ i, letI : Algebra K ↑Γ(𝒰.X i, ⊤) :=
        ((Scheme.ΓSpecIso (.of K)).inv ≫ (𝒰.f i ≫ p).appTop).hom.toAlgebra
      Module.Finite K ↑Γ(𝒰.X i, ⊤) ∧ Module.finrank K ↑Γ(𝒰.X i, ⊤) ≤ n i) :
    letI : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    Module.Finite K ↑Γ(Z, ⊤) ∧ Module.finrank K ↑Γ(Z, ⊤) ≤ ∑ i, n i := by
  let : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  let : ∀ i, Algebra K ↑Γ(𝒰.X i, ⊤) := fun i =>
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (𝒰.f i ≫ p).appTop).hom.toAlgebra
  have : ∀ i, Module.Finite K ↑Γ(𝒰.X i, ⊤) := fun i => (h i).1
  let L : ↑Γ(Z, ⊤) →ₗ[K] (∀ i, ↑Γ(𝒰.X i, ⊤)) :=
    LinearMap.pi fun i => appTopLinearMap p (𝒰.f i)
  have hL : Function.Injective L := fun x y hxy => 𝒰.ext_elem x y fun i => congrFun hxy i
  refine ⟨Module.Finite.of_injective L hL, ?_⟩
  calc Module.finrank K ↑Γ(Z, ⊤) ≤ Module.finrank K (∀ i, ↑Γ(𝒰.X i, ⊤)) :=
        LinearMap.finrank_le_finrank_of_injective hL
    _ = ∑ i, Module.finrank K ↑Γ(𝒰.X i, ⊤) := by
      simpa using (Module.finrank_pi_fintype (R := K) (M := fun i : 𝒰.I₀ => ↑Γ(𝒰.X i, ⊤)))
    _ ≤ ∑ i, n i := Finset.sum_le_sum fun i _ => (h i).2

/-- The ring of global sections of the empty scheme has dimension zero. -/
theorem finrank_eq_zero_of_isEmpty {K : Type u} [Field K] {Z : Scheme.{u}} [IsEmpty Z]
    (p : Z ⟶ Spec (.of K)) :
    letI : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    Module.Finite K ↑Γ(Z, ⊤) ∧ Module.finrank K ↑Γ(Z, ⊤) = 0 := by
  let : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  have : Subsingleton ↑Γ(Z, ⊤) :=
    PrimeSpectrum.isEmpty_iff_subsingleton.mp
      ⟨fun q ↦ (isEmptyElim (Z.isoSpec.inv q : Z) : False)⟩
  exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- If `B` is generated by `n` elements as a module over `A`, a base change `D` of `B` along `A → C`
is generated by `n` elements over `C`. -/
private theorem exists_span_range_eq_top_of_isPushout {A B C D : Type*} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A B D] [IsScalarTower A C D] [Algebra.IsPushout A C B D] {n : ℕ} (s : Fin n → B)
    (hs : Submodule.span A (Set.range s) = ⊤) :
    ∃ t : Fin n → D, Submodule.span C (Set.range t) = ⊤ := by
  let e : C ⊗[A] B ≃ₗ[C] D := (Algebra.IsPushout.equiv A C B D).toLinearEquiv
  have h : Submodule.span C (TensorProduct.mk A C B 1 '' Set.range s) = ⊤ := by
    rw [← Submodule.baseChange_span, hs, Submodule.baseChange_top]
  have h' := congrArg (Submodule.map e.toLinearMap) h
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective,
    ← Set.range_comp, ← Set.range_comp] at h'
  exact ⟨_, h'⟩

/-- Let `T ⟶ V` be a finite morphism of affine schemes such that `Γ(T, ⊤)` is generated by `n`
elements over `Γ(V, ⊤)`. The base change to the spectrum of a field `K` has a ring of global
sections of dimension at most `n` over `K`. -/
theorem finrank_le_of_isPullback_of_isFinite {T V P : Scheme.{u}} {K : Type u} [Field K]
    (π : T ⟶ V) [IsFinite π] [IsAffine V] {c : Spec (.of K) ⟶ V}
    {fst : P ⟶ T} {snd : P ⟶ Spec (.of K)} (sq : IsPullback fst snd π c)
    {n : ℕ} (s : Fin n → ↑Γ(T, ⊤))
    (hs : letI := π.appTop.hom.toAlgebra
      Submodule.span ↑Γ(V, ⊤) (Set.range s) = ⊤) :
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ snd.appTop).hom.toAlgebra
    Module.Finite K ↑Γ(P, ⊤) ∧ Module.finrank K ↑Γ(P, ⊤) ≤ n := by
  have : IsAffine T := isAffine_of_isAffineHom π
  have : IsAffine P := IsAffine.of_isPullback sq
  have hpush := (isPushout_appTop_of_isPullback sq).flip
  algebraize [π.appTop.hom, c.appTop.hom, fst.appTop.hom, snd.appTop.hom,
    snd.appTop.hom.comp c.appTop.hom]
  have htower : IsScalarTower ↑Γ(V, ⊤) ↑Γ(T, ⊤) ↑Γ(P, ⊤) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hpush.1.1)
  have hpush' : Algebra.IsPushout ↑Γ(V, ⊤) ↑Γ(Spec (.of K), ⊤) ↑Γ(T, ⊤) ↑Γ(P, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp hpush
  obtain ⟨t, ht⟩ := exists_span_range_eq_top_of_isPushout
    (C := Γ(Spec (.of K), ⊤)) (D := Γ(P, ⊤)) s hs
  let algK : Algebra K ↑Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).inv.hom.toAlgebra
  let algKP : Algebra K ↑Γ(P, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ snd.appTop).hom.toAlgebra
  have htowerK : IsScalarTower K ↑Γ(Spec (.of K), ⊤) ↑Γ(P, ⊤) := .of_algebraMap_eq' rfl
  have hsurjK : Function.Surjective (algebraMap K ↑Γ(Spec (.of K), ⊤)) :=
    ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of K)).inv).1 inferInstance).2
  have hspanK : Submodule.span K (Set.range t) = ⊤ :=
    (Submodule.restrictScalars_span K ↑Γ(Spec (.of K), ⊤) hsurjK _).symm.trans
      (congrArg (Submodule.restrictScalars K) ht)
  refine ⟨Module.finite_def.mpr
    (Submodule.fg_iff_exists_fin_generating_family.mpr ⟨n, _, hspanK⟩), ?_⟩
  simpa using finrank_le_of_span_eq_top hspanK

/-- If `f` maps `U` into `V` and the image of `q : Spec K ⟶ Y` does not lie in `V`, every scheme
over `U` and `Spec K` with the same morphism to `Y` is empty. -/
private theorem isEmpty_of_commSq_of_not_range_subset {X Y W : Scheme.{u}} {K : Type u} [Field K]
    (f : X ⟶ Y) {U : X.Opens} {V : Y.Opens} (hUV : U ≤ f ⁻¹ᵁ V) {q : Spec (.of K) ⟶ Y}
    {w₁ : W ⟶ U.toScheme} {w₂ : W ⟶ Spec (.of K)} (sq : CommSq w₁ w₂ (U.ι ≫ f) q)
    (hran : ¬ Set.range q.base ⊆ Set.range V.ι.base) : IsEmpty W := by
  refine ⟨fun x => hran ?_⟩
  rintro _ ⟨t, rfl⟩
  have hzx : q.base t = (w₂ ≫ q).base x := by
    rw [Scheme.Hom.comp_base]
    exact congrArg q.base (Subsingleton.elim _ _)
  have hmem : (U.ι (w₁ x) : X) ∈ (U : Set X) := by
    rw [← Scheme.Opens.range_ι U]
    exact Set.mem_range_self _
  rw [Scheme.Opens.range_ι, hzx, ← sq.w]
  simpa using hUV hmem

/-- Let `v ∘ π ∘ j` be the composite of an open immersion, a finite morphism of affine schemes with
`n` generators, and a monomorphism. Its base change to the spectrum of a field `K` along a morphism
that factors through `v` is affine, with a ring of dimension at most `n` over `K`. -/
private theorem isAffine_and_finrank_le_of_factorization {U T V Y : Scheme.{u}} [IsAffine V]
    (π : T ⟶ V) [IsFinite π] (j : U ⟶ T) [IsOpenImmersion j] (v : V ⟶ Y) [Mono v]
    {n : ℕ} (s : Fin n → ↑Γ(T, ⊤))
    (hs : letI := π.appTop.hom.toAlgebra
      Submodule.span ↑Γ(V, ⊤) (Set.range s) = ⊤)
    {K : Type u} [Field K] (q' : Spec (.of K) ⟶ V) {W : Scheme.{u}} {w₁ : W ⟶ U}
    {w₂ : W ⟶ Spec (.of K)} (sq : IsPullback w₁ w₂ (j ≫ π ≫ v) (q' ≫ v)) :
    IsAffine W ∧
      letI : Algebra K ↑Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ w₂.appTop).hom.toAlgebra
      Module.Finite K ↑Γ(W, ⊤) ∧ Module.finrank K ↑Γ(W, ⊤) ≤ n := by
  have : IsAffine T := isAffine_of_isAffineHom π
  have sqD : IsPullback (pullback.fst π q') (pullback.snd π q') π q' :=
    IsPullback.of_hasPullback π q'
  have sqD' := CategoryTheory.isPullback_comp_mono sqD v
  have : IsAffine (pullback π q') := IsAffine.of_isPullback sqD
  have hDbound := finrank_le_of_isPullback_of_isFinite π sqD s hs
  have sqE : IsPullback (pullback.fst j (pullback.fst π q'))
      (pullback.snd j (pullback.fst π q')) j (pullback.fst π q') :=
    IsPullback.of_hasPullback _ _
  have hEopen : IsOpenImmersion (pullback.snd j (pullback.fst π q')) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sqE inferInstance
  have sqE' : IsPullback (pullback.fst j (pullback.fst π q'))
      (pullback.snd j (pullback.fst π q') ≫ pullback.snd π q') (j ≫ π ≫ v) (q' ≫ v) :=
    sqE.paste_vert sqD'
  obtain ⟨hEaff, hEbound⟩ := isAffine_and_finrank_le_of_isOpenImmersion
    (pullback.snd π q') (pullback.snd j (pullback.fst π q')) n hDbound
  set i := IsPullback.isoIsPullback U (Spec (.of K)) sqE' sq with hi
  have hileg : i.inv ≫ (pullback.snd j (pullback.fst π q') ≫ pullback.snd π q') = w₂ := by
    rw [← IsPullback.isoIsPullback_hom_snd U (Spec (.of K)) sqE' sq, ← hi,
      ← Category.assoc, i.inv_hom_id, Category.id_comp]
  have hisurj : Function.Surjective i.inv.appTop.hom :=
    ((ConcreteCategory.isIso_iff_bijective
      (Scheme.Hom.appTop i.inv)).1 (Functor.map_isIso Scheme.Γ i.inv.op)).2
  refine ⟨isAffine_of_isAffineHom i.inv, ?_⟩
  have hres := finrank_le_of_surjective_appTop
    (pullback.snd j (pullback.fst π q') ≫ pullback.snd π q') i.inv hisurj n hEbound
  rwa [hileg] at hres

/-- Let `f : X ⟶ Y` be locally of finite type and locally quasi-finite, and let `U` and `V` be
affine opens with `U ⊆ f⁻¹(V)`. The base changes of `U ⟶ Y` to spectra of fields are affine, and the
dimensions of their rings are bounded by one natural number. -/
theorem exists_finrank_fibre_bound_of_affine_pair {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V) :
    ∃ n : ℕ, ∀ (K : Type u) (_ : Field K) (q : Spec (.of K) ⟶ Y) (W : Scheme.{u})
      (w₁ : W ⟶ U.toScheme) (w₂ : W ⟶ Spec (.of K)), IsPullback w₁ w₂ (U.ι ≫ f) q →
      IsAffine W ∧
        letI : Algebra K ↑Γ(W, ⊤) :=
          ((Scheme.ΓSpecIso (.of K)).inv ≫ w₂.appTop).hom.toAlgebra
        Module.Finite K ↑Γ(W, ⊤) ∧ Module.finrank K ↑Γ(W, ⊤) ≤ n := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  obtain ⟨T, _, j, π, _, _, hfac⟩ :=
    exists_isOpenImmersion_isFinite_factorization (f.resLE V U hUV)
  let algVT : Algebra ↑Γ(V.toScheme, ⊤) ↑Γ(T, ⊤) := π.appTop.hom.toAlgebra
  have hmodfin : Module.Finite ↑Γ(V.toScheme, ⊤) ↑Γ(T, ⊤) := π.finite_appTop
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.finite_def.mp hmodfin)
  refine ⟨n, fun K _ q W w₁ w₂ sq => ?_⟩
  have hcomp : U.ι ≫ f = j ≫ π ≫ V.ι := by
    rw [← Category.assoc, hfac, Scheme.Hom.resLE_comp_ι]
  by_cases hran : Set.range q.base ⊆ Set.range V.ι.base
  · rw [hcomp, ← IsOpenImmersion.lift_fac V.ι q hran] at sq
    exact isAffine_and_finrank_le_of_factorization π j V.ι s hs _ sq
  · -- the base point misses `V`, so the base change has no points
    have : IsEmpty W := isEmpty_of_commSq_of_not_range_subset f hUV sq.toCommSq hran
    obtain ⟨hfin, hz⟩ := finrank_eq_zero_of_isEmpty w₂
    exact ⟨inferInstance, hfin, hz.le.trans n.zero_le⟩

/-- Every point of the source has an affine open neighbourhood that is mapped into an affine open of
the target. -/
private theorem exists_affine_pair {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    ∃ (U : X.Opens) (V : Y.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧ x ∈ U ∧ U ≤ f ⁻¹ᵁ V := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hfxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hfxV (f ⁻¹ᵁ V).isOpen
  exact ⟨U, V, hU, hV, hxU, hUV⟩

/-- A choice of affine opens as in `exists_affine_pair`. -/
private noncomputable def affinePair {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    {p : X.Opens × Y.Opens // IsAffineOpen p.1 ∧ IsAffineOpen p.2 ∧ x ∈ p.1 ∧ p.1 ≤ f ⁻¹ᵁ p.2} :=
  Classical.choice (show Nonempty _ from by
    obtain ⟨U, V, hU, hV, hxU, hUV⟩ := exists_affine_pair f x
    exact ⟨⟨(U, V), hU, hV, hxU, hUV⟩⟩)

/-- The open cover of the source by the affine opens of `affinePair`. -/
private noncomputable def affinePairCover {X Y : Scheme.{u}} (f : X ⟶ Y) : X.OpenCover :=
  Scheme.Cover.mkOfCovers (J := X) (obj := fun x => (affinePair f x).1.1.toScheme)
    (map := fun x => (affinePair f x).1.1.ι)
    (fun x => ⟨x, ⟨x, (affinePair f x).2.2.2.1⟩, rfl⟩)

/-- The members of the open cover of `X ×_Z Y` given by an open cover of `X`, followed by the
projection to `Y`, are the projections of the members' fibre products. -/
private theorem openCoverOfLeft_f_snd {X Y Z : Scheme.{u}} (𝒰 : X.OpenCover)
    (f : X ⟶ Z) (g : Y ⟶ Z) (i : 𝒰.I₀) :
    (Scheme.Pullback.openCoverOfLeft 𝒰 f g).f i ≫ pullback.snd f g =
      pullback.snd (𝒰.f i ≫ f) g := by
  change pullback.map (𝒰.f i ≫ f) g f g (𝒰.f i) (𝟙 _) (𝟙 _) (Category.comp_id _)
      (by rw [Category.comp_id, Category.id_comp]) ≫ pullback.snd f g = _
  rw [pullback.lift_snd, Category.comp_id]

/-- If the base changes of a member of an open cover of `X` to the spectrum of a field `K` are
affine with rings of dimension at most `n`, so is the member of the induced open cover of
`X ×_Y Spec K`. -/
private theorem isAffine_and_finrank_le_openCoverOfLeft {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : X.OpenCover) {K : Type u} [Field K] (q : Spec (.of K) ⟶ Y) (i : 𝒰.I₀) {n : ℕ}
    (h : IsPullback (pullback.fst (𝒰.f i ≫ f) q) (pullback.snd (𝒰.f i ≫ f) q) (𝒰.f i ≫ f) q →
      IsAffine (pullback (𝒰.f i ≫ f) q) ∧
        letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ (pullback.snd (𝒰.f i ≫ f) q).appTop).hom.toAlgebra
        Module.Finite K ↑Γ(pullback (𝒰.f i ≫ f) q, ⊤) ∧
          Module.finrank K ↑Γ(pullback (𝒰.f i ≫ f) q, ⊤) ≤ n) :
    IsAffine ((Scheme.Pullback.openCoverOfLeft 𝒰 f q).X i) ∧
      letI := ((Scheme.ΓSpecIso (.of K)).inv ≫
        ((Scheme.Pullback.openCoverOfLeft 𝒰 f q).f i ≫ pullback.snd f q).appTop).hom.toAlgebra
      Module.Finite K ↑Γ((Scheme.Pullback.openCoverOfLeft 𝒰 f q).X i, ⊤) ∧
        Module.finrank K ↑Γ((Scheme.Pullback.openCoverOfLeft 𝒰 f q).X i, ⊤) ≤ n := by
  rw [openCoverOfLeft_f_snd 𝒰 f q i]
  exact h (IsPullback.of_hasPullback _ _)

/-- Let `f` be locally quasi-finite and let the source have a finite open cover whose members `i`
have affine base changes to spectra of fields with rings of dimension at most `n i`. Then the
degrees of the fibres of `f` are bounded by the sum of the `n i`. -/
theorem boundsFiberDegrees_of_openCover_of_finrank_le {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f]
    (𝒰 : X.OpenCover) [Fintype 𝒰.I₀] (n : 𝒰.I₀ → ℕ)
    (h : ∀ (i : 𝒰.I₀) (K : Type u) (_ : Field K) (q : Spec (.of K) ⟶ Y) (W : Scheme.{u})
      (w₁ : W ⟶ 𝒰.X i) (w₂ : W ⟶ Spec (.of K)), IsPullback w₁ w₂ (𝒰.f i ≫ f) q →
      IsAffine W ∧
        letI : Algebra K ↑Γ(W, ⊤) :=
          ((Scheme.ΓSpecIso (.of K)).inv ≫ w₂.appTop).hom.toAlgebra
        Module.Finite K ↑Γ(W, ⊤) ∧ Module.finrank K ↑Γ(W, ⊤) ≤ n i) :
    BoundsFiberDegrees f (∑ i, n i : ℕ) := by
  classical
  intro y
  let : Fintype (Scheme.Pullback.openCoverOfLeft 𝒰 f (Y.fromSpecResidueField y)).I₀ :=
    inferInstanceAs (Fintype 𝒰.I₀)
  have hchart := fun i =>
    isAffine_and_finrank_le_openCoverOfLeft f 𝒰 (Y.fromSpecResidueField y) i (h i _ _ _ _ _ _)
  have hsections := finrank_le_sum_of_openCover (f.fiberToSpecResidueField y)
    (Scheme.Pullback.openCoverOfLeft 𝒰 f (Y.fromSpecResidueField y)) n fun i => (hchart i).2
  have : ∀ i, CompactSpace
      ((Scheme.Pullback.openCoverOfLeft 𝒰 f (Y.fromSpecResidueField y)).X i) := fun i => by
    have : IsAffine ((Scheme.Pullback.openCoverOfLeft 𝒰 f (Y.fromSpecResidueField y)).X i) :=
      (hchart i).1
    infer_instance
  have : CompactSpace (f.fiber y) :=
    Scheme.OpenCover.compactSpace (Scheme.Pullback.openCoverOfLeft 𝒰 f
      (Y.fromSpecResidueField y))
  have : LocallyQuasiFinite (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyQuasiFinite (pullback.snd f (Y.fromSpecResidueField y)))
  have : IsFinite (f.fiberToSpecResidueField y) :=
    IsFinite.of_locallyQuasiFinite (f.fiberToSpecResidueField y)
  let : Algebra ↑(Y.residueField y) ↑Γ(f.fiber y, ⊤) :=
    ((Scheme.ΓSpecIso (Y.residueField y)).inv ≫
      (f.fiberToSpecResidueField y).appTop).hom.toAlgebra
  have hfin : Module.Finite ↑(Y.residueField y) ↑Γ(f.fiber y, ⊤) := hsections.1
  exact ⟨_, by exact_mod_cast hsections.2,
    DCAG.Morphisms.isFiniteLocallyFreeOfRank_of_basis (f.fiberToSpecResidueField y)
      (Module.finrank ↑(Y.residueField y) ↑Γ(f.fiber y, ⊤))
      ⟨Module.finBasisOfFinrankEq ↑(Y.residueField y) ↑Γ(f.fiber y, ⊤) rfl⟩⟩

/-- **Stacks 03JA.** A locally quasi-finite morphism of finite type with quasi-compact source has
universally bounded fibres. -/
@[stacks 03JA]
theorem hasUniversallyBoundedFibers_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [CompactSpace X] :
    HasUniversallyBoundedFibers f := by
  classical
  have hbound : ∀ i : (affinePairCover f).finiteSubcover.I₀, ∃ m : ℕ,
      ∀ (K : Type u) (_ : Field K) (q : Spec (.of K) ⟶ Y) (W : Scheme.{u})
      (w₁ : W ⟶ (affinePairCover f).finiteSubcover.X i) (w₂ : W ⟶ Spec (.of K)),
      IsPullback w₁ w₂ ((affinePairCover f).finiteSubcover.f i ≫ f) q →
      IsAffine W ∧
        let : Algebra K ↑Γ(W, ⊤) :=
          ((Scheme.ΓSpecIso (.of K)).inv ≫ w₂.appTop).hom.toAlgebra
        Module.Finite K ↑Γ(W, ⊤) ∧ Module.finrank K ↑Γ(W, ⊤) ≤ m := fun i =>
    exists_finrank_fibre_bound_of_affine_pair f
      (affinePair f ((affinePairCover f).idx i.1)).2.1
      (affinePair f ((affinePairCover f).idx i.1)).2.2.1
      (affinePair f ((affinePairCover f).idx i.1)).2.2.2.2
  exact ⟨(∑ i, (hbound i).choose : ℕ), boundsFiberDegrees_of_openCover_of_finrank_le f
    (affinePairCover f).finiteSubcover (fun i => (hbound i).choose)
    fun i => (hbound i).choose_spec⟩

end AlgebraicGeometry

end
