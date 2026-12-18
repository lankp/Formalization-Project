/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.BoundedCoherent.TorIndependent
import FourierMukai.BaseChange.BoundedCoherent.Coherent
import FourierMukai.RelativelyPerfect.Locality
import FourierMukai.BaseChange.Properness.PerfectnessCoincide
import FourierMukai.Perfectness.Locality.Descent
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
import FourierMukai.BaseChange.BaseChangeIsomorphisms
import FourierMukai.Perfectness.ClosedPoints
import FourierMukai.BaseChange.Properness.Converse

/-!
# GL26 Proposition 6.15: reflecting relative perfectness of a bounded pseudo-coherent kernel

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Proposition 6.15** (`prop:reflecting_bounded_pseudocoherence_perfectness`): let
`f₁ : Y₁ ⟶ S` and `f₂ : Y₂ ⟶ S` be morphisms of algebraic spaces; for a morphism `t : T ⟶ S`,
consider the cube (`diag:fm_cube_pullback`) obtained by base change along `t`.

1. Let `K ∈ D_qc(Y₁ ×_S Y₂)`.  If `L(t')^*K` is relatively perfect over `Y₁ ×_S T` (resp.
   `Y₂ ×_S T`) where `t` is faithfully flat, then `K` is relatively perfect over `Y₁` (resp. `Y₂`).
2. Suppose `S` is Noetherian, `f₁` proper and `f₂` proper and flat (resp. `f₁` proper and flat and
   `f₂` proper), and let `K ∈ D^b_coh(Y₁ ×_S Y₂)`.  If `L(t')^*K` is relatively perfect over
   `Y₁ ×_S Spec k` (resp. `Y₂ ×_S Spec k`) for all morphisms `t : Spec k ⟶ S` from a field, then
   `K` is relatively perfect over `Y₁` (resp. `Y₂`).
3. Under the hypotheses of (2), if every closed point `p ∈ |S|` has a representative
   `t : Spec k ⟶ S` such that `L(t')^*K` is relatively perfect over `Y₁ ×_S Spec k` (resp.
   `Y₂ ×_S Spec k`), then `K` is relatively perfect over `Y₁` (resp. `Y₂`).

The cube, `t' = cubeMap f₁ f₂ t` and `L(t')^*K = baseChangeKernel f₁ f₂ t K` are those of
`FourierMukai/Statements/Notions.lean`; a morphism from a field is a `Representative`.

## What is proved

* **Part (1)**: `isRelPerfOver_of_faithfullyFlat_baseChangeKernel`
  (`isRelPerfOverFst_of_faithfullyFlat_baseChangeKernel`,
  `isRelPerfOverSnd_of_faithfullyFlat_baseChangeKernel`), for `t` flat and surjective, as stated,
  from tagged AxiomMath inputs only.
* **Part (3)**: `isRelPerfOverFst_of_closedFibres` (`f₂` flat), `isRelPerfOverSnd_of_closedFibres`
  (`f₁` flat), GL26's statement.
* **Part (2)**: the case of part (3) in which every point has a representative
  (`SpacesVerified.Section6.isRelPerfOverFst_of_fibres`, `isRelPerfOverSnd_of_fibres`).
* Parts (2), (3) are from GL26 Proposition 6.2
  (`prop:stacky_all_coincide`, `Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`,
  `FourierMukai/BaseChange/Properness/Converse.lean`; of which "`f`-quasi-perfect ⇒ `f`-perfect"
  is used), and from GL26 Proposition 3.12, used
  directly: `SpacesVerified.perf_of_tensorPointBounded` ((3) ⇒ (1)) and
  `SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed` (closed-point variant).
* The general form of (2), (3) for one proper flat morphism:
  `isRelativelyPerfect_of_closedFibres`, with `perf_pull_push_tensorObj`.
* Points: `exists_representative_over` (lifting a common extension along a morphism),
  `isNoetherianSpace_space` (`Spec k` is a Noetherian algebraic space), `dbqc_of_perf`.

## Proofs

*Part (1).*  GL26 Proposition 4.6 (`prop:relative_perfect_smooth_locality_descent`,
`RelPerfect.isRelativelyPerfect_of_pull_of_isPullback`) for the face of the cube over `Y_i`, which
is cartesian (`isPullback_cubeMap_fst`, `isPullback_cubeMap_snd`), the base change `t_i` of `t`
being flat and surjective: for `A ∈ D^b_qc(Y₁)`,
`L(t')^*(K ⊗^L L(p₁)^*A) ≅ L(t')^*K ⊗^L L(q₁)^*Lt₁^*A` is bounded, and `L(t')^*` reflects
boundedness on `D_qc` (GL26 Lemma 2.15).

*Parts (2), (3)*, over `Y₁`, following GL26.  For `P ∈ Perf(Y₁ ×_S Y₂)` put
`M = R(p₁)_*(K ⊗^L P) ∈ D^b_coh(Y₁)` (Stacks 08GK).  For a representative `y : Spec ℓ ⟶ Y₁`
that factors through `t₁ : Y₁ ×_S Spec k ⟶ Y₁` for a `t` as in the hypothesis,
`Lt₁^*M ≅ R(q₁)_*(L(t')^*K ⊗^L L(t')^*P)` (flat base change, `p₁` being flat) is perfect,
because `L(t')^*K` is `q₁`-perfect, hence `q₁`-quasi-perfect (GL26 Lemma 5.7); so `Ly^*M` is
perfect, hence bounded.  Every closed point of `|Y₁|` has such a representative (its image in
`|S|` is closed, `f₁` being proper; `exists_representative_over`), so `M` is perfect by
Proposition 3.12 (closed-point variant ⇒ (1)).  Hence `K` is `p₁`-quasi-perfect, and
`p₁`-perfect by Proposition 6.2.

Here `p₁ = pullback.fst f₁ f₂`, `p₂ = pullback.snd f₁ f₂`, and `q₁`, `q₂` are the projections of
`Y₁ ×_S Y₂ ×_S T` to `Y₁ ×_S T`, `Y₂ ×_S T` (GL26's names in `diag:fm_cube_pullback`).

## Inputs

Part (1): `AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`. Parts (2), (3): the inputs of GL26
Lemma 5.7 (`FourierMukai/BaseChange/Properness/PreservesPerfect.lean`),
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat` (Stacks 08IR),
`AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback` (08H6),
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback` (08H4),
`AlgebraicGeometry.Space.isNoetherian_of_isProper`,
`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`.
All are AxiomMath theorems.

## Non-vacuity

`FourierMukai/BaseChange/BoundedCoherent/NonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Dbcoh

open RelativeFM.Spaces RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Part (1): faithfully flat base change -/

section Cube

variable
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Proposition 6.15 (1)** (`prop:reflecting_bounded_pseudocoherence_perfectness1`), over
`Y₁`: for `t : T ⟶ S'` flat and surjective and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, if `L(t')^*K` is
relatively perfect over `Y₁ ×_{S'} T`, then `K` is relatively perfect over `Y₁`.  As stated in
GL26. -/
theorem isRelPerfOverFst_of_faithfullyFlat_baseChangeKernel (ht : IsFlatHom t) (hts : IsSurjective B
    S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hK : Dqc _ K)
    (h : IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)) :
    IsRelPerfOverFst f₁ f₂ K :=
  RelPerfect.isRelativelyPerfect_of_pull_of_isPullback (pullback.fst f₁
      f₂) (pullback.fst f₁ t)
    (isPullback_cubeMap_fst f₁ f₂ t)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ t).flip ht)
    (isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback f₁ t).flip hts) hK h

/-- **Proposition 6.15 (1)** (`prop:reflecting_bounded_pseudocoherence_perfectness1`), over
`Y₂`: for `t : T ⟶ S'` flat and surjective and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`, if `L(t')^*K` is
relatively perfect over `Y₂ ×_{S'} T`, then `K` is relatively perfect over `Y₂`. -/
theorem isRelPerfOverSnd_of_faithfullyFlat_baseChangeKernel (ht : IsFlatHom t) (hts : IsSurjective B
    S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hK : Dqc _ K)
    (h : IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)) :
    IsRelPerfOverSnd f₁ f₂ K :=
  RelPerfect.isRelativelyPerfect_of_pull_of_isPullback (pullback.snd f₁
      f₂) (pullback.fst f₂ t)
    (isPullback_cubeMap_snd f₁ f₂ t)
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₂ t).flip ht)
    (isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback f₂ t).flip hts) hK h

/-- **Proposition 6.15 (1)** (`prop:reflecting_bounded_pseudocoherence_perfectness1`).  For
morphisms `f₁`, `f₂` and the cube obtained by base change along `t : T ⟶ S'`, let `t` be
faithfully flat (flat and surjective) and `K ∈ D_qc(Y₁ ×_{S'} Y₂)`.  If `L(t')^*K` is relatively
perfect over `Y₁ ×_{S'} T` (resp. `Y₂ ×_{S'} T`), then `K` is relatively perfect over `Y₁`
(resp. `Y₂`).  As stated in GL26.

Source statement: "Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces. For a morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$. … (1) Let $K\in
D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$. If $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect
over $Y_1 \times_{S} T$ (resp.\ $Y_2 \times_{S} T$) where $t$ is faithfully flat, then $K$ is
relatively perfect over $Y_1$ (resp.\ $Y_2$)."  "Faithfully flat" is flat and surjective. -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(1)"]
theorem isRelPerfOver_of_faithfullyFlat_baseChangeKernel (ht : IsFlatHom t) (hts : IsSurjective B S
    hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hK : Dqc _ K) :
    (IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) →
        IsRelPerfOverFst f₁ f₂ K) ∧
      (IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K) →
        IsRelPerfOverSnd f₁ f₂ K) :=
  ⟨isRelPerfOverFst_of_faithfullyFlat_baseChangeKernel f₁ f₂ t ht hts
      hK,
    isRelPerfOverSnd_of_faithfullyFlat_baseChangeKernel f₁ f₂ t ht hts
        hK⟩

end Cube

/-! ### Parts (2) and (3): the fibrewise criterion -/

section Fibrewise

open RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness

/-! #### Points -/

/-- **A common extension, lifted** (Stacks 03BT, 03BU): let `f : Y ⟶ X` be a morphism of
algebraic spaces, `y₀` a representative of a point `q ∈ |Y|` and `x` a representative of
`f(q) ∈ |X|`.  Then `q` has a representative `y : Spec ℓ ⟶ Y` with a morphism
`g : Spec ℓ ⟶ Spec k` of the spectra such that `f ∘ y = x ∘ g`: a common extension `Spec ℓ` of
`x` and `f ∘ y₀`, composed with `y₀`. -/
theorem exists_representative_over {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (y₀ : Representative Y) (x : Representative X) (h : x.point = ptsMap f y₀.point) :
    ∃ (y : Representative Y) (g : y.space ⟶ x.space),
      y.point = y₀.point ∧ y.hom ≫ f = g ≫ x.hom := by
  obtain ⟨r, ⟨a, ha⟩, ⟨b₀, hb₀⟩⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS X.1 x
      (FieldValuedPoint.map B S hS Y.1 f.hom y₀)).1 h
  -- `f ∘ y₀` has the site object of `y₀`
  obtain ⟨b, hb⟩ : ∃ b : r.siteObject B S hS X.1 ⟶ y₀.siteObject B S hS Y.1,
      X.1.map b.op (f.hom.app (Opposite.op (y₀.siteObject B S hS Y.1)) y₀.value) = r.value :=
    ⟨b₀, hb₀⟩
  let y : Representative Y :=
    { carrier := r.carrier
      contained := r.contained
      toBase := r.toBase
      value := Y.1.map b.op y₀.value }
  refine ⟨y, ObjectProperty.homMk (yoneda.map a), Quot.sound ⟨y,
    FieldValuedPoint.dominates_refl B S hS Y.1 y, ⟨b, rfl⟩⟩, ?_⟩
  have h₁ : yoneda.map a ≫ yonedaEquiv.symm x.value = yonedaEquiv.symm r.value := by
    rw [← ha]
    exact (yonedaEquiv_symm_map a.op x.value).symm
  have h₂ : yonedaEquiv.symm (Y.1.map b.op y₀.value) ≫ f.hom = yonedaEquiv.symm r.value := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hb]
    exact congr($(f.hom.naturality b.op) y₀.value)
  exact ObjectProperty.hom_ext _ (h₂.trans h₁.symm)

/-- The spectrum of a field is a Noetherian algebraic space (affine, hence quasi-compact and
quasi-separated, `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`; locally
Noetherian). -/
theorem isNoetherianSpace_space
    (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS} (x : Representative X) :
    IsNoetherianSpace hZ x.space :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS _
      (inferInstanceAs (IsAffine (Spec (.of x.carrier)))),
    (AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS) hZ _
      (inferInstanceAs (IsAffine (Spec (.of x.carrier)))),
    hasEtaleLocalProperty_of_representable B S hS _
      (fun W : Scheme.{u} => IsLocallyNoetherian W) _ (Iso.refl _)
      (inferInstanceAs (IsLocallyNoetherian (Spec (.of x.carrier))))⟩

/-! #### Perfect objects are bounded -/

/-- On a quasi-compact algebraic space a perfect object lies in `D^b_qc` (Proposition 3.12,
(1) ⇒ (2), applied to `𝒪_X`). -/
theorem dbqc_of_perf {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS X} (hE : Perf X E) : Dbqc X E :=
  Perfectness.dbqc_of_iso ((smallEtaleDerivedTensorProduct B S hS X).unitIso E)
    ((hasFiniteFlatDimension_of_perf hXqc hE).2 _ (Perfectness.dbqc_unitD X))

/-! #### The criterion for one proper flat morphism -/

variable
  (hZ : B.Contains (⊤_ Scheme.{u}))

/-- **Base change of `Rf_*(K ⊗^L P)` to a locus where the kernel is relatively perfect** (the
computation in GL26's proof of Proposition 6.15 (2)): let `s' : Y' ⟶ Y`, `f' : Y' ⟶ X'` be the
base change of a flat, quasi-compact, quasi-separated `f : Y ⟶ X` along `s : X' ⟶ X`, with `f'`
proper and `X'`, `Y'` Noetherian.  If `K ∈ D_qc(Y)` is pseudo-coherent and `L(s')^*K` is
`f'`-perfect, then `Ls^*Rf_*(K ⊗^L P)` is perfect for every `P ∈ Perf(Y)`:
`Ls^*Rf_*(K ⊗^L P) ≅ Rf'_*(L(s')^*K ⊗^L L(s')^*P)` (flat base change, `f` flat; Stacks 07A4),
and `L(s')^*K` is `f'`-quasi-perfect (GL26 Lemma 5.7). -/
theorem perf_pull_push_tensorObj {Y X X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {s : X' ⟶ X}
    {s' : Y' ⟶ Y} {f' : Y' ⟶ X'} (sq : IsPullback s' f' f s)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hfl : IsFlatHom f) (hX' : IsNoetherianSpace hZ X') (hY' : IsNoetherianSpace hZ Y')
    (hf' : IsProperHom f') {K : D B S hS Y} (hK : Dqc Y K) (hpc : IsPseudoCoherent Y K)
    (hrel : IsRelativelyPerfect f' ((pull s').obj K)) {P : D B S hS Y} (hP : Perf Y P) :
    Perf X' ((pull s).obj ((push f).obj (tensorObj K P))) := by
  have hq := isQuasiPerfect_of_isRelativelyPerfect
    hZ f' hX' hY' hf'
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback s' K hpc) hrel
  have h₁ : Perf X' ((push f').obj (tensorObj ((pull s').obj K) ((pull s').obj P))) :=
    hq.2 _ (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback s' P hP)
  have hbc := Spaces.BaseChange.isIso_baseChange_map_of_isFlat sq hfqc hfqs hfl _
    (AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor Y K
    P hK (AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB Y P hP))
  exact RingedSite.IsPerfect.of_iso _ h₁
    ((push f').mapIso (RelPerfect.pullTensorIso s' K P).symm ≪≫ (@asIso _ _ _ _ _ hbc).symm)

/-- For a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces, `K ∈ D^b_coh(Y)` and
`P ∈ Perf(Y)`, `Rf_*(K ⊗^L P) ∈ D^b_coh(X)`: `K ⊗^L P` is bounded (Proposition 3.12, (1) ⇒ (2))
and pseudo-coherent, and `Rf_*` preserves `D^b_coh` (Stacks 08GK). -/
theorem dbCoh_push_tensorObj {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f)
    {K : D B S hS Y} (hK : DbCoh Y K) {P : D B S hS Y} (hP : Perf Y P) :
    DbCoh X ((push f).obj (tensorObj K P)) := by
  have hPf := hasFiniteFlatDimension_of_perf hY.1 hP
  let bK : tensorObj P K ≅ tensorObj K P := ((tensorBraiding Y).app K).app P |>.symm
  exact Properness.dbCoh_push_of_isProper hZ f hY hX hf
    ⟨Perfectness.dbqc_of_iso bK (hPf.2 K hK.1),
      isPseudoCoherent_of_iso bK
        (Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect (Z := Y) P K hP hK.2)⟩

/-- **Relative perfectness from the fibres over closed points** (GL26's proof of
Proposition 6.15 (2), (3), for one morphism), from Proposition 6.2
(`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`) and Proposition 3.12, closed-point
variant (`SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed`).  Let `f : Y ⟶ X` be a proper
flat morphism of Noetherian algebraic spaces and `K ∈ D^b_coh(Y)`.  Suppose every closed point
`p ∈ |X|` has a representative `y : Spec k ⟶ X` that factors as `y = g ≫ s` through a morphism
`s : X' ⟶ X` whose base change `s' : Y' ⟶ Y`, `f' : Y' ⟶ X'` of `f` has `X'`, `Y'` Noetherian and
`L(s')^*K` `f'`-perfect.  Then `K` is `f`-perfect.

Proof (GL26): for `P ∈ Perf(Y)`, `M = Rf_*(K ⊗^L P) ∈ D^b_coh(X)` (Stacks 08GK), and
`Ly^*M ≅ Lg^*Ls^*M` is perfect (`perf_pull_push_tensorObj`), hence bounded; so `M` is perfect
(Proposition 3.12, closed-point variant ⇒ (1)).  Thus `K` is `f`-quasi-perfect, hence `f`-perfect
by Proposition 6.2. -/
theorem isRelativelyPerfect_of_closedFibres {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f)
    (hfl : IsFlatHom f) {K : D B S hS Y} (hK : DbCoh Y K)
    (h : ∀ p : Pts X, IsClosedPt p →
      ∃ (X' Y' : AlgebraicSpaces B S hS) (s : X' ⟶ X) (s' : Y' ⟶ Y) (f' : Y' ⟶ X')
        (y : Representative X) (g : y.space ⟶ X'),
        IsPullback s' f' f s ∧ IsNoetherianSpace hZ X' ∧ IsNoetherianSpace hZ Y' ∧
          y.Represents p ∧ g ≫ s = y.hom ∧ IsRelativelyPerfect f' ((pull s').obj K)) :
    IsRelativelyPerfect f K := by
  have hKq : Dqc Y K := hK.1.2
  have hfqc : IsQuasiCompact B S hS f.hom := hf.2.1.2
  have hfqs : IsQuasiSeparated B S hS f.hom := isQuasiSeparated_of_isSeparated B S hS hf.1
  suffices hq : IsQuasiPerfect f K from
    (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ f hX hY hf K
        (dminusCoh_of_isPseudoCoherent hZ hY hKq hK.2)).1.2 hq
  refine ⟨hKq, fun P hP => ?_⟩
  -- `M = Rf_*(K ⊗^L P) ∈ D^b_coh(X)`
  have hM := dbCoh_push_tensorObj hZ f hX hY hf hK hP
  refine SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed hZ hX.1 hX.2.1 hM.1 hM.2
    fun p hp => ?_
  obtain ⟨X', Y', s, s', f', y, g, sq, hX', hY', hy, hg, hrel⟩ := h p hp
  refine ⟨y, hy, ?_⟩
  have hf' : IsProperHom f' := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf
  have h₁ := perf_pull_push_tensorObj
    hZ sq hfqc hfqs hfl hX' hY' hf' hKq hK.2 hrel hP
  have h₂ : Perf y.space ((pull (g ≫ s)).obj ((push f).obj (tensorObj K P))) :=
    RingedSite.IsPerfect.of_iso _ (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback
      g _ h₁) ((BaseChange.pullComp B S hS g s).app _).symm
  rw [hg] at h₂
  exact dbqc_of_perf
    (isQuasiCompactSpace_yoneda_of_isAffine B S hS _
      (inferInstanceAs (IsAffine (Spec (.of y.carrier))))) h₂

/-! #### Proposition 6.15 (2), (3) -/

variable
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Proposition 6.15 (3)** (`prop:reflecting_bounded_pseudocoherence_perfectness3`), over `Y₁`,
from Proposition 6.2 (`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`) and
Proposition 3.12, closed-point variant.  Let `S'` be a Noetherian algebraic space,
`f₁ : Y₁ ⟶ S'` proper, `f₂ : Y₂ ⟶ S'` proper and flat, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If
every closed point `p ∈ |S'|` has a representative
`t : Spec k ⟶ S'` such that `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} Spec k`, then `K` is
relatively perfect over `Y₁`.  As stated in GL26.

Proof (GL26's): `isRelativelyPerfect_of_closedFibres` for `p₁ = pullback.fst f₁ f₂`, the
projection `Y₁ ×_{S'} Y₂ ⟶ Y₁`.  A closed point `q ∈ |Y₁|` has closed image `f₁(q)` (`f₁` is
proper), which has a representative `t` as in the hypothesis; `q` has a representative
`y : Spec ℓ ⟶ Y₁` with `f₁ ∘ y = t ∘ g` (`exists_representative_over`), so `y` factors through
`t₁ : Y₁ ×_{S'} Spec k ⟶ Y₁`, over which the base change of `p₁` is `q₁` (the face of the cube
over `Y₁`).

Source statement: "Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces. For a morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$. … (3) Suppose $S$ is Noetherian,
$f_1$ is proper and $f_2$ is proper and flat (resp.\ $f_1$ is proper and flat and $f_2$ is proper).
Let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If for every closed point $p\in |S|$ there
exists a representative $t\colon \operatorname{Spec}(k) \to S$ of $p$ such that
$\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$
(resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$), then $K$ is relatively perfect over $Y_1$ (resp.\
$Y_2$)."  This declaration is the case over `Y₁`. -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(3), over Y₁"]
theorem isRelPerfOverFst_of_closedFibres (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K)
    (h : ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
      IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverFst f₁ f₂ K := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hp₁ : IsProperHom (pullback.fst f₁ f₂) := isProperHom_fst hf₂
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.fst f₁ f₂) hY₁ hp₁
  refine isRelativelyPerfect_of_closedFibres
    hZ (pullback.fst f₁ f₂) hY₁ hW hp₁
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂).flip hfl₂) hK
    fun p hp => ?_
  have hq : IsClosedPt (ptsMap f₁ p) := by
    have := isClosedMap_ptsMap_of_isProperHom f₁ hf₁ _ hp
    rwa [Set.image_singleton] at this
  obtain ⟨x, hx, hrel⟩ := h _ hq
  obtain ⟨y₀, hy₀⟩ := exists_represents p
  obtain ⟨y, g, hy, hw⟩ :=
    exists_representative_over f₁ y₀ x (hx.trans (congrArg (ptsMap f₁) hy₀.symm))
  have hX' : IsNoetherianSpace hZ (pullback f₁ x.hom) :=
    isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ x.hom)
      (isNoetherianSpace_space hZ x) (isProperHom_snd hf₁)
  have hY' : IsNoetherianSpace hZ (pullback (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) :=
    isNoetherianSpace_of_isProperHom hZ (pullback.fst _ _) hX'
      (isProperHom_fst (isProperHom_snd hf₂))
  exact ⟨_, _, pullback.fst f₁ x.hom, cubeMap f₁ f₂ x.hom, pullback.fst _ _, y,
    pullback.lift y.hom g hw, isPullback_cubeMap_fst f₁ f₂ x.hom, hX', hY', hy.trans hy₀,
    pullback.lift_fst _ _ _, hrel⟩

/-- **Proposition 6.15 (3)** (`prop:reflecting_bounded_pseudocoherence_perfectness3`), over `Y₂`,
from Proposition 6.2 (`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`).  Let `S'`
be a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper, and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If every closed point
`p ∈ |S'|` has a representative `t : Spec k ⟶ S'` such that `L(t')^*K` is relatively perfect over
`Y₂ ×_{S'} Spec k`, then `K` is relatively perfect over `Y₂`.  As stated in GL26.  Proof as
`isRelPerfOverFst_of_closedFibres`, for `p₂ = pullback.snd f₁ f₂ : Y₁ ×_{S'} Y₂ ⟶ Y₂` and the face
of the cube over `Y₂`.

Source statement: "Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces. For a morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$. … (3) Suppose $S$ is Noetherian,
$f_1$ is proper and $f_2$ is proper and flat (resp.\ $f_1$ is proper and flat and $f_2$ is proper).
Let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If for every closed point $p\in |S|$ there
exists a representative $t\colon \operatorname{Spec}(k) \to S$ of $p$ such that
$\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$
(resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$), then $K$ is relatively perfect over $Y_1$ (resp.\
$Y_2$)."  This declaration is the case over `Y₂` (the "resp."). -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(3), over Y₂"]
theorem isRelPerfOverSnd_of_closedFibres (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K)
    (h : ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverSnd f₁ f₂ K := by
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hp₂ : IsProperHom (pullback.snd f₁ f₂) := isProperHom_snd hf₁
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ hp₂
  refine isRelativelyPerfect_of_closedFibres
    hZ (pullback.snd f₁ f₂) hY₂ hW hp₂
    (Kernels.isFlat_of_isPullback' (IsPullback.of_hasPullback f₁ f₂) hfl₁) hK
    fun p hp => ?_
  have hq : IsClosedPt (ptsMap f₂ p) := by
    have := isClosedMap_ptsMap_of_isProperHom f₂ hf₂ _ hp
    rwa [Set.image_singleton] at this
  obtain ⟨x, hx, hrel⟩ := h _ hq
  obtain ⟨y₀, hy₀⟩ := exists_represents p
  obtain ⟨y, g, hy, hw⟩ :=
    exists_representative_over f₂ y₀ x (hx.trans (congrArg (ptsMap f₂) hy₀.symm))
  have hX' : IsNoetherianSpace hZ (pullback f₂ x.hom) :=
    isNoetherianSpace_of_isProperHom hZ (pullback.snd f₂ x.hom)
      (isNoetherianSpace_space hZ x) (isProperHom_snd hf₂)
  have hY' : IsNoetherianSpace hZ (pullback (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)) :=
    isNoetherianSpace_of_isProperHom hZ (pullback.snd _ _) hX'
      (isProperHom_snd (isProperHom_snd hf₁))
  exact ⟨_, _, pullback.fst f₂ x.hom, cubeMap f₁ f₂ x.hom, pullback.snd _ _, y,
    pullback.lift y.hom g hw, isPullback_cubeMap_snd f₁ f₂ x.hom, hX', hY', hy.trans hy₀,
    pullback.lift_fst _ _ _, hrel⟩

end Fibrewise

end RelativeFM.Spaces.Dbcoh

namespace RelativeFM.SpacesVerified.Section6

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Dbcoh

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 6.15 (2)** (`prop:reflecting_bounded_pseudocoherence_perfectness2`), over `Y₁`,
as stated: let `S'` be a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper,
`f₂ : Y₂ ⟶ S'` proper and flat, and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If `L(t')^*K` is relatively
perfect over `Y₁ ×_{S'} Spec k` for every morphism `t : Spec k ⟶ S'` from a field, then `K` is
relatively perfect over `Y₁`.  Every point has a representative, so this is a case of (3)
(`Dbcoh.isRelPerfOverFst_of_closedFibres`).

Source statement: "Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces. For a morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$. … (2) Suppose $S$ is Noetherian,
$f_1$ is proper and $f_2$ is proper and flat (resp.\ $f_1$ is proper and flat and $f_2$ is proper).
Let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If $\mathbf{L}(t^\prime)^\ast K$ is
relatively perfect over $Y_1 \times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2 \times_{S}
\operatorname{Spec}(k)$) for all morphisms $t\colon \operatorname{Spec}(k) \to S$ from a field, then
$K$ is relatively perfect over $Y_1$ (resp.\ $Y_2$)."  This declaration is the case over `Y₁`. -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(2), over Y₁"]
theorem isRelPerfOverFst_of_fibres (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : ∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverFst f₁ f₂ K :=
  Dbcoh.isRelPerfOverFst_of_closedFibres (hZ := hZ) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
    (hf₂ := hf₂) (hfl₂ := hfl₂) (hK := hK) (h := fun p _ =>
      (Perfectness.exists_represents p).imp fun x hx => ⟨hx, h x⟩)

/-- **Proposition 6.15 (2)** (`prop:reflecting_bounded_pseudocoherence_perfectness2`), over `Y₂`,
as stated: as `isRelPerfOverFst_of_fibres`, with `f₁` proper and flat, `f₂`
proper, and relative perfectness over `Y₂` (a case of `Dbcoh.isRelPerfOverSnd_of_closedFibres`).

Source statement: "Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces. For a morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$. … (2) Suppose $S$ is Noetherian,
$f_1$ is proper and $f_2$ is proper and flat (resp.\ $f_1$ is proper and flat and $f_2$ is proper).
Let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If $\mathbf{L}(t^\prime)^\ast K$ is
relatively perfect over $Y_1 \times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2 \times_{S}
\operatorname{Spec}(k)$) for all morphisms $t\colon \operatorname{Spec}(k) \to S$ from a field, then
$K$ is relatively perfect over $Y_1$ (resp.\ $Y_2$)."  This declaration is the case over `Y₂` (the
"resp."). -/
@[paper GL26 "prop:reflecting_bounded_pseudocoherence_perfectness" "(2), over Y₂"]
theorem isRelPerfOverSnd_of_fibres (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h : ∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
      (baseChangeKernel f₁ f₂ x.hom K)) :
    IsRelPerfOverSnd f₁ f₂ K :=
  Dbcoh.isRelPerfOverSnd_of_closedFibres (hZ := hZ) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁)
    (hfl₁ := hfl₁) (hf₂ := hf₂) (hK := hK) (h := fun p _ =>
      (Perfectness.exists_represents p).imp fun x hx => ⟨hx, h x⟩)

end RelativeFM.SpacesVerified.Section6
