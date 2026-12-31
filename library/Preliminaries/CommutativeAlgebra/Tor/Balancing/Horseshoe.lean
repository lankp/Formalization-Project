/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Tor/Balancing/Horseshoe.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift

/-!
# The horseshoe resolution and the dimension shift for `Tor'`

Let `M` be a module over a commutative ring `R`, `P₀ → M` a surjection from a projective module and
`K` its kernel.

## Main definitions

* `torIsoTor'.horseshoe`: a projective resolution of `P₀` that is an extension of a resolution of
  `M` by one of `K`.
* `torIsoTor'.tor'Shift`: `Tor'_{j+2}(M, -) ≅ Tor'_{j+1}(K, -)`.
* `torIsoTor'.app`: `Tor_i(M, -) ≅ Tor'_i(M, -)`.
-/

@[expose] public section

open LinearMap Submodule

universe u

-- `torIsoTor'.fromLeftDerivedZero_natTrans`, `torIsoTor'.zeroIso`,
-- `lesShift.phi_preservesZeroMorphisms` and `lesShift.comp_naturality` rewrite through
-- `ModuleCat`/`Functor.leftDerived` bundling, which only unfolds with relaxed defeq transparency.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory

variable (R : Type u) [CommRing R]

/-! ### The twisted biproduct resolution of `P₀ = Projective.over M`

The two outer resolutions `hsResK` of `K` and `hsResM` of `M` are chosen arbitrarily, and the
middle resolution of `P₀` is built from them as the degreewise binary biproduct
`Q_n(P₀) := Q_n(K) ⊕ Q_n(M)` with the lower-triangular twisted differential
`d^P_n = [[d^K_n, τ_n],[0, d^M_n]]`. The connecting maps `τ_n` are produced by induction using
projectivity of `Q_n(M)`, and the augmentation is `ε^P = biprod.desc (ε^K ≫ ι) s₀`.
-/

/-- Chosen projective resolution of the syzygy `K = syzygy M`. -/
noncomputable def torIsoTor'.hsResK (M : ModuleCat.{u} R) :
    ProjectiveResolution (torIsoTor'.syzygy R M) :=
  CategoryTheory.projectiveResolution (torIsoTor'.syzygy R M)

/-- Chosen projective resolution of `M`. -/
noncomputable def torIsoTor'.hsResM (M : ModuleCat.{u} R) :
    ProjectiveResolution M :=
  CategoryTheory.projectiveResolution M

/-- The lift `s₀ : Q₀(M) → P₀` of the augmentation `ε^M = resM.π.f 0` through the epimorphism
`π = Projective.π M`. -/
noncomputable def torIsoTor'.hsS0 (M : ModuleCat.{u} R) :
    (torIsoTor'.hsResM R M).complex.X 0 ⟶ (torIsoTor'.syzygySC R M).X₂ :=
  haveI : Epi (Projective.π M) := Projective.π_epi M
  Projective.factorThru ((torIsoTor'.hsResM R M).π.f 0) (Projective.π M)

/-- `s₀ ≫ π = ε^M`. -/
theorem torIsoTor'.hsS0_spec (M : ModuleCat.{u} R) :
    torIsoTor'.hsS0 R M ≫ Projective.π M = (torIsoTor'.hsResM R M).π.f 0 := by
  have : Epi (Projective.π M) := Projective.π_epi M
  exact Projective.factorThru_comp _ _

/-- The base connecting map `τ₁ : Q₁(M) → Q₀(K)` (indexed as `hsTau M 0`), a lift through the
augmentation `ε^K` of the kernel factorization of `-(d^M₁ ≫ s₀)`. -/
noncomputable def torIsoTor'.hsTau0 (M : ModuleCat.{u} R) :
    (torIsoTor'.hsResM R M).complex.X 1 ⟶ (torIsoTor'.hsResK R M).complex.X 0 :=
  haveI : Epi (Projective.π M) := Projective.π_epi M
  Projective.factorThru
    (Limits.kernel.lift (Projective.π M)
      (-((torIsoTor'.hsResM R M).complex.d 1 0 ≫ torIsoTor'.hsS0 R M)) (by
        rw [Preadditive.neg_comp, Category.assoc, torIsoTor'.hsS0_spec, neg_eq_zero]
        exact ProjectiveResolution.complex_d_comp_π_f_zero _))
    ((torIsoTor'.hsResK R M).π.f 0)

/-- `τ₁ ≫ ε^K ≫ ι = -(d^M₁ ≫ s₀)` in `P₀`. -/
theorem torIsoTor'.hsTau0_spec (M : ModuleCat.{u} R) :
    torIsoTor'.hsTau0 R M ≫ (torIsoTor'.hsResK R M).π.f 0
        ≫ Limits.kernel.ι (Projective.π M)
      = -((torIsoTor'.hsResM R M).complex.d 1 0 ≫ torIsoTor'.hsS0 R M) := by
  have : Epi (Projective.π M) := Projective.π_epi M
  rw [torIsoTor'.hsTau0, ← Category.assoc, Projective.factorThru_comp, Limits.kernel.lift_ι]

/-- `-(d^M₂₁ ≫ τ₁) ≫ ε^K = 0`. -/
theorem torIsoTor'.hsVanish_zero (M : ModuleCat.{u} R) :
    (-((torIsoTor'.hsResM R M).complex.d 2 1 ≫ torIsoTor'.hsTau0 R M))
        ≫ (torIsoTor'.hsResK R M).π.f 0 = 0 := by
  rw [← cancel_mono (Limits.kernel.ι (Projective.π M))]
  have h := torIsoTor'.hsTau0_spec R M
  simp only [Preadditive.neg_comp, Limits.zero_comp, Category.assoc] at h ⊢
  rw [h, Preadditive.comp_neg, ← Category.assoc, HomologicalComplex.d_comp_d, Limits.zero_comp]
  simp

/-- The exact short complex of `Q_•(K)` at degree `m+1`: `Q_{m+2}(K) → Q_{m+1}(K) → Q_m(K)`,
exact at the middle. -/
noncomputable def torIsoTor'.hsSCsucc (M : ModuleCat.{u} R) (m : ℕ) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk ((torIsoTor'.hsResK R M).complex.d (m + 2) (m + 1))
    ((torIsoTor'.hsResK R M).complex.d (m + 1) m) (HomologicalComplex.d_comp_d _ _ _ _)

/-- `Q_•(K)` is exact at `Q_{m+1}(K)`, since it is a resolution. -/
theorem torIsoTor'.hsSCsucc_exact (M : ModuleCat.{u} R) (m : ℕ) :
    (torIsoTor'.hsSCsucc R M m).Exact :=
  (torIsoTor'.hsResK R M).exact_succ m

/-- The exact short complex of `Q_•(K)` at degree `0` (augmented): `Q₁(K) → Q₀(K) → K`. -/
noncomputable def torIsoTor'.hsSC0 (M : ModuleCat.{u} R) :
    ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk ((torIsoTor'.hsResK R M).complex.d 1 0) ((torIsoTor'.hsResK R M).π.f 0)
    (ProjectiveResolution.complex_d_comp_π_f_zero _)

/-- The augmented complex `Q₁(K) → Q₀(K) → K` is exact at `Q₀(K)`. -/
theorem torIsoTor'.hsSC0_exact (M : ModuleCat.{u} R) :
    (torIsoTor'.hsSC0 R M).Exact :=
  (torIsoTor'.hsResK R M).exact₀

/-- At level `m`: a map `τ_{m+1} : Q_{m+2}(M) → Q_{m+1}(K)` together with the vanishing
`-(d^M ≫ τ_{m+1}) ≫ d^K = 0`. -/
def torIsoTor'.hsTauStep (M : ModuleCat.{u} R) (m : ℕ) : Type _ :=
  Σ' (t : (torIsoTor'.hsResM R M).complex.X (m + 2) ⟶ (torIsoTor'.hsResK R M).complex.X (m +
      1)),
    (-((torIsoTor'.hsResM R M).complex.d (m + 3) (m + 2) ≫ t))
        ≫ (torIsoTor'.hsResK R M).complex.d (m + 1) m = 0

/-- The connecting maps `τ_{m+1}`, constructed inductively together with the invariant they
carry. -/
noncomputable def torIsoTor'.hsTauAux (M : ModuleCat.{u} R) :
    (m : ℕ) → torIsoTor'.hsTauStep R M m
  | 0 =>
    let t1 := (torIsoTor'.hsSC0_exact R M).liftFromProjective
      (-((torIsoTor'.hsResM R M).complex.d 2 1 ≫ torIsoTor'.hsTau0 R M))
      (torIsoTor'.hsVanish_zero R M)
    have hcomp : t1 ≫ (torIsoTor'.hsResK R M).complex.d 1 0
        = -((torIsoTor'.hsResM R M).complex.d 2 1 ≫ torIsoTor'.hsTau0 R M) :=
      (torIsoTor'.hsSC0_exact R M).liftFromProjective_comp _ _
    ⟨t1, by
      simp only [Preadditive.neg_comp, Category.assoc]
      rw [hcomp, Preadditive.comp_neg, ← Category.assoc, HomologicalComplex.d_comp_d]; simp⟩
  | (m + 1) =>
    let prev := torIsoTor'.hsTauAux M m
    let t := prev.fst
    let t' := (torIsoTor'.hsSCsucc_exact R M m).liftFromProjective
      (-((torIsoTor'.hsResM R M).complex.d (m + 3) (m + 2) ≫ t)) prev.snd
    have hcomp : t' ≫ (torIsoTor'.hsResK R M).complex.d (m + 2) (m + 1)
        = -((torIsoTor'.hsResM R M).complex.d (m + 3) (m + 2) ≫ t) :=
      (torIsoTor'.hsSCsucc_exact R M m).liftFromProjective_comp _ _
    ⟨t', by
      simp only [Preadditive.neg_comp, Category.assoc]
      rw [hcomp, Preadditive.comp_neg, ← Category.assoc, HomologicalComplex.d_comp_d]; simp⟩

/-- The connecting maps `τ_n : Q_{n+1}(M) ⟶ Q_n(K)` of the twisted differential, assembled from
the base map `hsTau0` and the inductive construction `hsTauAux`. -/
noncomputable def torIsoTor'.hsTau (M : ModuleCat.{u} R) : (n : ℕ) →
    ((torIsoTor'.hsResM R M).complex.X (n + 1) ⟶ (torIsoTor'.hsResK R M).complex.X n)
  | 0 => torIsoTor'.hsTau0 R M
  | (n + 1) => (torIsoTor'.hsTauAux R M n).fst

/-! ### The twisted biproduct complex `Q_•(P₀)` and its augmentation

The middle resolution `Q_n(P₀) := Q_n(K) ⊕ Q_n(M)` is assembled from `hsResK`, `hsResM` and the
connecting maps `hsTau`, with lower-triangular differential
`d^P_n = [[d^K_n, τ_n],[0, d^M_n]]` (`hsDP`) and augmentation
`ε^P = biprod.desc (resK.π.f 0 ≫ ι) s₀` (`hsEpsP`). That `d^P` squares to zero is `hsDP_comp`,
that the augmentation kills the image of `d^P_1` is `hsEpsP_zero`, and that the result really
resolves `P₀` is `hsPiP_quasiIso`. -/

/-- The middle term `Q_n(P₀) := Q_n(K) ⊕ Q_n(M)`. -/
noncomputable def torIsoTor'.hsXP (M : ModuleCat.{u} R) (n : ℕ) : ModuleCat.{u} R :=
  Limits.biprod ((torIsoTor'.hsResK R M).complex.X n) ((torIsoTor'.hsResM R M).complex.X n)

/-- The twisted differential `d^P_n = [[d^K_n, τ_n],[0, d^M_n]] : Q_{n+1}(P₀) → Q_n(P₀)`,
acting as `(k, m) ↦ (d^K k + τ_n m, d^M m)`. As a `biprod.desc`/`biprod.lift` matrix:
from the `K`-summand `(k) ↦ (d^K k, 0)`, from the `M`-summand `(m) ↦ (τ_n m, d^M m)`. -/
noncomputable def torIsoTor'.hsDP (M : ModuleCat.{u} R) (n : ℕ) :
    torIsoTor'.hsXP R M (n + 1) ⟶ torIsoTor'.hsXP R M n :=
  Limits.biprod.desc
    (Limits.biprod.lift ((torIsoTor'.hsResK R M).complex.d (n + 1) n) 0)
    (Limits.biprod.lift (torIsoTor'.hsTau R M n) ((torIsoTor'.hsResM R M).complex.d (n + 1) n))

/-- `d^P_{n+1} ≫ d^P_n = 0`: the twisted differential squares to zero. -/
theorem torIsoTor'.hsDP_comp (M : ModuleCat.{u} R) (n : ℕ) :
    torIsoTor'.hsDP R M (n + 1) ≫ torIsoTor'.hsDP R M n = 0 := by
  have hE : torIsoTor'.hsTau R M (n + 1)
        ≫ (torIsoTor'.hsResK R M).complex.d (n + 1) n
      = -((torIsoTor'.hsResM R M).complex.d (n + 2) (n + 1)
          ≫ torIsoTor'.hsTau R M n) := by
    cases n with
    | zero =>
      change (torIsoTor'.hsTauAux R M 0).fst ≫ _ = _
      exact (torIsoTor'.hsSC0_exact R M).liftFromProjective_comp _ _
    | succ m =>
      change (torIsoTor'.hsTauAux R M (m + 1)).fst ≫ _ = _
      exact (torIsoTor'.hsSCsucc_exact R M m).liftFromProjective_comp _ _
  apply Limits.biprod.hom_ext' <;>
    apply Limits.biprod.hom_ext <;>
    simp only [torIsoTor'.hsDP, Limits.biprod.inl_desc_assoc,
      Limits.biprod.inr_desc_assoc, Limits.biprod.lift_desc_assoc,
      Preadditive.add_comp, Category.assoc, Limits.biprod.lift_fst,
      Limits.biprod.lift_snd, Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
  · rw [HomologicalComplex.d_comp_d]
  · rw [hE]; abel
  · rw [HomologicalComplex.d_comp_d]

/-- The twisted biproduct complex `Q_•(P₀) = (Q_•(K) ⊕ Q_•(M), d^P)`. -/
noncomputable def torIsoTor'.hsQP (M : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (torIsoTor'.hsXP R M) (torIsoTor'.hsDP R M) (torIsoTor'.hsDP_comp R M)

/-- The augmentation `ε^P = biprod.desc (ε^K ≫ ι) s₀ : Q_0(P₀) → P₀`. -/
noncomputable def torIsoTor'.hsEpsP (M : ModuleCat.{u} R) :
    torIsoTor'.hsXP R M 0 ⟶ (torIsoTor'.syzygySC R M).X₂ :=
  Limits.biprod.desc
    ((torIsoTor'.hsResK R M).π.f 0 ≫ (torIsoTor'.syzygySC R M).f)
    (torIsoTor'.hsS0 R M)

/-- `d^P_1 ≫ ε^P = 0`: the augmentation kills the image of `d^P_1`. -/
theorem torIsoTor'.hsEpsP_zero (M : ModuleCat.{u} R) :
    (torIsoTor'.hsQP R M).d 1 0 ≫ torIsoTor'.hsEpsP R M = 0 := by
  have hd : (torIsoTor'.hsQP R M).d 1 0 = torIsoTor'.hsDP R M 0 :=
    ChainComplex.of_d (torIsoTor'.hsXP R M) (torIsoTor'.hsDP R M) 0
  rw [hd]
  apply Limits.biprod.hom_ext' <;>
    simp only [torIsoTor'.hsDP, torIsoTor'.hsEpsP,
      Limits.biprod.inl_desc_assoc, Limits.biprod.inr_desc_assoc,
      Limits.biprod.lift_desc,
       Limits.zero_comp, Limits.comp_zero,
      add_zero]
  · rw [← Category.assoc, ProjectiveResolution.complex_d_comp_π_f_zero, Limits.zero_comp]
  · change torIsoTor'.hsTau0 R M ≫ (torIsoTor'.hsResK R M).π.f 0
        ≫ (torIsoTor'.syzygySC R M).f
      + (torIsoTor'.hsResM R M).complex.d 1 0 ≫ torIsoTor'.hsS0 R M = 0
    rw [show (torIsoTor'.syzygySC R M).f = Limits.kernel.ι (Projective.π M) from rfl,
      torIsoTor'.hsTau0_spec, neg_add_cancel]

/-- The augmentation as a chain map `Q_•(P₀) ⟶ (single₀).obj P₀` (via `toSingle₀Equiv`). -/
noncomputable def torIsoTor'.hsPiP (M : ModuleCat.{u} R) :
    torIsoTor'.hsQP R M ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj ((torIsoTor'.syzygySC R
        M).X₂) :=
  ((torIsoTor'.hsQP R M).toSingle₀Equiv ((torIsoTor'.syzygySC R M).X₂)).symm
    ⟨torIsoTor'.hsEpsP R M, torIsoTor'.hsEpsP_zero R M⟩

section

open HomologicalComplex HomologicalComplex.HomologySequence CategoryTheory.ComposableArrows

variable {R} {ι : Type} {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex (ModuleCat.{u} R) c)} (φ : S₁ ⟶ S₂)
  (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (i : ι)

include hS₁ hS₂

/-- Let `φ : S₁ ⟶ S₂` be a morphism of short exact sequences of complexes. If `H_i(φ.τ₁)` and
`H_i(φ.τ₃)` are monomorphisms and `H_k(φ.τ₃)` is an epimorphism for the `k` that precedes `i`, then
`H_i(φ.τ₂)` is a monomorphism. -/
private lemma mono_homologyMap_τ₂ (h₁ : Mono (homologyMap φ.τ₁ i))
    (h₃ : Mono (homologyMap φ.τ₃ i)) (h₃' : ∀ k, c.Rel k i → Epi (homologyMap φ.τ₃ k)) :
    Mono (homologyMap φ.τ₂ i) := by
  by_cases hk : ∃ k, c.Rel k i
  · obtain ⟨k, hki⟩ := hk
    exact Abelian.mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ k i hki))
      (composableArrows₅_exact hS₁ k i hki).δ₀.δ₀ (composableArrows₅_exact hS₂ k i hki).δ₀.δ₀
      (h₃' k hki) h₁ h₃
  · have := hS₂.mono_f
    exact ShortComplex.mono_of_mono_of_mono_of_mono ((homologyFunctor _ c i).mapShortComplex.map φ)
      (hS₁.homology_exact₂ i) (mono_homologyMap_of_mono_of_not_rel S₂.f i (by simpa using hk)) h₁ h₃

/-- Let `φ : S₁ ⟶ S₂` be a morphism of short exact sequences of complexes. If `H_i(φ.τ₁)` and
`H_i(φ.τ₃)` are epimorphisms and `H_j(φ.τ₁)` is a monomorphism for the `j` that follows `i`, then
`H_i(φ.τ₂)` is an epimorphism. -/
private lemma epi_homologyMap_τ₂ (h₁ : Epi (homologyMap φ.τ₁ i))
    (h₃ : Epi (homologyMap φ.τ₃ i)) (h₁' : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    Epi (homologyMap φ.τ₂ i) := by
  by_cases hj : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hj
    exact Abelian.epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
      (composableArrows₅_exact hS₁ i j hij).δlast.δlast
      (composableArrows₅_exact hS₂ i j hij).δlast.δlast h₁ h₃ (h₁' j hij)
  · have := hS₁.epi_g
    exact ShortComplex.epi_of_epi_of_epi_of_epi ((homologyFunctor _ c i).mapShortComplex.map φ)
      (hS₂.homology_exact₂ i) (epi_homologyMap_of_epi_of_not_rel S₁.g i (by simpa using hj)) h₁ h₃

omit i in
/-- Two-out-of-three for quasi-isomorphisms in a short exact sequence of complexes: if a
morphism of short exact sequences is a quasi-isomorphism on the outer terms, it is one on the
middle. -/
lemma torIsoTor'.quasiIso_τ₂_of_shortExact (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  have e₁ n : IsIso (homologyMap φ.τ₁ n) := (quasiIsoAt_iff_isIso_homologyMap ..).1 inferInstance
  have e₃ n : IsIso (homologyMap φ.τ₃ n) := (quasiIsoAt_iff_isIso_homologyMap ..).1 inferInstance
  refine (quasiIso_iff _).2 fun i ↦ (quasiIsoAt_iff_isIso_homologyMap ..).2 ?_
  have := mono_homologyMap_τ₂ φ hS₁ hS₂ i inferInstance inferInstance fun _ _ ↦ inferInstance
  have := epi_homologyMap_τ₂ φ hS₁ hS₂ i inferInstance inferInstance fun _ _ ↦ inferInstance
  exact isIso_of_mono_of_epi _

end

/-- The chain map `α = inl : Q_•(K) ⟶ Q_•(P₀)` (degreewise `biprod.inl`). -/
noncomputable def torIsoTor'.qiAlpha (M : ModuleCat.{u} R) :
    (torIsoTor'.hsResK R M).complex ⟶ torIsoTor'.hsQP R M where
  f n := Limits.biprod.inl
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    simp only [ChainComplex.of_d, torIsoTor'.hsQP, torIsoTor'.hsDP]
    apply Limits.biprod.hom_ext <;> simp

/-- The chain map `β = snd : Q_•(P₀) ⟶ Q_•(M)` (degreewise `biprod.snd`). -/
noncomputable def torIsoTor'.qiBeta (M : ModuleCat.{u} R) :
    torIsoTor'.hsQP R M ⟶ (torIsoTor'.hsResM R M).complex where
  f n := Limits.biprod.snd
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    simp only [ChainComplex.of_d, torIsoTor'.hsQP, torIsoTor'.hsDP]
    apply Limits.biprod.hom_ext' <;> simp

/-- `α ≫ β = 0` for the biproduct chain maps (degreewise `biprod.inl_snd`). -/
theorem torIsoTor'.qiComp_zero (M : ModuleCat.{u} R) :
    torIsoTor'.qiAlpha R M ≫ torIsoTor'.qiBeta R M = 0 := by
  ext n
  simp [torIsoTor'.qiAlpha, torIsoTor'.qiBeta]

/-- The short complex of complexes `Q_•(K) → Q_•(P₀) → Q_•(M)`. -/
noncomputable def torIsoTor'.qiSC (M : ModuleCat.{u} R) :
    ShortComplex (HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :=
  ShortComplex.mk _ _ (torIsoTor'.qiComp_zero R M)

/-- The short complex `Q_•(K) → Q_•(P₀) → Q_•(M)` is short exact (degreewise split). -/
theorem torIsoTor'.qiSC_shortExact (M : ModuleCat.{u} R) :
    (torIsoTor'.qiSC R M).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  refine ShortComplex.shortExact_of_iso ?_
    (ShortComplex.Splitting.ofHasBinaryBiproduct
      ((torIsoTor'.hsResK R M).complex.X i) ((torIsoTor'.hsResM R M).complex.X i)).shortExact
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · dsimp [torIsoTor'.qiSC, torIsoTor'.qiAlpha, torIsoTor'.hsXP]; simp
  · dsimp [torIsoTor'.qiSC, torIsoTor'.qiBeta, torIsoTor'.hsXP]; simp

/-- The augmentation `hsPiP` is a quasi-isomorphism, i.e. `Q_•(P₀) → P₀` is a resolution. -/
instance torIsoTor'.hsPiP_quasiIso (M : ModuleCat.{u} R) :
    QuasiIso (torIsoTor'.hsPiP R M) := by
  let T : ShortComplex (HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :=
    (torIsoTor'.syzygySC R M).map (ChainComplex.single₀ (ModuleCat.{u} R))
  have hT : T.ShortExact := (torIsoTor'.syzygySC_shortExact R M).map_of_exact _
  let φ : torIsoTor'.qiSC R M ⟶ T :=
    { τ₁ := (torIsoTor'.hsResK R M).π
      τ₂ := torIsoTor'.hsPiP R M
      τ₃ := (torIsoTor'.hsResM R M).π
      comm₁₂ := by
        apply HomologicalComplex.to_single_hom_ext (j := 0)
        simp only [HomologicalComplex.comp_f, torIsoTor'.hsPiP,
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero, torIsoTor'.qiSC, torIsoTor'.qiAlpha,
          torIsoTor'.hsEpsP, ChainComplex.single₀_map_f_zero, ShortComplex.map_f, T]
        simp
      comm₂₃ := by
        apply HomologicalComplex.to_single_hom_ext (j := 0)
        simp only [HomologicalComplex.comp_f, torIsoTor'.hsPiP,
          ChainComplex.toSingle₀Equiv_symm_apply_f_zero, torIsoTor'.qiSC, torIsoTor'.qiBeta,
          torIsoTor'.hsEpsP, ChainComplex.single₀_map_f_zero, ShortComplex.map_g, T]
        apply Limits.biprod.hom_ext'
        · simp [torIsoTor'.syzygySC]
        · simp only [torIsoTor'.syzygySC, Limits.biprod.inr_desc_assoc,
            Limits.biprod.inr_snd_assoc]
          exact torIsoTor'.hsS0_spec R M }
  have h₁ : QuasiIso φ.τ₁ := (torIsoTor'.hsResK R M).quasiIso
  have h₃ : QuasiIso φ.τ₃ := (torIsoTor'.hsResM R M).quasiIso
  have := torIsoTor'.quasiIso_τ₂_of_shortExact (R := R) (φ := φ)
    (torIsoTor'.qiSC_shortExact R M) hT h₁ h₃
  exact this

/-- The twisted biproduct resolution `Q_•(P₀) → P₀` as a `ProjectiveResolution`. -/
noncomputable def torIsoTor'.hsResP (M : ModuleCat.{u} R) :
    ProjectiveResolution ((torIsoTor'.syzygySC R M).X₂) where
  complex := torIsoTor'.hsQP R M
  projective n := by
    dsimp [torIsoTor'.hsQP, ChainComplex.of, torIsoTor'.hsXP]
    infer_instance
  π := torIsoTor'.hsPiP R M

/-- The split chain map `α = inl : Q_•(K) → Q_•(P₀)`. -/
noncomputable def torIsoTor'.hsAlpha (M : ModuleCat.{u} R) :
    (torIsoTor'.hsResK R M).complex ⟶ (torIsoTor'.hsResP R M).complex :=
  torIsoTor'.qiAlpha R M

/-- The split chain map `β = snd : Q_•(P₀) → Q_•(M)`. -/
noncomputable def torIsoTor'.hsBeta (M : ModuleCat.{u} R) :
    (torIsoTor'.hsResP R M).complex ⟶ (torIsoTor'.hsResM R M).complex :=
  torIsoTor'.qiBeta R M

/-- `α ≫ β = 0` for the split chain maps. -/
theorem torIsoTor'.hsComp_zero (M : ModuleCat.{u} R) :
    torIsoTor'.hsAlpha R M ≫ torIsoTor'.hsBeta R M = 0 := by
  ext n
  simp [torIsoTor'.hsAlpha, torIsoTor'.hsBeta, torIsoTor'.qiAlpha, torIsoTor'.qiBeta]

/-- The degreewise splitting of `Q_n(K) → Q_n(P₀) → Q_n(M)`. -/
noncomputable def torIsoTor'.hsSplit (M : ModuleCat.{u} R) (i : ℕ) :
    ((ShortComplex.mk _ _ (torIsoTor'.hsComp_zero R M)).map
      (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) i)).Splitting :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct
    ((torIsoTor'.hsResK R M).complex.X i) ((torIsoTor'.hsResM R M).complex.X i)).ofIso
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by dsimp [torIsoTor'.hsAlpha, torIsoTor'.qiAlpha]; simp)
      (by dsimp [torIsoTor'.hsBeta, torIsoTor'.qiBeta]; simp)).symm

/-- Compatibility of the augmentations with the syzygy inclusion `K ↪ P₀`. -/
theorem torIsoTor'.hsComm_alpha (M : ModuleCat.{u} R) :
    (torIsoTor'.hsAlpha R M).f 0 ≫ (torIsoTor'.hsResP R M).π.f 0
      = (torIsoTor'.hsResK R M).π.f 0 ≫ (torIsoTor'.syzygySC R M).f := by
  simp only [torIsoTor'.hsAlpha, torIsoTor'.qiAlpha, torIsoTor'.hsResP,
    torIsoTor'.hsPiP, ChainComplex.toSingle₀Equiv_symm_apply_f_zero, torIsoTor'.hsEpsP,
    Limits.biprod.inl_desc]

/-- Compatibility of the augmentations with the syzygy projection `P₀ ↠ M`. -/
theorem torIsoTor'.hsComm_beta (M : ModuleCat.{u} R) :
    (torIsoTor'.hsBeta R M).f 0 ≫ (torIsoTor'.hsResM R M).π.f 0
      = (torIsoTor'.hsResP R M).π.f 0 ≫ (torIsoTor'.syzygySC R M).g := by
  simp only [torIsoTor'.hsBeta, torIsoTor'.qiBeta, torIsoTor'.hsResP,
    torIsoTor'.hsPiP, ChainComplex.toSingle₀Equiv_symm_apply_f_zero, torIsoTor'.hsEpsP]
  apply Limits.biprod.hom_ext'
  · simp [torIsoTor'.syzygySC]
  · simp only [torIsoTor'.syzygySC, Limits.biprod.inr_desc_assoc,
      Limits.biprod.inr_snd_assoc]
    exact (torIsoTor'.hsS0_spec R M).symm

/-- The output of the horseshoe lemma (Weibel 2.2.8) for the syzygy short exact sequence
`0 → K → P₀ → M → 0`: projective resolutions of `K`, of `P₀` and of `M`, together with a
degreewise *split* short exact sequence of their underlying complexes whose augmentations are
compatible with the maps of the syzygy sequence. -/
structure torIsoTor'.Horseshoe (M : ModuleCat.{u} R) where
  /-- Projective resolution of the syzygy `K = kernel (Projective.π M)`. -/
  resK : ProjectiveResolution (torIsoTor'.syzygy R M)
  /-- Projective resolution of `P₀ = Projective.over M` (can be `P₀[0]`). -/
  resP : ProjectiveResolution ((torIsoTor'.syzygySC R M).X₂)
  /-- Projective resolution of `M`. -/
  resM : ProjectiveResolution M
  /-- The chain map `Q_•(K) → Q_•(P₀)` of complexes (lifting the inclusion `K ↪ P₀`). -/
  α : resK.complex ⟶ resP.complex
  /-- The chain map `Q_•(P₀) → Q_•(M)` of complexes (lifting `P₀ ↠ M`). -/
  β : resP.complex ⟶ resM.complex
  /-- The composite `α ≫ β` vanishes, so `Q_•(K) → Q_•(P₀) → Q_•(M)` is a short complex. -/
  comp_zero : α ≫ β = 0
  /-- In each degree the short complex is split. -/
  splitSES : ∀ i, ((ShortComplex.mk α β comp_zero).map
      (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) i)).Splitting
  /-- The augmentations are compatible with the syzygy inclusion `K ↪ P₀`. -/
  comm_α : α.f 0 ≫ resP.π.f 0 = resK.π.f 0 ≫ (torIsoTor'.syzygySC R M).f
  /-- The augmentations are compatible with the syzygy projection `P₀ ↠ M`. -/
  comm_β : β.f 0 ≫ resM.π.f 0 = resP.π.f 0 ≫ (torIsoTor'.syzygySC R M).g

/-- The horseshoe lemma (Weibel 2.2.8) for the syzygy short exact sequence
`0 → K → P₀ → M → 0`: a degreewise split short exact sequence of projective resolutions
lifting it, with `Q_n(P₀) := Q_n(K) ⊕ Q_n(M)` and lower-triangular differential
`d^P_n = [[d^K_n, τ_n],[0, d^M_n]]`. -/
noncomputable def torIsoTor'.horseshoe (M : ModuleCat.{u} R) :
    torIsoTor'.Horseshoe R M where
  resK := torIsoTor'.hsResK R M
  resP := torIsoTor'.hsResP R M
  resM := torIsoTor'.hsResM R M
  α := torIsoTor'.hsAlpha R M
  β := torIsoTor'.hsBeta R M
  comp_zero := torIsoTor'.hsComp_zero R M
  splitSES := torIsoTor'.hsSplit R M
  comm_α := torIsoTor'.hsComm_alpha R M
  comm_β := torIsoTor'.hsComm_beta R M

section tor'LESAux
open CategoryTheory.Limits MonoidalCategory CategoryTheory.ShortComplex

/-- The degreewise split short complex `Q_•(K) → Q_•(P₀) → Q_•(M)` of the horseshoe lemma. -/
noncomputable def torIsoTor'.hsSCcplx (M : ModuleCat.{u} R) :
    ShortComplex (HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :=
  ShortComplex.mk (torIsoTor'.horseshoe R M).α (torIsoTor'.horseshoe R M).β
    (torIsoTor'.horseshoe R M).comp_zero

/-- Applying `tensorRight N` degreewise to the horseshoe sequence of complexes again gives a
short exact sequence of complexes, since each degree is split. -/
theorem torIsoTor'.tor'LES_ses (M N : ModuleCat.{u} R) :
    ((torIsoTor'.hsSCcplx R M).map
      ((tensorRight N).mapHomologicalComplex (ComplexShape.down ℕ))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦
    (((torIsoTor'.horseshoe R M).splitSES i).map (tensorRight N)).shortExact

end tor'LESAux

/-! ### The `Tor'` long exact sequence for a short exact sequence of objects

`Tor'` derives the *first* variable, so its long exact sequence for a short exact sequence of
objects comes from the horseshoe:

* the horseshoe gives a degreewise split short exact sequence of projective resolutions
  `0 → Q_•(K) → Q_•(P₀) → Q_•(M) → 0` lifting the syzygy sequence, with
  `Q_n(P₀) = Q_n(K) ⊕ Q_n(M)`; being split, each degree stays short exact under any functor;
* applying `tensorRight N` degreewise therefore gives a short exact sequence of complexes;
* its homology long exact sequence transports to `Tor'` along
  `ProjectiveResolution.isoLeftDerivedObj`, naturally in `N` by `SnakeInput.naturality_δ`, with
  the degree-zero identification `Tor'_0(X, -) = X ⊗ -` supplied by
  `Functor.leftDerivedZeroIsoSelf (tensorRight N)`.
-/

/-! ### Degree one on the `Tor'` side

`(Tor' C 1).obj M ≅ oneKer M`, natural in `N`, is read off the bottom of the homology long exact
sequence of the tensored horseshoe sequence `tor'LES_ses R M N`, whose terms are
`X₁ = Q_•(K)⊗N`, `X₂ = Q_•(P₀)⊗N` and `X₃ = Q_•(M)⊗N`:

* `((Tor' C 1).obj M).obj N = H_1(Q_•(M)⊗N) = H_1(X₃)` by `isoLeftDerivedObj (tensorRight N)`
  applied to `resM`;
* `H_1(X₂) = Tor'_1(P₀, N) = 0` by `isZero_Tor'_succ_of_projective`, so the connecting map
  `δ : H_1(X₃) → H_0(X₁)` is a monomorphism and `homology_exact₁` exhibits
  `H_1(X₃) ≅ ker (homologyMap X.f 0)`;
* `homologyMap (hsSCcplx).f 0 : H_0(X₁) → H_0(X₂)` is the map `K ⊗ N ⟶ P₀ ⊗ N` defining
  `oneKer M`, by `leftDerivedZeroIsoSelf (tensorRight N)` on `resK` and `resP` together with the
  augmentation compatibility `comm_α`; `kernel.mapIso` then transports the kernel onto
  `(oneKer M).obj N`.

Because the degree-zero identifications `Tor'₀(K, -) = K ⊗ -` and `Tor'₀(P₀, -) = P₀ ⊗ -` agree
with the `Tor`-side ones, both sides land on the same functor `oneKer M`.
-/
section oneIsoTor'KerAux
open CategoryTheory.Limits MonoidalCategory CategoryTheory.ShortComplex

/-- The tensored horseshoe short complex of complexes, as a function of `N`. -/
noncomputable def torIsoTor'.oneIsoS (M N : ModuleCat.{u} R) :
    ShortComplex (HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ)) :=
  (torIsoTor'.hsSCcplx R M).map
    ((tensorRight N).mapHomologicalComplex (ComplexShape.down ℕ))

/-- `e1`: `Tor'_1(M,N) ≅ H_1(X₃)`. -/
noncomputable def torIsoTor'.oneIsoE1 (M N : ModuleCat.{u} R) :
    ((Tor' (ModuleCat.{u} R) 1).obj M).obj N ≅ (torIsoTor'.oneIsoS R M N).X₃.homology 1 :=
  (torIsoTor'.horseshoe R M).resM.isoLeftDerivedObj (tensorRight N) 1

/-- The middle complex of the tensored horseshoe has vanishing homology in positive degrees. -/
private theorem torIsoTor'.oneIsoS_X₂_isZero (M N : ModuleCat.{u} R) (m : ℕ) :
    Limits.IsZero ((torIsoTor'.oneIsoS R M N).X₂.homology (m + 1)) := by
  have : Projective ((torIsoTor'.syzygySC R M).X₂) := by
    dsimp [torIsoTor'.syzygySC]; exact Projective.projective_over M
  have hz := isZero_Tor'_succ_of_projective (ModuleCat.{u} R)
    ((torIsoTor'.syzygySC R M).X₂) N m
  exact Limits.IsZero.of_iso hz
    ((torIsoTor'.horseshoe R M).resP.isoLeftDerivedObj (tensorRight N) (m + 1)).symm

/-- The middle complex of the tensored horseshoe has vanishing degree-1 homology. -/
theorem torIsoTor'.oneIso_hP (M N : ModuleCat.{u} R) :
    Limits.IsZero ((torIsoTor'.oneIsoS R M N).X₂.homology 1) :=
  torIsoTor'.oneIsoS_X₂_isZero R M N 0

/-- `e3`: `H_1(X₃) ≅ kernel (homologyMap S.f 0)`. -/
noncomputable def torIsoTor'.oneIsoE3 (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoS R M N).X₃.homology 1 ≅
      Limits.kernel (HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0) :=
  haveI hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp [ComplexShape.down_Rel]
  haveI hmono : Mono ((torIsoTor'.tor'LES_ses R M N).δ 1 0 hrel) :=
    (torIsoTor'.tor'LES_ses R M N).mono_δ 1 0 hrel (torIsoTor'.oneIso_hP R M N)
  IsLimit.conePointUniqueUpToIso
    ((torIsoTor'.tor'LES_ses R M N).homology_exact₁ 1 0 hrel).fIsKernel
    (Limits.limit.isLimit _)

/-- The degree-0 comparison `p : H_0(X₁) ≅ K ⊗ N`. -/
noncomputable def torIsoTor'.oneIsoP (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoS R M N).X₁.homology 0 ≅ (tensorRight N).obj (torIsoTor'.syzygy R M) :=
  ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) 0).symm ≪≫
    (Functor.leftDerivedZeroIsoSelf (tensorRight N)).app (torIsoTor'.syzygy R M)

/-- The degree-0 comparison `q : H_0(X₂) ≅ P₀ ⊗ N`. -/
noncomputable def torIsoTor'.oneIsoQ (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoS R M N).X₂.homology 0 ≅
      (tensorRight N).obj ((torIsoTor'.syzygySC R M).X₂) :=
  ((torIsoTor'.horseshoe R M).resP.isoLeftDerivedObj (tensorRight N) 0).symm ≪≫
    (Functor.leftDerivedZeroIsoSelf (tensorRight N)).app ((torIsoTor'.syzygySC R M).X₂)

/-- The `oneKer` defining map at `N`. -/
noncomputable def torIsoTor'.oneIsoκ (M N : ModuleCat.{u} R) :
    (tensorRight N).obj (torIsoTor'.syzygy R M) ⟶
      (tensorRight N).obj ((torIsoTor'.syzygySC R M).X₂) :=
  ((tensoringLeft (ModuleCat.{u} R)).map (Limits.kernel.ι (Projective.π M))).app N

/-- The comm square identifying `homologyMap S.f 0` with `κ`. -/
theorem torIsoTor'.oneIso_hsq (M N : ModuleCat.{u} R) :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0 ≫ (torIsoTor'.oneIsoQ R M
        N).hom
      = (torIsoTor'.oneIsoP R M N).hom ≫ torIsoTor'.oneIsoκ R M N := by
  change HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0 ≫
      ((torIsoTor'.horseshoe R M).resP.isoLeftDerivedObj (tensorRight N) 0).inv ≫
        (Functor.leftDerivedZeroIsoSelf (tensorRight N)).hom.app ((torIsoTor'.syzygySC R M).X₂)
    = (((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) 0).inv ≫
        (Functor.leftDerivedZeroIsoSelf (tensorRight N)).hom.app (torIsoTor'.syzygy R M)) ≫
        torIsoTor'.oneIsoκ R M N
  have hnat := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (Limits.kernel.ι (Projective.π M))
    (torIsoTor'.horseshoe R M).resK (torIsoTor'.horseshoe R M).resP
    (torIsoTor'.horseshoe R M).α (torIsoTor'.horseshoe R M).comm_α (tensorRight N) 0
  have hldz := (Functor.leftDerivedZeroIsoSelf (tensorRight N)).hom.naturality
    (Limits.kernel.ι (Projective.π M))
  have hSf : HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0
      = ((tensorRight N).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).map
          (torIsoTor'.horseshoe R M).α := rfl
  have hnat' : ((tensorRight N).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).map
          (torIsoTor'.horseshoe R M).α
        ≫ ((torIsoTor'.horseshoe R M).resP.isoLeftDerivedObj (tensorRight N) 0).inv
      = ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) 0).inv
        ≫ ((tensorRight N).leftDerived 0).map (Limits.kernel.ι (Projective.π M)) := by
    rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
  rw [hSf, ← Category.assoc, hnat', Category.assoc]
  exact congrArg (((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) 0).inv ≫ ·)
      hldz

/-- `e4`: `kernel (homologyMap S.f 0) ≅ kernel κ`. -/
noncomputable def torIsoTor'.oneIsoE4 (M N : ModuleCat.{u} R) :
    Limits.kernel (HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0) ≅
      Limits.kernel (torIsoTor'.oneIsoκ R M N) :=
  Limits.kernel.mapIso (HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0)
    (torIsoTor'.oneIsoκ R M N) (torIsoTor'.oneIsoP R M N) (torIsoTor'.oneIsoQ R M N)
    (torIsoTor'.oneIso_hsq R M N)

/-- `e5`: `kernel κ ≅ (oneKer M).obj N`. -/
noncomputable def torIsoTor'.oneIsoE5 (M N : ModuleCat.{u} R) :
    Limits.kernel (torIsoTor'.oneIsoκ R M N) ≅ (torIsoTor'.oneKer R M).obj N :=
  (PreservesKernel.iso ((evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj N)
    ((tensoringLeft (ModuleCat.{u} R)).map (Limits.kernel.ι (Projective.π M)))).symm

/-- The per-`N` component of `oneIsoTor'Ker`, assembled from the four steps. -/
@[ega "IV 11.2.3" "Tor₁(M, special case"]
noncomputable def torIsoTor'.oneIsoTor'KerComp (M N : ModuleCat.{u} R) :
    ((Tor' (ModuleCat.{u} R) 1).obj M).obj N ≅ (torIsoTor'.oneKer R M).obj N :=
  torIsoTor'.oneIsoE1 R M N ≪≫ torIsoTor'.oneIsoE3 R M N ≪≫
    torIsoTor'.oneIsoE4 R M N ≪≫ torIsoTor'.oneIsoE5 R M N

/-- The morphism of short complexes of complexes `S(N) ⟶ S(N')` induced by `g`. -/
noncomputable def torIsoTor'.oneIsoφ (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R} (g : N ⟶ N')
    :
    torIsoTor'.oneIsoS R M N ⟶ torIsoTor'.oneIsoS R M N' :=
  (torIsoTor'.hsSCcplx R M).mapNatTrans
    (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} R)).map g)
      (ComplexShape.down ℕ))

/-- Naturality in `N` of the transport `isoLeftDerivedObj` of `Tor'_n(X, -)` along a projective
resolution of `X`. -/
private theorem torIsoTor'.tor'_map_comp_isoLeftDerivedObj_hom {X : ModuleCat.{u} R}
    (P : ProjectiveResolution X) (n : ℕ) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor' (ModuleCat.{u} R) n).obj X).map g ≫ (P.isoLeftDerivedObj (tensorRight N') n).hom
      = (P.isoLeftDerivedObj (tensorRight N) n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} R)).map g)
          (ComplexShape.down ℕ)).app P.complex) n := by
  rw [show ((Tor' (ModuleCat.{u} R) n).obj X).map g
        = (NatTrans.leftDerived ((tensoringRight (ModuleCat.{u} R)).map g) n).app X from rfl,
    ProjectiveResolution.leftDerived_app_eq ((tensoringRight (ModuleCat.{u} R)).map g) P n,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- Naturality in `N` of the comparison `e1 : Tor'_1(M, N) ≅ H_1(Q_•(M) ⊗ N)`. -/
theorem torIsoTor'.oneIsoE1_naturality (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor' (ModuleCat.{u} R) 1).obj M).map g ≫ (torIsoTor'.oneIsoE1 R M N').hom
      = (torIsoTor'.oneIsoE1 R M N).hom ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₃ 1 :=
  torIsoTor'.tor'_map_comp_isoLeftDerivedObj_hom R (torIsoTor'.horseshoe R M).resM 1 g

/-- `S(N)` is short exact. -/
theorem torIsoTor'.oneIsoS_shortExact (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoS R M N).ShortExact :=
  torIsoTor'.tor'LES_ses R M N

/-- `e3` characterization: `e3.hom ≫ kernel.ι = δ`. -/
theorem torIsoTor'.oneIsoE3_hom_ι (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoE3 R M N).hom ≫
        Limits.kernel.ι (HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0)
      = (torIsoTor'.oneIsoS_shortExact R M N).δ 1 0 (by simp [ComplexShape.down_Rel]) := by
  dsimp only [torIsoTor'.oneIsoE3, torIsoTor'.oneIsoS_shortExact]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ (Limits.limit.isLimit _) WalkingParallelPair.zero

/-- Commutativity of the degree-0 homology square induced by `g`. -/
theorem torIsoTor'.oneIso_kerComm (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0 ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₂ 0
      = HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₁ 0 ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N').f 0 := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  exact (torIsoTor'.oneIsoφ R M g).comm₁₂.symm

/-- `e3` naturality square. -/
@[reassoc]
theorem torIsoTor'.oneIsoE3_naturality (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₃ 1 ≫
        (torIsoTor'.oneIsoE3 R M N').hom
      = (torIsoTor'.oneIsoE3 R M N).hom ≫
        Limits.kernel.map _ _ (HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₁ 0)
          (HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₂ 0)
          (torIsoTor'.oneIso_kerComm R M g) := by
  apply (cancel_mono (Limits.kernel.ι
    (HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N').f 0))).mp
  rw [Category.assoc, Category.assoc, torIsoTor'.oneIsoE3_hom_ι,
    Limits.kernel.lift_ι, ← Category.assoc, torIsoTor'.oneIsoE3_hom_ι]
  have hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp [ComplexShape.down_Rel]
  exact (HomologicalComplex.HomologySequence.δ_naturality (torIsoTor'.oneIsoφ R M g)
    (torIsoTor'.oneIsoS_shortExact R M N) (torIsoTor'.oneIsoS_shortExact R M N') 1 0
        hrel).symm

/-- `e5` compatibility with `kernel.ι`. -/
@[reassoc]
theorem torIsoTor'.oneIsoE5_hom_ι (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoE5 R M N).hom ≫ (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).app N
      = Limits.kernel.ι (torIsoTor'.oneIsoκ R M N) := by
  dsimp only [torIsoTor'.oneIsoE5]
  exact PreservesKernel.iso_inv_ι ((evaluation (ModuleCat.{u} R) (ModuleCat.{u} R)).obj N)
    (torIsoTor'.oneIsoTKη R M)

/-- Naturality of the degree-0 comparison `p`. -/
theorem torIsoTor'.oneIsoP_naturality (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R} (g : N ⟶
    N') :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₁ 0 ≫
        (torIsoTor'.oneIsoP R M N').hom
      = (torIsoTor'.oneIsoP R M N).hom ≫
        ((tensoringLeft (ModuleCat.{u} R)).obj (torIsoTor'.syzygy R M)).map g := by
  have hτ₁ : HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₁ 0
      = ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) 0).inv ≫
          (NatTrans.leftDerived ((tensoringRight (ModuleCat.{u} R)).map g) 0).app
            (torIsoTor'.syzygy R M) ≫
          ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N') 0).hom := by
    have h := ProjectiveResolution.leftDerived_app_eq ((tensoringRight (ModuleCat.{u} R)).map g)
      (torIsoTor'.horseshoe R M).resK 0 (X := torIsoTor'.syzygy R M)
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.comp_id _).symm
  dsimp only [torIsoTor'.oneIsoP]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.leftDerivedZeroIsoSelf_hom,
    Category.assoc]
  rw [hτ₁]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have hfd := torIsoTor'.fromLeftDerivedZero_natTrans ((tensoringRight (ModuleCat.{u} R)).map g)
  have hfd' := congrArg (fun t ↦ NatTrans.app t (torIsoTor'.syzygy R M)) hfd
  simp only [NatTrans.comp_app] at hfd'
  simp [hfd']

/-- `e4` compatibility with `kernel.ι`. -/
@[reassoc]
theorem torIsoTor'.oneIsoE4_hom_ι (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoE4 R M N).hom ≫ Limits.kernel.ι (torIsoTor'.oneIsoκ R M N)
      = Limits.kernel.ι (HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M N).f 0) ≫
        (torIsoTor'.oneIsoP R M N).hom := by
  dsimp only [torIsoTor'.oneIsoE4, Limits.kernel.mapIso]
  exact Limits.kernel.lift_ι _ _ _

/-- The combined `e4 ≫ e5` naturality square. -/
theorem torIsoTor'.oneIsoE45_naturality (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    Limits.kernel.map _ _ (HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₁ 0)
          (HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₂ 0)
          (torIsoTor'.oneIso_kerComm R M g) ≫
        ((torIsoTor'.oneIsoE4 R M N').hom ≫ (torIsoTor'.oneIsoE5 R M N').hom)
      = ((torIsoTor'.oneIsoE4 R M N).hom ≫ (torIsoTor'.oneIsoE5 R M N).hom) ≫
        (torIsoTor'.oneKer R M).map g := by
  apply (cancel_mono ((Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).app N')).mp
  have hιnat : (torIsoTor'.oneKer R M).map g ≫ (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).app
      N'
      = (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).app N ≫
        ((tensoringLeft (ModuleCat.{u} R)).obj (torIsoTor'.syzygy R M)).map g :=
    (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).naturality g
  simp only [Category.assoc]
  rw [hιnat]
  simp only [torIsoTor'.oneIsoE5_hom_ι_assoc, torIsoTor'.oneIsoE5_hom_ι,
    torIsoTor'.oneIsoE4_hom_ι_assoc, torIsoTor'.oneIsoE4_hom_ι]
  rw [← Category.assoc, Limits.kernel.lift_ι]
  simp only [Category.assoc]
  rw [torIsoTor'.oneIsoP_naturality R M g]

/-- Naturality in `N` of the composite comparison `Tor'_1(M, N) ≅ (oneKer M).obj N`. -/
theorem torIsoTor'.oneIsoTor'KerComp_naturality (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor' (ModuleCat.{u} R) 1).obj M).map g ≫ (torIsoTor'.oneIsoTor'KerComp R M N').hom
      = (torIsoTor'.oneIsoTor'KerComp R M N).hom ≫ (torIsoTor'.oneKer R M).map g := by
  simp only [torIsoTor'.oneIsoTor'KerComp, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (((Tor' (ModuleCat.{u} R) 1).obj M).map g),
    torIsoTor'.oneIsoE1_naturality]
  simp only [Category.assoc]
  rw [torIsoTor'.oneIsoE3_naturality_assoc, torIsoTor'.oneIsoE45_naturality]
  simp only [Category.assoc]

end oneIsoTor'KerAux

/-- `Tor'`-side kernel description: `(Tor' C 1).obj M ≅ oneKer M`, natural in `N`. -/
@[ega "IV 11.2.3" "Tor₁(M, special case"]
noncomputable def torIsoTor'.oneIsoTor'Ker (M : ModuleCat.{u} R) :
    (Tor' (ModuleCat.{u} R) 1).obj M ≅ torIsoTor'.oneKer R M :=
  NatIso.ofComponents (fun N ↦ torIsoTor'.oneIsoTor'KerComp R M N)
    (fun g ↦ torIsoTor'.oneIsoTor'KerComp_naturality R M g)

/-- The degree-one balancing isomorphism `(Tor C 1).obj M ≅ (Tor' C 1).obj M`, natural in `N`,
through the common kernel functor `oneKer M`. -/
noncomputable def torIsoTor'.oneIso (M : ModuleCat.{u} R) :
    (Tor (ModuleCat.{u} R) 1).obj M ≅ (Tor' (ModuleCat.{u} R) 1).obj M :=
  torIsoTor'.oneIsoTorKer R M ≪≫ (torIsoTor'.oneIsoTor'Ker R M).symm

section tor'ShiftAux
open CategoryTheory.Limits MonoidalCategory

/-- The middle complex `X₂ = Q_•(P₀)⊗N` of the tensored horseshoe sequence has vanishing homology
in every positive degree. -/
theorem torIsoTor'.tor'Shift_hX₂ (M N : ModuleCat.{u} R) (m : ℕ) :
    Limits.IsZero ((torIsoTor'.oneIsoS R M N).X₂.homology (m + 1)) :=
  torIsoTor'.oneIsoS_X₂_isZero R M N m

/-- The connecting δ-iso for `tor'Shift` at degrees `(j+2, j+1)`: both flanking middle
homologies vanish. -/
noncomputable def torIsoTor'.tor'ShiftδIso (j : ℕ) (M N : ModuleCat.{u} R) :
    (torIsoTor'.oneIsoS R M N).X₃.homology (j + 2) ≅
      (torIsoTor'.oneIsoS R M N).X₁.homology (j + 1) :=
  (torIsoTor'.oneIsoS_shortExact R M N).δIso (j + 2) (j + 1)
    (by simp [ComplexShape.down_Rel])
    (torIsoTor'.tor'Shift_hX₂ R M N (j + 1))
    (torIsoTor'.tor'Shift_hX₂ R M N j)

/-- The per-`N` component of `tor'Shift`: `Tor'_{j+2}(M,N) ≅ Tor'_{j+1}(K,N)`. -/
noncomputable def torIsoTor'.tor'ShiftComp (j : ℕ) (M N : ModuleCat.{u} R) :
    ((Tor' (ModuleCat.{u} R) (j + 2)).obj M).obj N
      ≅ ((Tor' (ModuleCat.{u} R) (j + 1)).obj (torIsoTor'.syzygy R M)).obj N :=
  ((torIsoTor'.horseshoe R M).resM.isoLeftDerivedObj (tensorRight N) (j + 2)) ≪≫
    torIsoTor'.tor'ShiftδIso R j M N ≪≫
    ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) (j + 1)).symm

/-- Naturality at degree `n` of the `resM` transport. -/
theorem torIsoTor'.tor'Shift_e1_naturality (M : ModuleCat.{u} R) (n : ℕ)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor' (ModuleCat.{u} R) n).obj M).map g ≫
        ((torIsoTor'.horseshoe R M).resM.isoLeftDerivedObj (tensorRight N') n).hom
      = ((torIsoTor'.horseshoe R M).resM.isoLeftDerivedObj (tensorRight N) n).hom ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₃ n :=
  torIsoTor'.tor'_map_comp_isoLeftDerivedObj_hom R (torIsoTor'.horseshoe R M).resM n g

/-- Naturality at degree `n` of the `resK` transport (the `X₁` = `Q(K)⊗N` side). -/
theorem torIsoTor'.tor'Shift_eK_naturality (M : ModuleCat.{u} R) (n : ℕ)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor' (ModuleCat.{u} R) n).obj (torIsoTor'.syzygy R M)).map g ≫
        ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N') n).hom
      = ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) n).hom ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₁ n :=
  torIsoTor'.tor'_map_comp_isoLeftDerivedObj_hom R (torIsoTor'.horseshoe R M).resK n g

/-- Naturality in `N` of `tor'ShiftComp`. -/
theorem torIsoTor'.tor'ShiftComp_naturality (j : ℕ) (M : ModuleCat.{u} R)
    {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    ((Tor' (ModuleCat.{u} R) (j + 2)).obj M).map g ≫ (torIsoTor'.tor'ShiftComp R j M N').hom
      = (torIsoTor'.tor'ShiftComp R j M N).hom ≫
        ((Tor' (ModuleCat.{u} R) (j + 1)).obj (torIsoTor'.syzygy R M)).map g := by
  simp only [torIsoTor'.tor'ShiftComp, torIsoTor'.tor'ShiftδIso, Iso.trans_hom, Iso.symm_hom,
    ShortComplex.ShortExact.δIso, asIso_hom, Category.assoc]
  have hrel : (ComplexShape.down ℕ).Rel (j + 2) (j + 1) := by simp [ComplexShape.down_Rel]
  have hδ := HomologicalComplex.HomologySequence.δ_naturality (torIsoTor'.oneIsoφ R M g)
    (torIsoTor'.oneIsoS_shortExact R M N) (torIsoTor'.oneIsoS_shortExact R M N')
    (j + 2) (j + 1) hrel
  have hK := torIsoTor'.tor'Shift_eK_naturality R M (j + 1) g
  have hKinv : HomologicalComplex.homologyMap (torIsoTor'.oneIsoφ R M g).τ₁ (j + 1) ≫
        ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N') (j + 1)).inv
      = ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) (j + 1)).inv ≫
        ((Tor' (ModuleCat.{u} R) (j + 1)).obj (torIsoTor'.syzygy R M)).map g := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hK]
  have hM := torIsoTor'.tor'Shift_e1_naturality R M (j + 2) g
  rw [← Category.assoc (((Tor' (ModuleCat.{u} R) (j + 2)).obj M).map g), hM]
  rw [Category.assoc]
  congr 1
  rw [← Category.assoc, ← hδ, Category.assoc, hKinv]

end tor'ShiftAux

/-- The dimension shift `(Tor' C (j+2)).obj M ≅ (Tor' C (j+1)).obj K` for `Tor'`, natural in
`N`, where `K = torIsoTor'.syzygy M`. -/
noncomputable def torIsoTor'.tor'Shift (j : ℕ) (M : ModuleCat.{u} R) :
    (Tor' (ModuleCat.{u} R) (j + 2)).obj M
      ≅ (Tor' (ModuleCat.{u} R) (j + 1)).obj (torIsoTor'.syzygy R M) :=
  NatIso.ofComponents (fun N ↦ torIsoTor'.tor'ShiftComp R j M N)
    (fun g ↦ torIsoTor'.tor'ShiftComp_naturality R j M g)

/-- For fixed `M`, the functors `(Tor C i).obj M` and `(Tor' C i).obj M` (both `C ⥤ C`, in the
second variable `N`) are naturally isomorphic. -/
noncomputable def torIsoTor'.app (i : ℕ) (M : ModuleCat.{u} R) :
    (Tor (ModuleCat.{u} R) i).obj M ≅ (Tor' (ModuleCat.{u} R) i).obj M :=
  match i with
  | 0 => torIsoTor'.zeroIso R M
  | 1 => torIsoTor'.oneIso R M
  | (j + 2) =>
      torIsoTor'.torShift R j M
        ≪≫ torIsoTor'.app (j + 1) (torIsoTor'.syzygy R M)
        ≪≫ (torIsoTor'.tor'Shift R j M).symm
