/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Tor/Balancing/Naturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe

/-!
# `Tor` is symmetric

Let `R` be a commutative ring.

## Main definitions

* `torIsoTor'`: `Tor_i(M, N)` can be computed from a resolution of either variable, naturally in
  `M` and `N`.
* `nonempty_tor_iso_flip`: `Tor_i(M, N) ≅ Tor_i(N, M)`, naturally in `M` and `N`.

## References

* [Stacks Project, Tag 00M3](https://stacks.math.columbia.edu/tag/00M3)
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

open HomologicalComplex HomologicalComplex.HomologySequence Limits CategoryTheory.ComposableArrows

/-! ### Naturality in the first variable -/

/-- Lift of `f : M ⟶ M'` to chosen projective covers (`Projective.factorThru`). -/
noncomputable def torIsoTor'.overMap {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    Projective.over M ⟶ Projective.over M' :=
  Projective.factorThru (Projective.π M ≫ f) (Projective.π M')

/-- `overMap f` lifts `f` over the projective covers: `overMap f ≫ π' = π ≫ f`. -/
theorem torIsoTor'.overMap_comm {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.overMap R f ≫ Projective.π M' = Projective.π M ≫ f :=
  Projective.factorThru_comp _ _

/-- Lift of `f : M ⟶ M'` to syzygies. -/
noncomputable def torIsoTor'.syzygyMap {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.syzygy R M ⟶ torIsoTor'.syzygy R M' :=
  Limits.kernel.lift (Projective.π M')
    (Limits.kernel.ι (Projective.π M) ≫ torIsoTor'.overMap R f) (by
      rw [Category.assoc, torIsoTor'.overMap_comm, ← Category.assoc, Limits.kernel.condition,
        Limits.zero_comp])

/-- `syzygyMap f` is compatible with the syzygy inclusions:
`syzygyMap f ≫ kernel.ι = kernel.ι ≫ overMap f`. -/
theorem torIsoTor'.syzygyMap_comm {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.syzygyMap R f ≫ Limits.kernel.ι (Projective.π M')
      = Limits.kernel.ι (Projective.π M) ≫ torIsoTor'.overMap R f :=
  Limits.kernel.lift_ι _ _ _

/-- Naturality of `zeroIso` in `M`. -/
theorem torIsoTor'.naturality_zero {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (Tor (ModuleCat.{u} R) 0).map f ≫ (torIsoTor'.zeroIso R M').hom
      = (torIsoTor'.zeroIso R M).hom ≫ (Tor' (ModuleCat.{u} R) 0).map f := by
  refine NatTrans.ext (funext fun N ↦ ?_)
  simp only [NatTrans.comp_app, torIsoTor'.zeroIso, NatIso.ofComponents_hom_app,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.leftDerivedZeroIsoSelf_hom,
    Tor_map, Tor'_map_app]
  have hL : (NatTrans.leftDerived ((MonoidalCategory.tensoringLeft (ModuleCat.{u} R)).map f) 0).app
      N
        ≫ (MonoidalCategory.tensorLeft M').fromLeftDerivedZero.app N
      = (MonoidalCategory.tensorLeft M).fromLeftDerivedZero.app N
        ≫ ((MonoidalCategory.tensoringLeft (ModuleCat.{u} R)).map f).app N := by
    have h := NatTrans.congr_app
      (torIsoTor'.fromLeftDerivedZero_natTrans
        ((MonoidalCategory.tensoringLeft (ModuleCat.{u} R)).map f)) N
    simpa only [NatTrans.comp_app] using h
  have hR := (MonoidalCategory.tensorRight N).leftDerivedZeroIsoSelf.inv.naturality f
  rw [reassoc_of% hL]
  exact congrArg _ hR

section tor'ShiftMAux
open CategoryTheory.Limits MonoidalCategory

/-- Chain lift of `syzygyMap f` over the chosen `K`-resolutions. -/
noncomputable def torIsoTor'.hsbA {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (torIsoTor'.hsResK R M).complex ⟶ (torIsoTor'.hsResK R M').complex :=
  ProjectiveResolution.lift (torIsoTor'.syzygyMap R f)
    (torIsoTor'.hsResK R M) (torIsoTor'.hsResK R M')

/-- Chain lift of `f` over the chosen `M`-resolutions. -/
noncomputable def torIsoTor'.hsbC {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (torIsoTor'.hsResM R M).complex ⟶ (torIsoTor'.hsResM R M').complex :=
  ProjectiveResolution.lift f (torIsoTor'.hsResM R M) (torIsoTor'.hsResM R M')

/-- `overMap f`, with codomain `(syzygySC M').X₂`. -/
noncomputable def torIsoTor'.hsbOverMap {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (torIsoTor'.syzygySC R M).X₂ ⟶ (torIsoTor'.syzygySC R M').X₂ :=
  torIsoTor'.overMap R f

/-- The retyped lift still lifts `f`: `hsbOverMap f ≫ π' = π ≫ f`. -/
theorem torIsoTor'.hsbOverMap_comm {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.hsbOverMap R f ≫ Projective.π M' = Projective.π M ≫ f :=
  torIsoTor'.overMap_comm R f

/-- The right-hand side that the off-diagonal `t_{n+1}` must lift through `d^{K'}_{n+1}`.
`RHS_n = τ^M_n ≫ a_n + d^M_{n+1} ≫ t_n - c_{n+1} ≫ τ^{M'}_n : Q_{n+1}(M) → Q_n(K')`. -/
noncomputable def torIsoTor'.hsbRHS {M M' : ModuleCat.{u} R} (f : M ⟶ M') (n : ℕ)
    (t : (torIsoTor'.hsResM R M).complex.X n ⟶ (torIsoTor'.hsResK R M').complex.X n) :
    (torIsoTor'.hsResM R M).complex.X (n + 1) ⟶ (torIsoTor'.hsResK R M').complex.X n :=
  torIsoTor'.hsTau R M n ≫ (torIsoTor'.hsbA R f).f n
    + (torIsoTor'.hsResM R M).complex.d (n + 1) n ≫ t
    - (torIsoTor'.hsbC R f).f (n + 1) ≫ torIsoTor'.hsTau R M' n

/-- The augmentation-level discrepancy `δ = s₀^M ≫ overMap f - c₀ ≫ s₀^{M'} : Q_0(M) → P₀(M')`,
which lands in `K' = ker π_{M'}`. -/
theorem torIsoTor'.hsbS0disc_comp_π_eq_zero {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (torIsoTor'.hsS0 R M ≫ torIsoTor'.hsbOverMap R f
        - (torIsoTor'.hsbC R f).f 0 ≫ torIsoTor'.hsS0 R M')
      ≫ Projective.π M' = 0 := by
  have hC0 : (torIsoTor'.hsbC R f).f 0 ≫ (torIsoTor'.hsResM R M').π.f 0
      = (torIsoTor'.hsResM R M).π.f 0 ≫ f :=
    ProjectiveResolution.lift_commutes_zero f _ _
  rw [Preadditive.sub_comp, Category.assoc, torIsoTor'.hsbOverMap_comm,
    ← Category.assoc, torIsoTor'.hsS0_spec, Category.assoc, torIsoTor'.hsS0_spec, hC0, sub_self]

/-- The base off-diagonal map `t_0 : Q_0(M) → Q_0(K')`, lifting the kernel factorization of `δ`
through the augmentation `ε^{K'} = (hsResK M').π.f 0`. -/
noncomputable def torIsoTor'.hsbT0 {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (torIsoTor'.hsResM R M).complex.X 0 ⟶ (torIsoTor'.hsResK R M').complex.X 0 :=
  haveI : Epi ((torIsoTor'.hsResK R M').π.f 0) := by infer_instance
  Projective.factorThru
    (Limits.kernel.lift (Projective.π M')
      (torIsoTor'.hsS0 R M ≫ torIsoTor'.hsbOverMap R f
        - (torIsoTor'.hsbC R f).f 0 ≫ torIsoTor'.hsS0 R M')
      (torIsoTor'.hsbS0disc_comp_π_eq_zero R f))
    ((torIsoTor'.hsResK R M').π.f 0)

/-- `t_0 ≫ ε^{K'} ≫ ι' = s₀^M ≫ overMap f - c₀ ≫ s₀^{M'}`. -/
theorem torIsoTor'.hsbT0_spec {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.hsbT0 R f ≫ (torIsoTor'.hsResK R M').π.f 0
        ≫ Limits.kernel.ι (Projective.π M')
      = torIsoTor'.hsS0 R M ≫ torIsoTor'.hsbOverMap R f
        - (torIsoTor'.hsbC R f).f 0 ≫ torIsoTor'.hsS0 R M' := by
  have : Epi ((torIsoTor'.hsResK R M').π.f 0) := by infer_instance
  rw [torIsoTor'.hsbT0, ← Category.assoc, Projective.factorThru_comp, Limits.kernel.lift_ι]

/-- Base invariant: `RHS_0(t_0) ≫ ε^{K'} = 0`, so `t_1` can be lifted through `d^{K'}_1`. -/
theorem torIsoTor'.hsbVanish_zero {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.hsbRHS R f 0 (torIsoTor'.hsbT0 R f) ≫ (torIsoTor'.hsResK R M').π.f 0 = 0 := by
  have hA0 : (torIsoTor'.hsbA R f).f 0 ≫ (torIsoTor'.hsResK R M').π.f 0
      = (torIsoTor'.hsResK R M).π.f 0 ≫ torIsoTor'.syzygyMap R f :=
    ProjectiveResolution.lift_commutes_zero (torIsoTor'.syzygyMap R f) _ _
  have hC1 : (torIsoTor'.hsbC R f).f 1 ≫ (torIsoTor'.hsResM R M').complex.d 1 0
      = (torIsoTor'.hsResM R M).complex.d 1 0 ≫ (torIsoTor'.hsbC R f).f 0 :=
    (torIsoTor'.hsbC R f).comm 1 0
  simp only [torIsoTor'.hsbRHS, show torIsoTor'.hsTau R M 0 = torIsoTor'.hsTau0 R M from rfl,
    show torIsoTor'.hsTau R M' 0 = torIsoTor'.hsTau0 R M' from rfl]
  rw [← cancel_mono (Limits.kernel.ι (Projective.π M')), Limits.zero_comp]
  simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.assoc]
  rw [show (torIsoTor'.hsbA R f).f 0 ≫ (torIsoTor'.hsResK R M').π.f 0
        ≫ Limits.kernel.ι (Projective.π M')
      = ((torIsoTor'.hsResK R M).π.f 0 ≫ torIsoTor'.syzygyMap R f)
        ≫ Limits.kernel.ι (Projective.π M') by rw [← Category.assoc, hA0]]
  rw [Category.assoc, torIsoTor'.syzygyMap_comm]
  rw [show torIsoTor'.hsTau0 R M ≫ (torIsoTor'.hsResK R M).π.f 0
          ≫ Limits.kernel.ι (Projective.π M) ≫ torIsoTor'.overMap R f
        = (torIsoTor'.hsTau0 R M ≫ (torIsoTor'.hsResK R M).π.f 0
            ≫ Limits.kernel.ι (Projective.π M)) ≫ torIsoTor'.overMap R f by
      simp only [Category.assoc]]
  rw [torIsoTor'.hsTau0_spec]
  rw [torIsoTor'.hsbT0_spec]
  simp only [torIsoTor'.hsbOverMap]
  rw [torIsoTor'.hsTau0_spec]
  simp only [Preadditive.comp_sub, Preadditive.comp_neg, Preadditive.neg_comp,
    Category.assoc]
  rw [← Category.assoc ((torIsoTor'.hsbC R f).f 1) ((torIsoTor'.hsResM R M').complex.d 1 0)
    (torIsoTor'.hsS0 R M'), hC1]
  simp only [Category.assoc]
  abel

/-- The general `hsTau` relation at index `n+1`:
`τ_{n+1} ≫ d^K_{n+1,n} = -(d^M_{n+2,n+1} ≫ τ_n)`. -/
theorem torIsoTor'.hsTau_rel (M : ModuleCat.{u} R) (n : ℕ) :
    torIsoTor'.hsTau R M (n + 1)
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

/-- If `t' ≫ d = RHS_n(t)`, then `RHS_{n+1}(t') ≫ d = 0`, so `t'` can be lifted through `d`. -/
theorem torIsoTor'.hsbVanish_succ {M M' : ModuleCat.{u} R} (f : M ⟶ M') (n : ℕ)
    {t : (torIsoTor'.hsResM R M).complex.X n ⟶ (torIsoTor'.hsResK R M').complex.X n}
    {t' : (torIsoTor'.hsResM R M).complex.X (n + 1) ⟶ (torIsoTor'.hsResK R M').complex.X (n + 1)}
    (h : t' ≫ (torIsoTor'.hsResK R M').complex.d (n + 1) n = torIsoTor'.hsbRHS R f n t) :
    torIsoTor'.hsbRHS R f (n + 1) t' ≫ (torIsoTor'.hsResK R M').complex.d (n + 1) n = 0 := by
  have hA := (torIsoTor'.hsbA R f).comm (n + 1) n
  have hC := (torIsoTor'.hsbC R f).comm (n + 2) (n + 1)
  have hτ := torIsoTor'.hsTau_rel R M n
  have hτ' := torIsoTor'.hsTau_rel R M' n
  simp only [torIsoTor'.hsbRHS, Preadditive.sub_comp, Preadditive.add_comp, Category.assoc] at h ⊢
  rw [hA, h, hτ', reassoc_of% hτ]
  simp only [Preadditive.comp_sub, Preadditive.comp_add, Preadditive.comp_neg,
    Preadditive.neg_comp, Category.assoc, reassoc_of% hC, HomologicalComplex.d_comp_d_assoc,
    Limits.zero_comp]
  abel

/-- Recursion data for the off-diagonal `t`: at level `n` it carries `t_n`, `t_{n+1}`, and the
chain relation `t_{n+1} ≫ d^{K'}_{n+1,n} = RHS_n(t_n)`. -/
def torIsoTor'.hsbStep {M M' : ModuleCat.{u} R} (f : M ⟶ M') (n : ℕ) : Type _ :=
  Σ' (t : (torIsoTor'.hsResM R M).complex.X n ⟶ (torIsoTor'.hsResK R M').complex.X n)
     (t' : (torIsoTor'.hsResM R M).complex.X (n + 1)
        ⟶ (torIsoTor'.hsResK R M').complex.X (n + 1)),
    t' ≫ (torIsoTor'.hsResK R M').complex.d (n + 1) n = torIsoTor'.hsbRHS R f n t

/-- The maps `t_n`, `t_{n+1}` and the chain relation between them, constructed inductively. -/
noncomputable def torIsoTor'.hsbAux {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (n : ℕ) → torIsoTor'.hsbStep R f n
  | 0 =>
    let t1 := (torIsoTor'.hsSC0_exact R M').liftFromProjective
      (torIsoTor'.hsbRHS R f 0 (torIsoTor'.hsbT0 R f)) (torIsoTor'.hsbVanish_zero R f)
    ⟨torIsoTor'.hsbT0 R f, t1,
      (torIsoTor'.hsSC0_exact R M').liftFromProjective_comp _ _⟩
  | (n + 1) =>
    let prev := torIsoTor'.hsbAux f n
    let t2 := (torIsoTor'.hsSCsucc_exact R M' n).liftFromProjective
      (torIsoTor'.hsbRHS R f (n + 1) prev.snd.fst) (torIsoTor'.hsbVanish_succ R f n prev.snd.snd)
    ⟨prev.snd.fst, t2, (torIsoTor'.hsSCsucc_exact R M' n).liftFromProjective_comp _ _⟩

/-- The off-diagonal sequence `t_n : Q_n(M) → Q_n(K')`. -/
noncomputable def torIsoTor'.hsbT {M M' : ModuleCat.{u} R} (f : M ⟶ M') : (n : ℕ) →
    ((torIsoTor'.hsResM R M).complex.X n ⟶ (torIsoTor'.hsResK R M').complex.X n)
  | 0 => torIsoTor'.hsbT0 R f
  | (n + 1) => (torIsoTor'.hsbAux R f n).snd.fst

/-- `(hsbAux n).1 = t_n`. -/
theorem torIsoTor'.hsbAux_fst {M M' : ModuleCat.{u} R} (f : M ⟶ M') (n : ℕ) :
    (torIsoTor'.hsbAux R f n).1 = torIsoTor'.hsbT R f n := by
  cases n with
  | zero => rfl
  | succ m => rfl

/-- The chain relation: `t_{n+1} ≫ d^{K'}_{n+1,n} = RHS_n(t_n)`. -/
theorem torIsoTor'.hsbT_rel {M M' : ModuleCat.{u} R} (f : M ⟶ M') (n : ℕ) :
    torIsoTor'.hsbT R f (n + 1) ≫ (torIsoTor'.hsResK R M').complex.d (n + 1) n
      = torIsoTor'.hsbRHS R f n (torIsoTor'.hsbT R f n) := by
  change (torIsoTor'.hsbAux R f n).snd.fst ≫ _ = _
  rw [← torIsoTor'.hsbAux_fst R f n]
  exact (torIsoTor'.hsbAux R f n).snd.snd

/-- The degreewise middle map `b_n = [[a_n, t_n],[0, c_n]] : Q_n(P₀(M)) → Q_n(P₀(M'))`. -/
noncomputable def torIsoTor'.hsbBf {M M' : ModuleCat.{u} R} (f : M ⟶ M') (n : ℕ) :
    torIsoTor'.hsXP R M n ⟶ torIsoTor'.hsXP R M' n :=
  Limits.biprod.desc
    (Limits.biprod.lift ((torIsoTor'.hsbA R f).f n) 0)
    (Limits.biprod.lift (torIsoTor'.hsbT R f n) ((torIsoTor'.hsbC R f).f n))

/-- The chain-map square for `b`: `b_{n+1} ≫ d^{P'}_n = d^P_n ≫ b_n`. -/
theorem torIsoTor'.hsbBf_comm {M M' : ModuleCat.{u} R} (f : M ⟶ M') (n : ℕ) :
    torIsoTor'.hsbBf R f (n + 1) ≫ torIsoTor'.hsDP R M' n
      = torIsoTor'.hsDP R M n ≫ torIsoTor'.hsbBf R f n := by
  have htr := torIsoTor'.hsbT_rel R f n
  simp only [torIsoTor'.hsbRHS] at htr
  apply Limits.biprod.hom_ext' <;> apply Limits.biprod.hom_ext <;>
    simp only [torIsoTor'.hsbBf, torIsoTor'.hsDP, Limits.biprod.inl_desc_assoc,
      Limits.biprod.inr_desc_assoc, Limits.biprod.lift_desc,
       Preadditive.add_comp,
      Category.assoc, Limits.biprod.lift_fst, Limits.biprod.lift_snd,
       Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]
  · exact (torIsoTor'.hsbA R f).comm (n + 1) n
  · rw [htr]; abel
  · exact (torIsoTor'.hsbC R f).comm (n + 1) n

/-- The middle chain map `b : Q_•(P₀(M)) ⟶ Q_•(P₀(M'))`. -/
noncomputable def torIsoTor'.hsbB {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.hsQP R M ⟶ torIsoTor'.hsQP R M' where
  f n := torIsoTor'.hsbBf R f n
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    simp only [torIsoTor'.hsQP, ChainComplex.of_d]
    exact torIsoTor'.hsbBf_comm R f j

/-- `comm₁₂` for the horseshoe SC-morphism: `a ≫ α' = α ≫ b` (degreewise `inl`-compatibility). -/
theorem torIsoTor'.hsbB_comm_alpha {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.hsbA R f ≫ torIsoTor'.hsAlpha R M'
      = torIsoTor'.hsAlpha R M ≫ torIsoTor'.hsbB R f := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [torIsoTor'.hsAlpha, torIsoTor'.qiAlpha, torIsoTor'.hsbB,
    HomologicalComplex.comp_f, torIsoTor'.hsbBf]
  apply Limits.biprod.hom_ext <;>
    simp []

/-- `comm₂₃` for the horseshoe SC-morphism: `b ≫ β' = β ≫ c` (degreewise `snd`-compatibility). -/
theorem torIsoTor'.hsbB_comm_beta {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.hsbB R f ≫ torIsoTor'.hsBeta R M'
      = torIsoTor'.hsBeta R M ≫ torIsoTor'.hsbC R f := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [torIsoTor'.hsBeta, torIsoTor'.qiBeta, torIsoTor'.hsbB,
    HomologicalComplex.comp_f, torIsoTor'.hsbBf]
  apply Limits.biprod.hom_ext' <;>
    simp []

/-- The strict morphism of horseshoe short exact sequences of complexes `hsSCcplx M ⟶ hsSCcplx M'`
lifting `(syzygyMap f, overMap f, f)`. -/
noncomputable def torIsoTor'.hsbHom {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.hsSCcplx R M ⟶ torIsoTor'.hsSCcplx R M' where
  τ₁ := torIsoTor'.hsbA R f
  τ₂ := torIsoTor'.hsbB R f
  τ₃ := torIsoTor'.hsbC R f
  comm₁₂ := torIsoTor'.hsbB_comm_alpha R f
  comm₂₃ := torIsoTor'.hsbB_comm_beta R f

/-- The induced strict morphism of the tensored horseshoe short exact sequences of complexes
`oneIsoS M N ⟶ oneIsoS M' N`. -/
noncomputable def torIsoTor'.hsbΦ {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    torIsoTor'.oneIsoS R M N ⟶ torIsoTor'.oneIsoS R M' N :=
  ((tensorRight N).mapHomologicalComplex (ComplexShape.down ℕ)).mapShortComplex.map
    (torIsoTor'.hsbHom R f)

/-- Transport of `(Tor'(j+2)).map f` through the `resM` `isoLeftDerivedObj`. -/
theorem torIsoTor'.hsbR_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R)
    (n : ℕ) :
    ((Tor' (ModuleCat.{u} R) n).map f).app N ≫
        ((torIsoTor'.horseshoe R M').resM.isoLeftDerivedObj (tensorRight N) n).hom
      = ((torIsoTor'.horseshoe R M).resM.isoLeftDerivedObj (tensorRight N) n).hom ≫
        HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₃ n := by
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality f
    (torIsoTor'.horseshoe R M).resM (torIsoTor'.horseshoe R M').resM
    (torIsoTor'.hsbC R f) (ProjectiveResolution.lift_commutes_zero f _ _) (tensorRight N) n
  rw [show ((Tor' (ModuleCat.{u} R) n).map f).app N
        = ((tensorRight N).leftDerived n).map f from rfl]
  exact h

/-- Transport of `(Tor'(j+1)).map (syzygyMap f)` through the `resK` `isoLeftDerivedObj`. -/
theorem torIsoTor'.hsbL_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R)
    (n : ℕ) :
    ((Tor' (ModuleCat.{u} R) n).map (torIsoTor'.syzygyMap R f)).app N ≫
        ((torIsoTor'.horseshoe R M').resK.isoLeftDerivedObj (tensorRight N) n).hom
      = ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) n).hom ≫
        HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₁ n := by
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (torIsoTor'.syzygyMap R f)
    (torIsoTor'.horseshoe R M).resK (torIsoTor'.horseshoe R M').resK
    (torIsoTor'.hsbA R f) (ProjectiveResolution.lift_commutes_zero (torIsoTor'.syzygyMap R f) _
        _)
    (tensorRight N) n
  rw [show ((Tor' (ModuleCat.{u} R) n).map (torIsoTor'.syzygyMap R f)).app N
        = ((tensorRight N).leftDerived n).map (torIsoTor'.syzygyMap R f) from rfl]
  exact h

end tor'ShiftMAux

section naturalityOneAux
open CategoryTheory.Limits MonoidalCategory CategoryTheory.ShortComplex

/-- The morphism of syzygy sequences `(syzygyMap f, overMap f, f) : syzygySC M ⟶ syzygySC M'`. -/
noncomputable def torIsoTor'.synSES {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.syzygySC R M ⟶ torIsoTor'.syzygySC R M' where
  τ₁ := torIsoTor'.syzygyMap R f
  τ₂ := torIsoTor'.overMap R f
  τ₃ := f
  comm₁₂ := torIsoTor'.syzygyMap_comm R f
  comm₂₃ := torIsoTor'.overMap_comm R f

/-- The induced map on the common kernel functor `oneKer M ⟶ oneKer M'`. -/
noncomputable def torIsoTor'.oneKerMap {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.oneKer R M ⟶ torIsoTor'.oneKer R M' :=
  Limits.kernel.map
    ((tensoringLeft (ModuleCat.{u} R)).map (Limits.kernel.ι (Projective.π M)))
    ((tensoringLeft (ModuleCat.{u} R)).map (Limits.kernel.ι (Projective.π M')))
    ((tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.syzygyMap R f))
    ((tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.overMap R f))
    (by rw [← Functor.map_comp, ← Functor.map_comp, torIsoTor'.syzygyMap_comm])

/-- `oneKerMap f` is compatible with the kernel inclusions, componentwise at `N`. -/
private theorem torIsoTor'.oneKerMap_app_ι_comp {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (N : ModuleCat.{u} R) :
    (torIsoTor'.oneKerMap R f).app N ≫ (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M')).app N
      = (Limits.kernel.ι (torIsoTor'.oneIsoTKη R M)).app N ≫
        ((tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.syzygyMap R f)).app N := by
  have h : torIsoTor'.oneKerMap R f ≫ Limits.kernel.ι (torIsoTor'.oneIsoTKη R M')
      = Limits.kernel.ι (torIsoTor'.oneIsoTKη R M) ≫
        (tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.syzygyMap R f) := by
    dsimp only [torIsoTor'.oneKerMap, torIsoTor'.oneIsoTKη]
    exact Limits.kernel.lift_ι _ _ _
  simpa only [NatTrans.comp_app] using congrArg (fun t ↦ NatTrans.app t N) h

/-- The morphism of `Tor`-side tensored syzygy sequences of complexes induced by `f`. -/
noncomputable def torIsoTor'.oneIsoTKΦ {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (N : ModuleCat.{u} R) :
    torIsoTor'.oneIsoTKS R M N ⟶ torIsoTor'.oneIsoTKS R M' N :=
  (lesShift.phi R (projectiveResolution N).complex).mapShortComplex.map
    (torIsoTor'.synSES R f)

/-- Transport of `(Tor 1).map f` through `e1`. -/
theorem torIsoTor'.oneIsoTK_R_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (N : ModuleCat.{u} R) :
    ((Tor (ModuleCat.{u} R) 1).map f).app N ≫ (torIsoTor'.oneIsoTKE1 R M' N).hom
      = (torIsoTor'.oneIsoTKE1 R M N).hom ≫
        HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₃ 1 := by
  dsimp only [torIsoTor'.oneIsoTKE1, torIsoTor'.oneIsoTKΦ]
  rw [show ((Tor (ModuleCat.{u} R) 1).map f).app N
        = (NatTrans.leftDerived ((tensoringLeft (ModuleCat.{u} R)).map f) 1).app N from rfl]
  rw [ProjectiveResolution.leftDerived_app_eq ((tensoringLeft (ModuleCat.{u} R)).map f)
      (projectiveResolution N) 1]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Category.assoc _ _ _

/-- Naturality of `e3` in `M` on the `Tor` side. -/
theorem torIsoTor'.oneIsoTKE3_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₃ 1 ≫
        (torIsoTor'.oneIsoTKE3 R M' N).hom
      = (torIsoTor'.oneIsoTKE3 R M N).hom ≫
        Limits.kernel.map _ _ (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₁ 0)
          (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₂ 0)
          (by rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp];
              congr 1; exact (torIsoTor'.oneIsoTKΦ R f N).comm₁₂.symm) := by
  apply (cancel_mono (Limits.kernel.ι
    (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKS R M' N).f 0))).mp
  rw [Category.assoc, Category.assoc, torIsoTor'.oneIsoTKE3_hom_ι,
    Limits.kernel.lift_ι, ← Category.assoc, torIsoTor'.oneIsoTKE3_hom_ι]
  have hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp [ComplexShape.down_Rel]
  exact (HomologicalComplex.HomologySequence.δ_naturality (torIsoTor'.oneIsoTKΦ R f N)
    (torIsoTor'.oneIsoTKS_shortExact R M N) (torIsoTor'.oneIsoTKS_shortExact R M' N)
    1 0 hrel).symm

/-- Naturality of `p` in `M` on the `Tor` side. -/
theorem torIsoTor'.oneIsoTKP_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₁ 0 ≫
        (torIsoTor'.oneIsoTKP R M' N).hom
      = (torIsoTor'.oneIsoTKP R M N).hom ≫
        ((tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.syzygyMap R f)).app N := by
  have hτ₁ : HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₁ 0
      = ((projectiveResolution N).isoLeftDerivedObj
            (tensorLeft (torIsoTor'.syzygy R M)) 0).inv ≫
          (NatTrans.leftDerived ((tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.syzygyMap R
              f)) 0).app N ≫
          ((projectiveResolution N).isoLeftDerivedObj
            (tensorLeft (torIsoTor'.syzygy R M')) 0).hom := by
    have h := ProjectiveResolution.leftDerived_app_eq
      ((tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.syzygyMap R f))
      (projectiveResolution N) 0
    rw [show HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₁ 0
          = (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).map
              ((NatTrans.mapHomologicalComplex
                ((tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.syzygyMap R f))
                (ComplexShape.down ℕ)).app (projectiveResolution N).complex) from rfl]
    conv_rhs => rw [h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  dsimp only [torIsoTor'.oneIsoTKP]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.leftDerivedZeroIsoSelf_hom,
    Category.assoc]
  rw [hτ₁]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  have hfd := torIsoTor'.fromLeftDerivedZero_natTrans
    ((tensoringLeft (ModuleCat.{u} R)).map (torIsoTor'.syzygyMap R f))
  have hfd' := congrArg (fun t ↦ NatTrans.app t N) hfd
  simp only [NatTrans.comp_app] at hfd'
  rw [hfd']

/-- Naturality of `e4 ≫ e5` in `M` on the `Tor` side. -/
theorem torIsoTor'.oneIsoTKE45_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    Limits.kernel.map _ _ (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₁ 0)
          (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₂ 0)
          (by rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp];
              congr 1; exact (torIsoTor'.oneIsoTKΦ R f N).comm₁₂.symm) ≫
        ((torIsoTor'.oneIsoTKE4 R M' N).hom ≫ (torIsoTor'.oneIsoTKE5 R M' N).hom)
      = ((torIsoTor'.oneIsoTKE4 R M N).hom ≫ (torIsoTor'.oneIsoTKE5 R M N).hom) ≫
        (torIsoTor'.oneKerMap R f).app N := by
  apply (cancel_mono ((Limits.kernel.ι (torIsoTor'.oneIsoTKη R M')).app N)).mp
  simp only [Category.assoc]
  rw [torIsoTor'.oneKerMap_app_ι_comp]
  simp only [torIsoTor'.oneIsoTKE5_hom_ι_assoc, torIsoTor'.oneIsoTKE5_hom_ι,
    torIsoTor'.oneIsoTKE4_hom_ι_assoc, torIsoTor'.oneIsoTKE4_hom_ι]
  rw [← Category.assoc, Limits.kernel.lift_ι]
  simp only [Category.assoc]
  rw [torIsoTor'.oneIsoTKP_sq R f N]

/-- Naturality in `M` of the `Tor`-side kernel description, at each `N`. -/
theorem torIsoTor'.oneIsoTKComp_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    ((Tor (ModuleCat.{u} R) 1).map f).app N ≫ (torIsoTor'.oneIsoTKComp R M' N).hom
      = (torIsoTor'.oneIsoTKComp R M N).hom ≫ (torIsoTor'.oneKerMap R f).app N := by
  simp only [torIsoTor'.oneIsoTKComp, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (((Tor (ModuleCat.{u} R) 1).map f).app N),
    torIsoTor'.oneIsoTK_R_sq]
  simp only [Category.assoc]
  rw [← Category.assoc (HomologicalComplex.homologyMap (torIsoTor'.oneIsoTKΦ R f N).τ₃ 1),
    torIsoTor'.oneIsoTKE3_sq]
  simp only [Category.assoc]
  rw [torIsoTor'.oneIsoTKE45_sq]
  simp only [Category.assoc]

/-- Naturality in `M` of the `Tor`-side kernel description, as an equality of natural
transformations. -/
theorem torIsoTor'.oneIsoTorKer_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (Tor (ModuleCat.{u} R) 1).map f ≫ (torIsoTor'.oneIsoTorKer R M').hom
      = (torIsoTor'.oneIsoTorKer R M).hom ≫ torIsoTor'.oneKerMap R f := by
  refine NatTrans.ext (funext fun N ↦ ?_)
  simp only [NatTrans.comp_app, torIsoTor'.oneIsoTorKer, NatIso.ofComponents_hom_app]
  exact torIsoTor'.oneIsoTKComp_sq R f N

/-- Naturality of `p` in `M` on the `Tor'` side. -/
theorem torIsoTor'.oneIsoP_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₁ 0 ≫
        (torIsoTor'.oneIsoP R M' N).hom
      = (torIsoTor'.oneIsoP R M N).hom ≫
        (tensorRight N).map (torIsoTor'.syzygyMap R f) := by
  have hτ₁ : HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₁ 0
      = ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj (tensorRight N) 0).inv ≫
          ((Tor' (ModuleCat.{u} R) 0).map (torIsoTor'.syzygyMap R f)).app N ≫
          ((torIsoTor'.horseshoe R M').resK.isoLeftDerivedObj (tensorRight N) 0).hom := by
    have h := torIsoTor'.hsbL_sq R f N 0
    rw [Iso.eq_inv_comp]
    exact h.symm
  dsimp only [torIsoTor'.oneIsoP]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.leftDerivedZeroIsoSelf_hom,
    Category.assoc]
  rw [hτ₁]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hldz := (Functor.leftDerivedZeroIsoSelf (tensorRight N)).hom.naturality
    (torIsoTor'.syzygyMap R f)
  simp only [Functor.leftDerivedZeroIsoSelf_hom] at hldz
  rw [show ((Tor' (ModuleCat.{u} R) 0).map (torIsoTor'.syzygyMap R f)).app N
        = ((tensorRight N).leftDerived 0).map (torIsoTor'.syzygyMap R f) from rfl]
  rw [hldz]

/-- Transport of `(Tor' 1).map f` through `oneIsoE1`. -/
theorem torIsoTor'.oneIso_R_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    ((Tor' (ModuleCat.{u} R) 1).map f).app N ≫ (torIsoTor'.oneIsoE1 R M' N).hom
      = (torIsoTor'.oneIsoE1 R M N).hom ≫
        HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₃ 1 :=
  torIsoTor'.hsbR_sq R f N 1

/-- Naturality of `e3` in `M` on the `Tor'` side. -/
theorem torIsoTor'.oneIsoE3_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₃ 1 ≫
        (torIsoTor'.oneIsoE3 R M' N).hom
      = (torIsoTor'.oneIsoE3 R M N).hom ≫
        Limits.kernel.map _ _ (HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₁ 0)
          (HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₂ 0)
          (by rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp];
              congr 1; exact (torIsoTor'.hsbΦ R f N).comm₁₂.symm) := by
  apply (cancel_mono (Limits.kernel.ι
    (HomologicalComplex.homologyMap (torIsoTor'.oneIsoS R M' N).f 0))).mp
  rw [Category.assoc, Category.assoc, torIsoTor'.oneIsoE3_hom_ι,
    Limits.kernel.lift_ι, ← Category.assoc, torIsoTor'.oneIsoE3_hom_ι]
  have hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp [ComplexShape.down_Rel]
  exact (HomologicalComplex.HomologySequence.δ_naturality (torIsoTor'.hsbΦ R f N)
    (torIsoTor'.oneIsoS_shortExact R M N) (torIsoTor'.oneIsoS_shortExact R M' N)
    1 0 hrel).symm

/-- Naturality of `e4 ≫ e5` in `M` on the `Tor'` side. -/
theorem torIsoTor'.oneIsoE45_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') (N : ModuleCat.{u} R) :
    Limits.kernel.map _ _ (HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₁ 0)
          (HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₂ 0)
          (by rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp];
              congr 1; exact (torIsoTor'.hsbΦ R f N).comm₁₂.symm) ≫
        ((torIsoTor'.oneIsoE4 R M' N).hom ≫ (torIsoTor'.oneIsoE5 R M' N).hom)
      = ((torIsoTor'.oneIsoE4 R M N).hom ≫ (torIsoTor'.oneIsoE5 R M N).hom) ≫
        (torIsoTor'.oneKerMap R f).app N := by
  apply (cancel_mono ((Limits.kernel.ι (torIsoTor'.oneIsoTKη R M')).app N)).mp
  simp only [Category.assoc]
  rw [torIsoTor'.oneKerMap_app_ι_comp]
  simp only [torIsoTor'.oneIsoE5_hom_ι_assoc, torIsoTor'.oneIsoE5_hom_ι,
    torIsoTor'.oneIsoE4_hom_ι_assoc, torIsoTor'.oneIsoE4_hom_ι]
  rw [← Category.assoc, Limits.kernel.lift_ι]
  simp only [Category.assoc]
  simp [torIsoTor'.oneIsoP_sq R f N]

/-- Naturality in `M` of the `Tor'`-side kernel description, at each `N`. -/
theorem torIsoTor'.oneIsoTor'KerComp_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (N : ModuleCat.{u} R) :
    ((Tor' (ModuleCat.{u} R) 1).map f).app N ≫ (torIsoTor'.oneIsoTor'KerComp R M' N).hom
      = (torIsoTor'.oneIsoTor'KerComp R M N).hom ≫ (torIsoTor'.oneKerMap R f).app N := by
  simp only [torIsoTor'.oneIsoTor'KerComp, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc (((Tor' (ModuleCat.{u} R) 1).map f).app N),
    torIsoTor'.oneIso_R_sq]
  simp only [Category.assoc]
  rw [← Category.assoc (HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₃ 1),
    torIsoTor'.oneIsoE3_sq]
  simp only [Category.assoc]
  rw [torIsoTor'.oneIsoE45_sq]
  simp only [Category.assoc]

/-- Naturality in `M` of the `Tor'`-side kernel description, as an equality of natural
transformations. -/
theorem torIsoTor'.oneIsoTor'Ker_sq {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (Tor' (ModuleCat.{u} R) 1).map f ≫ (torIsoTor'.oneIsoTor'Ker R M').hom
      = (torIsoTor'.oneIsoTor'Ker R M).hom ≫ torIsoTor'.oneKerMap R f := by
  refine NatTrans.ext (funext fun N ↦ ?_)
  simp only [NatTrans.comp_app, torIsoTor'.oneIsoTor'Ker, NatIso.ofComponents_hom_app]
  exact torIsoTor'.oneIsoTor'KerComp_sq R f N

/-- Naturality in `M` of the inverse of the `Tor'`-side kernel description. -/
theorem torIsoTor'.oneIsoTor'Ker_sq_inv {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    torIsoTor'.oneKerMap R f ≫ (torIsoTor'.oneIsoTor'Ker R M').inv
      = (torIsoTor'.oneIsoTor'Ker R M).inv ≫ (Tor' (ModuleCat.{u} R) 1).map f := by
  exact (CommSq.vert_inv ⟨torIsoTor'.oneIsoTor'Ker_sq R f⟩).w

end naturalityOneAux

/-- Naturality of `oneIso` in `M`. -/
theorem torIsoTor'.naturality_one {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (Tor (ModuleCat.{u} R) 1).map f ≫ (torIsoTor'.oneIso R M').hom
      = (torIsoTor'.oneIso R M).hom ≫ (Tor' (ModuleCat.{u} R) 1).map f := by
  simp only [torIsoTor'.oneIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, torIsoTor'.oneIsoTorKer_sq, Category.assoc,
    torIsoTor'.oneIsoTor'Ker_sq_inv, ← Category.assoc]

/-- Naturality in `M` of the dimension shift `tor'Shift`: for `f : M ⟶ M'` with induced morphism
of syzygy sequences `(syzygyMap f, overMap f, f)`,
`(Tor' (j+2)).map f ≫ (tor'Shift R j M').hom
  = (tor'Shift R j M).hom ≫ (Tor' (j+1)).map (syzygyMap f)`. -/
theorem torIsoTor'.tor'Shift_naturality_M (j : ℕ) {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (Tor' (ModuleCat.{u} R) (j + 2)).map f ≫ (torIsoTor'.tor'Shift R j M').hom
      = (torIsoTor'.tor'Shift R j M).hom
        ≫ (Tor' (ModuleCat.{u} R) (j + 1)).map (torIsoTor'.syzygyMap R f) := by
  refine NatTrans.ext (funext fun N ↦ ?_)
  simp only [NatTrans.comp_app, torIsoTor'.tor'Shift, NatIso.ofComponents_hom_app,
    torIsoTor'.tor'ShiftComp, torIsoTor'.tor'ShiftδIso, Iso.trans_hom, Iso.symm_hom,
    ShortComplex.ShortExact.δIso, asIso_hom, Category.assoc]
  have hrel : (ComplexShape.down ℕ).Rel (j + 2) (j + 1) := by simp [ComplexShape.down_Rel]
  have hδ := HomologicalComplex.HomologySequence.δ_naturality (torIsoTor'.hsbΦ R f N)
    (torIsoTor'.oneIsoS_shortExact R M N) (torIsoTor'.oneIsoS_shortExact R M' N)
    (j + 2) (j + 1) hrel
  have hM := torIsoTor'.hsbR_sq R f N (j + 2)
  have hK := torIsoTor'.hsbL_sq R f N (j + 1)
  have hKinv : HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₁ (j + 1) ≫
        ((torIsoTor'.horseshoe R M').resK.isoLeftDerivedObj
          (MonoidalCategory.tensorRight N) (j + 1)).inv
      = ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj
          (MonoidalCategory.tensorRight N) (j + 1)).inv ≫
        ((Tor' (ModuleCat.{u} R) (j + 1)).map (torIsoTor'.syzygyMap R f)).app N := by
    exact (CommSq.vert_inv ⟨hK⟩).w
  rw [← Category.assoc (((Tor' (ModuleCat.{u} R) (j + 2)).map f).app N), hM]
  have hinner : HomologicalComplex.homologyMap (torIsoTor'.hsbΦ R f N).τ₃ (j + 2) ≫
        (torIsoTor'.oneIsoS_shortExact R M' N).δ (j + 2) (j + 1) hrel ≫
        ((torIsoTor'.horseshoe R M').resK.isoLeftDerivedObj
          (MonoidalCategory.tensorRight N) (j + 1)).inv
      = (torIsoTor'.oneIsoS_shortExact R M N).δ (j + 2) (j + 1) hrel ≫
        ((torIsoTor'.horseshoe R M).resK.isoLeftDerivedObj
          (MonoidalCategory.tensorRight N) (j + 1)).inv ≫
        ((Tor' (ModuleCat.{u} R) (j + 1)).map (torIsoTor'.syzygyMap R f)).app N := by
    rw [← Category.assoc, ← hδ, Category.assoc, hKinv]
  rw [Category.assoc, hinner]

/-- Naturality of `app (j+2)` in `M`, given naturality of `app (j+1)` at `syzygyMap f`. -/
theorem torIsoTor'.naturality_succ (j : ℕ) {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (ih : (Tor (ModuleCat.{u} R) (j + 1)).map (torIsoTor'.syzygyMap R f)
            ≫ (torIsoTor'.app R (j + 1) (torIsoTor'.syzygy R M')).hom
          = (torIsoTor'.app R (j + 1) (torIsoTor'.syzygy R M)).hom
            ≫ (Tor' (ModuleCat.{u} R) (j + 1)).map (torIsoTor'.syzygyMap R f)) :
     (Tor (ModuleCat.{u} R) (j + 2)).map f ≫ (torIsoTor'.app R (j + 2) M').hom
      = (torIsoTor'.app R (j + 2) M).hom ≫ (Tor' (ModuleCat.{u} R) (j + 2)).map f := by
  change (Tor (ModuleCat.{u} R) (j + 2)).map f
      ≫ ((torIsoTor'.torShift R j M').hom ≫ (torIsoTor'.app R (j+1) (torIsoTor'.syzygy R
          M')).hom
          ≫ (torIsoTor'.tor'Shift R j M').inv)
      = ((torIsoTor'.torShift R j M).hom ≫ (torIsoTor'.app R (j+1) (torIsoTor'.syzygy R
          M)).hom
          ≫ (torIsoTor'.tor'Shift R j M).inv) ≫ (Tor' (ModuleCat.{u} R) (j + 2)).map f
  have : Module.Flat R (torIsoTor'.syzygySC R M).X₂ := torIsoTor'.torShift_flat_mid R M
  have : Module.Flat R (torIsoTor'.syzygySC R M').X₂ := torIsoTor'.torShift_flat_mid R M'
  have hA : (Tor (ModuleCat.{u} R) (j + 2)).map f ≫ (torIsoTor'.torShift R j M').hom
      = (torIsoTor'.torShift R j M).hom
        ≫ (Tor (ModuleCat.{u} R) (j + 1)).map (torIsoTor'.syzygyMap R f) := by
    refine NatTrans.ext (funext fun N ↦ ?_)
    have h := lesShift.comp_naturality_S R (torIsoTor'.syzygySC_shortExact R M)
      (torIsoTor'.syzygySC_shortExact R M') j (torIsoTor'.synSES R f) N
    simpa only [NatTrans.comp_app, torIsoTor'.torShift, torIsoTor'.torDimensionShift,
      NatIso.ofComponents_hom_app, torIsoTor'.synSES] using h
  have hChom := torIsoTor'.tor'Shift_naturality_M R j f
  have hC : (Tor' (ModuleCat.{u} R) (j + 1)).map (torIsoTor'.syzygyMap R f)
        ≫ (torIsoTor'.tor'Shift R j M').inv
      = (torIsoTor'.tor'Shift R j M).inv ≫ (Tor' (ModuleCat.{u} R) (j + 2)).map f := by
    exact (CommSq.vert_inv ⟨hChom⟩).w
  rw [← Category.assoc, hA, Category.assoc, Category.assoc, reassoc_of% ih, Category.assoc, hC]

/-- Naturality in the first variable `M` of the per-`M` balancing isomorphism
`torIsoTor'.app`: the comparison commutes with `(Tor C i).map f` and `(Tor' C i).map f` for
every `f : M ⟶ M'`. -/
theorem torIsoTor'.naturality (i : ℕ) {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (Tor (ModuleCat.{u} R) i).map f ≫ (torIsoTor'.app R i M').hom
      = (torIsoTor'.app R i M).hom ≫ (Tor' (ModuleCat.{u} R) i).map f := by
  induction i generalizing M M' with
  | zero => exact torIsoTor'.naturality_zero R f
  | succ j ih =>
      match j with
      | 0 => exact torIsoTor'.naturality_one R f
      | (k + 1) => exact torIsoTor'.naturality_succ R k f (ih _)

/-- The balancing of `Tor`: deriving the second variable agrees with deriving the first. -/
@[ega "0 11.6.5" "(iii)", ega "III 6.3.4" "special case"]
noncomputable def torIsoTor' (i : ℕ) :
    Tor (ModuleCat.{u} R) i ≅ Tor' (ModuleCat.{u} R) i :=
  NatIso.ofComponents (fun M ↦ torIsoTor'.app R i M)
    (fun f ↦ torIsoTor'.naturality R i f)

/-- For every `i ≥ 0` the two functors `(M, N) ↦ Tor_i^R(M, N)` and `(M, N) ↦ Tor_i^R(N, M)` are
canonically isomorphic: there is a natural isomorphism between the bifunctor
`Tor (ModuleCat R) i` and the swap bifunctor `(Tor (ModuleCat R) i).flip` in the functor category
`ModuleCat R ⥤ ModuleCat R ⥤ ModuleCat R`. -/
@[stacks 00M3,
  ega "III 6.3.5" "(i), special case",
  ega "III 6.5.5" "S = X = Y = Spec R",
  ega "III 6.7.13" "special case"]
theorem nonempty_tor_iso_flip (i : ℕ) :
    Nonempty (Tor (ModuleCat.{u} R) i ≅ (Tor (ModuleCat.{u} R) i).flip) :=
  ⟨(torIsoTor' R i).trans (torFlipIsoTor' R i).symm⟩
