/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Examples.EllipticFibration.IdealSheaf
import FourierMukai.Examples.EllipticFibration.DescentPremises
import FourierMukai.Examples.EllipticFibration.IdealSheafPullback
import FourierMukai.Examples.EllipticFibration.Autoequivalence
import FourierMukai.Tags.Attribute

/-!
# Lemma 11.1, Proposition 11.4 and Theorem 1.7 for the ideal sheaf of the diagonal

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11.
GL26's `𝓘_{Δ_f}` is the ideal sheaf of the closed immersion `Δ_f : Y ⟶ Y ×_X Y` (for `f` proper),
`ker(𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y)`, placed in degree zero: `idealSheaf f`.  The results of §11 are
stated and proved for `diagIdeal f = C_f[-1]`, the fibre of the unit `𝒪 ⟶ R(Δ_f)_*𝒪_Y`;
`nonempty_diagIdeal_iso` (`FourierMukai/Examples/EllipticFibration/IdealSheaf.lean`) identifies the
two for `f` proper.  This file transports the three results along that isomorphism (relative
perfectness, derived pullback and `Φ` are invariant under isomorphisms of kernels):

* `isRelativelyPerfect_fst_snd_idealSheaf`: **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`)
  for `𝓘_{Δ_f}`;
* `nonempty_baseChangeKernel_idealSheaf_iso`: **Proposition 11.4**
  (`prop:derived_pullback_ideal_sheaf`) for
  `𝓘_{Δ_f}` (`f` proper and flat, any `t`);
* `isEquivalenceOn_transformOver_idealSheaf`: **Theorem 1.7**
  (`thm:elliptic_fibration_autoequivalence`) for `𝓘_{Δ_f}`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Elliptic

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The ideal sheaf `𝓘_{Δ_f}` of the diagonal** (GL26 §11), placed in degree zero: the kernel of
the structure map `Δ_f^♯ : 𝒪_{Y ×_X Y} ⟶ (Δ_f)_*𝒪_Y` (`structureMap`). -/
abbrev idealSheaf {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) : D B S hS (pullback f f) :=
  (DerivedCategory.singleFunctor _ 0).obj (kernel (structureMap (pullback.diagonal f)))

/-- **Relative perfectness is invariant under isomorphisms** (Definition 4.1,
`def:relative_perf_stacks`). -/
theorem isRelativelyPerfect_of_iso {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    {E E' : D B S hS Y} (e : E ≅ E') (hE : IsRelativelyPerfect f E) : IsRelativelyPerfect f E' := by
  have : (Dqc Y).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y
  exact ⟨(Dqc Y).prop_of_iso e hE.1, fun A hA => Perfectness.dbqc_of_iso
    (((tensor Y).flip.obj ((pull f).obj A)).mapIso e) (hE.2 A hA)⟩

/-- **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`) for the ideal sheaf: for `f : Y ⟶ X`
proper and flat, `𝓘_{Δ_f}` is relatively perfect for both projections `Y ×_X Y ⟶ Y`.  From
`isRelativelyPerfect_fst_snd_diagCone` (for `C_f`), the shift `𝓘 ≅ C_f[-1]` and
`nonempty_diagIdeal_iso`.

Source statement: "Let $f\colon Y \to X$ be a proper flat morphism of algebraic spaces with $Y$
quasi-compact and quasi-separated. Denote by $C_f$ the cone of the unit
$\mathcal{O}_{Y \times_{X} Y} \to \mathbf{R} (\Delta_f)_\ast \mathcal{O}_{Y}$ where
$\Delta_f\colon Y \to Y \times_{X} Y$ is the diagonal. Set $p,q\colon Y \times_{X} Y \to Y$ the
canonical morphisms. Then $C_f$ is relatively perfect for $p$ and $q$."  This is the form for
`𝓘_{Δ_f} = C_f[-1]`; it holds without `Y` quasi-compact and quasi-separated. -/
@[paper GL26 "lem:ideal_sheaf_relatively_perfect" "for the ideal sheaf"]
theorem isRelativelyPerfect_fst_snd_idealSheaf {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsRelativelyPerfect (pullback.fst f f) (idealSheaf f) ∧
      IsRelativelyPerfect (pullback.snd f f) (idealSheaf f) := by
  obtain ⟨e⟩ := nonempty_diagIdeal_iso f hf
  have h := isRelativelyPerfect_fst_snd_diagCone f hf hfl
  exact ⟨isRelativelyPerfect_of_iso _ e (isRelativelyPerfect_shift _ h.1 (-1)),
    isRelativelyPerfect_of_iso _ e (isRelativelyPerfect_shift _ h.2 (-1))⟩

/-- **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`) for the ideal sheaf: for
`f : Y ⟶ X` proper and flat and any `t : T ⟶ X`, `L(t')^*𝓘_{Δ_f} ≅ 𝓘_{Δ_{f'}}` with
`f' : Y ×_X T ⟶ T`.  From `nonempty_baseChangeKernel_diagIdeal_iso` (for `diagIdeal`) and
`nonempty_diagIdeal_iso` for `f` and for `f'` (proper by base change).

Source statement: "Let $X$ be an algebraic space. Let $t\colon T\to X$ be a morphism of algebraic
spaces and $f\colon Y \to X$ a proper flat morphism of algebraic spaces. Denote by
$\mathcal{I}_{\Delta_f}$ (resp. $\mathcal{I}_{\Delta_f^\prime}$) the ideal sheaf of the diagonal
morphism $\Delta_f\colon Y \to Y \times_X Y$ (resp.
$\Delta_{f^\prime}\colon Y \times_X T \to Y \times_X Y\times_X T$). Then
$\mathbf{L}(t^\prime)^\ast \mathcal{I}_{\Delta_f}\cong \mathcal{I}_{\Delta_f^\prime}$ where
$t^\prime\colon Y \times_X Y\times_X T \to Y \times_X Y$ is the canonical morphism." -/
@[paper GL26 "prop:derived_pullback_ideal_sheaf"]
theorem nonempty_baseChangeKernel_idealSheaf_iso
    {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (baseChangeKernel f f t (idealSheaf f) ≅ idealSheaf (pullback.snd f t)) := by
  have hf' : IsProperHom (pullback.snd f t) :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f t) hf
  obtain ⟨e⟩ := nonempty_diagIdeal_iso f hf
  obtain ⟨e'⟩ := nonempty_diagIdeal_iso (pullback.snd f t) hf'
  obtain ⟨κ⟩ := nonempty_baseChangeKernel_diagIdeal_iso f t hf hfl
  exact ⟨(pull (cubeMap f f t)).mapIso e.symm ≪≫ κ ≪≫ e'⟩

/-- **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`): for every elliptic `X`-fibration
`f : Y ⟶ X`, `Φ_{𝓘_{Δ_f}}` induces an autoequivalence of `D^b_coh(Y)`, with `𝓘_{Δ_f}` the ideal
sheaf of the diagonal `Δ_f`, in degree zero (`idealSheaf f`).

Source statement: Let $f\colon Y \to X$ be an elliptic $X$-fibration. Then
$\Phi_{\mathcal{I}_{\Delta_f}}$ induces an autoequivalence of $D^b_{\operatorname{coh}}(Y)$ where
$\mathcal{I}_{\Delta_f}$ is the ideal sheaf of the diagonal $\Delta_f\colon Y \to Y \times_X Y$.

An elliptic `X`-fibration is `IsEllipticFibration` (Reminder 11.2).  "Induces an autoequivalence of
`D^b_coh(Y)`" is `IsEquivalenceOn (DbCoh Y) (DbCoh Y) Φ`: `Φ` maps `D^b_coh(Y)` into itself and the
induced functor is an equivalence.  From `isEquivalenceOn_transformOver_diagIdeal` (for
`diagIdeal f = C_f[-1]`) and `nonempty_diagIdeal_iso`. -/
@[paper GL26 "thm:elliptic_fibration_autoequivalence"]
theorem isEquivalenceOn_transformOver_idealSheaf
    (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEllipticFibration hZ f) :
    IsEquivalenceOn (DbCoh Y) (DbCoh Y) (transformOver f f (idealSheaf f)) :=
  isEquivalenceOn_transformOver_of_iso f f (nonempty_diagIdeal_iso f hf.isProper).some
    (isEquivalenceOn_transformOver_diagIdeal hZ f hf)

end RelativeFM.Spaces.Elliptic
