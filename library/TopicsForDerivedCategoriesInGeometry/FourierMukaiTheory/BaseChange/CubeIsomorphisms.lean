/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import Preliminaries.Categories.Adjunction.CounitMatesComposition
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions

/-!
# GL26 Lemmas 6.11 and 10.1 over algebraic spaces

The statements are those of
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/BaseChange/Cube.lean`. GL26 Lemma
6.11 is
`BaseChange.isIso_alpha_app_of_isFlat`, in that file.

The proofs use AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`
(Stacks 0D6D), `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`
(Stacks 0A1K, 08IR), `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` (Stacks 08IR),
`torIndependent_of_isFlat_left`, `TorIndependent.symm` and
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap` (Stacks 08IN).

## Main definitions

* `IsFMCubeSetup`: the cube of fibre products for `t : T ⟶ S` and proper flat `f₁`, `f₂`, with
  Noetherian `T` and `S` (Setup 2.20).

## Main results

* `flatBaseChangePulled`: Stacks 08IR, flat base change with the pulled morphism flat.
* `flatBaseChangeLeftQc_of_isFlat`: Flat base change on `D_qc` for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`.
* `isIso_beta_app_of_isFlat`: `β^K` is invertible on `D_qc` for `f'₂` flat and `t₁`, `t'`
  quasi-compact and quasi-separated (the general form of GL26 Lemma 10.1).
* `isIso_beta_app_of_qcqs`: `β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` is an isomorphism on
  `D_qc`, if the projection `Y₁ ×_S Y₂ ⟶ Y₁` is flat and the other projections and `t₁`, `t₂`, `t'`
  are quasi-compact and quasi-separated (Lemma 10.1).

## References

* [GL26] Lemmas 6.11 and 10.1, Setup 2.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08IR, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.BaseChange.FMCube

namespace DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08IR, flat base change with the pulled morphism flat**: for a cartesian
square `g' ≫ f = f' ≫ g` with `f` quasi-compact and quasi-separated and `g` flat, the base change
map `Lg^* Rf_* E ⟶ Rf'_* Lg'^* E` is invertible for `E ∈ D_qc(X)`.  The statement is that of
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat` with the flatness moved
from `f` to `g`.  AxiomMath: `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` (08IR), with
the square Tor-independent by `torIndependent_of_isFlat_left` (for `g`) and `TorIndependent.symm`.
-/
theorem flatBaseChangePulled {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgfl : IsFlat B S hS g.hom) (E : AlgebraicSpace.D B S hS X) (hE : AlgebraicSpace.Dqc X E) :
    IsIso (DCAG.CategoryTheory.BaseChange.map (AlgebraicSpace.pullPushAdj f)
      (AlgebraicSpace.pullPushAdj f') (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
      (smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
        eqToIso (congrArg (fun f ↦ AlgebraicSpace.pull f) sq.w)) E) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS (sq := sq) (hfqc := hfqc)
    (hfqs := hfqs) (hTor := (torIndependent_of_isFlat_left g f hgfl).symm) (E := E) (hE := hE)

variable {B S hS}

/-- **Flat base change on `D_qc` for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`**, proved: if
`f'₂ : Y₁₂ ⟶ Y₁` is flat and `t₁ : Y₁T ⟶ Y₁` is quasi-compact and quasi-separated, then
`θ₁ : L(f'₂)^* R(t₁)_* E ⟶ R t'_* L(g'₂)^* E` is invertible for every `E ∈ D_qc(Y₁T)`
(`flatBaseChangePulled` with `theta_app_eq_baseChangeMap`).  This is the hypothesis `h` of
`BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc`. -/
theorem flatBaseChangeLeftQc_of_isFlat (C : FMCube (AlgebraicSpaces B S hS))
    (hfl : IsFlat B S hS C.f'₂.hom) (hqc : IsQuasiCompact B S hS C.t₁.hom)
    (hqs : IsQuasiSeparated B S hS C.t₁.hom) :
    ∀ E : AlgebraicSpace.D B S hS C.Y₁T, AlgebraicSpace.Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E) := fun E hE ↦
  (congrArg IsIso (theta_app_eq_baseChangeMap C.sq₁ C.isPullback₁.flip.w
    E)).mpr (flatBaseChangePulled B S hS C.isPullback₁.flip hqc hqs hfl E hE)

/-- **Setup 2.20** (`setup:fm_cube_pullback`) for algebraic spaces: a cube `C` of fibre products
of algebraic spaces (`FMCube`, the diagram `diag:fm_cube_pullback`) in which `t : T ⟶ S` is a
morphism of Noetherian algebraic spaces and `f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S` are proper and flat.
The results stated in this setup take the properties of the cube that their proofs use (for
instance `BaseChange.isIso_alpha_app_of_isFlat`: `f'₁` flat, quasi-compact and
quasi-separated), which follow from these by base change.

Source statement: Let $t\colon T \to S$ be a morphism of Noetherian algebraic spaces. Suppose
$f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ are proper flat morphisms of algebraic spaces.
Consider the commutative diagram \begin{equation} \begin{tikzcd} {Y_1\times_S Y_2\times_S T} &&
{Y_2\times_S T} && \\ & {Y_1\times_{S} T} &&& {T} \\ {Y_1\times_{S} Y_2} && {Y_2} \\ & {Y_1} &&& {S}
\arrow["{q_2}"', from=1-1, to=1-3] \arrow["{q_1}"', from=1-1, to=2-2] \arrow["{t^\prime}"',
from=1-1, to=3-1] \arrow["{g_2}", from=1-3, to=2-5] \arrow["t", from=2-5, to=4-5] \arrow["{p_1}"',
from=3-1, to=4-2] \arrow["{f_2}", from=3-3, to=4-5] \arrow["{f_1}"', from=4-2, to=4-5]
\arrow["{t_2}"'{pos=0.8}, dashed,from=1-3, to=3-3] \arrow["{g_1}", from=2-2, to=2-5]
\arrow["{p_2}"{pos=0.3}, dashed, from=3-1, to=3-3] \arrow["{t_1}"{pos=0.7}, from=2-2, to=4-2]
\end{tikzcd} \end{equation} obtained by base change along $t$. -/
@[paper GL26 "setup:fm_cube_pullback"]
structure IsFMCubeSetup (C : FMCube (AlgebraicSpaces B S hS)) :
    Prop where
  /-- `T` is Noetherian. -/
  isNoetherianSpace_T : DCAG.AlgebraicSpace.IsNoetherianSpace C.T
  /-- `S` is Noetherian. -/
  isNoetherianSpace_S₀ : DCAG.AlgebraicSpace.IsNoetherianSpace C.S₀
  /-- `f₁` is proper. -/
  isProperHom_f₁ : DCAG.AlgebraicSpace.IsProperHom C.f₁
  /-- `f₁` is flat. -/
  isFlatHom_f₁ : DCAG.AlgebraicSpace.IsFlatHom C.f₁
  /-- `f₂` is proper. -/
  isProperHom_f₂ : DCAG.AlgebraicSpace.IsProperHom C.f₂
  /-- `f₂` is flat. -/
  isFlatHom_f₂ : DCAG.AlgebraicSpace.IsFlatHom C.f₂

/-- **`β^K` is invertible on `D_qc`** (the general form of GL26 Lemma 10.1): in a cube of algebraic
spaces (`FMCube`) with `f'₂ : Y₁ ×_S Y₂ ⟶ Y₁` flat, `t₁ : Y₁ ×_S T ⟶ Y₁` and
`t' : Y₁ ×_S Y₂ ×_S T ⟶ Y₁ ×_S Y₂` quasi-compact and quasi-separated, for `K ∈ D_qc(Y₁ ×_S Y₂)` the
natural transformation `β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` is invertible at every object
of `D_qc(Y₁ ×_S T)`.  The proof uses `BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc` and
`flatBaseChangeLeftQc_of_isFlat`.  The functors are defined on the whole derived
categories, so only `f'₂` flat and `t₁`, `t'` quasi-compact and quasi-separated are needed. -/
@[paper GL26 "lem:fm_cube_pullback_natural_isomorphism"
  "p₂, q₂, t₂ not assumed quasi-compact quasi-separated"]
theorem isIso_beta_app_of_isFlat (C : FMCube (AlgebraicSpaces B S hS))
    (hfl : IsFlat B S hS C.f'₂.hom) (ht₁qc : IsQuasiCompact B S hS C.t₁.hom)
    (ht₁qs : IsQuasiSeparated B S hS C.t₁.hom) (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) {K : AlgebraicSpace.D B S hS C.Y₁₂}
    (hK : AlgebraicSpace.Dqc C.Y₁₂ K) :
    ∀ E : AlgebraicSpace.D B S hS C.Y₁T, AlgebraicSpace.Dqc C.Y₁T E →
      IsIso ((C.beta (tensorPullPushData B S hS) K).app E) :=
  DCAG.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc C
    (flatBaseChangeLeftQc_of_isFlat C hfl ht₁qc ht₁qs) hqc hqs hK

/-- **GL26 Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`): let `t : T ⟶ S`,
`f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S` be morphisms of algebraic spaces and `C` the commutative diagram
obtained by base change along `t` (`FMCube`), with `p₁ = f'₂` flat and `p₂ = f'₁`, `q₂ = g'₁`, `t₁`,
`t₂`, `t'` quasi-compact and quasi-separated.  For `K ∈ D_qc(Y₁ ×_S Y₂)` there is a natural
isomorphism `β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` on `D_qc`: `β^K` is invertible at every
object of `D_qc(Y₁ ×_S T)`.  The case of `isIso_beta_app_of_isFlat`.

Source statement: Let $t\colon T \to S$, $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be
morphisms of algebraic spaces. Consider the commutative diagram \eqref{diag:fm_cube_pullback}
obtained by base change along $t$. Suppose $p_1$ is flat, and $p_2$, $q_2$, $t_1$, $t_2$ and
$t^\prime$ are quasi-compact and quasi-separated. Here $\Phi_K$ and $\Phi_{\mathbf{L}(t^\prime)^\ast
K}$ are given by the formula of the introduction. Let $K\in D_{\operatorname{qc}}(Y_1\times_{S}
Y_2)$. Then on $D_{\operatorname{qc}}$ there is a natural isomorphism \begin{displaymath}
\beta^K\colon \Phi_K \circ \mathbf{R}(t_1)_\ast \to \mathbf{R}(t_2)_\ast \circ
\Phi_{\mathbf{L}(t^\prime)^\ast K}. \end{displaymath} -/
@[paper GL26 "lem:fm_cube_pullback_natural_isomorphism"]
theorem isIso_beta_app_of_qcqs (C : FMCube (AlgebraicSpaces B S hS))
    (hfl : IsFlat B S hS C.f'₂.hom) (_hp₂qc : IsQuasiCompact B S hS C.f'₁.hom)
    (_hp₂qs : IsQuasiSeparated B S hS C.f'₁.hom) (_hq₂qc : IsQuasiCompact B S hS C.g'₁.hom)
    (_hq₂qs : IsQuasiSeparated B S hS C.g'₁.hom) (ht₁qc : IsQuasiCompact B S hS C.t₁.hom)
    (ht₁qs : IsQuasiSeparated B S hS C.t₁.hom) (_ht₂qc : IsQuasiCompact B S hS C.t₂.hom)
    (_ht₂qs : IsQuasiSeparated B S hS C.t₂.hom) (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) {K : AlgebraicSpace.D B S hS C.Y₁₂}
    (hK : AlgebraicSpace.Dqc C.Y₁₂ K) :
    ∀ E : AlgebraicSpace.D B S hS C.Y₁T, AlgebraicSpace.Dqc C.Y₁T E →
      IsIso ((C.beta (tensorPullPushData B S hS) K).app E) :=
  isIso_beta_app_of_isFlat C hfl ht₁qc ht₁qs hqc hqs hK

end DCAG.BaseChange

#print axioms DCAG.BaseChange.isIso_alpha_app_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc
#print axioms DCAG.BaseChange.flatBaseChangePulled
#print axioms DCAG.BaseChange.flatBaseChangeLeftQc_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_isFlat
#print axioms DCAG.BaseChange.isIso_beta_app_of_qcqs
