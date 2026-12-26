/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Mates.BaseChange
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Integral transforms and base change in the Fourier--Mukai cube (GL26 §6, §10)

E. Guisado Villalgordo and P. Lank, *Relative Fourier--Mukai theory for algebraic spaces* (GL26):

* **Setup 2.20** (`setup:fm_cube_pullback`): `FMCube`;
* **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`): `FMCube.alpha`,
  `FMCube.nonempty_alphaIso`, the natural isomorphism `α^K : L t₂^* ∘ Φ_K ≅ Φ_{L(t')^*K} ∘ L t₁^*`;
* **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`): `FMCube.beta`,
  `FMCube.nonempty_betaIso`, the natural isomorphism `β^K : Φ_K ∘ R(t₁)_* ≅ R(t₂)_* ∘ Φ_{L(t')^*K}`;
* **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`):
  `FMCube.counitSquare_alpha_beta`, `FMCube.mateEquiv_alpha_eq_beta`,
  `β^K` is the (right) mate of `α^K` under the square with horizontal sides `Φ_K`,
  `Φ_{L(t')^*K}` and vertical adjunctions `L t₁^* ⊣ R(t₁)_*`, `L t₂^* ⊣ R(t₂)_*`
  (equivalently, `α^K` is the left mate of `β^K`: `mateEquiv_symm_beta_eq_alpha`).

## Setting (six-functor form)

The categories `D_qc(-)`, the functors `L(-)^*`, `R(-)_*` and their pseudofunctoriality are a
`PullPushData` (`FourierMukai/CategoricalPreliminaries/Defs.lean`, the abstract setting of GL26
§7.2), extended in `TensorPullPushData` by a bifunctor `⊗` on each `D_qc(X)` and the monoidality
isomorphism `L f^*(A ⊗ B) ≅ L f^*A ⊗ L f^*B`, natural in both variables.  The integral transform is
`Φ_K = R(p₂)_* (L(p₁)^*(-) ⊗ K)`, `TensorPullPushData.transform`, as in [GL26].

`FMCube` is the diagram of Setup 2.20 in the category of spaces: the four fibre products are
`IsPullback` squares, as are the two faces of the cube used in the proofs.

## What the proofs use

The proofs use four facts:

* pseudofunctoriality: the data and axioms of `PullPushData`;
* monoidality of derived pullback: the field `TensorPullPushData.pullTensor`;
* flat base change (Stacks 08IR, Tor-independent base change; the squares are Tor-independent
  because `f'₁`, `f'₂` are flat): the `Prop`s `FMCube.FlatBaseChangeLeft`,
  `FMCube.FlatBaseChangeRight`, invertibility of the base change map `θ_□` of GL26
  Lemma-Definition 7.13 (`PullPushData.theta`) for the two faces;
* the projection formula (Stacks 08EU for schemes, 08IN for algebraic spaces): the `Prop`
  `FMCube.ProjectionFormula`, invertibility of the projection map
  `R t'_* E ⊗ K ⟶ R t'_*(E ⊗ L t'^* K)`, defined (as in Stacks) as the adjoint of
  `L t'^*(R t'_*E ⊗ K) ≅ L t'^*R t'_*E ⊗ L t'^*K ⟶ E ⊗ L t'^*K`, i.e. as the mate of
  monoidality (`TensorPullPushData.projMap`).

Lemma 6.11 uses only `FlatBaseChangeRight`; Lemma 10.1 uses `FlatBaseChangeLeft` and
`ProjectionFormula`.  Lemma 10.2 uses neither flat base change nor the projection formula: it holds
for the underlying natural transformations.  Condition (2) of Lemma 7.4, a square with the
counits of `L t_i^* ⊣ R(t_i)_*`, is the pasting of six faces at each object (`pasting_faces`):
`face_A`, `face_B`, naturality of the base change map `θ₂`; `face_C`, naturality of monoidality;
`face_D`, the definition of the projection map; `face_E`, `face_F`, the definition of the base
change maps `θ₂`, `θ₁` (Lemma-Definition 7.13).

## Rendering

* Six-functor form: the categories and functors are parameters; the hypotheses "Noetherian",
  "proper", "flat" of Setup 2.20 enter only through the hypotheses above.  The tensor product is an
  arbitrary bifunctor (no associativity or unit constraints are needed) and monoidality is natural
  in both variables, as in [GL26].
* Mathlib composes functors diagrammatically: `Φ_K ⋙ L t₂^*` is `L t₂^* ∘ Φ_K` in the usual order.
* `α^K` and `β^K` are written as pastings (`TwoSquare.hComp`, `TwoSquare.vComp`) of three
  isomorphisms.

## Non-vacuity

`constTensorPullPushData` (constant categories, identity functors, an arbitrary bifunctor) with the
all-identity cube `constFMCube` satisfies all three hypotheses (`constFMCube_flatBaseChangeLeft`,
`constFMCube_flatBaseChangeRight`, `constFMCube_projectionFormula`); a concrete instance with
`C = Type` and the cartesian product is given at the end.
-/

@[expose] public section

namespace FourierMukai.BaseChange

namespace FMCube

open CategoryTheory CategoryTheory.Functor FourierMukai.CategoricalPreliminaries

universe v u v₁ u₁

set_option linter.checkUnivs false in
/-- `PullPushData` (`D_qc(-)`, `L(-)^*`, `R(-)_*`, pseudofunctoriality, `L f^* ⊣ R f_*`) together
with the derived tensor product `⊗^L` on every `D_qc(X)` (as a bifunctor) and the monoidality
isomorphism of derived pullback `L f^*(A ⊗ B) ≅ L f^*A ⊗ L f^*B`, natural in `A` and `B`
(Stacks 07A4; for algebraic spaces the same statement on the small étale site). -/
structure TensorPullPushData (S : Type u) [Category.{v} S] extends
    PullPushData.{v, u, v₁, u₁} S where
  /-- The derived tensor product on `obj X`, curried: `(tensor X).obj A).obj B = A ⊗ B`. -/
  tensor (X : S) : obj X ⥤ obj X ⥤ obj X
  /-- Monoidality of derived pullback: `L f^*(A ⊗ B) ≅ L f^*A ⊗ L f^*B`, natural in `A`, `B`. -/
  pullTensor {X Y : S} (f : X ⟶ Y) :
    tensor Y ⋙ (whiskeringRight _ _ _).obj (pull f) ≅
      pull f ⋙ tensor X ⋙ (whiskeringLeft _ _ _).obj (pull f)

namespace TensorPullPushData

variable {S : Type u} [Category.{v} S] (P : TensorPullPushData.{v, u, v₁, u₁} S)

/-- `- ⊗ K` on `obj X`. -/
abbrev tensorRight (X : S) (K : P.obj X) : P.obj X ⥤ P.obj X := (P.tensor X).flip.obj K

/-- Monoidality with the second factor fixed:
`L f^*(- ⊗ K) ≅ L f^*(-) ⊗ L f^*K`, a 2-square with vertical sides `L f^*`. -/
def pullTensorRight {X Y : S} (f : X ⟶ Y) (K : P.obj Y) :
    P.tensorRight Y K ⋙ P.pull f ≅ P.pull f ⋙ P.tensorRight X ((P.pull f).obj K) :=
  NatIso.ofComponents (fun A => ((P.pullTensor f).app A).app K) (by
    intro A A' g
    exact congr_app ((P.pullTensor f).hom.naturality g) K)

/-- The projection map `R f_* E ⊗ K ⟶ R f_*(E ⊗ L f^*K)` (Stacks 08EU, 08IN): by definition the
mate of the monoidality isomorphism `pullTensorRight f K` under `L f^* ⊣ R f_*` on both sides,
i.e. the adjoint of `L f^*(R f_*E ⊗ K) ≅ L f^*R f_*E ⊗ L f^*K ⟶ E ⊗ L f^*K`. -/
def projMap {X Y : S} (f : X ⟶ Y) (K : P.obj Y) :
    P.push f ⋙ P.tensorRight Y K ⟶ P.tensorRight X ((P.pull f).obj K) ⋙ P.push f :=
  mateEquiv (P.adj f) (P.adj f) (P.pullTensorRight f K).hom

/-- The integral transform `Φ_K(E) = R(p₂)_*(L(p₁)^*E ⊗^L K)` with kernel `K` on `X`, for
`p₁ : X ⟶ Y₁`, `p₂ : X ⟶ Y₂` (GL26 Setup 2.20, with `p₁ = f'₂`, `p₂ = f'₁`). -/
abbrev transform {X Y₁ Y₂ : S} (p₁ : X ⟶ Y₁) (p₂ : X ⟶ Y₂) (K : P.obj X) :
    P.obj Y₁ ⥤ P.obj Y₂ :=
  P.pull p₁ ⋙ P.tensorRight X K ⋙ P.push p₂

end TensorPullPushData

/-- **Setup 2.20** (`setup:fm_cube_pullback`), the diagram in the category of spaces: a base `S₀`,
`t : T ⟶ S₀`, `f₁ : Y₁ ⟶ S₀`, `f₂ : Y₂ ⟶ S₀`, the fibre products `Y₁₂ = Y₁ ×_{S₀} Y₂` (projections
`f'₂ : Y₁₂ ⟶ Y₁`, `f'₁ : Y₁₂ ⟶ Y₂`), `Y₁T = Y₁ ×_{S₀} T` (`t₁`, `g₁`), `Y₂T = Y₂ ×_{S₀} T` (`t₂`,
`g₂`), and `Y₁₂T = Y₁ ×_{S₀} Y₂ ×_{S₀} T` with `t' : Y₁₂T ⟶ Y₁₂`, `g'₂ : Y₁₂T ⟶ Y₁T`,
`g'₁ : Y₁₂T ⟶ Y₂T`.  The faces `sq₁` (`Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`) and `sq₂` (`Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`)
are the squares used in the proofs.  "Noetherian", "proper", "flat" are not recorded here: they
enter through the hypotheses `FlatBaseChangeLeft`, `FlatBaseChangeRight`, `ProjectionFormula`. -/
structure _root_.FourierMukai.BaseChange.FMCube (S : Type u) [Category.{v} S] where
  /-- The base `S`. -/
  S₀ : S
  /-- The base change `T`. -/
  T : S
  /-- `Y₁`. -/
  Y₁ : S
  /-- `Y₂`. -/
  Y₂ : S
  /-- `Y₁ ×_S Y₂`. -/
  Y₁₂ : S
  /-- `Y₁ ×_S T`. -/
  Y₁T : S
  /-- `Y₂ ×_S T`. -/
  Y₂T : S
  /-- `Y₁ ×_S Y₂ ×_S T`. -/
  Y₁₂T : S
  /-- The base change morphism `T ⟶ S₀`. -/
  t : T ⟶ S₀
  /-- The structure morphism of `Y₁` over the base. -/
  f₁ : Y₁ ⟶ S₀
  /-- The structure morphism of `Y₂` over the base. -/
  f₂ : Y₂ ⟶ S₀
  /-- The projection `Y₁ ×_S Y₂ ⟶ Y₂`, the base change of `f₁` along `f₂`. -/
  f'₁ : Y₁₂ ⟶ Y₂
  /-- The projection `Y₁ ×_S Y₂ ⟶ Y₁`, the base change of `f₂` along `f₁`. -/
  f'₂ : Y₁₂ ⟶ Y₁
  /-- The projection `Y₁ ×_S T ⟶ Y₁`, the base change of `t` along `f₁`. -/
  t₁ : Y₁T ⟶ Y₁
  /-- The projection `Y₂ ×_S T ⟶ Y₂`, the base change of `t` along `f₂`. -/
  t₂ : Y₂T ⟶ Y₂
  /-- The projection `Y₁ ×_S Y₂ ×_S T ⟶ Y₁ ×_S Y₂`, the base change of `t₁` along `f'₂` and of `t₂`
  along `f'₁`. -/
  t' : Y₁₂T ⟶ Y₁₂
  /-- The projection `Y₁ ×_S T ⟶ T`, the base change of `f₁` along `t`. -/
  g₁ : Y₁T ⟶ T
  /-- The projection `Y₂ ×_S T ⟶ T`, the base change of `f₂` along `t`. -/
  g₂ : Y₂T ⟶ T
  /-- The projection `Y₁ ×_S Y₂ ×_S T ⟶ Y₂ ×_S T`, the base change of `f'₁` along `t₂`. -/
  g'₁ : Y₁₂T ⟶ Y₂T
  /-- The projection `Y₁ ×_S Y₂ ×_S T ⟶ Y₁ ×_S T`, the base change of `f'₂` along `t₁`. -/
  g'₂ : Y₁₂T ⟶ Y₁T
  /-- `Y₁₂ = Y₁ ×_S Y₂`. -/
  isPullback_Y₁₂ : IsPullback f'₂ f'₁ f₁ f₂
  /-- `Y₁T = Y₁ ×_S T`. -/
  isPullback_Y₁T : IsPullback t₁ g₁ f₁ t
  /-- `Y₂T = Y₂ ×_S T`. -/
  isPullback_Y₂T : IsPullback t₂ g₂ f₂ t
  /-- The face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`. -/
  isPullback₁ : IsPullback t' g'₂ f'₂ t₁
  /-- The face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`. -/
  isPullback₂ : IsPullback t' g'₁ f'₁ t₂
  /-- The two maps `Y₁₂T ⟶ T` agree. -/
  comm_T : g'₂ ≫ g₁ = g'₁ ≫ g₂

variable {S : Type u} [Category.{v} S] {P : TensorPullPushData.{v, u, v₁, u₁} S} (C : FMCube S)

/-- The face `sq₁`, oriented as in GL26 Lemma-Definition 7.13 with `p = t₁`, `q = f'₂`:
its base change map is `θ₁ : L(f'₂)^* R(t₁)_* ⟶ R t'_* L(g'₂)^*`. -/
lemma sq₁ : CommSq C.t' C.g'₂ C.f'₂ C.t₁ := C.isPullback₁.toCommSq

/-- The face `sq₂`, oriented with `p = f'₁`, `q = t₂`: its base change map is
`θ₂ : L t₂^* R(f'₁)_* ⟶ R(g'₁)_* L t'^*`. -/
lemma sq₂ : CommSq C.g'₁ C.t' C.t₂ C.f'₁ := C.isPullback₂.toCommSq.flip

variable (P)

/-- `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)`. -/
abbrev Φ (K : P.obj C.Y₁₂) : P.obj C.Y₁ ⥤ P.obj C.Y₂ := P.transform C.f'₂ C.f'₁ K

/-- `Φ_{L(t')^*K} : D_qc(Y₁ ×_S T) ⥤ D_qc(Y₂ ×_S T)`. -/
abbrev ΦT (K : P.obj C.Y₁₂) : P.obj C.Y₁T ⥤ P.obj C.Y₂T :=
  P.transform C.g'₂ C.g'₁ ((P.pull C.t').obj K)

/-- **Flat base change** (Stacks 08IR) for the face `sq₁`: `L(f'₂)^* R(t₁)_* ⟶ R t'_* L(g'₂)^*`
is invertible.  The square is Tor-independent since `f'₂` is flat. -/
def FlatBaseChangeLeft : Prop := IsIso (P.theta C.sq₁)

/-- **Flat base change** (Stacks 08IR) for the face `sq₂`: `L t₂^* R(f'₁)_* ⟶ R(g'₁)_* L t'^*`
is invertible.  The square is Tor-independent since `f'₁` is flat. -/
def FlatBaseChangeRight : Prop := IsIso (P.theta C.sq₂)

/-- **Projection formula** (Stacks 08EU, 08IN) for `t'`: for every `K`, the projection map
`R t'_* E ⊗ K ⟶ R t'_*(E ⊗ L t'^*K)` is invertible. -/
def ProjectionFormula : Prop := ∀ K : P.obj C.Y₁₂, IsIso (P.projMap C.t' K)

/-- The 2-cell `α^K : L t₂^* ∘ Φ_K ⟶ Φ_{L(t')^*K} ∘ L t₁^*` of **Lemma 6.11**
(`lem:fm_cube_flat_base_change_natural_isomorphism`): the pasting of flat base change `θ₂` for
`sq₂`, monoidality of `L t'^*`, and the pseudofunctoriality isomorphism
`λ_{sq₁} : L t'^* L(f'₂)^* ≅ L(g'₂)^* L t₁^*`. -/
def alpha (K : P.obj C.Y₁₂) : C.Φ P K ⋙ P.pull C.t₂ ⟶ P.pull C.t₁ ⋙ C.ΦT P K :=
  TwoSquare.hComp (P.lam C.sq₁).hom
    (TwoSquare.hComp (P.pullTensorRight C.t' K).hom (P.theta C.sq₂))

/-- The 2-cell `β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` of **Lemma 10.1**
(`lem:fm_cube_pullback_natural_isomorphism`): the pasting of flat base change `θ₁` for `sq₁`, the
projection map for `t'`, and the pseudofunctoriality isomorphism
`ρ_{sq₂} : R(f'₁)_* R t'_* ≅ R(t₂)_* R(g'₁)_*`. -/
def beta (K : P.obj C.Y₁₂) : P.push C.t₁ ⋙ C.Φ P K ⟶ C.ΦT P K ⋙ P.push C.t₂ :=
  TwoSquare.vComp (P.theta C.sq₁)
    (TwoSquare.vComp (P.projMap C.t' K) (P.rho C.sq₂).hom)

/-- The components of `α^K`: flat base change, then monoidality and pseudofunctoriality. -/
theorem alpha_app (K : P.obj C.Y₁₂) (E : P.obj C.Y₁) :
    (C.alpha P K).app E =
      (P.theta C.sq₂).app ((P.tensorRight C.Y₁₂ K).obj ((P.pull C.f'₂).obj E)) ≫
        (P.push C.g'₁).map ((P.pullTensorRight C.t' K).hom.app ((P.pull C.f'₂).obj E) ≫
          (P.tensorRight C.Y₁₂T ((P.pull C.t').obj K)).map ((P.lam C.sq₁).hom.app E)) := by
  simp [alpha, TwoSquare.hComp]

/-- The components of `β^K`: flat base change and the projection map, then pseudofunctoriality. -/
theorem beta_app (K : P.obj C.Y₁₂) (E : P.obj C.Y₁T) :
    (C.beta P K).app E =
      (P.push C.f'₁).map ((P.tensorRight C.Y₁₂ K).map ((P.theta C.sq₁).app E) ≫
          (P.projMap C.t' K).app ((P.pull C.g'₂).obj E)) ≫
        (P.rho C.sq₂).hom.app
          ((P.tensorRight C.Y₁₂T ((P.pull C.t').obj K)).obj ((P.pull C.g'₂).obj E)) := by
  simp [beta, TwoSquare.vComp]

/-- `α^K` is invertible under flat base change for `sq₂`. -/
lemma isIso_alpha (h : C.FlatBaseChangeRight P) (K : P.obj C.Y₁₂) : IsIso (C.alpha P K) := by
  have : IsIso (P.theta C.sq₂) := h
  unfold alpha TwoSquare.hComp
  infer_instance

/-- `β^K` is invertible under flat base change for `sq₁` and the projection formula for `t'`. -/
lemma isIso_beta (h : C.FlatBaseChangeLeft P) (hp : C.ProjectionFormula P)
    (K : P.obj C.Y₁₂) : IsIso (C.beta P K) := by
  have : IsIso (P.theta C.sq₁) := h
  have : IsIso (P.projMap C.t' K) := hp K
  unfold beta TwoSquare.vComp
  infer_instance

/-- **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`), the isomorphism
`α^K : L t₂^* ∘ Φ_K ≅ Φ_{L(t')^*K} ∘ L t₁^*` (from flat base change for `sq₂`). -/
noncomputable def alphaIso (h : C.FlatBaseChangeRight P) (K : P.obj C.Y₁₂) :
    C.Φ P K ⋙ P.pull C.t₂ ≅ P.pull C.t₁ ⋙ C.ΦT P K :=
  haveI := C.isIso_alpha P h K
  asIso (C.alpha P K)

/-- **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`), the isomorphism
`β^K : Φ_K ∘ R(t₁)_* ≅ R(t₂)_* ∘ Φ_{L(t')^*K}` (from flat base change for `sq₁`, projection formula
for `t'`). -/
noncomputable def betaIso (h : C.FlatBaseChangeLeft P) (hp : C.ProjectionFormula P)
    (K : P.obj C.Y₁₂) : P.push C.t₁ ⋙ C.Φ P K ≅ C.ΦT P K ⋙ P.push C.t₂ :=
  haveI := C.isIso_beta P h hp K
  asIso (C.beta P K)

/-- **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`): in the situation of Setup
2.20, for every `K ∈ D_qc(Y₁ ×_S Y₂)` there is a natural isomorphism
`L t₂^* ∘ Φ_K ≅ Φ_{L(t')^*K} ∘ L t₁^*` (namely `alphaIso`).  The proof uses flat base change (Stacks
08IR) for the face `Y₁₂T = Y₁₂ ×_{Y₂} Y₂T`. -/
theorem nonempty_alphaIso (h : C.FlatBaseChangeRight P) (K : P.obj C.Y₁₂) :
    Nonempty (C.Φ P K ⋙ P.pull C.t₂ ≅ P.pull C.t₁ ⋙ C.ΦT P K) :=
  ⟨C.alphaIso P h K⟩

/-- **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`): in the situation of Setup 2.20, for
every `K ∈ D_qc(Y₁ ×_S Y₂)` there is a natural isomorphism `Φ_K ∘ R(t₁)_* ≅ R(t₂)_* ∘ Φ_{L(t')^*K}`
(namely `betaIso`).  The proof uses flat base change (Stacks 08IR) for the face
`Y₁₂T = Y₁₂ ×_{Y₁} Y₁T` and the projection formula (Stacks 08EU, 08IN) for `t'`. -/
theorem nonempty_betaIso (h : C.FlatBaseChangeLeft P) (hp : C.ProjectionFormula P)
    (K : P.obj C.Y₁₂) :
    Nonempty (P.push C.t₁ ⋙ C.Φ P K ≅ C.ΦT P K ⋙ P.push C.t₂) :=
  ⟨C.betaIso P h hp K⟩

/-- The mate of `θ₂` is the pseudofunctoriality isomorphism `ρ_{sq₂}` (Lemma 7.13). -/
lemma mateEquiv_theta_sq₂ :
    mateEquiv (P.adj C.t') (P.adj C.t₂) (P.theta C.sq₂) = (P.rho C.sq₂).hom := by
  rw [← P.thetaLeftMate_eq_theta C.sq₂]
  exact Equiv.apply_symm_apply _ _

/-! ### Lemma 10.2: the six faces -/

/-- The projection map and the counit (face (D) of the proof of Lemma 10.2): for `f : X ⟶ Y`, the
adjoint of the projection map `R f_*E ⊗ K ⟶ R f_*(E ⊗ L f^*K)` is monoidality followed by the
counit of `L f^* ⊣ R f_*`.  This is the definition of the projection map. -/
theorem _root_.FourierMukai.BaseChange.FMCube.TensorPullPushData.pull_map_projMap_app_comp_counit
    {X Y : S} (f : X ⟶ Y) (K : P.obj Y) (E : P.obj X) :
    (P.pull f).map ((P.projMap f K).app E) ≫
        (P.adj f).counit.app ((P.tensorRight X ((P.pull f).obj K)).obj E) =
      (P.pullTensorRight f K).hom.app ((P.push f).obj E) ≫
        (P.tensorRight X ((P.pull f).obj K)).map ((P.adj f).counit.app E) := by
  have h := (counitSquare_iff_app _ _ _ _).1 (((mate_eq_tfae (P.adj f) (P.adj f)
    (P.pullTensorRight f K).hom (P.projMap f K)).out 1 2).1 rfl) E
  exact h.symm

/-- Face (A): naturality of the base change map `θ₂` for `θ₁`. -/
theorem face_A (K : P.obj C.Y₁₂) (E : P.obj C.Y₁T) :
    (P.pull C.t₂).map ((P.push C.f'₁).map ((P.tensorRight _ K).map ((P.theta C.sq₁).app E))) ≫
        (P.theta C.sq₂).app ((P.tensorRight _ K).obj ((P.push C.t').obj ((P.pull C.g'₂).obj E))) =
      (P.theta C.sq₂).app ((P.tensorRight _ K).obj ((P.pull C.f'₂).obj ((P.push C.t₁).obj E))) ≫
        (P.push C.g'₁).map ((P.pull C.t').map
          ((P.tensorRight _ K).map ((P.theta C.sq₁).app E))) :=
  (P.theta C.sq₂).naturality _

/-- Face (B): naturality of the base change map `θ₂` for the projection map. -/
theorem face_B (K : P.obj C.Y₁₂) (E : P.obj C.Y₁T) :
    (P.pull C.t₂).map ((P.push C.f'₁).map
          ((P.projMap C.t' K).app ((P.pull C.g'₂).obj E))) ≫
        (P.theta C.sq₂).app ((P.push C.t').obj
          ((P.tensorRight _ ((P.pull C.t').obj K)).obj ((P.pull C.g'₂).obj E))) =
      (P.theta C.sq₂).app ((P.tensorRight _ K).obj ((P.push C.t').obj ((P.pull C.g'₂).obj E))) ≫
        (P.push C.g'₁).map ((P.pull C.t').map
          ((P.projMap C.t' K).app ((P.pull C.g'₂).obj E))) :=
  (P.theta C.sq₂).naturality _

/-- Face (C), before `R(q₂)_*` is applied: naturality of monoidality of `L(t')^*` for `θ₁`. -/
theorem face_C (K : P.obj C.Y₁₂) (E : P.obj C.Y₁T) :
    (P.pull C.t').map ((P.tensorRight _ K).map ((P.theta C.sq₁).app E)) ≫
        (P.pullTensorRight C.t' K).hom.app ((P.push C.t').obj ((P.pull C.g'₂).obj E)) =
      (P.pullTensorRight C.t' K).hom.app ((P.pull C.f'₂).obj ((P.push C.t₁).obj E)) ≫
        (P.tensorRight _ ((P.pull C.t').obj K)).map
          ((P.pull C.t').map ((P.theta C.sq₁).app E)) :=
  (P.pullTensorRight C.t' K).hom.naturality _

/-- Face (D), before `R(q₂)_*` is applied: the definition of the projection map for `t'`. -/
theorem face_D (K : P.obj C.Y₁₂) (E : P.obj C.Y₁T) :
    (P.pull C.t').map ((P.projMap C.t' K).app ((P.pull C.g'₂).obj E)) ≫
        (P.adj C.t').counit.app
          ((P.tensorRight _ ((P.pull C.t').obj K)).obj ((P.pull C.g'₂).obj E)) =
      (P.pullTensorRight C.t' K).hom.app ((P.push C.t').obj ((P.pull C.g'₂).obj E)) ≫
        (P.tensorRight _ ((P.pull C.t').obj K)).map
          ((P.adj C.t').counit.app ((P.pull C.g'₂).obj E)) :=
  P.pull_map_projMap_app_comp_counit C.t' K _

/-- Face (E), at an object `M` of `D_qc(Y₁ ×_S Y₂ ×_S T)`: the definition of the base change map
`θ₂`, with the counits of `L t₂^* ⊣ R(t₂)_*` and `L(t')^* ⊣ R(t')_*`. -/
theorem face_E (M : P.obj C.Y₁₂T) :
    (P.pull C.t₂).map ((P.rho C.sq₂).hom.app M) ≫
        (P.adj C.t₂).counit.app ((P.push C.g'₁).obj M) =
      (P.theta C.sq₂).app ((P.push C.t').obj M) ≫
        (P.push C.g'₁).map ((P.adj C.t').counit.app M) := by
  have h := (counitSquare_iff_app _ _ _ _).1 (((mate_eq_tfae (P.adj C.t') (P.adj C.t₂)
    (P.theta C.sq₂) (P.rho C.sq₂).hom).out 1 2).1 (C.mateEquiv_theta_sq₂ P)) M
  exact h.symm

/-- Face (F), before `R(q₂)_*(- ⊗ L(t')^*K)` is applied: the definition of the base change map
`θ₁`, with the counits of `L t₁^* ⊣ R(t₁)_*` and `L(t')^* ⊣ R(t')_*`. -/
theorem face_F (E : P.obj C.Y₁T) :
    (P.pull C.t').map ((P.theta C.sq₁).app E) ≫
        (P.adj C.t').counit.app ((P.pull C.g'₂).obj E) =
      (P.lam C.sq₁).hom.app ((P.push C.t₁).obj E) ≫
        (P.pull C.g'₂).map ((P.adj C.t₁).counit.app E) := by
  have h := (counitSquare_iff_app _ _ _ _).1 (((mate_eq_tfae (P.adj C.t₁) (P.adj C.t')
    (P.lam C.sq₁).hom (P.theta C.sq₁)).out 1 2).1 rfl) E
  exact h.symm

/-- The pasting of the faces (A)–(F) at an object `E`: both composites
`L t₂^*R(p₂)_*(L(p₁)^*R(t₁)_*E ⊗ K) ⟶ R(q₂)_*(L(q₁)^*E ⊗ L(t')^*K)` around the square of the proof
of Lemma 10.2 are equal. -/
theorem pasting_faces (K : P.obj C.Y₁₂) (E : P.obj C.Y₁T) :
    (P.pull C.t₂).map ((P.push C.f'₁).map ((P.tensorRight _ K).map ((P.theta C.sq₁).app E))) ≫
      (P.pull C.t₂).map ((P.push C.f'₁).map
          ((P.projMap C.t' K).app ((P.pull C.g'₂).obj E))) ≫
        (P.pull C.t₂).map ((P.rho C.sq₂).hom.app
            ((P.tensorRight _ ((P.pull C.t').obj K)).obj ((P.pull C.g'₂).obj E))) ≫
          (P.adj C.t₂).counit.app ((P.push C.g'₁).obj
            ((P.tensorRight _ ((P.pull C.t').obj K)).obj ((P.pull C.g'₂).obj E))) =
    (P.theta C.sq₂).app ((P.tensorRight _ K).obj ((P.pull C.f'₂).obj ((P.push C.t₁).obj E))) ≫
      (P.push C.g'₁).map
          ((P.pullTensorRight C.t' K).hom.app ((P.pull C.f'₂).obj ((P.push C.t₁).obj E))) ≫
        (P.push C.g'₁).map ((P.tensorRight _ ((P.pull C.t').obj K)).map
            ((P.lam C.sq₁).hom.app ((P.push C.t₁).obj E))) ≫
          (P.push C.g'₁).map ((P.tensorRight _ ((P.pull C.t').obj K)).map
            ((P.pull C.g'₂).map ((P.adj C.t₁).counit.app E))) := by
  rw [C.face_E P, reassoc_of% C.face_B P K E, reassoc_of% C.face_A P K E]
  simp only [← Functor.map_comp]
  rw [C.face_D P K E, reassoc_of% C.face_C P K E, ← C.face_F P E]
  simp only [Functor.map_comp]

/-- **Lemma 10.2, the square of its proof** (`lem:integral_transform_is_morphism_of_adjoints`):
Condition (2) of Lemma 7.4 (`lem:morph_adj`) for `α^K` and `β^K`.  With `ξ^i` the counit of
`L t_i^* ⊣ R(t_i)_*`, `Φ_{L(t')^*K}(ξ¹) ∘ α^K_{R(t₁)_*} = ξ²_{Φ_{L(t')^*K}} ∘ L t₂^*(β^K)`.  At an
object `E` the square is the pasting of the faces (A)–(F) (`pasting_faces`). -/
theorem counitSquare_alpha_beta (K : P.obj C.Y₁₂) :
    CounitSquare (P.adj C.t₁) (P.adj C.t₂) (C.alpha P K) (C.beta P K) := by
  refine (counitSquare_iff_app _ _ _ _).2 fun E ↦ ?_
  simpa [alpha, beta, TwoSquare.hComp, TwoSquare.vComp] using (C.pasting_faces P K E).symm

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`): `β^K` is the right mate of
`α^K` under the square with top `Φ_K`, bottom `Φ_{L(t')^*K}`, and vertical adjunctions
`L t₁^* ⊣ R(t₁)_*`, `L t₂^* ⊣ R(t₂)_*`.  Condition (2) of Lemma 7.4 is
`counitSquare_alpha_beta`.  Holds for the natural transformations, before their invertibility is
known. -/
theorem mateEquiv_alpha_eq_beta (K : P.obj C.Y₁₂) :
    mateEquiv (P.adj C.t₁) (P.adj C.t₂) (C.alpha P K) = C.beta P K :=
  ((mate_eq_tfae _ _ _ _).out 1 2).2 (C.counitSquare_alpha_beta P K)

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`), the other half: `α^K` is
the left mate of `β^K`. -/
theorem mateEquiv_symm_beta_eq_alpha (K : P.obj C.Y₁₂) :
    (mateEquiv (P.adj C.t₁) (P.adj C.t₂)).symm (C.beta P K) = C.alpha P K := by
  rw [← C.mateEquiv_alpha_eq_beta P K]
  exact Equiv.symm_apply_apply _ _

/-- **Lemma 10.2** for the isomorphisms of Lemmas 6.11 and 10.1. -/
theorem mateEquiv_alphaIso_hom_eq_betaIso_hom (h : C.FlatBaseChangeRight P) (h' :
    C.FlatBaseChangeLeft P)
    (hp : C.ProjectionFormula P) (K : P.obj C.Y₁₂) :
    mateEquiv (P.adj C.t₁) (P.adj C.t₂) (C.alphaIso P h K).hom = (C.betaIso P h' hp K).hom :=
  C.mateEquiv_alpha_eq_beta P K

end FMCube

/-! ### Non-vacuity -/

namespace FMCube

open CategoryTheory CategoryTheory.Functor FourierMukai.CategoricalPreliminaries

universe v u v₁ u₁

section Example

variable (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C] (T : C ⥤ C ⥤ C)

/-- The constant data: every space ↦ `C`, `L f^* = R f_* = 𝟭`, tensor `T`, monoidality the
identity. -/
def constTensorPullPushData : TensorPullPushData.{v, u, v₁, u₁} S where
  toPullPushData := constPullPushData S C
  tensor _ := T
  pullTensor _ := Iso.refl _

/-- The all-identity cube on an object `X` of `S`. -/
def constFMCube (X : S) : FMCube S where
  S₀ := X
  T := X
  Y₁ := X
  Y₂ := X
  Y₁₂ := X
  Y₁T := X
  Y₂T := X
  Y₁₂T := X
  t := 𝟙 X
  f₁ := 𝟙 X
  f₂ := 𝟙 X
  f'₁ := 𝟙 X
  f'₂ := 𝟙 X
  t₁ := 𝟙 X
  t₂ := 𝟙 X
  t' := 𝟙 X
  g₁ := 𝟙 X
  g₂ := 𝟙 X
  g'₁ := 𝟙 X
  g'₂ := 𝟙 X
  isPullback_Y₁₂ := IsPullback.id_vert (𝟙 X)
  isPullback_Y₁T := IsPullback.id_vert (𝟙 X)
  isPullback_Y₂T := IsPullback.id_vert (𝟙 X)
  isPullback₁ := IsPullback.id_vert (𝟙 X)
  isPullback₂ := IsPullback.id_vert (𝟙 X)
  comm_T := rfl

lemma constFMCube_flatBaseChangeLeft (X : S) :
    (constFMCube S X).FlatBaseChangeLeft (constTensorPullPushData S C T) :=
  constPullPushData_isIso_theta S C _

lemma constFMCube_flatBaseChangeRight (X : S) :
    (constFMCube S X).FlatBaseChangeRight (constTensorPullPushData S C T) :=
  constPullPushData_isIso_theta S C _

lemma constFMCube_projectionFormula (X : S) :
    (constFMCube S X).ProjectionFormula (constTensorPullPushData S C T) := by
  intro K
  have hu : IsIso (Adjunction.id (C := C)).unit := by
    rw [Adjunction.id_unit]; infer_instance
  have hc : IsIso (Adjunction.id (C := C)).counit := by
    rw [Adjunction.id_counit]; infer_instance
  let P := constTensorPullPushData S C T
  have : IsIso (P.adj (𝟙 X)).unit := hu
  have : IsIso (P.adj (𝟙 X)).counit := hc
  exact isIso_mate (P.adj (𝟙 X)) (P.adj (𝟙 X)) (P.pullTensorRight (𝟙 X) K).hom

/-- All hypotheses of Lemmas 6.11, 10.1, 10.2 hold simultaneously in a concrete example
(`S = C = Type`, tensor the cartesian product). -/
example :
    (constFMCube Type PUnit).FlatBaseChangeLeft
        (constTensorPullPushData Type Type (MonoidalCategory.curriedTensor Type)) ∧
      (constFMCube Type PUnit).FlatBaseChangeRight
        (constTensorPullPushData Type Type (MonoidalCategory.curriedTensor Type)) ∧
      (constFMCube Type PUnit).ProjectionFormula
        (constTensorPullPushData Type Type (MonoidalCategory.curriedTensor Type)) :=
  ⟨constFMCube_flatBaseChangeLeft _ _ _ _, constFMCube_flatBaseChangeRight _ _ _ _,
    constFMCube_projectionFormula _ _ _ _⟩

end Example

end FMCube

end FourierMukai.BaseChange
