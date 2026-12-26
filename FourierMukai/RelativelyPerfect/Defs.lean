/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.Spaces.Limits

/-!
# The definitions of relatively perfect and quasi-perfect objects

The vocabulary of the results of [GL26] stated in `Preprints/` from this subject: objects perfect
and quasi-perfect relative to a morphism of algebraic spaces, quasi-perfect morphisms, and kernels
relatively perfect over a factor.  It holds definitions only; their API is in
`FourierMukai/RelativelyPerfect/`, whose file `Basic.lean` imports this one.

## Main definitions

* `FourierMukai.RelativelyPerfect.IsRelativelyPerfect`: objects perfect relative to `f`.
* `FourierMukai.RelativelyPerfect.IsQuasiPerfect`,
  `FourierMukai.RelativelyPerfect.IsQuasiPerfectHom`: objects quasi-perfect relative to `f`, and
  quasi-perfect morphisms.
* `FourierMukai.RelativelyPerfect.IsRelPerfOverFst`,
  `FourierMukai.RelativelyPerfect.IsRelPerfOverSnd`: kernels on `Y₁ ×_{S'} Y₂` relatively perfect
  over `Y₁`, and over `Y₂`.
* `FourierMukai.RelativelyPerfect.HasGlobalFiniteTorDimension f`: `f` has finite tor-dimension, in
  GL26's global sense.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- **Definition 4.1** (`def:relative_perf_stacks`): `E ∈ D_qc(Y)` is *`f`-perfect*
(perfect relative to `f : Y ⟶ X`) if `E ⊗^L Lf^*A ∈ D^b_qc(Y)` for every `A ∈ D^b_qc(X)`.

Source statement: Let $f\colon Y\to X$ be a morphism of algebraic spaces. We say that $E\in
D_{\operatorname{qc}}(Y)$ is \textbf{relatively perfect over $X$}, or \textbf{$f$-perfect}, if
$E\otimes^{\mathbf{L}} \mathbf{L}f^\ast A \in D^b_{\operatorname{qc}}(Y)$ for all $A\in
D^b_{\operatorname{qc}}(X)$. -/
@[paper GL26 "def:relative_perf_stacks"]
def IsRelativelyPerfect (f : Y ⟶ X) (E : D B S hS Y) : Prop :=
  Dqc Y E ∧ ∀ A : D B S hS X, Dbqc X A → Dbqc Y (tensorObj E ((pull f).obj A))

/-- **Definition 5.1** (`def:quasi_perf`): `E ∈ D_qc(Y)` is *`f`-quasi-perfect* if
`Rf_*(E ⊗^L P) ∈ Perf(X)` for every `P ∈ Perf(Y)`.  For `f` a morphism of qcqs algebraic spaces this
is the printed definition.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. We say that $E\in D_{\operatorname{qc}}(Y)$ is \textbf{relatively quasi-perfect over $X$},
or \textbf{$f$-quasi-perfect}, if $\mathbf{R} f_\ast (E\otimes^{\mathbf{L}} P)\in
\operatorname{Perf}(X)$ for all $P\in \operatorname{Perf} (Y)$. -/
@[paper GL26 "def:quasi_perf"]
def IsQuasiPerfect (f : Y ⟶ X) (E : D B S hS Y) : Prop :=
  Dqc Y E ∧ ∀ P : D B S hS Y, Perf Y P → Perf X ((push f).obj (tensorObj E P))

/-- A morphism `f : Y ⟶ X` is *quasi-perfect* (Lipman–Neeman; GL26 Remark 5.2) if `Rf_*` sends
perfect complexes to perfect complexes. -/
def IsQuasiPerfectHom (f : Y ⟶ X) : Prop :=
  ∀ P : D B S hS Y, Perf Y P → Perf X ((push f).obj P)

/-- The `f`-perfect objects, as a property of objects of `D(Y)`. -/
abbrev relativelyPerfect (f : Y ⟶ X) : ObjectProperty (D B S hS Y) :=
  fun E => IsRelativelyPerfect f E

/-- The `f`-quasi-perfect objects, as a property of objects of `D(Y)`. -/
abbrev quasiPerfect (f : Y ⟶ X) : ObjectProperty (D B S hS Y) :=
  fun E => IsQuasiPerfect f E

section Statements

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- The relatively perfect kernels "over `Y₁`": perfect relative to the first projection
`Y₁ ×_{S'} Y₂ ⟶ Y₁` (GL26, introduction and §3: "relatively perfect over `Y_i`" means
perfect relative to the projection onto `Y_i`; Definition 4.1). -/
abbrev IsRelPerfOverFst (K : D B S hS (pullback f₁ f₂)) : Prop :=
  IsRelativelyPerfect (pullback.fst f₁ f₂) K

/-- Relatively perfect over `Y₂`: perfect relative to the second projection. -/
abbrev IsRelPerfOverSnd (K : D B S hS (pullback f₁ f₂)) : Prop :=
  IsRelativelyPerfect (pullback.snd f₁ f₂) K

end Statements

/-- **Remark 4.2 (4)** (`rmk:relative_perfects4`), the definition it recalls: a morphism
`f : Y ⟶ X` of algebraic spaces has *finite tor-dimension* if there is an interval `[a, b]` with
`𝓗^j(Lf^*M) = 0` for every `j ∉ [a, b]` and every quasi-coherent `𝒪_X`-module `M`.  The bound
is uniform in `M`.  For quasi-compact quasi-separated spaces this agrees with AxiomMath's
étale-local `AlgebraicGeometry.Space.HasFiniteTorDimension`
(`hasGlobalFiniteTorDimension_iff_hasFiniteTorDimension`). -/
@[paper GL26 "rmk:relative_perfects4" "finite tor-dimension"]
def HasGlobalFiniteTorDimension (f : Y ⟶ X) : Prop :=
  ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M → ∀ j ∉ Set.Icc a b,
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
      ((pull f).obj ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj
        M)))

end FourierMukai.RelativelyPerfect
