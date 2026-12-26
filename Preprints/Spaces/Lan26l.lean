/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.ConormalConnectingHom.Defs
import FourierMukai.CompleteIntersection.DiagonalAction.Defs
import FourierMukai.CompleteIntersection.DiagonalBaseChange.Defs
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory
import StacksFrontier.Homology.Perfect.Defs

/-!
# The numbered results of [Lan26l] proved in the second tier

Remark 4.3, Lemmas 4.2, 4.4, 4.5 and 4.6 and Theorem 4.7 of [Lan26l], stated against the
vocabulary of `DiagonalAction/Defs.lean`, `DiagonalBaseChange/Defs.lean` and
`ConormalConnectingHom/Defs.lean` in `FourierMukai/CompleteIntersection/` and proved by `sorry`: the
challenge of Lake's comparator `comparator/Spaces/Lan26l.json`, whose solution is
`FourierMukaiTest/Comparator/Spaces/Lan26l.lean`.
A theorem is named after the label of its result.  The results not stated are listed, with the
reason, in `Preprints/Lan26l.todo`.

## Implementation notes

$\operatorname{Ext}^n_R(M, N)$ is written as the morphisms `M ⟶ N⟦n⟧` of the derived category, and
$\xi \otimes^{\mathbf L}_R M$ is `FourierMukai.CompleteIntersection.diagonalExtOperator ξ M`.
A surjection $A \to R$ of `k`-algebras is an extension `P : Algebra.Extension k R`: $A$ is `P.Ring`,
its kernel $I$ is `P.ker`, $I / I^2$ is `P.Cotangent`, and $\theta_{R/A}$ is
`FourierMukai.CompleteIntersection.conormalConnectingHom P`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*.
* [Wei94] C. A. Weibel, *An introduction to homological algebra*.
-/

namespace Lan26l

section

open CategoryTheory FourierMukai.CompleteIntersection
open ModuleCat.Algebra
open scoped TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Lemma 4.2** (`lem:central`), first claim: the operators
$\xi \otimes^{\mathbf L}_R -$ are central.

Source statement: "Let $\xi\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$. Choose $M,N\in D(R)$. For
every $u\colon M\to N[n]$,
$$(\xi\otimes_R^{\mathbf{L}}N)[n]\circ u=u[2]\circ(\xi\otimes_R^{\mathbf{L}}M).$$"

The two sides end in $N[2][n]$ and $N[n][2]$, which are compared by the canonical isomorphism
`shiftFunctorComm`. -/
theorem lem_central_commutation {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    {M N : DerivedCategory (ModuleCat.{u} R)} (n : ℤ) (u : M ⟶ N⟦n⟧) :
    u ≫ (diagonalExtOperator ξ N)⟦n⟧' ≫ (shiftFunctorComm _ 2 n).hom.app N =
      diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' := by
  sorry

/-- **Lemma 4.2** (`lem:central`), second claim: the graded module over the symmetric algebra.

Source statement: "Let $\xi\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$. Choose $M,N\in D(R)$. [...]
Consequently, $\oplus_{n\in\mathbb{Z}}\operatorname{Ext}^n_R(M,N)$ is a graded module over the
symmetric algebra $\operatorname{Sym}_R(\operatorname{Ext}^2_{R\otimes_k R}(R,R))$ where the Ext
module inside the symmetric algebra is placed in degree two."

This reads as the printed statement as follows.  The proof in the source defines the action by
$\xi \cdot u = u[2] \circ (\xi \otimes^{\mathbf L}_R M)$ on the generators $\xi$ and extends it
uniquely to the symmetric algebra.  Here there is exactly one module structure that is compatible
with the module structure over $R$, for which the generators act by this formula, and which is
graded: an element of degree $e$ sends $\operatorname{Ext}^n$ to $\operatorname{Ext}^{e+n}$. -/
theorem lem_central_graded_module {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (M N : DerivedCategory (ModuleCat.{u} R)) :
    ∃! _ : Module (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2))
        (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)),
      IsScalarTower R (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2))
        (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) ∧
      (∀ (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) (n : ℤ) (u : M ⟶ N⟦n⟧),
        SymmetricAlgebra.ι R _ ξ • DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u =
          DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2) (diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' ≫
            (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app N)) ∧
      SetLike.GradedSMul (SymmetricAlgebra.homogeneousSubmodule R
          (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) 2)
        fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n) := by
  sorry

section Remark

open Pretriangulated DerivedCategory MonoidalCategory Polynomial

open DerivedCategory.TStructure (t)

open ModuleCat (extendScalars restrictScalars extendRestrictScalarsAdj)

open scoped TensorProduct

-- the instances that the challenge and its solution must choose in the same way
attribute [local instance 10000] Module.Projective.of_free PiTensorProduct.instAddCommGroup
  extendScalars_additive Functor.preservesZeroMorphisms_of_additive

/-- **Remark 4.3** (`rmk:bar_notation`): the two-sided bar resolution, the truncation
triangle and the morphism $\theta_{R/A}$.

Source statement: "Define $\mathcal{T}_{R/A}:=(R\otimes_k R)\otimes_{A\otimes_k A}^{\mathbf{L}}A$ in
$D(R\otimes_k R)$ where $A$ is the diagonal $A$-bimodule. […] Since $k$ is a field, the bar
resolution has terms $A^{\otimes_k(n+2)}$ in homological degree $n\geq0$, which are free
$A\otimes_k A$-modules.  By tensoring this resolution over $A\otimes_k A$ with $R\otimes_k R$, we
obtain a complex whose term in homological degree $n$ is $R\otimes_k A^{\otimes_k n}\otimes_k R$.
This complex computes $\mathcal{T}_{R/A}$ in $D(R\otimes_k R)$, with the two $R$-actions on the
outer factors. […] the class of $i\in I$ is represented by the cycle $1\otimes i\otimes1$. […] Since
$\mathcal{T}_{R/A}$ has no positive cohomology, the standard truncation triangle gives a connecting
morphism $\theta_{R/A}$ in $D(R\otimes_k R)$:
$$(I/I^2)[1]\to\tau^{\geq -1}\mathcal{T}_{R/A}\to R \xrightarrow{\theta_{R/A}}(I/I^2)[2].$$"

This characterizes `conormalConnectingHom P`, which is $\theta_{R/A}$, without its definition.  In
the order of the statement, the clauses are these sentences of the remark:

* `K`, `e` and the action of `a ⊗ b`: "the bar resolution has terms $A^{\otimes_k(n+2)}$ in
  homological degree $n\geq0$", modules over $A\otimes_k A$ through the two outer factors;
* the formulas for `K.d` and `π`, and `QuasiIso π`: `K` is "the two-sided bar resolution of $A$",
  with the differential and the augmentation of [Wei94, §8.6.12], which the remark cites;
* `Module.Free`: the terms "are free $A\otimes_k A$-modules";
* `L` and `f`: "By tensoring this resolution over $A\otimes_k A$ with $R\otimes_k R$, we obtain a
  complex whose term in homological degree $n$ is $R\otimes_k A^{\otimes_k n}\otimes_k R$", "with
  the two $R$-actions on the outer factors";
* `β`: "This complex computes $\mathcal{T}_{R/A}$ in $D(R\otimes_k R)$";
* `p`, `q` and the distinguished triangle: "the standard truncation triangle gives a connecting
  morphism $\theta_{R/A}$";
* the clause on `L.cycles 0`: "In degree zero, multiplication induces an isomorphism
  $H^0(\mathcal{T}_{R/A}) \cong R\otimes_A R \cong R$"; it is a map of $R\otimes_k R$-modules, so
  its value $1$ on the class of $1\otimes1$ determines it;
* the clause on `L.cycles 1`: "the class of $i\in I$ is represented by the cycle
  $1\otimes i\otimes1$", under $H^{-1}(\mathcal{T}_{R/A})\cong I/I^2$. -/
theorem rmk_bar_notation_truncation_triangle {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) :
    ∃ (K : ChainComplex (ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) ℕ)
      (e : ∀ n, K.X n ≃+ ⨂[k]^(n + 2) P.Ring)
      (π : K ⟶ (ChainComplex.single₀ _).obj (diagonalModule k P.Ring)),
      (∀ (n : ℕ) (a b x y : P.Ring) (v : Fin n → P.Ring),
        (a ⊗ₜ[k] b) • (e n).symm (PiTensorProduct.tprod k
            (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)) =
          (e n).symm (PiTensorProduct.tprod k
            (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → P.Ring) :
              Fin (n + 2) → P.Ring))) ∧
      (∀ (n : ℕ) (v : Fin (n + 3) → P.Ring),
        e n (K.d (n + 1) n ((e (n + 1)).symm (PiTensorProduct.tprod k v))) =
          ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            PiTensorProduct.tprod k (Fin.contractNth j.castSucc (· * ·) v)) ∧
      (∀ a b : P.Ring, (π.f 0 ((e 0).symm (PiTensorProduct.tprod k ![a, b])) : P.Ring) = a * b) ∧
      QuasiIso π ∧ (∀ n, Module.Free (P.Ring ⊗[k] P.Ring) (K.X n)) ∧
      let L := ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      (∃ f : ∀ n, L.X n ≃+ (R ⊗[k] ⨂[k]^n P.Ring) ⊗[k] R,
        (∀ (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring),
          f n ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app (K.X n)
              ((e n).symm (PiTensorProduct.tprod k
                (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
            (algebraMap P.Ring R x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y) ∧
        ∀ (n : ℕ) (b c x y : R) (w : ⨂[k]^n P.Ring),
          (b ⊗ₜ[k] c) • (f n).symm ((x ⊗ₜ[k] w) ⊗ₜ[k] y) =
            (f n).symm (((b * x) ⊗ₜ[k] w) ⊗ₜ[k] (c * y))) ∧
      ∃ (β : diagonalBaseChange P ≅ Q.obj (L.extend ComplexShape.embeddingDownNat))
        (p : (conormalBimodule P)⟦(1 : ℤ)⟧ ⟶ diagonalBaseChangeTruncGE P)
        (q : diagonalBaseChangeTruncGE P ⟶ FourierMukai.CompleteIntersection.diagonal k R),
        Triangle.mk p q (conormalConnectingHom P ≫ (shiftFunctorAdd'
          (DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) (1 : ℤ) 1 2 (by lia)).hom.app _) ∈
            distTriang _ ∧
        (∀ c : L.cycles 0,
          L.iCycles 0 c = (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app
            (K.X 0) ((e 0).symm (PiTensorProduct.tprod k ![1, 1])) →
          ((singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R)
            ((homologyFunctor _ 0).map (β.inv ≫ (t.truncGEπ (-1)).app _ ≫ q)
              ((homologyExtendIso L 0).inv (L.homologyπ 0 c))) : R) = (1 : R)) ∧
        ∀ (i : P.ker) (c : L.cycles 1),
          L.iCycles 1 c = (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app
            (K.X 1) ((e 1).symm (PiTensorProduct.tprod k ![1, i, 1])) →
          (homologyFunctor _ (-1)).map (β.inv ≫ (t.truncGEπ (-1)).app _)
              ((homologyExtendIso L 1).inv (L.homologyπ 1 c)) =
            (homologyFunctor _ (-1)).map p ((homologyShiftSingleIso ((restrictScalars.{u, u, u}
              (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
                (ModuleCat.of R P.Cotangent))).inv (Algebra.Extension.Cotangent.mk i)) := by
  sorry

section TwoActions

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

set_option quotPrecheck false in
/-- The second inclusion `A → A ⊗[k] A`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := P.Ring)).toRingHom

set_option quotPrecheck false in
/-- The first inclusion `A → A ⊗[k] R`. -/
local notation "j₁" => (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)

set_option quotPrecheck false in
/-- The second inclusion `R → A ⊗[k] R`. -/
local notation "j₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The first inclusion `R → R ⊗[k] R`. -/
local notation "i₁" => (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R)

set_option quotPrecheck false in
/-- The second inclusion `R → R ⊗[k] R`. -/
local notation "i₂" => (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The homomorphism `A ⊗[k] A → A ⊗[k] R` induced by `A → R` on the second factor. -/
local notation "ρ" => (Algebra.TensorProduct.map (AlgHom.id k P.Ring)
  (IsScalarTower.toAlgHom k P.Ring R)).toRingHom

set_option quotPrecheck false in
/-- The homomorphism `A ⊗[k] R → R ⊗[k] R` induced by `A → R` on the first factor. -/
local notation "σ" => (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P.Ring R)
  (AlgHom.id k R)).toRingHom

/-- **Remark 4.3** (`rmk:bar_notation`): the resolution of `R` and the derived tensor product
$R \otimes^{\mathbf L}_A R$ with its two actions.  Let `A → R` be a surjection of `k`-algebras.
Let `K` be the two-sided bar resolution of `A`, with terms $A^{\otimes_k (n + 2)}$, let `K'` be its
base change along `A ⊗[k] A → A ⊗[k] R` and `L` its base change along `A ⊗[k] A → R ⊗[k] R`.  Then:

* `K'` is `K` tensored over its right `A`-action with `R`;
* the terms of `K'` are $A \otimes_k A^{\otimes_k n} \otimes_k R$, with `A` and `R` acting on the
  outer factors, and are free over `A`; `K'` is a resolution of `R` whose augmentation is linear for
  the right action of `R`, and $a \otimes v \otimes r \mapsto 1 \otimes a \otimes v \otimes r$ is a
  contracting homotopy of the augmented complex which is linear for this action;
* `L` is `K'` tensored over its left `A`-action with `R`, for both actions of `R`;
* in `D(R ⊗[k] R)`, `L` is isomorphic to $\mathcal T_{R/A}$ and to the derived base change along
  `A ⊗[k] R → R ⊗[k] R` of the `A ⊗[k] R`-module `R`; and the object of `D(R)` underlying
  $\mathcal T_{R/A}$, for either of the two actions, is the derived base change
  $R \otimes^{\mathbf L}_A R$ of the `A`-module `R` along `A → R`.

Source statement: "To identify it with $R\otimes_A^{\mathbf{L}}R$, tensor the bar resolution of $A$
over its right $A$-action with $R$.  The resulting complex is a resolution of $R$ by free left
$A$-modules with a compatible right $R$-action: its terms are
$A\otimes_k A^{\otimes_k n}\otimes_k R$, and the usual contracting homotopy of the augmented bar
complex is right $R$-linear.  Tensoring this resolution over the left $A$-action with $R$ gives the
above complex of $R\otimes_k R$-modules. […] The use of the two-sided bar resolution allows us to
retain the two $R$-actions arising from the two tensor factors.  In particular,
$R\otimes_A^{\mathbf{L}}R$ is realized in $D(R\otimes_k R)$ by this complex".

The derived base change along `A ⊗[k] R → R ⊗[k] R` is $R \otimes^{\mathbf L}_A R$ with both actions
because `R ⊗[k] R` is the pushout of `R` and `A ⊗[k] R` over `A` and `A ⊗[k] R` is flat over `A`:
tensoring an `A ⊗[k] R`-module with `R ⊗[k] R` is tensoring it over its left `A`-action with `R`,
and keeps the right action of `R`; the last two clauses check this for each action. -/
theorem rmk_bar_notation_two_actions :
    ∃ (K : ChainComplex (ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) ℕ)
      (e : ∀ n, K.X n ≃+ ⨂[k]^(n + 2) P.Ring)
      (π : K ⟶ (ChainComplex.single₀ _).obj (diagonalModule k P.Ring)),
      (∀ (n : ℕ) (a b x y : P.Ring) (v : Fin n → P.Ring),
        (a ⊗ₜ[k] b) • (e n).symm (PiTensorProduct.tprod k
            (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)) =
          (e n).symm (PiTensorProduct.tprod k
            (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → P.Ring) :
              Fin (n + 2) → P.Ring))) ∧
      (∀ (n : ℕ) (v : Fin (n + 3) → P.Ring),
        e n (K.d (n + 1) n ((e (n + 1)).symm (PiTensorProduct.tprod k v))) =
          ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            PiTensorProduct.tprod k (Fin.contractNth j.castSucc (· * ·) v)) ∧
      (∀ a b : P.Ring, (π.f 0 ((e 0).symm (PiTensorProduct.tprod k ![a, b])) : P.Ring) = a * b) ∧
      QuasiIso π ∧ (∀ n, Module.Free (P.Ring ⊗[k] P.Ring) (K.X n)) ∧
      let K' := ((extendScalars.{u, u, u} ρ).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      let L := ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      (∃ c : ((restrictScalars.{u, u, u} ι₂ ⋙ extendScalars.{u, u, u}
          (algebraMap P.Ring R)).mapHomologicalComplex _).obj K ≅
            ((restrictScalars.{u, u, u} j₂).mapHomologicalComplex _).obj K',
        ∀ (n : ℕ) (z : K.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} ι₂).obj (K.X n)) z) =
          (extendRestrictScalarsAdj.{u, u, u} ρ).unit.app (K.X n) z) ∧
      (∃ (f : ∀ n, K'.X n ≃+ (P.Ring ⊗[k] ⨂[k]^n P.Ring) ⊗[k] R)
        (π' : ((restrictScalars.{u, u, u} j₁).mapHomologicalComplex _).obj K' ⟶
          (ChainComplex.single₀ _).obj (ModuleCat.of P.Ring R))
        (s₀ : R →+ K'.X 0) (s : ∀ n, K'.X n →+ K'.X (n + 1)),
        (∀ (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring),
          f n ((extendRestrictScalarsAdj.{u, u, u} ρ).unit.app (K.X n)
              ((e n).symm (PiTensorProduct.tprod k
                (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
            (x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y) ∧
        (∀ (n : ℕ) (b x : P.Ring) (c y : R) (w : ⨂[k]^n P.Ring),
          (b ⊗ₜ[k] c) • (f n).symm ((x ⊗ₜ[k] w) ⊗ₜ[k] y) =
            (f n).symm (((b * x) ⊗ₜ[k] w) ⊗ₜ[k] (c * y))) ∧
        (∀ n, Module.Free P.Ring ((restrictScalars.{u, u, u} j₁).obj (K'.X n))) ∧
        QuasiIso π' ∧
        (∀ z : K.X 0, (show R from π'.f 0 ((extendRestrictScalarsAdj.{u, u, u}
            ρ).unit.app (K.X 0) z)) =
          algebraMap P.Ring R (show P.Ring from π.f 0 z)) ∧
        (∀ (r : R) (x : K'.X 0), (show R from π'.f 0 (((1 : P.Ring) ⊗ₜ[k] r) • x)) =
          r * (show R from π'.f 0 x)) ∧
        (∀ r : R, s₀ r = (f 0).symm ((1 ⊗ₜ[k] PiTensorProduct.tprod k ![]) ⊗ₜ[k] r)) ∧
        (∀ (n : ℕ) (a : P.Ring) (v : Fin n → P.Ring) (r : R),
          s n ((f n).symm ((a ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] r)) = (f (n + 1)).symm
            ((1 ⊗ₜ[k] PiTensorProduct.tprod k (Fin.cons a v : Fin (n + 1) → P.Ring)) ⊗ₜ[k] r)) ∧
        (∀ r : R, (show R from π'.f 0 (s₀ r)) = r) ∧
        (∀ x : K'.X 0, K'.d 1 0 (s 0 x) + s₀ (show R from π'.f 0 x) = x) ∧
        (∀ (n : ℕ) (x : K'.X (n + 1)),
          K'.d (n + 2) (n + 1) (s (n + 1) x) + s n (K'.d (n + 1) n x) = x) ∧
        (∀ r r' : R, s₀ (r * r') = ((1 : P.Ring) ⊗ₜ[k] r) • s₀ r') ∧
        ∀ (n : ℕ) (r : R) (x : K'.X n),
          s n (((1 : P.Ring) ⊗ₜ[k] r) • x) = ((1 : P.Ring) ⊗ₜ[k] r) • s n x) ∧
      (∃ c : ((restrictScalars.{u, u, u} j₁ ⋙ extendScalars.{u, u, u}
          (algebraMap P.Ring R)).mapHomologicalComplex _).obj K' ≅
            ((restrictScalars.{u, u, u} i₁).mapHomologicalComplex _).obj L,
        (∀ (n : ℕ) (z : K.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n))
              ((extendRestrictScalarsAdj.{u, u, u} ρ).unit.app (K.X n) z)) =
          (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app (K.X n) z) ∧
        ∀ (n : ℕ) (r : R) (x : K'.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n))
              (((1 : P.Ring) ⊗ₜ[k] r) • x)) =
          ((1 : R) ⊗ₜ[k] r) • (show L.X n from c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n)) x))) ∧
      Nonempty (diagonalBaseChange P ≅
        Q.obj (L.extend ComplexShape.embeddingDownNat)) ∧
      Nonempty
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          σ).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj
            ((restrictScalars.{u, u, u} σ).obj (diagonalModule k R))) ≅
        Q.obj (L.extend ComplexShape.embeddingDownNat)) ∧
      Nonempty ((restrictScalars.{u, u, u} i₁).mapDerivedCategory.obj (diagonalBaseChange P) ≅
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap P.Ring R)).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of P.Ring R))) ∧
      Nonempty ((restrictScalars.{u, u, u} i₂).mapDerivedCategory.obj (diagonalBaseChange P) ≅
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap P.Ring R)).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of P.Ring R))) := by
  sorry

end TwoActions

/-- **Remark 4.3** (`rmk:bar_notation`): the cohomology of $\mathcal T_{R/A}$ is Tor.

Source statement: "for every $n\geq 0$ there is an isomorphism
$H^{-n}(\mathcal{T}_{R/A})\cong\operatorname{Tor}^A_n(R,R)$ of $R\otimes_k R$-modules.  Here the two
actions on Tor are induced by the two arguments." -/
theorem rmk_bar_notation_tor {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) (n : ℕ) :
    ∃ e : (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).obj
        ((DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P)) ≅
          ((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R),
      ∀ (r s : R) (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-(n : ℤ))).obj
          (diagonalBaseChange P)),
        e.hom ((r ⊗ₜ[k] s) • x) =
          ((Tor (ModuleCat.{u} P.Ring) n).map (ModuleCat.ofHom (LinearMap.mulLeft P.Ring r))).app
            (ModuleCat.of P.Ring R) (((Tor (ModuleCat.{u} P.Ring) n).obj
              (ModuleCat.of P.Ring R)).map (ModuleCat.ofHom (LinearMap.mulLeft P.Ring s))
                (e.hom x)) := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): the exact sequence in degree minus one.

Source statement: "tensoring the exact sequence $0\to I\to A\to R\to 0$ with $R$ over $A$ yields
$0\to\operatorname{Tor}^A_1(R,R)\to I\otimes_A R\to R\to R\otimes_A R\to0$.  The morphism
$I\otimes_A R\to R$ is zero." -/
theorem rmk_bar_notation_tor_sequence {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) :
    ∃ (δ : ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).obj
          (ModuleCat.of P.Ring R) ⟶ ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R)
      (μ : ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R ⟶ ModuleCat.of P.Ring R)
      (ε : ModuleCat.of P.Ring R ⟶ ModuleCat.of P.Ring R ⊗ ModuleCat.of P.Ring R),
      (∀ (i : P.ker) (r : R), μ (i ⊗ₜ[P.Ring] r) = (i : P.Ring) • r) ∧
      (∀ r : R, ε r = (1 : R) ⊗ₜ[P.Ring] r) ∧
      Mono δ ∧ (∃ h, (ShortComplex.mk δ μ h).Exact) ∧ μ = 0 ∧
      (∃ h, (ShortComplex.mk μ ε h).Exact) ∧ Epi ε := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): the identifications in degree minus one and their
naturality.

Source statement: "this yields
$H^{-1}(\mathcal{T}_{R/A})\cong\operatorname{Tor}^A_1(R,R)\cong I\otimes_A R\cong I/I^2$.  The
identifications in degree minus one are initially of $A$-modules, and are natural for morphisms of
surjections.  We check that they are identifications of $R\otimes_k R$-modules, with the diagonal
action on $I/I^2$.  Indeed, under the bar complex description, the class of $i\in I$ is represented
by the cycle $1\otimes i\otimes1$.  For $a\in A$, the bar differentials identify the classes of
$\overline{a}\otimes i\otimes1$, $1\otimes ai\otimes1$, and $1\otimes i\otimes\overline{a}$ where
$\overline{a}$ denotes the image of $a$ in $R$.  Hence, the two $R$-actions on
$H^{-1}(\mathcal{T}_{R/A})$ agree, and in fact coincide with the natural $R$-module structure on
$I/I^2$."

For every surjection $A\to R$, given as `P`, `K R P` is the two-sided bar resolution of $A$, `L` the
bar complex of $\mathcal T_{R/A}$, to which `β R P` compares it, and `a`, `b`, `c` are the three
isomorphisms.  The first group of clauses describes them, in this order: the action and the
differential of the bar resolution; the three classes for $a$ in $A$ and $i$ in $I$; the two actions
on Tor; `b` is the connecting map of $0\to I\to A\to R\to0$, on cycles $1\otimes q$ of
$R\otimes_AN$ for any projective resolution $N$ of $R$, where the differential of $q$ is
$\sum i_jq_j$ and the class goes to $\sum i_j\otimes\bar q_j$; `c` is $i\otimes r\mapsto r\cdot[i]$;
the composite is linear over $R\otimes_kR$ for the diagonal action on $I/I^2$; and it sends the
class of $1\otimes i\otimes1$ to the class of $i$.

A morphism of surjections is a commutative square with sides $A\to S$, $A'\to R$, $A\to A'$ and
$S\to R$, given as `g`.  The second group states that the three isomorphisms commute with the maps
it induces: on $\mathcal T$ the morphism of bar complexes `ψ`, which is
$s\otimes v\otimes s'\mapsto\bar s\otimes g(v)\otimes\bar s'$; on Tor the map `t`, which is induced
by a morphism of projective resolutions $N\to N'$ over $S\to R$ and does not depend on it: the
clause holds for all of them; on $I\otimes_AS$ the map `m`, and on $I/I^2$ the natural map. -/
theorem rmk_bar_notation_degree_minus_one (k : Type u) [Field k] :
    ∃ (K : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        ChainComplex (ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) ℕ)
      (e : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R) (n : ℕ),
        (K R P).X n ≃+ ⨂[k]^(n + 2) P.Ring)
      (β : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        diagonalBaseChange P ≅ DerivedCategory.Q.obj
          ((((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj (K R P)).extend ComplexShape.embeddingDownNat))
      (a : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).obj
            ((homologyFunctor _ (-1)).obj (diagonalBaseChange P)) ≅
          ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R))
      (b : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R) ≅
          ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R)
      (c : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R ≅ ModuleCat.of P.Ring P.Cotangent),
      (∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        let L := ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj (K R P)
        let j := fun (n : ℕ) (v : Fin (n + 2) → P.Ring) ↦
          (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app ((K R P).X n)
            ((e R P n).symm (PiTensorProduct.tprod k v))
        (∀ (n : ℕ) (r s x y : P.Ring) (v : Fin n → P.Ring),
          (r ⊗ₜ[k] s) • (e R P n).symm (PiTensorProduct.tprod k
              (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)) =
            (e R P n).symm (PiTensorProduct.tprod k
              (Fin.cons (r * x) (Fin.snoc v (s * y) : Fin (n + 1) → P.Ring) :
                Fin (n + 2) → P.Ring))) ∧
        (∀ (n : ℕ) (v : Fin (n + 3) → P.Ring),
          e R P n ((K R P).d (n + 1) n ((e R P (n + 1)).symm (PiTensorProduct.tprod k v))) =
            ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
              PiTensorProduct.tprod k (Fin.contractNth i.castSucc (· * ·) v)) ∧
        (∀ (r : P.Ring) (i : P.ker) (z₁ z₂ z₃ : L.cycles 1),
          L.iCycles 1 z₁ =
            (algebraMap P.Ring R r ⊗ₜ[k] (1 : R)) • (show L.X 1 from j 1 ![1, i, 1]) →
          L.iCycles 1 z₂ = j 1 ![1, r * i, 1] →
          L.iCycles 1 z₃ =
            ((1 : R) ⊗ₜ[k] algebraMap P.Ring R r) • (show L.X 1 from j 1 ![1, i, 1]) →
          L.homologyπ 1 z₁ = L.homologyπ 1 z₂ ∧ L.homologyπ 1 z₂ = L.homologyπ 1 z₃) ∧
        (∀ (r s : R) (x : (homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-1)).obj
            (diagonalBaseChange P)),
          (a R P).hom ((r ⊗ₜ[k] s) • x) =
            ((Tor (ModuleCat.{u} P.Ring) 1).map (ModuleCat.ofHom (LinearMap.mulLeft P.Ring r))).app
              (ModuleCat.of P.Ring R) (((Tor (ModuleCat.{u} P.Ring) 1).obj
                (ModuleCat.of P.Ring R)).map (ModuleCat.ofHom (LinearMap.mulLeft P.Ring s))
                  ((a R P).hom x))) ∧
        (∀ (N : ProjectiveResolution (ModuleCat.of P.Ring R)) (q : N.complex.X 1)
          (x : P.ker ⊗[P.Ring] N.complex.X 0) (z : (((tensorLeft
            (ModuleCat.of P.Ring R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
              N.complex).cycles 1),
          (((tensorLeft (ModuleCat.of P.Ring R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
            N.complex).iCycles 1 z = (1 : R) ⊗ₜ[P.Ring] q →
          TensorProduct.lift ((LinearMap.lsmul P.Ring (N.complex.X 0)).comp P.ker.subtype) x =
            N.complex.d 1 0 q →
          (b R P).hom ((N.isoLeftDerivedObj (tensorLeft (ModuleCat.of P.Ring R)) 1).inv
              ((((tensorLeft (ModuleCat.of P.Ring R)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N.complex).homologyπ 1 z)) =
            (ModuleCat.of P.Ring P.ker ◁ N.π.f 0) x) ∧
        (∀ (i : P.ker) (r : R), (show P.Cotangent from (c R P).hom (i ⊗ₜ[P.Ring] r)) =
          r • Algebra.Extension.Cotangent.mk i) ∧
        (∀ (w : R ⊗[k] R) (x : (homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-1)).obj
            (diagonalBaseChange P)),
          (show P.Cotangent from (c R P).hom ((b R P).hom ((a R P).hom (w • x)))) =
            Algebra.TensorProduct.lmul' k (S := R) w •
              (show P.Cotangent from (c R P).hom ((b R P).hom ((a R P).hom x)))) ∧
        ∀ (i : P.ker) (z : L.cycles 1), L.iCycles 1 z = j 1 ![1, i, 1] →
          (show P.Cotangent from (c R P).hom ((b R P).hom ((a R P).hom
            ((homologyFunctor _ (-1)).map (β R P).inv
              ((homologyExtendIso L 1).inv (L.homologyπ 1 z)))))) =
            Algebra.Extension.Cotangent.mk i) ∧
      ∀ (S R : Type u) [CommRing S] [CommRing R] [Algebra k S] [Algebra k R] [Algebra S R]
        [IsScalarTower k S R] (P : Algebra.Extension.{u} k S) (P' : Algebra.Extension.{u} k R)
        (g : P.Hom P'),
        ∃ (ψ : ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj (K S P) ⟶
            ((tensorRestrict k S R).mapHomologicalComplex _).obj
              (((extendScalars.{u, u, u} (extensionTensorMap P')).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj (K R P')))
          (t : ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring S)).obj
              (ModuleCat.of P.Ring S) →+
            ((Tor (ModuleCat.{u} P'.Ring) 1).obj (ModuleCat.of P'.Ring R)).obj
              (ModuleCat.of P'.Ring R))
          (m : P.ker ⊗[P.Ring] S →+ P'.ker ⊗[P'.Ring] R),
          (∀ (n : ℕ) (v : Fin (n + 2) → P.Ring),
            ψ.f n ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app
                ((K S P).X n) ((e S P n).symm (PiTensorProduct.tprod k v))) =
              (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P')).unit.app
                ((K R P').X n) ((e R P' n).symm (PiTensorProduct.tprod k (g.toAlgHom ∘ v)))) ∧
          (∀ (N : ProjectiveResolution (ModuleCat.of P.Ring S))
            (N' : ProjectiveResolution (ModuleCat.of P'.Ring R))
            (φ : N.complex ⟶
              ((restrictScalars.{u, u, u} g.toRingHom).mapHomologicalComplex _).obj N'.complex),
            (∀ q : N.complex.X 0, (show R from N'.π.f 0 (φ.f 0 q)) =
              algebraMap S R (show S from N.π.f 0 q)) →
            ∀ (z : (((tensorLeft (ModuleCat.of P.Ring S)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N.complex).cycles 1)
              (z' : (((tensorLeft (ModuleCat.of P'.Ring R)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N'.complex).cycles 1) (q : N.complex.X 1),
              (((tensorLeft (ModuleCat.of P.Ring S)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N.complex).iCycles 1 z = (1 : S) ⊗ₜ[P.Ring] q →
              (((tensorLeft (ModuleCat.of P'.Ring R)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N'.complex).iCycles 1 z' =
                  (1 : R) ⊗ₜ[P'.Ring] (show N'.complex.X 1 from φ.f 1 q) →
              t ((N.isoLeftDerivedObj (tensorLeft (ModuleCat.of P.Ring S)) 1).inv
                  ((((tensorLeft (ModuleCat.of P.Ring S)).mapHomologicalComplex
                    (ComplexShape.down ℕ)).obj N.complex).homologyπ 1 z)) =
                (N'.isoLeftDerivedObj (tensorLeft (ModuleCat.of P'.Ring R)) 1).inv
                  ((((tensorLeft (ModuleCat.of P'.Ring R)).mapHomologicalComplex
                    (ComplexShape.down ℕ)).obj N'.complex).homologyπ 1 z')) ∧
          (∀ (i : P.ker) (i' : P'.ker) (s : S), (i' : P'.Ring) = g.toAlgHom i →
            m (i ⊗ₜ[P.Ring] s) = i' ⊗ₜ[P'.Ring] algebraMap S R s) ∧
          (∀ x : (homologyFunctor (ModuleCat.{u} (S ⊗[k] S)) (-1)).obj (diagonalBaseChange P),
            (a R P').hom (((tensorRestrict k S R).mapDerivedCategoryHomologyIso (-1)).hom.app _
              ((homologyFunctor _ (-1)).map ((β S P).hom ≫
                (tensorRestrict k S R).extendToMapDerivedCategory ψ ≫
                  (tensorRestrict k S R).mapDerivedCategory.map (β R P').inv) x)) =
              t ((a S P).hom x)) ∧
          (∀ y, (b R P').hom (t y) = m ((b S P).hom y)) ∧
          ∀ y : P.ker ⊗[P.Ring] S, (show P'.Cotangent from (c R P').hom (m y)) =
            Algebra.Extension.Cotangent.map g (show P.Cotangent from (c S P).hom y) := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): the cohomology in positive degrees and the extension
classes.

Source statement: "Since $\mathcal{T}_{R/A}$ has no positive cohomology, […] As both $I/I^2$ and $R$
have diagonal $R$-bimodule structures, every $R$-linear morphism $\nu\colon I/I^2\to R$ is a
morphism of $R\otimes_k R$-modules.  Consequently, $\nu[2]\circ\theta_{R/A}$ yields an element of
$\operatorname{Ext}^2_{R\otimes_k R}(R,R)$."

The morphism of $R\otimes_kR$-modules is `ν'`, which has the same values as `ν`, and the element is
`conormalExtClass P ν`, on which Lemmas 4.5 and 4.6 rest. -/
theorem rmk_bar_notation_extension_class {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) :
    (∀ n : ℤ, 0 < n → Limits.IsZero ((homologyFunctor _ n).obj (diagonalBaseChange P))) ∧
    ∀ ν : P.Cotangent →ₗ[R] R,
      ∃ ν' : (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
          (ModuleCat.of R P.Cotangent) ⟶ diagonalModule k R,
        (∀ c : P.Cotangent, (show R from ν' c) = ν c) ∧
        Abelian.Ext.homEquiv (conormalExtClass P ν) =
          conormalConnectingHom P ≫ ((singleFunctor _ 0).map ν')⟦(2 : ℤ)⟧' := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): the triangle splits after forgetting one action.

Source statement: "Since $\operatorname{Ext}^2_R(R,I/I^2)=0$, [the truncation triangle] splits after
forgetting either of the two $R$-actions." -/
theorem rmk_bar_notation_splitting {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) :
    Subsingleton (Abelian.Ext (ModuleCat.of R R) (ModuleCat.of R P.Cotangent) 2) ∧
    (∃ s, s ≫ (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeft
      (R := k) (S := k) (A := R) (B := R)).toRingHom).mapDerivedCategory.map
        (conormalTruncationTriangle P).mor₂ = 𝟙 _) ∧
    ∃ s, s ≫ (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeRight
      (R := k) (A := R) (B := R)).toRingHom).mapDerivedCategory.map
        (conormalTruncationTriangle P).mor₂ = 𝟙 _ := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): the ring $R \otimes_k R$ of the example.

Source statement: "take $A=k[t]$ and $R=k[t]/(t^2)$.  Identify $A\otimes_k A$ with $k[x,y]$ where
$x=t\otimes1$ and $y=1\otimes t$.  Set $S:=R\otimes_k R\cong k[x,y]/(x^2,y^2)$." -/
theorem rmk_bar_notation_example_ring (k : Type u) [Field k] :
    ∃ e : (MvPolynomial (Fin 2) k ⧸ Ideal.span
          {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2, MvPolynomial.X 1 ^ 2}) ≃ₐ[k]
        (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) ⊗[k] (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}),
      e (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = Ideal.Quotient.mk _ X ⊗ₜ[k] 1 ∧
        e (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = 1 ⊗ₜ[k] Ideal.Quotient.mk _ X := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): the complex $\mathcal T_{R/A}$ of the example and the
minimal free resolution of $R$ over $S = R \otimes_k R$.

Source statement: "Indeed, take $A=k[t]$ and $R=k[t]/(t^2)$.  Identify $A\otimes_k A$ with $k[x,y]$
where $x=t\otimes1$ and $y=1\otimes t$. […] Using the free $A\otimes_k A$-module resolution
$0\to k[x,y]\xrightarrow{x-y}k[x,y]\to A\to0$ of the diagonal $A$-bimodule $A$, we obtain
$\mathcal{T}_{R/A}\cong(S\xrightarrow{x-y}S)$ in $D(S)$ where the terms are in degrees minus one and
zero. […] Since $I/I^2\cong R$, […] However, the annihilator of $x-y$ in $S$ is $(x+y)$, and the
annihilator of $x+y$ in $S$ is $(x-y)$.  Hence, the complex
$\cdots\to S\xrightarrow{x-y}S\xrightarrow{x+y}S\xrightarrow{x-y}S\to R\to0$ is a minimal free
resolution of $R$ over the local ring $S$."

The surjection $A=k[t]\to R$ with kernel $(t^2)$ is `φ`, and $x$ and $y$ in $S$ are `φ X ⊗ₜ 1` and
`1 ⊗ₜ φ X`.  In the order of the statement: $A\otimes_k A$ is $k[x,y]$; the sequence
$0\to k[x,y]\to k[x,y]\to A\to0$ is exact, that is, $x-y$ is a nonzerodivisor and generates the
kernel of the multiplication $A\otimes_k A\to A$; $\mathcal T_{R/A}$ is the complex
$S\xrightarrow{x-y}S$ in degrees $-1$ and $0$; $I/I^2\cong R$; the two annihilators; the ring $S$ is
local, and `F` is the complex $\cdots\to S\xrightarrow{x-y}S\xrightarrow{x+y}S\xrightarrow{x-y}S$,
which the multiplication $S\to R$ makes a resolution of $R$; it is minimal: its differentials have
image in $\mathfrak mS$. -/
theorem rmk_bar_notation_example_minimal_resolution {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] {φ : k[X] →ₐ[k] R} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {X ^ 2}) :
    (∃ e : MvPolynomial (Fin 2) k ≃ₐ[k] k[X] ⊗[k] k[X],
      e (MvPolynomial.X 0) = X ⊗ₜ[k] 1 ∧ e (MvPolynomial.X 1) = 1 ⊗ₜ[k] X) ∧
    (X : k[X]) ⊗ₜ[k] (1 : k[X]) - (1 : k[X]) ⊗ₜ[k] (X : k[X]) ∈ nonZeroDivisors (k[X] ⊗[k] k[X]) ∧
    RingHom.ker (Algebra.TensorProduct.lmul' k (S := k[X])) =
      Ideal.span {(X : k[X]) ⊗ₜ[k] (1 : k[X]) - (1 : k[X]) ⊗ₜ[k] (X : k[X])} ∧
    Nonempty (diagonalBaseChange (Algebra.Extension.ofSurjective φ hφ) ≅
      Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        (ModuleCat.ofHom (LinearMap.mulLeft (R ⊗[k] R) (φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X)))
          (by simp))) ∧
    Nonempty ((Algebra.Extension.ofSurjective φ hφ).Cotangent ≃ₗ[R] R) ∧
    (∀ z : R ⊗[k] R, (φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X) * z = 0 ↔
      z ∈ Ideal.span {φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X}) ∧
    (∀ z : R ⊗[k] R, (φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X) * z = 0 ↔
      z ∈ Ideal.span {φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X}) ∧
    ∃ (_ : IsLocalRing (R ⊗[k] R)) (F : ChainComplex (ModuleCat.{u} (R ⊗[k] R)) ℕ)
      (e : ∀ n, F.X n ≃ₗ[R ⊗[k] R] R ⊗[k] R)
      (π : F ⟶ (ChainComplex.single₀ _).obj (diagonalModule k R)),
      (∀ (n : ℕ) (z : F.X (n + 1)), e n (F.d (n + 1) n z) =
        (if Even n then φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X else φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X) * e (n + 1) z) ∧
      (∀ z : R ⊗[k] R, (show R from π.f 0 ((e 0).symm z)) = Algebra.TensorProduct.lmul' k z) ∧
      QuasiIso π ∧
      ∀ n, LinearMap.range (F.d (n + 1) n).hom ≤
        IsLocalRing.maximalIdeal (R ⊗[k] R) • (⊤ : Submodule (R ⊗[k] R) (F.X n)) := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): $\mathcal T_{R/A}$ is perfect and `R` has infinite
projective dimension over $S = R \otimes_k R$.

Source statement: "In particular, $\mathcal{T}_{R/A}$ is perfect over $S$. […] Consequently, $R$ has
infinite projective dimension over $S$". -/
theorem rmk_bar_notation_example_perfect (k : Type u) [Field k] :
    StacksDraft.Perfect.IsPerfect (diagonalBaseChange
      (Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ k (Ideal.span {(X : k[X]) ^ 2}))
        Ideal.Quotient.mk_surjective)) ∧
    projectiveDimension (diagonalModule k (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})) = ⊤ := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): $\theta_{R/A}$ need not be zero.

Source statement: "Hence, $\theta_{R/A}$ need not be zero in $D(R\otimes_k R)$. […] Thus,
$\theta_{R/A}$ is nonzero in this example." -/
theorem rmk_bar_notation_example_nonzero (k : Type u) [Field k] :
    conormalConnectingHom
      (Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ k (Ideal.span {(X : k[X]) ^ 2}))
        Ideal.Quotient.mk_surjective) ≠ 0 := by
  sorry

/-- **Remark 4.3** (`rmk:bar_notation`): $\tau^{\geq -1} \mathcal T_{R/A}$ need not be a
complex of diagonal bimodules.

Source statement: "$\tau^{\geq -1}\mathcal{T}_{R/A}$ need not belong to the essential image of the
functor $D(R)\to D(R\otimes_k R)$ given by restriction of scalars along the multiplication morphism
$R\otimes_k R\to R$." -/
theorem rmk_bar_notation_essential_image (k : Type u) [Field k] :
    ¬ (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k
      (S := k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})).toRingHom).mapDerivedCategory.essImage
        (diagonalBaseChangeTruncGE
      (Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ k (Ideal.span {(X : k[X]) ^ 2}))
        Ideal.Quotient.mk_surjective)) := by
  sorry

end Remark

/-- **Lemma 4.4** (`lem:theta_functorial`), part (1) (`lem:theta_functorial_base`): the morphism
$\theta$ for two surjections onto the same algebra.

Source statement: "Let $A\to A^\prime\to R$ be surjections of finite type $k$-algebras.  Let $I$ and
$J$ respectively be the kernels of $A\to R$ and $A^\prime\to R$.  Set $\pi\colon I/I^2\to J/J^2$ to
be the natural morphism.  Then $\theta_{R/A^\prime}=\pi[2]\circ\theta_{R/A}$ in
$D(R\otimes_k R)$."

The surjections $A \to R$ and $A' \to R$ are the extensions `P` and `P'`, the homomorphism
$A \to A'$ is `g`, and $\pi$ is `conormalBimoduleMap g`.  Over a field `k` the hypotheses of
projectivity hold for all algebras. -/
theorem lem_theta_functorial_base {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P P' : Algebra.Extension.{u} k R} (g : P.Hom P') [Module.Projective k P.Ring]
    [Module.Projective k P'.Ring] [Module.Projective k R] :
    conormalConnectingHom P ≫ (conormalBimoduleMap g)⟦(2 : ℤ)⟧' = conormalConnectingHom P' := by
  sorry

/-- **Lemma 4.4** (`lem:theta_functorial`), part (2) (`lem:theta_functorial_target`): the morphism
$\theta$ for surjections from the same algebra onto two algebras.

Source statement: "Let $A\to A^\prime\to R$ be surjections of finite type $k$-algebras.  […]  Let
$I^\prime$ and $I$ respectively be the kernels of $A\to A^\prime$ and $A\to R$.  Write
$q\colon A^\prime\to R$ for the quotient morphism and
$\iota\colon I^\prime/(I^\prime)^2\to I/I^2$ for the natural morphism.  Then
$\theta_{R/A}\circ q=\iota[2]\circ\theta_{A^\prime/A}$ in $D(A^\prime\otimes_k A^\prime)$ (here
$\mathcal{T}_{R/A}$ is regarded as an $A^\prime$-bimodule by restriction of scalars)."

The algebra $A'$ is `S`, the surjections $A \to A'$ and $A \to R$ are the extensions `P` and `P'`,
and `g` is the identity of `A` in the source, here any homomorphism over `S → R`.  The morphism `q`
is `diagonalSquareMap`, $\iota$ is `conormalBimoduleSquareMap g`, and `tensorRestrict` is the
restriction of scalars, which commutes with the shift by `commShiftIso`.  Over a field `k` the
hypotheses of projectivity hold for all algebras. -/
theorem lem_theta_functorial_target {k S R : Type u} [CommRing k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    {P : Algebra.Extension.{u} k S} {P' : Algebra.Extension.{u} k R} (g : P.Hom P')
    [Module.Projective k P.Ring] [Module.Projective k P'.Ring] [Module.Projective k S]
    [Module.Projective k R] :
    conormalConnectingHom P ≫ (conormalBimoduleSquareMap g)⟦(2 : ℤ)⟧' =
      diagonalSquareMap k S R ≫
        (tensorRestrict k S R).mapDerivedCategory.map (conormalConnectingHom P') ≫
          ((tensorRestrict k S R).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ := by
  sorry

/-- **Lemma 4.5** (`lem:hypersurface`): the exact sequence of a hypersurface.

Source statement: "Let $A\to R$ be a surjection of finite type $k$-algebras with kernel $I=(f)$
where $f$ is a nonzerodivisor in $A$.  Denote by $\nu\colon I/I^2\to R$ the morphism determined by
sending the class of $f$ to $1$.  Set $\chi:=\nu[2]\circ\theta_{R/A}$.  For all $M,N\in D(R)$ and
$n\in\mathbb{Z}$, the following sequence is exact:
$$\operatorname{Ext}^{n-2}_R(M,N) \xrightarrow{\chi} \operatorname{Ext}^{n}_R(M,N)
\xrightarrow{\rho} \operatorname{Ext}^{n}_A(M,N)$$
where $\chi$ sends $u\in\operatorname{Ext}_R^{n-2}(M,N)$ to
$u[2]\circ(\chi\otimes_R^{\mathbf{L}}M)$ and $\rho$ is restriction of scalars."

Here `n` stands for the source's $n - 2$.  Over a field `k` the hypotheses of projectivity hold for
all algebras. -/
theorem lem_hypersurface {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) [Module.Projective k P.Ring] [Module.Projective k R]
    {f : P.Ring} (hf : f ∈ nonZeroDivisors P.Ring) (hI : P.ker = Ideal.span {f}) (hfI : f ∈ P.ker)
    (ν : P.Cotangent →ₗ[R] R) (hν : ν (Algebra.Extension.Cotangent.mk ⟨f, hfI⟩) = 1)
    (M N : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    Function.Exact
      (fun u : M ⟶ N⟦n⟧ ↦ (diagonalExtOperator (conormalExtClass P ν) M ≫ u⟦(2 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app N :
          M ⟶ N⟦n + 2⟧))
      (fun u : ShiftedHom M N (n + 2) ↦
        u.map (ModuleCat.restrictScalars.{u, u, u} (algebraMap P.Ring R)).mapDerivedCategory) := by
  sorry

/-- **Lemma 4.6** (`lem:restriction`): the operators and restriction of scalars.

Source statement: "Let $A\to A^\prime\to R$ be surjections of finite type $k$-algebras.  Denote by
$I^\prime$ and $I$ respectively the kernels of $A\to A^\prime$ and $A\to R$.  Write
$q\colon A^\prime\to R$ and $\iota\colon I^\prime/(I^\prime)^2\to I/I^2$ for the natural morphisms.
Set $\nu^\prime\colon I^\prime/(I^\prime)^2\to A^\prime$ to be $A^\prime$-linear and
$\nu\colon I/I^2\to R$ be $R$-linear where $\nu\circ\iota=q\circ\nu^\prime$,
$\xi^\prime:=\nu^\prime[2]\circ\theta_{A^\prime/A}$, and $\xi:=\nu[2]\circ\theta_{R/A}$.  For every
$M\in D(R)$, the restriction of scalars of $\xi\otimes_R^{\mathbf{L}}M$ agrees with
$\xi^\prime\otimes_{A^\prime}^{\mathbf{L}}M$ in $D(A^\prime)$."

The notation is that of Lemma 4.4, part (2): $A'$ is `S`, and `g` is the identity of `A` in the
source.  Over a field `k` the hypotheses of projectivity hold for all algebras. -/
theorem lem_restriction {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S]
    [Algebra k R] [Algebra S R] [IsScalarTower k S R] {P : Algebra.Extension.{u} k S}
    {P' : Algebra.Extension.{u} k R} (g : P.Hom P') [Module.Projective k P.Ring]
    [Module.Projective k P'.Ring] [Module.Projective k S] [Module.Projective k R]
    (ν' : P.Cotangent →ₗ[S] S) (ν : P'.Cotangent →ₗ[R] R)
    (h : ∀ c : P.Cotangent, ν (Algebra.Extension.Cotangent.map g c) = algebraMap S R (ν' c))
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
          (diagonalExtOperator (conormalExtClass P' ν) M) ≫
        ((ModuleCat.restrictScalars.{u, u, u}
          (algebraMap S R)).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app M =
      diagonalExtOperator (conormalExtClass P ν')
        ((ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj M) := by
  sorry

/-- **Theorem 4.7** (`thm:finite_generation`): finite generation over the ring of operators.

Source statement: "Let $B$ be a regular finite type $k$-algebra. Suppose $f_1,\ldots,f_c$ is a
regular sequence in $B$. Set $R:=B/(f_1,\ldots,f_c)$. There exist
$\chi_1,\ldots,\chi_c\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$ such that for all
$M,N\in D^b_{\operatorname{coh}}(R)$, the graded module
$\oplus_{n\in\mathbb{Z}}\operatorname{Ext}^n_R(M,N)$ is finitely generated over the polynomial ring
$R[t_1,\ldots,t_c]$ where each formal variable $t_i$ has degree two and acts via
$\chi_i\otimes_R^{\mathbf{L}}-$."

This reads as the printed statement as follows.  The four conditions on the module structure over
$R[t_1, \ldots, t_c]$ say that it is compatible with the one over $R$, that $t_i$ acts by
$u \mapsto u[2] \circ (\chi_i \otimes^{\mathbf L}_R M)$, that it is graded with $t_i$ in degree two,
and that the module is finitely generated.  The first two determine the module structure, as the
$t_i$ generate the polynomial ring over $R$.  The ring $R$ is given by a surjection $B \to R$ with
kernel $(f_1, \ldots, f_c)$, and the sequence may be weakly regular, so that $R = 0$ is allowed. -/
theorem thm_finite_generation {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [IsRegularRing B] {fs : List B}
    (hfs : RingTheory.Sequence.IsWeaklyRegular B fs) {R : Type u} [CommRing R] [Algebra k R]
    (φ : B →ₐ[k] R) (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.ofList fs) :
    ∃ χ : Fin fs.length → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2,
      ∀ M N : DerivedCategory (ModuleCat.{u} R),
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M →
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N →
        ∃ _ : Module (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)),
          IsScalarTower R (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) ∧
          (∀ (i : Fin fs.length) (n : ℤ) (u : M ⟶ N⟦n⟧),
            (MvPolynomial.X i : MvPolynomial (Fin fs.length) R) •
                DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u =
              DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2)
                (diagonalExtOperator (χ i) M ≫ u⟦(2 : ℤ)⟧' ≫
                  (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app
                    N)) ∧
          SetLike.GradedSMul (fun e : ℤ ↦ MvPolynomial.weightedHomogeneousSubmodule R
              (fun _ : Fin fs.length ↦ (2 : ℤ)) e)
            (fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n)) ∧
          Module.Finite (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) := by
  sorry

end

end Lan26l
