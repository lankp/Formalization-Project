/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonPerfectDual
public import TopicsForDerivedCategoriesInGeometry.Duality.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations

/-!
# The map `χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)` over algebraic spaces

Guisado Villalgordo–Lank (GL26), **Lemma 2.24** (`lem:neeman189`; [Nee23, Theorem 1.8.9]), first
half: for `f : Y ⟶ X` and `E, G ∈ D_qc(X)` there is a morphism
`χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)`, bifunctorial in `(E, G)`, which is an isomorphism if `E`
is perfect.  (The second half, `σ` for `f^!`, is
`library/TopicsForDerivedCategoriesInGeometry/Duality/Sigma.lean`.)

## Main definitions

* `chi f hf E G`: the map `χ(f,E,G)`, AxiomMath's two-variable map of Stacks 0E5P
  (`PullbackComparisonData.compareWithPullbackTensor`), for the data of `f` on `D_qc`
  (`quasicoherentPullbackComparisonData`) and the adjunction `Rf_* ⊣ f^×` of this library
  (`Duality.upperTimesAdj`): the map adjoint to the inverse of the projection formula
  `Rf_*(Lf^*E ⊗^L f^×G) ≅ E ⊗^L Rf_*f^×G` (Stacks 08IN) followed by `E ⊗^L` the trace
  `Rf_*f^×G ⟶ G`.  This is Neeman's `χ` ([Nee23, Theorem 1.8.10]; Lipman's map (4.7.3)).

## Main results

* `chi_naturality`: bifunctoriality (AxiomMath's `compareWithPullbackTensor_naturality`).
* `isIso_chi_of_perf`: **`χ(f,E,G)` is an isomorphism for `E` perfect** (Stacks 0E5Q, AxiomMath's
  `isIso_quasicoherentDerivedCompareWithPullbackTensor_of_isPerfect`).  The `f^×` of this library
  is, by definition, AxiomMath's right adjoint `quasicoherentDerivedRightAdjoint` (both are
  `Functor.rightAdjoint` of the same functor; the `IsLeftAdjoint` instances are proofs, equal by
  proof irrelevance), so AxiomMath's theorem applies verbatim.

`isIso_chi_of_perf`: `χ(f,E,G)` is an isomorphism for perfect `E`, for `f : Y ⟶ X` with `Y`
quasi-compact quasi-separated and `X` quasi-separated (`IsQcqsHom`);
`isIso_chi_of_perf_of_isNoethSepFpHom` is the case of separated morphisms of finite presentation
between Noetherian algebraic spaces (`IsNoethSepFpHom.isQcqsHom`).

## Implementation notes

### Formal statements

`⊗^L` on `D_qc` is AxiomMath's `quasicoherentDerivedTensor` (the restriction of this library's
`AlgebraicSpace.tensor`; its value at `E` is this library's `AlgebraicSpace.tensorQc E` by
definition, `tensorQcBi_obj`).

## References

* [Nee23] Theorems 1.8.9 and 1.8.10.
* [GL26] Lemma 2.24.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08IN, 0E55, 0E5P, 0E5Q.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

/-- The bifunctor `tensorQcBi` at `E` is this library's `E ⊗^L - : D_qc(X) ⥤ D_qc(X)`. -/
theorem tensorQcBi_obj {X : AlgebraicSpaces B S hS} (E : (AlgebraicSpace.Dqc X).FullSubcategory) :
    (tensorQcBi B S hS X).obj E = tensorQc E :=
  rfl

/-- **`χ` is bifunctorial** (GL26 `lem:neeman189`): natural in `E` and in `G` jointly
(AxiomMath's `PullbackComparisonData.compareWithPullbackTensor_naturality`, Stacks 0E5P). -/
theorem chi_naturality {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f)
    {E E' G G' : (AlgebraicSpace.Dqc Y).FullSubcategory} (h : E ⟶ E') (g : G ⟶ G') :
    ((tensorQcBi B S hS X).map ((pullQc f).map h)).app ((upperTimes f hf).obj G) ≫
        ((tensorQcBi B S hS X).obj ((pullQc f).obj E')).map ((upperTimes f hf).map g) ≫
          chi f hf E' G' =
      chi f hf E G ≫
        (upperTimes f hf).map (((tensorQcBi B S hS Y).map h).app G ≫
          ((tensorQcBi B S hS Y).obj E').map g) := by
  rw [chi_eq, chi_eq]
  exact (chiData f hf).compareWithPullbackTensor_naturality (upperTimesAdj f hf) h g

/-- **Lemma 2.24, `χ`** (`lem:neeman189`): for a quasi-compact and quasi-separated morphism
`f : X ⟶ Y` from a quasi-compact quasi-separated space to a quasi-separated one and
`E, G ∈ D_qc(Y)` with `E` perfect, `χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)` is an
isomorphism ([Stacks, Tag 0E5Q]).

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces with $Y$ quasi-compact
quasi-separated and $X$ quasi-separated. Denote by $f^\times$ the right adjoint of
$\mathbf{R}f_\ast\colon D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$
\cite[\href{https://stacks.math.columbia.edu/tag/0E55}{Tag 0E55}]{StacksProject}. Choose $E,G\in
D_{\operatorname{qc}}(X)$. There exists a bifunctorial morphism \begin{displaymath}
\chi(f,E,G)\colon \mathbf{L}f^\ast E \otimes^{\mathbf{L}} f^\times G \to f^\times
(E\otimes^{\mathbf{L}} G), \end{displaymath} which is an isomorphism if $E$ is perfect
\cite[\href{https://stacks.math.columbia.edu/tag/0E5P}{Tags 0E5P} and
\href{https://stacks.math.columbia.edu/tag/0E5Q}{0E5Q}]{StacksProject}. -/
@[paper GL26 "lem:neeman189" "(χ, E perfect)"]
theorem isIso_chi_of_perf {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQcqsHom f)
    (E G : (AlgebraicSpace.Dqc Y).FullSubcategory) (hE : AlgebraicSpace.Perf Y E.obj) : IsIso
      (chi f hf E G) := by
  rw [chi_eq]
  exact isIso_quasicoherentDerivedCompareWithPullbackTensor_of_isPerfect f
    hf.srcQc hf.srcQs hf.tgtQs E hE G

/-- **Lemma 2.24, `χ`, for 1-morphisms of `(Sp/S)_{Noeth,sep,fp}`** (`lem:neeman189`): for
`f : Y ⟶ X` a 1-morphism of `(Sp/S)_{Noeth,sep,fp}` and `E, G ∈ D_qc(X)`, the bifunctorial map
`χ(f,E,G) : Lf^*E ⊗^L f^×G ⟶ f^×(E ⊗^L G)` is an isomorphism if `E` is perfect. -/
theorem isIso_chi_of_perf_of_isNoethSepFpHom {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsNoethSepFpHom f) (E G : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hE : AlgebraicSpace.Perf X E.obj) :
    IsIso (chi f hf.isQcqsHom E G) :=
  isIso_chi_of_perf f hf.isQcqsHom E G hE

end DCAG.Duality

#print axioms DCAG.Duality.chi_naturality
#print axioms DCAG.Duality.isIso_chi_of_perf
#print axioms DCAG.Duality.isIso_chi_of_perf_of_isNoethSepFpHom
