/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration

/-!
# The internal Hom of `D_qc(X)` represents the tensor product: GL26, Lemma 2.11

Let `X` be an algebraic space whose inclusion `i : D_qc(X) ⟶ D(X)` has a right adjoint `Q`, as for
`X` quasi-compact and quasi-separated (Stacks 0CR4).  This file states Lemma 2.11
(`lem:internal_hom`) of [GL26] for every such `Q`.

## Main definitions

* `qcHomIso`: a right adjoint of `- ⊗^L E` on `D_qc(X)` is `Q ∘ R𝓗om(i E, i -)`.
* `qcHomIsoSheafHomObj`: its value at `L` is `R𝓗om(i E, i L)` when the latter lies in `D_qc(X)`.
* `qcHomIsoSheafHomObjOfIsPseudoCoherent`: this holds for `E` pseudo-coherent and
  `L ∈ D^+_qc(X)` (Stacks 0A8A).

## References

* [GL26], Lemma 2.11.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

/-! ### The internal Hom of `D_qc(X)` and Lemma 2.11 -/

/-- **Lemma 2.11** (`lem:internal_hom`), main claim, as stated: for an algebraic space `X` such that
`i : D_qc(X) ⟶ D(X)` has a right adjoint `Q` (`adj : i ⊣ Q`) and `E ∈ D_qc(X)`, every right adjoint
`R` of `- ⊗^L E` on `D_qc(X)` (GL26's `𝐑𝓗om(E, -)`) satisfies `R ≅ Q(R𝓗om(i E, i -))`
(`AlgebraicSpace.tensorQcRightAdjointIsoQcHom`, by Stacks 08F5).

Source statement: Let $X$ be an algebraic space such that $i\colon D_{\operatorname{qc}}(X) \to
D(X)$ admits a right adjoint $Q\colon D(X) \to D_{\operatorname{qc}}(X)$ (e.g.\ $X$ quasi-compact
quasi-separated). For any $E,L\in D_{\operatorname{qc}}(X)$, there is a canonical isomorphism
\begin{displaymath} \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L) \to
Q(\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L))), \end{displaymath} where
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,-)$ is any right adjoint of
$(-)\otimes^{\mathbf{L}} E$ on $D_{\operatorname{qc}}(X)$. -/
@[paper GL26 "lem:internal_hom" "(main claim)"]
def qcHomIso {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) : R ≅ qcHom adj E :=
  tensorQcRightAdjointIsoQcHom adj E adjR

/-- **Lemma 2.11** (`lem:internal_hom`), "in particular", as stated: in the situation of `qcHomIso`,
if `R𝓗om(i E, i L)` has quasi-coherent cohomology, then `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`
(`AlgebraicSpace.tensorQcRightAdjointObjIsoSheafHomObjOfDqc`, by Stacks 08F5).

Source statement: Let $X$ be an algebraic space such that $i\colon D_{\operatorname{qc}}(X) \to
D(X)$ admits a right adjoint $Q\colon D(X) \to D_{\operatorname{qc}}(X)$ (e.g.\ $X$ quasi-compact
quasi-separated). [...] In particular, if $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}
(i(E),i(L))$ has quasi-coherent cohomology, then \begin{displaymath}
i(\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L)) \cong
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L)). \end{displaymath} -/
@[paper GL26 "lem:internal_hom" "(in particular)"]
def qcHomIsoSheafHomObj {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (L : (Dqc X).FullSubcategory)
    (hEL : Dqc X (sheafHomObj E.obj L.obj)) :
    (Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  tensorQcRightAdjointObjIsoSheafHomObjOfDqc adj E adjR L hEL

/-- **Lemma 2.11** (`lem:internal_hom`), last sentence, as stated: in the situation of `qcHomIso`,
for `E` pseudo-coherent and `L ∈ D^+_qc(X)`, `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`
(`AlgebraicSpace.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`, by Stacks 08F5 and 0A8A).

Source statement: Let $X$ be an algebraic space such that $i\colon D_{\operatorname{qc}}(X) \to
D(X)$ admits a right adjoint $Q\colon D(X) \to D_{\operatorname{qc}}(X)$ (e.g.\ $X$ quasi-compact
quasi-separated). [...] In particular, if $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}
(i(E),i(L))$ has quasi-coherent cohomology, then \begin{displaymath}
i(\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L)) \cong
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L)). \end{displaymath} This happens if
$E$ is pseudocoherent and $L\in D^+_{\operatorname{qc}}(X)$, see
\cite[\href{https://stacks.math.columbia.edu/tag/0A8A}{Tag 0A8A}]{StacksProject}.

This is the last of the quoted sentences. -/
@[paper GL26 "lem:internal_hom" "(last sentence)"]
def qcHomIsoSheafHomObjOfIsPseudoCoherent {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)
    (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (hE : IsPseudoCoherent X E.obj)
    (L : (Dqc X).FullSubcategory) (hL : DplusQc X L.obj) :
    (Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent adj E
      adjR hE L hL

end DCAG.AlgebraicSpace
