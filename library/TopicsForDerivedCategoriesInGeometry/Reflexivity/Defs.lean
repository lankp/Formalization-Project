/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import Preliminaries.Tags.Attribute

/-!
# Derived reflexive complexes

The vocabulary on reflexivity of the results of [GL26] stated in `preprints/`: the canonical
morphism `E ⟶ R𝓗om(R𝓗om(E, A), A)` on `D(X)` and on `D_qc(X)`, and derived `A`-reflexive complexes.
It holds definitions only; their API is in
`library/TopicsForDerivedCategoriesInGeometry/Reflexivity/Basic.lean` and
`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/PushforwardBiduality.lean`,
which import this file.

## Main definitions

* `DCAG.Reflexivity.reflexMap`: the canonical morphism on `D(X)`, from the symmetry
  `DCAG.Reflexivity.braid` and the evaluation `DCAG.Reflexivity.evalMap`.
* `DCAG.Reflexivity.IsBoundedPseudoCoherent`,
  `DCAG.Reflexivity.IsDerivedReflexive`: bounded pseudo-coherent complexes and derived
  `A`-reflexive complexes.
* `DCAG.Reflexivity.qcReflexMapOfAdj`: the canonical morphism on `D_qc(X)`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Reflexivity

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- The symmetry `E ⊗^L F ≅ F ⊗^L E` of `⊗^L` (Stacks 0FPT; `AlgebraicSpace.tensorBraiding`). -/
abbrev braid (E F : D B S hS X) : tensorObj E F ≅ tensorObj F E :=
  ((tensorBraiding X).app E).app F

/-- **The evaluation** `R𝓗om(E, A) ⊗^L E ⟶ A`: the counit of `- ⊗^L E ⊣ R𝓗om(E, -)`
(Stacks 08J8). -/
def evalMap (E A : D B S hS X) : tensorObj (sheafHomObj E A) E ⟶ A :=
  (tensorSheafHomAdj E).counit.app A

/-- **The canonical morphism** `E ⟶ R𝓗om(R𝓗om(E, A), A)` (GL26, Remark after Definition 8.1):
the transpose under `- ⊗^L R𝓗om(E, A) ⊣ R𝓗om(R𝓗om(E, A), -)` of the symmetry followed by the
evaluation, `E ⊗^L R𝓗om(E, A) ≅ R𝓗om(E, A) ⊗^L E ⟶ A`. -/
def reflexMap (E A : D B S hS X) : E ⟶ sheafHomObj (sheafHomObj E A) A :=
  (tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A
    ((braid E (sheafHomObj E A)).hom ≫ evalMap E A)

/-- **A bounded pseudo-coherent complex** on `X`: pseudo-coherent (Stacks 08FT) with bounded
cohomology. -/
def IsBoundedPseudoCoherent (E : D B S hS X) : Prop :=
  DerivedCategoryB.IsBounded E ∧ AlgebraicSpace.IsPseudoCoherent X E

/-- **Definition 8.1** (`def:homologically_reflexive`).  Let `X` be an algebraic space and
`E, A ∈ D(X)`.  `E` is **derived `A`-reflexive** if
1. the canonical morphism `E ⟶ R𝓗om(R𝓗om(E, A), A)` is an isomorphism, and
2. `E` and `R𝓗om(E, A)` are bounded pseudo-coherent complexes.

Source statement: Let $X$ be an algebraic space and $E,A\in D(X)$. We say that $E$ is
\textbf{derived $A$-reflexive} if the following hold: (1) the canonical morphism \begin{displaymath}
E\to \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} ( \operatorname{\mathbb{R}\mathcal{H}\!
\mathit{om}}(E, A) , A) \end{displaymath} is an isomorphism (2) $E$ and
$\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, A)$ are bounded pseudocoherent complexes. -/
@[paper GL26 "def:homologically_reflexive"]
structure IsDerivedReflexive (E A : D B S hS X) : Prop where
  isIso_reflexMap : IsIso (reflexMap E A)
  boundedPseudoCoherent : IsBoundedPseudoCoherent E
  boundedPseudoCoherent_sheafHom : IsBoundedPseudoCoherent (sheafHomObj E A)

/-- **The canonical morphism `E ⟶ 𝐑𝓗om(𝐑𝓗om(E, A), A)` of `D_qc(X)`** ([GL26, proof of
Proposition 5.16]), for right adjoints `H = 𝐑𝓗om(E, -)` of `- ⊗^L E` and `H' = 𝐑𝓗om(H A, -)` of
`- ⊗^L H A`: the transpose of the symmetry followed by the evaluation. -/
def qcReflexMapOfAdj {E : (Dqc X).FullSubcategory}
    {H H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj₁ : tensorQcRight E ⊣ H)
    (A : (Dqc X).FullSubcategory) (adj₂ : tensorQcRight (H.obj A) ⊣ H') : E ⟶ H'.obj A :=
  adj₂.homEquiv E A ((AlgebraicSpace.braidQc E).hom.app _ ≫ adj₁.counit.app A)

end DCAG.Reflexivity
