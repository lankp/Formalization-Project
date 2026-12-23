/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Defs
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Tactic.TFAE

/-!
# The numbered results of [GL26] stated so far

Each numbered result of [GL26] stated against the vocabulary of the `Defs.lean` files and
proved by `sorry`: the challenge of Lake's comparator (`comparator/GL26.json`), whose solution is
`FourierMukaiTest/Comparator/GL26.lean`.  A theorem is named by the TeX label of its result, with
`:` and `-` written `_` (a result without a label by its kind and number, with `.` written `_`,
as `remark_4_9`), and by the part of an item the library states separately.  The results not
stated here are listed, with the reason, in `Preprints/GL26.todo`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

section

open RelativeFM
open CategoryTheory CategoryTheory.Limits
universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- **Lemma 2.3(1)** (`lem:subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts`), strict
fullness: `A_η = {A : η_A is an isomorphism}` is closed under isomorphisms.

Source statement: Let $\eta\colon F\Rightarrow G$ be a natural transformation of functors
$\mathcal{A}\overset{F}{\underset{G}{\rightrightarrows}}\mathcal{B}$ of categories, where
$\mathcal{B}$ has zero morphisms (e.g.\ $\mathcal{B}$ is preadditive).  Let $I$ be a set.  Assume
$\mathcal{A}$ has $I$-coproducts and that $F,G$ preserve them.  Then the full subcategory
$\mathcal{A}_\eta := \{ A\in \mathcal{A} : \eta_A\textrm{ is an isomorphism} \}$ is strictly
full and is closed under $I$-coproducts and $I$-cofactors.  (This last thing means if
$\coprod_{i\in I}A_i$ lies in $\mathcal{A}_\eta$, then so does each $A_i$.) -/
theorem lem_subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts_strictly_full
    {F G : C ⥤ D} (η : F ⟶ G) :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X : C ↦ IsIso (η.app X)) := by
  sorry

/-- **Lemma 2.3(1)** (`lem:subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts`),
coproducts: if `η` is an isomorphism at every `A i`, and `F`, `G` preserve `∐ A`, it is one at
`∐ A`.

Source statement: Let $\eta\colon F\Rightarrow G$ be a natural transformation of functors
$\mathcal{A}\overset{F}{\underset{G}{\rightrightarrows}}\mathcal{B}$ of categories, where
$\mathcal{B}$ has zero morphisms (e.g.\ $\mathcal{B}$ is preadditive).  Let $I$ be a set.  Assume
$\mathcal{A}$ has $I$-coproducts and that $F,G$ preserve them.  Then the full subcategory
$\mathcal{A}_\eta := \{ A\in \mathcal{A} : \eta_A\textrm{ is an isomorphism} \}$ is strictly
full and is closed under $I$-coproducts and $I$-cofactors.  (This last thing means if
$\coprod_{i\in I}A_i$ lies in $\mathcal{A}_\eta$, then so does each $A_i$.) -/
theorem lem_subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts_coproducts
    {F G : C ⥤ D} (η : F ⟶ G) {I : Type w} (A : I → C) [HasCoproduct A]
    [PreservesColimit (Discrete.functor A) F] [PreservesColimit (Discrete.functor A) G]
    [∀ i, IsIso (η.app (A i))] : IsIso (η.app (∐ A)) := by
  sorry

/-- **Lemma 2.3(1)** (`lem:subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts`),
cofactors: if `η` is an isomorphism at `∐ A`, preserved by `F` and `G`, and the target has zero
morphisms, it is one at every `A i`.

Source statement: Let $\eta\colon F\Rightarrow G$ be a natural transformation of functors
$\mathcal{A}\overset{F}{\underset{G}{\rightrightarrows}}\mathcal{B}$ of categories, where
$\mathcal{B}$ has zero morphisms (e.g.\ $\mathcal{B}$ is preadditive).  Let $I$ be a set.  Assume
$\mathcal{A}$ has $I$-coproducts and that $F,G$ preserve them.  Then the full subcategory
$\mathcal{A}_\eta := \{ A\in \mathcal{A} : \eta_A\textrm{ is an isomorphism} \}$ is strictly
full and is closed under $I$-coproducts and $I$-cofactors.  (This last thing means if
$\coprod_{i\in I}A_i$ lies in $\mathcal{A}_\eta$, then so does each $A_i$.) -/
theorem lem_subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts_cofactors
    [HasZeroMorphisms D] {F G : C ⥤ D} (η : F ⟶ G) {I : Type w} (A : I → C) [HasCoproduct A]
    [PreservesColimit (Discrete.functor A) F] [PreservesColimit (Discrete.functor A) G]
    [IsIso (η.app (∐ A))] (i : I) : IsIso (η.app (A i)) := by
  sorry

end

section

open RelativeFM RelativeFM.Trinatural
open CategoryTheory CategoryTheory.Limits
universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D]
variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] [G.IsTriangulated] in
/-- **Lemma 2.3(2)** (`lem:subcat_where_trinat_is_iso_is_localizing`), localizing part.  The
iso-locus of a trinatural transformation is closed under coproducts that the two functors preserve;
since it is triangulated (`isoLocus_isTriangulated`) and thick (`isoLocus_isStableUnderRetracts`),
it is a localizing subcategory whenever `C` has the relevant coproducts.

Source statement: Let $\eta\colon F\Rightarrow G$ be a trinatural transformation of triangulated
functors $\mathcal{A}\overset{F}{\underset{G}{\rightrightarrows}}\mathcal{B}$. The full subcategory
\begin{displaymath} \mathcal{A}_\eta := \{ A\in \mathcal{A} : \eta_A\textrm{ is an isomorphism} \}
\end{displaymath} is a thick triangulated subcategory of $\mathcal{A}$. If $\mathcal{A}$ has small
coproducts and $F,G$ preserve small coproducts, then $\mathcal{A}_\eta$ is localizing. -/
theorem lem_subcat_where_trinat_is_iso_is_localizing_coproducts
    (η : Trinatural F G) {I : Type w} (A : I → C)
    [HasCoproduct A]
    [PreservesColimit (Discrete.functor A) F]
    [PreservesColimit (Discrete.functor A) G]
    (h : ∀ i, IsIso (η.toNatTrans.app (A i))) :
    IsIso (η.toNatTrans.app (∐ A)) := by
  sorry

end

section

open RelativeFM RelativeFM.Trinatural
open CategoryTheory Limits Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] [G.IsTriangulated] in
/-- **Lemma 2.3(2)** (`lem:subcat_where_trinat_is_iso_is_localizing`), binary direct-summand part.
If a trinatural transformation is an isomorphism at `X ⊞ Y`, then it is an isomorphism at `X`. The
proof uses only naturality and the retract `X ⇄ X ⊞ Y`.

Source statement: Let $\eta\colon F\Rightarrow G$ be a trinatural transformation of triangulated
functors $\mathcal{A}\overset{F}{\underset{G}{\rightrightarrows}}\mathcal{B}$. The full subcategory
\begin{displaymath} \mathcal{A}_\eta := \{ A\in \mathcal{A} : \eta_A\textrm{ is an isomorphism} \}
\end{displaymath} is a thick triangulated subcategory of $\mathcal{A}$. If $\mathcal{A}$ has small
coproducts and $F,G$ preserve small coproducts, then $\mathcal{A}_\eta$ is localizing. -/
theorem lem_subcat_where_trinat_is_iso_is_localizing_direct_summands (η : Trinatural F G) (X Y : C)
    [HasBinaryBiproduct X Y] (h : IsIso (η.toNatTrans.app (X ⊞ Y))) :
    IsIso (η.toNatTrans.app X) := by
  sorry

end

section

open RelativeFM RelativeFM.Trinatural
open CategoryTheory Limits Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]
variable (η : Trinatural F G)

/-- **Lemma 2.3(2)** (`lem:subcat_where_trinat_is_iso_is_localizing`) (triangulated part): for a
trinatural transformation `η` between triangulated functors, the full subcategory of objects at
which `η` is an isomorphism is a triangulated subcategory.

Source statement: Let $\eta\colon F\Rightarrow G$ be a trinatural transformation of triangulated
functors $\mathcal{A}\overset{F}{\underset{G}{\rightrightarrows}}\mathcal{B}$. The full subcategory
\begin{displaymath} \mathcal{A}_\eta := \{ A\in \mathcal{A} : \eta_A\textrm{ is an isomorphism} \}
\end{displaymath} is a thick triangulated subcategory of $\mathcal{A}$. If $\mathcal{A}$ has small
coproducts and $F,G$ preserve small coproducts, then $\mathcal{A}_\eta$ is localizing. -/
theorem lem_subcat_where_trinat_is_iso_is_localizing_triangulated : η.isoLocus.IsTriangulated := by
  sorry

end

section

open RelativeFM RelativeFM.Trinatural
open CategoryTheory Limits Pretriangulated
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
  [Preadditive D] [Preadditive E]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor E n).Additive]
  [Pretriangulated D] [Pretriangulated E]
variable {F G : D ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

/-- **Lemma 2.3(3)** (`lem:prewhiskering_by_ess_dense_reflects_isos`).  Let `L : C ⥤ D` be an
essentially dense triangulated functor (`IsEssentiallyDense`) and `η : F ⟶ G` a trinatural
transformation of triangulated functors `D ⥤ E`.  Then `η` is an isomorphism if and only if
`ηL` is, i.e. every component `η_{L(X)}` is an isomorphism.

As in GL26, this is an application of Lemma 2.3(2): the iso-locus of `η` is a thick
triangulated subcategory (`isoLocus_isTriangulated`, `isoLocus_isStableUnderRetracts`), so if
it contains `L(X)` it contains `⟨L(X)⟩₁`, and every object lies in some `⟨L(X)⟩₁`.

Source statement: Let \begin{displaymath} \begin{tikzcd}[cramped] {\mathcal{A}} & {\mathcal{B}} &
{\mathcal{C}} \arrow["F", from=1-1, to=1-2] \arrow[""{name=0, anchor=center, inner sep=0}, "{G_1}",
bend left=30, from=1-2, to=1-3] \arrow[""{name=1, anchor=center, inner sep=0}, "{G_2}"', bend
right=30, from=1-2, to=1-3] \arrow["\eta", shorten <=2pt, shorten >=2pt, Rightarrow, from=0, to=1]
\end{tikzcd} \end{displaymath} be a diagram in the $2$-category of triangulated categories. That, is
$F,G_1,G_2$ is are triangulated functors of triangulated categories and $\eta$ is a trinatural
transformation. Suppose $F$ is essentially dense. Then $\eta$ is an isomorphism if, and only if,
$\eta F$ is an isomorphism. -/
theorem lem_prewhiskering_by_ess_dense_reflects_isos [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated] (hL : IsEssentiallyDense L)
    (η : Trinatural F G) :
    IsIso (show F ⟶ G from η.toNatTrans) ↔ ∀ X : C, IsIso (η.toNatTrans.app (L.obj X)) := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.2(1)** (`lem:mates_bijection1`) in a bicategory.  For adjunctions `l₁ ⊣ r₁` (the
paper's `F ⊣ G`) and `l₂ ⊣ r₂` (`F' ⊣ G'`) and 1-morphisms `g` (`H`), `h` (`K`), the square of
bijections
```
Hom(F'H, KF)  ──≅──>  Hom(H, G'KF)
     │≅                    │≅
Hom(F'HG, K)  ──≅──>  Hom(HG, G'K)
```
commutes.  The horizontal bijections are `adj₂.homEquiv₂` and the vertical ones `adj₁.homEquiv₁`;
the left-hand side is the left-bottom composite, the right-hand side the top-right composite.  As
in the paper, both are `(G'Kε) ∘ (G'αG) ∘ (η'HG)`, by the functoriality of whiskering.

Source statement: The following diagram commutes: \begin{equation} \begin{tikzcd}
{\operatorname{Hom}(F^\prime H,KF)} & {\operatorname{Hom}(H,G^\prime KF)} \\
{\operatorname{Hom}(F^\prime HG,K)} & {\operatorname{Hom}(HG,G^\prime K)} \arrow["\cong", from=1-1,
to=1-2] \arrow["\cong"', from=1-1, to=2-1] \arrow["\cong", from=1-2, to=2-2] \arrow["\cong",
from=2-1, to=2-2] \end{tikzcd} \end{equation} where the bijections are given by \cite[Proposition
4.3.7, Remark 4.3.9]{Riehl:26}. -/
theorem lem_mates_bijection1 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    adj₂.homEquiv₂ ((α_ r₁ g l₂).hom ≫ adj₁.homEquiv₁ α) =
      adj₁.homEquiv₁ (adj₂.homEquiv₂ α ≫ (α_ l₁ h r₂).hom) := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.2(2)** (`lem:mates_bijection2`) in a bicategory: the diagonal of the square of
Lemma 7.2(1) is the mate bijection `α ↦ \overline{α}`, Mathlib's `Bicategory.mateEquiv`.  The
formulas `\overline{α} = (G'Kε) ∘ (G'αG) ∘ (η'HG)` and
`\overline{β} = (ε'KF) ∘ (F'βF) ∘ (F'Hη)` for the two mutually inverse maps are Mathlib's
`Bicategory.mateEquiv_apply'` and `Bicategory.mateEquiv_symm_apply'`.

Source statement: There is a canonical bijection \begin{align*} \{ \textrm{$2$-morphisms }
\alpha\colon F^\prime H\to KF \} &\cong \{ \textrm{$2$-morphisms } \beta\colon HG\to G^\prime K \}
\intertext{given by the mutually inverse maps} \alpha &\mapsto \overline{\alpha} =(G^\prime
K\epsilon) \circ (G^\prime\alpha G) \circ (\eta^\prime HG)\\ (\epsilon^\prime KF)\circ(F^\prime\beta
F)\circ(F^\prime H\eta) =\overline{\beta} &\mapsfrom\beta \end{align*} -/
theorem lem_mates_bijection2 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ α = adj₁.homEquiv₁ (adj₂.homEquiv₂ α ≫ (α_ l₁ h r₂).hom) := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.4** (`lem:morph_adj`), (1) ⇔ (2) ⇔ (3), in an arbitrary bicategory `𝒯`.  For
adjunctions `l₁ ⊣ r₁` (the paper's `F ⊣ G`) and `l₂ ⊣ r₂` (`F' ⊣ G'`), 1-morphisms `g` (`H`)
and `h` (`K`), and 2-morphisms `α : g ≫ l₂ ⟶ l₁ ≫ h` (`F'H ⟶ KF`) and
`β : r₁ ≫ g ⟶ h ≫ r₂` (`HG ⟶ G'K`), the following are equivalent: (1) `α` and `β` are mates
(Mathlib's `mateEquiv`); (2) the counit square commutes; (3) the unit square commutes.

Source statement: Let $\alpha\colon F^\prime H\to KF$ and $\beta\colon HG\to G^\prime K$ be
$2$-morphisms. Then the following conditions are equivalent: \begin{enumerate}[ label=(\arabic*),
ref=\thelemma(\arabic*) ] \item $\alpha$ and $\beta$ are mates. \item The following diagram
commutes: \begin{displaymath} \begin{tikzcd} {F^\prime HG} & KFG \\ {F^\prime G^\prime K} & {K.}
\arrow["{\alpha G}", from=1-1, to=1-2] \arrow["{F^\prime \beta}"', from=1-1, to=2-1]
\arrow["{K\epsilon}", from=1-2, to=2-2] \arrow["{\epsilon^\prime K}"', from=2-1, to=2-2]
\end{tikzcd} \end{displaymath} \item The following diagram commutes: \begin{displaymath}
\begin{tikzcd} H & {G^\prime F^\prime H} \\ HGF & {G^\prime KF.} \arrow["{\eta^\prime H}", from=1-1,
to=1-2] \arrow["{H\eta}"', from=1-1, to=2-1] \arrow["{G^\prime \alpha}", from=1-2, to=2-2]
\arrow["{\beta F}"', from=2-1, to=2-2] \end{tikzcd} \end{displaymath} \end{enumerate} Moreover, if
$\mathcal{T}$ is the $2$-category of categories, then the previous conditions are also equivalent to
\begin{enumerate}[ label=(\arabic*), ref=\thelemma(\arabic*) ] \setcounter{enumi}{3} \item For all
objects $c\in\mathcal{C}$ and $d\in\mathcal{D}$, the following diagram commutes: \begin{displaymath}
\begin{tikzcd} {\mathcal{D}(Fc,d)} & {\mathcal{C}(c,Gd)} \\ {\mathcal{D}^\prime(KFc,Kd)} &
{\mathcal{C}^\prime (Hc,HGd)} \\ {\mathcal{D}^\prime (F^\prime Hc,Kd)} & {\mathcal{C}^\prime
(Hc,G^\prime Kd).} \arrow["\cong", from=1-1, to=1-2] \arrow["K"', from=1-1, to=2-1] \arrow["H",
from=1-2, to=2-2] \arrow["{\alpha_c^\ast}"', from=2-1, to=3-1] \arrow["{\beta_{d,\ast}}", from=2-2,
to=3-2] \arrow["\cong", from=3-1, to=3-2] \end{tikzcd} \end{displaymath} where the top and bottom
isomorphisms are respectively induced by $\eta$ and $\eta^\prime$ (equivalently, the inverse
isomorphisms are respectively induced by $\epsilon$ and $\epsilon^\prime$). \end{enumerate} -/
theorem lem_morph_adj_1_3 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) :
    List.TFAE [mateEquiv adj₁ adj₂ α = β, CounitSquare adj₁ adj₂ α β,
      UnitSquare adj₁ adj₂ α β] := by
  sorry

end

section

open RelativeFM
open CategoryTheory CategoryTheory.Functor
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {F' : E ⥤ B} {G' : B ⥤ E}
  {H : C ⥤ E} {K : D ⥤ B}

/-- **Lemma 7.4** (`lem:morph_adj`).  For `α : F'H ⟶ KF` and `β : HG ⟶ G'K`
(Mathlib: `H ⋙ F' ⟶ F ⋙ K` and `G ⋙ H ⟶ K ⋙ G'`) the following are equivalent:
(1) `α` and `β` are mates; (2) the counit square commutes; (3) the unit square
commutes; (4) the ladder of Hom-sets commutes for all `c`, `d`.

Stated for the 2-category of categories (in which the paper also has (4)).

Source statement: For all objects $c\in\mathcal{C}$ and $d\in\mathcal{D}$, the following diagram
commutes: \begin{displaymath} \begin{tikzcd} {\mathcal{D}(Fc,d)} & {\mathcal{C}(c,Gd)} \\
{\mathcal{D}^\prime(KFc,Kd)} & {\mathcal{C}^\prime (Hc,HGd)} \\ {\mathcal{D}^\prime (F^\prime
Hc,Kd)} & {\mathcal{C}^\prime (Hc,G^\prime Kd).} \arrow["\cong", from=1-1, to=1-2] \arrow["K"',
from=1-1, to=2-1] \arrow["H", from=1-2, to=2-2] \arrow["{\alpha_c^\ast}"', from=2-1, to=3-1]
\arrow["{\beta_{d,\ast}}", from=2-2, to=3-2] \arrow["\cong", from=3-1, to=3-2] \end{tikzcd}
\end{displaymath} where the top and bottom isomorphisms are respectively induced by $\eta$ and
$\eta^\prime$ (equivalently, the inverse isomorphisms are respectively induced by $\epsilon$ and
$\epsilon^\prime$). -/
theorem lem_morph_adj4 (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    List.TFAE [mate adj adj' α = β, CounitSquare adj adj' α β,
      UnitSquare adj adj' α β, HomLadder adj adj' α β] := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d : B} {l : c ⟶ d} {r : d ⟶ c}

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`) in a bicategory, first half: the unit of an
adjunction `l ⊣ r` (the paper's `F ⊣ G`) is the right mate of the identity of `l`, under the
square with top `1`, bottom `l`, left `1 ⊣ 1` and right `l ⊣ r`.  (`𝟙 c ≫ 𝟙 c` and `𝟙 c` are
identified by the unitor.)

Source statement: The unit of an adjunction is the right mate of the identity transformation of the
left adjoint (dually, the analogous is true for the counit by swapping `left' and `right'). More
precisely: Let $(F,G,\eta,\epsilon)$ be an adjunction. Then the two pairs
$(\operatorname{id}_F,\eta)$ and $(\epsilon,\operatorname{id}_G)$ are mates respectively under the
diagrams \begin{displaymath} \begin{tikzcd} {\mathcal{C}} & {\mathcal{C}} &&& {\mathcal{D}} &
{\mathcal{C}} \\ {\mathcal{C}} & {\mathcal{D}} &&& {\mathcal{D}} & {\mathcal{D}\mathrlap{.}}
\arrow["{1_{\mathcal{C}}}", from=1-1, to=1-2] \arrow[""{name=0, anchor=center, inner sep=0},
"{1_{\mathcal{C}}}"', curve={height=6pt}, from=1-1, to=2-1] \arrow[""{name=1, anchor=center, inner
sep=0}, "F"', curve={height=6pt}, from=1-2, to=2-2] \arrow["G", from=1-5, to=1-6] \arrow[""{name=2,
anchor=center, inner sep=0}, "{1_\mathcal{D}}"', curve={height=6pt}, from=1-5, to=2-5]
\arrow[""{name=3, anchor=center, inner sep=0}, "F"', curve={height=6pt}, from=1-6, to=2-6]
\arrow[""{name=4, anchor=center, inner sep=0}, "{1_{\mathcal{C}}}"', curve={height=6pt}, from=2-1,
to=1-1] \arrow["F"', from=2-1, to=2-2] \arrow[""{name=5, anchor=center, inner sep=0}, "G"',
curve={height=6pt}, from=2-2, to=1-2] \arrow[""{name=6, anchor=center, inner sep=0},
"{1_\mathcal{D}}"', curve={height=6pt}, from=2-5, to=1-5] \arrow["{1_\mathcal{D}}"', from=2-5,
to=2-6] \arrow[""{name=7, anchor=center, inner sep=0}, "G"', curve={height=6pt}, from=2-6, to=1-6]
\arrow["\dashv"{description}, draw=none, from=0, to=4] \arrow["\dashv"{description}, draw=none,
from=1, to=5] \arrow["\dashv"{description}, draw=none, from=2, to=6] \arrow["\dashv"{description},
draw=none, from=3, to=7] \arrow["{\textrm{\normalsize and}}"{description}, draw=none, from=5, to=2]
\end{tikzcd} \end{displaymath} -/
theorem rem_unit_counit_is_mate_unit (adj : l ⊣ r) :
    mateEquiv (Bicategory.Adjunction.id c) adj (𝟙 (𝟙 c ≫ l)) = (λ_ (𝟙 c)).hom ≫ adj.unit := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d : B} {l : c ⟶ d} {r : d ⟶ c}

/-- **Remark 7.5(1)** (`rem:unit_counit_is_mate`) in a bicategory, second half: the counit of
`l ⊣ r` is the left mate of the identity of `r`, under the square with top `r`, bottom `1`,
left `1 ⊣ 1` and right `l ⊣ r`.  (`𝟙 d ≫ 𝟙 d` and `𝟙 d` are identified by the unitor.)

Source statement: The unit of an adjunction is the right mate of the identity transformation of the
left adjoint (dually, the analogous is true for the counit by swapping `left' and `right'). More
precisely: Let $(F,G,\eta,\epsilon)$ be an adjunction. Then the two pairs
$(\operatorname{id}_F,\eta)$ and $(\epsilon,\operatorname{id}_G)$ are mates respectively under the
diagrams \begin{displaymath} \begin{tikzcd} {\mathcal{C}} & {\mathcal{C}} &&& {\mathcal{D}} &
{\mathcal{C}} \\ {\mathcal{C}} & {\mathcal{D}} &&& {\mathcal{D}} & {\mathcal{D}\mathrlap{.}}
\arrow["{1_{\mathcal{C}}}", from=1-1, to=1-2] \arrow[""{name=0, anchor=center, inner sep=0},
"{1_{\mathcal{C}}}"', curve={height=6pt}, from=1-1, to=2-1] \arrow[""{name=1, anchor=center, inner
sep=0}, "F"', curve={height=6pt}, from=1-2, to=2-2] \arrow["G", from=1-5, to=1-6] \arrow[""{name=2,
anchor=center, inner sep=0}, "{1_\mathcal{D}}"', curve={height=6pt}, from=1-5, to=2-5]
\arrow[""{name=3, anchor=center, inner sep=0}, "F"', curve={height=6pt}, from=1-6, to=2-6]
\arrow[""{name=4, anchor=center, inner sep=0}, "{1_{\mathcal{C}}}"', curve={height=6pt}, from=2-1,
to=1-1] \arrow["F"', from=2-1, to=2-2] \arrow[""{name=5, anchor=center, inner sep=0}, "G"',
curve={height=6pt}, from=2-2, to=1-2] \arrow[""{name=6, anchor=center, inner sep=0},
"{1_\mathcal{D}}"', curve={height=6pt}, from=2-5, to=1-5] \arrow["{1_\mathcal{D}}"', from=2-5,
to=2-6] \arrow[""{name=7, anchor=center, inner sep=0}, "G"', curve={height=6pt}, from=2-6, to=1-6]
\arrow["\dashv"{description}, draw=none, from=0, to=4] \arrow["\dashv"{description}, draw=none,
from=1, to=5] \arrow["\dashv"{description}, draw=none, from=2, to=6] \arrow["\dashv"{description},
draw=none, from=3, to=7] \arrow["{\textrm{\normalsize and}}"{description}, draw=none, from=5, to=2]
\end{tikzcd} \end{displaymath} -/
theorem rem_unit_counit_is_mate_counit (adj : l ⊣ r) :
    mateEquiv (Bicategory.Adjunction.id d) adj (adj.counit ≫ (λ_ (𝟙 d)).inv) = 𝟙 (𝟙 d ≫ r) := by
  sorry

end

section

open RelativeFM
open CategoryTheory CategoryTheory.Functor
universe u

/-- **Remark 7.5(2)** (`rem:mate_of_iso_needs_not_be_iso`): the mate of an isomorphism need not
be an isomorphism.  There are categories `C`, `D`, an adjunction `F ⊣ G` and an isomorphism `α`
(the identity of `F`) whose right mate under the square with left `1 ⊣ 1` and right `F ⊣ G` is not
an isomorphism.

Source statement: It is not true in general that the mate of an isomorphism is an isomorphism.
By \ref{rem:unit_counit_is_mate}, any adjunction whose unit or counit is not an isomorphism is an
example of such behaviour (consider e.g. the free-forgetful adjunction of sets and groups). -/
theorem rem_mate_of_iso_needs_not_be_iso :
    ∃ (C D : Type (u + 1)) (_ : Category.{u} C) (_ : Category.{u} D) (F : C ⥤ D) (G : D ⥤ C)
      (adj : F ⊣ G) (α : 𝟭 C ⋙ F ⟶ 𝟭 C ⋙ F),
      IsIso α ∧ ¬ IsIso (mate Adjunction.id adj α) := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {a b c d : B} {f₁ : a ⟶ c} {u₁ : c ⟶ a} {f₂ : b ⟶ d} {u₂ : d ⟶ b}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}

/-- **Lemma 7.6** (`lem:taking_conjugates_is_taking_mates_twice`) in an arbitrary bicategory
`𝒯`.  For a square of 1-morphisms all of whose sides are right adjoints (the paper's
`q'_* = r₁`, `p'_* = u₁`, `p_* = u₂`, `q_* = r₂`, with left adjoints `l₁`, `f₁`, `f₂`, `l₂`),
taking the conjugate with respect to the composite adjunctions equals taking first the mate
with respect to `l₁ ⊣ r₁`, `l₂ ⊣ r₂` and then the mate with respect to `f₂ ⊣ u₂`,
`f₁ ⊣ u₁`: the triangle of bijections commutes.  This is Mathlib's
`Bicategory.iterated_mateEquiv_conjugateEquiv`.

Source statement: [{{\cite[Lemma 2.12]{Shulman:2011}}}] Suppose we have a $2$-category $\mathcal{T}$
and a diagram \begin{equation} \begin{tikzcd}[cramped] {X^\prime} & X \\ {Z^\prime} & {Z}
\arrow["{q^\prime_\ast}", from=1-1, to=1-2] \arrow["{p^\prime_\ast}"', from=1-1, to=2-1]
\arrow["{p_\ast}", from=1-2, to=2-2] \arrow["{q_\ast}"', from=2-1, to=2-2] \end{tikzcd}
\end{equation} of $1$-morphisms in $\mathcal{T}$, not necessarily commutative. Assume $u_\ast$ as a
left adjoint $u^\ast$, for $u\in\{p,p^\prime,q,q^\prime\}$. Then we have a commutative diagram of
bijections: \begin{equation} \begin{tikzcd}[cramped,row sep=2.25em]
{\operatorname{Hom}((p^\prime)^\ast q^\ast,(q^\prime)^\ast p^\ast)} && {\operatorname{Hom}(p_\ast
q_\ast^\prime,q_\ast p_\ast^\prime)} \\ & {\operatorname{Hom}(q^\ast p_\ast,p_\ast^\prime
(q^\prime)^\ast)} \arrow["{\textrm{conjugates}}", leftrightarrow, from=1-1, to=1-3]
\arrow["\def\arraystretch{0.8}\begin{array}{c} \textrm{mates w.r.t.}\\(p^\prime)^\ast\dashv
p^\prime_\ast\\p^\ast\dashv p_\ast \end{array}"', leftrightarrow, from=1-1, to=2-2]
\arrow["\def\arraystretch{0.8}\begin{array}{c} \textrm{mates w.r.t.}\\q^\ast\dashv
q_\ast\\(q^\prime)^\ast\dashv q_\ast^\prime \end{array}"', leftrightarrow, from=2-2, to=1-3]
\end{tikzcd} \end{equation} -/
theorem lem_taking_conjugates_is_taking_mates_twice
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁)
    (adj₄ : f₂ ⊣ u₂) :
    (mateEquiv adj₁ adj₂).trans (mateEquiv adj₄ adj₃) =
      conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) := by
  sorry

end

section

open RelativeFM
open CategoryTheory CategoryTheory.Bicategory
universe w₁ w₂ w₃ v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ w v u
variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
variable (B)

omit [Bicategory.Strict B] in
/-- **Lemma 7.8** (`lem:mates_double_cat_iso`): the mate correspondence of Lemma 7.2 sends
the vertical identity square of a horizontal morphism to the vertical identity square.  With the
three parts tagged next to it, and the bijectivity of `Bicategory.mateEquiv` (Lemma 7.2 (2)),
this is the content of `lAdjIsoRAdj`.

Source statement: The mate bijection of \Cref{lem:mates_bijection} induces an isomorphism
$\mathbb{L}\mathbf{Adj}_{\mathcal{T}}\cong\mathbb{R}\mathbf{Adj}_{\mathcal{T}}$ of double
categories.

Source statement: [{{\cite[Proposition 2.2]{Kelly/Street:1974}}}] The mate bijection of
\Cref{lem:mates_bijection} induces an isomorphism
$\mathbb{L}\mathbf{Adj}_{\mathcal{T}}\cong\mathbb{R}\mathbf{Adj}_{\mathcal{T}}$ of double
categories.\footnote{A \textbf{double functor} between double categories consists of assignments on
objects, on horizontal morphisms, on vertical morphisms, and on squares, which are compatible with
domains and codomains and preserve all compositions and identities strictly \cite[Definition
2.5]{Lyne:2026}. Double categories and double functors assemble into a $1$-category. Hence, the
notion of isomorphism of double categories is defined.} -/
theorem lem_mates_double_cat_iso_identity_squares_of_horizontal_morphisms {a b : B} (f : a ⟶ b) :
    mateEquiv (Adjunction.id a) (Adjunction.id b) ((ρ_ f).hom ≫ (λ_ f).inv) =
      (λ_ f).hom ≫ (ρ_ f).inv := by
  sorry

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]

/-- **Lemma 7.8** (`lem:mates_double_cat_iso`), the identity squares of vertical morphisms (adjunctions): the right mate of the horizontal identity square of an adjunction is the horizontal identity square (Mathlib's `Bicategory.mateEquiv_leftUnitor_hom_rightUnitor_inv`).

Source statement: [{{\cite[Proposition 2.2]{Kelly/Street:1974}}}] The mate bijection of
\Cref{lem:mates_bijection} induces an isomorphism
$\mathbb{L}\mathbf{Adj}_{\mathcal{T}}\cong\mathbb{R}\mathbf{Adj}_{\mathcal{T}}$ of double
categories.\footnote{A \textbf{double functor} between double categories consists of assignments on
objects, on horizontal morphisms, on vertical morphisms, and on squares, which are compatible with
domains and codomains and preserve all compositions and identities strictly \cite[Definition
2.5]{Lyne:2026}. Double categories and double functors assemble into a $1$-category. Hence, the
notion of isomorphism of double categories is defined.} -/
theorem lem_mates_double_cat_iso_identity_squares_of_vertical_morphisms {a b : B} {l : a ⟶ b}
    {r : b ⟶ a} (adj : l ⊣ r) :
    mateEquiv adj adj ((λ_ _).hom ≫ (ρ_ _).inv) = (ρ_ _).hom ≫ (λ_ _).inv := by
  sorry

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {a b c d e f : B} {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
variable {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} {l₃ : e ⟶ f} {r₃ : f ⟶ e}
variable (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)

/-- **Lemma 7.8** (`lem:mates_double_cat_iso`), horizontal composition: the right mate of a horizontal pasting of squares is the pasting of the right mates (Mathlib's `Bicategory.mateEquiv_vcomp`).

Source statement: [{{\cite[Proposition 2.2]{Kelly/Street:1974}}}] The mate bijection of
\Cref{lem:mates_bijection} induces an isomorphism
$\mathbb{L}\mathbf{Adj}_{\mathcal{T}}\cong\mathbb{R}\mathbf{Adj}_{\mathcal{T}}$ of double
categories.\footnote{A \textbf{double functor} between double categories consists of assignments on
objects, on horizontal morphisms, on vertical morphisms, and on squares, which are compatible with
domains and codomains and preserve all compositions and identities strictly \cite[Definition
2.5]{Lyne:2026}. Double categories and double functors assemble into a $1$-category. Hence, the
notion of isomorphism of double categories is defined.} -/
theorem lem_mates_double_cat_iso_horizontal_composition (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁)
    (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    mateEquiv adj₁ adj₃ (leftAdjointSquare.vcomp α β) =
      rightAdjointSquare.vcomp (mateEquiv adj₁ adj₂ α) (mateEquiv adj₂ adj₃ β) := by
  sorry

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {a : B} {b : B} {c : B} {d : B} {e : B} {f : B}
variable {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
variable {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : d ⟶ e} {r₂ : e ⟶ d}
variable {l₃ : b ⟶ c} {r₃ : c ⟶ b} {l₄ : e ⟶ f} {r₄ : f ⟶ e}
variable (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃) (adj₄ : l₄ ⊣ r₄)

/-- **Lemma 7.8** (`lem:mates_double_cat_iso`), vertical composition: the right mate, with respect to the composite adjunctions, of a vertical pasting of squares is the pasting of the right mates (Mathlib's `Bicategory.mateEquiv_hcomp`).

Source statement: [{{\cite[Proposition 2.2]{Kelly/Street:1974}}}] The mate bijection of
\Cref{lem:mates_bijection} induces an isomorphism
$\mathbb{L}\mathbf{Adj}_{\mathcal{T}}\cong\mathbb{R}\mathbf{Adj}_{\mathcal{T}}$ of double
categories.\footnote{A \textbf{double functor} between double categories consists of assignments on
objects, on horizontal morphisms, on vertical morphisms, and on squares, which are compatible with
domains and codomains and preserve all compositions and identities strictly \cite[Definition
2.5]{Lyne:2026}. Double categories and double functors assemble into a $1$-category. Hence, the
notion of isomorphism of double categories is defined.} -/
theorem lem_mates_double_cat_iso_vertical_composition (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    (mateEquiv (adj₁.comp adj₃) (adj₂.comp adj₄)) (leftAdjointSquare.hcomp α β) =
      rightAdjointSquare.hcomp (mateEquiv adj₁ adj₂ α) (mateEquiv adj₃ adj₄ β) := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d : B} {l l' l'' : c ⟶ d} {r r' r'' : d ⟶ c}

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), second formula, in an arbitrary
bicategory: if `(α : l' ⟶ l, β : r ⟶ r')` and `(α' : l'' ⟶ l', β' : r' ⟶ r'')` are pairs of
conjugates, then so is `(α' ≫ α, β ≫ β')` (the paper's `(α ∘ α', β' ∘ β)`).  This is Mathlib's
`Bicategory.conjugateEquiv_comp`; the first formula, that `(1, 1)` are conjugates, is Mathlib's
`Bicategory.conjugateEquiv_id`.

Source statement: [{{functoriality of conjugacy \cite[Exercise 3.3.7 (c)]{Lipman:2009}}}] With the
notation of \Cref{lem:mates_bijection}: For conjugates, the formulas
$\overline{\operatorname{id}}=\operatorname{id}$ and
$\overline{\alpha\circ\alpha^\prime}=\overline{\alpha^\prime}\circ\overline{\alpha}$ hold.
Explicitly, the second one means that if \begin{displaymath} \begin{gathered} (\alpha\colon
F^\prime\to F, \beta\colon G\to G^\prime),\\ (\alpha^\prime\colon F^{\prime\prime}\to F^\prime,
\beta^\prime\colon G^\prime\to G^{\prime\prime}), \end{gathered} \end{displaymath} are pairs of
conjugates, then so is $(\alpha\circ\alpha^\prime\colon F^{\prime\prime}\to
F,\beta^\prime\circ\beta\colon G\to G^{\prime\prime})$. -/
theorem lem_conjugates_are_functorial_composition (adj : l ⊣ r) (adj' : l' ⊣ r') (adj'' : l'' ⊣ r'')
    {α : l' ⟶ l} {β : r ⟶ r'} {α' : l'' ⟶ l'} {β' : r' ⟶ r''}
    (hα : conjugateEquiv adj adj' α = β) (hα' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' := by
  sorry

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B] {c d : B} {l₁ : c ⟶ d} {r₁ : d ⟶ c}

/-- **Lemma 7.9** (`lem:conjugates_are_functorial`), first formula: for an adjunction `l₁ ⊣ r₁`
in a bicategory, the identity 2-morphism is conjugate to the identity (Mathlib's
`Bicategory.conjugateEquiv_id`).

Source statement: [{{functoriality of conjugacy \cite[Exercise 3.3.7 (c)]{Lipman:2009}}}] With the
notation of \Cref{lem:mates_bijection}: For conjugates, the formulas
$\overline{\operatorname{id}}=\operatorname{id}$ and
$\overline{\alpha\circ\alpha^\prime}=\overline{\alpha^\prime}\circ\overline{\alpha}$ hold.
Explicitly, the second one means that if \begin{displaymath} \begin{gathered} (\alpha\colon
F^\prime\to F, \beta\colon G\to G^\prime),\\ (\alpha^\prime\colon F^{\prime\prime}\to F^\prime,
\beta^\prime\colon G^\prime\to G^{\prime\prime}), \end{gathered} \end{displaymath} are pairs of
conjugates, then so is $(\alpha\circ\alpha^\prime\colon F^{\prime\prime}\to
F,\beta^\prime\circ\beta\colon G\to G^{\prime\prime})$. -/
theorem lem_conjugates_are_functorial_identity (adj₁ : l₁ ⊣ r₁) :
    conjugateEquiv adj₁ adj₁ (𝟙 _) = 𝟙 _ := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}

/-- **Lemma-Definition 7.10** (`def:adj_equiv`) in an arbitrary bicategory `𝒯`.  For an
adjunction `f ⊣ g` with unit `η` and counit `ε`, the following are equivalent:
(1) `f` is an equivalence; (2) `g` is an equivalence; (3) `f` and `g` are representably fully
faithful; (4) `η` and `ε` are isomorphisms.

Source statement: An \textbf{adjoint equivalence} in a $2$-category $\mathcal{T}$ is an adjunction
$(F,G,\eta,\epsilon)$ such that any of the equivalent conditions hold: \begin{enumerate} \item $F$
is an equivalence. \item $G$ is an equivalence. \item $F$ and $G$ are representably fully
faithful.\footnote{A $1$-morphism $F\colon \mathcal{C}\to\mathcal{C}^\prime$ in $\mathcal{T}$ is
said to be \textbf{representably fully faithful} if $F_\ast\colon
\mathcal{T}(\mathcal{D},\mathcal{C})\to\mathcal{T}(\mathcal{D},\mathcal{C}^\prime)$ is a fully
faithful functor for every object $\mathcal{D}\in\mathcal{T}$. In the case
$\mathcal{T}=\mathbf{Cat}$ is the $2$-category of $1$-categories, then representable full
faithfulness amounts to ordinary full faithfulness: On the one hand, the representable notion
implies the ordinary one by considering $\mathcal{D}$ to be the category with a single object and a
single morphism. Conversely, given functors $G_1,G_2\colon \mathcal{D}\rightrightarrows\mathcal{C}$,
any natural transformation $FG_1\Rightarrow FG_2$ arises from a unique natural transformation
$G_1\Rightarrow G_2$ if $F$ is fully faithful.} \item $\eta$ and $\epsilon$ are isomorphisms.
\end{enumerate} -/
theorem def_adj_equiv (adj : CategoryTheory.Bicategory.Adjunction f g) :
    List.TFAE [IsEquivalence f, IsEquivalence g,
      RepresentablyFullyFaithful f ∧ RepresentablyFullyFaithful g,
      IsIso adj.unit ∧ IsIso adj.counit] := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}
variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}

/-- **Lemma 7.11(1)** (`lem:when_mate_correspondence_preserves_isos1`) in a bicategory: a
2-morphism `α : l₂ ⟶ l₁` between left adjoints is an isomorphism if and only if its conjugate
`r₁ ⟶ r₂` is.  As in the paper this is the functoriality of conjugacy (Lemma 7.9,
`lem:conjugates_are_functorial`): Mathlib's `Bicategory.conjugateEquiv_iso` and
`Bicategory.conjugateEquiv_of_iso`, both from `Bicategory.conjugateEquiv_comp` and
`Bicategory.conjugateEquiv_id`.

Source statement: \cite[Exercise 4.3.v]{Riehl:26} Conjugacy, i.e.\ $H=1_{\mathcal{C}}$ and
$K=1_{\mathcal{D}}$. Moreover, in such case, $\overline{\alpha^{-1}}=\overline{\alpha}\,^{-1}$ (with
the notation of \Cref{lem:mates_bijection}). -/
theorem lem_when_mate_correspondence_preserves_isos1
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    IsIso (conjugateEquiv adj₁ adj₂ α) ↔ IsIso α := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}
variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}

/-- **Lemma 7.11(1)** (`lem:when_mate_correspondence_preserves_isos1`) in a bicategory, the
formula `\overline{α⁻¹} = \overline{α}⁻¹`: the conjugate of the inverse of an isomorphism is the
inverse of its conjugate (Mathlib's `Bicategory.conjugateEquiv_comm`, that is, Lemma 7.9).

Source statement: \cite[Exercise 4.3.v]{Riehl:26} Conjugacy, i.e.\ $H=1_{\mathcal{C}}$ and
$K=1_{\mathcal{D}}$. Moreover, in such case, $\overline{\alpha^{-1}}=\overline{\alpha}\,^{-1}$ (with
the notation of \Cref{lem:mates_bijection}). -/
theorem lem_when_mate_correspondence_preserves_isos1_inverse
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) [IsIso α] :
    conjugateEquiv adj₂ adj₁ (inv α) = inv (conjugateEquiv adj₁ adj₂ α) := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.11(2)** (`lem:when_mate_correspondence_preserves_isos2`) in a bicategory: if
`l₁ ⊣ r₁` and `l₂ ⊣ r₂` are adjoint equivalences (Lemma-Definition 7.10, `def:adj_equiv`: unit
and counit are isomorphisms), then `α` is an isomorphism if and only if its right mate is.

Source statement: $(F,G,\eta,\epsilon)$ and $(F^\prime,G^\prime,\eta^\prime,\epsilon^\prime)$ are
adjoint equivalences (see \Cref{def:adj_equiv}). -/
theorem lem_when_mate_correspondence_preserves_isos2
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    [IsIso adj₁.unit] [IsIso adj₁.counit] [IsIso adj₂.unit] [IsIso adj₂.counit] :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso α := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.11(3)** (`lem:when_mate_correspondence_preserves_isos3`) in a bicategory: if `g`
and `h` (the paper's `H` and `K`) are equivalences, then `α : F'H ⟶ KF` is an isomorphism if and
only if its right mate `HG ⟶ G'K` is.  The proof is the paper's: `g` and `h` have left adjoint
quasi-inverses `g'`, `h'`; by Lemma 7.6 (`mateEquiv_trans_mateEquiv`) for the square of right
adjoints `r₁`, `h`, `g`, `r₂`, the right mate of `α` is the conjugate of the left mate
`α₀ : l₂ ≫ h' ⟶ g' ≫ l₁` of `α` with respect to `g' ⊣ g` and `h' ⊣ h`; conjugation preserves and
reflects isomorphisms by (1), and so does `α₀ ↦ α` by (2).

Source statement: $H$ and $K$ are equivalences. -/
theorem lem_when_mate_correspondence_preserves_isos3 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (hg : IsEquivalence g) (hh : IsEquivalence h) :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso α := by
  sorry

end

section

open RelativeFM
open CategoryTheory CategoryTheory.Functor
universe u

/-- **Remark 10.6**, first sentence: a mate correspondence need not preserve invertibility (the
reason why Proposition 10.5 does not follow formally from `α^{K^r}` being an isomorphism; Remark
7.5(2)).

Source statement: \Cref{prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms} does not
follow formally merely because $\alpha^{K^r}$ is an isomorphism. Indeed, a mate correspondence
need not preserve invertibility, see \Cref{rem:mate_of_iso_needs_not_be_iso}. -/
theorem remark_10_6_mate_need_not_preserve_isos :
    ∃ (C D : Type (u + 1)) (_ : Category.{u} C) (_ : Category.{u} D) (F : C ⥤ D) (G : D ⥤ C)
      (adj : F ⊣ G) (α : 𝟭 C ⋙ F ⟶ 𝟭 C ⋙ F),
      IsIso α ∧ ¬ IsIso (mate Adjunction.id adj α) := by
  sorry

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T')

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), first sentence: `F` has a right adjoint
in `Cat` if and only if `(F, ξ)` has a right adjoint in `Trans`.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Trans}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Trans}$ in a unique way. Namely, suppose $F$ has a right adjoint $G$ in $\mathbf{Cat}$,
with unit and counit $\eta$ and $\epsilon$. Then there is a unique natural transformation
$\zeta\colon GT^\prime\cong TG$ such that $\eta$ and $\epsilon$ are transnatural. Thus
$(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Trans}$ with unit and counit $\eta$ and $\epsilon$. There is a
similar statement for left adjoints. -/
theorem lem_adj_in_trans [T.IsEquivalence] [T'.IsEquivalence] :
    F.IsLeftAdjoint ↔
      ∃ (G : C' ⥤ C) (ζ : T' ⋙ G ≅ G ⋙ T) (adj : F ⊣ G), IsTransAdjunction adj ξ ζ := by
  sorry

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T')

/-- **Lemma B.5(1)** (`lem:adj_in_trans`).  Let `(F, ξ) : (C, T) → (C', T')` be a
1-morphism of categories with translation (`T`, `T'` autoequivalences) and `adj : F ⊣ G` an
adjunction in `Cat`.  There is a unique `ζ : G T' ≅ T G` such that `η` and `ε` are
transnatural, i.e. `(F, ξ) ⊣ (G, ζ)` in `Trans` with unit and counit those of `adj`.  It is
`rightAdjointIso adj ξ`, the inverse of the mate of `ξ`.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Trans}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Trans}$ in a unique way. Namely, suppose $F$ has a right adjoint $G$ in $\mathbf{Cat}$,
with unit and counit $\eta$ and $\epsilon$. Then there is a unique natural transformation
$\zeta\colon GT^\prime\cong TG$ such that $\eta$ and $\epsilon$ are transnatural. Thus
$(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Trans}$ with unit and counit $\eta$ and $\epsilon$. There is a
similar statement for left adjoints. -/
theorem lem_adj_in_trans_uniqueness [T.IsEquivalence] [T'.IsEquivalence] :
    ∃! ζ : T' ⋙ G ≅ G ⋙ T, IsTransAdjunction adj ξ ζ := by
  sorry

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), for left adjoints, first sentence: `G` has a left
adjoint in `Cat` if and only if `(G, ζ)` has a left adjoint in `Trans`.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Trans}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Trans}$ in a unique way. Namely, suppose $F$ has a right adjoint $G$ in $\mathbf{Cat}$,
with unit and counit $\eta$ and $\epsilon$. Then there is a unique natural transformation
$\zeta\colon GT^\prime\cong TG$ such that $\eta$ and $\epsilon$ are transnatural. Thus
$(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Trans}$ with unit and counit $\eta$ and $\epsilon$. There is a
similar statement for left adjoints. -/
theorem lem_adj_in_trans_left_adjoints [T.IsEquivalence] [T'.IsEquivalence] :
    G.IsRightAdjoint ↔
      ∃ (F : C ⥤ C') (ξ : T ⋙ F ≅ F ⋙ T') (adj : F ⊣ G), IsTransAdjunction adj ξ ζ := by
  sorry

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), "there is a similar statement for left adjoints": let
`(G, ζ) : (C', T') → (C, T)` be a 1-morphism of categories with translation (`T`, `T'`
autoequivalences) and `adj : F ⊣ G` an adjunction in `Cat`.  There is a unique
`ξ : F T ≅ T' F` such that `η` and `ε` are transnatural, i.e. `(F, ξ) ⊣ (G, ζ)` in `Trans`.
By duality: `ξ` is the left mate of `ζ⁻¹`, an isomorphism by Lemma 7.11(3)
(`isIso_mate_iff_of_isEquivalence`), and uniqueness is Lemma B.4.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Trans}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Trans}$ in a unique way. Namely, suppose $F$ has a right adjoint $G$ in $\mathbf{Cat}$,
with unit and counit $\eta$ and $\epsilon$. Then there is a unique natural transformation
$\zeta\colon GT^\prime\cong TG$ such that $\eta$ and $\epsilon$ are transnatural. Thus
$(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Trans}$ with unit and counit $\eta$ and $\epsilon$. There is a
similar statement for left adjoints. -/
theorem lem_adj_in_trans_left_adjoints_uniqueness [T.IsEquivalence] [T'.IsEquivalence] :
    ∃! ξ : T ⋙ F ≅ F ⋙ T', IsTransAdjunction adj ξ ζ := by
  sorry

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T')

/-- **Lemma B.5(2)** (`lem:equiv_in_trans`).  `F` is an equivalence in `Cat` if and
only if `(F, ξ)` is an equivalence in `Trans`: there are `(G, ζ)` and transnatural
isomorphisms `𝟭 ≅ (G, ζ)(F, ξ)` and `(F, ξ)(G, ζ) ≅ 𝟭`.
The source takes `T` and `T'` to be autoequivalences; here they are arbitrary endofunctors, since
the right mate of `ξ` is an isomorphism by Lemma 7.11(2)
(`lem:when_mate_correspondence_preserves_isos2`, `RelativeFM.isIso_mate`).

Source statement: $F$ is an equivalence in $\mathbf{Cat}$ if, and only if, it is an equivalence in
$\mathbf{Trans}$. -/
theorem lem_equiv_in_trans :
    F.IsEquivalence ↔
      ∃ (G : C' ⥤ C) (ζ : T' ⋙ G ≅ G ⋙ T) (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 C'),
        IsTransnatural (idIso T) (compIso ξ ζ) u.hom ∧
          IsTransnatural (compIso ζ ξ) (idIso T') v.hom := by
  sorry

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]

/-- **Lemma B.7** (`lem:transnat_is_trinat`).  Let `(F, ξ), (G, ζ) : (D, T) → (D', T')` be
triangulated functors between triangulated categories.  A collection of morphisms
`η A : F A ⟶ G A` defines a trinatural transformation `(F, ξ) ⇒ (G, ζ)` if and only if it
defines a transnatural transformation `(F, ξ) ⇒ (G, ζ)`: it is natural and compatible with
`ξ = F.commShiftIso 1` and `ζ = G.commShiftIso 1` (`ζ ∘ η_T = T η ∘ ξ`).  A corollary of
`isTrinatural_iff`, which does not use that `F`, `G` and the target are triangulated.

Source statement: Let $(F,\xi),(G,\zeta)\colon (\mathcal{D},T)\to(\mathcal{D}^\prime,T^\prime)$ be
triangulated functors between triangulated categories. A collection of morphisms $\eta_A\colon FA\to
GA$, $A\in\mathcal{D}$, defines a trinatural transformation $(F,\xi)\Rightarrow (G,\zeta)$ if, and
only if, it defines a transnatural transformation $(F,\xi)\Rightarrow (G,\zeta)$. -/
theorem lem_transnat_is_trinat [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [F.IsTriangulated] [G.IsTriangulated] (η : ∀ A : C, F.obj A ⟶ G.obj A) :
    IsTrinaturalTriangulated F G η ↔
      (∀ ⦃A B : C⦄ (f : A ⟶ B), F.map f ≫ η B = η A ≫ G.map f) ∧
        ∀ A : C, η (A⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app A =
          (F.commShiftIso (1 : ℤ)).hom.app A ≫ (η A)⟦(1 : ℤ)⟧' := by
  sorry

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), existence.  Let `F` be a triangulated
functor and `adj : F ⊣ G` an adjunction in `Cat`.  With the translation structure
`adj.rightAdjointCommShift ℤ` of Mathlib on `G`, the functor `G` is triangulated (Mathlib's
`Adjunction.isTriangulated_rightAdjoint`; the paper cites Lipman, (3.3.8)), `adj` is an
adjunction of triangulated functors (`Adjunction.IsTriangulated`), and the unit and counit are
trinatural (Lemma B.7); so `(F, ξ) ⊣ (G, ζ)` in `Triang`.  That the degree-one translation
isomorphism of this structure is the unique `ζ` of the paper's statement is
`existsUnique_unitTransnatural`.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Triang}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Triang}$ in a unique way. Namely, let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$
with unit $\eta\colon \operatorname{id} \to GF$ and counit $\epsilon\colon FG \to
\operatorname{id}$. Then there is a unique natural isomorphism $\zeta\colon GT\cong TG$ such that
$\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$
are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit $\eta$
and $\epsilon$. There is a similar statement for left adjoints. -/
theorem lem_triadjoint_iff_adjoint_existence :
    letI := adj.rightAdjointCommShift ℤ
    G.IsTriangulated ∧ adj.IsTriangulated ∧
      IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  sorry

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [F.IsTriangulated] in
/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), uniqueness: for an adjunction `F ⊣ G` in
`Cat` with unit `η`, where `(F, ξ)` is a functor of categories with translation, there is a
unique natural isomorphism `ζ : G T ≅ T G` such that `η` is transnatural.  The proof is the
paper's: `ζ` is the isomorphism of Lemma B.5(1) (`Trans.existsUnique_isTransAdjunction`), and if
`η` is transnatural for `ζ'`, then by Lemma B.4 (`Trans.areMates_tfae_isTransAdjunction`) both
`(ξ, ζ'⁻¹)` and `(ξ, ζ⁻¹)` are mates, so `ζ' = ζ`.  By `unitTransnatural_commShiftIso` and
`isTriangulated_rightAdjoint_and_isTrinatural`, this `ζ` is the translation isomorphism of the
triangulated structure of `G`.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Triang}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Triang}$ in a unique way. Namely, let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$
with unit $\eta\colon \operatorname{id} \to GF$ and counit $\epsilon\colon FG \to
\operatorname{id}$. Then there is a unique natural isomorphism $\zeta\colon GT\cong TG$ such that
$\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$
are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit $\eta$
and $\epsilon$. There is a similar statement for left adjoints. -/
theorem lem_triadjoint_iff_adjoint_uniqueness :
    ∃! ζ : shiftFunctor D (1 : ℤ) ⋙ G ≅ G ⋙ shiftFunctor C (1 : ℤ),
      Trans.UnitTransnatural adj (F.commShiftIso (1 : ℤ)) ζ := by
  sorry

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), the translation isomorphism: for a triangulated
functor `F` and an adjunction `adj : F ⊣ G` in `Cat`, the degree-one translation isomorphism `ζ` of
Mathlib's structure `adj.rightAdjointCommShift ℤ` on `G` makes the unit `η` transnatural.  With
`existsUnique_unitTransnatural` and `isTriangulated_rightAdjoint_and_isTrinatural`, this says that
the unique `ζ` of the paper is the one for which `(G, ζ)` is a triangulated functor and `η`, `ε`
are trinatural.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Triang}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Triang}$ in a unique way. Namely, let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$
with unit $\eta\colon \operatorname{id} \to GF$ and counit $\epsilon\colon FG \to
\operatorname{id}$. Then there is a unique natural isomorphism $\zeta\colon GT\cong TG$ such that
$\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$
are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit $\eta$
and $\epsilon$. There is a similar statement for left adjoints. -/
theorem lem_triadjoint_iff_adjoint_translation_isomorphism :
    letI := adj.rightAdjointCommShift ℤ
    Trans.UnitTransnatural adj (F.commShiftIso (1 : ℤ)) (G.commShiftIso (1 : ℤ)) := by
  sorry

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ] [G.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", existence.  Let `G` be a triangulated functor and `adj : F ⊣ G` an adjunction in
`Cat`.  With the translation structure `adj.leftAdjointCommShift ℤ` of Mathlib on `F`, the
functor `F` is triangulated (Mathlib's `Adjunction.isTriangulated_leftAdjoint`), `adj` is an
adjunction of triangulated functors, and the unit and counit are trinatural (Lemma B.7); so
`(F, ξ) ⊣ (G, ζ)` in `Triang`.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Triang}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Triang}$ in a unique way. Namely, let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$
with unit $\eta\colon \operatorname{id} \to GF$ and counit $\epsilon\colon FG \to
\operatorname{id}$. Then there is a unique natural isomorphism $\zeta\colon GT\cong TG$ such that
$\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$
are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit $\eta$
and $\epsilon$. There is a similar statement for left adjoints. -/
theorem lem_triadjoint_iff_adjoint_left_adjoints_existence :
    letI := adj.leftAdjointCommShift ℤ
    F.IsTriangulated ∧ adj.IsTriangulated ∧
      IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  sorry

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ] [G.IsTriangulated]

  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [G.IsTriangulated] in
/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", uniqueness: for an adjunction `F ⊣ G` in `Cat` with counit `ε`, where `(G, ζ)` is a
functor of categories with translation, there is a unique natural isomorphism `ξ : F T ≅ T F`
such that `ε` is transnatural (the dual of the transnaturality of `η` in the statement for
right adjoints; by Lemma B.4 the two are equivalent).  By duality: `ξ` is the isomorphism of
Lemma B.5(1) for left adjoints (`Trans.existsUnique_isTransAdjunction_left`), and uniqueness is
Lemma B.4.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Triang}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Triang}$ in a unique way. Namely, let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$
with unit $\eta\colon \operatorname{id} \to GF$ and counit $\epsilon\colon FG \to
\operatorname{id}$. Then there is a unique natural isomorphism $\zeta\colon GT\cong TG$ such that
$\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$
are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit $\eta$
and $\epsilon$. There is a similar statement for left adjoints. -/
theorem lem_triadjoint_iff_adjoint_left_adjoints_uniqueness :
    ∃! ξ : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ),
      Trans.CounitTransnatural adj ξ (G.commShiftIso (1 : ℤ)) := by
  sorry

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ] [G.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", the translation isomorphism: for a triangulated functor `G` and an adjunction
`adj : F ⊣ G` in `Cat`, the degree-one translation isomorphism `ξ` of Mathlib's structure
`adj.leftAdjointCommShift ℤ` on `F` makes the counit `ε` transnatural.  With
`existsUnique_counitTransnatural` and `isTriangulated_leftAdjoint_and_isTrinatural`, this says
that the unique `ξ` is the one for which `(F, ξ)` is a triangulated functor.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Triang}$. Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint
in $\mathbf{Triang}$ in a unique way. Namely, let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$
with unit $\eta\colon \operatorname{id} \to GF$ and counit $\epsilon\colon FG \to
\operatorname{id}$. Then there is a unique natural isomorphism $\zeta\colon GT\cong TG$ such that
$\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$
are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit $\eta$
and $\epsilon$. There is a similar statement for left adjoints. -/
theorem lem_triadjoint_iff_adjoint_left_adjoints_translation_isomorphism :
    letI := adj.leftAdjointCommShift ℤ
    Trans.CounitTransnatural adj (F.commShiftIso (1 : ℤ)) (G.commShiftIso (1 : ℤ)) := by
  sorry

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", first sentence, for functors: a triangulated functor `G` has a left adjoint in `Cat`
if and only if it has a left adjoint in `Triang`: a triangulated functor `F` and an adjunction
`F ⊣ G` whose unit and counit are trinatural.  The categories lie in arbitrary universes; the
statement in the 2-category `Triang` is `Triang.isRightAdjoint_iff`.

Source statement: There is a similar statement for left adjoints. -/
theorem lem_triadjoint_iff_adjoint_functors_left_adjoints :
    G.IsRightAdjoint ↔
      ∃ (F : C ⥤ D) (_ : F.CommShift ℤ) (adj : F ⊣ G), F.IsTriangulated ∧
        IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  sorry

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), first sentence, for functors: a
triangulated functor `F` has a right adjoint in `Cat` if and only if it has a right adjoint in
`Triang`: a triangulated functor `G` and an adjunction `F ⊣ G` whose unit and counit are
trinatural.  The categories lie in arbitrary universes; the statement in the 2-category `Triang`
is `Triang.isLeftAdjoint_iff`.

Source statement: $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint
in $\mathbf{Triang}$. -/
theorem lem_triadjoint_iff_adjoint_functors :
    F.IsLeftAdjoint ↔
      ∃ (G : D ⥤ C) (_ : G.CommShift ℤ) (adj : F ⊣ G), G.IsTriangulated ∧
        IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  sorry

/-- **Lemma B.10(2)** (`lem:triequiv_iff_equiv`).  A triangulated functor `F` is an
equivalence in `Cat` if and only if it is an equivalence in `Triang`: there are a
triangulated functor `G` and trinatural isomorphisms `𝟭 ≅ F ⋙ G`, `G ⋙ F ≅ 𝟭`.

Source statement: $F$ is an equivalence in $\mathbf{Cat}$ if, and only if, it is an equivalence in
$\mathbf{Triang}$. -/
theorem lem_triequiv_iff_equiv :
    F.IsEquivalence ↔
      ∃ (G : D ⥤ C) (_ : G.CommShift ℤ), G.IsTriangulated ∧
        ∃ (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 D),
          IsTrinatural (𝟭 C) (F ⋙ G) u.hom.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) v.hom.app := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Functor
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} [Category.{v₁} C] [Category.{v₂} C']
open CategoryTheory.Bicategory
variable {B : Type u₁} [CategoryTheory.Bicategory.{w, v₁} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- **Lemma C.1 (1)** (`cmp:lem:units`), in an arbitrary bicategory `B` (in particular in a strict
2-category).  If `f ⊣ g` with unit `η` and counit `ε`, and `β : g ≅ g` is an invertible
2-morphism, then there is an adjunction `f ⊣ g` with unit `η ≫ f ◁ β.hom` (the paper's
`(βF) ∘ η`) and counit `β.inv ▷ f ≫ ε` (the paper's `ε ∘ (Fβ⁻¹)`); it is `twist adj β`.

Source statement: If $\beta\colon G\Rightarrow G$ is an invertible $2$-morphism, then $F\dashv G$
is an adjunction in $\mathcal{T}$ with unit $(\beta F)\circ\eta$ and counit
$\epsilon\circ(F\beta^{-1})$.

Source statement: If $\beta\colon G\Rightarrow G$ is an invertible $2$-morphism, then $F\dashv G$ is
an adjunction in $\mathcal{T}$ with unit $(\beta F)\circ\eta$ and counit
$\epsilon\circ(F\beta^{-1})$. -/
theorem cmp_lem_units1 (adj : CategoryTheory.Bicategory.Adjunction f g)
    (β : g ≅ g) :
    ∃ adj' : CategoryTheory.Bicategory.Adjunction f g,
      adj'.unit = adj.unit ≫ f ◁ β.hom ∧ adj'.counit = β.inv ▷ f ≫ adj.counit := by
  sorry

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Functor
universe w v u
open CategoryTheory.Bicategory
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}

/-- **Lemma C.1** (`cmp:lem:units`), part (2), in an arbitrary bicategory `𝒯`.  Let
`adj = (η, ε)` and `adj' = (η', ε')` be two adjunction structures on `f ⊣ g`, and
`β = (Gε) ∘ (η'G)` (`unitsComparison adj adj'`).  Then `β` is invertible: it is the forward
morphism of an automorphism of `g` that satisfies `η' = (βF) ∘ η` and `ε' = ε ∘ (Fβ⁻¹)`; and an
automorphism `γ` of `g` satisfies either formula only if `γ = β`.

Source statement: If $F\dashv G$ also has unit $\eta^\prime$ and counit $\epsilon^\prime$, then
$\beta=(G\epsilon)\circ(\eta^\prime G)$ is the unique invertible $2$-morphism $G\Rightarrow G$
satisfying any of the following equivalent two formulas: $\eta^\prime=(\beta F)\circ\eta$,
$\epsilon^\prime=\epsilon\circ(F\beta^{-1})$.

Source statement: If $F\dashv G$ also has unit $\eta^\prime$ and counit $\epsilon^\prime$, then
$\beta=(G\epsilon)\circ(\eta^\prime G)$ is the unique invertible $2$-morphism $G\Rightarrow G$
satisfying any of the following equivalent two formulas: \begin{displaymath} \begin{gathered}
\eta^\prime=(\beta F)\circ\eta,\\ \epsilon^\prime=\epsilon\circ(F\beta^{-1}). \end{gathered}
\end{displaymath} -/
theorem cmp_lem_units2 (adj adj' : CategoryTheory.Bicategory.Adjunction f g) :
    (∃ β : g ≅ g, β.hom = unitsComparison adj adj' ∧
      adj'.unit = adj.unit ≫ f ◁ β.hom ∧ adj'.counit = β.inv ▷ f ≫ adj.counit) ∧
    ∀ γ : g ≅ g,
      (adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = unitsComparison adj adj') ∧
      (adj'.counit = γ.inv ▷ f ≫ adj.counit ↔ γ.hom = unitsComparison adj adj') := by
  sorry

end

section

open RelativeFM.Trans
universe v u

/-- **Lemma B.2** (`lem:trans_is_2-cat`).  Categories with translation, with the 1-morphisms,
their identities and composites, and the transnatural transformations of Definition B.1, assemble
uniquely into a 2-category such that the forgetful assignment to `Cat` is a 2-functor: there is
exactly one choice of identity 2-cells, vertical composition, whiskerings, associators and
unitors which satisfies the axioms of a bicategory and which the forgetful assignment sends to
the corresponding data of `Cat`.

Source statement: "Categories with translation along with the data from
Definition B.1 assemble uniquely into a $2$-category $\mathbf{Trans}$ such that
$\mathbf{Trans}\to \mathbf{Cat}$ is a $2$-functor." -/
theorem lem_trans_is_2_cat :
    ∃! D : TwoCellData CatWithTranslation.toTransCat.{v, u}, D.IsBicategory ∧ D.IsOverCat := by
  sorry

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- **Remark C.2**, first claim, in an arbitrary bicategory: the adjunction structures `(η, ε)` on
`f ⊣ g` form a torsor under `Aut(G)`, with action `β · (η, ε) = ((βF) ∘ η, ε ∘ (Fβ⁻¹))` (Mathlib
writes `η ≫ f ◁ β` and `β⁻¹ ▷ f ≫ ε`).

Source statement: Let $F\colon \mathcal{C}\leftrightarrows \mathcal{D}\colon G$ be opposing
$1$-morphisms in a $2$-category $\mathcal{T}$. \Cref{cmp:lem:units} says that the collection of
pairs of $2$-morphisms $\{(\eta\colon \operatorname{id}_\mathcal{C}\Rightarrow GF,\epsilon\colon
FG\Rightarrow \operatorname{id}_\mathcal{D}) : (F,G,\eta,\epsilon)\textrm{ is an adjunction in }
\mathcal{T}\}$ is a torsor over $\operatorname{Aut}_\mathcal{T}(G)$, the family of
$2$-automorphisms of $G$, with action given by $\beta\cdot(\eta,\epsilon)=(\beta
F\circ\eta,\epsilon\circ(F\beta^{-1}))$, $\beta\in\operatorname{Aut}_\mathcal{T}(G)$. -/
theorem remark_C_2_torsor_aut_right_adjoint :
    ∃ _ : MulAction (Aut g) (CategoryTheory.Bicategory.Adjunction f g),
      (∀ (β : Aut g) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (β • adj).unit = adj.unit ≫ f ◁ β.asIso.hom ∧
          (β • adj).counit = β.asIso.inv ▷ f ≫ adj.counit) ∧
      ∀ adj adj' : CategoryTheory.Bicategory.Adjunction f g, ∃! β : Aut g, β • adj = adj' := by
  sorry

/-- **Remark C.2**, second claim, in an arbitrary bicategory: the adjunction structures on
`f ⊣ g` form a torsor under `Aut(F)`, with `α · (η, ε) = ((Gα⁻¹) ∘ η, ε ∘ (αG))`; the formula
composes as a right action, so the torsor is one under `Aut(F)ᵐᵒᵖ`.

Source statement: By duality, \eqref{eq:torsor_adj} is also a torsor over
$\operatorname{Aut}_\mathcal{T}(F)$, with action given by
$\alpha\cdot(\eta,\epsilon)=((G\alpha^{-1})\circ\eta,\epsilon\circ\alpha G)$,
$\alpha\in\operatorname{Aut}_\mathcal{T}(F)$. -/
theorem remark_C_2_torsor_aut_left_adjoint :
    ∃ _ : MulAction (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g),
      (∀ (α : (Aut f)ᵐᵒᵖ) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (α • adj).unit = adj.unit ≫ α.unop.asIso.inv ▷ g ∧
          (α • adj).counit = g ◁ α.unop.asIso.hom ≫ adj.counit) ∧
      ∀ adj adj' : CategoryTheory.Bicategory.Adjunction f g,
        ∃! α : (Aut f)ᵐᵒᵖ, α • adj = adj' := by
  sorry

/-- **Remark C.2**, third claim, in an arbitrary bicategory: the two actions commute.

Source statement: These two actions commute, by the interchange law. -/
theorem remark_C_2_actions_commute :
    ∃ (_ : MulAction (Aut g) (CategoryTheory.Bicategory.Adjunction f g))
      (_ : MulAction (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g)),
      (∀ (β : Aut g) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (β • adj).unit = adj.unit ≫ f ◁ β.asIso.hom ∧
          (β • adj).counit = β.asIso.inv ▷ f ≫ adj.counit) ∧
      (∀ (α : (Aut f)ᵐᵒᵖ) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (α • adj).unit = adj.unit ≫ α.unop.asIso.inv ▷ g ∧
          (α • adj).counit = g ◁ α.unop.asIso.hom ≫ adj.counit) ∧
      SMulCommClass (Aut g) (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g) := by
  sorry

/-- **Remark C.2**, last claim, in an arbitrary bicategory: for an adjunction `f ⊣ g`, taking
conjugates is an anti-isomorphism `Aut(F) ≅ Aut(G)^op`.

Source statement: In particular, taking conjugates gives an anti-isomorphism
$\operatorname{Aut}_\mathcal{T}(F)\cong \operatorname{Aut}_\mathcal{T}(G)^{\operatorname{op}}$
(\Cref{lem:when_mate_correspondence_preserves_isos1}). -/
theorem remark_C_2_conjugates (adj : CategoryTheory.Bicategory.Adjunction f g) :
    ∃ e : Aut f ≃* (Aut g)ᵐᵒᵖ, ∀ α : Aut f,
      (e α).unop.asIso.hom = Bicategory.conjugateEquiv adj adj α.asIso.hom := by
  sorry

end

section

open RelativeFM.Trans
open CategoryTheory
universe v u
variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
  [T.IsEquivalence] [T'.IsEquivalence] {F : C ⥤ C'} {G : C' ⥤ C}

/-- **Lemma B.4** (`lem:equiv_transadj`).  Let `(F, ξ) : (C, T) → (C', T')` and
`(G, ζ) : (C', T') → (C, T)` be functors of categories with translation, and `adj : F ⊣ G` an
adjunction in `Cat` with unit `η` and counit `ε`.  The following are equivalent: (1) `(ξ, ζ⁻¹)`
are mates; (2) `ε` is transnatural; (3) `η` is transnatural; (4) the square of Hom-sets
commutes; (5) `(F, ξ) ⊣ (G, ζ)` is an adjunction in the 2-category `Trans` with unit `η` and
counit `ε`.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ and
$(G,\zeta)\colon (\mathcal{C}^\prime,T^\prime)\to(\mathcal{C},T)$ be functors of categories with
translation.  Suppose $F\dashv G$ in $\mathbf{Cat}$ with unit and counit $\eta$ and $\epsilon$,
respectively.  The following are equivalent: (1) $(\xi,\zeta^{-1})$ are mates under the diagram
[diagram]; (2) $\epsilon$ is transnatural; (3) $\eta$ is transnatural; (4) For all objects
$c\in\mathcal{C}$ and $d\in\mathcal{C}^\prime$, the following diagram commutes: [diagram];
(5) $\eta$ and $\epsilon$ are transnatural and $(F,G,\eta,\epsilon)$ is an adjunction in
$\mathbf{Trans}$. -/
theorem lem_equiv_transadj (adj : F ⊣ G) (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T) :
    List.TFAE [AreMates adj ξ ζ, CounitTransnatural adj ξ ζ, UnitTransnatural adj ξ ζ,
      HomSquare adj ξ ζ,
      CatWithTranslation.IsAdjunctionInTrans (CatWithTranslation.homOf F ξ)
        (CatWithTranslation.homOf G ζ) adj] := by
  sorry

end

section

open CategoryTheory CategoryTheory.Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C}
  [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Remark C.5** (`cmp:rem:enhanced`), the consequence of Lemma C.1 (2) it states: changing the
adjunction data of `F ⊣ G` preserves the cones of its unit and counit up to isomorphism.  For two
adjunction structures on `F ⊣ G` between pretriangulated categories, distinguished triangles on
`η_X` and `η'_X` are isomorphic, and so are distinguished triangles on `ε_Y` and `ε'_Y`.

Source statement: By \Cref{cmp:lem:units}\eqref{cmp:lem:units2}, changing the adjunction data
preserves the cones of its unit and counit up to isomorphism. -/
theorem cmp_rem_enhanced_cones (adj adj' : F ⊣ G) :
    (∀ (X : C) (Z Z' : C) (v : G.obj (F.obj X) ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧)
      (v' : G.obj (F.obj X) ⟶ Z') (w' : Z' ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (adj.unit.app X) v w ∈ distTriang C →
      Triangle.mk (adj'.unit.app X) v' w' ∈ distTriang C →
      Nonempty (Triangle.mk (adj.unit.app X) v w ≅ Triangle.mk (adj'.unit.app X) v' w')) ∧
    ∀ (Y : D) (Z Z' : D) (v : Y ⟶ Z) (w : Z ⟶ (F.obj (G.obj Y))⟦(1 : ℤ)⟧)
      (v' : Y ⟶ Z') (w' : Z' ⟶ (F.obj (G.obj Y))⟦(1 : ℤ)⟧),
      Triangle.mk (adj.counit.app Y) v w ∈ distTriang D →
      Triangle.mk (adj'.counit.app Y) v' w' ∈ distTriang D →
      Nonempty (Triangle.mk (adj.counit.app Y) v w ≅ Triangle.mk (adj'.counit.app Y) v' w') := by
  sorry

end

section

open CategoryTheory
variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}

/-- **Remark C.5** (`cmp:rem:enhanced`), the independence of the criterion for full faithfulness
of the adjunction data: for two adjunctions `h h' : L ⊣ R`, the unit of `h` is an isomorphism if
and only if the unit of `h'` is.

Source statement: Hence, the criteria for full faithfulness and equivalence, as well as
\Cref{thm:openness_for_equivalence_fullfaithful_dbcoh}, are independent of this choice.  (The part
on Theorem 12.3 is not stated here.) -/
theorem cmp_rem_enhanced_criteria_independent_unit (h h' : L ⊣ R) :
    IsIso h.unit ↔ IsIso h'.unit := by
  sorry

/-- **Remark C.5** (`cmp:rem:enhanced`), the same for the counits: for two adjunctions
`h h' : L ⊣ R`, the counit of `h` is an isomorphism if and only if the counit of `h'` is. -/
theorem cmp_rem_enhanced_criteria_independent_counit (h h' : L ⊣ R) :
    IsIso h.counit ↔ IsIso h'.counit := by
  sorry

end

section

open RelativeFM RelativeFM.BaseChangeMates
open CategoryTheory CategoryTheory.Functor
universe v u v₁ u₁
variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

/-- **Remark 7.23 (1)** (`rem:abstract_nonsense_for_base_change1`), the sentence on (iii): for an
adjoint pair of pseudofunctors `(^*, _*)` (`PullPushData`, which renders the definition of the
remark), isomorphisms `α : (f ≫ g)^* ≅ f^* g^*` and `β : (f ≫ g)_* ≅ g_* f_*` are conjugate if and
only if the units are compatible (Lemma 7.4 (3)) if and only if the counits are (Lemma 7.4 (2)).

Source statement: A pair $(^{\ast},\, _{\ast})$ with $^{\ast}$ and $_{\ast}$ respectively a
contravariant and covariant pseudofunctor on $\mathbf{S}$ is said to be adjoint if [Lipman,
(3.6.7) (d)] holds.  Note that [Lipman, (3.6.7) (d) (iii)] just means that the isomorphisms
$f^\ast g^\ast \to (gf)^\ast$ and $(gf)_\ast\to g_\ast f_\ast$ are conjugate to each other, for
[Lipman, (3.6.2) and (3.6.2)^op] corresponds to Lemma 7.4 (3) and Lemma 7.4 (2), respectively. -/
theorem rem_abstract_nonsense_for_base_change1_conjugacy {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (α : P.pull (f ≫ g) ≅ P.pull g ⋙ P.pull f) (β : P.push (f ≫ g) ≅ P.push f ⋙ P.push g) :
    List.TFAE [conjugateEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g)) α.hom = β.inv,
      RelativeFM.UnitSquare ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
        ((leftUnitor _).hom ≫ α.hom ≫ (rightUnitor _).inv)
        ((rightUnitor _).hom ≫ β.inv ≫ (leftUnitor _).inv),
      RelativeFM.CounitSquare ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
        ((leftUnitor _).hom ≫ α.hom ≫ (rightUnitor _).inv)
        ((rightUnitor _).hom ≫ β.inv ≫ (leftUnitor _).inv)] := by
  sorry

/-- **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`), for an adjoint pair of
pseudofunctors (`PullPushData`, Remark 7.23): for a commutative square `p' ≫ q = q' ≫ p`, the
isomorphisms `λ_□ : L(p')^* Lq^* ≅ L(q')^* Lp^*` and `ρ_□ : Rp_* Rq'_* ≅ Rq_* Rp'_*` are conjugate.
The statement on `D_qc` of quasi-compact quasi-separated algebraic spaces is listed in
`Preprints/GL26.todo` as `lem_pseudofunctoriality_isos_are_conjugate_dqc`.

Source statement: The pseudofunctoriality isomorphisms
$\lambda_\square\colon \mathbf{L}(p^\prime)^\ast\mathbf{L}q^\ast \xrightarrow{\cong}
\mathbf{L}(q^\prime)^\ast\mathbf{L}p^\ast$,
$\rho_\square\colon \mathbf{R}p_\ast\mathbf{R}q^\prime_\ast
\xrightarrow{\cong}\mathbf{R}q_\ast\mathbf{R}p^\prime_\ast$, are conjugate to each other. -/
theorem lem_pseudofunctoriality_isos_are_conjugate_abstract {X' X Z' Z : S} {p : X ⟶ Z}
    {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X} (sq : CommSq p' q' q p) :
    conjugateEquiv ((P.adj p).comp (P.adj q')) ((P.adj q).comp (P.adj p')) (P.lam sq).hom =
      (P.rho sq).hom := by
  sorry

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.17 (1)** (`lem:upper_star_lower_star_pastes_horizontally`), for an adjoint pair of
pseudofunctors (`PullPushData`, Remark 7.23): for squares `sl` (left) and `sr` (right) pasted
along `f'`, under `L(h' ≫ h)^* ≅ L(h')^* Lh^*` and `L(g' ≫ g)^* ≅ L(g')^* Lg^*` the `^*`-`_*`
base change morphism of the outer rectangle is `(θ_l Lg^*) ∘ (L(h')^* θ_r)`.  The statement on
`D_qc` is listed in `Preprints/GL26.todo` as `lem_upper_star_lower_star_pastes_horizontally_dqc`.

Source statement: Let $\vartheta_{l}\colon \mathbf{L}(h^\prime)^\ast \mathbf{R}f^\prime_\ast \to
\mathbf{R}f^{\prime\prime}_\ast \mathbf{L}(g^\prime)^\ast$, $\vartheta_{r}\colon
\mathbf{L}h^\ast\mathbf{R}f_\ast \to \mathbf{R}f^\prime_\ast \mathbf{L}g^\ast$, be the base change
morphisms for the left and right squares.  Then, under the canonical pseudofunctorial
identifications, the $^\ast$-$_\ast$ base change morphisms for the outer rectangle is the composite
$\mathbf{L}(h^\prime)^\ast\mathbf{L}h^\ast\mathbf{R}f_\ast \xrightarrow{\mathbf{L}(h^\prime)^\ast
\vartheta_r} \mathbf{L}(h^\prime)^\ast\mathbf{R}f_\ast^\prime\mathbf{L}g^\ast
\xrightarrow{\vartheta_l\mathbf{L}g^\ast} \mathbf{R}f_\ast^{\prime\prime}\mathbf{L}(g^\prime)^\ast
\mathbf{L}g^\ast$. -/
theorem lem_upper_star_lower_star_pastes_horizontally_abstract (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    P.theta (sl.vert_comp sr) =
      whiskerLeft (P.push f) (P.pullComp h' h).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.theta sr) (P.pull h') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.pull g) (P.theta sl) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pullComp g' g).inv (P.push f'') := by
  sorry

/-- **Lemma 7.17 (2)** (`lem:lower_star_upper_cross_pastes_horizontally`), for an adjoint pair of
pseudofunctors (`PullPushData`, Remark 7.23) and right adjoints `Rf_* ⊣ f^×` given as data: the
`_*`-`^×` base change morphism of the outer rectangle is `(ξ_r Rh'_*) ∘ (Rg_* ξ_l)`, under
`R(g' ≫ g)_* ≅ Rg_* Rg'_*` and `R(h' ≫ h)_* ≅ Rh_* Rh'_*`.  The statement on `D_qc` is listed in
`Preprints/GL26.todo` as `lem_lower_star_upper_cross_pastes_horizontally_dqc`.

Source statement: Let $\xi_{l}\colon \mathbf{R}g^\prime_\ast (f^{\prime\prime})^\times \to
(f^\prime)^\times \mathbf{R}h^\prime_\ast$, $\xi_{r}\colon \mathbf{R}g_\ast(f^\prime)^\times \to
f^\times\mathbf{R}h_\ast$, be the base change morphisms for the left and right squares.  Then,
under the canonical pseudofunctorial identifications, the $_\ast$-$^\times$ base change morphism for
the outer rectangle is the composite
$\mathbf{R}g_\ast\mathbf{R}g_\ast^\prime(f^{\prime\prime})^\times
\xrightarrow{\mathbf{R}g_\ast\xi_l} \mathbf{R}g_\ast(f^\prime)^\times\mathbf{R}h_\ast^\prime
\xrightarrow{\xi_r\mathbf{R}h^\prime_\ast} f^\times\mathbf{R}h_\ast\mathbf{R}h^\prime_\ast$. -/
theorem lem_lower_star_upper_cross_pastes_horizontally_abstract (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) {Cf : P.obj Y ⥤ P.obj X} {Cf' : P.obj Y' ⥤ P.obj X'}
    {Cf'' : P.obj Y'' ⥤ P.obj X''} (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf')
    (cf'' : P.push f'' ⊣ Cf'') :
    P.xi (sl.vert_comp sr) cf cf'' =
      whiskerLeft Cf'' (P.pushComp g' g).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.xi sl cf' cf'') (P.push g) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.push h') (P.xi sr cf cf') ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pushComp h' h).inv Cf := by
  sorry

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : S} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁} {q₁ : Z₁' ⟶ Z₁}
  {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

/-- **Remark 7.18 (2)** (`rem:hor_pasting_bc2`), for an adjoint pair of pseudofunctors
(`PullPushData`, Remark 7.23): the analogue of Lemma 7.17 (1) for vertical pasting.  For squares
`s` and `t` composed along `p₁ ≫ p₂` and `p'₁ ≫ p'₂`, under `R(p₁ ≫ p₂)_* ≅ Rp₂_* Rp₁_*` and
`R(p'₁ ≫ p'₂)_* ≅ Rp'₂_* Rp'₁_*` the `^*`-`_*` base change morphism of the composite is
`(Rp'₂_* θ_s) ∘ (θ_t Rp₁_*)`.  The statement on `D_qc` is listed in `Preprints/GL26.todo` as
`rem_hor_pasting_bc2_dqc`.

Source statement: The analogous statement to Lemma 7.17 (1) for vertical pasting of fibered squares
holds, see [Stacks, Tag 0E46] or [Lipman, (3.7.2) (ii)]. -/
theorem rem_hor_pasting_bc2_abstract (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂) :
    P.theta (s.horiz_comp t) =
      whiskerRight (P.pushComp p₁ p₂).hom (P.pull q₂) ≫ (TwoSquare.hComp (P.theta s) (P.theta t)) ≫
        whiskerLeft (P.pull q'₁) (P.pushComp p'₁ p'₂).inv := by
  sorry

/-- **Remark 7.22 (2)** (`rem:hor_pasting_beta2`), for an adjoint pair of pseudofunctors
(`PullPushData`, Remark 7.23) and right adjoints `Rf_* ⊣ f^×` given as data: the analogue of
Lemma 7.21 for vertical pasting.  For squares `s` and `t` with invertible `θ_s`, `θ_t` and `θ` of
the composite, the `^*`-`^×` base change morphism `β` of the composite is the horizontal composite
of `β_t` and `β_s`, under the conjugates `(p₁ ≫ p₂)^× ≅ p₁^× p₂^×` and
`(p'₁ ≫ p'₂)^× ≅ (p'₁)^× (p'₂)^×` of the composition isomorphisms of `_*`.  The statement on
`D_qc` is listed in `Preprints/GL26.todo` as `rem_hor_pasting_beta2_dqc`.

Source statement: The analogous statement to Lemma 7.21 for vertical pasting of fibered squares
holds [Stacks, Tag 0E5E]. -/
theorem rem_hor_pasting_beta2_abstract (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    {Cp₁ : P.obj Z₁ ⥤ P.obj X₁} {Cp₂ : P.obj Z₂ ⥤ P.obj Z₁}
    {Cp'₁ : P.obj Z₁' ⥤ P.obj X₁'} {Cp'₂ : P.obj Z₂' ⥤ P.obj Z₁'}
    {Cpp : P.obj Z₂ ⥤ P.obj X₁} {Cpp' : P.obj Z₂' ⥤ P.obj X₁'}
    (cp₁ : P.push p₁ ⊣ Cp₁) (cp₂ : P.push p₂ ⊣ Cp₂) (cp'₁ : P.push p'₁ ⊣ Cp'₁)
    (cp'₂ : P.push p'₂ ⊣ Cp'₂) (cpp : P.push (p₁ ≫ p₂) ⊣ Cpp)
    (cpp' : P.push (p'₁ ≫ p'₂) ⊣ Cpp')
    [IsIso (P.theta s)] [IsIso (P.theta t)] [IsIso (P.theta (s.horiz_comp t))] :
    P.beta (s.horiz_comp t) cpp cpp' =
      whiskerRight (conjugateIsoEquiv (cp₁.comp cp₂) cpp (P.pushComp p₁ p₂)).inv (P.pull q'₁) ≫
        TwoSquare.hComp (P.beta t cp₂ cp'₂) (P.beta s cp₁ cp'₁) ≫
          whiskerLeft (P.pull q₂)
            (conjugateIsoEquiv (cp'₁.comp cp'₂) cpp' (P.pushComp p'₁ p'₂)).hom := by
  sorry

end

section

open RelativeFM.BaseChangeMates
open CategoryTheory CategoryTheory.Functor
universe v u v₁ u₁
variable {S : Type u} [Category.{v} S]

set_option linter.checkUnivs false in
/-- **Remark 7.23 (3)** (`rem:abstract_nonsense_for_base_change3`), from `^*`: a contravariant
pseudofunctor `^*` on `S` (`PullPseudofunctor`) and adjoint triples `f^* ⊣ f_* ⊣ f^×` extend in
exactly one way to an adjoint triple of pseudofunctors (`IsAdjointTriple`, which renders the
definition of the remark): there is exactly one choice of unit and composition isomorphisms of
`_*` and `^×` with which the data form an adjoint triple.

Source statement: Suppose we have a contravariant $^{\ast}$ or a covariant $_{\ast}$ pseudofunctor
on $\mathbf{S}$.  Suppose furthermore that for each morphism $f\colon X\to Y$ on $\mathbf{S}$,
there is an adjoint triple $f^\ast\dashv f_\ast\dashv f^\times$, that we fix for each $f$.  Then
the data of these adjoint triples extend uniquely to an adjoint triple of pseudofunctors
$(^{\ast},\, _{\ast},\, ^{\times})$. -/
theorem rem_abstract_nonsense_for_base_change3_from_pull
    (P : PullPseudofunctor.{v, u, v₁, u₁} S)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → P.obj Y ⥤ P.obj X)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), P.push f ⊣ cross f) :
    ∃! d : (∀ X : S, P.push (𝟙 X) ≅ 𝟭 (P.obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P.push (f ≫ g) ≅ P.push f ⋙ P.push g) ×
        (∀ X : S, cross (𝟙 X) ≅ 𝟭 (P.obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f),
      IsAdjointTriple P.obj P.pull P.push cross P.adj adjCross P.pullId P.pullComp d.1 d.2.1
        d.2.2.1 d.2.2.2 := by
  sorry

set_option linter.checkUnivs false in
/-- **Remark 7.23 (3)** (`rem:abstract_nonsense_for_base_change3`), from `_*`: a covariant
pseudofunctor `_*` on `S` (its unit and composition isomorphisms with the pseudofunctor axioms)
and adjoint triples `f^* ⊣ f_* ⊣ f^×` extend in exactly one way to an adjoint triple of
pseudofunctors (`IsAdjointTriple`): there is exactly one choice of unit and composition
isomorphisms of `^*` and `^×` with which the data form an adjoint triple.

Source statement: as for `rem_abstract_nonsense_for_base_change3_from_pull`. -/
theorem rem_abstract_nonsense_for_base_change3_from_push (obj : S → Type u₁)
    [∀ X, Category.{v₁} (obj X)]
    (pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X) (push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X)
    (adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), push f ⊣ cross f)
    (pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X))
    (pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g)
    (push_assoc : ∀ {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
      (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
          (Functor.associator (push a) (push b) (push c)).hom =
        eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
          whiskerLeft (push a) (pushComp b c).hom)
    (push_id_comp : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
        eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv)
    (push_comp_id : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
        eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv) :
    ∃! d : (∀ X : S, pull (𝟙 X) ≅ 𝟭 (obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f) ×
        (∀ X : S, cross (𝟙 X) ≅ 𝟭 (obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f),
      IsAdjointTriple obj pull push cross adj adjCross d.1 d.2.1 pushId pushComp d.2.2.1
        d.2.2.2 := by
  sorry

end

end GL26
