/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Tags.Attribute
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Limits.Presentation
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# The definitions of weak approximability that the statements of [LP26] use

The vocabulary of the statements of `Preprints/LP26.lean`: the definitions those statements
mention, with their docstrings, names, namespaces and bodies as the library uses them, and
nothing else.  Their API is in the files of their subjects, which import this one.

## Main definitions

* `RelativeWeakApprox.shiftInterval`, `RelativeWeakApprox.shiftTail`,
  `RelativeWeakApprox.shiftImage`: classes of shifts of an object or of a class.
* `RelativeWeakApprox.Coprod`, `RelativeWeakApprox.envelope`: the closure under small coproducts
  and extensions, and the envelope `⟨H⟩^[a,b]`.
* `RelativeWeakApprox.IsCompactAb`, `RelativeWeakApprox.IsPaperGenerator`: compactness and
  generation.
* `RelativeWeakApprox.homZeroRight`: vanishing of Homs.
* `RelativeWeakApprox.PLift`, `RelativeWeakApprox.liftableClass`: lifts along `i^*`
  (Definition 4.5).
* `RelativeWeakApprox.Recollement`, `RelativeWeakApprox.gluedLe`: recollements (Setup 4.1) and
  the glued aisles.
* `RelativeWeakApprox.PaperM2.IsWeakApproximationData`,
  `RelativeWeakApprox.PaperM2.PaperWeakApproximationData`,
  `RelativeWeakApprox.PaperM2.SatisfiesPaperWA`: weak approximation data and weak approximability
  (Definition 2.1).
* `RelativeWeakApprox.PaperM2.GluingSetup`, `RelativeWeakApprox.PaperM2.envelopeAndLe`: the
  standing setup of Section 4 (Setup 4.4).

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

@[expose] public section

namespace RelativeWeakApprox

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

section

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The class `H[a,b]` of the paper, §2.1.2: objects isomorphic to `H⟦-k⟧` for
some integer `k` with `a ≤ k ≤ b`. -/
def shiftInterval (H : C) (a b : ℤ) : ObjectProperty C := fun X =>
  ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ Nonempty (X ≅ H⟦-k⟧)

/-- The smallest strictly full object property containing `P` and closed under
small coproducts and extensions.  Coproducts are represented by colimit
presentations over `Discrete J` for `J : Type v`. -/
inductive Coprod (P : ObjectProperty C) : ObjectProperty C where
  | of_mem (X : C) (hX : P X) : Coprod P X
  | of_isoClosure {X Y : C} (e : X ≅ Y) (hX : Coprod P X) : Coprod P Y
  | of_colimitPresentation {X : C} {J : Type v} (pres : ColimitPresentation (Discrete J) X)
      (h : ∀ j, Coprod P (pres.diag.obj j)) : Coprod P X
  | of_extension (T : Triangle C) (hT : T ∈ distTriang C)
      (h₁ : Coprod P T.obj₁) (h₃ : Coprod P T.obj₃) : Coprod P T.obj₂

/-- `⟨H⟩^[a,b] = smd(Coprod(H[a,b]))`. -/
def envelope (H : C) (a b : ℤ) : ObjectProperty C :=
  ObjectProperty.retractClosure (Coprod (shiftInterval H a b))

/-- Compactness of `H` in the paper's sense: the `AddCommGrpCat`-valued functor
`Hom(H, -)` preserves `Type v`-small coproducts.  This is the notion used by
`WeakApproximationData` and throughout §4; see `FourierMukai/WeakApproximability/CompactAb.lean` for
its API and for the comparison with the strictly stronger `Type`-valued
`IsCoproductCompact` of `FourierMukai/WeakApproximability/Basic.lean`. -/
class IsCompactAb (H : C) : Prop where
  preserves (J : Type v) :
    PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (.op H))

attribute [instance] IsCompactAb.preserves

/-- The strictly full class of objects isomorphic to `H⟦n⟧` for some `n ≥ n₀`.
This is the generating class occurring in the compactly generated aisle in
Lemma 3.5. -/
def shiftTail (H : C) (n₀ : ℤ) : ObjectProperty C := fun X =>
  ∃ n : ℤ, n₀ ≤ n ∧ Nonempty (X ≅ H⟦n⟧)

/-- The isomorphism-closed image of an object property under the shift by `s`,
i.e. the paper's notation `P⟦s⟧`. -/
def shiftImage (P : ObjectProperty C) (s : ℤ) : ObjectProperty C := fun X =>
  ∃ Y : C, P Y ∧ Nonempty (X ≅ Y⟦s⟧)

/-- Objects `Y` for which every morphism `H ⟶ Y` is zero. -/
def homZeroRight (H : C) : ObjectProperty C := fun Y => ∀ f : H ⟶ Y, f = 0

/-- The generation condition in **Section 2.1.2** of Lank--Pauwels: an object
receiving only zero maps from every integer shift of `G` is zero.  Unlike
`IsGenerator`, this predicate only tests objects, not arbitrary morphisms. -/
def IsPaperGenerator (G : C) : Prop :=
  ∀ {E : C}, (∀ n : ℤ, ∀ f : G⟦n⟧ ⟶ E, f = 0) → IsZero E

end

section

universe vZ uZ vD uD

variable {DZ : Type uZ} {D : Type uD}
  [Category.{vZ} DZ] [Category.{vD} D]

/-- **Definition 4.5** (`def:lift`). A `P`-lift of `f' : E' ⟶ iStar.obj Y` consists of an
object `source` in `P`, a morphism `q : source ⟶ Y`, and an isomorphism
`θ : iStar.obj source ≅ E'` such that `iStar.map q = θ.hom ≫ f'`.

Source statement: Assume \Cref{setup:standing}. Let $E^\prime \in \mathcal{D}_Z$, $Y\in
\mathcal{D}$, and $f^\prime \colon E^\prime \to i^\ast Y$. A $\mathcal{P}$-lift of $f^\prime$ is a
pair $(q,\theta)$ consisting of a morphism $q\colon E\to Y$ with $E\in \mathcal{P}$ and an
isomorphism $\theta\colon i^\ast E \to E^\prime$ such that $i^\ast q = f^\prime \circ \theta$.

Here `iStar`, `P` are an arbitrary functor and an arbitrary property of objects; in the source they
are $i^\ast$ and $\mathcal{P}$ of Setup 4.4 (`envelopeAndLe`). -/
@[paper LP26 "def:lift"]
structure PLift (iStar : D ⥤ DZ) (P : ObjectProperty D)
    {E' : DZ} {Y : D} (f' : E' ⟶ iStar.obj Y) where
  /-- The source of the lift. -/
  source : D
  /-- The lifted morphism. -/
  q : source ⟶ Y
  /-- The identification of `iStar` applied to the source with `E'`. -/
  θ : iStar.obj source ≅ E'
  /-- The source belongs to the prescribed object property. -/
  source_mem : P source
  /-- The lifting triangle commutes. -/
  comm : iStar.map q = θ.hom ≫ f'

end

section

universe w vZ uZ vD uD

noncomputable section

/-- Sources every map from which, to `i^*` of an object of `K`, has a `P`-lift. -/
def liftableClass {DZ : Type uZ} {D : Type uD} [Category.{vZ} DZ] [Category.{vD} D]
    (iStar : D ⥤ DZ) (P : ObjectProperty D) (K : ObjectProperty D) : ObjectProperty DZ :=
  fun E' => ∀ {Y : D}, K Y → ∀ f' : E' ⟶ iStar.obj Y, Nonempty (PLift iStar P f')

end

end

section

open scoped ZeroObject

universe vD uD vZ uZ vU uU

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
variable {DZ : Type uZ} [Category.{vZ} DZ] [Preadditive DZ] [HasZeroObject DZ]
  [HasShift DZ ℤ] [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
variable {DU : Type uU} [Category.{vU} DU] [Preadditive DU] [HasZeroObject DU]
  [HasShift DU ℤ] [∀ (n : ℤ), (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- The degree-`n` aisle determined by the gluing conditions on `i^*` and
`j^*`.  For `n = 0` this is the defining aisle of the glued `t`-structure. -/
def gluedLe (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    (tZ : TStructure DZ) (tU : TStructure DU) (n : ℤ) : ObjectProperty D :=
  fun E => tZ.le n (iStar.obj E) ∧ tU.le n (jStar.obj E)

end

section

open ZeroObject

universe vZ uZ vD uD vU uU

/-- **Setup 4.1** (`setup:recollement`): a recollement of triangulated categories.  The compact
generation of `D_Z`, `D`, `D_U` assumed in the setup is a hypothesis of the results that use it.
Here `iStar`, `iLower`, `iShriek`
are `i^*`, `i_*`, `i^!`, and `jShriek`, `jStar`, `jUpper` are `j_!`, `j^*`,
`j_*`.

The three zero-composite conditions and the two distinguished gluing triangles
are fields, as required for the subsequent development.  Naturality of the
connecting transformations is the third-square functoriality condition; the
other two squares follow from naturality of the adjunction (co)units.

Source statement: Consider a recollement of singly compactly generated triangulated categories: [the
diagram of functors $i_\ast\colon \mathcal{D}_Z\to\mathcal{D}$, $i^\ast, i^!\colon
\mathcal{D}\to\mathcal{D}_Z$, $j^\ast\colon \mathcal{D}\to\mathcal{D}_U$, $j_!, j_\ast\colon
\mathcal{D}_U\to\mathcal{D}$] For every $E\in \mathcal{D}$, there are distinguished triangles
$\begin{aligned} j_! j^\ast E & \xrightarrow{\epsilon_E} E \xrightarrow{\eta_E} i_\ast i^\ast E
\xrightarrow{\varphi_E} j_! j^\ast E[1], \\& i_\ast i^! E \to E \to j_\ast j^\ast E \to i_\ast i^!
E[1]. \end{aligned}$ Here $\epsilon$ is the counit of $j_! \dashv j^\ast$ and $\eta$ is the unit of
$i^\ast \dashv i_\ast$. -/
@[paper LP26 "setup:recollement"]
structure Recollement (DZ : Type uZ) (D : Type uD) (DU : Type uU)
    [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
    [Preadditive DZ] [Preadditive D] [Preadditive DU]
    [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
    [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
    [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
    [∀ (n : ℤ), (shiftFunctor D n).Additive]
    [∀ (n : ℤ), (shiftFunctor DU n).Additive]
    [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
    [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
    [CategoryTheory.IsTriangulated DU] where
  /-- The upper-star functor `i^* : D ⥤ D_Z`. -/
  iStar : D ⥤ DZ
  /-- The lower-star functor `i_* : D_Z ⥤ D`. -/
  iLower : DZ ⥤ D
  /-- The upper-shriek functor `i^! : D ⥤ D_Z`. -/
  iShriek : D ⥤ DZ
  /-- The lower-shriek functor `j_! : D_U ⥤ D`. -/
  jShriek : DU ⥤ D
  /-- The upper-star functor `j^* : D ⥤ D_U`. -/
  jStar : D ⥤ DU
  /-- The lower-star functor `j_* : D_U ⥤ D`. -/
  jUpper : DU ⥤ D
  /-- `i^*` commutes with integer shifts. -/
  [iStarCommShift : iStar.CommShift ℤ]
  /-- `i_*` commutes with integer shifts. -/
  [iLowerCommShift : iLower.CommShift ℤ]
  /-- `i^!` commutes with integer shifts. -/
  [iShriekCommShift : iShriek.CommShift ℤ]
  /-- `j_!` commutes with integer shifts. -/
  [jShriekCommShift : jShriek.CommShift ℤ]
  /-- `j^*` commutes with integer shifts. -/
  [jStarCommShift : jStar.CommShift ℤ]
  /-- `j_*` commutes with integer shifts. -/
  [jUpperCommShift : jUpper.CommShift ℤ]
  /-- `i^*` is exact. -/
  [iStar_exact : iStar.IsTriangulated]
  /-- `i_*` is exact. -/
  [iLower_exact : iLower.IsTriangulated]
  /-- `i^!` is exact. -/
  [iShriek_exact : iShriek.IsTriangulated]
  /-- `j_!` is exact. -/
  [jShriek_exact : jShriek.IsTriangulated]
  /-- `j^*` is exact. -/
  [jStar_exact : jStar.IsTriangulated]
  /-- `j_*` is exact. -/
  [jUpper_exact : jUpper.IsTriangulated]
  /-- The adjunction `i^* ⊣ i_*`. -/
  iStarAdj : iStar ⊣ iLower
  /-- The adjunction `i_* ⊣ i^!`. -/
  iLowerAdj : iLower ⊣ iShriek
  /-- The adjunction `j_! ⊣ j^*`. -/
  jShriekAdj : jShriek ⊣ jStar
  /-- The adjunction `j^* ⊣ j_*`. -/
  jStarAdj : jStar ⊣ jUpper
  /-- `i_*` is full. -/
  [iLower_full : iLower.Full]
  /-- `i_*` is faithful. -/
  [iLower_faithful : iLower.Faithful]
  /-- `j_!` is full. -/
  [jShriek_full : jShriek.Full]
  /-- `j_!` is faithful. -/
  [jShriek_faithful : jShriek.Faithful]
  /-- `j_*` is full. -/
  [jUpper_full : jUpper.Full]
  /-- `j_*` is faithful. -/
  [jUpper_faithful : jUpper.Faithful]
  /-- The kernel of `j^*` is the essential image of `i_*`. -/
  kernel (X : D) :
    Nonempty (jStar.obj X ≅ 0) ↔ ∃ Y : DZ, Nonempty (X ≅ iLower.obj Y)
  /-- The composite `j^* i_*` is naturally isomorphic to zero. -/
  iLowerCompJStarIso : iLower ⋙ jStar ≅ 0
  /-- The composite `i^! j_*` is naturally isomorphic to zero. -/
  jUpperCompIShriekIso : jUpper ⋙ iShriek ≅ 0
  /-- The composite `i^* j_!` is naturally isomorphic to zero. -/
  jShriekCompIStarIso : jShriek ⋙ iStar ≅ 0
  /-- The natural connecting map in the first gluing triangle. -/
  firstConnecting :
    iStar ⋙ iLower ⟶ jStar ⋙ jShriek ⋙ shiftFunctor D (1 : ℤ)
  /-- The natural connecting map in the second gluing triangle. -/
  secondConnecting :
    jStar ⋙ jUpper ⟶ iShriek ⋙ iLower ⋙ shiftFunctor D (1 : ℤ)
  /-- Distinguishedness of the first gluing triangle of Setup 4.1. -/
  first_distinguished (X : D) :
    Triangle.mk (jShriekAdj.counit.app X) (iStarAdj.unit.app X)
      (firstConnecting.app X) ∈ distTriang D
  /-- Distinguishedness of the second gluing triangle of Setup 4.1. -/
  second_distinguished (X : D) :
    Triangle.mk (iLowerAdj.counit.app X) (jStarAdj.unit.app X)
      (secondConnecting.app X) ∈ distTriang D

attribute [instance] Recollement.iStarCommShift Recollement.iLowerCommShift
  Recollement.iShriekCommShift Recollement.jShriekCommShift
  Recollement.jStarCommShift Recollement.jUpperCommShift
  Recollement.iStar_exact Recollement.iLower_exact Recollement.iShriek_exact
  Recollement.jShriek_exact Recollement.jStar_exact Recollement.jUpper_exact
  Recollement.iLower_full Recollement.iLower_faithful
  Recollement.jShriek_full Recollement.jShriek_faithful
  Recollement.jUpper_full Recollement.jUpper_faithful

end

end RelativeWeakApprox

namespace RelativeWeakApprox.PaperM2

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

section

universe v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- **Definition 2.1** (`def:weak_approx`), the conditions on a triple: `(G, T^{≤0}, A)` is
**weak approximation data** for `C` if `A > 0`, `G` is a compact generator, and
1. `G ∈ T^{≤A}` and `Hom(G, T^{≤-A}) = 0`;
2. every `F ∈ T^{≤0}` admits a distinguished triangle `E → F → D → E[1]` with
   `E ∈ ⟨G⟩^[-A,A]` and `D ∈ T^{≤-1}`.

A compact generator is a compact object (`IsCompactAb`) whose shifts detect zero objects
(`IsPaperGenerator`), as in [LP26, §2.1.2].  The `t`-structure is Mathlib's `TStructure`, read
with the paper's shift `[n]` as Mathlib's `⟦n⟧`: then `t.le n = (t.le 0)⟦-n⟧` and
`t.ge n = (t.ge 0)⟦-n⟧` are the paper's `T^{≤ n} := T^{≤ 0}[-n]`, `T^{≥ n} := T^{≥ 0}[-n]`
(§2.1.3); Mathlib's rotation of triangles (third map `-f⟦1⟧`) is the paper's TR2, its truncation
triangle `τ^{≤ 0}A ⟶ A ⟶ τ^{≥ 1}A ⟶` is the paper's, and `truncLE n = truncLT (n + 1)`.  So the
statements in `le`/`ge` and in shifts are the paper's under the single identification `[n] = ⟦n⟧`.

Source statement: A triangulated category $\mathcal{T}$ is weakly approximable if there exist a
compact generator $G$, a $t$-structure $(\mathcal{T}^{\leq 0},\mathcal{T}^{\geq 0})$ and an
integer $A>0$ such that: (1) $G\in \mathcal{T}^{\leq A}$ and
$\operatorname{Hom}(G,\mathcal{T}^{\leq -A})=0$; (2) every $F\in \mathcal{T}^{\leq 0}$ admits a
distinguished triangle $E\to F\to D\to E[1]$ with $E\in \overline{\langle G\rangle}^{[-A,A]}$
and $D\in \mathcal{T}^{\leq -1}$.  We call $(G,\mathcal{T}^{\leq 0},A)$ weak approximation
data. -/
@[paper LP26 "def:weak_approx" "(the conditions on (G, T^{≤0}, A))"]
structure IsWeakApproximationData (G : C) (t : TStructure C) (A : ℤ) : Prop where
  /-- The integer `A` is positive. -/
  A_pos : 0 < A
  /-- `G` is compact. -/
  G_compact : IsCompactAb G
  /-- The shifts of `G` detect zero objects: `G` is a generator. -/
  G_paperGenerates : IsPaperGenerator G
  /-- Condition (1), first half: `G ∈ T^{≤A}`. -/
  G_mem_le : t.le A G
  /-- Condition (1), second half: `Hom(G, T^{≤-A}) = 0`. -/
  hom_vanishing : ∀ {Y : C}, t.le (-A) Y → ∀ f : G ⟶ Y, f = 0
  /-- Condition (2): every `F ∈ T^{≤0}` admits a distinguished triangle `E → F → D → E[1]` with
  `E ∈ ⟨G⟩^[-A,A]` and `D ∈ T^{≤-1}`. -/
  exists_triangle : ∀ F : C, t.le 0 F →
    ∃ (E D : C) (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ envelope G (-A) A E ∧ t.le (-1) D

/-- **Definition 2.1** (`def:weak_approx`), weak approximation data `(G, T^{≤0}, A)`: a compact
generator `G`, a `t`-structure and an integer `A` satisfying the conditions
`IsWeakApproximationData G t A`.  Its conditions are reached by the projections
`PaperWeakApproximationData.A_pos`, `G_compact`, `G_paperGenerates`, `G_mem_le`,
`hom_vanishing` and `exists_triangle`.

Source statement: A triangulated category $\mathcal{T}$ is weakly approximable if there exist a
compact generator $G$, a $t$-structure $(\mathcal{T}^{\leq 0},\mathcal{T}^{\geq 0})$ and an integer
$A>0$ such that: […] We call $(G,\mathcal{T}^{\leq 0},A)$ weak approximation data.

The small coproducts that the source's convention includes in "compactly generated" are not part of
the definition; the results that need them assume `HasCoproducts`. -/
@[paper LP26 "def:weak_approx" "(weak approximation data)"]
structure PaperWeakApproximationData (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
    [Pretriangulated C] where
  /-- The compact generator `G`. -/
  G : C
  /-- The `t`-structure. -/
  t : TStructure C
  /-- The integer `A > 0` of the approximation. -/
  A : ℤ
  /-- The triple `(G, t, A)` satisfies the conditions of Definition 2.1. -/
  isWeakApproximationData : IsWeakApproximationData G t A

/-- **Definition 2.1** (`def:weak_approx`): `C` is **weakly approximable** if it has weak
approximation data (with the paper's zero-detection condition, rather than ghost-freeness).

Source statement: A triangulated category $\mathcal{T}$ is weakly approximable if there exist a
compact generator $G$, a $t$-structure $(\mathcal{T}^{\leq 0},\mathcal{T}^{\geq 0})$ and an integer
$A>0$ such that: (1) $G\in \mathcal{T}^{\leq A}$ and $\operatorname{Hom}(G,\mathcal{T}^{\leq
-A})=0$; (2) every $F\in \mathcal{T}^{\leq 0}$ admits a distinguished triangle $E\to F\to D\to E[1]$
with $E\in \overline{\langle G\rangle}^{[-A,A]}$ and $D\in \mathcal{T}^{\leq -1}$. We call
$(G,\mathcal{T}^{\leq 0},A)$ weak approximation data.

The small coproducts that the source's convention includes in "compactly generated" are not part of
the definition; the results that need them assume `HasCoproducts`. -/
@[paper LP26 "def:weak_approx" "(weakly approximable)"]
def SatisfiesPaperWA (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
    [Pretriangulated C] : Prop :=
  Nonempty (PaperWeakApproximationData C)

end

section

open scoped ZeroObject

universe v uZ uD uU

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU]

/-- The property `P` of Setup 4.4, with `K = A+1` and `B = 3*A`. -/
def envelopeAndLe (G : D) (tD : TStructure D) (A : ℤ) : ObjectProperty D := fun E =>
  envelope G (-3 * A) (3 * A) E ∧ tD.le (A + 1) E

end

section SetupDeclaration

universe vZ uZ vD uD vU uU

variable (DZ : Type uZ) (D : Type uD) (DU : Type uU)
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

/-- **Setup 4.4** (`setup:standing`): a recollement `D_Z → D → D_U` with `D_Z` and `D_U`
weakly approximable; a compact generator `G'` of `D` with `Hom(G', G'[n]) = 0` for `n ≫ 0`; a
compact generator `G_U` of `D_U`; an integer `m` with `j^*G' ∈ D_U^{≤m}` (Lemma 4.3(1)), and the
normalized generator `G = G'[m] ⊕ j_!G_U` (`GluingSetup.G`); the `t`-structures `D_U^{≤0}`
compactly generated by `G_U`, `D_Z^{≤0}` compactly generated by `i^*G`, and `D^{≤0}` the glued
`t`-structure; weak approximation data `(i^*G, D_Z^{≤0}, A)` and `(G_U, D_U^{≤0}, A)` and the
vanishing `Hom(G, D^{≤-A}) = 0`, with a common bound `A`.

Conditions (a1)–(a3) are the fields `approxZ`, `approxU` (the conditions of Definition 2.1 for the
displayed triples, `IsWeakApproximationData`) and `G_hom_vanishing`; `A > 0` follows
(`GluingSetup.A_pos`).  The conclusions of Lemma 4.3(2)--(3) that Setup 4.4 records (`G` is a
compact generator, `D^{≤0}` is compactly generated by `G`) are theorems: `GluingSetup.G_compact`,
`GluingSetup.G_paperGenerates`, `GluingSetup.tD_le_zero_eq_coprod`.

Source statement: Consider \Cref{setup:recollement}. Assume that $\mathcal{D}_Z$ and $\mathcal{D}_U$
are weakly approximable. Suppose $\mathcal{D}$ has a compact generator $G^\prime$ satisfying
$\operatorname{Hom}(G^\prime,G^\prime[n])=0$ for $n\gg 0$. Fix a compact generator $G_U$ of
$\mathcal{D}_U$. Choose $m$ and $G = G^\prime[m]\oplus j_! G_U$ from \Cref{lem:normalize}. Consider
the following $t$-structures: $\mathcal{D}_U^{\leq 0}$ is compactly generated by $G_U$;
$\mathcal{D}_Z^{\leq 0}$ is compactly generated by $i^\ast G$; $\mathcal{D}^{\leq 0}$ is the glued
$t$-structure (by \Cref{lem:normalize}\eqref{lem:normalize3}, it is the $t$-structure compactly
generated by $G$; hence, $G\in \mathcal{D}^{\leq 0}$). Note that $\mathcal{D}_U^{\leq 0}$ and
$\mathcal{D}_Z^{\leq 0}$ are respectively in the preferred equivalence classes of $\mathcal{D}_U$
and $\mathcal{D}_Z$. By \cite[Lemma 3.7]{Burke/Neeman/Pauwels:2023} (equivalently, \cite[Proposition
3.6]{Neeman:2026}), \Cref{lem:hom_vanishing}, and \Cref{lem:normalize}\eqref{lem:normalize4}, there
exist $A_1,A_2,A_3 \gg 0$ such that the following hold: (1) $(i^\ast G,\mathcal{D}_Z^{\leq 0},A_1)$
is weak approximation data for $\mathcal{D}_Z$ (2) $(G_U,\mathcal{D}_U^{\leq 0},A_2)$ is weak
approximation data for $\mathcal{D}_U$ (3) $\operatorname{Hom}(G,\mathcal{D}^{\leq -A_3})=0$. Set
$A= \max\{A_1,A_2,A_3\}$. Define $K := A+1$, $B := 3A$, and $\mathcal{P} := \overline{\langle
G\rangle}^{[-B,B]} \cap \mathcal{D}^{\leq K}$. By \Cref{lem:closures}\eqref{lem:closures1}, and the
fact that aisles are closed under extensions and small coproducts, $\mathcal{P}$ is closed under
small coproducts and extensions. Since $j_! G_U$ is a direct summand of $G$, it follows that $j_!
G_U\in \overline{\langle G\rangle}^{[0,0]}$.

The integer `m` is any one with `j^*G' ∈ D_U^{≤m}`, and `A` any common bound for (1)–(3), such as
the maximum of the source.  `K`, `B` and `P` are `GluingSetup.K`, `GluingSetup.B` and
`GluingSetup.P`. -/
@[paper LP26 "setup:standing"]
structure GluingSetup where
  /-- The recollement. -/
  R : Recollement DZ D DU
  /-- The t-structure on `D`. -/
  tD : TStructure D
  /-- The t-structure on `D_Z`. -/
  tZ : TStructure DZ
  /-- The t-structure on `D_U`. -/
  tU : TStructure DU
  /-- The chosen compact generator of `D_U`. -/
  GU : DU
  /-- The chosen compact generator of `D`. -/
  G' : D
  /-- `G'` is coproduct-compact. -/
  G'_compact : IsCompactAb G'
  /-- `G'` generates. -/
  G'_paperGenerates : IsPaperGenerator G'
  /-- Eventual positive-degree self-Hom vanishing for `G'`. -/
  G'_eventual : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0
  /-- The normalizing shift. -/
  m : ℤ
  /-- The degree bound for `j^*G'`. -/
  jStar_G'_mem : tU.le m (R.jStar.obj G')
  /-- The degree-zero aisle on `D_Z` is compactly generated by `i^*G`. -/
  tZ_compactlyGenerated :
    tZ.le 0 = Coprod (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0)
  /-- The degree-zero aisle on `D_U` is compactly generated by `GU`. -/
  tU_compactlyGenerated : tU.le 0 = Coprod (shiftTail GU 0)
  /-- The degree-zero aisle on `D` is the glued aisle. -/
  tD_glued : tD.le 0 = gluedLe R.iStar R.jStar tZ tU 0
  /-- The common bound `A` of Setup 4.4. -/
  A : ℤ
  /-- Condition (a1): `(i^*G, D_Z^{≤0}, A)` is weak approximation data for `D_Z`. -/
  approxZ : IsWeakApproximationData (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) tZ A
  /-- Condition (a2): `(G_U, D_U^{≤0}, A)` is weak approximation data for `D_U`. -/
  approxU : IsWeakApproximationData GU tU A
  /-- Condition (a3): `Hom(G, D^{≤-A}) = 0`. -/
  G_hom_vanishing : ∀ {Y : D}, tD.le (-A) Y →
    ∀ f : (G'⟦m⟧ ⊞ R.jShriek.obj GU) ⟶ Y, f = 0

end SetupDeclaration

end RelativeWeakApprox.PaperM2
