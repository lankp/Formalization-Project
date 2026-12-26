/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Tags.Attribute
import Mathlib.Algebra.DirectSum.Basic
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
# The definitions of weak approximability that the statements of [LP26] and [GL26] use

The vocabulary of the statements of `Preprints/LP26.lean` and of Appendix A of [GL26]: the
definitions those statements mention, and nothing else.  Their API is in the files of their
subjects, which import this one.

## Main definitions

* `FourierMukai.WeakApproximability.shiftInterval`, `FourierMukai.WeakApproximability.shiftTail`,
  `FourierMukai.WeakApproximability.shiftImage`: classes of shifts of an object or of a class.
* `FourierMukai.WeakApproximability.Coprod`, `FourierMukai.WeakApproximability.envelope`: the
  closure under small coproducts and extensions, and the envelope `⟨H⟩^[a,b]`.
* `FourierMukai.WeakApproximability.IsCompactAb`,
  `FourierMukai.WeakApproximability.IsZeroDetecting`: compactness and generation.
* `FourierMukai.WeakApproximability.homZeroRight`: vanishing of Homs.
* `FourierMukai.WeakApproximability.PLift`, `FourierMukai.WeakApproximability.liftableClass`: lifts
  along `i^*` (Definition 4.5).
* `FourierMukai.WeakApproximability.Recollement`, `FourierMukai.WeakApproximability.gluedLe`:
  recollements (Setup 4.1) and the glued aisles.
* `FourierMukai.WeakApproximability.IsWeakApproximationData`,
  `FourierMukai.WeakApproximability.WeakApproximationData`,
  `FourierMukai.WeakApproximability.IsWeaklyApproximable`: weak approximation data and weak
  approximability (Definition 2.1).
* `FourierMukai.WeakApproximability.GluingSetup`: the standing setup of Section 4 (Setup 4.4).
* `FourierMukai.WeakApproximability.TStructureEquivalent`,
  `FourierMukai.WeakApproximability.InPreferredClass`: equivalence of `t`-structures and the
  preferred equivalence class.
* `FourierMukai.WeakApproximability.minusC`, `FourierMukai.WeakApproximability.boundedC`: the
  subcategories `𝒯^-_c` and `𝒯^b_c` of a `t`-structure.

## Implementation notes

Direct sums are indexed by a universe `w` which need not be the universe `v` of the morphisms:
`Coprod.{w}`, `envelope.{w}`, `IsCompactAb.{w}`, `IsWeakApproximationData.{w}`,
`InPreferredClass.{w}`.  The small direct sums of [LP26] are those with `w = v`.  The derived
category of an algebraic space has morphisms in `Type (u + 1)` and direct sums indexed by `Type u`,
so the two universes differ there.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
* [Nee24, Definitions 2.6 and 2.9, Remark 2.11]
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

section

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The class `H[a,b]` of [LP26], §2.1.2: objects isomorphic to `H⟦-k⟧` for some integer `k` with
`a ≤ k ≤ b`. -/
def shiftInterval (H : C) (a b : ℤ) : ObjectProperty C := fun X =>
  ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ Nonempty (X ≅ H⟦-k⟧)

/-- The smallest strictly full object property containing `P` and closed under `Type w`-indexed
coproducts and extensions.  Coproducts are represented by colimit presentations over `Discrete J`
for `J : Type w`.  The small coproducts of [LP26] are those with `w = v`, the universe of the
morphisms. -/
inductive Coprod (P : ObjectProperty C) : ObjectProperty C where
  | of_mem (X : C) (hX : P X) : Coprod P X
  | of_isoClosure {X Y : C} (e : X ≅ Y) (hX : Coprod P X) : Coprod P Y
  | of_colimitPresentation {X : C} {J : Type w} (pres : ColimitPresentation (Discrete J) X)
      (h : ∀ j, Coprod P (pres.diag.obj j)) : Coprod P X
  | of_extension (T : Triangle C) (hT : T ∈ distTriang C)
      (h₁ : Coprod P T.obj₁) (h₃ : Coprod P T.obj₃) : Coprod P T.obj₂

/-- `⟨H⟩^[a,b] = smd(Coprod(H[a,b]))`, with `Type w`-indexed coproducts. -/
def envelope (H : C) (a b : ℤ) : ObjectProperty C :=
  ObjectProperty.retractClosure (Coprod.{w} (shiftInterval H a b))

/-- **Compactness** against `Type w`-indexed direct sums (Stacks 07LS): for every family
`E : I → C` with `I : Type w` whose direct sum exists, the map
`⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)`, `(f_i) ↦ ∑ f_i ≫ ι_i`, is bijective.  For `w = v`, the universe of the
morphisms, it says that the functor `Hom(K, -)` with values in abelian groups preserves small
coproducts, which is the compactness of [LP26, §2.1.2]
(`isCompactAb_iff_preservesColimitsOfShape`).  The comparison with the strictly stronger
`Type`-valued `IsCoproductCompact` is in `FourierMukai/WeakApproximability/CompactAb.lean`. -/
class IsCompactAb (K : C) : Prop where
  /-- The map from the direct sum of the Hom groups to the maps into the direct sum is bijective. -/
  bijective {I : Type w} [DecidableEq I] (E : I → C) [HasCoproduct E] :
    Function.Bijective (DirectSum.toAddMonoid fun i => Preadditive.rightComp K (Sigma.ι E i))

/-- The strictly full class of objects isomorphic to `H⟦n⟧` for some `n ≥ n₀`.
This is the generating class occurring in the compactly generated aisle in
Lemma 3.5. -/
def shiftTail (H : C) (n₀ : ℤ) : ObjectProperty C := fun X =>
  ∃ n : ℤ, n₀ ≤ n ∧ Nonempty (X ≅ H⟦n⟧)

/-- The isomorphism-closed image of an object property under the shift by `s`, i.e. LP26's notation
`P⟦s⟧`. -/
def shiftImage (P : ObjectProperty C) (s : ℤ) : ObjectProperty C := fun X =>
  ∃ Y : C, P Y ∧ Nonempty (X ≅ Y⟦s⟧)

/-- Objects `Y` for which every morphism `H ⟶ Y` is zero. -/
def homZeroRight (H : C) : ObjectProperty C := fun Y => ∀ f : H ⟶ Y, f = 0

/-- The generation condition in **Section 2.1.2** of Lank--Pauwels: an object
receiving only zero maps from every integer shift of `G` is zero.  Unlike
`IsGenerator`, this predicate only tests objects, not arbitrary morphisms. -/
def IsZeroDetecting (G : C) : Prop :=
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

end FourierMukai.WeakApproximability

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

section

universe w v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- **Definition 2.1** (`def:weak_approx`), the conditions on a triple: `(G, T^{≤0}, A)` is
**weak approximation data** for `C` if `A > 0`, `G` is a compact generator, and
1. `G ∈ T^{≤A}` and `Hom(G, T^{≤-A}) = 0`;
2. every `F ∈ T^{≤0}` admits a distinguished triangle `E → F → D → E[1]` with
   `E ∈ ⟨G⟩^[-A,A]` and `D ∈ T^{≤-1}`.

A compact generator is a compact object (`IsCompactAb`) whose shifts detect zero objects
(`IsZeroDetecting`), as in [LP26, §2.1.2].  The direct sums in the compactness of `G` and in
`⟨G⟩^[-A,A]` are indexed by `Type w`; the small direct sums of [LP26] are those with `w = v`, the
universe of the morphisms.  The `t`-structure is Mathlib's `TStructure`, read with LP26's shift
`[n]` as Mathlib's `⟦n⟧`: then `t.le n = (t.le 0)⟦-n⟧` and `t.ge n = (t.ge 0)⟦-n⟧` are LP26's
`T^{≤ n} := T^{≤ 0}[-n]`, `T^{≥ n} := T^{≥ 0}[-n]` (§2.1.3); Mathlib's rotation of triangles (third
map `-f⟦1⟧`) is LP26's TR2, its truncation triangle `τ^{≤ 0}A ⟶ A ⟶ τ^{≥ 1}A ⟶` is LP26's, and
`truncLE n = truncLT (n + 1)`.  So the statements in `le`/`ge` and in shifts are LP26's under the
single identification `[n] = ⟦n⟧`.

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
  G_compact : IsCompactAb.{w} G
  /-- The shifts of `G` detect zero objects: `G` is a generator. -/
  G_isZeroDetecting : IsZeroDetecting G
  /-- Condition (1), first half: `G ∈ T^{≤A}`. -/
  G_mem_le : t.le A G
  /-- Condition (1), second half: `Hom(G, T^{≤-A}) = 0`. -/
  hom_vanishing : ∀ {Y : C}, t.le (-A) Y → ∀ f : G ⟶ Y, f = 0
  /-- Condition (2): every `F ∈ T^{≤0}` admits a distinguished triangle `E → F → D → E[1]` with
  `E ∈ ⟨G⟩^[-A,A]` and `D ∈ T^{≤-1}`. -/
  exists_triangle : ∀ F : C, t.le 0 F →
    ∃ (E D : C) (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ envelope.{w} G (-A) A E ∧ t.le (-1) D

/-- **Definition 2.1** (`def:weak_approx`), weak approximation data `(G, T^{≤0}, A)`: a compact
generator `G`, a `t`-structure and an integer `A` satisfying the conditions
`IsWeakApproximationData G t A`.  Its conditions are reached by the projections
`WeakApproximability.WeakApproximationData.A_pos`, `G_compact`, `G_isZeroDetecting`, `G_mem_le`,
`hom_vanishing` and `exists_triangle`.

Source statement: A triangulated category $\mathcal{T}$ is weakly approximable if there exist a
compact generator $G$, a $t$-structure $(\mathcal{T}^{\leq 0},\mathcal{T}^{\geq 0})$ and an integer
$A>0$ such that: […] We call $(G,\mathcal{T}^{\leq 0},A)$ weak approximation data.

The small coproducts that the source's convention includes in "compactly generated" are not part of
the definition; the results that need them assume `HasCoproducts`. -/
@[paper LP26 "def:weak_approx" "(weak approximation data)"]
structure WeakApproximationData (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
    [Pretriangulated C] where
  /-- The compact generator `G`. -/
  G : C
  /-- The `t`-structure. -/
  t : TStructure C
  /-- The integer `A > 0` of the approximation. -/
  A : ℤ
  /-- The triple `(G, t, A)` satisfies the conditions of Definition 2.1. -/
  isWeakApproximationData : IsWeakApproximationData.{w} G t A

/-- **Definition 2.1** (`def:weak_approx`): `C` is **weakly approximable** if it has weak
approximation data (with LP26's zero-detection condition, rather than ghost-freeness).

Source statement: A triangulated category $\mathcal{T}$ is weakly approximable if there exist a
compact generator $G$, a $t$-structure $(\mathcal{T}^{\leq 0},\mathcal{T}^{\geq 0})$ and an integer
$A>0$ such that: (1) $G\in \mathcal{T}^{\leq A}$ and $\operatorname{Hom}(G,\mathcal{T}^{\leq
-A})=0$; (2) every $F\in \mathcal{T}^{\leq 0}$ admits a distinguished triangle $E\to F\to D\to E[1]$
with $E\in \overline{\langle G\rangle}^{[-A,A]}$ and $D\in \mathcal{T}^{\leq -1}$. We call
$(G,\mathcal{T}^{\leq 0},A)$ weak approximation data.

The small coproducts that the source's convention includes in "compactly generated" are not part of
the definition; the results that need them assume `HasCoproducts`. -/
@[paper LP26 "def:weak_approx" "(weakly approximable)"]
def IsWeaklyApproximable (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
    [Pretriangulated C] : Prop :=
  Nonempty (WeakApproximationData.{w} C)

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
`WeakApproximability.GluingSetup.G_isZeroDetecting`, `GluingSetup.tD_le_zero_eq_coprod`.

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
  G'_compact : IsCompactAb.{vD} G'
  /-- `G'` generates. -/
  G'_isZeroDetecting : IsZeroDetecting G'
  /-- Eventual positive-degree self-Hom vanishing for `G'`. -/
  G'_eventual : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0
  /-- The normalizing shift. -/
  m : ℤ
  /-- The degree bound for `j^*G'`. -/
  jStar_G'_mem : tU.le m (R.jStar.obj G')
  /-- The degree-zero aisle on `D_Z` is compactly generated by `i^*G`. -/
  tZ_compactlyGenerated :
    tZ.le 0 = Coprod.{vZ} (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0)
  /-- The degree-zero aisle on `D_U` is compactly generated by `GU`. -/
  tU_compactlyGenerated : tU.le 0 = Coprod.{vU} (shiftTail GU 0)
  /-- The degree-zero aisle on `D` is the glued aisle. -/
  tD_glued : tD.le 0 = gluedLe R.iStar R.jStar tZ tU 0
  /-- The common bound `A` of Setup 4.4. -/
  A : ℤ
  /-- Condition (a1): `(i^*G, D_Z^{≤0}, A)` is weak approximation data for `D_Z`. -/
  approxZ : IsWeakApproximationData.{vZ} (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) tZ A
  /-- Condition (a2): `(G_U, D_U^{≤0}, A)` is weak approximation data for `D_U`. -/
  approxU : IsWeakApproximationData.{vU} GU tU A
  /-- Condition (a3): `Hom(G, D^{≤-A}) = 0`. -/
  G_hom_vanishing : ∀ {Y : D}, tD.le (-A) Y →
    ∀ f : (G'⟦m⟧ ⊞ R.jShriek.obj GU) ⟶ Y, f = 0

end SetupDeclaration

end FourierMukai.WeakApproximability

/-! ### Equivalence of `t`-structures and the preferred equivalence class -/

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Equivalence of `t`-structures** ([Nee24, Definition 2.9]): there is an `n > 0` with
`t₁^{≤ -n} ⊆ t₂^{≤ 0} ⊆ t₁^{≤ n}`. -/
def TStructureEquivalent (t₁ t₂ : TStructure C) : Prop :=
  ∃ n : ℤ, 0 < n ∧ t₁.le (-n) ≤ t₂.le 0 ∧ t₂.le 0 ≤ t₁.le n

/-- **Membership in the preferred equivalence class** ([Nee24, Definition 2.9 and
Remark 2.11]): there are a compact (`IsCompactAb.{w}`) zero-detecting `G` and a `t`-structure `t_G`
with `t_G^{≤0} = Coprod.{w}({G[n] : n ≥ 0})`, equivalent to `t`. -/
def InPreferredClass (t : TStructure C) : Prop :=
  ∃ (G : C) (tG : TStructure C), IsCompactAb.{w} G ∧ IsZeroDetecting G ∧
    tG.le 0 = Coprod.{w} (shiftTail G 0) ∧ TStructureEquivalent t tG

end FourierMukai.WeakApproximability

/-! ### The subcategories `𝒯^-_c` and `𝒯^b_c` -/

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **`𝒯^-_c`** (LP26 §2, `sec:prelim_t-structures_t_structures`): for a `t`-structure `t` and a
class `P` of objects (the compact objects `𝒯^c`), the objects `E` such that for every `n > 0`
there is a distinguished triangle `D → E → F → D[1]` with `D ∈ P` and `F ∈ 𝒯^{≤ -n}`. -/
def minusC (t : TStructure C) (P : ObjectProperty C) : ObjectProperty C := fun E =>
  ∀ n : ℤ, 0 < n → ∃ (D F : C) (f : D ⟶ E) (g : E ⟶ F) (h : F ⟶ D⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang C ∧ P D ∧ t.le (-n) F

/-- **`𝒯^b_c := 𝒯^b ∩ 𝒯^-_c`** (LP26 §2, `sec:prelim_t-structures_t_structures`), with `𝒯^b`
Mathlib's `TStructure.bounded` (`𝒯^+ ∩ 𝒯^-`). -/
def boundedC (t : TStructure C) (P : ObjectProperty C) : ObjectProperty C := fun E =>
  t.bounded E ∧ minusC t P E

end FourierMukai.WeakApproximability
