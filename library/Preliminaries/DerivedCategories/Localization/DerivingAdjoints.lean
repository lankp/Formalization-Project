/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/DerivingAdjoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Deriving adjoints

Let `F : 𝒟 ⥤ 𝒟'` be right adjoint to `G : 𝒟' ⥤ 𝒟`, let `S`, resp. `S'`, be a class of morphisms
of `𝒟`, resp. `𝒟'`, and let `Q : 𝒟 ⥤ S⁻¹𝒟`, `Q' : 𝒟' ⥤ (S')⁻¹𝒟'` be localization functors.
Write `RF` for the partially defined right derived functor of `Q' ∘ F` with respect to `S`, and
`LG` for the partially defined left derived functor of `Q ∘ G` with respect to `S'`. Thus `RF` is
defined at an object `K` of `𝒟` when the ind-object
$$ (s : K \to I) \longmapsto Q'(F(I)), \qquad s \in S, $$
of `(S')⁻¹𝒟'` is essentially constant, its value being `RF(K)`, and dually `LG` is defined at an
object `M` of `𝒟'` when the pro-object `(t : P ⟶ M) ↦ Q(G(P))`, `t ∈ S'`, of `S⁻¹𝒟` is
essentially constant with value `LG(M)`.

This file proves that the derived functors of an adjoint pair are adjoint, in three forms.

*Pointwise.* If `RF` is defined at `K` and `LG` is defined at `M`, then the adjunction between
`F` and `G` descends to a bijection
$$ \operatorname{Hom}_{(S')^{-1}\mathcal{D}'}(M, RF(K)) =
   \operatorname{Hom}_{S^{-1}\mathcal{D}}(LG(M), K), $$
and this bijection is the unique one compatible with the fractions computing the two sides: a
morphism `M ⟶ RF(K)` of `(S')⁻¹𝒟'` is `Q'(t)⁻¹ ≫ Q'(f) ≫ (coprojection at s)` for an index
`s : K ⟶ I` of the ind-object, an index `t : P ⟶ M` of the pro-object and a morphism
`f : P ⟶ F(I)` of `𝒟'`, and it corresponds to `(projection at t) ≫ Q(f^♯) ≫ Q(s)⁻¹`, where
`f^♯ : G(P) ⟶ I` is the morphism adjoint to `f`.

*Pointwise, between derived categories of abelian categories.* For `F : 𝒜 ⥤ ℬ` and `G : ℬ ⥤ 𝒜`
functors of abelian categories with `F` right adjoint to `G`, the induced functors
`K(F) : K(𝒜) ⥤ K(ℬ)` and `K(G) : K(ℬ) ⥤ K(𝒜)` of the unbounded homotopy categories have
partially defined derived functors `RF` and `LG` with respect to the quasi-isomorphisms, and the
same bijection
$$ \operatorname{Hom}_{D(\mathcal{B})}(M, RF(K)) =
   \operatorname{Hom}_{D(\mathcal{A})}(LG(M), K) $$
holds. Here the numerator `f : P ⟶ F(I)` of a fraction is a chain map and the morphism
corresponding to it on the other side is its degreewise transpose `g : G(P) ⟶ I`, that is
`f.f n = adj.homEquiv _ _ (g.f n)` for every `n`.

*Globally.* If `RF` and `LG` are defined at *every* object, so that they are functors
`RF : S⁻¹𝒟 ⥤ (S')⁻¹𝒟'` and `LG : (S')⁻¹𝒟' ⥤ S⁻¹𝒟` equipped with the canonical maps
`β : Q'(F(K)) ⟶ RF(Q(K))` and `α : LG(Q'(M)) ⟶ Q(G(M))`, then `RF` is right adjoint to `LG`, by
the adjunction which is compatible with `β`, `α` and the given adjunction between `F` and `G`.

## Main results

* `CategoryTheory.Adjunction.exists_derived_of_isRightDerivedValueAt_of_isLeftDerivedValueAt`:
  the derived adjunction `LG ⊣ RF`, [Stacks 09T5].

## Implementation notes

*Plain categories rather than triangulated ones.* The source states the pointwise result in the
situation of [Stacks, Tag 0FNC]: `F` and `G` exact functors of triangulated categories and `S`,
`S'` multiplicative systems compatible with the triangulated structures. Neither the statement nor
the source's proof uses the triangulated structure or exactness: the proof is the calculus of
fractions (which describes the two sides as colimits over the index categories), the interchange
of two filtered colimits, essential constancy (Tags 05PY and 05PZ, which is what makes `Hom`
commute with the colimit computing the value) and adjointness. So the statement is made for
arbitrary categories `𝒟`, `𝒟'` and morphism properties `S`, `S'`; specializing to the source's
situation — where `S` and `S'` are multiplicative systems by Tag 05R4 — recovers the source's
lemma. Of the two halves of the calculus of fractions, `S` is used through its *left* fractions
(`Hom_{S⁻¹𝒟}(G(P), K) = colim_{s : K → I} Hom_𝒟(G(P), I)`) and `S'` through its *right* fractions
(`Hom_{(S')⁻¹𝒟'}(M, F(I)) = colim_{t : P → M} Hom_{𝒟'}(P, F(I))`), so only those two hypotheses
are imposed; the localizations `Q`, `Q'` are arbitrary localization functors, not the canonical
construction. The same generality is used for the global statement, which the source states for
the total derived functors `RF : D(𝒜) ⥤ D(ℬ)`, `LG : D(ℬ) ⥤ D(𝒜)` of functors of abelian
categories: specializing to `𝒟 = K(𝒜)`, `𝒟' = K(ℬ)` with `S`, `S'` the quasi-isomorphisms
recovers it.

*Definedness is the source's essential constancy, not the existence of a Kan extension.* Being
defined at `K` is `CategoryTheory.Functor.IsRightDerivedValueAt` of [Stacks, Tag 05S9], the
source's notion, with the cocone carrying the value as a parameter rather than existentially
quantified, so that the value `RF(K) = c.pt` can be named in the conclusion, together with the
coprojections `c.ι.app s : F(I) ⟶ RF(K)` and the projections `d.π.app t : LG(M) ⟶ G(P)` that the
characterisation uses. Mathlib's `Functor.HasPointwiseRightDerivedFunctorAt` — the mere existence
of the colimit computing the value — is strictly weaker, and it is not enough here: what the proof
uses is that `Hom` out of the value commutes with that colimit, which holds because an essentially
constant ind-object exhibits its value as a retract of one of the terms, and fails for a colimit
that is not absolute. In the two pointwise statements neither derived functor is assumed to be
defined everywhere, so no functor `RF` or `LG` on the localized categories is available, and none
is assumed: only the two values are.

*The left derived value by duality.* Tag 05S9 records the left derived value in the pro-object
form, as a cone. The pointwise statement over arbitrary categories takes it in the equivalent
dual form `(G ⋙ Q).op.IsRightDerivedValueAt S'.op (op M) d`, whose index category
`S'.op.Under ⊤ (op M)` is the source's category of morphisms `t : P ⟶ M` in `S'`, whose diagram
is `t ↦ op (Q(G(P)))`, and whose value is `LG(M) = d.pt.unop`; the projections of the source's
pro-object are the `(d.ι.app t).unop : LG(M) ⟶ Q(G(P))`. The two other statements use the
pro-object form directly. The two index categories are exchanged by the mutually inverse
assignments `t ↦ op t` on objects and morphisms (`opUnderOfOver` and `overOfOpUnder`, inverse to
each other by definition), and a cone is carried to a cocone by taking opposites
(`opCoconeOfCone`); essential constancy is preserved because its two clauses are exchanged by the
same assignments.

*The refinement condition of the pointwise proof.* No filtered colimit is formed. The equality of
the fibres of the two representation relations is proved by refining two triples `(s, t, f)` to a
common pair of indices, which is possible because `S` admits left fractions and `S'` right
fractions, and then observing that for a fixed pair of indices `(s, t)` and morphisms
`g, g' : P ⟶ F(I)` both conditions are equivalent to the single condition
$$ p ≫ g ≫ F(w) = p ≫ g' ≫ F(w) $$
for some `w : I ⟶ I₁` under `K` with `s ≫ w ∈ S` and some `p : P₁ ⟶ P` over `M` with
`p ≫ t ∈ S'`. On the ind-object side, essential constancy is what produces such a `w` — this is
the one place where the value being a retract of a term of the diagram is used — and the calculus
of right fractions produces the `p`; on the pro-object side the roles are exchanged. The two
conditions are literally the same equation once `f ↦ f^♯` is applied, and that is where
adjointness enters. This refinement condition is not given a name: it occurs as the conclusion of
`exists_refinement_of_ind` and `exists_refinement_of_pro` and as the hypothesis of
`ind_of_refinement` and `pro_of_refinement`, and naming it would amount to naming a type of
refinement data whose only role is to be existentially quantified in those four statements.

*The derived-category situation.* The source's `D(𝒜)` and `D(ℬ)` are `DerivedCategory 𝒜` and
`DerivedCategory ℬ`, localizations of the unbounded homotopy categories at the quasi-isomorphisms
through `DerivedCategory.Qh`, and `RF`, resp. `LG`, is the partially defined derived functor of
`K(F) ⋙ Qh`, resp. `K(G) ⋙ Qh`, with respect to `HomotopyCategory.quasiIso` — the situation of
Tags 05S8 and 0FNC. The objects `K` and `M` are taken in the homotopy categories rather than in
the categories of cochain complexes: objects of `K(𝒜)` *are* complexes of `𝒜`, and a cochain
complex `K` is used as `(HomotopyCategory.quotient 𝒜 _).obj K`.

*The induced adjunctions.* An adjunction `G ⊣ F` of additive functors induces an adjunction
`G.mapHomologicalComplex c ⊣ F.mapHomologicalComplex c` whose unit and counit are the given ones
in each degree, and hence, by passing to the quotients by homotopy, an adjunction
`G.mapHomotopyCategory c ⊣ F.mapHomotopyCategory c`. Neither is in Mathlib; both are proved here
(`mapHomologicalComplexAdjunction` and `mapHomotopyCategoryAdjunction`), together with the two
facts about them that the specialization uses: the transpose of a chain map is its degreewise
transpose, and the transpose of the class of a chain map is the class of its transpose.

*Adjointness of the fractions' numerators, degreewise.* The morphism `f` of the fraction on the
`D(ℬ)` side is a homotopy class, and its transpose `g` across the induced adjunction
`K(G) ⊣ K(F)` is what the `D(𝒜)` side needs. So the two are quantified over as *chain maps*
`f : P ⟶ F(I)` and `g : G(P) ⟶ I` between the complexes underlying the indices, related by `adj`
in each degree: `f.f n = adj.homEquiv _ _ (g.f n)`. This loses nothing: every homotopy class is
represented by a chain map, and a chain map `f` has a unique degreewise transpose `g` (the
differentials commute with it by naturality of `adj`), so every morphism `ψ : M ⟶ RF(K)` of `D(ℬ)`
is covered by the characterisation — which is what makes it determine the bijection uniquely,
hence the `∃!`.

*Additivity of `F` and `G`.* Neither is an extra hypothesis in the derived-category statement:
both follow from the adjunction alone. Being a left adjoint between abelian categories, `G`
preserves the initial object and binary coproducts, hence is additive
(`CategoryTheory.Functor.preservesZeroMorphisms_of_preserves_initial_object` and
`CategoryTheory.Functor.additive_of_preservesBinaryBiproducts`), and then `F` is additive by
`CategoryTheory.Adjunction.right_adjoint_additive`. They are nevertheless taken as instance
arguments, because the induced functors `K(F)` and `K(G)` on the homotopy categories cannot be
written down without them.

*A bijection, as in the source.* The source writes an equality of `Hom`-sets, and what is
asserted here is a bijection; no additivity of the bijection is claimed, although both `Hom`s are
abelian groups.

*Functoriality.* The source also asserts that the isomorphism is functorial in both variables on
the subcategories where `RF` and `LG` are defined. That is not part of the statements here, which
assert the compatibility of the bijection with the ind- and pro-structures — for every index `s`,
every index `t` and every (adjoint pair of) morphism(s) between them — and hence its uniqueness,
which is why the pointwise conclusions are `∃!`. Naturality with respect to morphisms between
different objects `K ⟶ K'` and `M' ⟶ M` uses the morphisms `RF(κ)`, `LG(γ)` between values of
Tag 05SA (`StacksDerivedFunctor.rightDerivedMap`, `StacksDerivedFunctor.leftDerivedMap`), and is
proved in `StacksFrontier.CategoryTheory.Localization.DerivingAdjointsNaturality`: for the statement
of Tag 0FND as `CategoryTheory.Adjunction.derivedHomEquiv_naturality` (morphisms of `𝒟` and
`𝒟'`), `CategoryTheory.Adjunction.derivedHomEquiv_comp_eq_comp` and
`CategoryTheory.Adjunction.derivedHomEquiv_comp_eq_comp_left` (morphisms of the localized
categories), and for the derived-category statement of Tag 0DVC as
`CategoryTheory.Adjunction.derivedCategoryHomEquiv_comp_rightDerivedMap` and
`CategoryTheory.Adjunction.derivedCategoryHomEquiv_map_comp`; the source omits the proof of
functoriality.

*Existence of `RF` is everywhere-definedness together with the functor it produces.* For the
global statement, the source's "`RF : D(𝒜) ⥤ D(ℬ)` exists" is: `RF` is defined at every object in
the sense of Tag 05S9 (Tag 05SV), whence a functor on the localization together with the canonical
transformation `F ⋙ Q' ⟶ Q ⋙ RF` (Tag 05SW, via Proposition 05SE). Since the passage from
everywhere-definedness to that functor is a separate result, the functor and its structure map are
taken here as data — `RF` with `β : F ⋙ Q' ⟶ Q ⋙ RF`, and `LG` with `α : Q' ⋙ LG ⟶ G ⋙ Q`, the
transformations Mathlib uses for derived functors — and the hypotheses say that they compute the
derived values: for every `K` the ind-object is essentially constant with value `RF(Q(K))`, the
coprojection at `s : K ⟶ I` being `β_I` followed by the inverse of `RF(Q(s))`, which is the
equation `c.ι.app s ≫ e.hom ≫ RF.map (Q.map s.hom) = β.app s.right` written without inverses;
dually for `LG`. Essential constancy is transported along the isomorphism `e`, so the hypotheses
say exactly that these two prescribed cocone and cone are values in the sense of Tag 05S9.

*Why Mathlib's `Adjunction.derived` does not cover the global statement.* Mathlib derives an
adjunction `LG ⊣ RF` from `LG` and `RF` being derived functors in the sense of Kan extensions,
under the additional hypothesis that they are *absolute*, i.e. that `LG ⋙ RF` and `RF ⋙ LG`
remain derived functors of the composites. The source assumes no such thing: a derived value in
Deligne's sense is a retract of a term of the diagram, hence an absolute colimit, and that is what
makes the `Hom` computation of the pointwise statement work. Accordingly the hypotheses here are
the source's, and no Kan extension property is assumed; that a value in Deligne's sense is a
*pointwise* Kan extension — the value is a retract of a term of the ind-object, resp. pro-object,
so the (co)limit computing the Kan extension is achieved by that retract, the calculus of
fractions being what reduces an arbitrary index of the (co)structured-arrow category to an index
of the ind-, resp. pro-object — is proved here, and the same argument applied to the diagrams
composed with a functor supplies absoluteness.

*The two pointwise Kan extension statements are proved separately* rather than one being deduced
from the other by passing to opposite categories: the pro-object form of a left derived value
(Tag 05S9(2)) is a cone on a diagram indexed by `S'.Over ⊤ M`, and relating it to a cocone indexed
by `S'.op.Under ⊤ (op M)` costs more than the mirrored argument. An index `t : P ⟶ M` of the
pro-object is turned into an index of the limit computing the right Kan extension, that is an
object of `StructuredArrow (Q'(M)) Q'`, by inverting `Q'(t)`; this is `structuredArrowOfOver`, and
`structuredArrowHomMk` is the resulting comparison of indices. The calculus of right fractions
enters exactly once, to produce for an arbitrary index of `StructuredArrow (Q'(M)) Q'` an index of
the pro-object mapping to it. Dually for the colimit, with `costructuredArrowOfUnder` and
`costructuredArrowHomMk`.

*The derived adjunction is pinned by its unit and counit.* The two compatibilities in the
conclusion of the global statement are Mathlib's `Adjunction.derived'` conditions: the unit of the
derived adjunction restricted along `Q'` is `Q'(unit)` followed by `β`, and the counit restricted
along `Q` is `α` followed by `Q(counit)`. Together with the derived-functor property they
determine the adjunction; only their existence is asserted, since the uniqueness argument is the
universal property that the source proves separately.

## References

* [Stacks, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks, Tag 0DVC](https://stacks.math.columbia.edu/tag/0DVC)
* [Stacks, Tag 0FND](https://stacks.math.columbia.edu/tag/0FND)
-/

@[expose] public section

universe w₁ w₂ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

/-! ### Deriving adjoints between derived categories of abelian categories -/

section PointwiseDerivedCategory

open Limits Opposite

section Adjunctions

variable {ι : Type*} {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]

/-- An adjunction `G ⊣ F` of additive functors induces an adjunction between the functors on
categories of homological complexes, with unit and counit given in each degree by those of the
original adjunction. -/
public def mapHomologicalComplexAdjunction (adj : G ⊣ F) (c : ComplexShape ι) :
    G.mapHomologicalComplex c ⊣ F.mapHomologicalComplex c where
  unit :=
    { app := fun X =>
        { f := fun n => adj.unit.app (X.X n)
          comm' := fun i j _ => by simp }
      naturality := fun X Y f => by ext n; simp }
  counit :=
    { app := fun Y =>
        { f := fun n => adj.counit.app (Y.X n)
          comm' := fun i j _ => by simp }
      naturality := fun X Y f => by ext n; simp }
  left_triangle_components := by intro X; ext n; simp
  right_triangle_components := by intro Y; ext n; simp

/-- **The unit of the induced adjunction on complexes is degreewise the unit.** True by
definition; it is a declaration of its own so that a consumer never unfolds
`mapHomologicalComplexAdjunction` inside a larger computation. -/
public lemma mapHomologicalComplexAdjunction_unit_app_f (adj : G ⊣ F) (c : ComplexShape ι)
    (X : HomologicalComplex B c) (n : ι) :
    ((mapHomologicalComplexAdjunction adj c).unit.app X).f n = adj.unit.app (X.X n) := rfl

/-- An adjunction `G ⊣ F` of additive functors induces an adjunction between the functors on
homotopy categories, with unit and counit the classes of those of the induced adjunction on
complexes. -/
public noncomputable def mapHomotopyCategoryAdjunction (adj : G ⊣ F) (c : ComplexShape ι) :
    G.mapHomotopyCategory c ⊣ F.mapHomotopyCategory c where
  unit := Quotient.natTransLift _
    (Functor.whiskerRight (mapHomologicalComplexAdjunction adj c).unit
      (HomotopyCategory.quotient B c))
  counit := Quotient.natTransLift _
    (Functor.whiskerRight (mapHomologicalComplexAdjunction adj c).counit
      (HomotopyCategory.quotient A c))
  left_triangle_components := by
    rintro ⟨X⟩
    exact ((HomotopyCategory.quotient A c).map_comp _ _).symm.trans
      ((congrArg _ ((mapHomologicalComplexAdjunction adj c).left_triangle_components X)).trans
        ((HomotopyCategory.quotient A c).map_id _))
  right_triangle_components := by
    rintro ⟨Y⟩
    exact ((HomotopyCategory.quotient B c).map_comp _ _).symm.trans
      ((congrArg _ ((mapHomologicalComplexAdjunction adj c).right_triangle_components Y)).trans
        ((HomotopyCategory.quotient B c).map_id _))

end Adjunctions

end PointwiseDerivedCategory

/-! ### The derived functors of an adjoint pair are adjoint -/

section Global

open Category Limits _root_.CategoryTheory.Functor

section Preserve

variable {E : Type u₃} [Category.{v₃} E] {E' : Type u₄} [Category.{v₄} E']

/-- A functor preserves a retraction. -/
private lemma map_comp_map_eq_id {X Y : E} {i : X ⟶ Y} {p : Y ⟶ X} (h : i ≫ p = 𝟙 X)
    (H : E ⥤ E') : H.map i ≫ H.map p = 𝟙 (H.obj X) := by
  rw [← H.map_comp, h, H.map_id]

/-- A functor preserves a factorisation through two intermediate objects. -/
private lemma map_eq_map_comp_map_comp_map {X Y Z W : E} {a : X ⟶ W} {b : X ⟶ Y} {c : Y ⟶ Z}
    {g : Z ⟶ W} (h : a = b ≫ c ≫ g) (H : E ⥤ E') :
    H.map a = H.map b ≫ H.map c ≫ H.map g := by
  rw [h, H.map_comp, H.map_comp]

/-- A morphism into a retract is determined by its composite with the section. -/
private lemma eq_comp_comp_of_comp_comp_eq {X Y Z W : E} {m : X ⟶ Y} {a : Y ⟶ Z} {b : Z ⟶ W}
    {p : W ⟶ Z} {q : Z ⟶ Y} {n : X ⟶ W} (hn : m ≫ a ≫ b = n) (hbp : b ≫ p = 𝟙 Z)
    (haq : a ≫ q = 𝟙 Y) : m = n ≫ p ≫ q := by
  rw [← hn]
  simp only [assoc]
  rw [← assoc b p, hbp, id_comp, haq, comp_id]

/-- A morphism out of a retract is determined by its composite with the retraction. -/
private lemma eq_comp_comp_of_comp_comp_eq' {X Y Z W : E} {m : Y ⟶ X} {a : Z ⟶ Y} {b : W ⟶ Z}
    {p : Z ⟶ W} {q : Y ⟶ Z} {n : W ⟶ X} (hn : (b ≫ a) ≫ m = n) (hpb : p ≫ b = 𝟙 Z)
    (hqa : q ≫ a = 𝟙 Y) : m = q ≫ p ≫ n := by
  rw [← hn]
  simp only [assoc]
  rw [← assoc p b, hpb, id_comp, ← assoc q a, hqa, id_comp]

/-- Reassociation of a composite along a factorisation of one of its factors: if `a ≫ b = A`,
if `c` factors as `b ≫ z`, and if `a ≫ c = n`, then `A ≫ z = n`. -/
private lemma comp_eq_of_eq_comp {X₁ X₂ X₃ X₄ : E} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {A : X₁ ⟶ X₃}
    {z : X₃ ⟶ X₄} {c : X₂ ⟶ X₄} {n : X₁ ⟶ X₄} (hA : a ≫ b = A) (hc : c = b ≫ z)
    (hn : a ≫ c = n) : A ≫ z = n := by
  rw [← hA, ← hn, hc, assoc]

/-- Reassociation of a composite along a factorisation of one of its factors, dual form: if
`b ≫ a = A`, if `c` factors as `z ≫ y ≫ b`, and if `c ≫ a = n`, then `z ≫ y ≫ A = n`. -/
private lemma comp_eq_of_eq_comp' {X₁ X₂ X₃ X₄ X₅ : E} {b : X₃ ⟶ X₄} {a : X₄ ⟶ X₅}
    {A : X₃ ⟶ X₅} {z : X₁ ⟶ X₂} {y : X₂ ⟶ X₃} {c : X₁ ⟶ X₄} {n : X₁ ⟶ X₅} (hA : b ≫ a = A)
    (hc : c = z ≫ y ≫ b) (hn : c ≫ a = n) : z ≫ y ≫ A = n := by
  rw [← hA, ← hn, hc]
  simp only [assoc]

/-- Cancelling a retraction in the middle of a composite: if `a ≫ q = B` with `a = h ≫ p`, if
`g ≫ h` is the identity, and if `m ≫ r ≫ p = w` with `w ≫ q = n`, then
`(m ≫ r ≫ g) ≫ B = n`. -/
private lemma comp_comp_eq_of_comp_eq_id {Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : E} {m : Y₁ ⟶ Y₂} {r : Y₂ ⟶ Y₃}
    {g : Y₃ ⟶ Y₄} {h : Y₄ ⟶ Y₃} {p : Y₃ ⟶ Y₅} {a : Y₄ ⟶ Y₅} {q : Y₅ ⟶ Y₆} {B : Y₄ ⟶ Y₆}
    {w : Y₁ ⟶ Y₅} {n : Y₁ ⟶ Y₆} (hB : a ≫ q = B) (ha : a = h ≫ p) (hg : g ≫ h = 𝟙 Y₃)
    (hw : m ≫ r ≫ p = w) (hn : w ≫ q = n) : (m ≫ r ≫ g) ≫ B = n := by
  rw [← hB, ha, ← hn, ← hw]
  simp only [assoc]
  rw [← assoc g h, hg, id_comp]

/-- Cancelling a retraction in the middle of a composite, dual form: if `q ≫ a = B` with
`a = p ≫ h`, if `h ≫ g` is the identity, and if `p ≫ r ≫ m = w` with `q ≫ w = n`, then
`B ≫ g ≫ r ≫ m = n`. -/
private lemma comp_comp_eq_of_comp_eq_id' {Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : E} {q : Y₆ ⟶ Y₅} {a : Y₅ ⟶ Y₄}
    {B : Y₆ ⟶ Y₄} {p : Y₅ ⟶ Y₃} {h : Y₃ ⟶ Y₄} {g : Y₄ ⟶ Y₃} {r : Y₃ ⟶ Y₂} {m : Y₂ ⟶ Y₁}
    {w : Y₅ ⟶ Y₁} {n : Y₆ ⟶ Y₁} (hB : q ≫ a = B) (ha : a = p ≫ h) (hg : h ≫ g = 𝟙 Y₃)
    (hw : p ≫ r ≫ m = w) (hn : q ≫ w = n) : B ≫ g ≫ r ≫ m = n := by
  rw [← hB, ha, ← hn, ← hw]
  simp only [assoc]
  rw [← assoc h g, hg, id_comp]

end Preserve

section Left

variable {D' : Type u₁} [Category.{v₁} D'] {SD' : Type u₂} [Category.{v₂} SD']
  {E : Type u₃} [Category.{v₃} E]

/-- A value of the left derived functor of `Φ` at `M` in Deligne's sense (Stacks 05S9(2))
remains one after post-composing with an arbitrary functor `H`: the value is a retract of a
term of the pro-object, and a retract is preserved by every functor. -/
private lemma isLeftDerivedValueAt_mapCone {Φ : D' ⥤ E} (S' : MorphismProperty D') (M : D')
    {d : Cone (MorphismProperty.Over.forget S' ⊤ M ⋙ CategoryTheory.Over.forget M ⋙ Φ)}
    (hd : Φ.IsLeftDerivedValueAt S' M d) {E' : Type u₄} [Category.{v₄} E'] (H : E ⥤ E') :
    (Φ ⋙ H).IsLeftDerivedValueAt S' M (H.mapCone d) := by
  obtain ⟨t₀, r, hr, hb⟩ := hd
  refine ⟨t₀, H.map r, map_comp_map_eq_id hr H, fun t => ?_⟩
  obtain ⟨t', u, v, hfac⟩ := hb t
  exact ⟨t', u, v, map_eq_map_comp_map_comp_map hfac H⟩

section

variable (S' : MorphismProperty D') (Q' : D' ⥤ SD') [Q'.IsLocalization S']

/-- An index `t : P ⟶ M` of the pro-object computing a left derived value at `M`, viewed as an
index of the limit computing a right Kan extension at `Q'(M)`: the object of
`StructuredArrow (Q'(M)) Q'` given by the inverse of the isomorphism `Q'(t)`. -/
private noncomputable abbrev structuredArrowOfOver (M : D') (t : S'.Over ⊤ M) :
    StructuredArrow (Q'.obj M) Q' :=
  StructuredArrow.mk (Localization.isoOfHom Q' S' t.hom t.prop).inv

/-- Comparison of indices: a morphism `f` of `𝒟'` out of the source of the index `t` whose image
in the localization is `Q'(t)` followed by the structure map of `j` induces a morphism of
structured arrows from the index `t` to `j`. -/
private noncomputable def structuredArrowHomMk (M : D') {t : S'.Over ⊤ M}
    {j : StructuredArrow (Q'.obj M) Q'} (f : t.left ⟶ j.right)
    (hf : Q'.map f = Q'.map t.hom ≫ j.hom) :
    structuredArrowOfOver S' Q' M t ⟶ j :=
  StructuredArrow.homMk f
    (((Localization.isoOfHom Q' S' t.hom t.prop).inv_comp_eq (f := Q'.map f) (g := j.hom)).mpr hf)

/-- The projections of a cone on the diagram of a right Kan extension at `Q'(M)` are compatible
with the comparison of indices. -/
private lemma cone_π_app_comp (Φ : D' ⥤ E) (M : D')
    (s : Cone (StructuredArrow.proj (Q'.obj M) Q' ⋙ Φ)) {t : S'.Over ⊤ M}
    {j : StructuredArrow (Q'.obj M) Q'} (f : t.left ⟶ j.right)
    (hf : Q'.map f = Q'.map t.hom ≫ j.hom) :
    s.π.app (structuredArrowOfOver S' Q' M t) ≫ Φ.map f = s.π.app j :=
  s.w (structuredArrowHomMk S' Q' M f hf)

variable [S'.HasRightCalculusOfFractions] {Φ : D' ⥤ E} {LΦ : SD' ⥤ E}

/-- A value of the left derived functor of `Φ` at `M` in Deligne's sense (Stacks 05S9(2)),
identified with `LΦ(Q'(M))` compatibly with the projections of the pro-object, exhibits `LΦ`
as a pointwise right Kan extension of `Φ` along `Q'` at `Q'(M)`. -/
private noncomputable def isPointwiseRightKanExtensionAt_of_isLeftDerivedValueAt
    (α : Q' ⋙ LΦ ⟶ Φ) (M : D')
    (d : Cone (MorphismProperty.Over.forget S' ⊤ M ⋙ CategoryTheory.Over.forget M ⋙ Φ))
    (t₀ : S'.Over ⊤ M) (r : Φ.obj t₀.left ⟶ d.pt) (hr : d.π.app t₀ ≫ r = 𝟙 d.pt)
    (hb : ∀ t : S'.Over ⊤ M, ∃ (t' : S'.Over ⊤ M) (u : t' ⟶ t) (v : t' ⟶ t₀),
      Φ.map u.left = Φ.map v.left ≫ r ≫ d.π.app t)
    (e : LΦ.obj (Q'.obj M) ≅ d.pt)
    (he : ∀ t : S'.Over ⊤ M, LΦ.map (Q'.map t.hom) ≫ e.hom ≫ d.π.app t = α.app t.left) :
    (RightExtension.mk LΦ α).IsPointwiseRightKanExtensionAt (Q'.obj M) := by
  -- the projections of the pro-object are the projections of the limit cone
  have hπ : ∀ t : S'.Over ⊤ M,
      ((RightExtension.mk LΦ α).coneAt (Q'.obj M)).π.app (structuredArrowOfOver S' Q' M t) =
        e.hom ≫ d.π.app t := fun t =>
    ((LΦ.mapIso (Localization.isoOfHom Q' S' t.hom t.prop)).inv_comp_eq
      (f := α.app t.left) (g := e.hom ≫ d.π.app t)).mpr (he t).symm
  -- a transition morphism of the pro-object is a comparison of indices
  have hmap : ∀ {t t' : S'.Over ⊤ M} (u : t ⟶ t'),
      Q'.map u.left = Q'.map t.hom ≫ (structuredArrowOfOver S' Q' M t').hom := fun {t t'} u =>
    ((Localization.isoOfHom Q' S' t'.hom t'.prop).eq_comp_inv
      (f := Q'.map t.hom) (g := Q'.map u.left)).mpr (by
        rw [Localization.isoOfHom_hom, ← Q'.map_comp, MorphismProperty.Over.w u])
  refine
    { lift := fun s => s.π.app (structuredArrowOfOver S' Q' M t₀) ≫ r ≫ e.inv
      fac := ?_
      uniq := ?_ }
  · intro s j
    -- the retraction computes every projection of `s`
    have hkey : ∀ t : S'.Over ⊤ M,
        s.π.app (structuredArrowOfOver S' Q' M t₀) ≫ r ≫ d.π.app t =
          s.π.app (structuredArrowOfOver S' Q' M t) := by
      intro t
      obtain ⟨t', u, v, hfac⟩ := hb t
      exact comp_eq_of_eq_comp
        (cone_π_app_comp S' Q' Φ M s (t := t') (j := structuredArrowOfOver S' Q' M t₀)
          v.left (hmap v)) hfac
        (cone_π_app_comp S' Q' Φ M s (t := t') (j := structuredArrowOfOver S' Q' M t)
          u.left (hmap u))
    -- an arbitrary index is refined by an index of the pro-object, by right fractions
    obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q' S' j.hom
    have hf : Q'.map φ.f =
        Q'.map (MorphismProperty.Over.mk ⊤ φ.s φ.hs).hom ≫ j.hom := by
      rw [hφ]
      exact (MorphismProperty.RightFraction.map_s_comp_map φ Q'
        (Localization.inverts Q' S')).symm
    exact comp_comp_eq_of_comp_eq_id
      (cone_π_app_comp S' Q' Φ M ((RightExtension.mk LΦ α).coneAt (Q'.obj M))
        (t := MorphismProperty.Over.mk ⊤ φ.s φ.hs) (j := j) φ.f hf)
      (hπ (MorphismProperty.Over.mk ⊤ φ.s φ.hs)) e.inv_hom_id
      (hkey (MorphismProperty.Over.mk ⊤ φ.s φ.hs))
      (cone_π_app_comp S' Q' Φ M s (t := MorphismProperty.Over.mk ⊤ φ.s φ.hs) (j := j) φ.f hf)
  · intro s m hm
    have h₀ := hm (structuredArrowOfOver S' Q' M t₀)
    rw [hπ t₀] at h₀
    exact eq_comp_comp_of_comp_comp_eq h₀ hr e.hom_inv_id

/-- **A left derived functor in Deligne's sense is one in Mathlib's sense.** If for every object
`M` the pro-object `(t : P ⟶ M) ↦ Φ(P)`, `t ∈ S'`, is essentially constant with value
`LΦ(Q'(M))` and projections induced by `α` (Stacks 05S9(2)), then `α` makes `LΦ` a left derived
functor of `Φ`, i.e. a right Kan extension along the localization functor `Q'`. -/
private lemma isLeftDerivedFunctor_of_forall_isLeftDerivedValueAt (α : Q' ⋙ LΦ ⟶ Φ)
    (h : ∀ M : D', ∃ (d : Cone (MorphismProperty.Over.forget S' ⊤ M ⋙
          CategoryTheory.Over.forget M ⋙ Φ))
        (_ : Φ.IsLeftDerivedValueAt S' M d) (e : LΦ.obj (Q'.obj M) ≅ d.pt),
        ∀ t : S'.Over ⊤ M, LΦ.map (Q'.map t.hom) ≫ e.hom ≫ d.π.app t = α.app t.left) :
    LΦ.IsLeftDerivedFunctor α S' := by
  have := Localization.essSurj Q' S'
  have hp : ∀ Y : SD', Nonempty ((RightExtension.mk LΦ α).IsPointwiseRightKanExtensionAt Y) := by
    intro Y
    obtain ⟨d, hd, e, he⟩ := h (Q'.objPreimage Y)
    obtain ⟨t₀, r, hr, hb⟩ := hd
    exact ⟨(RightExtension.mk LΦ α).isPointwiseRightKanExtensionAtEquivOfIso'
      (Q'.objObjPreimageIso Y)
      (isPointwiseRightKanExtensionAt_of_isLeftDerivedValueAt S' Q' α _ d t₀ r hr hb e he)⟩
  exact ⟨Functor.RightExtension.IsPointwiseRightKanExtension.isRightKanExtension
    (fun Y => (hp Y).some)⟩

end

end Left

section Right

variable {D : Type u₁} [Category.{v₁} D] {SD : Type u₂} [Category.{v₂} SD]
  {E : Type u₃} [Category.{v₃} E]

/-- A value of the right derived functor of `Φ` at `K` in Deligne's sense (Stacks 05S9(1))
remains one after post-composing with an arbitrary functor `H`: the value is a retract of a
term of the ind-object, and a retract is preserved by every functor. -/
private lemma isRightDerivedValueAt_mapCocone {Φ : D ⥤ E} (S : MorphismProperty D) (K : D)
    {c : Cocone (MorphismProperty.Under.forget S ⊤ K ⋙ CategoryTheory.Under.forget K ⋙ Φ)}
    (hc : Φ.IsRightDerivedValueAt S K c) {E' : Type u₄} [Category.{v₄} E'] (H : E ⥤ E') :
    (Φ ⋙ H).IsRightDerivedValueAt S K (H.mapCocone c) := by
  obtain ⟨s₀, r, hr, hb⟩ := hc
  refine ⟨s₀, H.map r, map_comp_map_eq_id hr H, fun s => ?_⟩
  obtain ⟨s', u, v, hfac⟩ := hb s
  exact ⟨s', u, v, map_eq_map_comp_map_comp_map hfac H⟩

section

variable (S : MorphismProperty D) (Q : D ⥤ SD) [Q.IsLocalization S]

/-- An index `s : K ⟶ I` of the ind-object computing a right derived value at `K`, viewed as an
index of the colimit computing a left Kan extension at `Q(K)`: the object of
`CostructuredArrow Q (Q(K))` given by the inverse of the isomorphism `Q(s)`. -/
private noncomputable abbrev costructuredArrowOfUnder (K : D) (s : S.Under ⊤ K) :
    CostructuredArrow Q (Q.obj K) :=
  CostructuredArrow.mk (Localization.isoOfHom Q S s.hom s.prop).inv

/-- Comparison of indices: a morphism `f` of `𝒟` into the target of the index `s` whose image in
the localization is the structure map of `j` followed by `Q(s)` induces a morphism of
costructured arrows from `j` to the index `s`. -/
private noncomputable def costructuredArrowHomMk (K : D) {s : S.Under ⊤ K}
    {j : CostructuredArrow Q (Q.obj K)} (f : j.left ⟶ s.right)
    (hf : Q.map f = j.hom ≫ Q.map s.hom) :
    j ⟶ costructuredArrowOfUnder S Q K s :=
  CostructuredArrow.homMk f
    (((Localization.isoOfHom Q S s.hom s.prop).comp_inv_eq (f := Q.map f) (g := j.hom)).mpr hf)

/-- The coprojections of a cocone on the diagram of a left Kan extension at `Q(K)` are compatible
with the comparison of indices. -/
private lemma cocone_ι_app_comp (Φ : D ⥤ E) (K : D)
    (σ : Cocone (CostructuredArrow.proj Q (Q.obj K) ⋙ Φ)) {s : S.Under ⊤ K}
    {j : CostructuredArrow Q (Q.obj K)} (f : j.left ⟶ s.right)
    (hf : Q.map f = j.hom ≫ Q.map s.hom) :
    Φ.map f ≫ σ.ι.app (costructuredArrowOfUnder S Q K s) = σ.ι.app j :=
  σ.w (costructuredArrowHomMk S Q K f hf)

variable [S.HasLeftCalculusOfFractions] {Φ : D ⥤ E} {RΦ : SD ⥤ E}

/-- A value of the right derived functor of `Φ` at `K` in Deligne's sense (Stacks 05S9(1)),
identified with `RΦ(Q(K))` compatibly with the coprojections of the ind-object, exhibits `RΦ`
as a pointwise left Kan extension of `Φ` along `Q` at `Q(K)`. -/
private noncomputable def isPointwiseLeftKanExtensionAt_of_isRightDerivedValueAt
    (β : Φ ⟶ Q ⋙ RΦ) (K : D)
    (c : Cocone (MorphismProperty.Under.forget S ⊤ K ⋙ CategoryTheory.Under.forget K ⋙ Φ))
    (s₀ : S.Under ⊤ K) (r : c.pt ⟶ Φ.obj s₀.right) (hr : r ≫ c.ι.app s₀ = 𝟙 c.pt)
    (hb : ∀ s : S.Under ⊤ K, ∃ (s' : S.Under ⊤ K) (u : s ⟶ s') (v : s₀ ⟶ s'),
      Φ.map u.right = c.ι.app s ≫ r ≫ Φ.map v.right)
    (e : c.pt ≅ RΦ.obj (Q.obj K))
    (he : ∀ s : S.Under ⊤ K, c.ι.app s ≫ e.hom ≫ RΦ.map (Q.map s.hom) = β.app s.right) :
    (LeftExtension.mk RΦ β).IsPointwiseLeftKanExtensionAt (Q.obj K) := by
  have hι : ∀ s : S.Under ⊤ K,
      ((LeftExtension.mk RΦ β).coconeAt (Q.obj K)).ι.app (costructuredArrowOfUnder S Q K s) =
        c.ι.app s ≫ e.hom := fun s =>
    ((RΦ.mapIso (Localization.isoOfHom Q S s.hom s.prop)).comp_inv_eq
      (f := β.app s.right) (g := c.ι.app s ≫ e.hom)).mpr ((he s).symm.trans (assoc _ _ _).symm)
  have hmap : ∀ {s s' : S.Under ⊤ K} (u : s ⟶ s'),
      Q.map u.right = (costructuredArrowOfUnder S Q K s).hom ≫ Q.map s'.hom := fun {s s'} u =>
    ((Localization.isoOfHom Q S s.hom s.prop).eq_inv_comp
      (f := Q.map s'.hom) (g := Q.map u.right)).mpr (by
        rw [Localization.isoOfHom_hom, ← Q.map_comp, MorphismProperty.Under.w u])
  refine
    { desc := fun σ => e.inv ≫ r ≫ σ.ι.app (costructuredArrowOfUnder S Q K s₀)
      fac := ?_
      uniq := ?_ }
  · intro σ j
    have hkey : ∀ s : S.Under ⊤ K,
        c.ι.app s ≫ r ≫ σ.ι.app (costructuredArrowOfUnder S Q K s₀) =
          σ.ι.app (costructuredArrowOfUnder S Q K s) := by
      intro s
      obtain ⟨s', u, v, hfac⟩ := hb s
      exact comp_eq_of_eq_comp'
        (cocone_ι_app_comp S Q Φ K σ (s := s') (j := costructuredArrowOfUnder S Q K s₀)
          v.right (hmap v)) hfac
        (cocone_ι_app_comp S Q Φ K σ (s := s') (j := costructuredArrowOfUnder S Q K s)
          u.right (hmap u))
    obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction Q S j.hom
    have hf : Q.map φ.f =
        j.hom ≫ Q.map (MorphismProperty.Under.mk ⊤ φ.s φ.hs).hom := by
      rw [hφ]
      exact (MorphismProperty.LeftFraction.map_comp_map_s φ Q
        (Localization.inverts Q S)).symm
    exact comp_comp_eq_of_comp_eq_id'
      (cocone_ι_app_comp S Q Φ K ((LeftExtension.mk RΦ β).coconeAt (Q.obj K))
        (s := MorphismProperty.Under.mk ⊤ φ.s φ.hs) (j := j) φ.f hf)
      (hι (MorphismProperty.Under.mk ⊤ φ.s φ.hs)) e.hom_inv_id
      (hkey (MorphismProperty.Under.mk ⊤ φ.s φ.hs))
      (cocone_ι_app_comp S Q Φ K σ (s := MorphismProperty.Under.mk ⊤ φ.s φ.hs) (j := j) φ.f hf)
  · intro σ m hm
    have h₀ := hm (costructuredArrowOfUnder S Q K s₀)
    rw [hι s₀] at h₀
    exact eq_comp_comp_of_comp_comp_eq' h₀ hr e.inv_hom_id

/-- **A right derived functor in Deligne's sense is one in Mathlib's sense.** If for every object
`K` the ind-object `(s : K ⟶ I) ↦ Φ(I)`, `s ∈ S`, is essentially constant with value `RΦ(Q(K))`
and coprojections induced by `β` (Stacks 05S9(1)), then `β` makes `RΦ` a right derived functor
of `Φ`, i.e. a left Kan extension along the localization functor `Q`. -/
private lemma isRightDerivedFunctor_of_forall_isRightDerivedValueAt (β : Φ ⟶ Q ⋙ RΦ)
    (h : ∀ K : D, ∃ (c : Cocone (MorphismProperty.Under.forget S ⊤ K ⋙
          CategoryTheory.Under.forget K ⋙ Φ))
        (_ : Φ.IsRightDerivedValueAt S K c) (e : c.pt ≅ RΦ.obj (Q.obj K)),
        ∀ s : S.Under ⊤ K, c.ι.app s ≫ e.hom ≫ RΦ.map (Q.map s.hom) = β.app s.right) :
    RΦ.IsRightDerivedFunctor β S := by
  have := Localization.essSurj Q S
  have hp : ∀ Y : SD, Nonempty ((LeftExtension.mk RΦ β).IsPointwiseLeftKanExtensionAt Y) := by
    intro Y
    obtain ⟨c, hc, e, he⟩ := h (Q.objPreimage Y)
    obtain ⟨s₀, r, hr, hb⟩ := hc
    exact ⟨(LeftExtension.mk RΦ β).isPointwiseLeftKanExtensionAtEquivOfIso'
      (Q.objObjPreimageIso Y)
      (isPointwiseLeftKanExtensionAt_of_isRightDerivedValueAt S Q β _ c s₀ r hr hb e he)⟩
  exact ⟨Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
    (fun Y => (hp Y).some)⟩

end

end Right

/-- **Stacks 09T5**: the derived functors of an adjoint pair are adjoint. Let `F : 𝒟 ⥤ 𝒟'` be
right adjoint to `G : 𝒟' ⥤ 𝒟`, let `S`, `S'` be classes of morphisms of `𝒟`, `𝒟'` admitting
left, resp. right fractions, and let `Q : 𝒟 ⥤ S⁻¹𝒟`, `Q' : 𝒟' ⥤ (S')⁻¹𝒟'` be localization
functors. Let `RF : S⁻¹𝒟 ⥤ (S')⁻¹𝒟'` with `β : F ⋙ Q' ⟶ Q ⋙ RF` be the right derived functor
of `Q' ∘ F`, in the sense that for every object `K` of `𝒟` the ind-object
`(s : K ⟶ I) ↦ Q'(F(I))` is essentially constant with value `RF(Q(K))` and coprojections
induced by `β` (Stacks 05S9), and let `LG : (S')⁻¹𝒟' ⥤ S⁻¹𝒟` with `α : Q' ⋙ LG ⟶ G ⋙ Q` be
the left derived functor of `Q ∘ G`, in the dual sense. Then `LG` is left adjoint to `RF`, by an
adjunction whose unit and counit are compatible with `α`, `β` and the adjunction between `F`
and `G`. -/
@[stacks 09T5]
theorem exists_derived_of_isRightDerivedValueAt_of_isLeftDerivedValueAt
    {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']
    {SD : Type u₃} [Category.{v₃} SD] {SD' : Type u₄} [Category.{v₄} SD']
    {F : D ⥤ D'} {G : D' ⥤ D} (adj : G ⊣ F)
    (S : MorphismProperty D) (S' : MorphismProperty D')
    [S.HasLeftCalculusOfFractions] [S'.HasRightCalculusOfFractions]
    (Q : D ⥤ SD) [Q.IsLocalization S] (Q' : D' ⥤ SD') [Q'.IsLocalization S']
    (RF : SD ⥤ SD') (β : F ⋙ Q' ⟶ Q ⋙ RF)
    (LG : SD' ⥤ SD) (α : Q' ⋙ LG ⟶ G ⋙ Q)
    (hRF : ∀ K : D, ∃ (c : Cocone (MorphismProperty.Under.forget S ⊤ K ⋙
          Under.forget K ⋙ F ⋙ Q'))
        (_ : (F ⋙ Q').IsRightDerivedValueAt S K c) (e : c.pt ≅ RF.obj (Q.obj K)),
        ∀ s : S.Under ⊤ K, c.ι.app s ≫ e.hom ≫ RF.map (Q.map s.hom) = β.app s.right)
    (hLG : ∀ M : D', ∃ (d : Cone (MorphismProperty.Over.forget S' ⊤ M ⋙
          Over.forget M ⋙ G ⋙ Q))
        (_ : (G ⋙ Q).IsLeftDerivedValueAt S' M d) (e : LG.obj (Q'.obj M) ≅ d.pt),
        ∀ t : S'.Over ⊤ M, LG.map (Q'.map t.hom) ≫ e.hom ≫ d.π.app t = α.app t.left) :
    ∃ adj' : LG ⊣ RF,
      (∀ M : D', adj'.unit.app (Q'.obj M) ≫ RF.map (α.app M) =
          Q'.map (adj.unit.app M) ≫ β.app (G.obj M)) ∧
        (∀ K : D, LG.map (β.app K) ≫ adj'.counit.app (Q.obj K) =
          α.app (F.obj K) ≫ Q.map (adj.counit.app K)) := by
  have h₁ : LG.IsLeftDerivedFunctor α S' :=
    isLeftDerivedFunctor_of_forall_isLeftDerivedValueAt S' Q' α hLG
  have h₂ : RF.IsRightDerivedFunctor β S :=
    isRightDerivedFunctor_of_forall_isRightDerivedValueAt S Q β hRF
  have h₃ : (LG ⋙ RF).IsLeftDerivedFunctor
      ((Functor.associator Q' LG RF).inv ≫ whiskerRight α RF) S' := by
    refine isLeftDerivedFunctor_of_forall_isLeftDerivedValueAt S' Q' _ fun M => ?_
    obtain ⟨d, hd, e, he⟩ := hLG M
    refine ⟨RF.mapCone d, isLeftDerivedValueAt_mapCone S' M hd RF, RF.mapIso e, fun t => ?_⟩
    have h : RF.map (LG.map (Q'.map t.hom)) ≫ RF.map e.hom ≫ RF.map (d.π.app t) =
        RF.map (α.app t.left) := (map_eq_map_comp_map_comp_map (he t).symm RF).symm
    simp only [Functor.comp_map, Functor.mapIso_hom, Functor.mapCone_π_app, NatTrans.comp_app,
      whiskerRight_app, Functor.associator_inv_app, id_comp]
    exact h
  have h₄ : (RF ⋙ LG).IsRightDerivedFunctor
      (whiskerRight β LG ≫ (Functor.associator Q RF LG).hom) S := by
    refine isRightDerivedFunctor_of_forall_isRightDerivedValueAt S Q _ fun K => ?_
    obtain ⟨c, hc, e, he⟩ := hRF K
    refine ⟨LG.mapCocone c, isRightDerivedValueAt_mapCocone S K hc LG, LG.mapIso e, fun s => ?_⟩
    have h : LG.map (c.ι.app s) ≫ LG.map e.hom ≫ LG.map (RF.map (Q.map s.hom)) =
        LG.map (β.app s.right) := (map_eq_map_comp_map_comp_map (he s).symm LG).symm
    simp only [Functor.comp_map, Functor.mapIso_hom, Functor.mapCocone_ι_app, NatTrans.comp_app,
      whiskerRight_app, Functor.associator_hom_app, comp_id]
    exact h
  refine ⟨adj.derived S' S α β, fun M => ?_, fun K => ?_⟩
  · exact adj.derivedη_fac_app S' α β M
  · exact adj.derivedε_fac_app S α β K

end Global

end CategoryTheory.Adjunction

end
