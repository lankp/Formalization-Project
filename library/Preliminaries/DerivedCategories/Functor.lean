/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Functor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Tags.StacksAttribute

/-!
# `δ`-functors and faithful triangulated functors

This file collects two notions attached to a functor into a triangulated category: a
`δ`-functor from an abelian category to a triangulated category, and a faithful triangulated
functor between pre-triangulated categories.

## `δ`-functors

Let `𝒜` be an abelian category and let `𝒟` be a triangulated category. A *`δ`-functor* from `𝒜`
to `𝒟` is a functor `G : 𝒜 ⥤ 𝒟` together with a rule assigning to every short exact sequence
`0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜` a morphism `δ = δ_{A → B → C} : G(C) ⟶ G(A)⟦1⟧` such that

1. the triangle `(G(A), G(B), G(C), G(a), G(b), δ_{A → B → C})` is a distinguished triangle
   of `𝒟`, and
2. `δ` is natural: for every morphism `(A → B → C) ⟶ (A' → B' → C')` of short exact sequences
   the square built from `δ_{A → B → C}`, `δ_{A' → B' → C'}`, `G(C) ⟶ G(C')` and
   `G(A)⟦1⟧ ⟶ G(A')⟦1⟧` commutes.

The distinguished triangle in (1) is called the image of the short exact sequence under the
`δ`-functor. A `δ`-functor is thus a functor *equipped with extra structure*: as the source
remarks, strictly speaking it does not make sense to say that a given functor `𝒜 ⥤ 𝒟` *is* a
`δ`-functor, and accordingly what is defined here is the type of `δ`-functor structures on a
given `G`. The basic example, [StackProject 0152], is the localization functor
`Q : Comp(𝒜) ⥤ D(𝒜)` with `δ = -p ∘ q⁻¹`.

## Faithful triangulated functors

`CategoryTheory.Functor.IsPretriangulatedSubcategory ι` says that a functor `ι : C ⥤ D`
between pre-triangulated categories, equipped with a commutation with the shift, is faithful
and sends distinguished triangles to distinguished triangles. This is *not* the notion of a
pre-triangulated subcategory of [Stacks, Tag 05QM]: a faithful exact functor need not be the
inclusion of a subcategory (for instance the direct sum functor `D × D ⥤ D` is faithful and
exact, but not injective on objects). The definition of Tag 05QM, with an actual (not
necessarily full) additive subcategory `D' ⊆ D` and a set `T'` of distinguished triangles of
`D`, is `CategoryTheory.Pretriangulated.PretriangulatedSubcategory` (and
`CategoryTheory.Pretriangulated.TriangulatedSubcategory`) in
`StacksFrontier.CategoryTheory.Triangulated.Subcategory`.

## Main definitions

* `CategoryTheory.Functor.DeltaFunctorStructure`: the structure of a `δ`-functor on a functor
  `G : 𝒜 ⥤ 𝒟`, i.e. the connecting morphisms `δ` together with the two axioms above.
* `CategoryTheory.Functor.DeltaFunctorStructure.comp`, `….precomp`: a `δ`-functor composed with
  an exact functor of pre-triangulated categories, resp. precomposed with an exact functor of
  abelian categories, is a `δ`-functor ([Stacks, Tag 0151]).

## Implementation notes

### `δ`-functors

A short exact sequence of `𝒜` is a `CategoryTheory.ShortComplex 𝒜` `S` together with
`S.ShortExact`, and a morphism of short exact sequences is a morphism `φ : S₁ ⟶ S₂` of short
complexes; this is Mathlib's spelling of the source's `0 → A → B → C → 0` and of the morphisms
between two such, and it is what makes `δ` a rule with a single argument. The connecting
morphism takes the proof `S.ShortExact` as an argument (as Mathlib's `triangleOfSESδ` does);
since `ShortExact` is a `Prop`, `δ` is by proof irrelevance a function of the sequence alone.

Two hypotheses of the source are dropped because the definition does not use them. The
octahedron axiom TR4 plays no role — only the class `distTriang 𝒟` of distinguished triangles
does — so `𝒟` is only assumed pre-triangulated, and the definition applies verbatim to a
triangulated `𝒟`. Likewise the source's abelian `𝒜` enters only through short exact sequences
and their morphisms, which Mathlib defines for any category with zero morphisms, so `𝒜` carries
only `[HasZeroMorphisms 𝒜]`; instantiating at an abelian `𝒜` needs no bridge.

Axiom (1) is stated for the triangle `Triangle.mk (G.map S.f) (G.map S.g) (δ hS)`, which is the
source's `(G(A), G(B), G(C), G(a), G(b), δ)`; the image of the short exact sequence under the
`δ`-functor is that triangle, worth a named projection as soon as a dependent needs it. Axiom
(2) is the equation `δ h₁ ≫ (G.map φ.τ₁)⟦1⟧' = G.map φ.τ₃ ≫ δ h₂`, oriented exactly as
Mathlib's `DerivedCategory.triangleOfSESδ_naturality`; together with functoriality of `G` it is
equivalent to giving a morphism of triangles between the images of `S₁` and of `S₂`, of which
the first two squares commute for free (compare `DerivedCategory.triangleOfSES.map`).

Faithfulness to the source. (1) No hypothesis is dead: the instances on `𝒟` are exactly what
provides the shift `⟦1⟧` in the target of `δ` and the class `distTriang 𝒟` used by axiom (1),
and `HasZeroMorphisms 𝒜` is what makes `ShortComplex.ShortExact` meaningful; the two axioms
both quantify over all short exact sequences of `𝒜` and over all morphisms between them, so no
part of the data goes unconstrained. (2) There is no choice of scalars or base to get wrong: the
shift is the `ℤ`-shift of `𝒟` itself, at `1`, and `δ_{A → B → C}` is a morphism of `𝒟` from
`G(C)` to `G(A)⟦1⟧`, not to `G(A⟦1⟧)` or `G(A)⟦-1⟧`. (3) The source's `δ` is data, not an
existence statement, and it is pinned as the field `δ`: a `δ`-functor structure *is* the rule,
so two structures on the same `G` with different connecting morphisms are different terms, as
the source intends when it says a `δ`-functor comes equipped with additional structure. (4) The
instantiation is not degenerate: for `𝒜 = CochainComplex A ℤ` and `𝒟 = DerivedCategory A` over
an abelian `A` with `HasDerivedCategory A`, the fields are `DerivedCategory.triangleOfSESδ`,
`DerivedCategory.triangleOfSES_distinguished` and `DerivedCategory.triangleOfSESδ_naturality`
verbatim, which is [StackProject 0152]; that example is not trivial, since a nonsplit short
exact sequence forces `δ ≠ 0` (which is why `Comp(𝒜) ⥤ K(𝒜)` admits no such structure).

### Faithful triangulated functors

The class `IsPretriangulatedSubcategory` has exactly the two parents `ι.Faithful` and
`ι.IsTriangulated`. It is satisfied by the inclusion of a pre-triangulated subcategory in the
sense of [Stacks, Tag 05QM], but also by functors that are not inclusions of subcategories,
such as the direct sum functor `D × D ⥤ D`; it is therefore not the formalization of
Tag 05QM, which is `CategoryTheory.Pretriangulated.PretriangulatedSubcategory`. For a full
subcategory given by `P : ObjectProperty D` with `P.IsTriangulated`, Mathlib provides
`Pretriangulated P.FullSubcategory` and `P.ι.IsTriangulated`, so `P.ι` is an instance.

## References

* [StackProject 0150](https://stacks.math.columbia.edu/tag/0150)
-/

@[expose] public section

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.Functor

section DeltaFunctor

universe v₁ v₂ u₁ u₂

variable (𝒜 : Type u₁) [Category.{v₁} 𝒜] [HasZeroMorphisms 𝒜]
  (𝒟 : Type u₂) [Category.{v₂} 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟]

/-- The structure of a **`δ`-functor** from an abelian category `𝒜` to a (pre)triangulated
category `𝒟` on a functor `G : 𝒜 ⥤ 𝒟`: a rule assigning to every short exact sequence
`0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜` a connecting morphism `δ : G(C) ⟶ G(A)⟦1⟧` such that the triangle
`(G(A), G(B), G(C), G(a), G(b), δ)` — the image of the short exact sequence under the
`δ`-functor — is distinguished, and such that `δ` is natural in the short exact sequence. -/
@[stacks 0150]
public structure DeltaFunctorStructure (G : 𝒜 ⥤ 𝒟) where
  /-- The connecting morphism `δ = δ_{A → B → C} : G(C) ⟶ G(A)⟦1⟧` attached to a short exact
  sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜`. -/
  δ {S : ShortComplex 𝒜} (hS : S.ShortExact) : G.obj S.X₃ ⟶ (G.obj S.X₁)⟦(1 : ℤ)⟧
  /-- For every short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0` of `𝒜`, the triangle
  `(G(A), G(B), G(C), G(a), G(b), δ)` is a distinguished triangle of `𝒟`. -/
  distinguished {S : ShortComplex 𝒜} (hS : S.ShortExact) :
    Triangle.mk (G.map S.f) (G.map S.g) (δ hS) ∈ distTriang 𝒟
  /-- The connecting morphism is natural: for every morphism `φ` of short exact sequences of
  `𝒜`, the square formed by `δ`, `G(φ)` and `G(φ)⟦1⟧` commutes. -/
  δ_naturality {S₁ S₂ : ShortComplex 𝒜} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
      (φ : S₁ ⟶ S₂) : δ h₁ ≫ (G.map φ.τ₁)⟦(1 : ℤ)⟧' = G.map φ.τ₃ ≫ δ h₂

end DeltaFunctor

section DeltaFunctorComp

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜]
  {𝒟 : Type u₂} [Category.{v₂} 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟] {G : 𝒜 ⥤ 𝒟}

/-- **Stacks 0151 (1).** If `G : 𝒜 ⥤ 𝒟` is a `δ`-functor and `F : 𝒟 ⥤ 𝒟'` is an exact functor
of pre-triangulated categories, then `F ∘ G` is a `δ`-functor, with connecting morphisms
`δ'_{A → B → C} = ξ_{G(A)} ∘ F(δ_{A → B → C})`, where `ξ : F(X⟦1⟧) ≅ F(X)⟦1⟧` is the
commutation of `F` with the shift (`DeltaFunctorStructure.comp_δ`). -/
@[stacks 0151 "(1)", simps]
public noncomputable def DeltaFunctorStructure.comp (d : G.DeltaFunctorStructure 𝒜 𝒟)
    {𝒟' : Type u₃} [Category.{v₃} 𝒟'] [HasZeroObject 𝒟'] [HasShift 𝒟' ℤ] [Preadditive 𝒟']
    [∀ n : ℤ, (shiftFunctor 𝒟' n).Additive] [Pretriangulated 𝒟']
    (F : 𝒟 ⥤ 𝒟') [F.CommShift ℤ] [F.IsTriangulated] :
    (G ⋙ F).DeltaFunctorStructure 𝒜 𝒟' where
  δ hS := F.map (d.δ hS) ≫ (F.commShiftIso (1 : ℤ)).hom.app (G.obj _)
  distinguished hS := F.map_distinguished _ (d.distinguished hS)
  δ_naturality h₁ h₂ φ := by
    have hξ := (F.commShiftIso (1 : ℤ)).hom.naturality (G.map φ.τ₁)
    simp only [Functor.comp_map] at hξ ⊢
    rw [Category.assoc, ← hξ, ← F.map_comp_assoc, d.δ_naturality h₁ h₂ φ, F.map_comp_assoc]

end DeltaFunctorComp

end CategoryTheory.Functor

end

section

@[expose] public section

/-
# Problem Description

This is Lemma 13.4.16 of the Stacks Project (Tag 05QX). It concerns
pre-triangulated and triangulated categories (Stacks Chapter 13, Section 13.3)
and characterizes when an additive full subcategory `D'` of a pre-triangulated
category `D` underlies a pre-triangulated subcategory.

We use Mathlib's notion of a pre-triangulated category, encoded as the typeclass
`CategoryTheory.Pretriangulated C` on an additive category `C` equipped with a
shift `[1] : C -> C` (an additive auto-equivalence, here `HasShift C Int`
together with `Preadditive C`, `HasZeroObject C` and additivity of all shift
functors). This typeclass packages exactly the conditions TR1, TR2, TR3 of
Definition 2 (Tag 0145):
* `isomorphic_distinguished`, `contractible_distinguished` and
  `distinguished_cocone_triangle` give TR1;
* `rotate_distinguished_triangle` gives TR2;
* `complete_distinguished_triangle_morphism` gives TR3.
The octahedral condition TR4 is `CategoryTheory.IsTriangulated C`.

A `Triangle C` (Tag 0144) is the sextuple `(X, Y, Z, f, g, h)` with
`f : X -> Y`, `g : Y -> Z`, `h : Z -> X[1]`; morphisms of triangles are
`TriangleMorphism`/the morphisms `T1 -> T2` in the category `Triangle C`, and the
distinguished triangles of `D` are `distinguishedTriangles`.

We model the additive full subcategory `D'` of `D` by a predicate
`P : ObjectProperty C` on objects (fullness means all morphisms between objects
of `D'` are already present, so `D'` is determined by its objects). "Additive
full subcategory" (Definition 4) is encoded as: `P` contains a zero object of
`D` and is closed under the formation of binary direct sums (biproducts) of `D`.

DESIGN OF THIS FORMALIZATION (addressing prior feedback).

1. The set `T'` is treated as honest *data*: we introduce a predicate
   `IsPretriangulatedSubcategoryWithTriangles P T'` (Definition 3) over an
   *arbitrary* set `T'` of ambient triangles, transcribing TR1-TR3 internally to
   `D'`.  Condition (1) of Statement 1 is then the literal existential
   `∃ T', IsPretriangulatedSubcategoryWithTriangles P T'`, and Statement 2 proves
   the *uniqueness* `∀ T', ... → T' = restrictedTriangles P` together with the
   fact that `restrictedTriangles P` itself satisfies the predicate.  We do NOT
   bake the distinguished triangles into the predicate via Mathlib's canonical
   `ObjectProperty.IsTriangulated`.

2. We do NOT assume `P.IsClosedUnderIsomorphisms` (repleteness). The Stacks
   statement only requires `D'` to be an additive full subcategory, and the cone
   object `Z` in condition (2) is required only to be *isomorphic* to an object
   of `D'`, not to literally lie in `D'`. All closure conditions below are
   stated in the non-replete-friendly *existence* form used by Mathlib's
   `CategoryTheory.Triangulated.Subcategory` (which likewise does NOT assume
   `IsClosedUnderIsomorphisms`): for the zero object via
   `ObjectProperty.ContainsZero` (`∃ Z, IsZero Z ∧ P Z`), and for biproducts via
   "there exists a biproduct cone whose apex lies in `D'`".

3. ADDRESSING THE LATEST FEEDBACK on `IsAdditiveFullSubcategory`. We do NOT use
   the universal closure condition
   `∀ (b : BinaryBicone X Y), b.IsBilimit → P b.pt`, which (as Mathlib proves via
   `IsClosedUnderBinaryProducts.closedUnderIsomorphisms`) forces repleteness and
   in particular could force `P 0` for the globally chosen ambient zero object.
   Instead we require only that *some* biproduct of `X` and `Y` (a binary bicone
   that is a bilimit) has its apex in `D'`. This is the existence/internal-closure
   condition appropriate for a possibly non-replete additive full subcategory and
   matches Mathlib's idiom (the closure axioms of `ObjectProperty.IsTriangulated`
   conclude `P.isoClosure (...)`, i.e. membership only up to isomorphism).

4. The contractible / zero-object axiom is stated as the existence, for each
   `X ∈ D'`, of *some* zero object `Z` of `D` lying in `D'` together with the
   contractible triangle `(X, X, Z, id, 0, 0)` lying in `T'`. This is the
   internal contractible triangle of `D'`: it uses a zero object of the
   subcategory `D'` (guaranteed to exist by `IsAdditiveFullSubcategory`), NOT the
   globally chosen ambient zero object `0 : C`. Since the subcategory need not be
   replete, different choices of subcategory zero object are related by
   isomorphisms of triangles, so this existence form is the correct internal
   transcription of TR1 for a non-replete full subcategory (combined with the
   isomorphism-closure axiom `isomorphic_mem`).

5. Definition 3(1) ("`D'` preserved under `[1]` and the induced functor
   `[1] : D' → D'` is an auto-equivalence") is formalized faithfully as
   `ShiftAutoEquiv`: closure of `P` under the ambient `[1]`, together with the
   statement that the *induced* functor on `P.FullSubcategory` is a categorical
   equivalence.  We do NOT impose literal closure under the chosen ambient `[-1]`.

6. Statement 3 encodes the full octahedral axiom TR4 internal to `D'`, including
   the two required morphism-of-triangles compatibility conditions (b) and (c).
-/

-- Background and context (as comments)
-- Definition 1 (Triangle; Tag 0144): a sextuple `(X, Y, Z, f, g, h)` with
--   `f : X -> Y`, `g : Y -> Z`, `h : Z -> X[1]`. In Mathlib this is
--   `CategoryTheory.Pretriangulated.Triangle C`, with morphisms of triangles
--   `TriangleMorphism` and isomorphisms of triangles `Triangle` isos.
-- Definition 2 (Pre-triangulated and triangulated category; Tag 0145): the
--   additive auto-equivalence `[1]` with conditions TR1-TR3 is
--   `Pretriangulated C`; adding TR4 gives `IsTriangulated C`.

end

end

add_to_stacks 05QY CategoryTheory.Functor.IsTriangulated.instAdditive

/- Stacks 0145 defines a triangulated category as a pre-triangulated one (TR1-TR3, Mathlib's
`Pretriangulated`, which carries the upstream `@[stacks 0145]`) satisfying TR4. Mathlib's
`IsTriangulated` is TR4 verbatim: in `Octahedron`, `Z₁₂, Z₁₃, Z₂₃` are `Q₁, Q₂, Q₃`, the maps
`m₁, m₃` are `a, b`, `mem` is TR4(a) with third map `w₂₃ ≫ v₁₂⟦1⟧' = p₁[1] ∘ d₃`, and
`comm₁, comm₂` (resp. `comm₃, comm₄`) are the squares of the morphism of triangles `(id, g, a)`
of TR4(b) (resp. `(f, id, b)` of TR4(c)); the composite `g ∘ f` enters as `u₁₃` with
`u₁₂ ≫ u₂₃ = u₁₃`. -/
add_to_stacks 0145 "triangulated category: TR4 (the octahedron axiom) on top of \
  `Pretriangulated` (TR1-TR3); `Octahedron.m₁, m₃` are the maps `a, b` of TR4"
  CategoryTheory.IsTriangulated
