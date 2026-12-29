/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Filtered/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Filtration.Basic
public import Preliminaries.HomologicalAlgebra.Filtration.GradedPieces
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Filtered derived categories

Let `C` be a category. A *filtered object* of `C` is an object `X` together with a decreasing
`ℤ`-indexed filtration
`X ⊇ ⋯ ⊇ F^n X ⊇ F^{n + 1} X ⊇ ⋯`
by subobjects; these form the category `Fil(C)`, which `Mathlib` provides as
`CategoryTheory.FilteredObject C ℤᵒᵖ`, a filtration being a functor `ℤᵒᵖ ⥤ MonoOver X` (every
morphism of `MonoOver X` is a monomorphism over `X`, so such a functor is exactly a decreasing
family of subobjects of `X` together with its inclusions). The filtration is *finite* if
`F^n X = X` for some `n` and `F^m X = 0` for some `m`, and `Fil^f(C)` is the full subcategory of
`Fil(C)` on the filtered objects whose filtration is finite.

Now let `𝒜` be abelian. A filtered cochain complex of `𝒜` — equivalently, a complex of filtered
objects of `𝒜` — has `p`-th *graded piece* the quotient complex `gr^p K^• = F^p K^•/F^{p+1} K^•`,
and `gr^p` is a functor. A morphism `α : K^• ⟶ L^•` is a *filtered quasi-isomorphism* if every
`gr^p(α)` is a quasi-isomorphism, and `K^•` is *filtered acyclic* if every `gr^p K^•` is acyclic.
Both are conditions on the associated graded and not on the underlying complexes: an isomorphism
of complexes which shifts the filtration is not a filtered quasi-isomorphism. The **filtered
derived category** is the localisation

`DF(𝒜) = K(Fil^f(𝒜))/FAc(𝒜) = FQis(𝒜)^{-1}K(Fil^f(𝒜))`

of the complexes of finite filtered objects at the filtered quasi-isomorphisms `FQis(𝒜)`, whose
kernel is the class `FAc(𝒜)` of filtered acyclic complexes ([Stacks, Tag 05S1]); the two
descriptions agree because a quotient by a subcategory is by definition the localisation at the
morphisms whose cone lies in it. Its *bounded below*, *bounded above* and *bounded* parts
`DF^{+}(𝒜)`, `DF^{-}(𝒜)`, `DF^b(𝒜)` are the full subcategories on the objects `X` whose
associated graded `gr(X)` is bounded below, resp. above, resp. both, in the derived category:
`H^n(gr(X))` vanishes for `n ≪ 0`, resp. `n ≫ 0`, resp. `|n| ≫ 0`.

## Main definitions

* `CategoryTheory.Filtration.IsDegreewiseFinite`: a `ℤ`-indexed filtration of a homological
  complex is finite in each degree.
* `CategoryTheory.Filtration.ofDiagram`: the filtration attached to a diagram of subobjects.

## Implementation notes

*Filtered complexes rather than complexes of filtered objects.* A complex of filtered objects
`(K^n, F)` is the same datum as a complex `K^•` filtered by subcomplexes `F^p K^•`, and a
morphism of either kind is a morphism of complexes respecting `F`; so
`FilteredObject (CochainComplex 𝒜 ℤ) ℤᵒᵖ` is the source's category of complexes of `Fil(𝒜)`, with
`ℤᵒᵖ` recording that the filtration decreases. Its graded pieces are the complexes
`(FilteredObject.gr p).obj K`, with `FilteredObject.gr p` the functor `gr^p` of
`Preliminaries.HomologicalAlgebra.Filtration.GradedPieces`. The category `Fil(𝒜)` is preadditive
with a
zero
object and binary biproducts ([Stacks, Tag 0122]), but the triangulated structure of the homotopy
category `K(Fil^f(𝒜))` is not available, so the exactness of the functors induced on `DF(𝒜)`
cannot yet be stated, only their existence.

*Complexes rather than the homotopy category.* Filtered quasi-isomorphism, filtered acyclicity
and the vanishing conditions on the graded pieces are invariant under filtered homotopy — `gr^p`
is additive, so it carries a filtered homotopy between `α` and `β` to a homotopy between
`gr^p(α)` and `gr^p(β)`, and quasi-isomorphism is homotopy invariant — so they are the source's
conditions on `K(Fil^f(𝒜))` read through a representing morphism of complexes, and localising the
filtered complexes at `FQis(𝒜)` is localising `K(Fil^f(𝒜))` at `FQis(𝒜)`. This is also what
`Mathlib` does for the derived category itself: `DerivedCategory 𝒜` localises
`CochainComplex 𝒜 ℤ`, not `K(𝒜)`.

*`gr` is the family `(gr^p)_p`.* The source phrases both notions with the single functor
`gr = ⨁_p gr^p` into complexes of graded objects, and records at once that they are equivalent to
the conditions on the pieces. The pieces are the available reading — `GradedObject ℤ 𝒜` carries no
`Preadditive` instance, so `K(Gr(𝒜))` cannot be formed — and the correct one for a filtration that
is not finite, homology commuting with an infinite direct sum only when coproducts are exact.
Homology of a complex of graded objects is computed componentwise, so `H^n(gr(X)) = 0` says
`H^n(gr^p X) = 0` for every `p`, with `n` independent of `p`: that is why the existential
quantifier stands outside the quantifier over `p` in `filteredPlus` and `filteredMinus`. The
per-`p` condition is strictly weaker, both for these definitions and for the replacement of a
filtered complex by a bounded one, and with it the latter statement is
false: for `K^•` the complex `ℤ` in degree `-1` and `ℤ` in degree `0` over `𝒜 = ModuleCat ℤ`,
with zero differential and `F^p K^• = K^•` for `p ≤ -1`, `F^0 K^• = ℤ` in degree `-1` and
`F^p K^• = 0` for `p ≥ 1`, each `gr^p K^•` is concentrated in one degree, while a filtered
quasi-isomorphism `K^• ⟶ L^•` with `L^n = 0` for `n < 0` would give
`ℤ = H^{-1}(gr^0 K^•) ≅ H^{-1}(gr^0 L^•) = 0`.

*Bounded homology rather than membership in `D^b`.* For a cochain complex `K` of `𝒜`, membership
of `Q(K)` in the bounded below part of `D(𝒜)` is `K.IsGE n` for some `n`
(`DerivedCategory.isGE_Q_obj_iff`, and `DerivedCategory.isLE_Q_obj_iff` for `IsLE`), while
`DerivedCategory.Plus`, `.Minus` and `.Bounded` are cut out by `∃ n, IsGE X n`, `∃ n, IsLE X n`
and their meet for the canonical t-structure. Phrasing the condition on the complex drops the
hypothesis `[HasDerivedCategory 𝒜]`, which the notion does not need. `CochainComplex.IsGE` and
`CochainComplex.IsLE` are the *cohomological* conditions `H^i(K) = 0` for `i < n`, resp. `n < i`,
not the strict ones on the objects `K^i`.

*Finiteness of the filtration, where it is used and where it is not.* `filteredQuasiIso`,
`filteredAcyclic`, `filteredPlus`, `filteredMinus` and `filteredBounded` do not use it and read
verbatim on `Fil(𝒜)`; since `Fil^f(𝒜)` is a full subcategory of `Fil(𝒜)`, they restrict to the
source's setting. It is a hypothesis of the theorems about them, not of the definitions. In
`FilteredDerivedCategory` it cannot be dropped, being the identity of the category defined:
localising *all* filtered complexes gives the filtered derived category of `Fil(𝒜)`, in which
every `gr^p` of a constant filtration vanishes, so every object is filtered acyclic and every
morphism is inverted. There, and in the hypotheses of the two theorems, the finiteness is
*degreewise*, as in the source — for every `n` some `F^p K^n` is all of `K^n` and some `F^q K^n`
is zero: `Filtration.IsDegreewiseFinite`, the degreewise form of `Filtration.IsFinite` applied to
the filtration of `K^n`. That is strictly weaker than finiteness of the filtration of the complex
`K^•`, one `p` and one `q` serving all degrees at once (the uniformly bounded objects are
Illusie's smaller filtered derived category), and it is all the proofs use. Neither half of it can
be dropped from the theorems: with the constant filtration `F^p K^• = K^•` (no vanishing) or the
zero filtration `F^p K^• = 0` (no exhaustion) every graded piece is zero, so every morphism is a
filtered quasi-isomorphism and the underlying morphism of complexes is arbitrary; and for `K^•`
the module `⨁_{p ≥ 0} ℤ` in degree `0` filtered by `F^p K^• = ⨁_{q ≥ p} ℤ` for `p ≥ 0`, which
exhausts but never vanishes, every graded piece is `ℤ` in degree `0`, while a complex finitely
filtered in degree `0` has `gr^p = 0` in degree `0` for all large `p`, so no replacement of `K^•`
inside `K(Fil^f(𝒜))` exists at all.

*The localisation and its functor.* `DF(𝒜)` is `MorphismProperty.Localization` at `FQis(𝒜)`, and
the localisation functor `Q : K(Fil^f(𝒜)) ⥤ DF(𝒜)` is `MorphismProperty.Q` of that construction,
characterised by `Functor.q_isLocalization`; no separate name is introduced for it. It is an
`abbrev` so that `Mathlib`'s API for `W.Localization` — that it is a category, that `Q` inverts
`FQis(𝒜)` universally, and, once `Fil^f(𝒜)` is known to be additive, that it is triangulated with
`Q` exact — transfers by unfolding. `DF(𝒜)` therefore lives in the universe of the filtered
complexes; a user needing another universe has `W.Localization'` under `[W.HasLocalization]`, the
variant by which `Mathlib` fixes the universe of `D(𝒜)`, equivalent to this one as a localisation
at the same class. That `DF(𝒜)` is triangulated is not part of the definition: its content is
[Stacks, Tag 05S1] together with [Stacks, Tag 05R6], and it cannot yet be stated for want of a
shift and of distinguished triangles on the filtered complexes.

*The notions are distinct.* For `𝒜 = ModuleCat ℤ`, let `K^•` be `ℤ` in degree `0` with `F^p = K^•`
for `p ≤ 0` and `F^p = 0` for `p ≥ 1`, and `L^•` the same complex with `F^p = L^•` for `p ≤ 1` and
`F^p = 0` for `p ≥ 2`. The identity of `ℤ` is a morphism of filtered complexes `K^• ⟶ L^•` and an
isomorphism of the underlying complexes, while `gr^0(α) : ℤ ⟶ 0` is not a quasi-isomorphism: so
`filteredQuasiIso` is strictly finer than quasi-isomorphism of the underlying complexes, and `Q`
is not an equivalence. For `Y^•` with `Y^n = ℤ` for `n ≥ 0`, zero differentials, and
`F^p Y^n = Y^n` for `p ≤ n`, `F^p Y^n = 0` for `p > n` — a degreewise finite filtration — one has
`gr^p Y = ℤ` in degree `p` for `p ≥ 0` and `gr^p Y = 0` for `p < 0`. Every `gr^p Y` is bounded and
`Y` lies in `filteredPlus`, while `H^n(gr(Y)) ≠ 0` for every `n ≥ 0`, so `Y` lies in neither
`filteredMinus` nor `filteredBounded`: this is the witness that the per-`p` reading of
boundedness is weaker than the source's.

## References

* [Stacks, Tag 05RY](https://stacks.math.columbia.edu/tag/05RY)
* [Stacks, Tag 015P](https://stacks.math.columbia.edu/tag/015P)
* [Stacks, Tag 05RZ](https://stacks.math.columbia.edu/tag/05RZ)
* [Stacks, Tag 05S2](https://stacks.math.columbia.edu/tag/05S2)
* [Stacks, Tag 05S4](https://stacks.math.columbia.edu/tag/05S4)
* [Stacks, Tag 03TA](https://stacks.math.columbia.edu/tag/03TA)
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits Opposite

namespace Filtration

variable {C : Type u} [Category.{v} C] {X : C} {I : Type*} [Category I]

/-- The filtration of `X` attached to a diagram `D` in `C` over `X` all of whose structure maps
`η i : D i ⟶ X` are monomorphisms: the inverse construction to `Filtration.diagram` together with
`Filtration.ι`. -/
public def ofDiagram (D : I ⥤ C) (η : D ⟶ (Functor.const I).obj X) [∀ i, Mono (η.app i)] :
    Filtration X I where
  toMonoOver :=
    { obj i := MonoOver.mk (η.app i)
      map {i j} f := MonoOver.homMk (D.map f) (by simp)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

variable (D : I ⥤ C) (η : D ⟶ (Functor.const I).obj X) [∀ i, Mono (η.app i)]

/-- The underlying diagram of `Filtration.ofDiagram D η` is `D`. -/
@[simp]
public lemma ofDiagram_diagram : (ofDiagram D η).diagram = D := rfl

/-- The inclusion of `Filtration.ofDiagram D η` into `X` is `η`. -/
@[simp]
public lemma ofDiagram_ι : (ofDiagram D η).ι = η := rfl

/-- A `ℤ`-indexed decreasing filtration `F` of a homological complex `K` is *degreewise finite*
if in every degree `n` the filtration `F^p K^n` of `K^n` is finite: it exhausts `K^n` at some
index, in the sense that `F^p K^n ⟶ K^n` is an isomorphism for some `p`, and vanishes at some
index, in the sense that `F^q K^n` is a zero object for some `q`. This is strictly weaker than
`Filtration.IsFinite`, which asks for one `p` and one `q` serving all degrees at once. -/
public abbrev IsDegreewiseFinite {A : Type*} [Category A] [HasZeroMorphisms A] {ι : Type*}
    {c : ComplexShape ι} {K : HomologicalComplex A c} (F : Filtration K ℤᵒᵖ) : Prop :=
  ∀ n : ι, ∃ p q : ℤ, IsIso ((F.ι.app (op p)).f n) ∧ IsZero ((F.obj (op q)).X n)

end Filtration

end CategoryTheory

end
