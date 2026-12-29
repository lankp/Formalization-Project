/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicTopology/SimplicialObject/Homotopy/Cosimplicial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Quotient
public import Preliminaries.SimplicialMethods.SimplicialObject.Copower
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Homotopies of morphisms of cosimplicial objects

Homotopies between morphisms of cosimplicial objects, both in the family form that needs no
products and through the objects `Hom(Δ[1], V)`, their comparison with simplicial homotopies of the
opposite simplicial objects, and their preservation by functors.
-/

/-!
## Homotopies and cosimplicial objects

Let `C` be a category and let `U`, `V` be cosimplicial objects of `C`, i.e. functors `Δ ⥤ C`. A
*homotopy* from `a : U ⟶ V` to `b : U ⟶ V` is, in the form of [Stacks, Tag 0FKJ] that needs no
products in `C`, a family of morphisms `h_{n, α} : Uₙ ⟶ Vₙ`, one for each simplex `α ∈ Δ[1]ₙ`,
satisfying `h_{m, α} ∘ U(f) = V(f) ∘ h_{n, α ∘ f}` for every morphism `f : ⦋n⦌ ⟶ ⦋m⦌` of `Δ`
([Stacks, Tag 07KB]) and having `aₙ`, `bₙ` as its components at the two constant maps
`⦋n⦌ ⟶ ⦋1⦌`; `a` and `b` are *homotopic* when they are related by the equivalence relation the
existence of such a family generates. Where the products `∏_{α ∈ Δ[1]ₙ} Vₙ` exist this is the
same datum as a morphism `U ⟶ Hom(Δ[1], V)` ([Stacks, Tag 019W]), but the family form needs no
products, and that is the generality in which this file works.

This file collects five results about that notion.

Reading `Δ ⥤ C` as `Δᵒᵖ ⥤ Cᵒᵖ` turns `U`, `V` into simplicial objects `U.op`, `V.op` of `Cᵒᵖ`
and `a`, `b` into morphisms `aᵒᵖ`, `bᵒᵖ : V.op ⟶ U.op`, and the two notions of homotopy match up
under this dictionary: a homotopy from `a` to `b` exists if and only if a combinatorial
simplicial homotopy from `aᵒᵖ` to `bᵒᵖ` ([Stacks, Tag 019M]) exists. Both directions are
explicit. Writing `α_i ∈ Δ[1]ₙ` for the simplex taking the value `0` exactly `i` times, so that
`α_0` is the vertex `1` and `α_{n + 1}` the vertex `0`: from a family `h` one builds the
combinatorial homotopy whose component at `i` is `h_{n + 1, α_{i + 1}} ≫ σⁱ`, and from a
combinatorial homotopy `K` one builds the family `h_{n, α_i} = δⁱ ≫ K_{n, i}` for `i ≤ n`, with
`h_{n, α_{n + 1}} = aₙ`.

A functor carries such a family to a family of the same kind, the defining relations being
equations between composites of morphisms, and hence carries homotopic morphisms to homotopic
ones. This holds in the four combinations of variance with simplicial versus cosimplicial: a
covariant functor preserves each of the two notions, and a contravariant functor turns one into
the other, reversing the direction of the morphisms.

A self map of a Čech conerve which is the identity on the base is homotopic to the identity.
Writing `g⁰ = F.right` and `g¹ = 𝟙 Y` for the two morphisms attached to the vertices of `Δ[1]`,
the component of the homotopy at a simplex `α ∈ Δ[1]ₙ` is the self map of `Uₙ = Y ⨿_X ⋯ ⨿_X Y`
which is `g^{α(i)}` on the `i`-th factor. One fact makes this work: both `g⁰` and `g¹` satisfy
`f ≫ g = f`, so each such family of endomorphisms of the factors descends to the pushout, its
component over the base being the base inclusion itself.

Finally, for `A` preadditive the Moore cochain complex functor `s = alternatingCofaceMapComplex A`
of [Stacks, Tag 019I] carries homotopic morphisms of cosimplicial objects of `A` to chain
homotopic maps of cochain complexes, and a homotopy equivalence of cosimplicial objects to a
homotopy equivalence of cochain complexes.

### Main results

* `CategoryTheory.CosimplicialObject.exists_homotopy_iff_nonempty_homotopy_op`: there is a
  homotopy from `a` to `b` in the sense of [Stacks, Tag 0FKJ] if and only if there is a
  simplicial homotopy from `aᵒᵖ` to `bᵒᵖ` in the sense of [Stacks, Tag 019M].
* `CategoryTheory.homotopic_whiskerRight`: the four parts of [Stacks, Tag 019Y]. For any
  functors `F : D ⥤ D'`, `F : C ⥤ C'`, `F : Dᵒᵖ ⥤ C` and `F : Cᵒᵖ ⥤ D`, homotopic morphisms of
  (co)simplicial objects have homotopic images, of the kind and in the direction dictated by `F`.
* `CategoryTheory.Arrow.exists_homotopy_mapCechConerve_id`: for an endomorphism `F` of an arrow
  `f` with `F.left ∘ f = f`, there is a homotopy from the induced self map
  `Arrow.mapCechConerve F` of the Čech conerve of `f` to the identity.
* `AlgebraicTopology.homotopic_alternatingCofaceMapComplex_map`: if `a, b : U ⟶ V` are homotopic
  morphisms of cosimplicial objects of a preadditive category, then `s(a), s(b) : s(U) ⟶ s(V)`
  are homotopic maps of cochain complexes.
* `AlgebraicTopology.homotopyEquivalences_alternatingCofaceMapComplex_map`: the Moore cochain
  complex `s(a) : s(U) ⟶ s(V)` of a homotopy equivalence `a : U ⟶ V` of cosimplicial objects of
  a preadditive category is a homotopy equivalence of cochain complexes.

### References

* [Stacks, Tag 019X](https://stacks.math.columbia.edu/tag/019X)
* [Stacks, Tag 019Y](https://stacks.math.columbia.edu/tag/019Y)
* [Stacks, Tag 019Z](https://stacks.math.columbia.edu/tag/019Z)
* [Stacks, Tag 01A0](https://stacks.math.columbia.edu/tag/01A0)
* [Stacks, Tag 0FKK](https://stacks.math.columbia.edu/tag/0FKK)
* [Stacks, Tag 016N](https://stacks.math.columbia.edu/tag/016N)
* [Stacks, Tag 019I](https://stacks.math.columbia.edu/tag/019I)
* [Stacks, Tag 019M](https://stacks.math.columbia.edu/tag/019M)
* [Stacks, Tag 019N](https://stacks.math.columbia.edu/tag/019N)
* [Stacks, Tag 019S](https://stacks.math.columbia.edu/tag/019S)
* [Stacks, Tag 019T](https://stacks.math.columbia.edu/tag/019T)
* [Stacks, Tag 019W](https://stacks.math.columbia.edu/tag/019W)
* [Stacks, Tag 07KB](https://stacks.math.columbia.edu/tag/07KB)
* [Stacks, Tag 0FKJ](https://stacks.math.columbia.edu/tag/0FKJ)
-/

section

@[expose] public section

universe v u v₁ v₂ u₁ u₂

/-! ### Self maps of a Čech conerve over its base -/

section CechConerve

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet

section

variable {C : Type u} [Category.{v} C] {f : Arrow C}
  [∀ n : ℕ, HasWidePushout f.left (fun _ : Fin (n + 1) => f.right) fun _ => f.hom]

namespace CategoryTheory.Arrow

@[expose] public section

/-- The family of maps `f.hom` whose wide pushout is the degree `n` term of the Čech conerve. -/
abbrev cechLegs (f : Arrow C) (n : SimplexCategory) : Fin (n.len + 1) → (f.left ⟶ f.right) :=
  fun _ => f.hom

/-- The inclusion of the `i`-th factor `f.right` into the degree `n` term of the Čech conerve. -/
noncomputable def cechι (n : SimplexCategory) (i : Fin (n.len + 1)) :
    f.right ⟶ f.cechConerve.obj n :=
  WidePushout.ι (cechLegs f n) i

/-- The inclusion of the base `f.left` into the degree `n` term of the Čech conerve. -/
noncomputable def cechHead (n : SimplexCategory) : f.left ⟶ f.cechConerve.obj n :=
  WidePushout.head (cechLegs f n)

/-- Each factor inclusion `cechι n i` restricts along `f.hom` to the inclusion `cechHead n` of the
base. -/
lemma hom_comp_cechι (n : SimplexCategory) (i : Fin (n.len + 1)) :
    f.hom ≫ cechι (f := f) n i = cechHead n :=
  WidePushout.arrow_ι (cechLegs f n) i

/-- Two morphisms out of a term of the Čech conerve agree as soon as their components on the
factors agree. -/
lemma cech_hom_ext {n : SimplexCategory} {X : C} {g₁ g₂ : f.cechConerve.obj n ⟶ X}
    (hι : ∀ i, cechι n i ≫ g₁ = cechι n i ≫ g₂) : g₁ = g₂ :=
  WidePushout.hom_ext (cechLegs f n) g₁ g₂ hι <|
    show cechHead (f := f) n ≫ g₁ = cechHead n ≫ g₂ by
      rw [← hom_comp_cechι n 0, Category.assoc, Category.assoc, hι 0]

/-- The Čech conerve sends the `i`-th factor of degree `n` to the `g i`-th factor of degree `m`
along `g : n ⟶ m`. -/
lemma cechι_comp_map {n m : SimplexCategory} (g : n ⟶ m) (i : Fin (n.len + 1)) :
    cechι n i ≫ f.cechConerve.map g = cechι m (g.toOrderHom i) :=
  WidePushout.ι_desc (cechLegs f n) _ _ _ i

end

end CategoryTheory.Arrow

end

end CechConerve

end

end

/-!
## Homotopies of morphisms of cosimplicial objects

Let `C` be a category with finite products, let `U` and `V` be cosimplicial objects of `C`, i.e.
functors `Δ ⥤ C`, and let `a, b : U ⟶ V`. The cosimplicial object `Hom(Δ[1], V)` of
[Stacks, Tag 019V] comes with two morphisms `e₀, e₁ : Hom(Δ[1], V) ⟶ V` induced by the two vertices
`Δ[0] ⟶ Δ[1]`: in degree `n` they are the projections of `Hom(Δ[1], V)_n = ∏_{α ∈ Δ[1]_n} V_n` onto
the factors indexed by the two constant maps `[n] → [1]`. A *homotopy from `a` to `b`* is a
morphism `h : U ⟶ Hom(Δ[1], V)` with `a = e₀ ∘ h` and `b = e₁ ∘ h`; equivalently, a family of
morphisms `h_{n, α} : U_n ⟶ V_n`, one for each `α ∈ Δ[1]_n`, compatible with the structure maps and
with `a_n = h_{n, 0}`, `b_n = h_{n, 1}`. This is the notion dual to a homotopy of simplicial
objects, which is a morphism `U × Δ[1] ⟶ V` on the other side ([Stacks, Tag 019K]).

Homotopy is reflexive but neither symmetric nor transitive, so *homotopic* means related by the
equivalence relation it generates: `a` and `b` are homotopic when there is a chain
`a = a₀, a₁, …, a_n = b` in which consecutive terms admit a homotopy in one direction or the other.

### Main definitions

* `CategoryTheory.CosimplicialObject.Homotopy a b`: the type of homotopies from `a` to `b`, part
  (1) of [Stacks, Tag 019W].

### References

* [Stacks, Tag 019W](https://stacks.math.columbia.edu/tag/019W)
-/

section

@[expose] public section

end

end

/-!
## Degreewise description of morphisms into `Hom(K, V)`

Let `C` be a category, let `U`, `V` be cosimplicial objects of `C` (functors `Δ ⥤ C`) and let
`K` be a simplicial set for which the cosimplicial object `Hom(K, V)` of [Stacks, Tag 019V]
exists, so `Hom(K, V)_n = ∏_{α ∈ K_n} V_n`. A morphism `H : U ⟶ Hom(K, V)` of cosimplicial
objects amounts, in degree `n`, to a family of morphisms `h_{n, α} : U_n ⟶ V_n` indexed by
`α ∈ K_n`, namely `H_n = ∏_{α ∈ K_n} h_{n, α}`, and the naturality of `H` says exactly that
for every morphism `f : [n] → [m]` of `Δ` and every `α ∈ K_m`
```
h_{m, α} ∘ U(f) = V(f) ∘ h_{n, α ∘ f},
```
where `α ∘ f = K(f)(α) ∈ K_n`. For `K = Δ[1]` this is the compatibility satisfied by the
components of a homotopy of cosimplicial objects ([Stacks, Tag 019W]) and, conversely, the
condition under which a family `{h_{n, α}}` assembles into one; it is the equation by which the
notion of homotopy over an arbitrary category ([Stacks, Tag 0FKJ]) is defined.

### Main results

* `CategoryTheory.CosimplicialObject.exists_hom_power_iff`: a family of morphisms
  `h_{n, α} : U_n ⟶ V_n`, `α ∈ K_n`, is the family of components of a morphism
  `U ⟶ Hom(K, V)` if and only if it satisfies the displayed equation for every morphism `f`
  of `Δ`.

### References

* [Stacks, Tag 07KB](https://stacks.math.columbia.edu/tag/07KB)
-/

section

@[expose] public section

end

end

/-!
## Homotopies of morphisms of cosimplicial objects over an arbitrary category

Let `C` be a category, with no assumptions whatsoever, let `U` and `V` be cosimplicial objects
of `C`, i.e. functors `Δ ⥤ C`, and let `a, b : U ⟶ V`. A *homotopy from `a` to `b`* is a family
of morphisms `h_{n, α} : U_n ⟶ V_n` of `C`, one for each `n ≥ 0` and each simplex `α ∈ Δ[1]_n`,
such that
```
h_{m, α} ∘ U(f) = V(f) ∘ h_{n, α ∘ f}
```
for every morphism `f : ⦋n⦌ ⟶ ⦋m⦌` of `Δ` and every `α ∈ Δ[1]_m` ([Stacks, Tag 07KB]), and
such that `a_n = h_{n, 0}` and `b_n = h_{n, 1}`, where `0, 1 : ⦋n⦌ ⟶ ⦋1⦌` are the two constant
maps. Two morphisms are *homotopic* when they are related by the equivalence relation generated
by the existence of a homotopy, that is, when there is a chain `a = a₀, a₁, …, a_n = b` in which
each step carries a homotopy in one direction or the other.

This notion needs no products in `C`. When the products `∏_{α ∈ Δ[1]_n} V_n` naming
`Hom(Δ[1], V)` do exist — in particular when `C` has finite products, each `Δ[1]_n` being finite
— it agrees with the notion of [Stacks, Tag 019W], a morphism `h : U ⟶ Hom(Δ[1], V)` with
`a = e₀ ∘ h` and `b = e₁ ∘ h`: a family as above is exactly the family of components
`h_{n, α} = h_n ≫ π_α` of such a morphism, and conversely such a family assembles into one by
`h_n = ∏_{α ∈ Δ[1]_n} h_{n, α}`. That agreement is the result stated here.

### References

* [Stacks, Tag 0FKJ](https://stacks.math.columbia.edu/tag/0FKJ)
-/

section

@[expose] public section

end

end
