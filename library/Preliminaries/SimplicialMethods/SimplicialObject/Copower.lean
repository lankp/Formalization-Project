/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicTopology/SimplicialObject/Copower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Equiv.Fin.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The product of a simplicial set with a simplicial object

For a simplicial set `U` and a simplicial object `V` of a category with coproducts, the product
`U × V` is the simplicial object `n ↦ ∐_{u ∈ U_n} V_n`. This file constructs it, shows that it
corepresents families of morphisms indexed by the simplices of `U`, and describes morphisms out of
`U × V` when `U` is a standard simplex.
-/

/-!
## Families of morphisms indexed by the simplices of a simplicial set

Let `U` be a simplicial set and let `V`, `W` be simplicial objects of a category `C`.
[Stacks, Tag 017B] displays the set of families of morphisms `f_{n, u} : V_n ⟶ W_n`, indexed by the
integers `n ≥ 0` and the `n`-simplices `u ∈ U_n`, such that
`f_{m, U(φ)(u)} ∘ V(φ) = W(φ) ∘ f_{n, u}` for every `φ : [m] → [n]`.

Such a family is a morphism of functors on the category of elements of `U`: an object of
`U.Elements` is a pair `(n, u)` with `u ∈ U_n`, a morphism `(n, u) ⟶ (m, u')` is a `φ : [m] → [n]`
with `U(φ)(u) = u'`, and the naturality square of a natural transformation `f : π U ⋙ V ⟶ π U ⋙ W`
at that morphism is the displayed equation. So the displayed set is the hom-set `π U ⋙ V ⟶ π U ⋙ W`
of the functor category `U.Elements ⥤ C`, and its elements are described by the faces and the
degeneracies alone, these generating `Δ`.

### Main results

* `SSet.existsUnique_hom_app_eq`: a family of morphisms `d n u : V_n ⟶ W_n`, indexed by `n : ℕ` and
  `u ∈ U_n`, commuting with the face maps and with the degeneracy maps of `U`, `V` and `W`, is the
  family of components of a unique element of the set of [Stacks, Tag 017B].

### References

* [Stacks, Tag 017B](https://stacks.math.columbia.edu/tag/017B)
-/

section

open CategoryTheory Opposite Simplicial

universe w v u

@[expose] public section

end

end

/-!
## The product of a simplicial set with a simplicial object

Let `C` be a category, let `U` be a simplicial set and let `V` be a simplicial object of `C`. When
the coproduct of `U_n`-many copies of `V_n` exists in `C` for every `n`, the *product* `U × V` is
the simplicial object of `C` with `(U × V)_n = ∐_{u ∈ U_n} V_n`, whose structure map attached to
`φ : [m] → [n]` sends the component indexed by `u ∈ U_n` into the component indexed by
`U(φ)(u) ∈ U_m` by `V(φ)` [Stacks, Tag 017C]. The construction uses nothing about the simplex
category: for functors `V : J ⥤ C` and `U : J ⥤ Type w` out of any category `J` the same formula
defines the *copower of `V` by `U`*, the functor `j ↦ ∐_{u ∈ U j} V j`, and the product of a
simplicial set with a simplicial object is its value at `J = Δᵒᵖ`.

### Main definitions

* `CategoryTheory.Functor.copower`: the copower `V.copower U : J ⥤ C` of `V : J ⥤ C` by
  `U : J ⥤ Type w`, with `(V.copower U).obj j = ∐ (fun _ : U.obj j => V.obj j)`. For
  `J = SimplexCategoryᵒᵖ`, `U : SSet` and `V : SimplicialObject C` this is the product `U × V` of
  [Stacks, Tag 017C], on the nose in each degree.

### References

* [Stacks, Tag 017C](https://stacks.math.columbia.edu/tag/017C)
-/

section

@[expose] public section

end

end

/-!
## The product of a simplicial set with a simplicial object corepresents families of morphisms

Let `C` be a category, let `U` be a simplicial set and let `V` be a simplicial object of `C`,
and assume the product `U × V` of [Stacks, Tag 017C] exists, with
`(U × V)_n = ∐_{u ∈ U_n} V_n`. [Stacks, Tag 017D] says that the covariant functor
`W ↦ Mor_{Simp(C)}(U × V, W)` is canonically isomorphic to the covariant functor sending `W`
to the set of Equation [Stacks, Tag 017B] of families `(f_{n, u} : V_n ⟶ W_n)` with
`f_{m, U(φ)(u)} ∘ V(φ) = W(φ) ∘ f_{n, u}` for every `φ : [m] → [n]`.

That set is the hom-set `π U ⋙ V ⟶ π U ⋙ W` of the category of functors on the category of
elements of `U`, and the functor in `W` is restriction along `π U : U.Elements ⥤ Δᵒᵖ`
followed by `coyoneda` at `π U ⋙ V`. So the lemma says that this functor is corepresented by
`U × V`, and "canonically" says which bijection: a morphism `g : U × V ⟶ W` goes to the family
of its restrictions `f_{n, u} = Sigma.ι _ u ≫ g_n` to the components of the coproduct.

### Main results

* `CategoryTheory.Functor.exists_corepresentableBy_copower`: the functor
  `W ↦ (π U ⋙ V ⟶ π U ⋙ W)` is corepresented by the copower `V.copower U`, by the bijection
  sending `g` to the family of its restrictions to the components of the coproducts.

### References

* [Stacks, Tag 017D](https://stacks.math.columbia.edu/tag/017D)
-/

/-!
## Products with simplicial sets

Let `C` be a category in which the coproduct of any two objects exists, let `U` be a
simplicial set all of whose simplex sets are finite and nonempty, and let `V` be a simplicial
object of `C`. Then the coproducts `∐_{u ∈ U_n} V_n` exist, so the product `U × V` of
[Stacks, Tag 017C] exists; it is the copower `V.copower U`. This section shows that the product
is a functor in the pair `(U, V)` and constructs the canonical projection onto `V`.

### Main definitions

* `SSet.isFSSet`: the property of a simplicial set that each of its simplex sets is finite and
  nonempty.
* `SSet.FSSets`: the full subcategory of simplicial sets with that property.
* `CategoryTheory.Functor.copowerProj`: the canonical projection `V.copower U ⟶ V`, the
  identity of `V j` on each summand of `(V.copower U) j`; for `J = SimplexCategoryᵒᵖ` this is the
  projection `U × V ⟶ V`.
* `CategoryTheory.SimplicialObject.prodFunctor`: the functor
  `FSSets × SimplicialObject C ⥤ SimplicialObject C` sending `(U, V)` to `U × V`.

### Main results

* `CategoryTheory.Limits.hasCoproduct_of_finite_nonempty`: a family indexed by a finite
  nonempty type has a coproduct as soon as binary coproducts exist, with no initial object.
* `CategoryTheory.Functor.copowerMap_comp_copowerProj`: the projection is natural in `(U, V)`.

### References

* [Stacks, Tag 017C](https://stacks.math.columbia.edu/tag/017C)
* [Stacks, Tag 017E](https://stacks.math.columbia.edu/tag/017E)
-/

section

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v' u'

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

section Sum

variable {α β : Type w} (f : α ⊕ β → C)
  [HasCoproduct (f ∘ Sum.inl)] [HasCoproduct (f ∘ Sum.inr)]

/-- The cofan over `f : α ⊕ β → C` whose point is the binary coproduct
`∐ (f ∘ Sum.inl) ⨿ ∐ (f ∘ Sum.inr)` and whose injection at `Sum.inl a`, resp. `Sum.inr b`, is
the coproduct injection at `a`, resp. `b`, followed by `coprod.inl`, resp. `coprod.inr`. -/
@[implicit_reducible]
noncomputable def cofanSum : Cofan f :=
  Cofan.mk (∐ (f ∘ Sum.inl) ⨿ ∐ (f ∘ Sum.inr))
    (fun
      | Sum.inl a => Sigma.ι (f ∘ Sum.inl) a ≫ coprod.inl
      | Sum.inr b => Sigma.ι (f ∘ Sum.inr) b ≫ coprod.inr)

/-- The injection of `cofanSum f` at `Sum.inl a` is the injection of `∐ (f ∘ Sum.inl)` at `a`
followed by `coprod.inl`. -/
@[simp] lemma cofanSum_inj_inl (a : α) :
    (cofanSum f).inj (Sum.inl a) = Sigma.ι (f ∘ Sum.inl) a ≫ coprod.inl := rfl

/-- The injection of `cofanSum f` at `Sum.inr b` is the injection of `∐ (f ∘ Sum.inr)` at `b`
followed by `coprod.inr`. -/
@[simp] lemma cofanSum_inj_inr (b : β) :
    (cofanSum f).inj (Sum.inr b) = Sigma.ι (f ∘ Sum.inr) b ≫ coprod.inr := rfl

/-- `cofanSum f` is a colimit cofan, hence computes the coproduct of `f : α ⊕ β → C`. -/
noncomputable def cofanSumIsColimit : IsColimit (cofanSum f) :=
  Cofan.IsColimit.mk _
    (fun s => coprod.desc (Sigma.desc fun a => s.inj (Sum.inl a))
      (Sigma.desc fun b => s.inj (Sum.inr b)))
    (fun s x => by cases x <;> simp)
    (fun s m hm => coprod.hom_ext
      (Sigma.hom_ext _ _ fun a => by simpa [coprod.inl_desc] using hm (Sum.inl a))
      (Sigma.hom_ext _ _ fun b => by simpa [coprod.inr_desc] using hm (Sum.inr b)))

/-- If `C` has binary coproducts and the restrictions of `f : α ⊕ β → C` to the two summands
have coproducts, then `f` has a coproduct. -/
theorem hasCoproduct_sum : HasCoproduct f :=
  ⟨⟨⟨_, cofanSumIsColimit f⟩⟩⟩

end Sum

/-- Every family `f : Fin (n + 1) → C` has a coproduct as soon as `C` has binary coproducts;
the index type is nonempty, so no initial object is needed. -/
theorem hasCoproduct_fin_succ (n : ℕ) (f : Fin (n + 1) → C) : HasCoproduct f := by
  induction n with
  | zero =>
    have : Unique (Fin (0 + 1)) := Fin.instUnique
    exact hasCoproduct_unique f
  | succ k ih =>
    let e : Fin (k + 1) ⊕ Fin 1 ≃ Fin (k + 1 + 1) := finSumFinEquiv
    let g : Fin (k + 1) ⊕ Fin 1 → C := f ∘ e
    have : HasCoproduct (g ∘ Sum.inl) := ih _
    have : HasCoproduct (g ∘ Sum.inr) := hasCoproduct_unique _
    have : HasCoproduct g := hasCoproduct_sum g
    exact hasCoproduct_of_equiv_of_iso g f e.symm fun j => eqToIso (by simp [g, e])

/-- For a finite nonempty index type `ι`, every family `f : ι → C` has a coproduct as soon as
`C` has binary coproducts; no initial object is needed. -/
instance (priority := 100) hasCoproduct_of_finite_nonempty {ι : Type w} [Finite ι] [Nonempty ι]
    (f : ι → C) : HasCoproduct f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  cases n with
  | zero => exact (e (Classical.arbitrary ι)).elim0
  | succ m =>
    have : HasCoproduct fun j : Fin (m + 1) => f (e.symm j) := hasCoproduct_fin_succ m _
    exact hasCoproduct_of_equiv_of_iso (fun j : Fin (m + 1) => f (e.symm j)) f e
      fun j => eqToIso (by simp)

end CategoryTheory.Limits

end

end

/-!
## Morphisms out of the product of an object with a standard simplex

Let `C` be a category, let `X` be an object of `C` and let `k ≥ 0`, and assume the coproducts
forming the product `X × Δ[k]` of the standard `k`-simplex with the constant simplicial object
`X` exist in `C`. [Stacks, Tag 017F] says that for every simplicial object `V` of `C` the map
`Mor_{Simp(C)}(X × Δ[k], V) → Mor_C(X, V_k)` restricting `γ` to the component of `(X × Δ[k])_k`
indexed by `id_[k]` is a bijection, and that the same holds for an `n`-truncated simplicial
object `W` with `n ≥ k`, the source then being `Mor_{Simp_n(C)}(sk_n (X × Δ[k]), W)`.

Both bijections have the same inverse: `f : X ⟶ V_k` goes to the morphism whose component at
level `m` sends the summand indexed by `α : [m] → [k]` via `f ≫ V(α)`.

### Main definitions

* `CategoryTheory.SimplicialObject.constProdStd`: the product `X × Δ[k]`, for `X` a constant
  simplicial object, the standard `k`-simplex being the representable `yoneda.obj ⦋k⦌`.
* `CategoryTheory.SimplicialObject.constProdStd.phi`, `constProdStd.phiTrunc`: the restriction
  maps `Mor(X × Δ[k], V) → Mor(X, V_k)` and `Mor(sk_n (X × Δ[k]), W) → Mor(X, W_k)`.
* `CategoryTheory.SimplicialObject.constProdStd.psi`, `constProdStd.psiTrunc`: their inverses.

### Main results

* `CategoryTheory.SimplicialObject.constProdStd.phi_bijective`: `phi` is a bijection.

### References

* [Stacks, Tag 017F](https://stacks.math.columbia.edu/tag/017F)
-/

section

@[expose] public section

end

end
