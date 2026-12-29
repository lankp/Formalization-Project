/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/LocallyPrincipal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.GenericFibre
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Generic points of a locally principal closed subscheme, and their fibres

Let `X` be a locally Noetherian scheme and let `I` be a locally principal ideal sheaf on `X`,
cutting out a closed subscheme `Z` with support `I.support`. Krull's principal ideal theorem says
that the local ring of `X` at a generic point of an irreducible component of `Z` has dimension at
most one.

Now let `f : X ⟶ S` be a morphism to an irreducible scheme, with `X` irreducible and `f` dominant,
and suppose `Z` misses the generic fibre. Then at a generic point `ξ'` of an irreducible component
of `Z` there is no room for a nontrivial specialization inside the fibre through `ξ'`: the generic
point `ξ` of `X` lies over the generic point of `S`, hence off the fibre, so a chain
`ξ ⤳ ξ₁ ⤳ ξ'` with `ξ₁` in the fibre through `ξ'` would exhibit two strict specializations onto
`ξ'` and force the local ring at `ξ'` to have dimension at least two. Consequently `ξ'` is itself a
generic point of an irreducible component of its own fibre.

These are the third and fourth steps of the Noetherian case of the proof of Stacks 053R.

## Main results

* `succ_le_topologicalKrullDim_of_ssubset` and `topologicalKrullDim_le_pred_of_ssubset`: a closed
  subset properly contained in an irreducible set of dimension at most `n` has dimension at most
  `n - 1`, because every chain of irreducible closed subsets of it extends by one step.

## Implementation notes

"`ξ` is a generic point of an irreducible component of `I.support`" is expressed by the
specialization condition `∀ y ∈ I.support, y ⤳ ξ → y = ξ` together with `ξ ∈ I.support`, rather
than by `closure {ξ} ∈ irreducibleComponents (I.support : Set X)`: the subspace form forces every
statement through a subtype coercion, while the specialization form is what both the ring-level
minimality of a prime and the dimension count actually consume. The two agree on a quasi-sober
space, which is the content of
`closure_singleton_mem_irreducibleComponents_of_forall_specializes`.

Emptiness of the generic fibre of `Z` is likewise taken in the pointwise form
`∀ y ∈ I.support, f y ≠ genericPoint S`, which is what `IsEmpty ((I.subschemeι ≫ f).fiber ⋯)`
amounts to under `Scheme.IdealSheafData.range_subschemeι` and `Scheme.Hom.range_fiberι`.

The dimension count runs through `Order.coheight` in the specialization preorder, where Mathlib's
`AlgebraicGeometry.ringKrullDim_stalk_eq_coheight` identifies the dimension of a stalk, and
`Order.coheight_add_one_le` adds one unit per strict specialization. Two instances in this file
have to be supplied as terms rather than by `inferInstance`: `IsNoetherianRing Γ(X, V.1)` for an
affine open `V` of a locally Noetherian scheme, and `IsOpenImmersion V.2.fromSpec`, whose
discrimination-tree keys do not match when the affine open is presented as the second component
of an element of `X.affineOpens`.

## References

* [Stacks Project, Tag 00KV](https://stacks.math.columbia.edu/tag/00KV)
* [Stacks Project, Tag 053R](https://stacks.math.columbia.edu/tag/053R)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- A chain of irreducible closed subsets of a closed set `V` properly contained in an irreducible
set `C` extends by one step, namely by `C` itself: every member of the chain is contained in `V`,
which is a proper closed subset of `C`. -/
public theorem succ_le_topologicalKrullDim_of_ssubset {T : Type*} [TopologicalSpace T]
    {V C : Set T} (hV : IsClosed V) (hCirr : IsIrreducible C) (hVC : V ⊂ C)
    (p : LTSeries (IrreducibleCloseds (↥V))) :
    ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (↥C) := by
  have hincC : Topology.IsInducing (Set.inclusion hVC.le) :=
    (Topology.IsEmbedding.inclusion hVC.le).isInducing
  have : IrreducibleSpace (↥C) := isIrreducible_iff_irreducibleSpace.mp hCirr
  let F : IrreducibleCloseds (↥V) → IrreducibleCloseds (↥C) :=
    IrreducibleCloseds.map (Set.inclusion hVC.le) hincC.continuous
  have hF : StrictMono F := IrreducibleCloseds.map_strictMono_of_isInducing hincC
  let top : IrreducibleCloseds (↥C) :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ (↥C), isClosed_univ⟩
  have hVset : IsClosed {x : ↥C | (x : T) ∈ V} := hV.preimage continuous_subtype_val
  obtain ⟨c, hcC, hcV⟩ := Set.exists_of_ssubset hVC
  have hlt : F p.last < top := by
    refine lt_of_le_of_ne (fun x _ => Set.mem_univ x) fun h => ?_
    have hc : (⟨c, hcC⟩ : ↥C) ∈ (F p.last : Set (↥C)) := by rw [h]; exact Set.mem_univ _
    have hsub : (F p.last : Set (↥C)) ⊆ {x : ↥C | (x : T) ∈ V} := by
      refine (IsClosed.closure_subset_iff hVset).mpr ?_
      rintro _ ⟨w, -, rfl⟩
      exact w.2
    exact hcV (hsub hc)
  have hq := Order.LTSeries.length_le_krullDim ((p.map F hF).snoc top hlt)
  have hlen : ((p.map F hF).snoc top hlt).length = p.length + 1 := by
    simp [RelSeries.snoc, RelSeries.append, RelSeries.singleton]
  rw [hlen] at hq
  simpa [topologicalKrullDim] using hq

/-- A closed subset properly contained in an irreducible set of dimension at most `n` has
dimension at most `n - 1`. This is how the second paragraph of the proof of Stacks 053R, which
pins the local dimension of every fibre, bounds the dimension of a component of the fibre of a
locally principal closed subscheme that is not a component of the fibre itself. -/
public theorem topologicalKrullDim_le_pred_of_ssubset {T : Type*} [TopologicalSpace T]
    {V C : Set T} (hV : IsClosed V) (hCirr : IsIrreducible C) (hVC : V ⊂ C) {n : ℕ}
    (hn : topologicalKrullDim (↥C) ≤ (n : WithBot ℕ∞)) :
    topologicalKrullDim (↥V) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  have h := (succ_le_topologicalKrullDim_of_ssubset hV hCirr hVC p).trans hn
  have h2 : ((p.length + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp h
  have h' : p.length + 1 ≤ n := by exact_mod_cast h2
  have h'' : ((p.length : ℕ) : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.le_sub_one_of_lt (by omega : p.length < n)
  exact WithBot.coe_le_coe.mpr h''

end
