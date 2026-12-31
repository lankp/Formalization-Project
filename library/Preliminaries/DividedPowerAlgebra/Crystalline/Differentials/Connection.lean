/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Crystalline/Differentials/Connection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Connections, their extension to differential forms, and integrability

Let `A → B` be a map of commutative rings, let `π : Ω[B⁄A] → Ω` be a map of `B`-modules — in the
applications a surjection along which the de Rham differential descends, as in Tag 07HY — and let
`M` be a `B`-module.  A *connection* on `M` relative to `π` is an additive map
`∇ : M → M ⊗[B] Ω` subject to the Leibniz rule

`∇ (b • m) = b • ∇ m + m ⊗ π (d b)`,

where `d = KaehlerDifferential.D A B`.  A connection is additive but never `B`-linear, which is
why it is bundled as an `AddMonoidHom` together with its Leibniz property.

Once the de Rham differential descends to a family `dΩ : ⋀^p Ω → ⋀^{p+1} Ω`, a connection extends
in every degree to a map

`M ⊗[B] ⋀^p Ω → M ⊗[B] ⋀^{p+1} Ω`, `m ⊗ ω ↦ (∇ m) ∧ ω + m ⊗ dΩ ω`,

the wedge being taken on the `Ω`-factor of `∇ m` by left exterior multiplication.  The extension
exists because the displayed formula is balanced: the Leibniz rules for `∇` and for `dΩ` cancel
each other when a scalar `b : B` is moved across the tensor sign.  Since `dΩ` is `A`-linear and
not `B`-linear, the terms are viewed as `A`-modules by restriction of scalars along `A → B`,
matching `DCAG.DeRham.DifferentialDescent.TgtA`.

Finally, the connection is *integrable* when its composite with its own degree-one extension
vanishes.  This is the vanishing of the curvature, and it is exactly the hypothesis under which
the extensions form a complex.

## Main definitions

* `Crystalline.extendedConnection` — the canonical such extension.

## Main results

* `Crystalline.span_range_ιMulti_eq_top`, `Crystalline.span_range_smul_ιMulti_eq_top` — the wedges
  of a spanning family span the exterior powers, over the ring of scalars and already over a base
  ring of it.

## References

* [Stacks Project, Tag 07I0](https://stacks.math.columbia.edu/tag/07I0)
-/

@[expose] public section

namespace Crystalline

/-! ### Spanning sets of the exterior powers -/

section Span

/-- The wedges `D c₁ ∧ ⋯ ∧ D c_p` of values of a map `D : S → M` whose range spans `M` over `S`
span the `p`-th exterior power `⋀[S]^p M` over `S`. -/
public lemma span_range_ιMulti_eq_top {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (D : S → M) (hD : Submodule.span S (Set.range D) = ⊤) (p : ℕ) :
    Submodule.span S (Set.range fun c : Fin p → S ↦
      exteriorPower.ιMulti S p fun i ↦ D (c i)) = ⊤ := by
  have himg : exteriorPower.ιMulti S p '' {a : Fin p → M | Set.range a ⊆ Set.range D} =
      Set.range fun c : Fin p → S ↦ exteriorPower.ιMulti S p fun i ↦ D (c i) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      choose c hc using fun i ↦ ha (Set.mem_range_self i)
      exact ⟨c, congrArg _ (funext hc)⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨_, Set.range_subset_iff.2 fun i ↦ ⟨c i, rfl⟩, rfl⟩
  rw [← himg, exteriorPower.ιMulti_span_of_span S p M hD]

open Pointwise in
/-- The elements `c₀ · (D c₁ ∧ ⋯ ∧ D c_p)` span `⋀[S]^p M` already as a module over a base ring
`R` of `S`, not merely over `S`: they are `S • {D c₁ ∧ ⋯ ∧ D c_p}`, and multiplying an
`S`-spanning set by all of `S` produces an `R`-spanning set. -/
public lemma span_range_smul_ιMulti_eq_top {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (D : S → M) (hD : Submodule.span S (Set.range D) = ⊤) (p : ℕ) :
    Submodule.span R (Set.range fun c : Fin (p + 1) → S ↦
      c 0 • exteriorPower.ιMulti S p fun i ↦ D (c i.succ)) = ⊤ := by
  have hset : (Set.univ : Set S) • (Set.range fun c : Fin p → S ↦
        exteriorPower.ιMulti S p fun i ↦ D (c i)) =
      Set.range fun c : Fin (p + 1) → S ↦
        c 0 • exteriorPower.ιMulti S p fun i ↦ D (c i.succ) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, -, _, ⟨c, rfl⟩, rfl⟩
      exact ⟨Fin.cons x c, by simp⟩
    · rintro _ ⟨c, rfl⟩
      exact Set.smul_mem_smul (Set.mem_univ _) ⟨fun i ↦ c i.succ, rfl⟩
  rw [← hset, Submodule.span_smul_of_span_eq_top Submodule.span_univ,
    span_range_ιMulti_eq_top D hD, Submodule.restrictScalars_top]

end Span

end Crystalline

end
