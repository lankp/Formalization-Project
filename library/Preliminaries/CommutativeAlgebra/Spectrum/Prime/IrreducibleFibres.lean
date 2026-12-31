/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Prime/IrreducibleFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Specialization

/-!
# Irreducibility from irreducible fibres

Let `Spec R` be irreducible.

## Main results

* `irreducibleSpace_primeSpectrum_of_isOpenMap_comap`: `Spec S` is irreducible if `Spec S → Spec R`
  is open and its fibres over a dense set are irreducible.
* `irreducibleSpace_primeSpectrum_of_flat_finitePresentation`: the same for `S` flat and of finite
  presentation over `R`.

## References

* [Stacks Project, Tag 00I6](https://stacks.math.columbia.edu/tag/00I6)
-/

@[expose] public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `Y` is irreducible and `f : X → Y` is an open map whose topological fibres `{x // f x = y}`
are irreducible for `y` in a dense subset `D ⊆ Y`, then `X` is nonempty. -/
private lemma nonempty_of_dense_irreducible_fibres
    [IrreducibleSpace Y] (f : X → Y) (D : Set Y) (hD : Dense D)
    (hfib : ∀ y ∈ D, IrreducibleSpace {x : X // f x = y}) :
    Nonempty X :=
  let ⟨y, hy⟩ := hD.nonempty
  ⟨(hfib y hy).toNonempty.some.1⟩

/-- If `Y` is irreducible and `f : X → Y` is a continuous open map whose topological fibres are
irreducible for `y` in a dense subset, then `X` is preirreducible. -/
private lemma preirreducibleSpace_of_isOpenMap_dense_irreducible_fibres
    [IrreducibleSpace Y]
    (f : X → Y) (hf : IsOpenMap f)
    (D : Set Y) (hD : Dense D)
    (hfib : ∀ y ∈ D, IrreducibleSpace {x : X // f x = y}) :
    PreirreducibleSpace X := by
  refine ⟨fun U V hU hV ⟨xU, _, hxU⟩ ⟨xV, _, hxV⟩ ↦ ?_⟩
  obtain ⟨y, _, hyU, hyV⟩ := (IrreducibleSpace.isIrreducible_univ Y).isPreirreducible _ _
    (hf U hU) (hf V hV) ⟨f xU, trivial, xU, hxU, rfl⟩ ⟨f xV, trivial, xV, hxV, rfl⟩
  obtain ⟨y₀, ⟨⟨xU, hxU, hfxU⟩, ⟨xV, hxV, hfxV⟩⟩, hy₀D⟩ :=
    hD.inter_open_nonempty _ ((hf U hU).inter (hf V hV)) ⟨y, hyU, hyV⟩
  have := hfib y₀ hy₀D
  obtain ⟨⟨x₀, _⟩, _, hx₀U, hx₀V⟩ :=
    (IrreducibleSpace.isIrreducible_univ {x : X // f x = y₀}).isPreirreducible _ _
      (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      ⟨⟨xU, hfxU⟩, trivial, hxU⟩ ⟨⟨xV, hfxV⟩, trivial, hxV⟩
  exact ⟨x₀, trivial, hx₀U, hx₀V⟩

/-- Let `f : X → Y` be a continuous open map with `Y` irreducible. If the fibres over a dense subset
of `Y` are irreducible, then `X` is irreducible. See also [EGA, IV 2.3.5], [EGA, IV 4.4.2]. -/
theorem irreducibleSpace_of_isOpenMap_dense_irreducible_fibres
    [IrreducibleSpace Y]
    (f : X → Y) (hf : IsOpenMap f)
    (D : Set Y) (hD : Dense D)
    (hfib : ∀ y ∈ D, IrreducibleSpace {x : X // f x = y}) :
    IrreducibleSpace X :=
  have : Nonempty X := nonempty_of_dense_irreducible_fibres f D hD hfib
  have : PreirreducibleSpace X :=
    preirreducibleSpace_of_isOpenMap_dense_irreducible_fibres f hf D hD hfib
  ⟨inferInstance⟩

/-- If `Spec R` is irreducible, `Spec S → Spec R` is open and its fibres over a dense subset are
irreducible, then `Spec S` is irreducible. See also [EGA, IV 2.3.5], [EGA, IV 4.4.2]. -/
@[stacks 00I6 "general form"]
theorem irreducibleSpace_primeSpectrum_of_isOpenMap_comap
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IrreducibleSpace (PrimeSpectrum R)]
    (hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap R S)))
    (D : Set (PrimeSpectrum R)) (hD : Dense D)
    (hfib : ∀ p ∈ D,
      IrreducibleSpace
        {q : PrimeSpectrum S // PrimeSpectrum.comap (algebraMap R S) q = p}) :
    IrreducibleSpace (PrimeSpectrum S) :=
  irreducibleSpace_of_isOpenMap_dense_irreducible_fibres
    (PrimeSpectrum.comap (algebraMap R S)) hopen
    D hD hfib

/-- Let `R → S` be a flat ring map of finite presentation. If `Spec R` is irreducible and the
topological fibres of `Spec S → Spec R` are irreducible for `p` in a dense subset of `Spec R`, then
`Spec S` is irreducible. -/
@[stacks 00I6]
theorem irreducibleSpace_primeSpectrum_of_flat_finitePresentation
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IrreducibleSpace (PrimeSpectrum R)]
    [Module.Flat R S] [Algebra.FinitePresentation R S]
    (D : Set (PrimeSpectrum R)) (hD : Dense D)
    (hfib : ∀ p ∈ D,
      IrreducibleSpace
        {q : PrimeSpectrum S // PrimeSpectrum.comap (algebraMap R S) q = p}) :
    IrreducibleSpace (PrimeSpectrum S) :=
  irreducibleSpace_primeSpectrum_of_isOpenMap_comap R S
    (primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation R S)
    D hD hfib
