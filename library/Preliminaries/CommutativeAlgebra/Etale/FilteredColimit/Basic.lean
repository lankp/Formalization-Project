/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/FilteredColimit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.CategoryTheory.WithTerminal.Lemmas
public import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Filtered.Grothendieck
import Mathlib.Tactic.ENatToNat
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.CategoryTheory.Limits.Shapes.Countable

public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.HenselianRetraction
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Filtered colimits of étale ring maps

An `R`-algebra is *ind-étale*, or *a filtered colimit of étale `R`-algebras*, when it is the
colimit of a filtered diagram of étale `R`-algebras. This file collects the permanence properties
of that class: it is stable under iterated filtered colimits, under base change and under
composition, it cancels on the left, and an ind-étale henselian local algebra is determined up to
a unique isomorphism by its residue field — which is what makes the henselization `R ↦ R^h` well
defined.

Ind-étaleness is not a predicate here, and no construction of any of the colimits is chosen.
`CategoryTheory.ObjectProperty.ind P Λ` says that `Λ` is presented as the colimit of a filtered
diagram of small index all of whose values satisfy `P`: a cocone with tip `Λ` together with the
assertion that it is colimiting, so the comparison map `colim Λᵢ → Λ` is the one induced by the
structure maps and not an unnamed isomorphism. Each result is stated with the spelling of `P` that
its dependents use — see the implementation notes.

Two of those spellings live in the category `Under (CommRingCat.of R)` of `R`-algebras, whose
objects are commutative rings `B` with a structure map `R ⟶ B` and whose morphisms are
`R`-algebra maps; for `X : Under (CommRingCat.of R)` the underlying ring map is
`X.hom.hom : R →+* X.right`.

## Main definitions

* `CommRingCat.etale`: being an étale ring map, as a morphism property on `CommRingCat`. Ind-étale
  is `CategoryTheory.MorphismProperty.ind` of it.

## Main results

* `filteredColimitEtale_baseChange`, `CommAlgCat.ind_etale_of_isPushout`: if `A` is ind-étale over
  `R`, then `R' ⊗[R] A` is ind-étale over `R'`.
* `CommRingCat.ind_etale_of_comp`, `CommAlgCat.ind_etale_of_comp`: for ring maps `R → A → B` with
  `A` and `B` ind-étale over `R`, `B` is ind-étale over `A`.
* `CommAlgCat.ind_etale_comp`: for `A → B → C` with `B` ind-étale over `A` and `C` ind-étale over
  `B`, `C` is ind-étale over `A`.
* `CommAlgCat.ind_etale_iff_ind_algebraMap`: an algebra is ind-étale exactly when its structure
  map is an ind-étale ring map.

## Implementation notes

The spelling of "`Λ` is a filtered colimit of étale `R`-algebras" varies with the dependents of
each result: `IsFilteredColimitOfEtaleUnder` and `IsFilteredColimitOfEtale` for the two colimit
statements, `ObjectProperty.ind (fun C : Under R ↦ C.hom.hom.Etale)` for
`CommRingCat.ind_etale_of_comp`, and `(CommAlgCat.etale R).ind` — the form Definition 04GQ and
every statement about henselizations use — for the statements about `Algebra` towers of types. The
equivalence `CategoryTheory.commAlgCatEquivUnder` transports between the last two, carrying
`CommAlgCat.etale A` to `fun D : Under _ ↦ D.hom.hom.Etale`;
`CommAlgCat.ind_etale_iff_ind_algebraMap` below is that transport, read against the morphism
property `CommRingCat.etale`, and `CommRingCat.ind_under_iff_exists_factorization` (Lemma 07C3) is
the factorization criterion all three arguments run through.

Lemmas 0BSH and 08HS are each stated twice and tagged jointly, because no dependent can use both
spellings. For 08HS the two are one rewrite apart. For 0BSH they are not: nothing here relates
`IsFilteredColimitOfEtale R A`, which presents `A` as a direct limit over a directed preorder with
a chosen `Algebra` structure on `Ring.DirectLimit`, to `(CommAlgCat.etale R).ind`, which presents
it as a filtered colimit in `CommAlgCat`. So `CommAlgCat.ind_etale_of_isPushout` is not derived
from `filteredColimitEtale_baseChange`, and does not use `directLimitTensorProductAlgEquiv`: it is
the stability of `CategoryTheory.MorphismProperty.ind` under cobase change, applied to
`CommRingCat.etale`, whose own stability under cobase change is Lemma 00U2.

Neither Mathlib nor this repository has a predicate `RingHom.IsIndEtale` or `Algebra.IsIndEtale`;
if one is introduced, `CommRingCat.ind_etale_of_comp` and `CommAlgCat.ind_etale_of_comp` become
`RingHom.IsIndEtale.of_comp` (the ind-analogue of `RingHom.Etale.of_comp`) and its `Algebra`
form, `CommAlgCat.ind_etale_of_isPushout` becomes `Algebra.IsIndEtale.of_isPushout` and
`CommAlgCat.ind_etale_comp` becomes `Algebra.IsIndEtale.comp`, with their hypotheses as instances.

`HenselianLocalRing.existsUnique_algEquiv_of_ind_etale` departs from the source's form: the source
concludes that there is a unique `R`-algebra *isomorphism* `S → S'` over `K`, whereas the
isomorphism `e` is characterised here by `p'.comp f = p ↔ f = e` among *all* `f : S →ₐ[R] S'`.
That is stronger in two ways — no other `R`-algebra map `S → S'` over `K` exists, and every such
map is an isomorphism — it is what Lemma 08HR gives, and the dependents (functoriality of the
henselization, 04GT, 05WP) need the map-level uniqueness.

The arguments use of the class of étale ring maps only that its members are of finite
presentation and that it is stable under base change and under composition, together with the
cancellation of Lemma 00U7 for `ind_etale_of_comp`, so they generalize to any class of ring maps
with those properties. Étale is the class the source names and the one this repository has the
API for, and an abstract version would have to carry the three properties as hypotheses, so no
class of ring maps is abstracted out.

No hypothesis of the composition statements is dead. For `ind_etale_of_comp`, in either
spelling: with
`R = A = ℤ` and `B = ℤ[X]` the hypothesis on `A` holds while that on `B` and the conclusion fail,
since `Ω` commutes with filtered colimits and `Ω_{ℤ[X]/ℤ} ≠ 0`; with `R = B = ℤ`, `A = ℤ[X]` and
`g : X ↦ 0` the hypothesis on `B` holds while that on `A` and the conclusion fail, an ind-étale
algebra being flat and `ℤ[X] → ℤ` not. The same two witnesses serve `ind_etale_comp`. For
`existsUnique_algEquiv_of_ind_etale`: dropping `HenselianLocalRing S` fails for `S = R` and
`S' = R^h` with `R` local and not henselian; dropping ind-étaleness of `S` fails for `R = ℚ`,
`S = ℚ⟦t⟧`, `S' = K = ℚ`; dropping surjectivity of `p` fails for `R = S = ℚ` and `S' = K = ℚ̄`.

## References

* [StacksProject 0BSJ](https://stacks.math.columbia.edu/tag/0BSJ)
* [StacksProject 0BSH](https://stacks.math.columbia.edu/tag/0BSH)
* [StacksProject 08HS](https://stacks.math.columbia.edu/tag/08HS)
* [StacksProject 08HT](https://stacks.math.columbia.edu/tag/08HT)
* [StacksProject 0BSI](https://stacks.math.columbia.edu/tag/0BSI)
-/

@[expose] public section

open CategoryTheory

/-! ### Rectification: a strict fibration from the per-stage presentations

Write `A = colim_{j : J} A_j` with `J` filtered, and present each `A_j = colim_{x : Idx j} F^j_x`
with `Idx j` small filtered and every `F^j_x` étale over `R`. The classical argument forms the
total index category of pairs `(j, x)`, with the all-étale diagram `(j, x) ↦ F^j_x`, and
identifies its colimit with `A`. Both the filteredness of that category and the identification
rest on an étale algebra being of finite presentation, hence a finitely presentable object of
`Under R`: a map out of one into a filtered colimit factors through a stage, and two maps that
agree in the colimit agree at a later stage.

The transition data `Idx j ⥤ Idx j'` that the factorization supplies is determined only up to a
later stage, so it is lax, whereas a `Grothendieck` construction needs a strict functor
`J ⥤ Cat`. Strictness is bought by carrying a *global* type of stages `Stage J Idx = Σ j', Idx j'`:
the fibre `SliceFibObj G Fib j` has objects a stage `s` together with a map
`p : F_s ⟶ G.obj j`, and the transition along `f : j ⟶ j'` is post-composition
`⟨s, p⟩ ↦ ⟨s, p ≫ G.map f⟩`, strictly functorial by `G.map_id` and `G.map_comp`. It leaves the
stage fixed, so the cocycle of the total diagram `sliceD` is trivial, and the fibre stays in
`Type 0` because a stage is a small index rather than a large étale algebra. Each fibre is
filtered because `sliceEmb`, the embedding `x ↦ ⟨⟨j, x⟩, p^j_x⟩` of the given filtered `Idx j`,
is final.

The comparison `fiberwiseColimit (sliceD G Fib) ≅ G` has to be produced together with its
naturality rather than assembled from objectwise isomorphisms, since objectwise-isomorphic
functors need not be naturally isomorphic: for `R = ℤ`, `J = Fin 2`, `Φ = const (Discrete PUnit)`,
`D = const` and `G.map (0 ⟶ 1) = aeval 0` there is an objectwise family admitting no natural
isomorphism. Here naturality is immediate, the transition being post-composition by `G.map f`.
-/

/-! ### Base change

If `A = colim_i G i` is a filtered colimit of étale `R`-algebras and `R → R'` is a ring map, then
`R' ⊗[R] A` is a filtered colimit of étale `R'`-algebras: the base changed system `R' ⊗[R] G i` is
again directed, its members are étale over `R'` because étale ring maps are stable under base
change (Stacks 00U2), and its colimit is `R' ⊗[R] A`.

That last identification is `directLimitTensorProductAlgEquiv` below, where the two maps are
exhibited and compared on generators, `Ring.DirectLimit` being a quotient of a free commutative
ring rather than a categorical colimit; see its docstring.
-/

universe u

/-! ### Left cancellation for ind-étale ring maps

Write `A = colim Aᵢ` and `B = colim Bⱼ` with `Aᵢ`, `Bⱼ` étale over `R`. Each `Aᵢ → B` factors
through some `Bⱼ` because `R → Aᵢ` is of finite presentation, and such a factorization
`Aᵢ → Bⱼ` is itself étale because `R → Aᵢ` is étale and `R → Bⱼ` is (Lemma 00U7). Base changing
along `Aᵢ → A` makes `A → A ⊗_{Aᵢ} Bⱼ` étale, and `colim A ⊗_{Aᵢ} Bⱼ = A ⊗_A B = B` over the
directed system of pairs `(i, j)` together with a factorization `Aᵢ → Bⱼ → B`, because tensor
products commute with colimits.
-/

section

open Limits TensorProduct

/-- Étale algebras are of finite presentation. -/
private lemma etale_le_finitePresentation (R : CommRingCat.{u}) :
    (fun C : Under R ↦ C.hom.hom.Etale) ≤ fun C : Under R ↦ C.hom.hom.FinitePresentation :=
  fun _ h ↦ (RingHom.Etale.iff_flat_and_formallyUnramified.mp h).2.2

/-- The sum of the monomials built from lifts `c d` along `φ : S →+* T` of the coefficients of
`p : MvPolynomial σ T` maps to `p`; so a polynomial whose coefficients all lift along `φ` is
itself the image of a polynomial over `S`. -/
private lemma map_sum_monomial_eq {S T σ : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    (p : MvPolynomial σ T) (c : {d // d ∈ p.support} → S)
    (hc : ∀ d, φ (c d) = p.coeff d.1) :
    MvPolynomial.map φ (∑ d ∈ p.support.attach, MvPolynomial.monomial d.1 (c d)) = p := by
  refine Eq.trans ?_ (MvPolynomial.as_sum p).symm
  rw [map_sum, ← Finset.sum_attach p.support
    fun d ↦ MvPolynomial.monomial d (p.coeff d)]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [MvPolynomial.map_monomial, hc d]

/-- A finite family of elements of an `R`-algebra `Λ` with the factorization property of Lemma
07C3 is, all at once, the image of a family of elements of a single member of the family: apply
the factorization to the polynomial algebra on the family. -/
private lemma exists_lift {R : CommRingCat.{u}} {Λ : Under R} {E : ObjectProperty (Under R)}
    (hΛ : ∀ P : Under R, P.hom.hom.FinitePresentation → ∀ φ : P ⟶ Λ,
      ∃ (X : Under R) (a : P ⟶ X) (b : X ⟶ Λ), a ≫ b = φ ∧ E X)
    {ι : Type u} [Finite ι] (a : ι → Λ.right) :
    ∃ (X : Under R) (b : X ⟶ Λ) (c : ι → X.right), E X ∧ ∀ t, b.right.hom (c t) = a t := by
  classical
  have hP : (MvPolynomial.C (σ := ι) (R := R)).FinitePresentation := by
    rw [← MvPolynomial.algebraMap_eq, RingHom.finitePresentation_algebraMap]
    exact Algebra.FinitePresentation.mvPolynomial R R ι
  obtain ⟨X, p, b, hp, hX⟩ := hΛ
    (Under.mk (CommRingCat.ofHom (MvPolynomial.C (σ := ι) (R := R)))) hP
    (Under.homMk (CommRingCat.ofHom (MvPolynomial.eval₂Hom Λ.hom.hom a)) (by ext x; simp))
  refine ⟨X, b, fun t ↦ p.right.hom (MvPolynomial.X t), hX, fun t ↦ ?_⟩
  simpa using congrArg (fun (φ : _ ⟶ Λ) ↦ φ.right.hom (MvPolynomial.X t)) hp

namespace CommRingCat

/-- **A filtered colimit of étale algebras over a filtered colimit of étale algebras.** Let
`R → A → B` be ring maps. If `A` and `B` are filtered colimits of étale `R`-algebras, then `B` is
a filtered colimit of étale `A`-algebras. -/
@[stacks 08HS "\"`Λ` is a filtered colimit of étale `R`-algebras\" is
`ObjectProperty.ind.{u} (fun C : Under R ↦ C.hom.hom.Etale) Λ`, as in Lemma `07C3`; the source's
`R`-algebra map `A → B` is a map `g` together with the composite `f ≫ g` as the `R`-algebra
structure of `B`, so the triangle commutes by construction. See the module docstring.",
  stacks 097M]
theorem ind_etale_of_comp {R A B : CommRingCat.{u}} (f : R ⟶ A) (g : A ⟶ B)
    (hf : ObjectProperty.ind.{u} (fun C : Under R ↦ C.hom.hom.Etale) (Under.mk f))
    (hfg : ObjectProperty.ind.{u} (fun C : Under R ↦ C.hom.hom.Etale) (Under.mk (f ≫ g))) :
    ObjectProperty.ind.{u} (fun C : Under A ↦ C.hom.hom.Etale) (Under.mk g) := by
  classical
  rw [CommRingCat.ind_under_iff_exists_factorization (Under.mk f)
    (etale_le_finitePresentation R)] at hf
  rw [CommRingCat.ind_under_iff_exists_factorization (Under.mk (f ≫ g))
    (etale_le_finitePresentation R)] at hfg
  rw [CommRingCat.ind_under_iff_exists_factorization (Under.mk g)
    (etale_le_finitePresentation A)]
  intro C hC ψ
  let : Algebra A C.right := C.hom.hom.toAlgebra
  obtain ⟨n, hn⟩ := hC
  obtain ⟨π, hπC, hπs, s, hs⟩ :
      ∃ π : MvPolynomial (Fin n) A →+* C.right,
        π.comp MvPolynomial.C = C.hom.hom ∧ Function.Surjective π ∧
          ∃ s : Finset (MvPolynomial (Fin n) A), Ideal.span ↑s = RingHom.ker π := by
    obtain ⟨p, h₁, h₂⟩ := hn
    exact ⟨p.toRingHom, by
      simpa [MvPolynomial.algebraMap_eq, RingHom.algebraMap_toAlgebra] using p.comp_algebraMap,
      h₁, h₂⟩
  obtain ⟨X, b, c, hX, hc⟩ := exists_lift hf
    (ι := Σ p : {p // p ∈ s}, {d // d ∈ (p : MvPolynomial (Fin n) A).support})
    (fun z ↦ (z.1.1 : MvPolynomial (Fin n) A).coeff z.2.1)
  have hbX : ∀ x : R, b.right.hom (X.hom.hom x) = f.hom x := fun x ↦
    congr($(Under.w b).hom x)
  have hXfp : X.hom.hom.FinitePresentation := etale_le_finitePresentation R X hX
  set P : {p // p ∈ s} → MvPolynomial (Fin n) X.right := fun p ↦
    ∑ d ∈ (p : MvPolynomial (Fin n) A).support.attach,
      MvPolynomial.monomial d.1 (c ⟨p, d⟩)
  have hP : ∀ p, MvPolynomial.map b.right.hom (P p) = (p : MvPolynomial (Fin n) A) :=
    fun p ↦ map_sum_monomial_eq _ _ _ fun d ↦ hc ⟨p, d⟩
  set I : Ideal (MvPolynomial (Fin n) X.right) := Ideal.span (Set.range P) with hIdef
  have hI : I.FG := ⟨Finset.univ.image P, by
    rw [hIdef, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  set q : X.right →+* MvPolynomial (Fin n) X.right ⧸ I :=
    (Ideal.Quotient.mk I).comp MvPolynomial.C with hqdef
  have hqalg : q = algebraMap X.right (MvPolynomial (Fin n) X.right ⧸ I) := rfl
  have hqfp : q.FinitePresentation := by
    have : Algebra.FinitePresentation X.right (MvPolynomial (Fin n) X.right ⧸ I) :=
      Algebra.FinitePresentation.quotient hI
    rwa [hqalg, RingHom.finitePresentation_algebraMap]
  set bvals : Fin n → B := fun t ↦ ψ.right.hom (π (MvPolynomial.X t)) with hbvals
  have hρ : (MvPolynomial.eval₂Hom g.hom bvals : MvPolynomial (Fin n) A →+* B) =
      ψ.right.hom.comp π := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun t ↦ by simp [hbvals])
    have : π (MvPolynomial.C r) = C.hom.hom r := congr($hπC r)
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp,
      Function.comp_apply, this]
    exact (congr($(Under.w ψ).hom r)).symm
  set φB : MvPolynomial (Fin n) X.right →+* B :=
    MvPolynomial.eval₂Hom (g.hom.comp b.right.hom) bvals with hφBdef
  have hφB : ∀ z ∈ I, φB z = 0 := by
    have hsub : I ≤ RingHom.ker φB := by
      rw [hIdef, Ideal.span_le]
      rintro - ⟨p, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, hφBdef, MvPolynomial.coe_eval₂Hom]
      rw [← MvPolynomial.eval₂_map, hP p, ← MvPolynomial.coe_eval₂Hom, hρ]
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [show π (p : MvPolynomial (Fin n) A) = 0 from
        RingHom.mem_ker.1 (hs.le (Ideal.subset_span p.2)), map_zero]
    exact fun z hz ↦ RingHom.mem_ker.1 (hsub hz)
  have hlift : ∀ x : R, Ideal.Quotient.lift I φB hφB (q (X.hom.hom x)) = g.hom (f.hom x) := by
    intro x
    rw [hqdef]
    change φB (MvPolynomial.C (X.hom.hom x)) = g.hom (f.hom x)
    rw [hφBdef]
    simp [hbX x]
  obtain ⟨Y, u, v, huv, hY⟩ := hfg (Under.mk (X.hom ≫ CommRingCat.ofHom q))
    (by simpa using hqfp.comp hXfp)
    (Under.homMk (CommRingCat.ofHom (Ideal.Quotient.lift I φB hφB)) (by ext x; exact hlift x))
  set j : X.right →+* Y.right := u.right.hom.comp q with hjdef
  have huv' : ∀ z, v.right.hom (u.right.hom z) = Ideal.Quotient.lift I φB hφB z := fun z ↦ by
    simpa using congr($(huv).right.hom z)
  have hjY : ∀ x, j (X.hom.hom x) = Y.hom.hom x := fun x ↦ by
    simpa [hjdef] using congr($(Under.w u).hom x)
  have hjE : j.Etale := by
    refine RingHom.Etale.of_comp (RingHom.Etale.formallyUnramified _ hX)
      (RingHom.FiniteType.of_finitePresentation hXfp) ?_
    rw [show j.comp X.hom.hom = Y.hom.hom from RingHom.ext hjY]
    exact hY
  let : Algebra X.right A := b.right.hom.toAlgebra
  let : Algebra X.right Y.right := j.toAlgebra
  let : Algebra A B := g.hom.toAlgebra
  let : Algebra X.right B := (g.hom.comp b.right.hom).toAlgebra
  have : IsScalarTower X.right A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale X.right Y.right := hjE
  have hfY : ∀ r : X.right, v.right.hom (algebraMap X.right Y.right r) =
      algebraMap X.right B r := by
    intro r
    rw [show algebraMap X.right Y.right r = u.right.hom (q r) from rfl, huv']
    simp [hqdef, hφBdef, RingHom.algebraMap_toAlgebra]
  set fY : Y.right →ₐ[X.right] B := { v.right.hom with commutes' := hfY } with hfYdef
  set vAlg : A ⊗[X.right] Y.right →ₐ[A] B :=
    Algebra.TensorProduct.lift (Algebra.ofId A B) fY (fun _ _ ↦ Commute.all _ _) with hvAlg
  set θ : MvPolynomial (Fin n) A →+* A ⊗[X.right] Y.right :=
    MvPolynomial.eval₂Hom (algebraMap A (A ⊗[X.right] Y.right))
      (fun t ↦ Algebra.TensorProduct.includeRight
        (u.right.hom (Ideal.Quotient.mk I (MvPolynomial.X t)))) with hθdef
  have hθker : RingHom.ker π ≤ RingHom.ker θ := by
    rw [← hs, Ideal.span_le]
    intro z hz
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    have h1 : (algebraMap A (A ⊗[X.right] Y.right)).comp b.right.hom =
        (Algebra.TensorProduct.includeRight :
          Y.right →ₐ[X.right] A ⊗[X.right] Y.right).toRingHom.comp j := by
      refine RingHom.ext fun x ↦ ?_
      change algebraMap A (A ⊗[X.right] Y.right) (algebraMap X.right A x) =
        Algebra.TensorProduct.includeRight (algebraMap X.right Y.right x)
      rw [← IsScalarTower.algebraMap_apply X.right A (A ⊗[X.right] Y.right)]
      exact ((Algebra.TensorProduct.includeRight
        (R := X.right) (A := A) (B := Y.right)).commutes x).symm
    have h3 : ∀ p : {p // p ∈ s}, θ (p : MvPolynomial (Fin n) A) = 0 := by
      intro p
      rw [hθdef, MvPolynomial.coe_eval₂Hom, ← hP p, MvPolynomial.eval₂_map, h1]
      rw [show (fun t ↦ Algebra.TensorProduct.includeRight
            (u.right.hom (Ideal.Quotient.mk I (MvPolynomial.X t)))) =
          fun t ↦ (Algebra.TensorProduct.includeRight :
            Y.right →ₐ[X.right] A ⊗[X.right] Y.right).toRingHom
            (u.right.hom (Ideal.Quotient.mk I (MvPolynomial.X t))) from rfl,
        ← MvPolynomial.hom_eval₂]
      have h4 : MvPolynomial.eval₂ j
          (fun t ↦ u.right.hom (Ideal.Quotient.mk I (MvPolynomial.X t))) (P p) = 0 := by
        rw [show (fun t ↦ u.right.hom (Ideal.Quotient.mk I (MvPolynomial.X t))) =
            fun t ↦ u.right.hom (Ideal.Quotient.mk I (MvPolynomial.X t)) from rfl,
          ← MvPolynomial.hom_eval₂]
        have h5 : MvPolynomial.eval₂ q (fun t ↦ Ideal.Quotient.mk I (MvPolynomial.X t)) (P p) =
            Ideal.Quotient.mk I (P p) := by
          have : (MvPolynomial.eval₂Hom q fun t ↦ Ideal.Quotient.mk I (MvPolynomial.X t)) =
              (Ideal.Quotient.mk I : MvPolynomial (Fin n) X.right →+* _) :=
            MvPolynomial.ringHom_ext (fun r ↦ by simp [hqdef]) (fun t ↦ by simp)
          exact congr($this (P p))
        have hPI : P p ∈ I := by
          rw [hIdef]; exact Ideal.subset_span (Set.mem_range_self p)
        rw [h5, Ideal.Quotient.eq_zero_iff_mem.2 hPI, map_zero]
      rw [h4]
      simp
    exact h3 ⟨z, hz⟩
  set uD : C.right →+* A ⊗[X.right] Y.right := RingHom.liftOfSurjective π hπs ⟨θ, hθker⟩
  have huDπ : ∀ y, uD (π y) = θ y := fun y ↦
    RingHom.liftOfSurjective_comp_apply π hπs ⟨θ, hθker⟩ y
  refine ⟨Under.mk (CommRingCat.ofHom (algebraMap A (A ⊗[X.right] Y.right))),
    Under.homMk (CommRingCat.ofHom uD) ?_,
    Under.homMk (CommRingCat.ofHom vAlg.toRingHom) ?_, ?_, ?_⟩
  · ext a
    have : C.hom.hom a = π (MvPolynomial.C a) := (congr($hπC a)).symm
    simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom, Under.mk_hom, this, huDπ, hθdef,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  · ext x
    simp [RingHom.algebraMap_toAlgebra]
  · refine Under.UnderMorphism.ext ?_
    ext x
    obtain ⟨y, rfl⟩ := hπs x
    have key : vAlg.toRingHom.comp θ = ψ.right.hom.comp π := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun t ↦ ?_)
      · have h6 := congr($hρ (MvPolynomial.C r))
        simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp,
          Function.comp_apply] at h6
        simp only [RingHom.coe_comp, Function.comp_apply, hθdef, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [vAlg.commutes r, RingHom.algebraMap_toAlgebra]
        exact h6
      · simp only [RingHom.coe_comp, Function.comp_apply, hθdef, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hvAlg]
        rw [show (Algebra.TensorProduct.lift (Algebra.ofId A B) fY
            (fun _ _ ↦ Commute.all _ _)) (Algebra.TensorProduct.includeRight
              (u.right.hom (Ideal.Quotient.mk I (MvPolynomial.X t)))) =
            fY (u.right.hom (Ideal.Quotient.mk I (MvPolynomial.X t))) from
          congr($(Algebra.TensorProduct.lift_comp_includeRight (Algebra.ofId A B) fY
            (fun _ _ ↦ Commute.all _ _)) _), hfYdef]
        simp only [AlgHom.coe_mk]
        rw [huv']
        simp [hφBdef, hbvals]
    have h7 := congr($key y)
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h7
    simpa [huDπ y] using h7
  · change (algebraMap A (A ⊗[X.right] Y.right)).Etale
    exact RingHom.etale_algebraMap.2 (Algebra.Etale.baseChange X.right Y.right A)

end CommRingCat

end

/-! ### Uniqueness of the henselization

Lemma 08HR produces, for an ind-étale `R`-algebra `A`, a prime `q` of `A` over `𝔪_S ∩ R` and a
`κ(𝔪_S ∩ R)`-algebra map `τ : κ(q) → κ(𝔪_S)`, a unique `R`-algebra map `A → S` cutting out `q`
and inducing `τ`. Taking `q = ker p` and for `τ` the composite `κ(ker p) ≅ K ≅ κ(𝔪_{S'})`
translates that datum into the single condition `p' ∘ f = p`, so 08HR already says that `f`
exists and is unique. Reading the same statement in the other direction gives `g : S' → S` over
`K`, and `g ∘ f`, `id_S` are two `R`-algebra maps `S → S` over `K`, hence equal; likewise
`f ∘ g = id_{S'}`.
-/

section

universe v w

open IsLocalRing DCAG.Henselian.EtaleLifting

/-- A surjection `f : S → K` from a local ring onto a field inverts to a ring map
`β : K →+* κ(S)` with `β ∘ f = residue S`; that is, `f` identifies `K` with the residue field of
`S`. It is the inverse of the isomorphism `IsLocalRing.ResidueField.lift f`. -/
private theorem exists_ringHom_comp_eq_residue {S K : Type*} [CommRing S] [IsLocalRing S] [Field K]
    (f : S →+* K) (hf : Function.Surjective f) :
    ∃ β : K →+* ResidueField S, β.comp f = residue S := by
  have _ : IsLocalHom f := hf.isLocalHom f
  have hbij : Function.Bijective (ResidueField.lift f) :=
    ⟨(ResidueField.lift f).injective,
      .of_comp (g := residue S) (by simpa [Function.comp_def] using hf)⟩
  refine ⟨((RingEquiv.ofBijective _ hbij).symm : K →+* ResidueField S), RingHom.ext fun x => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
  exact (RingEquiv.ofBijective (ResidueField.lift f) hbij).symm_apply_eq.mpr
    (ResidueField.lift_residue_apply f x).symm

/-- A ring map `p : A → K` to a field factors through the residue field at its kernel: there is
`α : κ(ker p) →+* K` with `α ∘ (A → κ(ker p)) = p`. -/
private theorem exists_ringHom_comp_algebraMap_eq {A K : Type*} [CommRing A] [Field K]
    (p : A →+* K) [(RingHom.ker p).IsPrime] :
    ∃ α : (RingHom.ker p).ResidueField →+* K,
      α.comp (algebraMap A (RingHom.ker p).ResidueField) = p := by
  have h : (RingHom.ker p).primeCompl ≤ Submonoid.comap p (IsUnit.submonoid K) := fun x hx => by
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero]
    simpa [RingHom.mem_ker] using (hx : x ∉ RingHom.ker p)
  exact ⟨Ideal.ResidueField.lift _ p le_rfl h,
    RingHom.ext (Ideal.ResidueField.lift_algebraMap _ p le_rfl h)⟩

/-- The comap condition of 08HR's residue datum is implied by the residue-map condition: if
`f : A → S` induces `τ` on residue fields at a prime `q`, then `q = f⁻¹(𝔪_S)`, because `τ` is a
map of fields, hence injective. -/
private theorem comap_maximalIdeal_eq_of_inducesResidueMap {A S : Type*} [CommRing A] [CommRing S]
    [IsLocalRing S] {q : Ideal A} [q.IsPrime] {f : A →+* S} {τ : q.ResidueField →+* ResidueField S}
    (h : InducesResidueMap q f τ) : q = (maximalIdeal S).comap f :=
  calc q = RingHom.ker (algebraMap A q.ResidueField) := (Ideal.ker_algebraMap_residueField q).symm
    _ = RingHom.ker (τ.comp (algebraMap A q.ResidueField)) :=
        (RingHom.ker_comp_of_injective _ τ.injective).symm
    _ = RingHom.ker ((residue S).comp f) := by rw [h]
    _ = (maximalIdeal S).comap f := by rw [← RingHom.comap_ker, ker_residue]

/-- **08HR's residue datum in terms of a surjection onto a field.** Let `p : A →ₐ[R] K` be an
`R`-algebra map to a field, let `S` be a local `R`-algebra and let `p' : S →ₐ[R] K` be a
surjection, so that `K` is the residue field of `S`; assume the prime `ker p` of `A` lies over
`𝔪_S ∩ R`. Then the composite `κ(ker p) ≅ K ≅ κ(𝔪_S)` is a residue datum `τ` for 08HR at
`ker p`, and an `R`-algebra map `f : A → S` cuts out `ker p` and induces `τ` if and only if
`p' ∘ f = p`. -/
private theorem exists_residueDatum {R A : Type u} {S : Type v} {K : Type w} [CommRing R]
    [CommRing A] [CommRing S] [Field K] [Algebra R A] [Algebra R S] [Algebra R K] [IsLocalRing S]
    (p : A →ₐ[R] K) (p' : S →ₐ[R] K) (hp' : Function.Surjective p')
    [(RingHom.ker (p : A →+* K)).IsPrime]
    (hpq : (maximalIdeal S).comap (algebraMap R S)
      = (RingHom.ker (p : A →+* K)).comap (algebraMap R A)) :
    ∃ τ : (RingHom.ker (p : A →+* K)).ResidueField →+* ResidueField S,
      τ.comp (residueFieldMapFib ((maximalIdeal S).comap (algebraMap R S))
          (RingHom.ker (p : A →+* K)) hpq)
          = residueFieldMapBase ((maximalIdeal S).comap (algebraMap R S)) rfl ∧
        ∀ f : A →ₐ[R] S, (RingHom.ker (p : A →+* K) = (maximalIdeal S).comap (f : A →+* S) ∧
          InducesResidueMap (RingHom.ker (p : A →+* K)) (f : A →+* S) τ) ↔ p'.comp f = p := by
  obtain ⟨β, hβ⟩ := exists_ringHom_comp_eq_residue (p' : S →+* K) hp'
  obtain ⟨α, hα⟩ := exists_ringHom_comp_algebraMap_eq (p : A →+* K)
  have hβapp : ∀ x : S, β (p' x) = residue S x := fun x => RingHom.congr_fun hβ x
  have hαapp : ∀ a : A, α (algebraMap A (RingHom.ker (p : A →+* K)).ResidueField a) = p a :=
    fun a => RingHom.congr_fun hα a
  refine ⟨β.comp α, Ideal.ResidueField.ringHom_ext (RingHom.ext fun r => ?_), fun f => ?_⟩
  · simp only [RingHom.comp_apply, residueFieldMapFib_algebraMap,
      residueFieldMapBase_algebraMap]
    rw [hαapp, p.commutes, ← p'.commutes, hβapp]
  · rw [and_iff_right_of_imp comap_maximalIdeal_eq_of_inducesResidueMap]
    refine (RingHom.ext_iff.trans <| forall_congr' fun a => ?_).trans AlgHom.ext_iff.symm
    simp only [RingHom.comp_apply, AlgHom.comp_apply, AlgHom.coe_toRingHom, hαapp, ← hβapp]
    exact β.injective.eq_iff.trans eq_comm

/-- **Lemma 08HR in terms of a surjection onto the residue field.** Let `A` be a filtered colimit
of étale `R`-algebras, let `S` be a henselian local `R`-algebra and let `p' : S → K` be a
surjection of `R`-algebras onto a field `K`, so that `K` is the residue field of `S`. Then for
every `R`-algebra map `p : A → K` there is exactly one `R`-algebra map `f : A → S` with
`p' ∘ f = p`.

Neither `A` local nor `p` surjective is assumed; specialising to `A` henselian local and `p`
surjective and reading the conclusion in all four directions is what proves Stacks 08HT. -/
@[ega "IV 18.6.2" "more general"]
theorem HenselianLocalRing.existsUnique_algHom_comp_of_ind_etale {R : Type u} [CommRing R]
    {A : Type u} [CommRing A] [Algebra R A] {S : Type v} [CommRing S] [Algebra R S]
    [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R A))
    {K : Type w} [Field K] [Algebra R K] (p : A →ₐ[R] K) (p' : S →ₐ[R] K)
    (hp' : Function.Surjective p') :
    ∃! f : A →ₐ[R] S, p'.comp f = p := by
  have : (RingHom.ker (p : A →+* K)).IsPrime := RingHom.ker_isPrime _
  have hpq : (maximalIdeal S).comap (algebraMap R S)
      = (RingHom.ker (p : A →+* K)).comap (algebraMap R A) := by
    rw [← ker_eq_maximalIdeal (p' : S →+* K) hp', RingHom.comap_ker, RingHom.comap_ker,
      AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]
  obtain ⟨τ, hτ, hiff⟩ := exists_residueDatum p p' hp' hpq
  have hAU : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R (ULift.{u} A)) :=
    ((CommAlgCat.etale.{u} R).ind.{u}).prop_of_iso
      (CommAlgCat.isoMk (ULift.algEquiv (R := R) (A := A)).symm) hA
  exact ⟨DCAG.Henselian.EtaleLifting.algHom hAU _ rfl _ hpq τ hτ,
    (hiff _).mp (DCAG.Henselian.EtaleLifting.algHom_spec hAU _ rfl _ hpq τ hτ),
    fun g hg => DCAG.Henselian.EtaleLifting.algHom_unique hAU _ rfl _ hpq τ hτ g ((hiff g).mpr
      hg)⟩

end

/-! ### Ind-étale ring maps as a morphism property

Étale ring maps form a morphism property `CommRingCat.etale` on `CommRingCat`, stable under
composition and under cobase change, and being a filtered colimit of étale `R`-algebras is being
an ind-étale ring map for that property: `CommAlgCat.ind_etale_iff_ind_algebraMap` below, the
transport along the equivalence `CategoryTheory.commAlgCatEquivUnder`. That makes Mathlib's API
for `CategoryTheory.MorphismProperty.ind` available for the spelling of ind-étaleness the
henselization results take as a hypothesis, and reduces cobase change (Lemma 0BSH) to the
stability of `MorphismProperty.ind` under cobase change and cancellation (Lemma 08HS) to
`CommRingCat.ind_etale_of_comp`.

Composition (Lemma 0BSI) is the one that needs an argument. By the criterion of Lemma 07C3 it is
enough to factor every `A`-algebra map `P → C` with `P` of finite presentation over `A` through an
étale `A`-algebra. Write `B = colim_{i ∈ I} Bᵢ` with `Bᵢ` étale over `A` and `C = colim_{j ∈ J} Cⱼ`
with `Cⱼ` étale over `B`. As `P` is of finite presentation over `A`, the map `P → C` factors
through some `Cⱼ`. As `Cⱼ` is étale over `B = colim Bᵢ`, it is the base change `B ⊗_{Bᵢ} C'ⱼ` of an
étale `Bᵢ`-algebra `C'ⱼ` for some `i ∈ I` (item (9) of Lemma 00U2, `exists_isPushout_etale`
below); hence `Cⱼ = colim_{i' ≥ i} B_{i'} ⊗_{Bᵢ} C'ⱼ` and `P → Cⱼ` factors through
`C' = B_{i'} ⊗_{Bᵢ} C'ⱼ` for some `i' ≥ i`. Finally `C'` is étale over `A`, because étale ring
maps are stable under base change and under composition, so 07C3 applies.
-/

section

open Limits TensorProduct

namespace CommRingCat

/-- The morphism property of étale ring maps. -/
def etale : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty fun f ↦ f.Etale

/-- The class of étale ring maps respects isomorphisms. -/
instance : (etale.{u}).RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

/-- A composite of étale ring maps is étale. -/
instance : (etale.{u}).IsStableUnderComposition where
  comp_mem _ _ hf hg := RingHom.Etale.stableUnderComposition _ _ hf hg

/-- Étale ring maps are stable under cobase change. -/
instance : (etale.{u}).IsStableUnderCobaseChange := by
  rw [etale, RingHom.isStableUnderCobaseChange_toMorphismProperty_iff]
  exact RingHom.Etale.isStableUnderBaseChange

end CommRingCat

/-- `etale_le_finitePresentation` in the `MorphismProperty.underObj` spelling, which is the one
`CommRingCat.ind_under_iff_exists_factorization` rewrites with in `ind_comp`. -/
private lemma etale_underObj_le_finitePresentation {X : CommRingCat.{u}} :
    (CommRingCat.etale.{u}).underObj (X := X) ≤
      fun D : Under X ↦ D.hom.hom.FinitePresentation :=
  etale_le_finitePresentation X

/-- A ring of finite presentation over `ℤ` is a finitely presentable object of `CommRingCat`.

This is Mathlib's `CommRingCat.isFinitelyPresentable_under` read at the initial object: `ULift ℤ`
is initial in `CommRingCat`, so `Under (CommRingCat.of (ULift ℤ))` is `CommRingCat` itself, and a
ring of finite presentation over `ℤ` is a finitely presented algebra over `ULift ℤ`. -/
lemma isFinitelyPresentable_of_finitePresentation (R : CommRingCat.{u})
    (h : Algebra.FinitePresentation ℤ R) : IsFinitelyPresentable.{u} R := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have hfp : (CommRingCat.isInitial.to R).hom.FinitePresentation := by
    rw [CommRingCat.isInitial.hom_ext (CommRingCat.isInitial.to R)
      (CommRingCat.ofHom ((algebraMap ℤ R).comp ULift.ringEquiv.toRingHom)),
      CommRingCat.hom_ofHom]
    exact (RingHom.finitePresentation_algebraMap.mpr h).comp
      (.of_bijective ULift.ringEquiv.bijective)
  have : IsFinitelyPresentable.{u} (Under.mk (CommRingCat.isInitial.to R)) :=
    CommRingCat.isFinitelyPresentable_under _ _ hfp
  have : (Under.forget (CommRingCat.of (ULift.{u} ℤ))).IsEquivalence := by
    rw [← Under.equivalenceOfIsInitial_functor CommRingCat.isInitial]
    infer_instance
  exact isCardinalPresentable_of_isEquivalence (Under.mk (CommRingCat.isInitial.to R)) _
    (Under.forget _)

/-- A ring presented as a base change is the vertex of a pushout square: if `T` is isomorphic to
`S ⊗[R] E` as an `S`-algebra, then
```
  R ---> E
  |      |
  v      v
  S ---> T
```
is a pushout square in `CommRingCat`, the map `E → T` being `e.symm` on `1 ⊗ ·`. -/
@[ega "IV 8.2.7" "special case"]
lemma isPushout_of_algEquiv_tensorProduct (R S E T : Type u) [CommRing R] [CommRing S]
    [CommRing E] [CommRing T] [Algebra R S] [Algebra R E] [Algebra S T]
    (e : T ≃ₐ[S] S ⊗[R] E) :
    IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap R E))
      (CommRingCat.ofHom (algebraMap S T))
      (CommRingCat.ofHom (e.symm.toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := E)).toRingHom)) :=
  (CommRingCat.isPushout_tensorProduct R S E).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.symm.toRingEquiv.toCommRingCatIso (by simp) (by simp)
    (by ext x; exact e.symm.commutes x) (by simp)

/-- **Item (9) of Lemma 00U2.** Let `B = colim_i B_i` be a filtered colimit of rings and let
`B → E` be étale. Then `E` is the base change of an étale ring map `B_i → E'` for some `i`, that
is, the square
```
  B_i ---> E'
   |        |
   v        v
   B -----> E
```
is a pushout square with `B_i → E'` étale.

This is `CategoryTheory.MorphismProperty.PreIndSpreads` for the property of being étale. It is
deduced from item (8) of the same lemma, `Algebra.Etale.exists_subalgebra_fg`: an étale algebra
`B → E` is already the base change of an étale algebra `E₀` over a `ℤ`-subalgebra `A₀ ⊆ B` of
finite type. As `ℤ` is Noetherian, `A₀` is of finite presentation over `ℤ`, hence a finitely
presentable object of `CommRingCat`, so `A₀ → B` factors through some `B_i` and a pushout square
over a factored map factors into two pushout squares. -/
lemma exists_isPushout_etale {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ CommRingCat.{u}} {c : Cocone D} (hc : IsColimit c) {T : CommRingCat.{u}}
    (f : c.pt ⟶ T) (hf : CommRingCat.etale.{u} f) :
    ∃ (j : J) (T' : CommRingCat.{u}) (f' : D.obj j ⟶ T') (g : T' ⟶ T),
      IsPushout (c.ι.app j) f' f g ∧ CommRingCat.etale.{u} f' := by
  have hf' : f.hom.Etale := hf
  algebraize [f.hom]
  obtain ⟨A₀, E₀, _, _, hfg, hE, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg ℤ (c.pt : Type u) (T : Type u)
  have : IsFinitelyPresentable.{u} (CommRingCat.of ↥A₀) :=
    isFinitelyPresentable_of_finitePresentation _
      (Algebra.FinitePresentation.of_finiteType.mp ⟨A₀.fg_top.mpr hfg⟩)
  obtain ⟨j, ψ, hψ⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc
    (CommRingCat.ofHom (algebraMap ↥A₀ (c.pt : Type u)))
  have s := isPushout_of_algEquiv_tensorProduct ↥A₀ (c.pt : Type u) E₀ (T : Type u) e
  rw [← hψ] at s
  exact ⟨j, _, _, _, IsPushout.of_left' s (IsPushout.of_hasPushout ψ _),
    CommRingCat.etale.pushout_inl ψ _ (RingHom.etale_algebraMap.mpr hE)⟩

-- Needed: `CommRingCat.etale.pushout_inl` needs `IsStableUnderCobaseChangeAlong` on an
-- `Under.post` structure map, which synthesizes only at `default` transparency.
set_option backward.isDefEq.respectTransparency false in
/-- The composition of two ind-étale ring maps is ind-étale: the argument of the source,
which is Mathlib's `MorphismProperty.IsStableUnderComposition.ind_of_preIndSpreads` with the
criterion of Lemma 07C3 in place of `MorphismProperty.ind_iff_exists`. -/
private lemma ind_comp {X Y Z : CommRingCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : MorphismProperty.ind.{u} CommRingCat.etale.{u} f)
    (hg : MorphismProperty.ind.{u} CommRingCat.etale.{u} g) :
    MorphismProperty.ind.{u} CommRingCat.etale.{u} (f ≫ g) := by
  rw [MorphismProperty.ind_iff_ind_underMk,
    CommRingCat.ind_under_iff_exists_factorization _ etale_underObj_le_finitePresentation]
  intro A hA φ
  obtain ⟨J₁, _, _, D₁, s₁, t₁, ht₁, h₁⟩ := hf
  obtain ⟨J₂, _, _, D₂, s₂, t₂, ht₂, h₂⟩ := hg
  have hpu : A.hom ≫ φ.right = f ≫ g := Under.w φ
  have hp : IsFinitelyPresentable.{u} (Under.mk A.hom) :=
    CommRingCat.isFinitelyPresentable_hom A.hom hA
  obtain ⟨j₂, q, hcomp, hu⟩ := IsFinitelyPresentable.exists_hom_of_isColimit_under
      ht₂ A.hom ((Functor.const _).map f ≫ s₂) φ.right <| by simp [h₂, hpu]
  obtain ⟨j₁, W, f', g', h, hf'⟩ := exists_isPushout_etale ht₁ (s₂.app j₂) (h₂ j₂).left
  let D' : Under j₁ ⥤ CommRingCat.{u} :=
    (Under.post D₁ ⋙ Under.pushout f') ⋙ Under.forget _
  let c' : Cocone D' :=
    (Under.pushout f' ⋙ Under.forget _).mapCocone ((Cocone.mk _ t₁).underPost j₁)
      |>.extend h.isoPushout.inv
  let hc' : IsColimit c' :=
    IsColimit.extendIso _ <| isColimitOfPreserves _ (ht₁.underPost j₁)
  let s' : (Functor.const (Under j₁)).obj X ⟶ D' :=
    { app k := s₁.app k.right ≫ pushout.inl _ _
      naturality k l a := by
        have h2 := s₁.naturality a.right
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h2
        simp [h2, D'] }
  obtain ⟨j₃, v, hcomp', hq⟩ := IsFinitelyPresentable.exists_hom_of_isColimit_under
      hc' A.hom s' q <| fun k ↦ by
    simp [c', s', hcomp, reassoc_of% (h₁ k.right).right]
  refine ⟨Under.mk (A.hom ≫ v), Under.homMk v rfl,
    Under.homMk (c'.ι.app j₃ ≫ t₂.app j₂) ?_, ?_, ?_⟩
  · change (A.hom ≫ v) ≫ c'.ι.app j₃ ≫ t₂.app j₂ = f ≫ g
    rw [← hpu, ← hu, ← hq]
    simp
  · refine Under.UnderMorphism.ext ?_
    change v ≫ c'.ι.app j₃ ≫ t₂.app j₂ = φ.right
    rw [← hu, ← hq]
    simp
  · change CommRingCat.etale.{u} (A.hom ≫ v)
    rw [hcomp']
    exact CommRingCat.etale.comp_mem _ _ (h₁ _).left
      (CommRingCat.etale.pushout_inl _ _ hf')

namespace CommAlgCat

/-- **Ind-étaleness of an algebra is ind-étaleness of its structure map.** Being a filtered colimit
of étale `R`-algebras, in the spelling `(CommAlgCat.etale R).ind` of Definition 04GQ, is being an
ind-étale ring map for the morphism property `CommRingCat.etale`. -/
theorem ind_etale_iff_ind_algebraMap {R Λ : Type u} [CommRing R] [CommRing Λ] [Algebra R Λ] :
    (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R Λ) ↔
      MorphismProperty.ind.{u} CommRingCat.etale.{u}
        (CommRingCat.ofHom (algebraMap R Λ)) := by
  have hinv : (CommAlgCat.etale.{u} R) = (CommRingCat.etale.{u}).underObj.inverseImage
      (commAlgCatEquivUnder (CommRingCat.of R)).functor := by
    ext S
    change Algebra.Etale R S ↔ RingHom.Etale (algebraMap R S)
    rw [RingHom.etale_algebraMap]
  rw [MorphismProperty.ind_iff_ind_underMk,
    ← ObjectProperty.ind_iff_of_equivalence (CommRingCat.etale.{u}).underObj
      (commAlgCatEquivUnder (CommRingCat.of R)) (Under.mk (CommRingCat.ofHom (algebraMap R Λ))),
    ← hinv]
  exact (ObjectProperty.ind.{u} (CommAlgCat.etale.{u} R)).prop_iff_of_iso
    ((commAlgCatEquivUnder (CommRingCat.of R)).unitIso.app (CommAlgCat.of R Λ))

/-- **An ind-étale algebra stays ind-étale after cobase change.** Let `R → S` and `R → R'` be ring
maps and let `S'` be a pushout of `S` and `R'` over `R`, that is, `S' = S ⊗[R] R'`. If `R'` is a
filtered colimit of étale `R`-algebras, then `S'` is a filtered colimit of étale `S`-algebras. -/
@[stacks 0BSH "\"`Λ` is a filtered colimit of étale `R`-algebras\" is
`(CommAlgCat.etale R).ind.{u} (CommAlgCat.of R Λ)`, as in Lemma `04GN`, and the source's `S ⊗_R R'`
is an abstract `Algebra.IsPushout R S R' S'` rather than a model of the tensor product. Tagged
jointly with `filteredColimitEtale_baseChange`, which is this lemma for the predicate
`IsFilteredColimitOfEtale` and the model `TensorProduct R R' A`. See the module docstring.",
  stacks 097J]
theorem ind_etale_of_isPushout (R S R' S' : Type u) [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S']
    [Algebra R' S'] [IsScalarTower R S S'] [IsScalarTower R R' S']
    [Algebra.IsPushout R S R' S']
    (h : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R R')) :
    (CommAlgCat.etale.{u} S).ind.{u} (CommAlgCat.of S S') := by
  rw [ind_etale_iff_ind_algebraMap] at h ⊢
  exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (CommRingCat.isPushout_of_isPushout R S R' S') h

/-- The structure map of a tower `A → B → C` is the composite of the structure maps. -/
private lemma ofHom_algebraMap_comp (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    CommRingCat.ofHom (algebraMap A C) =
      CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (algebraMap B C) := by
  ext x; exact IsScalarTower.algebraMap_apply A B C x

/-- **A filtered colimit of étale algebras over a filtered colimit of étale algebras.** Let
`A → B → C` be ring maps. If `B` and `C` are filtered colimits of étale `A`-algebras, then `C` is
a filtered colimit of étale `B`-algebras. -/
@[stacks 08HS "\"`Λ` is a filtered colimit of étale `R`-algebras\" is
`(CommAlgCat.etale R).ind.{u} (CommAlgCat.of R Λ)`, as in Lemma `04GN`, and the source's
`A → B → C` is an `IsScalarTower A B C`. Tagged jointly with `CommRingCat.ind_etale_of_comp`,
which is this lemma for ring maps and the `ObjectProperty.ind` spelling on `Under R`. See the
module docstring.",
  stacks 097M]
theorem ind_etale_of_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (hB : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A B))
    (hC : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A C)) :
    (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B C) := by
  rw [ind_etale_iff_ind_algebraMap, MorphismProperty.ind_iff_ind_underMk] at hB hC ⊢
  rw [ofHom_algebraMap_comp A B C] at hC
  exact CommRingCat.ind_etale_of_comp _ _ hB hC

/-- **A filtered colimit of étale algebras over a filtered colimit of étale algebras.** Let
`A → B → C` be ring maps. If `B` is a filtered colimit of étale `A`-algebras and `C` is a
filtered colimit of étale `B`-algebras, then `C` is a filtered colimit of étale `A`-algebras. -/
@[stacks 097K]
theorem ind_etale_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (hB : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A B))
    (hC : (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B C)) :
    (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A C) := by
  rw [ind_etale_iff_ind_algebraMap] at hB hC ⊢
  rw [ofHom_algebraMap_comp A B C]
  exact ind_comp _ _ hB hC

end CommAlgCat

end
