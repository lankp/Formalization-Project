/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/Basic/FirstProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Etale.Lifting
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Extension.Cotangent.BaseChange
import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Tactic.ENatToNat
public import Mathlib.Algebra.Category.CommAlgCat.Basic
import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.CategoryTheory.Limits.Filtered
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
import Preliminaries.CommutativeAlgebra.Cotangent.H1BaseChange

/-!
# Étale and formally étale ring maps: first properties

A ring map `R → S` is *formally étale* (`Algebra.FormallyEtale`) when along every square-zero
extension `A → A ⧸ I` of `R`-algebras each `R`-algebra map `S → A ⧸ I` lifts to `S → A` in exactly
one way, and *étale* (`Algebra.Etale`) when it is moreover of finite presentation. This file
collects the first properties of the two notions: the comparison between them, stability of formal
étaleness under localization and under filtered colimits, what étaleness says pointwise on fibres
and about the shape of a presentation, the behaviour of étaleness under localization at a prime,
under flat base change and along a square-zero thickening.

It was split from `StacksFrontier.RingTheory.Etale.Basic`, which re-exports it together with
`StacksFrontier.RingTheory.Etale.Basic.DiagonalIdeal` (powers of the diagonal ideal) and
`StacksFrontier.RingTheory.Etale.Basic.PrincipalParts` (modules of principal parts) under a formally
étale extension.

## Main results

* `Algebra.existsUnique_lift_iff_finitePresentation_and_subsingleton`: a finitely presented
  algebra has the unique infinitesimal lifting property if and only if `H₁(NL_{S/R}) = 0` and
  `Ω_{S/R} = 0`, that is, formally étale is étale in the sense of the source's Definition 00U1.
* `Algebra.formallyEtale_iff_etale`: a finitely presented algebra is `Algebra.Etale` if and only if
  it is `Algebra.FormallyEtale` (a restatement of Mathlib's definition).
* `Algebra.exists_isIdempotentElem_isLocalizationAway_of_surjective`: a surjective flat ring map of
  finite presentation is a localization at an idempotent.
* `RingHom.Etale.of_comp`: a map of `R`-algebras out of a formally unramified `R`-algebra of finite
  type whose composite with the structure map is étale is itself étale; in particular a map between
  two étale `R`-algebras is étale.
* `Algebra.IsEtaleAt.of_flat_of_map_eq_maximalIdeal`: a finitely presented algebra whose local
  homomorphism `R_p → S_q` is flat, for which `p S_q` is the maximal ideal of `S_q`, and whose
  residue field extension `κ(q)/κ(p)` is finite separable, is étale at `q`.

## Implementation notes

A directed system of algebras is a functor `F : ι ⥤ CommAlgCat R` out of a nonempty directed
preorder, which is a filtered category, so `colimit F` is the directed colimit.

In `RingHom.Etale.of_comp` the hypothesis that `R → S` be étale is weakened to formal
unramifiedness and finite type, and the weakening is strict: for `R = ℤ`, `S = ℤ × ℤ ⧸ 2`,
`T = ℤ` and `g` the first projection, `f` is formally unramified and of finite type but not étale,
while `g ∘ f = id` is étale and so is `g`.

"Étale at `q`" is `Algebra.IsEtaleAt R q`, formal étaleness of the stalk; under finite presentation
it is the existence of a `g ∉ q` with `R → S_g` étale (`Algebra.exists_etale_of_isEtaleAt`,
`Algebra.basicOpen_subset_etaleLocus_iff_etale`). In
`Algebra.IsEtaleAt.of_flat_of_map_eq_maximalIdeal` the local homomorphism `R_p → S_q` is the
`algebraMap` of the instances `[Algebra (Localization.AtPrime p) (Localization.AtPrime q)]` and
`[IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]`, and flatness is assumed of
`R_p → S_q` only. The finiteness of `κ(q)/κ(p)` follows from the remaining hypotheses.

`Algebra.etaleLocus_eq_of_isPushout` is stated for `Algebra.etaleLocus R S`, the set of primes `q`
with `Localization.AtPrime q` formally étale over `R`, and needs no finite presentation
hypothesis; the base change is the abstract `Algebra.IsPushout R S R' S'`.

In `Algebra.Etale.of_ker_sq_eq_bot_of_isBaseChange` the condition `J = I ⊗_A B` is spelled as
`IsBaseChange B' f` for the map `f : I → J` induced by `A' → B'`, that is, as bijectivity of the
canonical `B' ⊗[A'] I → J`. Tensoring over `A'` avoids the `A`-module structure on `I`, which
exists only because `I ^ 2 = ⊥`, and asks for the same thing: either condition gives `J = I B'`,
hence `B' ⧸ I B' ≅ B`, and then `B' ⊗[A'] I ≅ (B' ⧸ I B') ⊗[A] I ≅ B ⊗[A] I` compatibly with the
two maps to `J`. The condition `J ^ 2 = ⊥` follows from `I ^ 2 = ⊥` and `J = I B'`.

## References

* [StacksProject 00S4](https://stacks.math.columbia.edu/tag/00S4)
* [StacksProject 00TF](https://stacks.math.columbia.edu/tag/00TF)
* [StacksProject 00TG](https://stacks.math.columbia.edu/tag/00TG)
* [StacksProject 00U2](https://stacks.math.columbia.edu/tag/00U2)
* [StacksProject 00U5](https://stacks.math.columbia.edu/tag/00U5)
* [StacksProject 00U6](https://stacks.math.columbia.edu/tag/00U6)
* [StacksProject 00U7](https://stacks.math.columbia.edu/tag/00U7)
* [StacksProject 00U8](https://stacks.math.columbia.edu/tag/00U8)
* [StacksProject 00U9](https://stacks.math.columbia.edu/tag/00U9)
* [StacksProject 00UR](https://stacks.math.columbia.edu/tag/00UR)
* [StacksProject 031N](https://stacks.math.columbia.edu/tag/031N)
* [StacksProject 03PC](https://stacks.math.columbia.edu/tag/03PC)
* [StacksProject 04D1](https://stacks.math.columbia.edu/tag/04D1)
* [StacksProject 04EG](https://stacks.math.columbia.edu/tag/04EG)
* [StacksProject 05YT](https://stacks.math.columbia.edu/tag/05YT)
* [StacksProject 0BUR](https://stacks.math.columbia.edu/tag/0BUR)
-/

@[expose] public section

open scoped TensorProduct

/-! ### Formally étale ring maps -/

/-- A finitely presented algebra is `Algebra.Etale` if and only if it is `Algebra.FormallyEtale`.
Mathlib defines `Algebra.Etale` as `Algebra.FormallyEtale` together with finite presentation, so
this is a restatement of that definition; the comparison of the lifting property with the source's
Definition 00U1 is `Algebra.existsUnique_lift_iff_finitePresentation_and_subsingleton`. -/
@[ega "IV 17.3.2" "(ii), étale case", ega "IV 17.3.1" "étale case, ring maps"]
theorem Algebra.formallyEtale_iff_etale
    (R : Type*) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (hfp : Algebra.FinitePresentation R S) :
    Algebra.FormallyEtale R S ↔ Algebra.Etale R S :=
  ⟨fun hf => ⟨hf, hfp⟩, fun h => h.1⟩

add_to_stacks 04EG "For a multiplicative subset `M ⊆ R` the ring map `R → M⁻¹R` is formally
  étale, stated for an arbitrary ring `Rₘ` realising the localization rather than for a chosen
  model." Algebra.FormallyEtale.of_isLocalization
add_to_ega "0 19.10.3" Algebra.FormallyEtale.of_isLocalization

/-! ### Étale ring maps -/

add_to_stacks 00U9 "An étale algebra is standard smooth of relative dimension `0`, that is, it
  admits a presentation with as many equations as variables whose Jacobian determinant is
  invertible. Mathlib proves the equivalence, of which the tag is the forward implication."
  Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero
add_to_sga "1 II 1.3" "clause (i), special case"
  Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero

add_to_stacks 03PC "jacobian"
  Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero

/-- A surjective, flat, finitely presented ring map `R → S` exhibits `S` as the localization of
`R` at an idempotent `e`: the kernel of `algebraMap R S` is the ideal `(1 - e)`, and `S` is the
localization of `R` away from `e`. -/
@[stacks 00U8]
theorem Algebra.exists_isIdempotentElem_isLocalizationAway_of_surjective
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S))
    [Module.Flat R S] [Algebra.FinitePresentation R S] :
    ∃ e : R, IsIdempotentElem e ∧
      RingHom.ker (algebraMap R S) = Ideal.span {1 - e} ∧
      IsLocalization.Away e S := by
  have hfg : (RingHom.ker (algebraMap R S)).FG := by
    simpa using Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R S) hsurj
  have : Module.FinitePresentation R S :=
    Module.finitePresentation_of_surjective (Algebra.linearMap R S) hsurj hfg
  have : Module.Projective R S := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Algebra.linearMap R S) LinearMap.id hsurj
  set e : R := s (1 : S) with he
  have hme : algebraMap R S e = 1 := by
    rw [he]; simpa [Algebra.linearMap_apply] using LinearMap.congr_fun hs 1
  have key : ∀ x ∈ RingHom.ker (algebraMap R S), x * e = 0 := fun x hx => by
    have hsx : s (algebraMap R S x) = x * e := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← he, smul_eq_mul]
    rw [RingHom.mem_ker.mp hx, map_zero] at hsx
    exact hsx.symm
  have h1e : 1 - e ∈ RingHom.ker (algebraMap R S) := by simp [RingHom.mem_ker, hme]
  have hidem : IsIdempotentElem e := by
    change e * e = e
    linear_combination -key (1 - e) h1e
  have hker : RingHom.ker (algebraMap R S) = Ideal.span {1 - e} :=
    le_antisymm (fun x hx => Ideal.mem_span_singleton.mpr ⟨x, by linear_combination key x hx⟩)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h1e))
  exact ⟨e, hidem, hker, IsLocalization.away_of_isIdempotentElem hidem hker hsurj⟩

/-! ### A map between étale algebras is étale -/

/-- A ring map is étale if and only if it is formally étale and of finite presentation, the
`RingHom` counterpart of `Algebra.etale_iff`. -/
@[sga "3 VIIB 1.6"]
private lemma RingHom.etale_iff_formallyEtale_and_finitePresentation {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) : f.Etale ↔ f.FormallyEtale ∧ f.FinitePresentation :=
  let := f.toAlgebra
  Algebra.etale_iff R S

/-- Let `f : R →+* S` and `g : S →+* T` be ring maps, so that `g` is a map of `R`-algebras for the
`R`-algebra structure `g ∘ f` on `T`. If `f` is formally unramified and of finite type and `g ∘ f`
is étale, then `g` is étale. In particular a map between two étale `R`-algebras is étale. -/
@[stacks 00U7 "Stated for ring maps and their composite rather than for a tower of algebras: the
source quantifies over `R`-algebra maps `S → T`, for which `RingHom.Etale` is the predicate, and
the sibling `RingHom.FormallyEtale.of_comp` is stated that way. The hypothesis that `R → S` be
étale is weakened to the two properties the mathematics uses, formal unramifiedness and finite
type; see the module docstring for a witness that the generalization is strict."]
theorem RingHom.Etale.of_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hf : f.FormallyUnramified) (hf' : f.FiniteType)
    (h : (g.comp f).Etale) : g.Etale := by
  rw [RingHom.etale_iff_formallyEtale_and_finitePresentation] at h ⊢
  exact ⟨RingHom.FormallyEtale.of_comp hf h.1,
    RingHom.FinitePresentation.of_comp_finiteType f h.2 hf'⟩

/-! ### A local criterion for étaleness at a prime -/

section LocalCriterion

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
  (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
  [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
  [Module.Flat (Localization.AtPrime p) (Localization.AtPrime q)]

/-- Let `R → S` be of finite presentation and let `q` be a prime of `S` lying over `p`. If
`R_p → S_q` is flat and the fibre `κ(p) ⊗_{R_p} S_q` is formally smooth over `κ(p)`, then
`R_p → S_q` is formally smooth.

This is `Algebra.IsSmoothAt.of_formallySmooth_fiber` with flatness and smoothness of the fibre
assumed at `q` only. -/
private lemma formallySmooth_localization_of_formallySmooth_fiber
    [Algebra.FormallySmooth p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] Localization.AtPrime q)] :
    Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q) := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let Sq := Localization.AtPrime q
  let f : Sp →ₐ[S] Sq := IsLocalization.liftAlgHom
      (M := Algebra.algebraMapSubmonoid S p.primeCompl) (f := Algebra.ofId _ _) (by
    rintro ⟨_, x, hx, rfl⟩
    simpa using! IsLocalization.map_units (M := q.primeCompl) Sq ⟨algebraMap _ _ x,
      by simp_all [q.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower R Sp Sq := .to₁₃₄ _ S _ _
  have : IsScalarTower Rp Sp Sq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp q.primeCompl) Sq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid S p.primeCompl) _
      (by rintro _ ⟨x, hx, rfl⟩; simp_all [q.over_def p])
  have : Algebra.IsPushout R Rp S Sp :=
    .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
  have : Algebra.FinitePresentation Rp Sp := .equiv (Algebra.IsPushout.equiv R Rp S Sp)
  exact Algebra.FormallySmooth.of_formallySmooth_residueField_tensor
    (R := Rp) (S := Sq) (P := Sp) (Algebra.algebraMapSubmonoid _ q.primeCompl)

include p in
/-- A finitely presented algebra that is unramified at a prime `q` lying over `p` and whose local
homomorphism `R_p → S_q` is flat is étale at `q`. -/
private lemma isEtaleAt_of_isUnramifiedAt_of_flat [Algebra.IsUnramifiedAt R q] :
    Algebra.IsEtaleAt R q :=
  have : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_restrictScalars R _ _
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) := .of_comp R _ _
  have : Algebra.FormallyEtale p.ResidueField
      (p.ResidueField ⊗[Localization.AtPrime p] Localization.AtPrime q) :=
    .of_formallyUnramified_of_field _ _
  have : Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q) :=
    formallySmooth_localization_of_formallySmooth_fiber p q
  have : Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_formallyUnramified_and_formallySmooth
  Algebra.FormallyEtale.comp R (Localization.AtPrime p) _

end LocalCriterion

/-- Let `R → S` be a ring map and let `q` be a prime of `S` lying over a prime `p` of `R`. If (1)
`R → S` is of finite presentation, (2) `R_p → S_q` is flat, (3) `p S_q` is the maximal ideal of the
local ring `S_q`, and (4) the field extension `κ(q)/κ(p)` is finite separable, then `R → S` is
étale at `q`. -/
@[nolint unusedArguments,
  stacks 00U6 "\"Étale at `q`\" is `Algebra.IsEtaleAt R q`, which under
hypothesis (1) is the source's Definition 00U1 (`Algebra.exists_etale_of_isEtaleAt` in one
direction, `Algebra.basicOpen_subset_etaleLocus_iff_etale` in the other). Hypothesis (3) is
recorded as `p S_q = m_{S_q}`; the source's `p S_q = q S_q` follows by
`Localization.AtPrime.map_eq_maximalIdeal`. The finiteness half of (4) is stated because the
source states it, and is implied by the rest; see the module docstring.",
  ega "IV 18.2.3" "a') ⇒ a)", sga "1 IX 1.2" "converse direction"]
theorem Algebra.IsEtaleAt.of_flat_of_map_eq_maximalIdeal
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    [Module.Flat (Localization.AtPrime p) (Localization.AtPrime q)]
    [Module.Finite p.ResidueField q.ResidueField]
    [Algebra.IsSeparable p.ResidueField q.ResidueField]
    (h : p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q)) :
    Algebra.IsEtaleAt R q :=
  have : Algebra.IsUnramifiedAt R q := (Algebra.isUnramifiedAt_iff_map_eq R p q).mpr ⟨‹_›, h⟩
  isEtaleAt_of_isUnramifiedAt_of_flat p q

/-! ### Étaleness of a square-zero thickening whose ideal is a base change -/

/-! #### The canonical map `M ⊗[R] I → M` of an ideal -/

/-! #### Two consequences of a square-zero ideal -/

/-! #### A lift modulo a square-zero base-generated ideal is an isomorphism -/

/-! #### Étaleness of the thickening -/

end
