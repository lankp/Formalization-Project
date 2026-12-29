/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalProperties/StandardCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Radical.NatInt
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
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

universe u

/-! ## Setup

Stacks 00EO ("Zariski-local properties of modules and algebras") packages eight
statements. They are formalised here in the canonical Mathlib form: the localised
module / ring / algebra at `f i` is the canonical `LocalizedModule (Submonoid.powers (f i)) M`
/ `Localization.Away (f i)` / `Localization.Away (algebraMap R S (f i))`, and the
induced map on a localisation of `M` is `LocalizedModule.map (Submonoid.powers (f i))`.
The hypothesis `Ideal.span (Set.range f) = ⊤` is exactly the Stacks condition
`(f₁, …, fₙ) = R`.
-/

/-- **Stacks 00EO (1).** If each canonical localisation
`LocalizedModule (powers (f i)) M` is the zero module and the `f i` generate the
unit ideal, then `M` itself is the zero module. -/
@[stacks 00EO "(1)"]
theorem Module.subsingleton_of_localizationSpan_range
    {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {ι : Type*} (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i, Subsingleton (LocalizedModule (Submonoid.powers (f i)) M)) :
    Subsingleton M :=
  subsingleton_of_forall_eq 0 fun m => Module.eq_zero_of_isLocalized_span (Set.range f) hf
    (fun r => LocalizedModule.Away r.1 M) (fun _ => LocalizedModule.mkLinearMap _ M) m
    (Set.forall_subtype_range_iff.2 fun i => @Subsingleton.elim _ (h i) _ _)

/-- **Stacks 00EO (2).** If each canonical localisation `M_{f i}` is finite over
`R_{f i}` and the `f i` generate the unit ideal, then `M` is a finite `R`-module. -/
@[stacks 00EO "(2)", sga "4½ Arcata 1.4.2" "(ii) fin type, Zariski"]
theorem Module.Finite.of_localizationSpan_range
    {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    {ι : Type*} (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i, Module.Finite (Localization.Away (f i))
                            (LocalizedModule (Submonoid.powers (f i)) M)) :
    Module.Finite R M :=
  Module.Finite.of_localizationSpan (Set.range f) hf (Set.forall_subtype_range_iff.mpr h)

/-- **Stacks 00EO (6).** If each canonical `R_{f i} = Localization.Away (f i)`
is Noetherian and the `f i` generate the unit ideal, then `R` is Noetherian. -/
@[stacks 00EO "(6)"]
theorem IsNoetherianRing.of_localizationSpan_range
    {R : Type*} [CommSemiring R]
    {ι : Type*} (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i, IsNoetherianRing (Localization.Away (f i))) :
    IsNoetherianRing R :=
  -- The image of an ideal `I` in each `Localization.Away (f i)` is an ideal in a Noetherian
  -- ring, hence finitely generated.
  (isNoetherianRing_iff_ideal_fg _).2 fun _ => Ideal.fg_of_localizationSpan (Set.range f) hf
    (Set.forall_subtype_range_iff.2 fun i => (isNoetherianRing_iff_ideal_fg _).1 (h i) _)

/-- **Stacks 00EO (3).** If each canonical localisation `M_{f i}` is finitely
presented over `R_{f i}` and the `f i` generate the unit ideal, then `M` is
finitely presented over `R`. -/
@[stacks 00EO "(3)", sga "4½ Arcata 1.4.2" "(ii) fin pres, Zariski"]
theorem Module.FinitePresentation.of_localizationSpan_range
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (f : ι → R)
    (hf : Ideal.span (Set.range f) = ⊤)
    (h : ∀ i, Module.FinitePresentation (Localization.Away (f i))
                                       (LocalizedModule (Submonoid.powers (f i)) M)) :
    Module.FinitePresentation R M :=
  Module.FinitePresentation.of_localizationSpan (Set.range f) hf
    (Set.forall_subtype_range_iff.mpr h)

/-!
### Stacks 00EP

Stacks 00EP — if `g₁, …, gₙ` generate the unit ideal of `S` and each `S_{gᵢ}` is of finite
type (resp. finite presentation) over `R`, then so is `S` — is Mathlib's
`Algebra.FiniteType.of_span_eq_top_target` and
`Algebra.FinitePresentation.of_span_eq_top_target`.
-/

add_to_stacks 00EP "(1)" Algebra.FiniteType.of_span_eq_top_target
add_to_sga "4 IV 8.5.5" "special case" Algebra.FiniteType.of_span_eq_top_target
add_to_stacks 00EP "(2)" Algebra.FinitePresentation.of_span_eq_top_target
add_to_sga "4 IV 8.5.5" "special case" Algebra.FinitePresentation.of_span_eq_top_target

end
