/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/OneIsNeverZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.LocallyRingedSites.LocalUnitConditions
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward

/-!
# One is never zero: the sheaf-level form of the first locally ringed condition

Let `(C, J)` be a site and `O` a sheaf of commutative rings on it. Stacks Tag 05D7 is the
displayed morphism of sheaves of sets

  `∅^# ⟶ Equalizer(0, 1 : * ⟶ O)`

from the initial sheaf to the equalizer of the zero and one sections of the structure
sheaf, and the first condition in the definition of a locally ringed site (Stacks
Definition 18.40.4, Tag 04EU) is that this morphism be an isomorphism. In other words, whenever
`U` is not sheaf-theoretically empty, `0 ≠ 1` in `O(U)`; this file proves that equivalence.

## Main definitions

* `DCAG.Sheaves.LocallyRingedSite.singletonSheaf`,
  `DCAG.Sheaves.LocallyRingedSite.zeroSection`,
  `DCAG.Sheaves.LocallyRingedSite.oneSection`: the singleton sheaf `*` and the two
  global sections `0, 1 : * ⟶ O` of the underlying sheaf of sets of `O`.
* `DCAG.Sheaves.LocallyRingedSite.oneIsNeverZero`: the canonical morphism
  `∅^# ⟶ Equalizer(0, 1)`.

## Main results

* `DCAG.Sheaves.LocallyRingedSite.isIso_oneIsNeverZero_iff`: the canonical morphism is an
  isomorphism exactly when `0 ≠ 1` in `O(U)` for every object `U` that the empty sieve does not
  cover.
* `DCAG.Sheaves.LocallyRingedSite.isInitialOfSections` and
  `DCAG.Sheaves.LocallyRingedSite.bot_mem_of_isInitial`: a sheaf of sets is initial
  exactly when it has sections only over objects covered by the empty sieve.

## Implementation notes

The initial sheaf `∅^#` is `CategoryTheory.emptySheaf`, whose sections over `U` are the proofs
that the empty sieve covers `U`; it needs no sheafification, so the universes of the site and
of the section rings stay independent. The resulting `HasInitial (Sheaf J (Type w))` is a
local instance only, since a second initial object in scope would make `⊥_ _` ambiguous.

## References

* [Stacks Project, Tag 05D7](https://stacks.math.columbia.edu/tag/05D7)
* [Stacks Project, Tag 05D8](https://stacks.math.columbia.edu/tag/05D8)
* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU)
* [Stacks Project, Tag 04ES](https://stacks.math.columbia.edu/tag/04ES)
* [Stacks Project, Tag 04IH](https://stacks.math.columbia.edu/tag/04IH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sheaves.LocallyRingedSite

universe u v w

section InitialSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The canonical initial sheaf of sets has at most one section over every object: its
sections are the proofs that the empty sieve covers that object. -/
instance subsingleton_emptySheaf_obj (U : Cᵒᵖ) :
    Subsingleton ((CategoryTheory.emptySheaf.{u, v, w} J).obj.obj U) :=
  inferInstanceAs (Subsingleton (ULift.{w} (PLift _)))

variable {J}

/-- An initial sheaf of sets has sections only over sheaf-theoretically empty objects. -/
theorem bot_mem_of_isInitial {F : Sheaf J (Type w)} (hF : IsInitial F) {U : C}
    (x : F.obj.obj (op U)) : (⊥ : Sieve U) ∈ J U :=
  (((hF.uniqueUpToIso (CategoryTheory.emptySheafIsInitial J)).hom.hom.app (op U)) x).down.down

/-- Over a sheaf-theoretically empty object every sheaf of sets has at most one section. -/
theorem subsingleton_sections_of_bot_mem (F : Sheaf J (Type w)) {U : C}
    (hU : (⊥ : Sieve U) ∈ J U) : Subsingleton (F.obj.obj (op U)) :=
  (Types.isTerminalEquivUnique _ (F.isTerminalOfBotCover U hU)).instSubsingleton

/-- A sheaf of sets with sections only over sheaf-theoretically empty objects is initial. -/
noncomputable def isInitialOfSections {F : Sheaf J (Type w)}
    (h : ∀ U : C, F.obj.obj (op U) → (⊥ : Sieve U) ∈ J U) : IsInitial F := by
  classical
  refine IsInitial.ofIso (CategoryTheory.emptySheafIsInitial.{u, v, w} J)
    ⟨(CategoryTheory.emptySheafIsInitial J).to F, ⟨{
      app := fun U => ↾fun x => ⟨⟨h U.unop x⟩⟩
      naturality := by intro U V f; ext x; exact Subsingleton.elim _ _ }⟩, ?_, ?_⟩
  · ext U x
    exact Subsingleton.elim _ _
  · ext U x
    have := subsingleton_sections_of_bot_mem F (h U.unop x)
    exact Subsingleton.elim _ _

end InitialSheaf

section ZeroAndOne

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

attribute [local instance] CategoryTheory.hasInitialSheafOfTypes

/-- The singleton sheaf `*` of Stacks Tag 00W3: a single section over every object. -/
abbrev singletonSheaf : Sheaf J (Type w) :=
  ⟨(Functor.const Cᵒᵖ).obj PUnit.{w + 1},
    Presheaf.isSheaf_of_isTerminal J Types.isTerminalPUnit⟩

/-- The global section `0 : * ⟶ O` of the underlying sheaf of sets of `O`. -/
def zeroSection (O : Sheaf J CommRingCat.{w}) :
    singletonSheaf J ⟶ underlyingRingSheaf J O :=
  ⟨{ app := fun U ↦ ↾fun _ : PUnit.{w + 1} ↦ (0 : O.obj.obj U)
     naturality := by
       intro U V f
       ext x
       change 0 = (O.obj.map f).hom 0
       exact (map_zero (O.obj.map f).hom).symm }⟩

/-- The global section `1 : * ⟶ O` of the underlying sheaf of sets of `O`. -/
def oneSection (O : Sheaf J CommRingCat.{w}) :
    singletonSheaf J ⟶ underlyingRingSheaf J O :=
  ⟨{ app := fun U ↦ ↾fun _ : PUnit.{w + 1} ↦ (1 : O.obj.obj U)
     naturality := by
       intro U V f
       ext x
       change 1 = (O.obj.map f).hom 1
       exact (map_one (O.obj.map f).hom).symm }⟩

/-- The canonical morphism of sheaves of sets

  `∅^# ⟶ Equalizer(0, 1 : * ⟶ O)`

from the initial sheaf to the equalizer of the zero and one sections of the structure sheaf.
The first condition in the definition of a locally ringed site (Tag 04EU) is that it be an
isomorphism. -/
@[stacks 05D7 "the displayed morphism from the empty sheaf to the equalizer of 0 and 1"]
noncomputable def oneIsNeverZero (O : Sheaf J CommRingCat.{w}) :
    ⊥_ (Sheaf J (Type w)) ⟶ equalizer (zeroSection J O) (oneSection J O) :=
  initial.to _

variable {J}

/-- A section of `Equalizer(0, 1)` over `U` forces `0 = 1` in `O(U)`. -/
theorem zero_eq_one_of_equalizer_section (O : Sheaf J CommRingCat.{w}) {U : C}
    (x : (equalizer (zeroSection J O) (oneSection J O)).obj.obj (op U)) :
    (0 : O.obj.obj (op U)) = 1 :=
  congrArg
    (fun φ : equalizer (zeroSection J O) (oneSection J O) ⟶ underlyingRingSheaf J O =>
      φ.hom.app (op U) x)
    (equalizer.condition (zeroSection J O) (oneSection J O))

/-- A section of `Equalizer(0, 1)` over `U` obtained from `0 = 1` in `O(U)`. -/
noncomputable def equalizerSectionOfEq (O : Sheaf J CommRingCat.{w}) {U : C}
    (h : (0 : O.obj.obj (op U)) = 1) :
    (equalizer (zeroSection J O) (oneSection J O)).obj.obj (op U) := by
  have l₁ := isLimitOfHasEqualizerOfPreservesLimit (sheafToPresheaf J (Type w))
    (zeroSection J O) (oneSection J O)
  have l₂ := isLimitForkMapOfIsLimit ((evaluation Cᵒᵖ (Type w)).obj (op U)) _ l₁
  refine l₂.lift (Fork.ofι (↾fun _ : PUnit.{w + 1} => PUnit.unit) ?_) PUnit.unit
  ext y
  exact h

/-- The canonical morphism `∅^# ⟶ Equalizer(0, 1)` is an isomorphism exactly when, for every
object `U` that is not sheaf-theoretically empty, the sections `0` and `1` of `O(U)` are
distinct. -/
@[stacks 05D7 "the equivalent sections-level form: 0 ≠ 1 over every object the empty sieve
  does not cover"]
theorem isIso_oneIsNeverZero_iff (O : Sheaf J CommRingCat.{w}) :
    IsIso (oneIsNeverZero J O) ↔
      ∀ U : C, (⊥ : Sieve U) ∉ J U → (0 : O.obj.obj (op U)) ≠ 1 := by
  constructor
  · intro hiso U hU h01
    have hE : IsInitial (equalizer (zeroSection J O) (oneSection J O)) :=
      initialIsInitial.ofIso (asIso (oneIsNeverZero J O))
    exact hU (bot_mem_of_isInitial hE (equalizerSectionOfEq O h01))
  · intro hsec
    have hE : IsInitial (equalizer (zeroSection J O) (oneSection J O)) :=
      isInitialOfSections fun U x =>
        Classical.byContradiction fun hU => hsec U hU (zero_eq_one_of_equalizer_section O x)
    exact ⟨hE.to _, initialIsInitial.hom_ext _ _, hE.hom_ext _ _⟩

end ZeroAndOne

end DCAG.Sheaves.LocallyRingedSite

end
