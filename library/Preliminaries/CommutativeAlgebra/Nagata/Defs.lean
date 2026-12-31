/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Japanese and Nagata rings: definitions

## Main definitions

* `IsN1`: the integral closure in the field of fractions is finite (N-1).
* `IsJapaneseRing`: the integral closure in every finite extension of the field of fractions is
  finite (N-2, or Japanese).
* `IsUniversallyJapaneseRing`: every domain of finite type over the ring is N-2.
* `IsNagataRing`: the ring is Noetherian and its quotients by prime ideals are N-2.

## Implementation notes

The domains and the finite extensions range over the universe of the ring. This is no restriction,
since each is isomorphic to one there; `module_finite_integralClosure_of_isJapaneseRing` states N-2
for all universes and all fields of fractions.

## References

* [Grothendieck and Dieudonné, *Éléments de géométrie algébrique*][EGA], Chapter 0, Definition
  23.1.1
* [Stacks Project, Tag 032R](https://stacks.math.columbia.edu/tag/032R)
* [Stacks Project, Tag 032F](https://stacks.math.columbia.edu/tag/032F)
* [Stacks Project, Tag 0351](https://stacks.math.columbia.edu/tag/0351)
-/

@[expose] public section

universe u

/-- A domain `R` is *N-1* if its integral closure in its field of fractions is a finite `R`-module.
The definition makes sense for every commutative ring, with the total ring of fractions. -/
@[stacks 032F "(1)"]
abbrev IsN1 (R : Type*) [CommRing R] : Prop :=
  Module.Finite R (integralClosure R (FractionRing R))

/-- A domain `R` is *N-2*, or *Japanese*, if for every finite extension `L` of its field of
fractions the integral closure of `R` in `L` is a finite `R`-module. -/
@[stacks 032F "(2)", ega "0 23.1.1" "def. of Japanese"]
class IsJapaneseRing (R : Type u) [CommRing R] [IsDomain R] : Prop where
  finite (L : Type u) [Field L] [Algebra (FractionRing R) L] [Algebra R L]
    [IsScalarTower R (FractionRing R) L] [FiniteDimensional (FractionRing R) L] :
    Module.Finite R (integralClosure R L)

attribute [instance] IsJapaneseRing.finite

/-- A ring `R` is *universally Japanese* if for every finite-type ring map `R → S` with `S` a
domain, the domain `S` is N-2 (Japanese), i.e. satisfies `IsJapaneseRing`. -/
@[stacks 032R "(1)", ega "0 23.1.1", ega "IV 7.7.1"]
class IsUniversallyJapaneseRing (R : Type u) [CommRing R] : Prop where
  /-- Every domain of finite type over `R` is N-2. -/
  japanese (S : Type u) [CommRing S] [IsDomain S] [Algebra R S] [Algebra.FiniteType R S] :
    IsJapaneseRing S

attribute [instance] IsUniversallyJapaneseRing.japanese

/-- A ring `R` is a *Nagata ring* if `R` is Noetherian and for every prime ideal `p ⊆ R` the
quotient domain `R ⧸ p` is N-2 (Japanese), i.e. satisfies `IsJapaneseRing`. -/
@[stacks 032R "(2)"]
class IsNagataRing (R : Type u) [CommRing R] : Prop where
  isNoetherianRing : IsNoetherianRing R
  isJapaneseRing_quotient (p : Ideal R) [p.IsPrime] : IsJapaneseRing (R ⧸ p)

/-- A Nagata ring is Noetherian. -/
instance (R : Type u) [CommRing R] [IsNagataRing R] : IsNoetherianRing R :=
  IsNagataRing.isNoetherianRing
