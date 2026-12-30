/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality of relative differentials of schemes

A commutative square of schemes induces a canonical morphism from the pullback of the sheaf
of relative differentials of its right edge to the sheaf of relative differentials of its
left edge. It is uniquely determined by compatibility with the universal derivations.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap` expresses compatibility of a
  morphism of relative differentials with the universal derivations on every open set.
* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap` is the canonical morphism induced
  by a commutative square of schemes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.existsUnique_relativeDifferentialsMap` gives existence and
  uniqueness of the morphism compatible with the universal derivations.
* `AlgebraicGeometry.Scheme.Hom.isRelativeDifferentialsMap_iff_eq` characterizes the
  canonical morphism by that compatibility.

## Implementation notes

Compatibility is stated on sections, after transposing the morphism across the
pullback-pushforward adjunction on sheaves of modules; so existence and uniqueness
simultaneously record that the composite with the pushed-forward universal derivation is a
derivation and that its adjoint is uniquely characterized. `relativeDifferentialsMap` chooses
that unique morphism, and `isRelativeDifferentialsMap_iff_eq` exposes its defining property
without unfolding the choice.

Horizontal composition of squares is stated at the level of the defining compatibility rather
than of the chosen morphisms, so that no compatibility of choices has to be checked by hand: the
composite of two compatible morphisms is compatible, and the equation of chosen morphisms then
follows from uniqueness. The intermediate structure morphism of the stacked square is an
arbitrary `q : X' ⟶ S` together with `f ≫ p = q`, not the composite `f ≫ p` itself, so that
no transport along that equation is needed.

Everything is transported from the corresponding statements for a square of ringed spaces,
along the underlying ringed space of a scheme: the structural map of a morphism of schemes
and the structural map of the induced morphism of ringed spaces are the same transpose.

## References

* [Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A morphism from the pullback of `Ω_{X/S}` to `Ω_{X'/S'}` is a map of relative
differentials when its adjoint sends the universal differential of every local section to the
universal differential of its pullback. -/
def IsRelativeDifferentialsMap {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S')
    (c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials p') : Prop :=
  ∀ (U : X.Opens) (h : Γ(X, U)),
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
        (relativeDifferentials p) (relativeDifferentials p') c).val.app (.op U)).hom
          ((universalRelativeDerivation p).d h) =
      (universalRelativeDerivation p').d ((f.app U).hom h)

/-- Being a map of relative differentials of a square of schemes is being one for the induced
square of ringed spaces. -/
private lemma isRelativeDifferentialsMap_iff_ringedSpace {X' X S' S : Scheme.{u}}
    (f : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S')
    (c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials p') :
    IsRelativeDifferentialsMap f p p' c ↔
      SheafOfModules.IsDifferentialMap f.toLRSHom.toShHom p.toLRSHom.toShHom
        p'.toLRSHom.toShHom c :=
  Iff.rfl

/-- The square of ringed spaces underlying a commutative square of schemes commutes. -/
lemma toShHom_comm {X' X S' S : Scheme.{u}} {f : X' ⟶ X} {p : X ⟶ S} {p' : X' ⟶ S'}
    {g : S' ⟶ S} (hcomm : f ≫ p = p' ≫ g) :
    f.toLRSHom.toShHom ≫ p.toLRSHom.toShHom =
      p'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom := by
  have hL : f.toLRSHom ≫ p.toLRSHom = p'.toLRSHom ≫ g.toLRSHom := by
    simpa only [Scheme.Hom.comp_toLRSHom] using congrArg Scheme.Hom.toLRSHom hcomm
  simpa only [LocallyRingedSpace.comp_toShHom] using
    congrArg LocallyRingedSpace.Hom.toShHom hL

/-- A commutative square of schemes induces a unique morphism `f^* Ω_{X/S} ⟶ Ω_{X'/S'}`
carrying the universal differential of every local section to the universal differential of
its pullback. -/
@[stacks 01UV,
  ega "IV 16.5.13" "more general",
  ega "IV 17.3.6" "more general",
  sga "3 III 0.1.7" "partial"]
theorem existsUnique_relativeDifferentialsMap {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) :
    ∃! c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials p', IsRelativeDifferentialsMap f p p' c := by
  obtain ⟨c, hc, hu⟩ := SheafOfModules.existsUnique_differentialMap
    f.toLRSHom.toShHom p.toLRSHom.toShHom p'.toLRSHom.toShHom g.toLRSHom.toShHom
    (toShHom_comm hcomm)
  exact ⟨c, (isRelativeDifferentialsMap_iff_ringedSpace f p p' c).mpr hc,
    fun d hd => hu d ((isRelativeDifferentialsMap_iff_ringedSpace f p p' d).mp hd)⟩

/-- The canonical morphism `f^* Ω_{X/S} ⟶ Ω_{X'/S'}` associated to a commutative square of
schemes. -/
@[stacks 04FC "the second arrow",
  stacks 01UZ "the functorial second arrow"]
noncomputable def relativeDifferentialsMap {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) :
    (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶ relativeDifferentials p' :=
  Classical.choose (existsUnique_relativeDifferentialsMap f p p' g hcomm)

/-- The canonical morphism of a commutative square is compatible with the universal
derivations. -/
private lemma isRelativeDifferentialsMap_relativeDifferentialsMap {X' X S' S : Scheme.{u}}
    (f : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) :
    IsRelativeDifferentialsMap f p p' (relativeDifferentialsMap f p p' g hcomm) :=
  (Classical.choose_spec (existsUnique_relativeDifferentialsMap f p p' g hcomm)).1

/-- Compatibility with the universal derivations characterizes the canonical morphism on
relative differentials associated to a commutative square of schemes. -/
@[stacks 01UV "characterization of the canonical map"]
theorem isRelativeDifferentialsMap_iff_eq {X' X S' S : Scheme.{u}} (f : X' ⟶ X)
    (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g)
    (c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials p') :
    IsRelativeDifferentialsMap f p p' c ↔ c = relativeDifferentialsMap f p p' g hcomm := by
  refine ⟨fun hc => (Classical.choose_spec
    (existsUnique_relativeDifferentialsMap f p p' g hcomm)).2 c hc, fun hc => ?_⟩
  rw [hc]
  exact isRelativeDifferentialsMap_relativeDifferentialsMap f p p' g hcomm

end AlgebraicGeometry.Scheme.Hom
