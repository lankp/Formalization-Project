/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalIsoOverDenseOpen
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalOfIsoOverOpen

/-!
# The two notions of a birational morphism

The Stacks Project calls a morphism of decent algebraic spaces with finitely many irreducible
components birational if it induces a bijection between the generic points of the irreducible
components and isomorphisms of the local rings at these points (Tag 0ACV).  For a proper morphism of
Noetherian algebraic spaces this is equivalent to being an isomorphism over a dense open subspace
whose inverse image is dense.

## Main results

* `DCAG.AlgebraicSpace.isBirationalHom_iff_isBirational`: the equivalence.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 8.2 and
  Remark 8.3.
* [Stacks] The Stacks Project, Tags 0ACV and 0BBF.

## Tags

algebraic space, birational morphism, generic point
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space TopologicalSpace

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Remark 8.3** (`rem:birational-schemes`).  A proper morphism of Noetherian algebraic spaces is
birational (an isomorphism over a dense open subspace whose inverse image is dense) if and only if
it induces a bijection between the generic points of the irreducible components and isomorphisms of
the local rings at these points (`AlgebraicGeometry.Space.IsBirational`, [Stacks, Tag 0ACV]).

Source statement: Let $h\colon \widetilde{X} \to X$ be a proper morphism of Noetherian algebraic
spaces.  Then $h$ is birational in the sense of \Cref{def:birational-morphism} if, and only if, it
is birational in the sense of
\cite[\href{https://stacks.math.columbia.edu/tag/0ACV}{Tag 0ACV}]{StacksProject}.

[Stacks, Tag 0ACV] is stated for decent algebraic spaces with finitely many irreducible components,
so these two properties of `X` and `Y` are arguments here.  They hold for every Noetherian algebraic
space (`isDecentSpace_of_isNoetherianSpace`,
`noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian`), and `Y` is Noetherian because `f` is
proper (`isNoetherianSpace_of_isProperHom`); so the statement implies the printed one.

The definition through a dense open subspace is the one used here, since the open subspace occurs in
the proofs. A morphism birational in the second sense is an isomorphism over a dense open subspace
([Stacks, Tag 0BBF]); the inverse image is dense because it contains the generic points of the
irreducible components of $|Y|$. -/
@[paper Lan26m "rem:birational-schemes"]
theorem isBirationalHom_iff_isBirational (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hdY : IsDecentSpace B S hS Y.1) (hdX : IsDecentSpace B S hS X.1)
    (hfY : (irreducibleComponents (Pts Y)).Finite) (hfX : (irreducibleComponents (Pts X)).Finite) :
    IsBirationalHom f ↔ IsBirational B S hS Y.2 X.2 hdY hdX hfY hfX f.hom := by
  constructor
  · rintro ⟨U, hU, hUX, hUY, hfU⟩
    have hUo := isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2
    have : IsIso (U.fromPreimage f.hom) := by
      rw [← (Subfunctor.isPullback_fromPreimage U f.hom).flip.isoPullback_hom_snd]
      infer_instance
    refine isBirational_of_isIso_fromPreimage Y.2 X.2 hdY hdX hfY hfX f.hom U hU ?_ ?_
    · rw [range_pointsMap_preimage_ι]
      exact fun y hy ↦ mem_of_mem_genericPoints_of_dense
        (hUo.preimage (continuous_pointsMap B S hS f.hom)) hUY hfY hy
    · exact fun x hx ↦ mem_of_mem_genericPoints_of_dense hUo hUX hfX hx
  · intro h
    obtain ⟨U, hU, hUX, hfU⟩ := exists_isDenseOpenSubspace_isIso_pullback_snd_of_isBirational B S hS
      Y.2 X.2 hdY hdX hfY hfX f.hom h (.inr hf.1)
      (.inr (isLocallyOfFinitePresentation_of_isLocallyOfFiniteType B S hS Y.2 X.2 f.hom hX.2.2
        hf.2.1.1))
    refine ⟨U, hU, hUX, ?_, hfU⟩
    have hUo := isOpen_range_pointsMap_of_isOpenImmersion B S hS U.ι hU.2
    have : QuasiSober (Pts Y) := quasiSober_points_of_isDecentSpace B S hS Y.2 hdY
    refine Dense.mono (fun y hy ↦ ?_) (dense_iff_closure_eq.2 (genericPoints.closure (α := Pts Y)))
    exact mem_of_mem_genericPoints_of_dense hUo hUX hfX
      ((IsBirational.bijOn B S hS Y.2 X.2 hdY hdX hfY hfX h).mapsTo hy)

end DCAG.AlgebraicSpace
