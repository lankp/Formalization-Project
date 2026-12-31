/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/CommonOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Std.Tactic.BVDecide.Normalize.Prop
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import Preliminaries.Topology.Sober.Generization
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Henselian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.MoreOnMorphisms.GenericFibre.IntegralSource
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField

/-!
# Integral schemes of finite type with isomorphic generic residue fields

Let `X` and `Y` be integral schemes locally of finite type over a scheme `S`, whose generic points
have the same image in `S`.

## Main results

* `AlgebraicGeometry.exists_nonempty_open_iso_of_residueFieldIso`: if the residue fields at the
  generic points are isomorphic over `S`, then `X` and `Y` have nonempty opens that are isomorphic
  over `S`.
* `AlgebraicGeometry.birationalOver_of_residueFieldIso`: then `X` and `Y` are birational over `S`.

## References

* [Stacks Project, Lemma 29.51.7 (Tag 0552)](https://stacks.math.columbia.edu/tag/0552)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `X` and `Y` be integral schemes locally of finite type over `S`. If their residue fields at
the generic points are isomorphic over `S`, then `X` and `Y` have nonempty opens that are isomorphic
over `S` ([Stacks, Tag 0552]). -/
@[ega "I 6.5.5" "(ii)"]
theorem exists_nonempty_open_iso_of_residueFieldIso {S X Y : Scheme.{u}}
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X] [IsIntegral Y]
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (h : sX (genericPoint X) = sY (genericPoint Y))
    (e : X.residueField (genericPoint X) ≅ Y.residueField (genericPoint Y))
    (he : h ▸ (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y)) :
    ∃ (U : X.Opens) (V : Y.Opens), (U : Set X).Nonempty ∧ (V : Set Y).Nonempty ∧
      ∃ e' : U.toScheme ≅ V.toScheme, e'.hom ≫ V.ι ≫ sY = U.ι ≫ sX := by
  obtain ⟨U, V, hU, hV, e', he'⟩ := exists_open_iso_of_stalkIso sX sY h
    (genericStalkResidueFieldIso X ≪≫ e ≪≫ (genericStalkResidueFieldIso Y).symm).inv
    ((genericStalkMap_commutes_of_residueFieldIso sX sY h e he).trans
      (congrArg (· ≫ _) (stalkSpecializes_of_eq_eqToHom h).symm))
  exact ⟨U, V, ⟨_, hU⟩, ⟨_, hV⟩, e', he'⟩

/-- Let `X` and `Y` be integral schemes locally of finite type over `S`. If their residue fields at
the generic points are isomorphic over `S`, then `X` and `Y` are birational over `S`. -/
theorem birationalOver_of_residueFieldIso {S X Y : Scheme.{u}}
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X] [IsIntegral Y]
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (h : sX (genericPoint X) = sY (genericPoint Y))
    (e : X.residueField (genericPoint X) ≅ Y.residueField (genericPoint Y))
    (he : h ▸ (sX.residueFieldMap (genericPoint X) ≫ e.hom) =
      sY.residueFieldMap (genericPoint Y)) :
    Scheme.BirationalOver sX sY :=
  (birationalOver_iff_exists_nonempty_open_iso sX sY).mpr
    (exists_nonempty_open_iso_of_residueFieldIso sX sY h e he)

end AlgebraicGeometry
