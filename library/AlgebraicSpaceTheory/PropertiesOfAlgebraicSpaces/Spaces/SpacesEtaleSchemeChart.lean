/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleSchemeChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The self-product of a chart over an étale algebraic space

## Main results

* `AlgebraicGeometry.Space.exists_scheme_chart_self_intersection`: for an algebraic space `U` étale
  over `X` and an étale chart `V ⟶ U` of `X`, the fibre product `V ×_U V` is an étale chart of `X`.

## References

* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The statement of `exists_scheme_chart_self_intersection` in the category of algebraic spaces
over `X`. -/
private theorem exists_isPullback_chartOver {U : Over X} (hU : IsEtale B S hS U.hom.hom)
    {V : SmallEtale B S hS X.1} (f : chartOver B S hS X V ⟶ U) :
    ∃ (W : SmallEtale B S hS X.1) (p q : chartOver B S hS X W ⟶ chartOver B S hS X V),
      IsPullback p q f f := by
  let T := (SmallEtale.toOver B S hS X.1).obj V
  let a : yoneda.obj T ⟶ U.left.1 := f.left.hom
  have hcompat : a ≫ U.hom.hom = V.1.hom :=
    congrArg (fun g : (chartOver B S hS X V).left ⟶ X ↦ g.hom) f.w
  have hb : IsEtale B S hS V.1.hom := isEtale_of_presheaf_etale B S hS V.property
  have ha : IsEtale B S hS a :=
    isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS T) U.left.property
      X.property a V.1.hom U.hom.hom hb hU hcompat
  let : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hrep : yoneda.relativelyRepresentable a :=
    (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := U.left.1)).mp
      U.left.property.diagonal_representable a
  have h : IsPullback (yoneda.map (hrep.fst' a)) (yoneda.map (hrep.snd a)) a a :=
    hrep.isPullback' a
  let P : AlgebraicSpaces B S hS :=
    ⟨yoneda.obj (hrep.pullback a), isAlgebraicSpace_yoneda B S hS _⟩
  let p : P ⟶ (chartOver B S hS X V).left := ObjectProperty.homMk (yoneda.map (hrep.fst' a))
  let q : P ⟶ (chartOver B S hS X V).left := ObjectProperty.homMk (yoneda.map (hrep.snd a))
  have hpq : IsPullback p q f.left f.left :=
    IsPullback.of_map_of_faithful (ObjectProperty.ι (IsAlgebraicSpace B S hS)) h
  let W : SmallEtale B S hS X.1 := ⟨CostructuredArrow.mk (yoneda.map (hrep.fst' a) ≫ V.1.hom),
    presheaf_etale_of_isEtale B S hS (isEtale_comp B S hS
      (isEtale_of_isPullback B S hS q p f.left f.left hpq.flip ha) hb)⟩
  have hq : yoneda.map (hrep.snd a) ≫ V.1.hom = yoneda.map (hrep.fst' a) ≫ V.1.hom := by
    rw [← hcompat, ← Category.assoc, ← Category.assoc, ← h.w]
  exact ⟨W, Over.homMk p (ObjectProperty.hom_ext _ rfl), Over.homMk q (ObjectProperty.hom_ext _ hq),
    IsPullback.of_map_of_faithful (Over.forget X) hpq⟩

/-- For an algebraic space `U` étale over `X` and a morphism to `U` from an étale chart `V` of `X`,
the fibre product `V ×_U V` is an étale chart of `X`. -/
@[stacks 03H7 "the scheme self-intersection"]
theorem exists_scheme_chart_self_intersection {U : SpacesEtale B S hS X}
    {V : SmallEtale B S hS X.1} (f : (comparisonFunctor B S hS X).obj V ⟶ U) :
    ∃ (W : SmallEtale B S hS X.1)
      (p q : (comparisonFunctor B S hS X).obj W ⟶ (comparisonFunctor B S hS X).obj V),
      IsPullback p q f f := by
  let i := SpacesEtale.inclusion B S hS X
  let eV := eqToIso (comparisonFunctor_obj B S hS X V).symm
  obtain ⟨W, p, q, h⟩ := exists_isPullback_chartOver B S hS X (U := i.obj U) U.property
    (eV.hom ≫ i.map f)
  let eW := eqToIso (comparisonFunctor_obj B S hS X W).symm
  let g (r : chartOver B S hS X W ⟶ chartOver B S hS X V) :
      (comparisonFunctor B S hS X).obj W ⟶ (comparisonFunctor B S hS X).obj V :=
    ObjectProperty.homMk (eW.inv ≫ r ≫ eV.hom)
  refine ⟨W, g p, g q, IsPullback.of_map_of_faithful i ?_⟩
  apply IsPullback.of_iso h eW eV eV (Iso.refl _) <;> simp [g, i, SpacesEtale.inclusion]

end AlgebraicGeometry.Space
