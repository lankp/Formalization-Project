/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekComposition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekEtale
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Tags.Attribute

/-!
# The twisted inverse image, and dualizing complexes

## Main results

* `DCAG.Duality.isDualizingComplex_upperShriek_ftsHomToBase`: for a separated morphism `g` of
  finite type to a Noetherian scheme, `g^!` maps dualizing complexes to dualizing complexes.
* `DCAG.Duality.isDualizingComplex_properShriek`: the same for a proper morphism and the right
  adjoint of the derived direct image.
* `DCAG.Duality.nonempty_upperShriek_iso_pullback_of_etale`: for an étale morphism `g`, the
  functor `g^!` is the derived pullback.
* `DCAG.Duality.nonempty_compactificationUpperShriek_comp_iso`: $(g \circ f)^! \cong f^! \circ g^!$.
* `DCAG.Duality.nonempty_upperShriek_iso_properShriek`: for a proper morphism `g`, the
  functor `g^!` is the restriction of the right adjoint of the derived direct image.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A9Y, 0AA0, 0AA3, 0ATX, 0AU3, 0F41, 0FWI.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {Y W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), the twisted inverse image.

Source statement: "Let $W$ be a Noetherian scheme with a dualizing complex $\omega^\bullet_W$ and
$g\colon Y \to W$ be a separated morphism of finite type.  Then $g^!\omega^\bullet_W$ is a dualizing
complex on $Y$."

The functor `g^!` is AxiomMath's `DCAG.Duality.schemeShriek` ([Stacks, Tag 0A9Y]), formed with a
compactification `j` of `g`; the statement holds for each `j`.  There is one ([Stacks, Tag 0F41]),
and on bounded below complexes `g^!` does not depend on it ([Stacks, Tag 0AA0]).  The theorem is
AxiomMath's `DCAG.Duality.isDualizingComplex_upperShriek_obj` ([Stacks, Tag 0AA3]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, twisted inverse image)"]
theorem isDualizingComplex_upperShriek_ftsHomToBase (g : Y ⟶ W) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] (j : CompactificationOf (Over.mk g))
    (K : quasiCoherentDerivedCategory W) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((schemeShriek (ftsHomToBase g) j).obj K).obj :=
  isDualizingComplex_upperShriek_obj (ftsHomToBase g) j K hK

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), the twisted inverse image along a proper
morphism, where `g^!` is the right adjoint of the derived direct image.

It follows from `DCAG.Duality.isDualizingComplex_upperShriek_ftsHomToBase` with `Y` as its own
compactification.  The scheme `Y` is Noetherian since `g` is of finite type; it is an assumption
because `g^!` is formed for quasi-compact, quasi-separated schemes. -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, twisted inverse image, proper morphisms)"]
theorem isDualizingComplex_properShriek [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ W) [IsProper g]
    (K : quasiCoherentDerivedCategory W) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((properShriek g).obj K).obj := by
  have : IsProper (ftsHomToBase g).left := ‹IsProper g›
  have h := isDualizingComplex_upperShriek_ftsHomToBase g
    (properCompactification (ftsHomToBase g)) K hK
  exact isDualizingComplex_of_iso ((ObjectProperty.ι _).mapIso
    ((upperShriekProperIso (ftsHomToBase g)).app K)) h

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), the twisted inverse image along an étale
morphism.

Source statement: "If $g$ is étale, then $g^! \cong \mathbf{L}g^\ast$".

The isomorphism is one of functors on the bounded below complexes with quasi-coherent cohomology,
for each compactification `j` of `g`.  It is AxiomMath's
`DCAG.Duality.upperShriekIsoPullbackOfEtale` ([Stacks, Tag 0FWI]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, étale morphisms)"]
theorem nonempty_upperShriek_iso_pullback_of_etale (g : Y ⟶ W) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] [Etale g] (j : CompactificationOf (Over.mk g)) :
    Nonempty ((ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W ⥤ _) ⋙
        schemeShriek (ftsHomToBase g) j ≅
      (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W ⥤ _) ⋙
        quasiCoherentDerivedPullback' g) :=
  have : Etale (ftsHomToBase g).left := ‹Etale g›
  ⟨upperShriekIsoPullbackOfEtale (ftsHomToBase g) j⟩

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), the twisted inverse image along a
composition.

Source statement: "For a separated morphism of finite type $f\colon Y^\prime \to Y$, we have
$(g \circ f)^! \cong f^! \circ g^!$".

The morphisms `f` and `g` are any morphisms of schemes separated and of finite type over a
Noetherian scheme `S`; the source has `S = W`, the target of `g`.  The isomorphism is one of
functors on the bounded below complexes with quasi-coherent cohomology, for all compactifications
of $g \circ f$, `f` and `g`.  It is AxiomMath's `DCAG.Duality.upperShriekCompIsoAtModel`
([Stacks, Tag 0ATX]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, composition)"]
theorem nonempty_compactificationUpperShriek_comp_iso {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] {Y' Y Z : FTS S} (f : Y' ⟶ Y) (g : Y ⟶ Z)
    (k : CompactificationOf (Over.mk (f ≫ g).left))
    (j : CompactificationOf (Over.mk f.left)) (i : CompactificationOf (Over.mk g.left)) :
    Nonempty (compactificationUpperShriek (f ≫ g) k ≅
      upperShriekPlusAtModel i ⋙ compactificationUpperShriek f j) :=
  ⟨upperShriekCompIsoAtModel k j i⟩

/-- **Reminder 9.7 (2)** (`remind:vanishing-dualizing`), the twisted inverse image along a proper
morphism is the restriction of the right adjoint of the derived direct image.

Source statement: "Whenever $g^!$ is defined as in (1), it is the restriction of this right adjoint
to $D^+_{\operatorname{qc}}(W)$".

The functor $g^!$ of (1) is AxiomMath's `DCAG.Duality.compactificationUpperShriek`, the functor
`DCAG.Duality.schemeShriek` on the bounded below complexes with quasi-coherent cohomology.  It is
formed with a compactification `j` of `g`, and the isomorphism of functors exists for each `j`.  The
morphism `g` is any proper morphism of schemes separated and of finite type over a Noetherian scheme
`S`; the source has `S = W`.  The theorem combines AxiomMath's
`DCAG.Duality.compactificationUpperShriekIso` ([Stacks, Tag 0AA0]) with its
`DCAG.Duality.upperShriekProperIso` ([Stacks, Tag 0AU3]), where `Y` is its own
compactification. -/
@[paper Lan26m "remind:vanishing-dualizing" "(2, restriction)"]
theorem nonempty_upperShriek_iso_properShriek {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S]
    {Y W : FTS S} (g : Y ⟶ W) [IsProper g.left] (j : CompactificationOf (Over.mk g.left)) :
    Nonempty (compactificationUpperShriek g j ≅
      (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W.left ⥤ _) ⋙
        properShriek g.left) :=
  ⟨compactificationUpperShriekIso g j (properCompactification g) ≪≫
    Functor.isoWhiskerLeft _ (upperShriekProperIso g)⟩

end DCAG.Duality
