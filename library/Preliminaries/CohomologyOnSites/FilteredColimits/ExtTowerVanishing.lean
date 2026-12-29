/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/FilteredColimits/ExtTowerVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Killing an `Ext` class along a tower of short exact sequences

Let `A` be an abelian category, let `Y` be an object of `A`, and let

```text
0 ⟶ Z (i+1) ⟶ P i ⟶ Z i ⟶ 0
```

be a tower of short exact sequences indexed by `i : ℕ` — the shape produced by the opcycles of a
resolution. This file proves that a class `e : Ext^(n+1) (Z 0) Y` vanishes as soon as

* `e` dies after restriction to `P 0`;
* `Ext^q (P i) Y = 0` whenever `i, q > 0` and `i + q = n + 1` (the off-diagonal vanishing);
* every map `Z (n+1) ⟶ Y` extends along `Z (n+1) ⟶ P n` (the one extension that has to be
  produced by hand, at the end of the tower).

That is `ext_eq_zero_of_exact_tower`: a dévissage which walks the class down the tower, shifting
the tower by one at each step, and in which the two vanishing inputs are exactly those supplied by
the cohomological hypotheses of Stacks 0GN3.

The extension input is in turn supplied, when `Y` is a filtered colimit of injective objects, by
`exists_extension_of_opcycles_filtered_colimit`: a map out of `Z (n+1) = X.opcycles (n+1)` into
such a colimit factors through a finite stage, because `Hom(X_{n+1}, -)` and `Hom(X_{n+2}, -)`
commute with the colimit, and once at a stage it extends by injectivity.

## Main results

* `DCAG.Cohomology.ColimitsOfCohomology.ext_eq_zero_of_iso_first`: vanishing of `Ext` out of an
  object transports along an isomorphism of that object.

Injectivity of the stages is stronger than any of this needs, and the three statements below
weaken it to what the proofs consume. In
`exists_extension_of_cokernel_filtered_colimit_of_extension` and
`exists_extension_of_opcycles_filtered_colimit_of_extension` the stages are asked only for the one
extension the argument performs; in `isZero_extFunctorObj_colimit_of_isZero` only for the vanishing
that injectivity was used to produce. The extension hypothesis is then itself a vanishing
statement, by `exists_extension_of_exact_tower_of_ext_eq_zero`: along a tower of short exact
sequences the obstruction `Ext^1 (Z (n+1), Y)` to extending a map out of the top is
`Ext^(n+1) (Z 0, Y)`, so a `Y` which is merely *acyclic* against the tower — rather than
injective — supports the dévissage.

* `DCAG.Cohomology.ColimitsOfCohomology`
  `.exists_extension_of_cokernel_filtered_colimit_of_extension`
* `DCAG.Cohomology.ColimitsOfCohomology`
  `.exists_extension_of_opcycles_filtered_colimit_of_extension`

## Implementation notes

`Hom`-sets are handled through `CategoryTheory.preadditiveCoyoneda`, whose values are abelian
groups, so that "a map into a filtered colimit comes from a stage" is literally the concreteness
of filtered colimits of abelian groups (`CategoryTheory.Limits.Concrete.colimit_exists_rep` and
`CategoryTheory.Limits.Concrete.colimit_exists_of_rep_eq`) transported along the comparison map
`colimit.post`. Accordingly the ambient category is taken at the universe convention
`A : Type (u + 1)` with `Category.{u} A`, which is the convention of a category of sheaves of
`u`-small abelian groups on a `u`-small site.

The induction in `ext_eq_zero_of_exact_tower` generalises the tower itself, not the degree alone:
at the inductive step the tower is replaced by its shift `i ↦ Z (i + 1)`, `i ↦ P (i + 1)`, which
is what keeps the extension hypothesis — a statement about the far end of the tower — unchanged.

## References

* [Stacks Project, Tag 0GN3](https://stacks.math.columbia.edu/tag/0GN3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Cohomology.ColimitsOfCohomology

/-! ### The dévissage -/

/-- Vanishing of `Ext` out of an object transports along an isomorphism of that object. -/
public lemma ext_eq_zero_of_iso_first {A : Type*} [Category* A] [Abelian A] [HasExt.{u} A]
    {X X' Y : A} (e : X ≅ X') (q : ℕ)
    (h : ∀ a : Abelian.Ext.{u} X' Y q, a = 0) (a : Abelian.Ext.{u} X Y q) : a = 0 := by
  have hz := h ((Abelian.Ext.mk₀ e.inv).comp a (zero_add q))
  have hz' := congrArg
    (fun b : Abelian.Ext.{u} X' Y q => (Abelian.Ext.mk₀ e.hom).comp b (zero_add q)) hz
  simpa only [Abelian.Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Abelian.Ext.mk₀_id_comp,
    Abelian.Ext.comp_zero] using hz'

end DCAG.Cohomology.ColimitsOfCohomology

end
