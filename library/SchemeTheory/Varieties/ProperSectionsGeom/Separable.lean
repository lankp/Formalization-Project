/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSectionsGeom/Separable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.Separable
public import Preliminaries.CommutativeAlgebra.Separable.TFAE
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Separable factors of global sections

Let `X` be a geometrically reduced proper scheme over a field `k`. Every field occurring in a
finite product decomposition of the ring of global sections of `X` is a finite separable extension
of `k`.

## Main results

All of these live in the namespace `DCAG.AlgebraicGeometry.ProperSectionsGeom`.

* `algebraMap_stalk_apply`: the `k`-algebra structure of a stalk of `X`, as used by
  `AlgebraicGeometry.isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk`, is the germ of the
  `k`-algebra structure of the global sections.

## Implementation notes

Finiteness of each factor is already part of `GlobalSectionsFieldDecomposition`; the result here
supplies its separability. The decomposition is an argument, so the result applies to any
presentation of the global sections of the form provided by the reduced-sections part of Tag
0BUG, rather than only to the chosen presentation.

The proof does **not** use degree-zero flat base change for cohomology (Stacks Tag 02KH), which
the Stacks proof uses in order to see `Γ(X, ⊤) ⊗[k] k'` inside `Γ(X_{k'}, ⊤)`.  That input is
Mathlib's `AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right`, instantiated
at the top open by `DCAG.AlgebraicGeometry.GlobalSectionsBaseChange.isPushout_appTop`, and it is
not needed here.  Instead the geometric reducedness of a factor is read off a *stalk* of `X`:

* the idempotent `e` cutting out the `i`-th factor is nonzero, and `X` is reduced (a geometrically
  reduced scheme over a field is reduced), so `X.basicOpen e` is nonempty;  pick `x` in it;
* the germ at `x` of a global section is a `k`-algebra map `Γ(X, ⊤) ⟶ 𝒪_{X,x}`
  (`algebraMap_stalk_apply`) sending `e` to a unit, hence — `e` being idempotent — to `1`, so by
  `piSingleAlgHom` it induces a `k`-algebra map from the `i`-th factor to `𝒪_{X,x}`;
* that map is injective, the factor being a field and the stalk being nonzero, and `𝒪_{X,x}` is
  geometrically reduced over `k` by Tag 035W
  (`AlgebraicGeometry.isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk`), so the factor is
  geometrically reduced over `k` by `Algebra.IsGeometricallyReduced.of_injective`.

Separability then comes from Tag 030W (`Algebra.isSeparableExtension_tfae`), whose fourth
condition is geometric reducedness and whose first is `Algebra.IsSeparableExtension`;  for a
*finite* extension the latter is Mathlib's `Algebra.IsSeparable`, which is
`isSeparable_of_isSeparableExtension`:  a transcendence basis of an algebraic extension is empty,
so the separably-generated condition at `⊤` degenerates to separability over `k` itself.

`GlobalSectionsFieldDecomposition` is only the shape in which the decomposition is handed to us;
nothing about it is proved here.  `globalSectionsFieldDecomposition_of_isReduced` in
`SchemeTheory.Varieties.ProperSectionsGeom.ReducedSections`, which carries clause (3) of
the tag, builds one for every reduced proper `X`.

## References

* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
* [Stacks Project, Tag 030W](https://stacks.math.columbia.edu/tag/030W)
* [Stacks Project, Tag 035W](https://stacks.math.columbia.edu/tag/035W)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.ProperSectionsGeom

/-- An algebraic, separably generated field extension is separable in Mathlib's sense:  a
transcendence basis of an algebraic extension is empty, so the separable subextension it generates
is the base field itself. -/
theorem isSeparable_of_isSeparablyGenerated (k F : Type*) [Field k] [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] [Algebra.IsSeparablyGenerated k F] : Algebra.IsSeparable k F := by
  obtain ⟨s, hs, hsep⟩ :=
    Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := F)
  have hempty : IsEmpty s := hs.1.isEmpty_of_isAlgebraic
  have hs0 : s = ∅ := Set.isEmpty_coe_sort.mp hempty
  subst hs0
  rw [IntermediateField.adjoin_empty] at hsep
  have := hsep
  refine Algebra.IsSeparable.of_equiv_equiv
    (IntermediateField.botEquiv k F).toRingEquiv (RingEquiv.refl F) ?_
  ext y
  change algebraMap k F ((IntermediateField.botEquiv k F) y) = y.1
  exact congrArg Subtype.val ((IntermediateField.botEquiv k F).symm_apply_apply y)

/-- The `k`-algebra structure that a scheme over `k` induces on its stalk at a point — the one
`AlgebraicGeometry.isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk` is stated for — is
the germ at that point of the `k`-algebra structure on the global sections.  In other words, taking
germs at `x` is a homomorphism of `k`-algebras. -/
theorem algebraMap_stalk_apply (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (x : X) :
    letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
    letI : Algebra k (X.presheaf.stalk x) :=
      letI : Algebra k ((Spec (.of k)).presheaf.stalk (f.base x)) :=
        StructureSheaf.stalkAlgebra k (f.base x)
      ((f.stalkMap x).hom.comp
        (algebraMap k ((Spec (.of k)).presheaf.stalk (f.base x)))).toAlgebra
    ∀ c : k, algebraMap k (X.presheaf.stalk x) c
      = X.presheaf.germ ⊤ x trivial (algebraMap k Γ(X, ⊤) c) := by
  intro c
  change (f.stalkMap x) (StructureSheaf.toStalk k (f.base x) c) = _
  exact ConcreteCategory.congr_hom
    (Scheme.Hom.germ_stalkMap f (⊤ : (Spec (.of k)).Opens) x trivial)
    ((Scheme.ΓSpecIso (.of k)).inv c)

end DCAG.AlgebraicGeometry.ProperSectionsGeom

end
