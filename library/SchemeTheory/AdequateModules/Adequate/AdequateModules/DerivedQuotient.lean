/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/DerivedQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.OfAdjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.CohomologyOnSites.Adequate.AdequateModules.DerivedRestriction

/-!
# The quotient of the derived category of adequate modules by the parasitic part

Let `S` be a scheme and let `f : ((Sch/S)_τ, 𝒪) ⟶ (S_Zar, 𝒪_S)` be the morphism of ringed sites
of [Stacks, Tag 070U]. Write `𝒞` for the parasitic adequate `𝒪`-modules and `D_𝒞(𝒪)` for the
complexes in `D_Adeq(𝒪)` with parasitic cohomology, which is the kernel of `Rf_*`. This file
proves the argument of [Stacks, Tag 070X], the equivalence of derived categories

  `D_Adeq(𝒪)/D_𝒞(𝒪) ⟶ D_QCoh(S)`,

for an arbitrary ambient derived adjunction `L ⊣ R` preserving the two subcategories with unit
invertible on `D_QCoh(S)`. The statement for the derived functors of the morphism of
[Stacks, Tag 070U] themselves is
`DCAG.Adequate.BigSite.isLocalization_trW_derivedParasitic_derivedAdequateDirectImage` and
`DCAG.Adequate.BigSite.derivedAdequateParasiticQuotientEquivalence`, in
`StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.DerivedQuotientUnconditional`.

The source deduces it from the derived adjunction `Lf^* ⊣ Rf_*` with `Rf_* Lf^* ≅ id` of
[Stacks, Tag 070W] in three steps: `D_𝒞(𝒪)` is the kernel of `Rf_*`, so the functor descends;
the counit `Lf^*Rf_*X ⟶ X` becomes an isomorphism in the quotient, since `Rf_*` carries it to a
quasi-isomorphism; and `Hom_{D_Adeq(𝒪)/D_𝒞(𝒪)}(X, Y) ⟶ Hom_{D_QCoh(S)}(Rf_*X, Rf_*Y)` is
bijective because `Lf^*` provides an inverse. Those three steps are exactly the statement that
`Rf_*` is a localization functor, and they are available for an arbitrary right adjoint with a
fully faithful left adjoint.

## Main results

* `CategoryTheory.ObjectProperty.trW_isZero_iff_isIso` — a morphism of a pretriangulated
  category is an isomorphism exactly when its cone is a zero object.

## Implementation notes

**The ambient adjunction is a parameter.** The declarations of this file take an ambient
derived adjunction `L ⊣ R`, the two landing assertions `hL` and `hR`, and the invertibility
`hunit` of the ambient unit on `D_QCoh(S)` as arguments, so that they apply to any model of the
derived categories at any universe. For the derived functors of the morphism of
[Stacks, Tag 070U] on the standard models, all of these are proved
(`DCAG.Adequate.BigSite.derivedZariskiAdjunction`,
`DCAG.Adequate.BigSite.isIso_derivedZariskiAdjunction_unit_app`), and
`StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.DerivedQuotientUnconditional` states
[Stacks, Tag 070X] for them, with the pretriangulated structures of the two subcategories and the
triangulated structure of the restricted `Rf_*` constructed there.

**Full faithfulness of `Lf^*` needs the unit, not merely `Rf_* Lf^* ≅ id`.** An abstract
isomorphism `Lf^* ⋙ Rf_* ≅ 𝟭` does not make a left adjoint fully faithful. What does is the
invertibility of the *unit* of the restricted adjunction, which is
`DerivedCategoryB.isIso_restrictAdjunction_unit_app` from the hypothesis `hunit`; that is the
route taken here.

**Two descriptions of the class of morphisms.** The source quotients `D_Adeq(𝒪)` by the
triangulated subcategory `D_𝒞(𝒪) = ker Rf_*`, i.e. localizes at the morphisms whose cone lies
in that kernel. For a triangulated functor that class is the class of morphisms the functor
inverts, which is `Functor.trW_kernel_eq_inverseImage_isomorphisms`. Both descriptions are
carried: the statements at the inverted morphisms need no triangulated structure, while the
statements at the kernel take the pretriangulated structures of the two subcategories and the
triangulatedness of the restricted `R` as instance arguments.

## References

* [Stacks Project, Tag 070X](https://stacks.math.columbia.edu/tag/070X)
* [Stacks Project, Tag 070W](https://stacks.math.columbia.edu/tag/070W)
* [Stacks Project, Tag 070U](https://stacks.math.columbia.edu/tag/070U)
* [Stacks Project, Tag 06ZQ](https://stacks.math.columbia.edu/tag/06ZQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

/-! ### The cone of a morphism inverted by a triangulated functor -/

section Triangulated

universe v v' u u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A morphism of a pretriangulated category is an isomorphism exactly when its cone is a zero
object. -/
public theorem ObjectProperty.trW_isZero_iff_isIso {X Y : C} (f : X ⟶ Y) :
    ObjectProperty.trW (IsZero (C := C)) f ↔ IsIso f := by
  constructor
  · rintro ⟨Z, g, h, hT, hZ⟩
    exact ((Triangle.mk f g h).isZero₃_iff_isIso₁ hT).1 hZ
  · intro hf
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
    exact ⟨Z, g, h, hT, ((Triangle.mk f g h).isZero₃_iff_isIso₁ hT).2 hf⟩

/-- A triangulated functor inverts a morphism exactly when the cone of that morphism lies in the
kernel of the functor. -/
public theorem Functor.trW_kernel_iff_isIso_map (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {X Y : C} (f : X ⟶ Y) :
    ObjectProperty.trW F.kernel f ↔ IsIso (F.map f) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (IsZero (C := D)) :=
    ⟨fun e hX => hX.of_iso e.symm⟩
  exact (ObjectProperty.inverseImage_trW_iff (P := IsZero (C := D)) (F := F) f).trans
    (ObjectProperty.trW_isZero_iff_isIso _)

end Triangulated

end CategoryTheory

end
