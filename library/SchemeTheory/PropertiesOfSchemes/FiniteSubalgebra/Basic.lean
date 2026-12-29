/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteSubalgebra/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Subalgebra
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic
public import SchemeTheory.PropertiesOfSchemes.GabberColimit.Basic
public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Inputs
public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Quasicoherent
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Basic
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.AffineSpace
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeDominating.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.Generated
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraFiltered.Basic

/-!
# The finite quasi-coherent subalgebras of an integral algebra sheaf

Let `X` be a scheme and `A` a sheaf of commutative `𝒪_X`-algebras.  [Stacks, Tag 0817] presents
an *integral* quasi-coherent `A` as the directed colimit of its **finite** quasi-coherent
subalgebras.  [Stacks, Tag 05JT] presents a quasi-coherent `A` as the directed colimit of its
**finite type** quasi-coherent subalgebras.  When `A` is integral the two indexing categories are
the same, because a finite type subalgebra of an integral algebra sheaf is finite
(`DCAG.AlgebraicGeometry.IntegralSubalgebras.isFiniteType_iff_isFinite_of_mono`), and tag 0817
is tag 05JT transported along that identification.

This file supplies the missing vocabulary — the category of finite quasi-coherent subalgebras,
its diagram and its canonical cocone — and performs the transport.  No new mathematics: the
identification of the two predicates and both assertions of tag 05JT that are available are
proved elsewhere in the library with complete proofs; what is new is
`DCAG.AlgebraicGeometry.FiniteSubalgebras.FiniteSubalgebra` and its transport.

## Main definitions

* `FiniteSubalgebra A`: the full subcategory of `CategoryTheory.Subobject A` on the subobjects
  that are quasi-coherent and finite.
* `finiteSubalgebraDiagram A` and `finiteSubalgebraCocone A`: that category viewed as a diagram
  of algebra sheaves, and its canonical cocone with vertex `A` and the inclusions as components.
* `equivFiniteTypeSubalgebra`: for integral `A`, the equivalence with the category
  `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.FiniteTypeSubalgebra A` of tag 05JT.  It is the
  identity on objects and on morphisms; only the *property* carried by an object changes.

## Main results

* `isFiltered_finiteSubalgebra`: **the directedness assertion of [Stacks, Tag 0817]**, with no
  hypothesis on `X` whatsoever — not quasi-compactness, not quasi-separatedness, not affineness.
  It is
  `DCAG.AlgebraicGeometry.FiniteTypeSubalgebraFiltered.isFiltered_finiteTypeSubalgebra`, which
  is itself unconditional, transported along `equivFiniteTypeSubalgebra`.
* `exists_finiteSubalgebra_section_iff` and `exists_finiteSubalgebra_section_of_isAffine`: the
  affine sections statement in tag 0817's own vocabulary — a section comes from a finite
  quasi-coherent subalgebra exactly when it comes from a finite type one.

## The covering set of the tag

Part (1) of [Stacks, Tag 0817] covers *two* assertions, directedness and the colimit, so its
covering set is the two declarations `isFiltered_finiteSubalgebra` and
`nonempty_isColimit_finiteSubalgebraCocone`, and the attribute sits on both.  The tag's third
assertion is part (2), carried by
`DCAG.AlgebraicGeometry.Tag0817PartTwo.exists_small_index_finite_finitePresentation`.

Part (2) of the tag — an integral algebra sheaf as a colimit of algebra sheaves that are finite
*and of finite presentation* — is a separate assertion and is not proved here.  It **is** proved,
as `DCAG.AlgebraicGeometry.Tag0817PartTwo.exists_small_index_finite_finitePresentation`, which
carries the tag for that third assertion: part (1) at a `u`-small index together with
[Stacks, Tag 086N] at a `u`-small index, spliced by
`DCAG.FinitelyPresentableComposition.exists_directed_index_algebraSheaf`, whose presentability
hypothesis holds along those cocones by [Stacks, Tag 01ZC] carried across the relative-spectrum
anti-equivalence of [Stacks, Tag 01SA].  The splice does **not** need [Stacks, Tag 01BS] for
algebra sheaves, which remains absent.

The proposition that used to be the one input this file waited on — for `X` quasi-compact and
quasi-separated, `A` quasi-coherent, `V` an affine open and `x` a section of `A` over `V`, a
finite type quasi-coherent subalgebra of `A` **on the whole of `X`** having `x` among its
sections over `V` — is
`DCAG.AlgebraicGeometry.SubalgebraGeneratedByModule.exists_finiteTypeSubalgebra_section`, where
the subalgebra is the one generated by a finite type quasi-coherent submodule supplied by
[Stacks, Tag 01PF].

## Implementation notes

The transport is an equivalence rather than a rewrite of the defining predicate.  `IsFiltered`
and `CategoryTheory.Limits.IsColimit` both have transport lemmas along an equivalence
(`CategoryTheory.IsFiltered.of_equivalence` and
`CategoryTheory.Limits.IsColimit.whiskerEquivalence`), whereas rewriting the predicate inside
`IsFiltered (ObjectProperty.FullSubcategory _)` has to move the `Category` instance too.

`CategoryTheory.ObjectProperty.ιOfLE` is the identity on underlying subobjects, so
`CategoryTheory.ObjectProperty.ιOfLECompιIso` is `CategoryTheory.Iso.refl`; that is why the unit
and counit of `equivFiniteTypeSubalgebra` are componentwise `Iso.refl`, and why the whiskered
cocone of tag 05JT is `finiteSubalgebraCocone A` definitionally.

Both directions of the equivalence need integrality, in opposite ways: finite implies finite type
for any algebra sheaf (`DCAG.RelativeSpec.AlgebraSheaf.IsFinite.isFiniteType`), while finite
type implies finite only over an integral `A`, which is [Stacks, Tag 02JJ] on affine sections.

## References

* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 02JJ](https://stacks.math.columbia.edu/tag/02JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraicGeometry.FiniteSubalgebras

variable {X : Scheme.{u}}

/-- The property of a subobject of an algebra sheaf of being quasi-coherent and finite.  This is
the property cutting out the indexing category of [Stacks, Tag 0817]. -/
abbrev isQuasicoherentAndFinite (A : AlgebraSheaf X) : ObjectProperty (Subobject A) :=
  fun B => (B : AlgebraSheaf X).IsQuasicoherent ∧ (B : AlgebraSheaf X).IsFinite

/-- The property of a subobject of an algebra sheaf of being quasi-coherent and of finite type.
This is the property cutting out the indexing category of [Stacks, Tag 05JT], and it is the
defining property of `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.FiniteTypeSubalgebra`. -/
abbrev isQuasicoherentAndFiniteType (A : AlgebraSheaf X) : ObjectProperty (Subobject A) :=
  fun B => (B : AlgebraSheaf X).IsQuasicoherent ∧ (B : AlgebraSheaf X).IsFiniteType

/-- **The category of finite quasi-coherent subalgebras of an algebra sheaf.**  This is the full
subcategory of `CategoryTheory.Subobject A` on the subobjects whose underlying algebra sheaf is
quasi-coherent and finite.  It is the indexing category of [Stacks, Tag 0817]. -/
abbrev FiniteSubalgebra (A : AlgebraSheaf X) :=
  (isQuasicoherentAndFinite A).FullSubcategory

/-- The diagram consisting of all finite quasi-coherent subalgebras of `A`. -/
def finiteSubalgebraDiagram (A : AlgebraSheaf X) : FiniteSubalgebra A ⥤ AlgebraSheaf X :=
  ObjectProperty.ι _ ⋙ Subobject.underlying

/-- The canonical cocone of all finite quasi-coherent subalgebras of `A`, with vertex `A` and
with the inclusions of the subobjects as its components. -/
def finiteSubalgebraCocone (A : AlgebraSheaf X) : Cocone (finiteSubalgebraDiagram A) :=
  Cocone.mk A
    { app := fun B => B.obj.arrow
      naturality := fun _ _ f => Subobject.underlying_arrow f.hom }

/-- The diagram `finiteSubalgebraDiagram A` sends a finite subalgebra to its underlying algebra
sheaf. -/
@[simp]
theorem finiteSubalgebraDiagram_obj (A : AlgebraSheaf X) (B : FiniteSubalgebra A) :
    (finiteSubalgebraDiagram A).obj B = (B.obj : AlgebraSheaf X) :=
  rfl

/-- The vertex of `finiteSubalgebraCocone A` is `A`. -/
@[simp]
theorem finiteSubalgebraCocone_pt (A : AlgebraSheaf X) : (finiteSubalgebraCocone A).pt = A :=
  rfl

/-- The component of `finiteSubalgebraCocone A` at a finite subalgebra `B` is the inclusion of `B`
into `A`. -/
@[simp]
theorem finiteSubalgebraCocone_ι_app (A : AlgebraSheaf X) (B : FiniteSubalgebra A) :
    (finiteSubalgebraCocone A).ι.app B = B.obj.arrow :=
  rfl

/-- A quasi-coherent finite subobject of an algebra sheaf is quasi-coherent of finite type.  This
direction needs no hypothesis on the ambient algebra sheaf. -/
theorem isQuasicoherentAndFinite_le (A : AlgebraSheaf X) :
    isQuasicoherentAndFinite A ≤ isQuasicoherentAndFiniteType A :=
  fun _ hB => ⟨hB.1, hB.2.isFiniteType⟩

/-- A quasi-coherent finite type subobject of an **integral** algebra sheaf is finite.  This is
`DCAG.AlgebraicGeometry.IntegralSubalgebras.isFinite_subobject`, i.e. [Stacks, Tag 02JJ] on the
sections over the affine opens. -/
theorem isQuasicoherentAndFiniteType_le {A : AlgebraSheaf X} (hA : A.IsIntegral) :
    isQuasicoherentAndFiniteType A ≤ isQuasicoherentAndFinite A :=
  fun B hB => ⟨hB.1, IntegralSubalgebras.isFinite_subobject hA B hB.2⟩

/-- **For an integral algebra sheaf the indexing categories of tags 0817 and 05JT agree.**  The
equivalence is the identity on underlying subobjects and on morphisms; only the property recorded
by an object differs, and the two properties are equivalent by [Stacks, Tag 02JJ]. -/
def equivFiniteTypeSubalgebra {A : AlgebraSheaf X} (hA : A.IsIntegral) :
    FiniteSubalgebra A ≌ FiniteTypeSubalgebras.FiniteTypeSubalgebra A where
  functor := ObjectProperty.ιOfLE (isQuasicoherentAndFinite_le A)
  inverse := ObjectProperty.ιOfLE (isQuasicoherentAndFiniteType_le hA)
  unitIso := NatIso.ofComponents fun _ => Iso.refl _
  counitIso := NatIso.ofComponents fun _ => Iso.refl _

/-- **[Stacks, Tag 0817], the directedness assertion.**  The finite quasi-coherent subalgebras of
an integral quasi-coherent sheaf of commutative `𝒪_X`-algebras form a filtered category.

No hypothesis on `X` is used: not quasi-compactness, not quasi-separatedness, not Noetherian and
not affineness.  This is
`DCAG.AlgebraicGeometry.FiniteTypeSubalgebraFiltered.isFiltered_finiteTypeSubalgebra`,
which is unconditional, transported along `equivFiniteTypeSubalgebra`.

This is one of the two declarations covering part (1) of the tag; the other is
`nonempty_isColimit_finiteSubalgebraCocone`. -/
@[stacks 0817 "part (1), the directedness assertion: the finite quasi-coherent subalgebras of an
integral quasi-coherent algebra sheaf form a filtered category; no hypothesis on X"]
theorem isFiltered_finiteSubalgebra (A : AlgebraSheaf X) (hAqc : AlgebraSheaf.IsQuasicoherent A)
    (hAint : A.IsIntegral) : IsFiltered (FiniteSubalgebra A) :=
  have := FiniteTypeSubalgebraFiltered.isFiltered_finiteTypeSubalgebra A hAqc
  IsFiltered.of_equivalence (equivFiniteTypeSubalgebra hAint).symm

/-- **For an integral algebra sheaf, coming from a finite subalgebra and coming from a finite
type subalgebra are the same condition on a section.**  Both directions are the object-level
inclusions of `equivFiniteTypeSubalgebra`, which leave the subobject and its inclusion morphism
untouched; this is what lets the affine sections statement of [Stacks, Tag 05JT] be read as the
affine sections statement of [Stacks, Tag 0817]. -/
theorem exists_finiteSubalgebra_section_iff {A : AlgebraSheaf X} (hAint : A.IsIntegral)
    {U : X.Opens} (x : A.right.obj.obj (op U)) :
    (∃ (B : FiniteSubalgebra A) (y : (B.obj : AlgebraSheaf X).right.obj.obj (op U)),
        B.obj.arrow.right.hom.app (op U) y = x) ↔
      ∃ (B : FiniteTypeSubalgebras.FiniteTypeSubalgebra A)
        (y : (B.obj : AlgebraSheaf X).right.obj.obj (op U)),
          B.obj.arrow.right.hom.app (op U) y = x := by
  constructor
  · rintro ⟨B, y, hy⟩
    exact ⟨⟨B.obj, isQuasicoherentAndFinite_le A B.obj B.property⟩, y, hy⟩
  · rintro ⟨B, y, hy⟩
    exact ⟨⟨B.obj, isQuasicoherentAndFiniteType_le hAint B.obj B.property⟩, y, hy⟩

end DCAG.AlgebraicGeometry.FiniteSubalgebras

end
