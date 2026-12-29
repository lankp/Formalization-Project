/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebraJoin/Directedness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subobject.Limits
public import Preliminaries.Categories.Images.Sheaf
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Subobject
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.Generated
public import SchemeTheory.PropertiesOfSchemes.SectionEpiAffine.AlgebraSheaf

/-!
# Directedness of the finite type quasi-coherent subalgebras, from three named inputs

Let `X` be a scheme and `A` a sheaf of commutative `𝒪_X`-algebras.  This file reduces **both**
assertions of [Stacks, Tag 05JT] to a short, explicitly named list of open statements, and proves
everything that separates the tag from that list.

The reduction locates the actual difficulty.
`CategoryTheory.Limits.HasImages (CategoryTheory.Under X.sheaf)` is not an obstruction; it
is available (`DCAG.SheafImages.hasImagesTopCatSheaf`), and so is the join of two arbitrary
subobjects.  What directedness needs is not the *existence* of the join but that the join lands
back inside the finite type quasi-coherent subalgebras, and that is a statement about images of
*algebra sheaves*, not about the subobject lattice.

## The three inputs

* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.ImageIsQuasicoherent`: the image of a morphism
  of quasi-coherent algebra sheaves is quasi-coherent.
* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.ImageIsLocallySurjective`: the corestriction of
  a morphism of algebra sheaves to its image is locally surjective.
* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.CoprodIsQuasicoherentFiniteType`: the coproduct
  of two quasi-coherent algebra sheaves of finite type -- their tensor product over `𝒪_X` -- is
  again quasi-coherent and of finite type.

The first two are shared with the colimit assertion.  **The third is needed by directedness
alone and is not implied by the first two**: `isFiniteType_of_isLocallySurjective` reads finite
typeness of an image off its *source*, and the source of the map whose image is the join is the
coproduct, which in a category of sheaves is again a sheafification.  Its fibrewise content is
already in Mathlib -- `Algebra.FiniteType.baseChange` composed with `Algebra.FiniteType.trans` --
so what is open is the identification of the sections of the coproduct sheaf over an affine open
with the tensor product of the sections, not any commutative algebra.

**The third input is stated twice, and the weaker form is the one to discharge.**
`DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.ExistsFiniteTypeDominating` asks only that two
quasi-coherent finite type algebra sheaves over `A` be dominated by *some* quasi-coherent finite
type algebra sheaf over `A`, not that the ambient coproduct be one.  The coproduct input implies
it (`existsFiniteTypeDominating_of_coprod`) and the converse is not claimed.  This matters
because the ambient coproduct is a sheafification while the coproduct in the full subcategory of
*quasi-coherent* algebra sheaves is quasi-coherent by construction, and that subcategory is
already understood at this pin: `DCAG.AffineAlgebraEquivalence.affineQuasicoherentEquivalence`
is an unconditional anti-equivalence between it and the schemes affine over `X`, under which a
coproduct of algebras is a fibre product of affine morphisms.  Only the `∃`-shaped assertions can
be weakened this way; `supClosed_of_imageData` genuinely needs the ambient coproduct, because
`CategoryTheory.Subobject.semilatticeSup`'s `⊔` is defined from it.

## Main results

* `isFiniteType_unitAlgebra`: the structure sheaf, as an algebra over itself, is of finite type.
  Together with `DCAG.SectionEpiAffine.isQuasicoherent_unitAlgebra` this makes the initial
  algebra sheaf an admissible source, which is what nonemptiness is built from.
* `nonempty_finiteTypeSubalgebra`: `FiniteTypeSubalgebra A` is nonempty, from the first two
  inputs only.

## Implementation notes

`nonempty_finiteTypeSubalgebra` needs **only** the two image inputs, while the upper bound needs
all three.  The split is deliberate and is the point of stating the inputs separately: the
witness for nonemptiness is the image of the initial algebra sheaf `Under.mk (𝟙 X.sheaf)`, whose
structure map is an identity, so no coproduct is involved and no tensor product has to be
identified.

`exists_join_of_imageData` is proved **without** `sup_eq_imageSubobject_coprodDesc` and without
`CategoryTheory.Subobject.semilatticeSup`: the upper bound is produced directly as
`CategoryTheory.Subobject.imageSubobject` of the coproduct morphism, and the two inequalities are
`CategoryTheory.Subobject.le_mk_of_comm` applied to `coprod.inl ≫ factorThruImage` and
`coprod.inr ≫ factorThruImage`.  So directedness never needs the subobject lattice to be
complete, only the one image -- and `isFilteredOrEmpty_of_exists_join` consumes exactly that
`∃`-shape.  `supClosed_of_imageData` is supplied in addition because
`DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.SupClosed` is the shape the rest of the tree was
built against; it is strictly the longer route.

Dot notation is not available on an `image`: the type of `CategoryTheory.Limits.image φ` is
inferred as the unfolded `CategoryTheory.Comma`, not as
`DCAG.RelativeSpec.AlgebraSheaf X`, so `(image φ).IsFiniteType` is an invalid projection and
the properties have to be named as `DCAG.RelativeSpec.AlgebraSheaf.IsFiniteType (image φ)`.
The same applies to `Under.mk (𝟙 X.sheaf)`.

## What is not done

The three inputs are not proved here, and no `stacks` attribute is attached: every statement
below carries hypotheses that [Stacks, Tag 05JT] does not.  The colimit assertion additionally
rests on the affine sections statement written out at
`library/SchemeTheory/PropertiesOfSchemes/FiniteTypeSubalgebraJoin/Generated.lean`, whose own inputs
are
[Stacks, Tag 01PG] for modules and the surjectivity half of [Stacks, Tag 01YB].

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec

universe v u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubalgebras

variable {X : Scheme.{u}}

/-! ### Instance synthesis at the consumer's spelling

`DCAG.SheafImages.hasImagesTopCatSheaf` provides images at the `TopCat.Sheaf` spelling, but an
instance that exists and is not *found* at the spelling a consumer writes is worth nothing, and
this has twice gone wrong in this directory.  These three record that the chain is traversed by
instance search at `DCAG.RelativeSpec.AlgebraSheaf X`, which is where the join is used. -/

/-! ### The initial algebra sheaf -/

/-- **The structure sheaf, as an algebra over itself, is of finite type.**  Its structure
morphism is the identity, so over every affine open the ring map whose finite typeness is tested
is the identity ring map.

This is the finite type counterpart of
`DCAG.SectionEpiAffine.isQuasicoherent_unitAlgebra`, and the pair of them is what makes
`Under.mk (𝟙 X.sheaf)` an admissible source for `isFiniteType_image`. -/
theorem isFiniteType_unitAlgebra (X : Scheme.{u}) :
    AlgebraSheaf.IsFiniteType (X := X) (Under.mk (𝟙 X.sheaf)) := fun _ _ =>
  RingHom.FiniteType.id _

/-- The canonical morphism from the initial algebra sheaf `𝒪_X` to an algebra sheaf `A`, namely
the structure morphism of `A` read as a morphism under `𝒪_X`. -/
def unitAlgebraHom (A : AlgebraSheaf X) : (Under.mk (𝟙 X.sheaf) : AlgebraSheaf X) ⟶ A :=
  Under.homMk A.hom (by simp)

/-! ### The three inputs -/

/-- **Input 1.** The image of a morphism of quasi-coherent algebra sheaves is quasi-coherent.

Unwinding `DCAG.SheafImages.hasImages`, the image of a morphism of sheaves is the
sheafification of the image presheaf; quasi-coherence of it is the identification of the
underlying module of that image algebra sheaf with the image of the underlying module morphism,
where `DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel` and
`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_cokernel` then apply. -/
def ImageIsQuasicoherent (X : Scheme.{u}) : Prop :=
  ∀ (C D : AlgebraSheaf X) (φ : C ⟶ D), AlgebraSheaf.IsQuasicoherent C →
    AlgebraSheaf.IsQuasicoherent D → AlgebraSheaf.IsQuasicoherent (image φ)

/-- **Input 2.** The corestriction of a morphism of algebra sheaves to its image is locally
surjective.  Without this
`DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.isFiniteType_of_isLocallySurjective` cannot be
applied to an image at all. -/
def ImageIsLocallySurjective (X : Scheme.{u}) : Prop :=
  ∀ (C D : AlgebraSheaf X) (φ : C ⟶ D), Sheaf.IsLocallySurjective (factorThruImage φ).right

/-! ### Images of algebra sheaves -/

/-- **The image of a quasi-coherent algebra sheaf of finite type is of finite type.**  Granted
the two image inputs, the corestriction `C ⟶ image φ` is a locally surjective morphism of
quasi-coherent algebra sheaves, so
`DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.isFiniteType_of_isLocallySurjective` applies.

No hypothesis on `X` is used. -/
theorem isFiniteType_image (h₁ : ImageIsQuasicoherent X) (h₂ : ImageIsLocallySurjective X)
    {C D : AlgebraSheaf X} (φ : C ⟶ D) (hC : AlgebraSheaf.IsQuasicoherent C)
    (hD : AlgebraSheaf.IsQuasicoherent D) (hCft : AlgebraSheaf.IsFiniteType C) :
    AlgebraSheaf.IsFiniteType (image φ) :=
  isFiniteType_of_isLocallySurjective (factorThruImage φ) hC (h₁ C D φ hC hD) (h₂ C D φ) hCft

/-- The image of a morphism into `A` out of a quasi-coherent algebra sheaf of finite type, as an
object of `FiniteTypeSubalgebra A`. -/
def ofImage (h₁ : ImageIsQuasicoherent X) (h₂ : ImageIsLocallySurjective X) {A C : AlgebraSheaf X}
    (φ : C ⟶ A) (hC : AlgebraSheaf.IsQuasicoherent C) (hA : AlgebraSheaf.IsQuasicoherent A)
    (hCft : AlgebraSheaf.IsFiniteType C) : FiniteTypeSubalgebra A :=
  ofMono (image.ι φ) (h₁ C A φ hC hA) (isFiniteType_image h₁ h₂ φ hC hA hCft)

/-- The subobject underlying `ofImage h₁ h₂ φ hC hA hCft` is the image of `φ`. -/
@[simp]
theorem ofImage_obj (h₁ : ImageIsQuasicoherent X) (h₂ : ImageIsLocallySurjective X)
    {A C : AlgebraSheaf X} (φ : C ⟶ A) (hC : AlgebraSheaf.IsQuasicoherent C)
    (hA : AlgebraSheaf.IsQuasicoherent A) (hCft : AlgebraSheaf.IsFiniteType C) :
    (ofImage h₁ h₂ φ hC hA hCft).obj = Subobject.mk (image.ι φ) :=
  rfl

/-! ### Nonemptiness -/

/-- **The finite type quasi-coherent subalgebras of a quasi-coherent algebra sheaf are
nonempty**, granted the two image inputs.

The witness is the image of the initial algebra sheaf `𝒪_X`, i.e. the subalgebra generated by no
sections.  This needs **neither** the coproduct input **nor** any hypothesis on `X`: the source
is `Under.mk (𝟙 X.sheaf)`, which is quasi-coherent by
`DCAG.SectionEpiAffine.isQuasicoherent_unitAlgebra` and of finite type by
`isFiniteType_unitAlgebra`, so no tensor product has to be identified.

`CategoryTheory.Subobject.orderBot` is *not* an alternative: it needs
`CategoryTheory.Limits.InitialMonoClass (CategoryTheory.Under X.sheaf)`, i.e. that every algebra
sheaf has injective structure morphism, which is false. -/
theorem nonempty_finiteTypeSubalgebra (h₁ : ImageIsQuasicoherent X)
    (h₂ : ImageIsLocallySurjective X) (A : AlgebraSheaf X)
    (hA : AlgebraSheaf.IsQuasicoherent A) : Nonempty (FiniteTypeSubalgebra A) :=
  ⟨ofImage h₁ h₂ (unitAlgebraHom A) (DCAG.SectionEpiAffine.isQuasicoherent_unitAlgebra X) hA
    (isFiniteType_unitAlgebra X)⟩

end DCAG.AlgebraicGeometry.FiniteTypeSubalgebras

end
