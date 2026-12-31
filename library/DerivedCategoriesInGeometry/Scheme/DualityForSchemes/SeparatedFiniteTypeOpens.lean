/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SeparatedFiniteTypeOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeNoetherian

/-!
# Affine opens of schemes of finite type

An affine open of an object of `FTS S`, for `S` quasi-separated, is an object of `FTS S` ([Stacks,
Tag 0F42]).

## Main definitions

* `AlgebraicGeometry.FTS.ofAffineOpen`: the affine open `U` of `X` as an object of `FTS S`.
* `AlgebraicGeometry.FTS.ofAffineOpenι`: its inclusion into `X`.
* `AlgebraicGeometry.FTS.homOfAffineOpens`: the restriction `U ⟶ V` of a morphism `f : X ⟶ Y`.

## References

* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.FTS

variable {S : Scheme.{u}} [QuasiSeparatedSpace S]

/-- The inclusion of an affine open of an object of `FTS S` is quasi-compact. -/
theorem quasiCompact_ι_of_isAffineOpen (X : FTS S) {U : X.left.Opens} (hU : IsAffineOpen U) :
    QuasiCompact U.ι :=
  have : IsAffine U.toScheme := hU
  quasiCompact_of_compactSpace _

/-- An affine open of an object of `FTS S`, as an object of `FTS S`. -/
abbrev ofAffineOpen (X : FTS S) (U : X.left.Opens) (hU : IsAffineOpen U) : FTS S :=
  haveI := quasiCompact_ι_of_isAffineOpen X hU
  FTS.mk (U.ι ≫ X.hom)

/-- The inclusion of an affine open, as a morphism of `FTS S`. -/
abbrev ofAffineOpenι (X : FTS S) (U : X.left.Opens) (hU : IsAffineOpen U) :
    ofAffineOpen X U hU ⟶ X :=
  MorphismProperty.Over.homMk U.ι rfl

/-- The inclusion of an affine open of an object of `FTS S` is an open immersion. -/
instance (X : FTS S) (U : X.left.Opens) (hU : IsAffineOpen U) :
    IsOpenImmersion (ofAffineOpenι X U hU).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

/-- The restriction of `f : X ⟶ Y` to affine opens `U ⊆ f⁻¹(V)`, as a morphism of `FTS S`. -/
abbrev homOfAffineOpens {X Y : FTS S} (f : X ⟶ Y) {U : X.left.Opens} (hU : IsAffineOpen U)
    {V : Y.left.Opens} (hV : IsAffineOpen V) (hUV : U ≤ f.left ⁻¹ᵁ V) :
    ofAffineOpen X U hU ⟶ ofAffineOpen Y V hV :=
  MorphismProperty.Over.homMk (f.left.resLE V U hUV) (by
    change f.left.resLE V U hUV ≫ V.ι ≫ Y.hom = U.ι ≫ X.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
    congr 1
    exact Over.w f.toCommaMorphism)

/-- The inclusion of `U` followed by `f` is the restriction `U ⟶ V` of `f` followed by the
inclusion of `V`. -/
theorem ofAffineOpenι_comp {X Y : FTS S} (f : X ⟶ Y) {U : X.left.Opens} (hU : IsAffineOpen U)
    {V : Y.left.Opens} (hV : IsAffineOpen V) (hUV : U ≤ f.left ⁻¹ᵁ V) :
    ofAffineOpenι X U hU ≫ f = homOfAffineOpens f hU hV hUV ≫ ofAffineOpenι Y V hV := by
  ext1
  exact (Scheme.Hom.resLE_comp_ι f.left (e := hUV)).symm

end AlgebraicGeometry.FTS
