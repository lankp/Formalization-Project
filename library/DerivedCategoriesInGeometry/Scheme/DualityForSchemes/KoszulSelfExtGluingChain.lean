/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulSelfExtGluingChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtGluingSteps
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulSelfExtIteratedContractionStalk
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorAlgebraSliceComparisonGluing
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescentTransport

/-!
# The exterior algebra property from the Koszul complex over an open to the whole space

Let `α : O_X ↠ O_X/𝓘` be a quotient of the structure sheaf, `I` a K-injective resolution of `O_X/𝓘`
and `f₁, …, f_r` sections over an open `U` that generate `𝓘` there. If the composition-product
algebra of the Koszul complex of the `fᵢ` is the exterior algebra of its degree-one piece, then so
is the restriction to `Opens X / U` of the composition-product algebra of `I`, both taken over
`O_X/𝓘`.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isExteriorAlgebra_id_over_descend_koszulChain`: the
  statement above.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isExteriorAlgebra_id_over_descend_koszul`,
  `DCAG.AlgebraicGeometry.RegularIdealSheaf.isExteriorAlgebra_genOver_descend_koszul`: the
  conclusion for a sequence whose Koszul complex is a resolution, for two choices of the generator.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex

universe u

namespace SheafOfModules.GradedAlgebra

section RingIsoIdentity

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {O R₁ R₂ : Sheaf J RingCat.{u}}
  (α₁ : O ⟶ R₁) [hα₁ : Presheaf.IsLocallySurjective J α₁.hom]
  (α₂ : O ⟶ R₂) [hα₂ : Presheaf.IsLocallySurjective J α₂.hom]
  (θ : R₁ ⟶ R₂) (hθ : α₁ ≫ θ = α₂) (B : GradedAlgebra.{u, u} O)
  (hB₁ : ∀ (n : ℤ) (V : Cᵒᵖ) (b : O.obj.obj V), b ∈ RingHom.ker (α₁.hom.app V).hom →
    ∀ m : (B.piece n).val.obj V, b • m = 0)
  (hB₂ : ∀ (n : ℤ) (V : Cᵒᵖ) (b : O.obj.obj V), b ∈ RingHom.ker (α₂.hom.app V).hom →
    ∀ m : (B.piece n).val.obj V, b • m = 0)

include hθ in
/-- The identity-generator form of the transport of the universal property along an
identification of the quotient the algebra is descended along. If the descent of `B` along one
locally surjective quotient map is the exterior algebra of its own degree-one piece, so is its
descent along a second one identified with the first by a locally surjective comparison carrying
the one quotient map to the other. -/
theorem isExteriorAlgebra_id_descend_of_ringIso [hθ' : Presheaf.IsLocallySurjective J θ.hom]
    (h : IsExteriorAlgebra (descend α₁ B hB₁) (𝟙 ((descend α₁ B hB₁).piece 1))) :
    IsExteriorAlgebra (descend α₂ B hB₂) (𝟙 ((descend α₂ B hB₂).piece 1)) := by
  refine isExteriorAlgebra_descend_of_ringIso α₁ α₂ θ hθ B hB₁ hB₂ ?_
  exact IsExteriorAlgebra.of_id_of_isIso _ h

end RingIsoIdentity

section SliceGenerator

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {B : GradedAlgebra.{u, u} R}

/-- If the restriction of a sheaf of graded algebras to a slice site is the exterior algebra of its
degree-one piece, it is so at the restriction of the identity generator. -/
theorem IsExteriorAlgebra.genOver_id (V : C)
    (h : IsExteriorAlgebra (B.over V) (𝟙 ((B.over V).piece 1))) :
    IsExteriorAlgebra (B.over V) (genOver (𝟙 (B.piece 1)) V) :=
  have : IsIso (genOver (𝟙 (B.piece 1)) V) :=
    inferInstanceAs (IsIso ((_root_.SheafOfModules.overFunctor.{u} R V).map
      (𝟙 (B.piece 1))))
  IsExteriorAlgebra.of_id_of_isIso _ h

end SliceGenerator

end SheafOfModules.GradedAlgebra

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

open DCAG.Sites DCAG.SheafOfModules DCAG.RegularSequence
open DCAG.RegularSequence.KoszulChainData
open _root_.SheafOfModules.GradedAlgebra

attribute [local instance] HasDerivedCategory.standard

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    HasSheafify ((Opens.grothendieckTopology X.carrier).over V) AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    ((Opens.grothendieckTopology X.carrier).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology ↥U) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (Opens.grothendieckTopology ↥U) CommRingCat.{u}]
  [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}]
  {r : ℕ} (f : Fin r → X.presheaf.obj (op U))
  {A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology ↥(openSubspace U).carrier)
    (koszulFreeSheaf (openSubspace U).sheaf r)}
  (K : KoszulChainData.{u, u, u} A
    (koszulHomOfSections (openSubspace U).sheaf fun j ↦ sectionOnRestriction X U (f j)))
  [QuasiIso K.augmentation]

/-- The quotient map of the structure sheaf of `X|_U` that the local statements over `U`
descend along: the quotient by the sheaf of ideals the Koszul morphism of `f₁, …, f_r`
generates there. -/
abbrev koszulOpenSubspaceQuotient :
    openSubspaceRing U ⟶
      DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u}
        (quotientRingSheaf.{u, u, u} (koszulOpenSubspaceIdeal U f)) :=
  quotientRingHom (koszulOpenSubspaceIdeal U f)

/-- A sheaf of graded algebras on the slice site over `U`, as a sheaf of graded algebras over
`DCAG.SheafOfModules.openSubspaceRing` on the open subspace. -/
abbrev openSubspaceSliceAlgebra
    (B : _root_.SheafOfModules.GradedAlgebra.{u, u}
      ((structureSheafRing X).over U)) :
    _root_.SheafOfModules.GradedAlgebra.{u, u} (openSubspaceRing U) :=
  openSubspaceGradedAlgebra U B

section Links

variable {F : _root_.SheafOfModules.{u} (structureSheafRing X)}
  (Φ : F ⟶ _root_.SheafOfModules.unit (structureSheafRing X))
  (hgen : ∀ W : (Over U)ᵒᵖ,
    sectionIdeal (sliceIdealOfSections U f) W =
      sectionIdeal (idealOfHom (O := X.sheaf.over U)
        ((_root_.SheafOfModules.overFunctor.{u}
          (structureSheafRing X) U).map Φ)) W)
  (I : CochainComplex (_root_.SheafOfModules.{u}
    (structureSheafRing X)) ℤ) (hI : I.IsKInjective)
  (e : DerivedCategory.Q.obj
      ((single (_root_.SheafOfModules.{u} (structureSheafRing X))
        (ComplexShape.up ℤ) 0).obj (cokernel Φ)) ≅
    DerivedCategory.Q.obj I)

omit [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}] in
include K hgen hI e in
/-- The composition-product algebra of the restriction to `U` of a global resolution is
annihilated by the sheaf of ideals. The comparison of the two models over `U` identifies its
pieces with those of the Koszul algebra, where the annihilation is
`DCAG.RegularSequence.KoszulChainData.smul_homologyPiece_eq_zero`. -/
theorem smul_openSubspaceRestrictComplex_piece_eq_zero (n : ℤ) (V : (Opens ↥U)ᵒᵖ)
    (b : (openSubspaceRing U).obj.obj V)
    (hb : b ∈ RingHom.ker ((koszulOpenSubspaceQuotient U f).hom.app V).hom)
    (m : ((homologyGradedAlgebra (openSubspace U).sheaf
      (openSubspaceRestrictComplex U I)).piece n).val.obj V) :
    (show (structureSheaf (openSubspace U).sheaf).obj.obj V from b) • m = 0 :=
  have : IsIso ((restrictedModelComparisonUnitalOfGenerated U f K Φ hgen I hI e).app n) :=
    isIso_restrictedModelComparisonUnitalOfGenerated_app U f K Φ hgen I hI e n
  UnitalHom.smul_piece_eq_zero
    (restrictedModelComparisonUnitalOfGenerated U f K Φ hgen I hI e) n
    (smul_homologyPiece_eq_zero (openSubspace U).sheaf K n V b hb) m

omit [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}] in
include K hgen hI e in
/-- The Koszul complex over `U` against the restriction of a global
resolution. If the descended composition-product algebra of the Koszul cochain complex over
`U` is the exterior algebra of its own degree-one piece, then so is the descent of the
composition-product algebra of the restriction to `U` of a resolution chosen on all of `X`. -/
theorem isExteriorAlgebra_id_descend_openSubspaceRestrictComplex
    (h : IsExteriorAlgebra
      (descend (koszulOpenSubspaceQuotient U f)
        (homologyGradedAlgebra (openSubspace U).sheaf (cochain (openSubspace U).sheaf K))
        (smul_homologyPiece_eq_zero (openSubspace U).sheaf K))
      (𝟙 ((descend (koszulOpenSubspaceQuotient U f)
        (homologyGradedAlgebra (openSubspace U).sheaf (cochain (openSubspace U).sheaf K))
        (smul_homologyPiece_eq_zero (openSubspace U).sheaf K)).piece 1))) :
    IsExteriorAlgebra
      (descend (koszulOpenSubspaceQuotient U f)
        (homologyGradedAlgebra (openSubspace U).sheaf (openSubspaceRestrictComplex U I))
        (smul_openSubspaceRestrictComplex_piece_eq_zero U f K Φ hgen I hI e))
      (𝟙 ((descend (koszulOpenSubspaceQuotient U f)
        (homologyGradedAlgebra (openSubspace U).sheaf (openSubspaceRestrictComplex U I))
        (smul_openSubspaceRestrictComplex_piece_eq_zero U f K Φ hgen I hI e)).piece 1)) :=
  isExteriorAlgebra_id_descend_of_degreewiseIso (koszulOpenSubspaceQuotient U f) _ _
    (restrictedModelComparisonUnitalOfGenerated U f K Φ hgen I hI e)
    (fun n ↦ isIso_restrictedModelComparisonUnitalOfGenerated_app U f K Φ hgen I hI e n) h

omit [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}] in
include K hgen hI e in
/-- The open-subspace reading of the restriction of the global composition-product algebra is
annihilated by the sheaf of ideals. Its pieces are those of the composition-product
algebra of the restricted resolution, where the annihilation is
`DCAG.AlgebraicGeometry.RegularIdealSheaf.smul_openSubspaceRestrictComplex_piece_eq_zero`. -/
theorem smul_openSubspaceGradedAlgebra_piece_eq_zero (n : ℤ) (V : (Opens ↥U)ᵒᵖ)
    (b : (openSubspaceRing U).obj.obj V)
    (hb : b ∈ RingHom.ker ((koszulOpenSubspaceQuotient U f).hom.app V).hom)
    (m : ((openSubspaceSliceAlgebra U
      ((RingedSite.homologyGradedAlgebra (ringedSite X.sheaf) I).over U)).piece n).val.obj V) :
    b • m = 0 :=
  UnitalHom.smul_piece_eq_zero (openSubspaceHomologyGradedAlgebraOfSpaceHom U I) n
    (smul_openSubspaceRestrictComplex_piece_eq_zero U f K Φ hgen I hI e n V b hb) m

omit [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}] in
include K hgen hI e in
/-- The open subspace against the restriction to the slice site.
If the descent of the composition-product algebra of the restriction to `U` of a resolution
chosen on all of `X` is the exterior algebra of its own degree-one piece, then so is the descent
of the open-subspace reading of the restriction to the slice site over `U` of the
composition-product algebra of that resolution. -/
theorem isExteriorAlgebra_id_descend_openSubspaceGradedAlgebra
    (h : IsExteriorAlgebra
      (descend (koszulOpenSubspaceQuotient U f)
        (homologyGradedAlgebra (openSubspace U).sheaf (openSubspaceRestrictComplex U I))
        (smul_openSubspaceRestrictComplex_piece_eq_zero U f K Φ hgen I hI e))
      (𝟙 ((descend (koszulOpenSubspaceQuotient U f)
        (homologyGradedAlgebra (openSubspace U).sheaf (openSubspaceRestrictComplex U I))
        (smul_openSubspaceRestrictComplex_piece_eq_zero U f K Φ hgen I hI e)).piece 1))) :
    IsExteriorAlgebra
      (descend (koszulOpenSubspaceQuotient U f)
        (openSubspaceSliceAlgebra U
          ((RingedSite.homologyGradedAlgebra (ringedSite X.sheaf) I).over U))
        (smul_openSubspaceGradedAlgebra_piece_eq_zero U f K Φ hgen I hI e))
      (𝟙 ((descend (koszulOpenSubspaceQuotient U f)
        (openSubspaceSliceAlgebra U
          ((RingedSite.homologyGradedAlgebra (ringedSite X.sheaf) I).over U))
        (smul_openSubspaceGradedAlgebra_piece_eq_zero U f K Φ hgen I hI e)).piece 1)) :=
  isExteriorAlgebra_id_descend_of_degreewiseIso (koszulOpenSubspaceQuotient U f) _ _
    (openSubspaceHomologyGradedAlgebraOfSpaceHom U I)
    (fun n ↦ isIso_openSubspaceHomologyGradedAlgebraOfSpaceHom_app U I n) h

section Chain

/-- The composition-product algebra of a complex of `O_X`-modules, as a sheaf of graded algebras
over `AlgebraicGeometry.structureSheafRing`. -/
abbrev globalHomologyGradedAlgebra
    (Q : CochainComplex (_root_.SheafOfModules.{u}
      (structureSheafRing X)) ℤ) :
    _root_.SheafOfModules.GradedAlgebra.{u, u} (structureSheafRing X) :=
  RingedSite.homologyGradedAlgebra (ringedSite X.sheaf) Q

variable {R' : Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u}}
  (α : structureSheafRing X ⟶ R')
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier) α.hom]
  (hAglob : ∀ (n : ℤ) (W : (Opens X.carrier)ᵒᵖ)
      (b : (structureSheafRing X).obj.obj W),
    b ∈ RingHom.ker (α.hom.app W).hom →
      ∀ m : ((globalHomologyGradedAlgebra I).piece n).val.obj W, b • m = 0)
  (θ : DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u}
      (quotientRingSheaf.{u, u, u} (sliceIdealOfSections U f)) ⟶ R'.over U)
  [Presheaf.IsLocallySurjective ((Opens.grothendieckTopology X.carrier).over U) θ.hom]
  (hθ : quotientRingHom (sliceIdealOfSections U f) ≫ θ = overRingHom α U)

include K hgen hI e hθ in
/-- Let `α : O_X ↠ O_X/𝓘` be a locally surjective quotient of the structure sheaf of `X`, `I` a
K-injective complex of `O_X`-modules presenting it, and `f₁, …, f_r` sections over `U` generating
`𝓘` over the objects of `Opens X / U`, with a Koszul chain datum `K`. If the composition-product
algebra of `K` over the quotient is the exterior algebra of its degree-one piece, then so is the
restriction to the slice site of the composition-product algebra of `I`. -/
theorem isExteriorAlgebra_id_over_descend_koszulChain
    (h : IsExteriorAlgebra
      (descend (koszulOpenSubspaceQuotient U f)
        (homologyGradedAlgebra (openSubspace U).sheaf (cochain (openSubspace U).sheaf K))
        (smul_homologyPiece_eq_zero (openSubspace U).sheaf K))
      (𝟙 ((descend (koszulOpenSubspaceQuotient U f)
        (homologyGradedAlgebra (openSubspace U).sheaf (cochain (openSubspace U).sheaf K))
        (smul_homologyPiece_eq_zero (openSubspace U).sheaf K)).piece 1))) :
    IsExteriorAlgebra
      ((descend α (globalHomologyGradedAlgebra I) hAglob).over U)
      (𝟙 (((descend α (globalHomologyGradedAlgebra I) hAglob).over U).piece 1)) := by
  have hs : ∀ {R₁ R₂ : Sheaf ((Opens.grothendieckTopology X.carrier).over U) RingCat.{u}}
      (g : R₁ ⟶ R₂), Presheaf.IsLocallySurjective
        ((Opens.grothendieckTopology X.carrier).over U) g.hom →
      Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥U)
        ((openSubspaceRingPushforward U).map g).hom := fun g hg ↦
    Presheaf.isLocallySurjective_whisker (Opens.grothendieckTopology ↥U)
      ((Opens.grothendieckTopology X.carrier).over U) (openSubspaceSiteFunctor U) g.hom
  have hlink2 := isExteriorAlgebra_id_descend_koszulOpenSubspace U f
    (openSubspaceSliceAlgebra U ((globalHomologyGradedAlgebra I).over U))
    (smul_openSubspaceGradedAlgebra_piece_eq_zero U f K Φ hgen I hI e)
    (isExteriorAlgebra_id_descend_openSubspaceGradedAlgebra U f K Φ hgen I hI e
      (isExteriorAlgebra_id_descend_openSubspaceRestrictComplex U f K Φ hgen I hI e h))
  refine isExteriorAlgebra_id_over_descend_of_openSubspace α U
    (globalHomologyGradedAlgebra I) hAglob ?_
  exact isExteriorAlgebra_id_descend_of_ringIso
    (α₁ := openSubspaceQuotientHom U (quotientRingHom (sliceIdealOfSections U f)))
    (α₂ := openSubspaceRingHom U (overRingHom α U))
    (θ := (openSubspaceRingPushforward U).map θ) (hα₂ := hs _ (Presheaf.isLocallySurjective_whisker
      ((Opens.grothendieckTopology X.carrier).over U)
      (Opens.grothendieckTopology X.carrier) (Over.forget U) α.hom)) (hθ' := hs _ inferInstance)
    (hθ := ((openSubspaceRingPushforward U).map_comp _ _).symm.trans
      (congrArg (openSubspaceRingPushforward U).map hθ))
    (B := openSubspaceSliceAlgebra U ((globalHomologyGradedAlgebra I).over U))
    (hB₂ := smul_openSubspaceGradedAlgebra_eq_zero U (overRingHom α U)
      ((globalHomologyGradedAlgebra I).over U)
      (smul_over_eq_zero α U (globalHomologyGradedAlgebra I) hAglob))
    (h := hlink2)

include K hgen hI e hθ in
/-- The restriction to the slice site at `U` of the globally descended composition-product algebra
of a K-injective resolution `I` of the quotient is the exterior algebra of its own degree-one
piece. -/
theorem isExteriorAlgebra_id_over_descend_koszul :
    IsExteriorAlgebra
      ((descend α (globalHomologyGradedAlgebra I) hAglob).over U)
      (𝟙 (((descend α (globalHomologyGradedAlgebra I) hAglob).over U).piece 1)) :=
  isExteriorAlgebra_id_over_descend_koszulChain U f K Φ hgen I hI e α hAglob θ hθ
    (KoszulChainData.isExteriorAlgebra_extSelfAlgebra (openSubspace U).sheaf K)

include K hgen hI e hθ in
/-- The restriction to the slice site at `U` of the globally descended composition-product algebra
of a K-injective resolution `I` of the quotient is an exterior algebra on the restriction of the
degree-one generator. -/
theorem isExteriorAlgebra_genOver_descend_koszul :
    IsExteriorAlgebra
      ((descend α (globalHomologyGradedAlgebra I) hAglob).over U)
      (genOver (𝟙 ((descend α (globalHomologyGradedAlgebra I) hAglob).piece 1)) U) :=
  IsExteriorAlgebra.genOver_id U
    (isExteriorAlgebra_id_over_descend_koszul U f K Φ hgen I hI e α hAglob θ hθ)

end Chain

end Links

end DCAG.AlgebraicGeometry.RegularIdealSheaf
