/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceExteriorAlgebraSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorAlgebraSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.SliceExteriorAlgebraPresheafComparison

/-!
# The exterior algebra of a sheaf of modules commutes with restriction to an object

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules
  DCAG.SheafOfModules.SliceSheafification

universe v u w

namespace DCAG.SheafOfModules.SliceExterior

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (U : C)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  (M : _root_.SheafOfModules.{w} (toRingCat J Osharp))

/-- The exterior algebra of the presheaf `M|_U`. -/
abbrev sliceExtAlg : DCAG.GradedAlgebra (sliceExtPowFamily U M.val) :=
  (PresheafOfModules.extPowGradedAlgebra (O := (Over.forget U).op ⋙ Osharp.obj)
    ((sliceRestrict U (O := Osharp.obj)).obj M.val)).extend

/-- The morphism from the exterior algebra of the presheaf `M|_U` to the restriction of that of `M`.
-/
def sliceUnit (n : ℤ) :
    sliceExtPowFamily U M.val n ⟶
      (_root_.SheafOfModules.forget ((toRingCat J Osharp).over U) ⋙
        restrictScalars (𝟙 ((toRingCat J Osharp).over U).obj)).obj
          (((_root_.SheafOfModules.sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).over
            U).piece n) :=
  extendExtPowOver U M.val n ≫
    restrictedUnit.{w} (toRingCat J Osharp) U
      (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k M.val) n)

omit [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- `sliceUnit` is multiplicative. -/
theorem sliceUnit_mul (i j : ℤ) (V : (Over U)ᵒᵖ)
    (x : (sliceExtPowFamily U M.val i).obj V) (y : (sliceExtPowFamily U M.val j).obj V) :
    PresheafOfModules.Hom.app (sliceUnit U M (i + j)) V
        (((sliceExtAlg U M).mul i j).app V x y) =
      (((_root_.SheafOfModules.sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).over U).mul
          i j).app V (PresheafOfModules.Hom.app (sliceUnit U M i) V x)
        (PresheafOfModules.Hom.app (sliceUnit U M j) V y) :=
  (congrArg (fun z ↦ PresheafOfModules.Hom.app
        (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
          (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k M.val) (i + j)))
        (op V.unop.left) z)
      (extendExtPowOver_mul U M.val i j V x y)).trans
    ((PresheafOfModules.extPowGradedAlgebra M.val).extend.sheafify_mul_unit
      (𝟙 (toRingCat J Osharp).obj) i j (op V.unop.left) _ _).symm

omit [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- `sliceUnit` is unital. -/
theorem sliceUnit_one (V : (Over U)ᵒᵖ) :
    PresheafOfModules.Hom.app (sliceUnit U M 0) V ((sliceExtAlg U M).one.eval V) =
      ((_root_.SheafOfModules.sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).over
        U).one.eval V :=
  (congrArg (fun z ↦ PresheafOfModules.Hom.app
        (sheafifyUnit (𝟙 (toRingCat J Osharp).obj)
          (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k M.val) 0)) (op V.unop.left) z)
      (extendExtPowOver_one U M.val V)).trans
    ((PresheafOfModules.extPowGradedAlgebra M.val).extend.sheafify_one_eval
      (𝟙 (toRingCat J Osharp).obj) (op V.unop.left)).symm

omit [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- `sliceUnit` on the presheaves of abelian groups. -/
theorem toPresheaf_map_sliceUnit (n : ℤ) :
    (PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ Osharp.obj ⋙
          forget₂ CommRingCat.{w} RingCat.{w})).map (sliceUnit U M n) =
      (PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ Osharp.obj ⋙
            forget₂ CommRingCat.{w} RingCat.{w})).map (extendExtPowOver U M.val n) ≫
        overToSheafify.{w} (toRingCat J Osharp) U
          (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k M.val) n) :=
  (PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ Osharp.obj ⋙
    forget₂ CommRingCat.{w} RingCat.{w})).map_comp _ _

omit [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- `sliceUnit` is locally injective. -/
theorem isLocallyInjective_sliceUnit (n : ℤ) :
    Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ Osharp.obj ⋙
        forget₂ CommRingCat.{w} RingCat.{w})).map (sliceUnit U M n)) := by
  have key := @Presheaf.isLocallyInjective_comp _ _ _ _ _ _ _ _ (J.over U) _ _ _
    ((PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ Osharp.obj ⋙
      forget₂ CommRingCat.{w} RingCat.{w})).map (extendExtPowOver U M.val n))
    (overToSheafify.{w} (toRingCat J Osharp) U
      (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k M.val) n))
    inferInstance
    (isLocallyInjective_overToSheafify.{w} (toRingCat J Osharp) U
      (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k M.val) n))
  rwa [toPresheaf_map_sliceUnit]

omit [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- `sliceUnit` is locally surjective. -/
theorem isLocallySurjective_sliceUnit (n : ℤ) :
    Presheaf.IsLocallySurjective (J.over U)
      ((PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ Osharp.obj ⋙
        forget₂ CommRingCat.{w} RingCat.{w})).map (sliceUnit U M n)) := by
  have key := @Presheaf.isLocallySurjective_comp _ _ (J.over U) _ _ _ _ _ _ _ _ _
    ((PresheafOfModules.toPresheaf ((Over.forget U).op ⋙ Osharp.obj ⋙
      forget₂ CommRingCat.{w} RingCat.{w})).map (extendExtPowOver U M.val n))
    (overToSheafify.{w} (toRingCat J Osharp) U
      (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k M.val) n))
    inferInstance
    (isLocallySurjective_overToSheafify.{w} (toRingCat J Osharp) U
      (DCAG.GradedAlgebra.extendFamily (fun k ↦ extPow k M.val) n))
  rwa [toPresheaf_map_sliceUnit]

/-- The generator of the sheafified exterior algebra of `M|_U`. -/
abbrev sliceGen : (PresheafOfModules.sheafification (𝟙 ((toRingCat J Osharp).over U).obj)).obj
      ((sliceRestrict U (O := Osharp.obj)).obj M.val) ⟶
    ((sliceExtAlg U M).sheafify (𝟙 ((toRingCat J Osharp).over U).obj)).piece 1 :=
  (sliceExtAlg U M).sheafifyGen (𝟙 ((toRingCat J Osharp).over U).obj)
    (PresheafOfModules.extPowGen (O := (Over.forget U).op ⋙ Osharp.obj)
      ((sliceRestrict U (O := Osharp.obj)).obj M.val))

/-- The homomorphism from the exterior algebra of `M|_U` to the restriction of that of `M`. -/
def sliceDesc : _root_.SheafOfModules.GradedAlgebra.UnitalHom
    ((sliceExtAlg U M).sheafify (𝟙 ((toRingCat J Osharp).over U).obj))
    ((_root_.SheafOfModules.sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).over U) :=
  (sliceExtAlg U M).descUnitalHom (𝟙 ((toRingCat J Osharp).over U).obj) (sliceUnit U M)
    (sliceUnit_mul U M) (sliceUnit_one U M)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The sheafified exterior algebra of the presheaf `M|_U` is an exterior algebra. -/
theorem isExteriorAlgebra_sheafify_sliceExtAlg :
    _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra
      ((sliceExtAlg U M).sheafify (𝟙 ((toRingCat J Osharp).over U).obj)) (sliceGen U M) :=
  _root_.SheafOfModules.isExteriorAlgebra_sectionwiseExteriorAlgebra (J.over U)
    (𝟙 (Osharp.over U).obj) ((M.over U).val)

/-- The restriction of the exterior algebra of `M` is an exterior algebra of the sheafification of
`M|_U`. -/
theorem isExteriorAlgebra_over_sliceGen :
    _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra
      ((_root_.SheafOfModules.sectionwiseExteriorAlgebra J (𝟙 Osharp.obj) M.val).over U)
      (sliceGen U M ≫ (sliceDesc U M).app 1) := by
  have hA := isExteriorAlgebra_sheafify_sliceExtAlg U M
  exact (sliceExtAlg U M).isUniversal_of_locallyBijective
    (Pr := fun _ κ ↦ _root_.SheafOfModules.GradedAlgebra.SquareZero κ)
    (𝟙 ((toRingCat J Osharp).over U).obj) (sliceUnit U M) (sliceUnit_mul U M) (sliceUnit_one U M)
    (isLocallyInjective_sliceUnit U M) (isLocallySurjective_sliceUnit U M)
    (PresheafOfModules.extPowGen (O := (Over.forget U).op ⋙ Osharp.obj)
      ((sliceRestrict U (O := Osharp.obj)).obj M.val))
    hA (hA.1.compUnitalHom (sliceDesc U M))

/-- The sheafification of the presheaf of `M|_U` is `M|_U`. -/
def sliceSectionsIso :
    (PresheafOfModules.sheafification (𝟙 ((toRingCat J Osharp).over U).obj)).obj
        ((sliceRestrict U (O := Osharp.obj)).obj M.val) ≅ M.over U :=
  _root_.SheafOfModules.sheafifySectionsIso (J := J.over U) (Osharp := Osharp.over U) (M.over U)

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- `sliceSectionsIso` takes the image of a section to the section. -/
theorem sliceSectionsIso_hom_unit (V : (Over U)ᵒᵖ)
    (m : ((sliceRestrict U (O := Osharp.obj)).obj M.val).obj V) :
    (sliceSectionsIso U M).hom.val.app V
        (PresheafOfModules.Hom.app (sheafifyUnit (𝟙 ((toRingCat J Osharp).over U).obj)
          ((sliceRestrict U (O := Osharp.obj)).obj M.val)) V m) = m :=
  _root_.SheafOfModules.sheafifySectionsIso_hom_unit (J := J.over U) (Osharp := Osharp.over U)
    (M.over U) V m

variable (A : _root_.SheafOfModules.GradedAlgebra.{w, w} (toRingCat J Osharp))
  (gen : M ⟶ A.piece 1)
  (hgen : _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra A gen)

include hgen

/-- The generator of the exterior algebra of `M|_U` is the restriction of that of `M`. -/
theorem sliceGen_comp_exteriorDesc_over :
    (sliceGen U M ≫ (sliceDesc U M).app 1) ≫
        ((_root_.SheafOfModules.exteriorDesc M A gen hgen).over U).app 1 =
      (sliceSectionsIso U M).hom ≫
        _root_.SheafOfModules.GradedAlgebra.genOver gen U := by
  refine PresheafOfModules.sheafification_hom_ext_apply
    (𝟙 ((toRingCat J Osharp).over U).obj) fun V m ↦ ?_
  have h1 := (sliceExtAlg U M).sheafifyGen_unit (𝟙 ((toRingCat J Osharp).over U).obj)
    (PresheafOfModules.extPowGen (O := (Over.forget U).op ⋙ Osharp.obj)
      ((sliceRestrict U (O := Osharp.obj)).obj M.val)) V m
  have h2 := (sliceExtAlg U M).descUnitalHom_unit (𝟙 ((toRingCat J Osharp).over U).obj)
    (sliceUnit U M) (sliceUnit_mul U M) (sliceUnit_one U M) 1 V
    (PresheafOfModules.Hom.app (PresheafOfModules.extPowGen
      (O := (Over.forget U).op ⋙ Osharp.obj)
      ((sliceRestrict U (O := Osharp.obj)).obj M.val)) V m)
  have h4 := (PresheafOfModules.extPowGradedAlgebra M.val).extend.sheafifyGen_unit
    (toRingCatMap J (𝟙 Osharp.obj)) (PresheafOfModules.extPowGen M.val) (op V.unop.left) m
  have h5 := _root_.SheafOfModules.exteriorDesc_gen M A gen hgen (op V.unop.left) m
  have h6 := sliceSectionsIso_hom_unit U M V m
  refine Eq.trans (congrArg (fun z ↦
    (((_root_.SheafOfModules.exteriorDesc M A gen hgen).over U).app 1).val.app V
      (((sliceDesc U M).app 1).val.app V z)) h1) ?_
  refine (congrArg _ (h2.trans h4.symm)).trans ?_
  exact h5.trans (congrArg (fun z ↦ gen.val.app (op V.unop.left) z) h6.symm)

/-- The restriction to `U` of an exterior algebra of `M` is an exterior algebra of `M|_U`. -/
theorem isExteriorAlgebra_over :
    _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra (A.over U)
      (_root_.SheafOfModules.GradedAlgebra.genOver gen U) := by
  have : ∀ n : ℤ, IsIso
      (((_root_.SheafOfModules.exteriorDesc M A gen hgen).over U).app n) := fun n ↦ by
    have h : IsIso ((_root_.SheafOfModules.exteriorDesc M A gen hgen).app n) :=
      (_root_.SheafOfModules.exteriorPieceIso M A gen hgen n).isIso_hom
    exact (_root_.SheafOfModules.overFunctor.{w} (toRingCat J Osharp) U).map_isIso _
  have heq := sliceGen_comp_exteriorDesc_over U M A gen hgen
  have hsq : _root_.SheafOfModules.GradedAlgebra.SquareZero
      ((sliceGen U M ≫ (sliceDesc U M).app 1) ≫
        ((_root_.SheafOfModules.exteriorDesc M A gen hgen).over U).app 1) := by
    rw [heq]
    exact _root_.SheafOfModules.GradedAlgebra.squareZero_comp _ (hgen.1.over U)
  have key := (isExteriorAlgebra_over_sliceGen U M).ofDegreewiseIso
    ((_root_.SheafOfModules.exteriorDesc M A gen hgen).over U) hsq
  rw [heq] at key
  have h2 := _root_.SheafOfModules.GradedAlgebra.IsExteriorAlgebra.comp_iso key
    (sliceSectionsIso U M).inv (sliceSectionsIso U M).symm.isIso_hom
  rwa [Iso.inv_hom_id_assoc] at h2

end Sheafify

end DCAG.SheafOfModules.SliceExterior
