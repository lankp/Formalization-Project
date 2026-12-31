/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExteriorSymmetricConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebraUniversal

/-!
# The exterior and symmetric algebras of a sheaf of modules as sheafifications

## Main definitions

* `SheafOfModules.sheafifiedExteriorAlgebra`: the exterior algebra of `F`, the sheafification of `U
  ↦ ⋀(F(U))`.
* `SheafOfModules.sheafifiedExteriorPieceZeroIso`: the part of degree zero of the exterior algebra
  is the structure sheaf.
* `SheafOfModules.sheafifiedSymmetricAlgebra`: the symmetric algebra of `F`, the sheafification of
  `U ↦ Sym(F(U))`.

## Main results

* `SheafOfModules.isExteriorAlgebra_sheafifiedExteriorAlgebra`: the sheafification of `U ↦ ⋀(F(U))`
  is an exterior algebra of `F`.
* `SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra`: the sheafification of `U ↦
  Sym(F(U))` is a symmetric algebra of `F`.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

universe v u w t a

/-! ## Degree zero of the exterior algebra -/

namespace ExteriorAlgebra

section IntPieceZero

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- The exterior power of degree zero is the image of the ring. -/
theorem intPiece_zero : intPiece R M 0 = 1 := pow_zero _

/-- The image of a scalar has degree zero. -/
theorem algebraMap_mem_intPiece_zero (r : R) :
    algebraMap R (ExteriorAlgebra R M) r ∈ intPiece R M 0 :=
  (intPiece_zero R M).symm ▸ Submodule.mem_one.mpr ⟨r, rfl⟩

/-- An element of degree zero is the image of its scalar. -/
theorem algebraMap_algebraMapInv_of_mem_intPiece_zero {x : ExteriorAlgebra R M}
    (hx : x ∈ intPiece R M 0) : algebraMap R (ExteriorAlgebra R M) (algebraMapInv x) = x := by
  rw [intPiece_zero] at hx
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
  exact congrArg (algebraMap R (ExteriorAlgebra R M)) (algebraMap_leftInverse M r)

/-- In degree zero, a semilinear map acts on the exterior algebra by the homomorphism of rings. -/
theorem algebraMapInv_mapₛₗ_of_mem_intPiece_zero {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] (φ : R →+* S) (u : M →ₛₗ[φ] N) {x : ExteriorAlgebra R M}
    (hx : x ∈ intPiece R M 0) : algebraMapInv (mapₛₗ φ u x) = φ (algebraMapInv x) := by
  conv_lhs => rw [← algebraMap_algebraMapInv_of_mem_intPiece_zero R M hx]
  rw [mapₛₗ_algebraMap, algebraMap_leftInverse]

end IntPieceZero

end ExteriorAlgebra

/-! ## Sheafification of the underlying presheaf of a sheaf of modules -/

namespace PresheafOfModules

section Counit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- The sheafification of a sheaf of modules is itself. -/
noncomputable def sheafifyCounitIso (M : SheafOfModules.{a} R) :
    (sheafification α).obj ((SheafOfModules.forget R ⋙ restrictScalars α).obj M) ≅ M :=
  (asIso ((sheafificationAdjunction α).counit)).app M

/-- The isomorphism `sheafifyCounitIso` sends the image of a section to the section. -/
theorem sheafifyCounitIso_hom_sheafifyUnit_apply (M : SheafOfModules.{a} R) (X : Cᵒᵖ)
    (t : ((SheafOfModules.forget R ⋙ restrictScalars α).obj M).obj X) :
    (sheafifyCounitIso α M).hom.val.app X
        (Hom.app (sheafifyUnit α ((SheafOfModules.forget R ⋙ restrictScalars α).obj M)) X t) =
      t :=
  hom_congr_apply ((sheafificationAdjunction α).right_triangle_components M) X t

/-- The inverse of `sheafifyCounitIso` is the morphism into the sheafification. -/
theorem sheafifyCounitIso_inv_apply (M : SheafOfModules.{a} R) (X : Cᵒᵖ)
    (t : ((SheafOfModules.forget R ⋙ restrictScalars α).obj M).obj X) :
    (sheafifyCounitIso α M).inv.val.app X t =
      Hom.app (sheafifyUnit α ((SheafOfModules.forget R ⋙ restrictScalars α).obj M)) X t := by
  conv_lhs => rw [← sheafifyCounitIso_hom_sheafifyUnit_apply α M X t]
  exact SheafOfModules.iso_inv_hom_app_apply (sheafifyCounitIso α M) X _

/-- The morphism out of the sheafification that `φ` gives, on the image of a section. -/
theorem sheafifyCounitIso_map_comp_apply (M : SheafOfModules.{a} R)
    {N : PresheafOfModules.{a} R₀}
    (φ : N ⟶ (SheafOfModules.forget R ⋙ restrictScalars α).obj M) (X : Cᵒᵖ) (s : N.obj X) :
    ((sheafification α).map φ ≫ (sheafifyCounitIso α M).hom).val.app X
        (Hom.app (sheafifyUnit α N) X s) = Hom.app φ X s := by
  rw [show (((sheafification α).map φ ≫ (sheafifyCounitIso α M).hom)).val.app X
      (Hom.app (sheafifyUnit α N) X s) =
    (sheafifyCounitIso α M).hom.val.app X
      (((sheafification α).map φ).val.app X (Hom.app (sheafifyUnit α N) X s)) from rfl,
    unit_naturality_apply φ X s, sheafifyCounitIso_hom_sheafifyUnit_apply]

end Counit

/-! ## The sectionwise degree-one and degree-zero identifications -/

section PieceIsos

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}

variable (F : PresheafOfModules.{w} (O ⋙ forget₂ _ RingCat))

/-- The part of degree zero of the exterior algebra of the sections is the ring. -/
noncomputable def exteriorAlgebraPieceZeroEquiv (X : Cᵒᵖ) :
    (exteriorAlgebraPiece (0 : ℤ) F).obj X ≃ₗ[(O ⋙ forget₂ _ RingCat).obj X]
      ((O ⋙ forget₂ _ RingCat).obj X) where
  toFun x := ExteriorAlgebra.algebraMapInv (exteriorAlgebraPieceVal (0 : ℤ) F X x)
  map_add' x y := map_add _ _ _
  map_smul' r x := by
    change ExteriorAlgebra.algebraMapInv (r • exteriorAlgebraPieceVal (0 : ℤ) F X x) = _
    exact map_smul _ _ _
  invFun r := ⟨algebraMap _ _ r, ExteriorAlgebra.algebraMap_mem_intPiece_zero _ _ r⟩
  left_inv x := Subtype.ext
    (ExteriorAlgebra.algebraMap_algebraMapInv_of_mem_intPiece_zero _ _
      (x : ↥(ExteriorAlgebra.intPiece _ _ (0 : ℤ))).2)
  right_inv r := ExteriorAlgebra.algebraMap_leftInverse _ r

/-- The part of degree zero of the presheaf of exterior algebras is the structure presheaf. -/
noncomputable def exteriorAlgebraPieceZeroIso :
    exteriorAlgebraPiece (0 : ℤ) F ≅ unit (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := by
  refine isoMk (fun X ↦ (exteriorAlgebraPieceZeroEquiv F X).toModuleIso) ?_
  intro X Y f
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  exact ExteriorAlgebra.algebraMapInv_mapₛₗ_of_mem_intPiece_zero _ _ _ (F.restrictₛₗ f)
    (x : ↥(ExteriorAlgebra.intPiece _ _ (0 : ℤ))).2

/-- The isomorphism `exteriorAlgebraPieceZeroIso` sends `1` to `1`. -/
theorem exteriorAlgebraPieceZeroIso_hom_one (X : Cᵒᵖ) :
    Hom.app (exteriorAlgebraPieceZeroIso F).hom X ((exteriorAlgebraOne F).eval X) =
      (1 : (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) := by
  change ExteriorAlgebra.algebraMapInv
      (1 : ExteriorAlgebra ((O ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj X) (F.obj X)) = 1
  exact map_one _

/-- The isomorphism `exteriorAlgebraPieceZeroIso` on sections. -/
theorem exteriorAlgebraPieceZeroIso_hom_apply (X : Cᵒᵖ)
    (x : (exteriorAlgebraPiece (0 : ℤ) F).obj X) :
    Hom.app (exteriorAlgebraPieceZeroIso F).hom X x =
      ExteriorAlgebra.algebraMapInv (exteriorAlgebraPieceVal (0 : ℤ) F X x) := rfl

end PieceIsos

end PresheafOfModules

/-! ## Transport of a universal property along an isomorphism -/

namespace SheafOfModules

section IsoSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- On sections, an isomorphism of modules after its inverse is the identity. -/
theorem iso_hom_app_apply_inv {M N : SheafOfModules.{a} R} (e : M ≅ N) (X : Cᵒᵖ)
    (y : N.val.obj X) : e.hom.val.app X (e.inv.val.app X y) = y :=
  iso_inv_hom_app_apply e.symm X y

/-- An isomorphism of modules is surjective on sections. -/
theorem iso_hom_app_surjective {M N : SheafOfModules.{a} R} (e : M ≅ N) (X : Cᵒᵖ) :
    Function.Surjective (e.hom.val.app X) := fun y ↦
  ⟨e.inv.val.app X y, iso_hom_app_apply_inv e X y⟩

end IsoSections

namespace GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {M N : SheafOfModules.{a} R}

/-- The squares of sections being zero does not change along an isomorphism of the generating
module. -/
theorem squareZero_comp_iff (e : N ≅ M) {B : GradedAlgebra.{t, a} R} (κ : M ⟶ B.piece 1) :
    SquareZero (e.hom ≫ κ) ↔ SquareZero κ := by
  refine ⟨fun h U s ↦ ?_, fun h U s ↦ h U _⟩
  obtain ⟨s', rfl⟩ := iso_hom_app_surjective e U s
  exact h U s'

/-- The commuting of sections does not change along an isomorphism of the generating module. -/
theorem pairwiseCommutes_comp_iff (e : N ≅ M) {B : GradedAlgebra.{t, a} R}
    (κ : M ⟶ B.piece 1) : PairwiseCommutes (e.hom ≫ κ) ↔ PairwiseCommutes κ := by
  refine ⟨fun h U s u ↦ ?_, fun h U s u ↦ h U _ _⟩
  obtain ⟨s', rfl⟩ := iso_hom_app_surjective e U s
  obtain ⟨u', rfl⟩ := iso_hom_app_surjective e U u
  exact h U s' u'

/-- Universality of a graded algebra does not change along an isomorphism of the generating module.
-/
theorem IsUniversal.ofIso (e : N ≅ M)
    {P : ∀ B : GradedAlgebra.{t, a} R, (M ⟶ B.piece 1) → Prop}
    {P' : ∀ B : GradedAlgebra.{t, a} R, (N ⟶ B.piece 1) → Prop}
    (hP : ∀ (B : GradedAlgebra.{t, a} R) (κ : M ⟶ B.piece 1), P' B (e.hom ≫ κ) ↔ P B κ)
    {A : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1} (hA : IsUniversal P A ι) :
    IsUniversal P' A (e.hom ≫ ι) := by
  refine ⟨(hP A ι).2 hA.1, fun B κ' hκ' ↦ ?_⟩
  obtain ⟨g, hg, hgu⟩ := hA.2 B (e.inv ≫ κ') ((hP B (e.inv ≫ κ')).1 (by
    rw [← Category.assoc, e.hom_inv_id, Category.id_comp]; exact hκ'))
  refine ⟨g, ?_, fun h hh ↦ hgu h ?_⟩
  · change (e.hom ≫ ι) ≫ g.app 1 = κ'
    rw [Category.assoc, hg, Iso.hom_inv_id_assoc]
  · change ι ≫ h.app 1 = e.inv ≫ κ'
    have hh' : (e.hom ≫ ι) ≫ h.app 1 = κ' := hh
    rw [← hh', Category.assoc, Iso.inv_hom_id_assoc]

/-- An exterior algebra of `F` is one of `G` for `G ≅ F`. -/
theorem isExteriorAlgebra_ofIso (e : N ≅ M) {A : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1}
    (hA : IsExteriorAlgebra A ι) : IsExteriorAlgebra A (e.hom ≫ ι) :=
  IsUniversal.ofIso e (fun _ κ ↦ squareZero_comp_iff e κ) hA

/-- A symmetric algebra of `F` is one of `G` for `G ≅ F`. -/
theorem isSymmetricAlgebra_ofIso (e : N ≅ M) {A : GradedAlgebra.{t, a} R} {ι : M ⟶ A.piece 1}
    (hA : IsSymmetricAlgebra A ι) : IsSymmetricAlgebra A (e.hom ≫ ι) :=
  IsUniversal.ofIso e (fun _ κ ↦ pairwiseCommutes_comp_iff e κ) hA

end GradedAlgebra

/-! ## The construction -/

open PresheafOfModules DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))

/-- The sheafification of `F` is `F`. -/
noncomputable def sheafifiedValIso :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj F.val ≅ F :=
  PresheafOfModules.sheafifyCounitIso (𝟙 (toRingCat J Osharp).obj) F

/-! ### The exterior algebra -/

/-- The exterior algebra of `F`, the sheafification of `U ↦ ⋀(F(U))`. -/
noncomputable def sheafifiedExteriorAlgebra : GradedAlgebra.{w, w} (toRingCat J Osharp) :=
  (exteriorAlgebraGradedAlgebra F.val).sheafify (𝟙 (toRingCat J Osharp).obj)

/-- The inclusion of `F` into its exterior algebra. -/
noncomputable def sheafifiedExteriorGenerator : F ⟶ (sheafifiedExteriorAlgebra J F).piece 1 :=
  (sheafifiedValIso J F).inv ≫
    (exteriorAlgebraGradedAlgebra F.val).sheafifyGen (𝟙 (toRingCat J Osharp).obj)
      (exteriorAlgebraGen F.val)

/-- The sheafification of `U ↦ ⋀(F(U))` is an exterior algebra of `F`. -/
theorem isExteriorAlgebra_sheafifiedExteriorAlgebra :
    GradedAlgebra.IsExteriorAlgebra (sheafifiedExteriorAlgebra J F)
      (sheafifiedExteriorGenerator J F) :=
  GradedAlgebra.isExteriorAlgebra_ofIso (sheafifiedValIso J F).symm
    (isExteriorAlgebra_sheafify_exteriorAlgebra (𝟙 (toRingCat J Osharp).obj) F.val)

/-- The part of degree zero of the exterior algebra is the structure sheaf. -/
noncomputable def sheafifiedExteriorPieceZeroIso :
    (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).obj
        (exteriorAlgebraPiece (0 : ℤ) F.val) ≅ SheafOfModules.unit (toRingCat J Osharp) :=
  (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).mapIso
      (exteriorAlgebraPieceZeroIso F.val) ≪≫
    PresheafOfModules.sheafifyCounitIso (𝟙 (toRingCat J Osharp).obj)
      (SheafOfModules.unit (toRingCat J Osharp))

/-- The isomorphism `sheafifiedExteriorPieceZeroIso` sends `1` to `1`. -/
theorem sheafifiedExteriorPieceZeroIso_one (U : Cᵒᵖ) :
    (sheafifiedExteriorPieceZeroIso J F).hom.val.app U
        ((sheafifiedExteriorAlgebra J F).one.eval U) =
      (1 : (toRingCat J Osharp).obj.obj U) :=
  (PresheafOfModules.sheafifyCounitIso_map_comp_apply (𝟙 (toRingCat J Osharp).obj)
    (SheafOfModules.unit (toRingCat J Osharp)) (exteriorAlgebraPieceZeroIso F.val).hom U
    ((exteriorAlgebraOne F.val).eval U)).trans (exteriorAlgebraPieceZeroIso_hom_one F.val U)

/-- The exterior algebra is zero in negative degrees. -/
theorem exteriorPiece_eq_zero_of_neg_sheafifiedExteriorAlgebra (n : ℤ) (hn : n < 0) (U : Cᵒᵖ)
    (x : ((sheafifiedExteriorAlgebra J F).piece n).val.obj U) : x = 0 :=
  (exteriorAlgebraGradedAlgebra F.val).sheafify_piece_eq_zero (𝟙 (toRingCat J Osharp).obj) n
    (fun X m ↦ exteriorAlgebraPiece_eq_zero_of_neg hn F.val X m) U x

/-! ### The symmetric algebra -/

/-- The symmetric algebra of `F`, the sheafification of `U ↦ Sym(F(U))`. -/
noncomputable def sheafifiedSymmetricAlgebra : GradedAlgebra.{w, w} (toRingCat J Osharp) :=
  (symPowIntGradedAlgebra F.val).sheafify (𝟙 (toRingCat J Osharp).obj)

/-- The inclusion of `F` into its symmetric algebra. -/
noncomputable def sheafifiedSymmetricGenerator : F ⟶ (sheafifiedSymmetricAlgebra J F).piece 1 :=
  (sheafifiedValIso J F).inv ≫
    (symPowIntGradedAlgebra F.val).sheafifyGen (𝟙 (toRingCat J Osharp).obj)
      (symPowIntGen F.val)

/-- The sheafification of `U ↦ Sym(F(U))` is a symmetric algebra of `F`. -/
theorem isSymmetricAlgebra_sheafifiedSymmetricAlgebra :
    GradedAlgebra.IsSymmetricAlgebra (sheafifiedSymmetricAlgebra J F)
      (sheafifiedSymmetricGenerator J F) :=
  GradedAlgebra.isSymmetricAlgebra_ofIso (sheafifiedValIso J F).symm
    (isSymmetricAlgebra_sheafify_symmetricAlgebra (𝟙 (toRingCat J Osharp).obj) F.val)

/-- The symmetric algebra is zero in negative degrees. -/
theorem symmetricPiece_eq_zero_of_neg_sheafifiedSymmetricAlgebra (n : ℤ) (hn : n < 0) (U : Cᵒᵖ)
    (x : ((sheafifiedSymmetricAlgebra J F).piece n).val.obj U) : x = 0 :=
  (symPowIntGradedAlgebra F.val).sheafify_piece_eq_zero (𝟙 (toRingCat J Osharp).obj) n
    (fun X m ↦ symPowInt_eq_zero_of_neg n F.val hn X m) U x

/-! ### The direct-sum comparison -/

/-- Sheaves of modules on `toRingCat J Osharp` have `ℕ`-indexed coproducts, from the presheaf
case; instance search alone exhausts its budget here. -/
noncomputable instance :
    HasColimitsOfShape (Discrete ℕ) (SheafOfModules.{w} (toRingCat J Osharp)) :=
  @SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
    _ _ _ (toRingCat J Osharp) _ _ _ _ (PresheafOfModules.hasColimitsOfShape _ _)

/-! ### The multiplication field -/

section MulLeft

/-- The inverse of `sheafifiedValIso` is the morphism into the sheafification. -/
theorem sheafifiedValIso_inv_apply (U : Cᵒᵖ) (s : F.val.obj U) :
    (sheafifiedValIso J F).inv.val.app U s =
      Hom.app (sheafifyUnit (𝟙 (toRingCat J Osharp).obj) F.val) U s :=
  PresheafOfModules.sheafifyCounitIso_inv_apply (𝟙 (toRingCat J Osharp).obj) F U s

end MulLeft

end SheafOfModules

end
