/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/ThetaMultiplicativity.lean and
StacksFrontier/AlgebraicGeometry/TwistTensor/TensorPowCongrIntBidegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
public import Preliminaries.SheavesOfModules.SectionProduct.MonoidalRightUnitorCompare
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.SheafOfModules
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.PullbackMultiplication
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor

/-!
# The addition law of the tensor powers and the multiplication of the twists

Let `L` be an invertible module on a scheme.  The addition law
`L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}` is associative and unital for the tensor product sheaf, in
nonnegative degrees.

Let `𝒮` be a graded ring and `U_d` the union of the opens `D₊(f)` of `Proj 𝒮` with `f` of
degree `d`.  The isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(dn)` carry the addition law to the
multiplication of the twists.

## Main definitions

* `DCAG.AlgebraicGeometry.ThetaMul.schemeMonoidal`: the monoidal category of modules on a scheme.
* `DCAG.AlgebraicGeometry.ThetaMul.thetaStepNat`: the addition law of the tensor powers of
  `𝒪_{U_d}(d)`.
* `DCAG.AlgebraicGeometry.ThetaMul.twistMulIsoNat` and
  `DCAG.AlgebraicGeometry.ThetaMul.twistMulIsoVeronese`: the multiplication of the twists on `U_d`.

## Main results

* `DCAG.AlgebraicGeometry.ThetaMul.addIsoSheaf_assoc`,
  `DCAG.AlgebraicGeometry.ThetaMul.addIsoSheaf_zero_left` and
  `DCAG.AlgebraicGeometry.ThetaMul.addIsoSheaf_zero_right`: the laws of the addition, on a site.
* `DCAG.AlgebraicGeometry.ThetaMul.tensorPowModuleAddIso_assoc`,
  `DCAG.AlgebraicGeometry.ThetaMul.tensorPowModuleAddIso_zero_left` and
  `DCAG.AlgebraicGeometry.ThetaMul.tensorPowModuleAddIso_zero_right`: the laws on a scheme.
* `DCAG.AlgebraicGeometry.ThetaMul.theta_mul` and `DCAG.AlgebraicGeometry.ThetaMul.thetaNat_mul`:
  the comparison with the multiplication of the twists.

## Implementation notes

Two monoidal structures on sheaves of `𝒪`-modules are used: the localized one,
`DCAG.SheafInternalHom.monoidalCategory`, and the strict one,
`DCAG.SheafOfModules.Strict.monoidalCategory`, whose tensor product is the tensor product sheaf.
The laws are known for the first, and are carried to the second by the comparison
`DCAG.SheafOfModules.tensorObjIso`.  Several steps are lemmas on an arbitrary monoidal category,
since the forms of the objects in question are equal by definition only.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

attribute [local instance_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Ample
open DCAG.RelativeVeryAmple
open DCAG.SheafOfModules.TensorSheafification

namespace DCAG.AlgebraicGeometry.ThetaMul

universe u w

section UnitComparison

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

/-- A morphism equal to an identity can be inserted into a composite. -/
private theorem comp_id_comp {D : Type*} [Category D] {A B E : D} (a : A ⟶ B) (i : B ⟶ B)
    (hi : i = 𝟙 B) (r : B ⟶ E) : a ≫ r = a ≫ i ≫ r := by rw [hi, Category.id_comp]

attribute [local instance] DCAG.SheafInternalHom.monoidalCategory

/-- The right unitors of the two localized monoidal structures on sheaves of `𝒪`-modules differ by
the isomorphism of their units. -/
theorem rightUnitor_monoidalCategory_hom (M : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) :
    (MonoidalCategoryStruct.rightUnitor (self :=
        (DCAG.SheafOfModules.monoidalCategory 𝒪 h𝒪).toMonoidalCategoryStruct) M).hom =
      M ◁ (AlgebraicGeometry.SheafOfModules.unitIso 𝒪 h𝒪).inv ≫ (ρ_ M).hom := by
  refine comp_id_comp (M ◁ (AlgebraicGeometry.SheafOfModules.unitIso 𝒪 h𝒪).inv)
    (M ◁ 𝟙 _) ?_ _
  exact MonoidalCategory.whiskerLeft_id M _

end UnitComparison

section Bridge

/-- If `p ≫ q` is the identity, then `p ▷ Z ≫ q ▷ Z ≫ m` is `m`. -/
private theorem whiskerRight_comp_cancel {D : Type*} [Category D] [MonoidalCategory D]
    {A B Z W : D} (p : A ⟶ B) (q : B ⟶ A) (hpq : p ≫ q = 𝟙 A) (m : A ⊗ Z ⟶ W) :
    p ▷ Z ≫ q ▷ Z ≫ m = m := by
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hpq,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- If `p ≫ q` is the identity, then `Z ◁ p ≫ Z ◁ q ≫ m` is `m`. -/
private theorem whiskerLeft_comp_cancel {D : Type*} [Category D] [MonoidalCategory D]
    {A B W : D} (Z : D) (p : A ⟶ B) (q : B ⟶ A) (hpq : p ≫ q = 𝟙 A) (m : Z ⊗ A ⟶ W) :
    Z ◁ p ≫ Z ◁ q ≫ m = m := by
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hpq,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A morphism equal to an identity can be omitted at the end of a composite of three. -/
theorem comp_comp_eq_self {C : Type*} [Category C] {A E B : C} (u : A ⟶ E) (f : E ⟶ B)
    (i : B ⟶ B) (hi : i = 𝟙 B) : u ≫ f ≫ i = u ≫ f := by rw [hi, Category.comp_id]

/-- A morphism equal to an identity can be omitted at the end of a composite of four. -/
theorem comp_comp_comp_eq_self {C : Type*} [Category C] {A E F B : C} (u : A ⟶ E)
    (v : E ⟶ F) (f : F ⟶ B) (i : B ⟶ B) (hi : i = 𝟙 B) : u ≫ v ≫ f ≫ i = u ≫ v ≫ f := by
  rw [hi, Category.comp_id]

/-- A morphism equal to an identity can be omitted in the middle of a composite. -/
private theorem comp_cancel_left {C : Type*} [Category C] {A B E : C} (f : A ⟶ B) (i : B ⟶ B)
    (hi : i = 𝟙 B) (g : B ⟶ E) : (f ≫ i) ≫ g = f ≫ g := by rw [hi, Category.comp_id]

/-- Let `w : 𝟙 ⟶ Z` satisfy the left unit law for a multiplication `μ : Z ⊗ T ⟶ M`, and let
`q : A ⟶ 𝟙`.  Then the tensor product of `q ≫ w` and `θ`, followed by `μ`, is `θ` up to the
isomorphisms `A ⊗ P ≅ P` and `M ≅ T`. -/
private theorem unit_tensorHom_cancel {D : Type*} [Category D] [MonoidalCategory D]
    {A Z P T M : D} (q : A ⟶ 𝟙_ D) (w : 𝟙_ D ⟶ Z) (θ : P ⟶ T)
    (map : A ⊗ P ⟶ Z ⊗ T) (μ : Z ⊗ T ⟶ M) (tr : M ⟶ T) (tr' : T ⟶ M)
    (stpi : P ⟶ A ⊗ P) (stp : A ⊗ P ⟶ P)
    (hmap : map = (q ≫ w) ⊗ₘ θ)
    (hunit : w ▷ T ≫ μ = (λ_ T).hom ≫ tr')
    (htr : tr' ≫ tr = 𝟙 T)
    (hzero : q ▷ P ≫ (λ_ P).hom = stp)
    (hstep : stpi ≫ stp = 𝟙 P) :
    stpi ≫ map ≫ μ ≫ tr = θ := by
  have hu : w ▷ T ≫ μ ≫ tr = (λ_ T).hom := by
    rw [← Category.assoc, hunit, Category.assoc, htr, Category.comp_id]
  subst hmap
  rw [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [hu, ← Category.assoc (A ◁ θ), MonoidalCategory.whisker_exchange]
  simp only [Category.assoc]
  rw [MonoidalCategory.leftUnitor_naturality, ← Category.assoc (q ▷ P) (λ_ P).hom θ, hzero,
    ← Category.assoc, hstep, Category.id_comp]

/-- Let `w : 𝟙 ⟶ Z` satisfy the right unit law for a multiplication `μ : T ⊗ Z ⟶ M`, and let
`q : A ⟶ 𝟙`.  Then the tensor product of `θ` and `q ≫ w`, followed by `μ`, is `θ` up to the maps
`P ⊗ A ⟶ P` and `T ⟶ M`. -/
private theorem tensorHom_unit_square {D : Type*} [Category D] [MonoidalCategory D]
    {A P T Z M : D} (q : A ⟶ 𝟙_ D) (w : 𝟙_ D ⟶ Z) (θ : P ⟶ T)
    (map : P ⊗ A ⟶ T ⊗ Z) (μ : T ⊗ Z ⟶ M) (tr : T ⟶ M) (stp : P ⊗ A ⟶ P)
    (hmap : map = θ ⊗ₘ (q ≫ w))
    (hunit : T ◁ w ≫ μ = (ρ_ T).hom ≫ tr)
    (hzero : P ◁ q ≫ (ρ_ P).hom = stp) :
    stp ≫ θ ≫ tr = map ≫ μ := by
  subst hmap
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hunit, ← Category.assoc (θ ▷ A), ← MonoidalCategory.whisker_exchange]
  simp only [Category.assoc]
  rw [← Category.assoc (θ ▷ 𝟙_ D), MonoidalCategory.rightUnitor_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (P ◁ q) (ρ_ P).hom (θ ≫ tr), hzero]

/-- Let two multiplications be associative, and let morphisms between them be compatible with the
products `AB`, `(AB)C` and `BC`.  Then they are compatible with the product `A(BC)`. -/
private theorem square_step {D : Type*} [Category D] [MonoidalCategory D]
    {A B C AB BC ABC A' B' C' AB' BC' ABC' : D}
    {a : A ⊗ B ⟶ AB} {b : B ⊗ C ≅ BC} {p : AB ⊗ C ⟶ ABC} {r : A ⊗ BC ⟶ ABC}
    {a' : A' ⊗ B' ⟶ AB'} {b' : B' ⊗ C' ⟶ BC'} {p' : AB' ⊗ C' ⟶ ABC'}
    {r' : A' ⊗ BC' ⟶ ABC'}
    {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'} {fg : AB ⟶ AB'} {gh : BC ⟶ BC'}
    {fgh : ABC ⟶ ABC'}
    (hL : a ▷ C ≫ p = (α_ A B C).hom ≫ A ◁ b.hom ≫ r)
    (hR : a' ▷ C' ≫ p' = (α_ A' B' C').hom ≫ A' ◁ b' ≫ r')
    (h1 : a ≫ fg = (f ⊗ₘ g) ≫ a')
    (h2 : p ≫ fgh = (fg ⊗ₘ h) ≫ p')
    (h3 : b.hom ≫ gh = (g ⊗ₘ h) ≫ b') :
    r ≫ fgh = (f ⊗ₘ gh) ≫ r' := by
  refine (Iso.cancel_iso_hom_left (α_ A B C ≪≫ MonoidalCategory.whiskerLeftIso A b) _ _).mp ?_
  simp only [Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom, Category.assoc]
  have e1 : a ▷ C ≫ (fg ⊗ₘ h) = ((f ⊗ₘ g) ⊗ₘ h) ≫ a' ▷ C' := by
    simp only [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, ← h1,
      Category.id_comp, Category.comp_id]
  have e2 : (f ⊗ₘ (g ⊗ₘ h)) ≫ A' ◁ b' = A ◁ b.hom ≫ (f ⊗ₘ gh) := by
    simp only [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, ← h3,
      Category.id_comp, Category.comp_id]
  calc (α_ A B C).hom ≫ A ◁ b.hom ≫ r ≫ fgh
      = (a ▷ C ≫ p) ≫ fgh := by rw [hL]; simp only [Category.assoc]
    _ = ((f ⊗ₘ g) ⊗ₘ h) ≫ (a' ▷ C' ≫ p') := by
          rw [Category.assoc, h2, ← Category.assoc, e1, Category.assoc]
    _ = (α_ A B C).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ A' ◁ b' ≫ r' := by
          rw [hR, ← Category.assoc, MonoidalCategory.associator_naturality]
          simp only [Category.assoc]
    _ = (α_ A B C).hom ≫ A ◁ b.hom ≫ (f ⊗ₘ gh) ≫ r' := by
          rw [← Category.assoc (f ⊗ₘ _), e2, Category.assoc]

/-- An associativity law is preserved by conjugation with isomorphisms of the tensor products. -/
private theorem assoc_conj_square {D : Type*} [Category D] [MonoidalCategory D]
    {A B E TAB P Q TBC W V V' U G G' : D}
    {iw : TAB ⊗ E ≅ W} {iab : A ⊗ B ≅ TAB} {ipc : P ⊗ E ≅ V} {ibc : B ⊗ E ≅ TBC}
    {iu : A ⊗ TBC ≅ U} {iq : A ⊗ Q ≅ V'}
    {mab : A ⊗ B ⟶ P} {mpc : P ⊗ E ⟶ G} {mbc : B ⊗ E ⟶ Q} {maq : A ⊗ Q ⟶ G'} {k : G' ⟶ G}
    {wr : W ⟶ V} {al : W ⟶ U} {wl : U ⟶ V'}
    (hwr : wr = iw.inv ≫ (iab.inv ≫ mab) ▷ E ≫ ipc.hom)
    (hal : al = (iw.inv ≫ (iab.inv ⊗ₘ 𝟙 E)) ≫ ((α_ A B E).hom ≫ ((𝟙 A ⊗ₘ ibc.hom) ≫ iu.hom)))
    (hwl : wl = iu.inv ≫ A ◁ (ibc.inv ≫ mbc) ≫ iq.hom)
    (hloc : mab ▷ E ≫ mpc = (α_ A B E).hom ≫ A ◁ mbc ≫ maq ≫ k) :
    wr ≫ ipc.inv ≫ mpc = al ≫ wl ≫ (iq.inv ≫ maq) ≫ k := by
  subst hwr hal hwl
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom, Iso.hom_inv_id_assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc]
  rw [hloc]

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The strict monoidal structure on sheaves of `𝒪`-modules ([Stacks, Tag 01CA]), without its laws.
-/
abbrev strStruct : MonoidalCategoryStruct (SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) :=
  (DCAG.SheafOfModules.Strict.monoidalCategory 𝒪 h𝒪).toMonoidalCategoryStruct

attribute [local instance] DCAG.SheafOfModules.monoidalCategory

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Right whiskering in the strict structure is that in the localized one, up to the comparison of
the tensor products. -/
theorem str_whiskerRight {A A' : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)} (f : A ⟶ A')
    (Z : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) :
    MonoidalCategoryStruct.whiskerRight (self := strStruct 𝒪 h𝒪) f Z =
      (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 A Z).inv ≫ f ▷ Z ≫
        (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 A' Z).hom :=
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Left whiskering in the strict structure is that in the localized one, up to the comparison of
the tensor products. -/
theorem str_whiskerLeft (A : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪))
    {B B' : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)} (g : B ⟶ B') :
    MonoidalCategoryStruct.whiskerLeft (self := strStruct 𝒪 h𝒪) A g =
      (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 A B).inv ≫ A ◁ g ≫
        (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 A B').hom :=
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The associator of the strict structure is that of the localized one, up to the comparison of the
tensor products. -/
theorem str_associator (A B E : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) :
    (MonoidalCategoryStruct.associator (self := strStruct 𝒪 h𝒪) A B E).hom =
      ((DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪
          ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ (𝒪) (forget₂ CommRingCat RingCat) (h𝒪)⟩).obj
              (A)).obj (B))) E).inv ≫
          ((DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 A B).inv ⊗ₘ 𝟙 E)) ≫
        ((α_ A B E).hom ≫
          ((𝟙 A ⊗ₘ (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 B E).hom) ≫
            (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 A
              ((((DCAG.SheafOfModules.Tensor.sheafTensor
                ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ (𝒪) (forget₂ CommRingCat RingCat)
                  (h𝒪)⟩).obj (B)).obj (E)))).hom)) :=
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The left unitor of the strict structure is that of the localized one, up to the comparison of
the tensor products. -/
theorem str_leftUnitor (A : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) :
    (MonoidalCategoryStruct.leftUnitor (self := strStruct 𝒪 h𝒪) A).hom =
      (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪
          (_root_.SheafOfModules.unit (structureSheaf 𝒪 h𝒪)) A).inv ≫ (λ_ A).hom :=
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Right whiskering of a morphism to the unit followed by the left unitor, in the two structures.
-/
theorem str_whiskerRight_leftUnitor {A : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)}
    (g : A ⟶ _root_.SheafOfModules.unit (structureSheaf 𝒪 h𝒪))
    (Z : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) :
    MonoidalCategoryStruct.whiskerRight (self := strStruct 𝒪 h𝒪) g Z ≫
        (MonoidalCategoryStruct.leftUnitor (self := strStruct 𝒪 h𝒪) Z).hom =
      (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 A Z).inv ≫ g ▷ Z ≫ (λ_ Z).hom := by
  rw [str_whiskerRight, str_leftUnitor, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The right unitor of the strict structure is that of the localized one, up to the comparison of
the tensor products. -/
theorem str_rightUnitor (A : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) :
    (MonoidalCategoryStruct.rightUnitor (self := strStruct 𝒪 h𝒪) A).hom =
      (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 A
          (_root_.SheafOfModules.unit (structureSheaf 𝒪 h𝒪))).inv ≫ (ρ_ A).hom :=
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Left whiskering of a morphism to the unit followed by the right unitor, in the two structures.
-/
theorem str_whiskerLeft_rightUnitor (Z : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪))
    {A : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)}
    (g : A ⟶ _root_.SheafOfModules.unit (structureSheaf 𝒪 h𝒪)) :
    MonoidalCategoryStruct.whiskerLeft (self := strStruct 𝒪 h𝒪) Z g ≫
        (MonoidalCategoryStruct.rightUnitor (self := strStruct 𝒪 h𝒪) Z).hom =
      (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 Z A).inv ≫ Z ◁ g ≫ (ρ_ Z).hom := by
  rw [str_whiskerLeft, str_rightUnitor, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

section Powers

open AlgebraicGeometry.SheafOfModules

variable (L : SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) [DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

/-- The addition law `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}` for the localized tensor product. -/
def addIsoLoc (n m : ℤ) :
    tensorPow 𝒪 h𝒪 L n ⊗ tensorPow 𝒪 h𝒪 L m ≅ tensorPow 𝒪 h𝒪 L (n + m) :=
  tensorPowAddIso 𝒪 h𝒪 L n m

/-- The addition law for the tensor product sheaf is that for the localized tensor product, up to
the comparison of the two. -/
theorem addIsoSheaf_hom (n m : ℤ) :
    (tensorPowAddIsoSheaf 𝒪 h𝒪 L n m).hom =
      (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪 (tensorPow 𝒪 h𝒪 L n) (tensorPow 𝒪 h𝒪 L m)).inv ≫
        (addIsoLoc 𝒪 h𝒪 L n m).hom :=
  congrArg (fun φ ↦ φ ≫ (addIsoLoc 𝒪 h𝒪 L n m).hom)
    (congrArg Iso.inv (tensorIso_eq 𝒪 h𝒪 (tensorPow 𝒪 h𝒪 L n) (tensorPow 𝒪 h𝒪 L m)))

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The addition law is associative for the localized tensor product, in nonnegative degrees. -/
private theorem loc_addIso_assoc (a b c : ℕ) :
    (addIsoLoc 𝒪 h𝒪 L (a : ℤ) (b : ℤ)).hom ▷ tensorPow 𝒪 h𝒪 L (c : ℤ) ≫
        (addIsoLoc 𝒪 h𝒪 L ((a : ℤ) + (b : ℤ)) (c : ℤ)).hom =
      (α_ (tensorPow 𝒪 h𝒪 L (a : ℤ)) (tensorPow 𝒪 h𝒪 L (b : ℤ))
          (tensorPow 𝒪 h𝒪 L (c : ℤ))).hom ≫
        tensorPow 𝒪 h𝒪 L (a : ℤ) ◁ (addIsoLoc 𝒪 h𝒪 L (b : ℤ) (c : ℤ)).hom ≫
          (addIsoLoc 𝒪 h𝒪 L (a : ℤ) ((b : ℤ) + (c : ℤ))).hom ≫
            (tensorPowNatCongrIso 𝒪 h𝒪 L (Nat.add_assoc a b c).symm).hom :=
  congrArg Iso.hom (tensorPowAddIso_assoc_natCast 𝒪 h𝒪 L a b c)

/-- The addition law is associative for the tensor product sheaf, in nonnegative degrees. -/
theorem addIsoSheaf_assoc (a b c : ℕ) :
    MonoidalCategoryStruct.whiskerRight (self := strStruct 𝒪 h𝒪)
          (tensorPowAddIsoSheaf 𝒪 h𝒪 L (a : ℤ) (b : ℤ)).hom (tensorPow 𝒪 h𝒪 L (c : ℤ)) ≫
        (tensorPowAddIsoSheaf 𝒪 h𝒪 L ((a : ℤ) + (b : ℤ)) (c : ℤ)).hom =
      (MonoidalCategoryStruct.associator (self := strStruct 𝒪 h𝒪) (tensorPow 𝒪 h𝒪 L (a : ℤ))
          (tensorPow 𝒪 h𝒪 L (b : ℤ)) (tensorPow 𝒪 h𝒪 L (c : ℤ))).hom ≫
        MonoidalCategoryStruct.whiskerLeft (self := strStruct 𝒪 h𝒪) (tensorPow 𝒪 h𝒪 L (a : ℤ))
            (tensorPowAddIsoSheaf 𝒪 h𝒪 L (b : ℤ) (c : ℤ)).hom ≫
          (tensorPowAddIsoSheaf 𝒪 h𝒪 L (a : ℤ) ((b : ℤ) + (c : ℤ))).hom ≫
            (tensorPowNatCongrIso 𝒪 h𝒪 L (Nat.add_assoc a b c).symm).hom := by
  simp only [addIsoSheaf_hom 𝒪 h𝒪 L]
  exact assoc_conj_square (str_whiskerRight 𝒪 h𝒪 _ _) (str_associator 𝒪 h𝒪 _ _ _)
    (str_whiskerLeft 𝒪 h𝒪 _ _) (loc_addIso_assoc 𝒪 h𝒪 L a b c)

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The isomorphism `L^{⊗ 0} ≅ 𝒪` is that of the two unit objects. -/
theorem tensorPowZeroIso_hom_comp_unitIso_inv :
    (tensorPowZeroIso 𝒪 h𝒪 L).hom ≫ (unitIso 𝒪 h𝒪).inv = 𝟙 (tensorPow 𝒪 h𝒪 L 0) :=
  (tensorPowZeroIso 𝒪 h𝒪 L).hom_inv_id

/-- The left unit law of the addition law for the tensor product sheaf, with `L^{⊗ 0} ≅ 𝒪`. -/
theorem addIsoSheaf_zero_left (b : ℕ) :
    MonoidalCategoryStruct.whiskerRight (self := strStruct 𝒪 h𝒪)
          (tensorPowZeroIso 𝒪 h𝒪 L).hom (tensorPow 𝒪 h𝒪 L (b : ℤ)) ≫
        (MonoidalCategoryStruct.leftUnitor (self := strStruct 𝒪 h𝒪)
          (tensorPow 𝒪 h𝒪 L (b : ℤ))).hom =
      (tensorPowAddIsoSheaf 𝒪 h𝒪 L ((0 : ℕ) : ℤ) (b : ℤ)).hom ≫
        (tensorPowNatCongrIso 𝒪 h𝒪 L (Nat.zero_add b)).hom := by
  have hzl := congrArg Iso.hom (tensorPowAddIso_zero_left_natCast 𝒪 h𝒪 L b)
  rw [Iso.trans_hom] at hzl
  rw [addIsoSheaf_hom, str_whiskerRight_leftUnitor,
    _root_.AlgebraicGeometry.leftUnitor_sheafOfModulesMonoidal_hom, ← hzl]
  refine Eq.trans (congrArg (fun z ↦ (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪
      (tensorPow 𝒪 h𝒪 L 0) (tensorPow 𝒪 h𝒪 L (b : ℤ))).inv ≫ z)
    (whiskerRight_comp_cancel (tensorPowZeroIso 𝒪 h𝒪 L).hom (unitIso 𝒪 h𝒪).inv
      (tensorPowZeroIso_hom_comp_unitIso_inv 𝒪 h𝒪 L)
      ((tensorPowAddIso 𝒪 h𝒪 L ((0 : ℕ) : ℤ) (b : ℤ)).hom ≫
        (tensorPowNatCongrIso 𝒪 h𝒪 L (Nat.zero_add b)).hom))) ?_
  exact (Category.assoc _ _ _).symm

/-- The right unit law of the addition law for the tensor product sheaf, with `L^{⊗ 0} ≅ 𝒪`. -/
theorem addIsoSheaf_zero_right (a : ℕ) :
    MonoidalCategoryStruct.whiskerLeft (self := strStruct 𝒪 h𝒪) (tensorPow 𝒪 h𝒪 L (a : ℤ))
          (tensorPowZeroIso 𝒪 h𝒪 L).hom ≫
        (MonoidalCategoryStruct.rightUnitor (self := strStruct 𝒪 h𝒪)
          (tensorPow 𝒪 h𝒪 L (a : ℤ))).hom =
      (tensorPowAddIsoSheaf 𝒪 h𝒪 L (a : ℤ) ((0 : ℕ) : ℤ)).hom := by
  have hzr := congrArg Iso.hom (tensorPowAddIso_zero_right_natCast 𝒪 h𝒪 L a)
  rw [addIsoSheaf_hom, str_whiskerLeft_rightUnitor, rightUnitor_monoidalCategory_hom, ← hzr]
  exact congrArg (fun z ↦ (DCAG.SheafOfModules.tensorObjIso 𝒪 h𝒪
      (tensorPow 𝒪 h𝒪 L (a : ℤ)) (tensorPow 𝒪 h𝒪 L 0)).inv ≫ z)
    (whiskerLeft_comp_cancel (tensorPow 𝒪 h𝒪 L (a : ℤ)) (tensorPowZeroIso 𝒪 h𝒪 L).hom
      (unitIso 𝒪 h𝒪).inv (tensorPowZeroIso_hom_comp_unitIso_inv 𝒪 h𝒪 L)
      (tensorPowAddIso 𝒪 h𝒪 L (a : ℤ) ((0 : ℕ) : ℤ)).hom)

end Powers

end Bridge

section Scheme

/-- The monoidal category of modules on a scheme ([Stacks, Tag 01CA]). -/
@[instance_reducible]
def schemeMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  DCAG.PullbackGradedAlgebra.monoidalCategory X.toRingedSpace

/-- The same monoidal category, over the form
`DCAG.SheafOfModules.TensorSheafification.structureSheaf` of the structure sheaf. -/
@[instance_reducible]
def strictSchemeMonoidal (X : Scheme.{u}) :
    MonoidalCategory (SheafOfModules.{u}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
        (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X))) :=
  DCAG.SheafOfModules.Strict.monoidalCategory X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)

attribute [local instance] schemeMonoidal strictSchemeMonoidal

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

variable (X : Scheme.{u})

/-- The isomorphism `DCAG.RelativeVeryAmple.tensorModulesMapIso` of tensor products is the tensor
product of the two isomorphisms. -/
theorem tensorModulesMapIso_hom {A A' B B' : X.Modules} (e : A ≅ A') (g : B ≅ B') :
    (tensorModulesMapIso X e g).hom = e.hom ⊗ₘ g.hom :=
  (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.sheaf e.hom g.hom).trans
    (DCAG.SheafOfModules.tensorSheafMapIso_hom_eq X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) e g)

/-- The addition law of the tensor powers of an invertible module on a scheme is associative, in
nonnegative degrees. -/
theorem tensorPowModuleAddIso_assoc (L : X.Modules) [IsInvertibleModule X L] (a b c : ℕ) :
    MonoidalCategoryStruct.whiskerRight
        (self := (schemeMonoidal X).toMonoidalCategoryStruct)
        (tensorPowModuleAddIso X L (a : ℤ) (b : ℤ)).hom (tensorPowModule X L (c : ℤ)) ≫
        (tensorPowModuleAddIso X L ((a : ℤ) + (b : ℤ)) (c : ℤ)).hom =
      (MonoidalCategoryStruct.associator (self := (schemeMonoidal X).toMonoidalCategoryStruct)
          (tensorPowModule X L (a : ℤ)) (tensorPowModule X L (b : ℤ))
          (tensorPowModule X L (c : ℤ))).hom ≫
        MonoidalCategoryStruct.whiskerLeft
          (self := (schemeMonoidal X).toMonoidalCategoryStruct)
          (tensorPowModule X L (a : ℤ)) (tensorPowModuleAddIso X L (b : ℤ) (c : ℤ)).hom ≫
          (tensorPowModuleAddIso X L (a : ℤ) ((b : ℤ) + (c : ℤ))).hom ≫
            (tensorPowModuleCongr X L
              (show (a : ℤ) + ((b : ℤ) + (c : ℤ)) = (a : ℤ) + (b : ℤ) + (c : ℤ) from
                by ring)).hom :=
  addIsoSheaf_assoc X.presheaf (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L a b c

/-- The left unit law of the addition law on a scheme, with `L^{⊗ 0} ≅ 𝒪_X`. -/
theorem tensorPowModuleAddIso_zero_left (L : X.Modules) [IsInvertibleModule X L] (b : ℕ) :
    (tensorPowModuleZeroIso X L).hom ▷ tensorPowModule X L (b : ℤ) ≫
        (λ_ (tensorPowModule X L (b : ℤ))).hom =
      (tensorPowModuleAddIso X L ((0 : ℕ) : ℤ) (b : ℤ)).hom ≫
        (tensorPowModuleCongr X L
          (show (((0 : ℕ) : ℤ) + (b : ℤ)) = (b : ℤ) from by push_cast; ring)).hom :=
  addIsoSheaf_zero_left X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L b

/-- The right unit law of the addition law on a scheme, with `L^{⊗ 0} ≅ 𝒪_X`. -/
theorem tensorPowModuleAddIso_zero_right (L : X.Modules) [IsInvertibleModule X L] (a : ℕ) :
    tensorPowModule X L (a : ℤ) ◁ (tensorPowModuleZeroIso X L).hom ≫
        (ρ_ (tensorPowModule X L (a : ℤ))).hom =
      (tensorPowModuleAddIso X L (a : ℤ) ((0 : ℕ) : ℤ)).hom :=
  addIsoSheaf_zero_right X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L a

/-- The isomorphism `L^{⊗ n} ⊗ L^{⊗ (-n)} ≅ 𝒪_X` for an invertible module `L` ([Stacks, Tag 01CU]).
-/
def tensorPowModuleInvIsoRight (L : X.Modules) [IsInvertibleModule X L] (n : ℤ) :
    tensorPowModule X L n ⊗ tensorPowModule X L (-n) ≅ 𝟙_ X.Modules :=
  tensorPowModuleAddIso X L n (-n) ≪≫
    tensorPowModuleCongr X L (show n + -n = 0 from by ring) ≪≫ tensorPowModuleZeroIso X L

end Scheme

section DegreeOpen

open DCAG.AlgebraicGeometry.CommonDegreeTwist
open DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen

attribute [local instance] schemeMonoidal strictSchemeMonoidal

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮] (d : ℕ)

/-- The multiplication of the twists on `U_d` is associative. -/
theorem twistMulIso_assoc (n m k : ℤ) :
    (twistMulIso 𝒮 d n m).hom ▷ twist 𝒮 d ((d : ℤ) * k) ≫ (twistMulIso 𝒮 d (n + m) k).hom =
      (α_ (twist 𝒮 d ((d : ℤ) * n)) (twist 𝒮 d ((d : ℤ) * m))
          (twist 𝒮 d ((d : ℤ) * k))).hom ≫
        twist 𝒮 d ((d : ℤ) * n) ◁ (twistMulIso 𝒮 d m k).hom ≫
          (twistMulIso 𝒮 d n (m + k)).hom ≫
            eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
              (show (d : ℤ) * (n + (m + k)) = (d : ℤ) * (n + m + k) from by ring)) :=
  DCAG.AlgebraicGeometry.TwistTensor.twistMulHom_assoc 𝒮 d n m k

/-- The left unit law of the multiplication of the twists on `U_d`, with `𝒪_{U_d} ≅ 𝒪_{U_d}(0)`. -/
theorem twistMulIso_zero_left (m : ℤ) :
    ((twistZeroIsoUnit 𝒮 d).inv ≫
          eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
            (show (0 : ℤ) = (d : ℤ) * 0 from by ring))) ▷ twist 𝒮 d ((d : ℤ) * m) ≫
        (twistMulIso 𝒮 d 0 m).hom =
      (λ_ (twist 𝒮 d ((d : ℤ) * m))).hom ≫
        eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
          (show (d : ℤ) * m = (d : ℤ) * (0 + m) from by ring)) :=
  DCAG.AlgebraicGeometry.TwistTensor.twistMulHom_one_left 𝒮 d m

/-- The right unit law of the multiplication of the twists on `U_d`, with `𝒪_{U_d} ≅ 𝒪_{U_d}(0)`. -/
theorem twistMulIso_zero_right (n : ℤ) :
    twist 𝒮 d ((d : ℤ) * n) ◁
          ((twistZeroIsoUnit 𝒮 d).inv ≫
            eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
              (show (0 : ℤ) = (d : ℤ) * 0 from by ring))) ≫
        (twistMulIso 𝒮 d n 0).hom =
      (ρ_ (twist 𝒮 d ((d : ℤ) * n))).hom ≫
        eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
          (show (d : ℤ) * n = (d : ℤ) * (n + 0) from by ring)) :=
  DCAG.AlgebraicGeometry.TwistTensor.twistMulHom_one_right 𝒮 d n

/-- In degree one, the isomorphism `𝒪_{U_d}(d)^{⊗ 1} ≅ 𝒪_{U_d}(d)` is the canonical one. -/
theorem theta_one_eq : theta 𝒮 d 1 = twistOneIso 𝒮 d :=
  Iso.ext
    (unit_tensorHom_cancel
      (tensorPowModuleZeroIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
        (twist 𝒮 d (d : ℤ))).hom
      ((twistZeroIsoUnit 𝒮 d).inv ≫
        eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
          (show (0 : ℤ) = (d : ℤ) * 0 from by ring)))
      (twistOneIso 𝒮 d).hom
      (tensorModulesMapIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
        (theta 𝒮 d 0) (twistOneIso 𝒮 d)).hom
      (twistMulIso 𝒮 d 0 1).hom
      (eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
        (show (d : ℤ) * ((0 : ℤ) + 1) = (d : ℤ) * (((0 + 1 : ℕ)) : ℤ) from by push_cast; ring)))
      (eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
        (show (d : ℤ) * 1 = (d : ℤ) * (0 + 1) from by ring)))
      (thetaStep 𝒮 d 0).inv (thetaStep 𝒮 d 0).hom
      ((tensorModulesMapIso_hom (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
          (theta 𝒮 d 0) (twistOneIso 𝒮 d)).trans
        (congrArg (fun φ ↦ φ ⊗ₘ (twistOneIso 𝒮 d).hom) (rfl : (theta 𝒮 d 0).hom = _)))
      (twistMulIso_zero_left 𝒮 d 1)
      (by rw [eqToHom_trans]; rfl)
      (tensorPowModuleAddIso_zero_left (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
        (twist 𝒮 d (d : ℤ)) 1)
      (thetaStep 𝒮 d 0).inv_hom_id)

/-- The addition law `𝒪_{U_d}(d)^{⊗ n} ⊗ 𝒪_{U_d}(d)^{⊗ m} ≅ 𝒪_{U_d}(d)^{⊗ (n + m)}` for natural
numbers `n` and `m`. -/
def thetaStepNat (n m : ℕ) :
    tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
          (n : ℤ) ⊗
        tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
          (m : ℤ) ≅
      tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
        ((n + m : ℕ) : ℤ) :=
  tensorPowModuleAddIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
    (twist 𝒮 d (d : ℤ)) (n : ℤ) (m : ℤ)

/-- The multiplication `𝒪_{U_d}(dn) ⊗ 𝒪_{U_d}(dm) ≅ 𝒪_{U_d}(d(n + m))` for natural numbers `n` and
`m`. -/
def twistMulIsoNat (n m : ℕ) :
    twist 𝒮 d ((d : ℤ) * (n : ℤ)) ⊗ twist 𝒮 d ((d : ℤ) * (m : ℤ)) ≅
      twist 𝒮 d ((d : ℤ) * ((n + m : ℕ) : ℤ)) :=
  twistMulIso 𝒮 d (n : ℤ) (m : ℤ)

/-- Associativity of `thetaStepNat` in the degrees `n`, `m` and `1`. -/
theorem thetaStepNat_assoc (n m : ℕ) :
    (thetaStepNat 𝒮 d n m).hom ▷
        tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
          (((1 : ℕ)) : ℤ) ≫
        (thetaStepNat 𝒮 d (n + m) 1).hom =
      (α_ _ _ _).hom ≫
        tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
            (n : ℤ) ◁ (thetaStepNat 𝒮 d m 1).hom ≫
          (thetaStepNat 𝒮 d n (m + 1)).hom :=
  (tensorPowModuleAddIso_assoc (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
      (twist 𝒮 d (d : ℤ)) n m 1).trans (comp_comp_comp_eq_self _ _ _ _ rfl)

/-- Associativity of `twistMulIsoNat` in the degrees `n`, `m` and `1`. -/
theorem twistMulIsoNat_assoc (n m : ℕ) :
    (twistMulIsoNat 𝒮 d n m).hom ▷ twist 𝒮 d ((d : ℤ) * (((1 : ℕ)) : ℤ)) ≫
        (twistMulIsoNat 𝒮 d (n + m) 1).hom =
      (α_ _ _ _).hom ≫
        twist 𝒮 d ((d : ℤ) * (n : ℤ)) ◁ (twistMulIsoNat 𝒮 d m 1).hom ≫
          (twistMulIsoNat 𝒮 d n (m + 1)).hom :=
  (twistMulIso_assoc 𝒮 d (n : ℤ) (m : ℤ) (((1 : ℕ)) : ℤ)).trans
    (comp_comp_comp_eq_self _ _ _ _ rfl)

/-- The isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(dn)` are compatible with the multiplications in the
degrees `n` and `1`. -/
theorem theta_mul_one_nat (n : ℕ) :
    (thetaStepNat 𝒮 d n 1).hom ≫ (theta 𝒮 d (n + 1)).hom =
      ((theta 𝒮 d n).hom ⊗ₘ (theta 𝒮 d 1).hom) ≫ (twistMulIsoNat 𝒮 d n 1).hom :=
  (comp_cancel_left (thetaStepNat 𝒮 d n 1).hom _ rfl (theta 𝒮 d (n + 1)).hom).symm.trans
    ((theta_mul_one 𝒮 d n).trans
      ((comp_comp_eq_self _ _ _ rfl).trans
        (congrArg (fun z ↦ z ≫ (twistMulIsoNat 𝒮 d n 1).hom)
          ((tensorModulesMapIso_hom (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
              (theta 𝒮 d n) (twistOneIso 𝒮 d)).trans
            (congrArg (fun e ↦ (theta 𝒮 d n).hom ⊗ₘ Iso.hom e)
              (theta_one_eq 𝒮 d).symm)))))

/-- The isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(dn)` are compatible with the multiplications in the
degrees `n` and `0`. -/
theorem theta_mul_zero_nat (n : ℕ) :
    (thetaStepNat 𝒮 d n 0).hom ≫ (theta 𝒮 d (n + 0)).hom =
      ((theta 𝒮 d n).hom ⊗ₘ (theta 𝒮 d 0).hom) ≫ (twistMulIsoNat 𝒮 d n 0).hom :=
  (comp_comp_eq_self (thetaStepNat 𝒮 d n 0).hom (theta 𝒮 d n).hom _ rfl).symm.trans
    (tensorHom_unit_square
      (tensorPowModuleZeroIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
        (twist 𝒮 d (d : ℤ))).hom
      ((twistZeroIsoUnit 𝒮 d).inv ≫
        eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
          (show (0 : ℤ) = (d : ℤ) * 0 from by ring)))
      (theta 𝒮 d n).hom
      ((theta 𝒮 d n).hom ⊗ₘ (theta 𝒮 d 0).hom)
      (twistMulIsoNat 𝒮 d n 0).hom
      (eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
        (show (d : ℤ) * (n : ℤ) = (d : ℤ) * ((n : ℤ) + 0) from by ring)))
      (thetaStepNat 𝒮 d n 0).hom
      (congrArg (fun φ ↦ (theta 𝒮 d n).hom ⊗ₘ φ) (rfl : (theta 𝒮 d 0).hom = _))
      (twistMulIso_zero_right 𝒮 d (n : ℤ))
      (tensorPowModuleAddIso_zero_right (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
        (twist 𝒮 d (d : ℤ)) n))

/-- The isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(dn)` are compatible with the multiplications. -/
theorem theta_mul (n m : ℕ) :
    (thetaStepNat 𝒮 d n m).hom ≫ (theta 𝒮 d (n + m)).hom =
      ((theta 𝒮 d n).hom ⊗ₘ (theta 𝒮 d m).hom) ≫ (twistMulIsoNat 𝒮 d n m).hom := by
  induction m with
  | zero => exact theta_mul_zero_nat 𝒮 d n
  | succ k ih =>
      exact square_step (thetaStepNat_assoc 𝒮 d n k) (twistMulIsoNat_assoc 𝒮 d n k) ih
        (theta_mul_one_nat 𝒮 d (n + k)) (theta_mul_one_nat 𝒮 d k)

/-- The multiplication `𝒪_{U_d}(nd) ⊗ 𝒪_{U_d}(md) ≅ 𝒪_{U_d}((n + m)d)`. -/
def twistMulIsoVeronese (n m : ℕ) :
    twist 𝒮 d ((n * d : ℕ) : ℤ) ⊗ twist 𝒮 d ((m * d : ℕ) : ℤ) ≅
      twist 𝒮 d (((n + m) * d : ℕ) : ℤ) :=
  (eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
        (show ((n * d : ℕ) : ℤ) = (d : ℤ) * (n : ℤ) from by push_cast; ring)) ⊗ᵢ
      eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
        (show ((m * d : ℕ) : ℤ) = (d : ℤ) * (m : ℤ) from by push_cast; ring))) ≪≫
    twistMulIsoNat 𝒮 d n m ≪≫
    eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
      (show (d : ℤ) * ((n + m : ℕ) : ℤ) = (((n + m) * d : ℕ) : ℤ) from by push_cast; ring))

/-- The isomorphism `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(nd)` is that to `𝒪_{U_d}(dn)` followed by
`𝒪(dn) ≅ 𝒪(nd)`. -/
theorem thetaNat_hom (n : ℕ) :
    (thetaNat 𝒮 d n).hom = (theta 𝒮 d n).hom ≫
      eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
        (show (d : ℤ) * (n : ℤ) = ((n * d : ℕ) : ℤ) from by push_cast; ring)) :=
  rfl

/-- The multiplication `twistMulIsoVeronese` is `twistMulIsoNat` up to the isomorphisms
`𝒪(nd) ≅ 𝒪(dn)`. -/
theorem twistMulIsoVeronese_hom (n m : ℕ) :
    (twistMulIsoVeronese 𝒮 d n m).hom =
      (eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
            (show ((n * d : ℕ) : ℤ) = (d : ℤ) * (n : ℤ) from by push_cast; ring)) ⊗ₘ
          eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
            (show ((m * d : ℕ) : ℤ) = (d : ℤ) * (m : ℤ) from by push_cast; ring))) ≫
        (twistMulIsoNat 𝒮 d n m).hom ≫
          eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
            (show (d : ℤ) * ((n + m : ℕ) : ℤ) = (((n + m) * d : ℕ) : ℤ) from by
              push_cast; ring)) :=
  rfl

/-- The isomorphisms `𝒪(dn) ≅ 𝒪(nd)` and `𝒪(nd) ≅ 𝒪(dn)` are inverse to each other. -/
private theorem veronese_eqToHom_cancel (n : ℕ) :
    eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
        (show (d : ℤ) * (n : ℤ) = ((n * d : ℕ) : ℤ) from by push_cast; ring)) ≫
      eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
        (show ((n * d : ℕ) : ℤ) = (d : ℤ) * (n : ℤ) from by push_cast; ring)) =
      𝟙 (twist 𝒮 d ((d : ℤ) * (n : ℤ))) := by
  exact (eqToHom_trans _ _).trans rfl

/-- The first half of `thetaNat_mul`: the change of the degree of the product. -/
private theorem thetaNat_mul_left (n m : ℕ)
    (h : (thetaStepNat 𝒮 d n m).hom ≫ (theta 𝒮 d (n + m)).hom =
      ((theta 𝒮 d n).hom ⊗ₘ (theta 𝒮 d m).hom) ≫ (twistMulIsoNat 𝒮 d n m).hom) :
    (thetaStepNat 𝒮 d n m).hom ≫ (thetaNat 𝒮 d (n + m)).hom =
      ((theta 𝒮 d n).hom ⊗ₘ (theta 𝒮 d m).hom) ≫
        (twistMulIsoNat 𝒮 d n m).hom ≫
          eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
            (show (d : ℤ) * ((n + m : ℕ) : ℤ) = (((n + m) * d : ℕ) : ℤ) from by
              push_cast; ring)) := by
  rw [thetaNat_hom, ← Category.assoc, h, Category.assoc]

/-- The second half of `thetaNat_mul`: the change of the degrees of the factors. -/
private theorem thetaNat_mul_right (n m : ℕ) :
    ((theta 𝒮 d n).hom ⊗ₘ (theta 𝒮 d m).hom) ≫
        (twistMulIsoNat 𝒮 d n m).hom ≫
          eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
            (show (d : ℤ) * ((n + m : ℕ) : ℤ) = (((n + m) * d : ℕ) : ℤ) from by
              push_cast; ring)) =
      ((thetaNat 𝒮 d n).hom ⊗ₘ (thetaNat 𝒮 d m).hom) ≫ (twistMulIsoVeronese 𝒮 d n m).hom := by
  rw [thetaNat_hom, thetaNat_hom, twistMulIsoVeronese_hom,
    ← Category.assoc (((theta 𝒮 d n).hom ≫ _) ⊗ₘ ((theta 𝒮 d m).hom ≫ _)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc (theta 𝒮 d n).hom,
    Category.assoc (theta 𝒮 d m).hom, veronese_eqToHom_cancel, veronese_eqToHom_cancel,
    Category.comp_id, Category.comp_id]

/-- The isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(nd)` are compatible with the multiplications. -/
theorem thetaNat_mul (n m : ℕ) :
    (thetaStepNat 𝒮 d n m).hom ≫ (thetaNat 𝒮 d (n + m)).hom =
      ((thetaNat 𝒮 d n).hom ⊗ₘ (thetaNat 𝒮 d m).hom) ≫
        (twistMulIsoVeronese 𝒮 d n m).hom :=
  (thetaNat_mul_left 𝒮 d n m (theta_mul 𝒮 d n m)).trans
    (thetaNat_mul_right 𝒮 d n m)

end DegreeOpen

end DCAG.AlgebraicGeometry.ThetaMul
