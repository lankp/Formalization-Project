/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/InverseImage/AbelianSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.CommGrp_
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The inverse image of abelian sheaves is exact

Sheaves of abelian groups on a site are the commutative group objects of the category of sheaves of
sets. So the inverse image of a morphism of topoi induces a functor on abelian sheaves. It is exact.

## Main definitions

* `CategoryTheory.Sites.AbelianSheaf.equivalence`: abelian sheaves are the commutative group objects
  in sheaves of sets.
* `CategoryTheory.Sites.abelianInverseImage`: the inverse image of abelian sheaves along a morphism
  of topoi.
* `CategoryTheory.Sites.abelianInverseImageForgetIso`: its underlying sheaf of sets is the inverse
  image of the underlying sheaf of sets.

## Main results

* `CategoryTheory.Sites.abelianInverseImage_exact`: the inverse image of abelian sheaves is exact.

## References

* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public section

namespace CategoryTheory.Sites

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

universe v u v' u' w w'

variable {C : Type u} [Category.{v} C]

namespace AbelianSheaf

/-- The group object structure on the underlying presheaf of sets of a presheaf of abelian groups.
-/
@[sga "3 I 2.1.1" "partial, special case"]
noncomputable abbrev presheafGrpObj (R : C ⥤ AddCommGrpCat.{w}) :
    GrpObj (R ⋙ forget AddCommGrpCat.{w}) where
  one := { app X := ↾fun _ => (0 : R.obj X)
           naturality X Y f := by ext; exact (map_zero (R.map f).hom).symm }
  mul := { app X := ↾fun p => (p.1 + p.2 : R.obj X)
           naturality X Y f := by ext; exact (map_add (R.map f).hom _ _).symm }
  inv := { app X := ↾fun a => (-a : R.obj X)
           naturality X Y f := by ext; exact (map_neg (R.map f).hom _).symm }
  one_mul := by ext X x; exact zero_add _
  mul_one := by ext X x; exact add_zero _
  mul_assoc := by ext X x; exact add_assoc _ _ _
  left_inv := by ext X x; exact neg_add_cancel _
  right_inv := by ext X x; exact add_neg_cancel _

/-- Presheaves of abelian groups as commutative group objects in presheaves of sets. -/
noncomputable def presheafCommGrp : (C ⥤ AddCommGrpCat.{w}) ⥤ CommGrp (C ⥤ Type w) where
  obj R := by
    letI := presheafGrpObj R
    exact { X := R ⋙ forget AddCommGrpCat
            comm := { mul_comm := by ext X x; exact add_comm _ _ } }
  map {R S} f := by
    letI := presheafGrpObj R
    letI := presheafGrpObj S
    exact InducedCategory.homMk (Grp.homMk''
      (Functor.whiskerRight f (forget AddCommGrpCat.{w}))
      (by ext X x; exact map_zero (f.app X).hom)
      (by ext X x; exact map_add (f.app X).hom _ _))

/-- The value at an object of a group object in a functor category is a group object. -/
noncomputable abbrev evaluationGrpObj (R : C ⥤ Type w) [GrpObj R] (X : C) :
    GrpObj (R.obj X) where
  one := (MonObj.one (X := R)).app X
  mul := (MonObj.mul (X := R)).app X
  inv := (GrpObj.inv (X := R)).app X
  one_mul := congr_app (MonObj.one_mul R) X
  mul_one := congr_app (MonObj.mul_one R) X
  mul_assoc := congr_app (MonObj.mul_assoc R) X
  left_inv := congr_app (GrpObj.left_inv R) X
  right_inv := congr_app (GrpObj.right_inv R) X

/-- The presheaf of abelian groups given by a commutative group object in presheaves of sets. -/
noncomputable def abelianPresheaf (R : CommGrp (C ⥤ Type w)) : C ⥤ AddCommGrpCat.{w} where
  obj X :=
    letI := evaluationGrpObj R.X X
    letI : IsCommMonObj (R.X.obj X) := ⟨congr_app (IsCommMonObj.mul_comm R.X) X⟩
    AddCommGrpCat.of (Additive (R.X.obj X))
  map {X Y} f := by
    letI := evaluationGrpObj R.X X
    letI := evaluationGrpObj R.X Y
    letI : IsCommMonObj (R.X.obj X) := ⟨congr_app (IsCommMonObj.mul_comm R.X) X⟩
    letI : IsCommMonObj (R.X.obj Y) := ⟨congr_app (IsCommMonObj.mul_comm R.X) Y⟩
    exact AddCommGrpCat.ofHom {
      toFun := R.X.map f
      map_zero' := (ConcreteCategory.congr_hom (CC := fun X : Type w => X)
        ((MonObj.one (X := R.X)).naturality f) PUnit.unit).symm
      map_add' a b := (ConcreteCategory.congr_hom (CC := fun X : Type w => X)
        ((MonObj.mul (X := R.X)).naturality f) (a,b)).symm }
  map_id X := by
    apply (forget AddCommGrpCat.{w}).map_injective
    exact R.X.map_id X
  map_comp f g := by
    apply (forget AddCommGrpCat.{w}).map_injective
    exact R.X.map_comp f g

/-- Commutative group objects in presheaves of sets as presheaves of abelian groups. -/
noncomputable def abelianPresheaves : CommGrp (C ⥤ Type w) ⥤ (C ⥤ AddCommGrpCat.{w}) where
  obj := abelianPresheaf
  map {R S} f := {
    app X := by
      letI := evaluationGrpObj R.X X
      letI := evaluationGrpObj S.X X
      letI : IsCommMonObj (R.X.obj X) := ⟨congr_app (IsCommMonObj.mul_comm R.X) X⟩
      letI : IsCommMonObj (S.X.obj X) := ⟨congr_app (IsCommMonObj.mul_comm S.X) X⟩
      exact AddCommGrpCat.ofHom {
        toFun := f.hom.hom.hom.app X
        map_zero' := ConcreteCategory.congr_hom (CC := fun X : Type w => X)
          (congr_app (IsMonHom.one_hom f.hom.hom.hom) X) PUnit.unit
        map_add' a b := ConcreteCategory.congr_hom (CC := fun X : Type w => X)
          (congr_app (IsMonHom.mul_hom f.hom.hom.hom) X) (a,b) }
    naturality X Y a := by
      ext x
      exact ConcreteCategory.congr_hom (f.hom.hom.hom.naturality a) x }
  map_id R := by ext X x; rfl
  map_comp f g := by ext X x; rfl

section Pullback
variable [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  {F : C ⥤ D} [F.Braided] (hF : F.FullyFaithful)

/-- An object whose image under a fully faithful cartesian functor is a commutative group object is
one. -/
noncomputable abbrev pullCommGrp (X : C) [GrpObj (F.obj X)] [IsCommMonObj (F.obj X)] :
    CommGrp C := by
  letI := hF.grpObj X
  exact { X := X
          comm := { mul_comm := hF.map_injective (by
            simp [Functor.map_comp, IsCommMonObj.mul_comm] ) } }

/-- A morphism is a homomorphism of the group objects of `pullCommGrp` if its image is a
homomorphism. -/
lemma isMonHom_pullGrpObj {X Y : C} [GrpObj (F.obj X)] [GrpObj (F.obj Y)]
    (f : X ⟶ Y) [IsMonHom (F.map f)] :
    letI := hF.grpObj X
    letI := hF.grpObj Y
    IsMonHom f := by
  have ho := IsMonHom.one_hom (F.map f)
  have hm := IsMonHom.mul_hom (F.map f)
  let : GrpObj X := hF.grpObj X
  let : GrpObj Y := hF.grpObj Y
  exact {
    one_hom := hF.map_injective (by simp [Functor.map_comp, ho])
    mul_hom := hF.map_injective (by
      simp [Functor.map_comp, ← Functor.OplaxMonoidal.δ_natural_assoc, hm]) }

private lemma map_pullCommGrp_mul (X : C) [GrpObj (F.obj X)]
    [IsCommMonObj (F.obj X)] :
    MonObj.mul (X := (F.mapCommGrp.obj (pullCommGrp hF X)).X) =
      MonObj.mul (X := F.obj X) := by
  let : GrpObj X := hF.grpObj X
  change Functor.LaxMonoidal.μ F X X ≫ F.map
      (hF.preimage (Functor.OplaxMonoidal.δ F X X ≫ MonObj.mul (X := F.obj X))) =
    MonObj.mul (X := F.obj X)
  rw [hF.map_preimage]
  simp

end Pullback

variable (J : GrothendieckTopology C)

/-- The cartesian monoidal structure on sheaves of types given by finite products. -/
noncomputable local instance : CartesianMonoidalCategory (Sheaf J (Type w)) :=
  .ofHasFiniteProducts
/-- The braiding on sheaves of types induced by the cartesian monoidal structure. -/
noncomputable local instance : BraidedCategory (Sheaf J (Type w)) :=
  .ofCartesianMonoidalCategory
/-- The inclusion of sheaves of types into presheaves of types is braided monoidal. -/
noncomputable local instance : (sheafToPresheaf J (Type w)).Braided :=
  .ofChosenFiniteProducts _

/-- The commutative group object in sheaves of sets given by an abelian sheaf. -/
noncomputable abbrev internalSheafObj (R : Sheaf J AddCommGrpCat.{w}) :
    CommGrp (Sheaf J (Type w)) := by
  letI : GrpObj ((sheafToPresheaf J (Type w)).obj
      ((sheafCompose J (forget AddCommGrpCat.{w})).obj R)) := presheafGrpObj R.obj
  letI : IsCommMonObj ((sheafToPresheaf J (Type w)).obj
      ((sheafCompose J (forget AddCommGrpCat.{w})).obj R)) :=
    (presheafCommGrp.obj R.obj).comm
  exact pullCommGrp (fullyFaithfulSheafToPresheaf J (Type w))
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj R)

/-- Abelian sheaves as commutative group objects in sheaves of sets. -/
noncomputable def internalSheaf : Sheaf J AddCommGrpCat.{w} ⥤
    CommGrp (Sheaf J (Type w)) where
  obj := internalSheafObj J
  map {R S} f := by
    letI : GrpObj ((sheafToPresheaf J (Type w)).obj
        ((sheafCompose J (forget AddCommGrpCat.{w})).obj R)) := presheafGrpObj R.obj
    letI : GrpObj ((sheafToPresheaf J (Type w)).obj
        ((sheafCompose J (forget AddCommGrpCat.{w})).obj S)) := presheafGrpObj S.obj
    haveI : IsMonHom ((sheafToPresheaf J (Type w)).map
        ((sheafCompose J (forget AddCommGrpCat.{w})).map f)) :=
      (presheafCommGrp.map f.hom).hom.hom.isMonHom_hom
    haveI := isMonHom_pullGrpObj (fullyFaithfulSheafToPresheaf J (Type w))
      ((sheafCompose J (forget AddCommGrpCat.{w})).map f)
    exact InducedCategory.homMk (Grp.homMk
      ((sheafCompose J (forget AddCommGrpCat.{w})).map f))

/-- A presheaf of abelian groups is a sheaf if its underlying presheaf of sets is one. -/
lemma isSheaf_of_forget (P : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (h : Presheaf.IsSheaf J (P ⋙ forget AddCommGrpCat.{w})) : Presheaf.IsSheaf J P := by
  rw [Presheaf.isSheaf_iff_isLimit] at h ⊢
  intro X S hS
  obtain ⟨t⟩ := h S hS
  let D := S.arrows.diagram.op ⋙ P
  have : HasLimit (D ⋙ forget AddCommGrpCat.{w}) := ⟨_, t⟩
  have : Small.{w} (D ⋙ forget AddCommGrpCat.{w}).sections :=
    (Types.hasLimit_iff_small_sections _).mp inferInstance
  have : PreservesLimit D (forget AddCommGrpCat.{w}) :=
    preservesLimit_of_preserves_limit_cone (AddCommGrpCat.limitConeIsLimit D)
      (Types.Small.limitConeIsLimit _)
  have : ReflectsLimit D (forget AddCommGrpCat.{w}) :=
    reflectsLimit_of_reflectsIsomorphisms D (forget AddCommGrpCat.{w})
  exact ⟨isLimitOfReflects (forget AddCommGrpCat.{w}) t⟩

/-- Commutative group objects in sheaves of sets as abelian sheaves. -/
noncomputable def externalSheaf : CommGrp (Sheaf J (Type w)) ⥤
    Sheaf J AddCommGrpCat.{w} where
  obj R := ⟨abelianPresheaf ((sheafToPresheaf J (Type w)).mapCommGrp.obj R),
    isSheaf_of_forget J _ (by
      change Presheaf.IsSheaf J R.X.obj
      exact R.X.property)⟩
  map f := ⟨abelianPresheaves.map ((sheafToPresheaf J (Type w)).mapCommGrp.map f)⟩

/-- The sum of two sections of the abelian sheaf of the group object of `R` is their sum in `R`. -/
private lemma toMul_add_externalSheaf_internalSheaf (R : Sheaf J AddCommGrpCat.{w}) (U : Cᵒᵖ)
    (x y : ((externalSheaf J).obj ((internalSheaf J).obj R)).obj.obj U) :
    (Additive.toMul (x + y) : R.obj.obj U) =
      (Additive.toMul x : R.obj.obj U) + (Additive.toMul y : R.obj.obj U) := by
  let := evaluationGrpObj
    ((sheafToPresheaf J (Type w)).mapCommGrp.obj
      ((internalSheaf J).obj R)).X U
  let : IsCommMonObj
      (((sheafToPresheaf J (Type w)).mapCommGrp.obj
        ((internalSheaf J).obj R)).X.obj U) :=
    ⟨congr_app (IsCommMonObj.mul_comm
      ((sheafToPresheaf J (Type w)).mapCommGrp.obj
        ((internalSheaf J).obj R)).X) U⟩
  let : CommGroup
      (((sheafToPresheaf J (Type w)).mapCommGrp.obj
        ((internalSheaf J).obj R)).X.obj U) :=
    CommGrpTypeEquivalenceCommGrp.commGrpCommGroup _
  change Additive (((sheafToPresheaf J (Type w)).mapCommGrp.obj
    ((internalSheaf J).obj R)).X.obj U) at x y
  change Additive.toMul (x + y) =
    @Add.add (R.obj.obj U) (inferInstance : Add (R.obj.obj U))
      (Additive.toMul x) (Additive.toMul y)
  rw [toMul_add]
  let : GrpObj ((sheafToPresheaf J (Type w)).obj
      ((sheafCompose J (forget AddCommGrpCat.{w})).obj R)) :=
    AbelianSheaf.presheafGrpObj R.obj
  let : IsCommMonObj ((sheafToPresheaf J (Type w)).obj
      ((sheafCompose J (forget AddCommGrpCat.{w})).obj R)) :=
    (AbelianSheaf.presheafCommGrp.obj R.obj).comm
  exact congrArg
    (fun m => (ConcreteCategory.hom (m.app U))
      (Additive.toMul x, Additive.toMul y))
    (map_pullCommGrp_mul (fullyFaithfulSheafToPresheaf J (Type w))
      ((sheafCompose J (forget AddCommGrpCat.{w})).obj R))

/-- The composite of `internalSheaf` and `externalSheaf` is isomorphic to the identity. -/
public noncomputable def internalExternalIso
    (J : GrothendieckTopology C) :
    internalSheaf J ⋙ externalSheaf J ≅ 𝟭 (Sheaf J AddCommGrpCat.{w}) := by
  refine NatIso.ofComponents (fun R => ?_) ?_
  · exact ObjectProperty.isoMk _ <| NatIso.ofComponents (fun U =>
      AddEquiv.toAddCommGrpIso {
        toFun := Additive.toMul
        invFun := Additive.ofMul
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' := by exact toMul_add_externalSheaf_internalSheaf J R U }) (by
          intro U V f
          ext x
          rfl)
  · intro X Y g
    apply (sheafToPresheaf J AddCommGrpCat.{w}).map_injective
    ext U x
    rfl

/-- The composite of `externalSheaf` and `internalSheaf` is isomorphic to the identity. -/
public noncomputable def externalInternalIso
    (J : GrothendieckTopology C) :
    externalSheaf J ⋙ internalSheaf J ≅ 𝟭 (CommGrp (Sheaf J (Type w))) := by
  refine NatIso.ofComponents (fun R => CommGrp.mkIso (Iso.refl _) ?_ ?_) ?_
  · let U := sheafToPresheaf J (Type w)
    let : U.Braided := .ofChosenFiniteProducts _
    change (fullyFaithfulSheafToPresheaf J (Type w)).preimage
      (Functor.OplaxMonoidal.η U ≫
        (Functor.LaxMonoidal.ε U ≫ U.map (MonObj.one (X := R.X)))) ≫ 𝟙 _ = _
    apply U.map_injective
    exact ((Category.comp_id ..)).trans (Functor.Monoidal.η_ε_assoc ..)
  · let U := sheafToPresheaf J (Type w)
    let : U.Braided := .ofChosenFiniteProducts _
    change (fullyFaithfulSheafToPresheaf J (Type w)).preimage
      (Functor.OplaxMonoidal.δ U R.X R.X ≫
        (Functor.LaxMonoidal.μ U R.X R.X ≫ U.map (MonObj.mul (X := R.X)))) ≫ 𝟙 _ = _
    apply U.map_injective
    simp only [Category.comp_id, Functor.Monoidal.δ_μ_assoc, Iso.refl_hom]
    change U.map (ObjectProperty.homMk (U.map (MonObj.mul (X := R.X)))) =
      U.map ((𝟙 R.X ⊗ₘ 𝟙 R.X) ≫ MonObj.mul (X := R.X))
    exact congrArg U.map ((congrArg (· ≫ MonObj.mul (X := R.X))
      (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _)).symm
  · intro X Y g
    apply CommGrp.hom_ext
    rfl

/-- The category of abelian sheaves on a site is equivalent to that of commutative group objects in
sheaves of sets. -/
@[sga "3 IV 4.3.18"]
public noncomputable def equivalence
    (J : GrothendieckTopology C) :
    Sheaf J AddCommGrpCat.{w} ≌ CommGrp (Sheaf J (Type w)) where
  functor := internalSheaf J
  inverse := externalSheaf J
  unitIso := (internalExternalIso J).symm
  counitIso := externalInternalIso J
  functor_unitIso_comp X := by
    apply (CommGrp.forget (Sheaf J (Type w))).map_injective
    ext U x
    rfl

end AbelianSheaf

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

/-- The cartesian monoidal structure on sheaves of types given by finite products. -/
noncomputable local instance : CartesianMonoidalCategory (Sheaf J (Type w)) :=
  .ofHasFiniteProducts
/-- The braiding on sheaves of types induced by the cartesian monoidal structure. -/
noncomputable local instance : BraidedCategory (Sheaf J (Type w)) :=
  .ofCartesianMonoidalCategory

/-- The inverse image functor of a morphism of topoi preserves finite limits. -/
noncomputable local instance : PreservesFiniteLimits f.inverseImage :=
  f.preservesFiniteLimits
/-- The inverse image functor of a morphism of topoi is braided monoidal for the cartesian monoidal
structures. -/
noncomputable local instance : f.inverseImage.Braided := .ofChosenFiniteProducts _

/-- The inverse image of abelian sheaves along a morphism of topoi: the inverse image of sheaves of
sets, applied to the group operations. -/
noncomputable def abelianInverseImage :
    Sheaf K AddCommGrpCat.{w'} ⥤ Sheaf J AddCommGrpCat.{w} :=
  AbelianSheaf.internalSheaf K ⋙ f.inverseImage.mapCommGrp ⋙
    AbelianSheaf.externalSheaf J

/-- The underlying sheaf of sets of the inverse image of an abelian sheaf is the inverse image of
its underlying sheaf of sets. -/
noncomputable def abelianInverseImageForgetIso :
    abelianInverseImage f ⋙ sheafCompose J (forget AddCommGrpCat.{w}) ≅
      sheafCompose K (forget AddCommGrpCat.{w'}) ⋙ f.inverseImage := Iso.refl _

/-- Forgetting to sheaves of types preserves finite limits of abelian sheaves. -/
private theorem preservesFiniteLimits_sheafCompose_forget {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) :
    PreservesFiniteLimits (sheafCompose J (forget AddCommGrpCat.{w})) := by
  have : PreservesFiniteLimits
      ((sheafCompose J (forget AddCommGrpCat.{w})) ⋙ sheafToPresheaf J (Type w)) := by
    change PreservesFiniteLimits
      (sheafToPresheaf J AddCommGrpCat.{w} ⋙
        (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{w}))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves
    (sheafCompose J (forget AddCommGrpCat.{w})) (sheafToPresheaf J (Type w))

private theorem abelianInverseImage_preservesFiniteLimitsProof
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) :
    PreservesFiniteLimits (abelianInverseImage f) := by
  let G := sheafCompose J (forget AddCommGrpCat.{w})
  let : PreservesFiniteLimits f.inverseImage := f.preservesFiniteLimits
  have : PreservesFiniteLimits (sheafCompose K (forget AddCommGrpCat.{w'})) :=
    preservesFiniteLimits_sheafCompose_forget K
  have : PreservesFiniteLimits (sheafCompose J (forget AddCommGrpCat.{w})) :=
    preservesFiniteLimits_sheafCompose_forget J
  have : PreservesFiniteLimits (abelianInverseImage f ⋙ G) := by
    have : PreservesFiniteLimits
        (sheafCompose K (forget AddCommGrpCat.{w'}) ⋙ f.inverseImage) := inferInstance
    exact preservesFiniteLimits_of_natIso (abelianInverseImageForgetIso f).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (abelianInverseImage f) G

@[sga "4 IV 13.6" "special case"]
private theorem abelianInverseImage_preservesFiniteColimitsProof
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) :
    PreservesFiniteColimits (abelianInverseImage f) := by
  let eK := AbelianSheaf.equivalence K
  let eJ := AbelianSheaf.equivalence J
  let : PreservesLimitsOfSize.{0, 0} f.pushforward := f.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteLimits f.pushforward := inferInstance
  let : f.pushforward.Braided := .ofChosenFiniteProducts _
  let adj := eK.toAdjunction.comp
    ((f.adj.mapCommGrp).comp eJ.symm.toAdjunction)
  let : PreservesColimitsOfSize.{0, 0} (abelianInverseImage f) :=
    adj.leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- The inverse image of abelian sheaves along a morphism of topoi is exact. -/
@[stacks 04JC "inverse_image_exact"]
theorem abelianInverseImage_exact :
    exactFunctor (Sheaf K AddCommGrpCat.{w'}) (Sheaf J AddCommGrpCat.{w})
      (abelianInverseImage f) := by
  rw [exactFunctor_iff]
  exact ⟨abelianInverseImage_preservesFiniteLimitsProof f,
    abelianInverseImage_preservesFiniteColimitsProof f⟩

/-- The inverse image of abelian sheaves preserves finite limits. -/
instance abelianInverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (abelianInverseImage f) :=
  (abelianInverseImage_exact f).1

/-- The inverse image of abelian sheaves preserves finite colimits. -/
instance abelianInverseImage_preservesFiniteColimits :
    PreservesFiniteColimits (abelianInverseImage f) :=
  (abelianInverseImage_exact f).2

end CategoryTheory.Sites
