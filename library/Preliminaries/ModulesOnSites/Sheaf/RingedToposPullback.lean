/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic

/-!
# The adjunction of pullback and pushforward for morphisms of ringed topoi

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi, an
`AlgebraicGeometry.RingedToposHom`.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.toModulesHom`: the morphism with both forms of the structure
  map.
* `AlgebraicGeometry.RingedToposHom.pullbackAdjPushforwardModules`: the adjunction between pullback
  and pushforward of sheaves of modules.

## Main results

* `AlgebraicGeometry.RingedToposHom.pushforwardModules_preservesLimitsOfSize`: the pushforward
  preserves limits.
* `AlgebraicGeometry.RingedToposHom.pullbackModules_preservesColimitsOfSize`: the pullback preserves
  colimits.

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03DC](https://stacks.math.columbia.edu/tag/03DC)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.ToposPushforward

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))

/-- On sheaves of sets, the bijection of the adjunction for sheaves of rings is that of the
adjunction for sheaves of sets. -/
lemma ringSheafMap_ringImageAdjunction_homEquiv (O : Sheaf K RingCat.{ww'})
    (O' : Sheaf J RingCat.{ww}) (φ : inverseImageRingSheaf f O ⟶ O') :
    (sheafCompose K (forget RingCat.{ww'})).map ((ringImageAdjunction f).homEquiv O O' φ) =
      f.adj.homEquiv (Sheaf.ringSheaf O) (Sheaf.ringSheaf O')
        ((sheafCompose J (forget RingCat.{ww})).map φ) :=
  Sheaf.hom_ext_sections fun _ _ ↦ rfl

end DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- The form `f⁻¹O_D ⟶ O_C` of the structure map, as a morphism of sheaves of rings. -/
@[sga "6 0 4.4"]
def fSharpInverseImageRing (f : RingedToposHom X Y) :
    inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      DCAG.SheafOfModules.Tensor.ringSheaf X.O :=
  ((ringImageAdjunction f.toToposHom).homEquiv (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).symm f.structureRingMap

/-- On underlying sheaves of sets, the direct-image form `f♯ : O_D ⟶ f_*O_C` of the structure map is
the adjunct, under `f⁻¹ ⊣ f_*` for sheaves of sets, of the inverse-image form `f⁻¹O_D ⟶ O_C`. -/
lemma fSharpInverseImageRing_adjunct (f : RingedToposHom X Y) :
    (sheafCompose Y.J (forget RingCat.{w'})).map f.structureRingMap =
      f.toToposHom.adj.homEquiv (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImageRing) :=
  (congrArg (fun m ↦ (sheafCompose Y.J (forget RingCat.{w'})).map m)
    (((ringImageAdjunction f.toToposHom).homEquiv (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).apply_symm_apply f.structureRingMap).symm).trans
    (ringSheafMap_ringImageAdjunction_homEquiv f.toToposHom _ _ f.fSharpInverseImageRing)

/-- The morphism of ringed topoi with both forms of the structure map of a morphism of ringed topoi.
-/
def toModulesHom (f : RingedToposHom X Y) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom X Y where
  toToposHom := f.toToposHom
  fSharp := f.structureRingMap
  fSharpInverseImage := f.fSharpInverseImageRing
  fSharp_adjunct := f.fSharpInverseImageRing_adjunct

/-- The morphism of topoi of `f.toModulesHom` is that of `f`. -/
@[simp]
lemma toModulesHom_toToposHom (f : RingedToposHom X Y) :
    f.toModulesHom.toToposHom = f.toToposHom := rfl

/-- The structure map of `f.toModulesHom` is that of `f`. -/
@[simp]
lemma toModulesHom_fSharp (f : RingedToposHom X Y) :
    f.toModulesHom.fSharp = f.structureRingMap := rfl

/-- The second form of the structure map of `f.toModulesHom` is that of `f`. -/
@[simp]
lemma toModulesHom_fSharpInverseImage (f : RingedToposHom X Y) :
    f.toModulesHom.fSharpInverseImage = f.fSharpInverseImageRing := rfl

section Modules

variable [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

/-- A section of the direct image along `toModulesHom` as a section of `pushforwardModules`. -/
def toModulesSections (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (Z : Y.Cᵒᵖ)
    (x : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((DCAG.Sheaves.RingedToposModules.pushforwardModules f.toModulesHom).obj F))) :
    (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj F)) := x

/-- The inverse reading of `AlgebraicGeometry.RingedToposHom.toModulesSections`. -/
def ofModulesSections (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (Z : Y.Cᵒᵖ)
    (x : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj F))) :
    (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((DCAG.Sheaves.RingedToposModules.pushforwardModules f.toModulesHom).obj F)) := x

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- The addition of the pushforward is that of the direct image. -/
lemma pushforwardModules_add (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (Z : Y.Cᵒᵖ)
    (x y : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj F))) :
    x + y =
      Sheaf.moduleAddObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) F
        (f.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Y.J Z) x y :=
  (Sheaf.sectionsFunctor_map_moduleAddHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj F) Z x y).symm.trans
    (moduleAddHom_pullback_apply Y.J f.toToposHom.pushforward
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) F Z x y)

/-- The two additions on the sections of a direct image of a sheaf of modules agree. -/
lemma toModulesSections_add (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (Z : Y.Cᵒᵖ)
    (x y : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((DCAG.Sheaves.RingedToposModules.pushforwardModules f.toModulesHom).obj F))) :
    f.toModulesSections F Z (x + y) =
      f.toModulesSections F Z x + f.toModulesSections F Z y :=
  rfl

/-- The two additions on the sections of a direct image of a sheaf of modules agree, read in
the other direction. -/
lemma ofModulesSections_add (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (Z : Y.Cᵒᵖ)
    (x y : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj F))) :
    f.ofModulesSections F Z (x + y) =
      f.ofModulesSections F Z x + f.ofModulesSections F Z y :=
  rfl

/-- The scalar multiplication of the pushforward is that of the direct image, composed with `O_D ⟶
f_*O_C`. -/
lemma pushforwardModules_smul (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (Z : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (x : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj F))) :
    r • x =
      Sheaf.moduleSMulObj (DCAG.SheafOfModules.Tensor.ringSheaf X.O) F
        (f.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Y.J Z)
        ((Sheaf.sectionsFunctor Y.J Z).map
          ((sheafCompose Y.J (forget RingCat.{w'})).map f.structureRingMap) r) x :=
  (Sheaf.sectionsFunctor_map_moduleSMulHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj F) Z r x).symm.trans
    ((moduleSMulObj_restrictScalars f.structureRingMap
          (pullbackModuleObj Y.J f.toToposHom.pushforward
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O) F)
          (Sheaf.sectionsFunctor Y.J Z) r x).trans
      (moduleSMulHom_pullback_apply Y.J f.toToposHom.pushforward
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O) F Z _ x))

/-- The two scalar actions on the sections of a direct image of a sheaf of modules agree. -/
lemma toModulesSections_smul (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (Z : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (x : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((DCAG.Sheaves.RingedToposModules.pushforwardModules f.toModulesHom).obj F))) :
    f.toModulesSections F Z (r • x) = r • f.toModulesSections F Z x :=
  (DCAG.Sheaves.RingedToposModules.pushforwardModules_smul f.toModulesHom F Z r x).trans
    (f.pushforwardModules_smul F Z r (f.toModulesSections F Z x)).symm

/-- The two scalar actions on the sections of a direct image of a sheaf of modules agree, read
in the other direction. -/
lemma ofModulesSections_smul (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (Z : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (x : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj F))) :
    f.ofModulesSections F Z (r • x) = r • f.ofModulesSections F Z x :=
  (f.toModulesSections_smul F Z r (f.ofModulesSections F Z x)).symm

/-- The direct image along `toModulesHom` is isomorphic to `pushforwardModules`. -/
def toModulesPushforwardIsoApp (f : RingedToposHom X Y)
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (DCAG.Sheaves.RingedToposModules.pushforwardModules f.toModulesHom).obj F ≅
      (pushforwardModules f).obj F where
  hom := ofSheafHom (𝟙 (f.toToposHom.pushforward.obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) F)))
    (f.toModulesSections_add F) (f.toModulesSections_smul F)
  inv := ofSheafHom (𝟙 (f.toToposHom.pushforward.obj
      (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) F)))
    (f.ofModulesSections_add F) (f.ofModulesSections_smul F)
  hom_inv_id := hom_ext_moduleSheafFunctor rfl
  inv_hom_id := hom_ext_moduleSheafFunctor rfl

/-- The identification of the direct image of sheaves of modules built from the four-field morphism
of ringed topoi with `AlgebraicGeometry.RingedToposHom.pushforwardModules`, naturally in the module.
-/
def toModulesPushforwardIso (f : RingedToposHom X Y) :
    DCAG.Sheaves.RingedToposModules.pushforwardModules f.toModulesHom ≅
      pushforwardModules f :=
  NatIso.ofComponents (f.toModulesPushforwardIsoApp) fun _ ↦
    hom_ext_moduleSheafFunctor (Sheaf.hom_ext_sections fun _ _ ↦ rfl)

variable [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The pullback of sheaves of modules along a morphism of ringed topoi is left adjoint to the
pushforward. -/
@[stacks 03D4 "more general",
  stacks 03D7 "for the two-field morphism of ringed topoi", sga "4 IV 13.4" "(a) 13.4.1"]
def pullbackAdjPushforwardModules (f : RingedToposHom X Y) :
    f.toModulesHom.pullbackModules ⊣ pushforwardModules f :=
  (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules
    f.toModulesHom).ofNatIsoRight f.toModulesPushforwardIso

/-- The pullback of sheaves of modules along a morphism of ringed topoi is additive, being a left
adjoint of the additive direct image. -/
theorem pullbackModules_additive (f : RingedToposHom X Y) :
    (f.toModulesHom.pullbackModules).Additive := by
  let : HasBinaryBiproducts
      (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf.{u', v', w'} Y.O)) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  let : HasBinaryBiproducts
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  have := (pullbackAdjPushforwardModules f).isLeftAdjoint
  have : PreservesBinaryBiproducts f.toModulesHom.pullbackModules :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [instance] pullbackModules_additive

/-! ### Exactness of the pushforward and of the pullback -/

universe t t'

/-- The pushforward of sheaves of modules along a morphism of ringed topoi preserves limits. -/
@[stacks 03DC "part (1): the direct image commutes with all limits"]
theorem pushforwardModules_preservesLimitsOfSize (f : RingedToposHom X Y) :
    PreservesLimitsOfSize.{t, t'} (pushforwardModules f) :=
  (pullbackAdjPushforwardModules f).rightAdjoint_preservesLimits

/-- The pushforward of sheaves of modules along a morphism of ringed topoi preserves finite limits.
-/
@[stacks 03DC "part (1): the direct image is left exact",
  sga "4 V 5.0" "left exactness of u_*",
  sga "4 IV 13.6" "u_* left exact"]
theorem pushforwardModules_preservesFiniteLimits (f : RingedToposHom X Y) :
    PreservesFiniteLimits (pushforwardModules f) :=
  have := pushforwardModules_preservesLimitsOfSize.{_, _, _, _, _, _, 0, 0} f
  inferInstance

/-- The pullback of sheaves of modules along a morphism of ringed topoi preserves colimits. -/
@[stacks 03DC "part (2): the pullback commutes with all colimits",
  sga "4 IV 13.6" "u* commutes w/ colimits", sga "4 IV 11.2.2" "j_X^* inductive limits"]
theorem pullbackModules_preservesColimitsOfSize (f : RingedToposHom X Y) :
    PreservesColimitsOfSize.{t, t'} (f.toModulesHom.pullbackModules) :=
  (pullbackAdjPushforwardModules f).leftAdjoint_preservesColimits

/-- The pullback of sheaves of modules along a morphism of ringed topoi preserves finite colimits.
-/
@[stacks 03DC "part (2): the pullback is right exact", sga "4 IV 13.6" "u* right exact"]
theorem pullbackModules_preservesFiniteColimits (f : RingedToposHom X Y) :
    PreservesFiniteColimits (f.toModulesHom.pullbackModules) :=
  have := pullbackModules_preservesColimitsOfSize.{_, _, _, _, _, _, 0, 0} f
  inferInstance

end Modules

end AlgebraicGeometry.RingedToposHom

end
