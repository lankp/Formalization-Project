/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackModulesOfIsoStructureMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction

/-!
# The pullback along a morphism of ringed topoi with invertible structure map

Let `f` be a morphism of ringed topoi such that `f⁻¹O_D ⟶ O_C` is an isomorphism.

## Main results

* `AlgebraicGeometry.RingedToposHom.pullbackModules_isRightAdjoint`: the pullback of sheaves of
  modules has a left adjoint if the inverse image has one.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget CommRingCat.{w})]
  [Y.J.HasSheafCompose (forget CommRingCat.{w'})]

/-- The morphism of sheaves of rings underlying the form `f⁻¹O_D ⟶ O_C` of the structure map is the
one formed with the adjunction for sheaves of rings. -/
theorem forgetCommRingSheaf_map_fSharpInverseImage (f : RingedToposHom X Y) :
    (DCAG.forgetCommRingSheaf X.J).map f.fSharpInverseImage = f.fSharpInverseImageRing := by
  refine (sheafCompose X.J (forget RingCat.{w})).map_injective
    (((f.toToposHom.adj.homEquiv _ _).eq_symm_apply.2 (Eq.symm ?_)).trans
      ((f.toToposHom.adj.homEquiv _ _).eq_symm_apply.2
        f.fSharpInverseImageRing_adjunct.symm).symm)
  refine Eq.trans ?_ (forget_map_commRingImageAdjunction_homEquiv f.toToposHom Y.O X.O
    f.fSharpInverseImage)
  exact congrArg (sheafCompose Y.J (forget CommRingCat.{w'})).map
    (((commRingImageAdjunction f.toToposHom).homEquiv Y.O X.O).apply_symm_apply f.fSharp).symm

/-- If the structure map is an isomorphism of sheaves of commutative rings, then it is an
isomorphism of sheaves of rings. -/
instance isIso_fSharpInverseImageRing_of_hasSheafCompose_forgetCommRingCat
    (f : RingedToposHom X Y) [IsIso f.fSharpInverseImage] :
    IsIso f.fSharpInverseImageRing :=
  f.forgetCommRingSheaf_map_fSharpInverseImage ▸
    ((DCAG.forgetCommRingSheaf X.J).mapIso (asIso f.fSharpInverseImage)).isIso_hom

end AlgebraicGeometry.RingedToposHom

namespace DCAG.Sheaves.RingedToposModules.RingedToposHom

universe v u w v' u' w'

variable {X : AlgebraicGeometry.RingedTopos.{v, u, w}}
  {Y : AlgebraicGeometry.RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y) [IsIso f.fSharpInverseImage]

/-- Extension of scalars along an invertible structure map is restriction of scalars along its
inverse. -/
def extendScalarsFSharpIsoRestrictScalarsOfIsIso : extendScalarsFSharp f ≅
    SheafOfModules.restrictScalars (asIso f.fSharpInverseImage).inv := by
  have adj : SheafOfModules.restrictScalars (asIso f.fSharpInverseImage).inv ⊣
      SheafOfModules.restrictScalars (commRingSheafMap X.J (fSharpCommRing f)
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property) := by
    rw [commRingSheafMap_fSharpCommRing]
    exact (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso
      (asIso f.fSharpInverseImage)).toAdjunction
  exact (extendRestrictScalarsAdjunction X.J (fSharpCommRing f)
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property).leftAdjointUniq adj

/-- Extension of scalars along an invertible structure map has a left adjoint, being restriction of
scalars along the inverse, which is an equivalence. -/
instance extendScalarsFSharp_isRightAdjoint : (extendScalarsFSharp f).IsRightAdjoint :=
  have : (SheafOfModules.restrictScalars (asIso f.fSharpInverseImage).inv).IsRightAdjoint :=
    (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso
      (asIso f.fSharpInverseImage)).symm.isRightAdjoint_inverse
  Functor.isRightAdjoint_of_iso
    (F := SheafOfModules.restrictScalars (asIso f.fSharpInverseImage).inv)
    f.extendScalarsFSharpIsoRestrictScalarsOfIsIso.symm

end DCAG.Sheaves.RingedToposModules.RingedToposHom

/-! ## A left adjoint of the inverse image -/

namespace DCAG.Sheaves.ToposPullback

universe ww vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww})]
  (G : C ⥤ D) [G.IsContinuous J K] (O : Sheaf K RingCat.{ww})
  [UnivLE.{vv, ww}] [UnivLE.{vv', ww}] [UnivLE.{uu, ww}]
  [HasWeakSheafify K AddCommGrpCat.{ww}] [K.WEqualsLocallyBijective AddCommGrpCat.{ww}]

/-- Restriction of scalars along the comparison of the inverse image of a sheaf of rings with its
restriction has a left adjoint, that comparison being an isomorphism. -/
instance restrictScalars_restrictionRingIso_isRightAdjoint :
    (SheafOfModules.restrictScalars.{ww} (restrictionRingIso J K G O).hom).IsRightAdjoint :=
  (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso
    (restrictionRingIso J K G O)).isRightAdjoint_inverse

/-- The inverse image of sheaves of modules along the restriction functor induced by a continuous
functor of sites has a left adjoint. -/
instance pullbackModuleFunctor_restriction_isRightAdjoint :
    (pullbackModuleFunctor J (G.sheafPushforwardContinuous (Type ww) J K) O).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (restrictionModuleIso J K G O).symm

end DCAG.Sheaves.ToposPullback

/-! ## Pullbacks along morphisms with invertible structure map -/

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget CommRingCat.{w})]
  [Y.J.HasSheafCompose (forget CommRingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y) [IsIso f.fSharpInverseImage]

/-- The structure map of `RingedToposHom.toModulesHom` is an isomorphism. -/
instance isIso_toModulesHom_fSharpInverseImage :
    IsIso f.toModulesHom.fSharpInverseImage :=
  inferInstanceAs (IsIso f.fSharpInverseImageRing)

/-- The pullback of sheaves of modules along a morphism of ringed topoi with invertible structure
map has a left adjoint if the inverse image has one. -/
instance pullbackModules_isRightAdjoint
    [(DCAG.Sheaves.RingedToposModules.inverseImageModules f.toToposHom
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).IsRightAdjoint] :
    (f.toModulesHom.pullbackModules).IsRightAdjoint :=
  have a₁ := Adjunction.ofIsRightAdjoint
    (DCAG.Sheaves.RingedToposModules.extendScalarsFSharp f.toModulesHom)
  have a₂ := Adjunction.ofIsRightAdjoint
    (DCAG.Sheaves.RingedToposModules.inverseImageModules f.toToposHom
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
  (a₁.comp a₂).isRightAdjoint

end AlgebraicGeometry.RingedToposHom

end
