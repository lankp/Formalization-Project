/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberPerMemberIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberQuasicoherence
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteDatumSheaf

/-!
# The restrictions of a module given by a descent datum

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`. Let `M` be a module on `X` whose restriction to the site is the sheaf of `D`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberRestrictionIso`: the isomorphism of the
  restriction of `M` to `Yᵢ` with `Fᵢ`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isQuasicoherentOnSite_of_memberDatumSheaf_iso`: the
  module `M` is quasi-coherent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

variable (D : DescentDatum B S hS Yi f)

section Variable

variable (N : SheafOfModules.{u} (memberRing B S hS Yi f hf))
  (hobj : ∀ (j : I) (V : (smallEtaleRingedSite B S hS (Yi j).1 (Yi j).2).C),
    N.val.obj (Opposite.op (memberPair B S hS Yi f hf j V)) = (D.F j).val.obj (Opposite.op V))
  (M : Modules.{u, u} B S hS X.1 X.2)
  (β : (memberRestriction B S hS Yi f hf).obj M ≅ N)
  (hmap : ∀ (j : I) (W V : (smallEtaleRingedSite B S hS (Yi j).1 (Yi j).2).C) (a : W ⟶ V)
      (y : ↥(N.val.obj (Opposite.op (memberPair B S hS Yi f hf j V)))),
    ModuleCat.Hom.hom (eqToHom (hobj j W))
        (N.val.map (memberDiagHom B S hS Yi f hf (i := j) (W := W) (V := V) a).op y) =
      (D.F j).val.map a.op (ModuleCat.Hom.hom (eqToHom (hobj j V)) y))

/-- The isomorphism of the sections of `M` over a chart of `Yᵢ` with those of `Fᵢ`, given by an
isomorphism `β` on the site. -/
def memberChartIso (i : I) (W : (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).Cᵒᵖ) :
    ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M).val.obj W ≅ (D.F i).val.obj W :=
  (PresheafOfModules.evaluation _
        (Opposite.op (memberPair B S hS Yi f hf i W.unop))).mapIso
      ((SheafOfModules.forget _).mapIso β) ≪≫
    eqToIso (hobj i W.unop)

/-- The value of `memberChartIso` on a section. -/
theorem memberChartIso_hom_apply (i : I)
    (W : (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).Cᵒᵖ)
    (x : ↥(((etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M).val.obj W)) :
    (memberChartIso B S hS Yi f hf D N hobj M β i W).hom x =
      ModuleCat.Hom.hom (eqToHom (hobj i W.unop))
        (β.hom.val.app (Opposite.op (memberPair B S hS Yi f hf i W.unop)) x) :=
  rfl

include hmap in
/-- The isomorphisms `memberChartIso` commute with restriction. -/
theorem memberChartIso_naturality (i : I)
    {Z Z' : (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).Cᵒᵖ} (g : Z ⟶ Z') :
    ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M).val.map g ≫
        (ModuleCat.restrictScalars (((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).O)).obj.map g).hom).map
          (memberChartIso B S hS Yi f hf D N hobj M β i Z').hom =
      (memberChartIso B S hS Yi f hf D N hobj M β i Z).hom ≫ (D.F i).val.map g :=
  PresheafOfModules.naturality_of_apply _ _ g _ _ fun m ↦
    (memberChartIso_hom_apply B S hS Yi f hf D N hobj M β i Z' _).trans
      ((congrArg _
          ((PresheafOfModules.naturality_apply β.hom.val
              (memberDiagHom B S hS Yi f hf
                (i := i) (W := Z'.unop) (V := Z.unop) g.unop).op m))).trans
        ((hmap i Z'.unop Z.unop g.unop _).trans
          (congrArg _ ((memberChartIso_hom_apply B S hS Yi f hf D N hobj M β i Z m).symm))))

/-- The isomorphism of presheaves of modules given by `memberChartIso`. -/
def memberRestrictionIsoVal (i : I) :
    ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M).val ≅ (D.F i).val :=
  PresheafOfModules.isoMk (memberChartIso B S hS Yi f hf D N hobj M β i)
    fun {_ _} g ↦ memberChartIso_naturality B S hS Yi f hf D N hobj M β hmap i g

/-- The isomorphism of the restriction of `M` to `Yᵢ` with `Fᵢ`. -/
def memberRestrictionIso (i : I) :
    (etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M ≅ D.F i :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (memberRestrictionIsoVal B S hS Yi f hf D N hobj M β hmap i)

/-- The value of `memberRestrictionIso` over a chart of `Yᵢ`. -/
theorem memberRestrictionIso_hom_val_app (i : I)
    (V : (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).C) :
    (memberRestrictionIso B S hS Yi f hf D N hobj M β hmap i).hom.val.app (Opposite.op V) =
      β.hom.val.app (Opposite.op (memberPair B S hS Yi f hf i V)) ≫ eqToHom (hobj i V) :=
  rfl

include β hmap in
/-- If the restriction of `M` to the site is isomorphic to a sheaf of modules with the sections and
restriction maps of the `Fᵢ`, then the étale restriction of `M` to each `Yᵢ` is quasi-coherent. -/
theorem isQuasicoherentOnSite_etaleModulePullback_of_iso_memberRestriction (i : I) :
    ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (memberRestrictionIso B S hS Yi f hf D N hobj M β hmap i).symm (D.quasicoherent i)

include β hmap in
/-- If the restriction of `M` to the site is isomorphic to a sheaf of modules with the sections and
restriction maps of the `Fᵢ`, then `M` is quasi-coherent. -/
theorem isQuasicoherentOnSite_of_iso_memberRestriction : M.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_forall_etaleModulePullback B S hS Yi f hf M fun i ↦
    isQuasicoherentOnSite_etaleModulePullback_of_iso_memberRestriction
      B S hS Yi f hf D N hobj M β hmap i

end Variable

/-- The sections of the sheaf of a descent datum over a chart of `Yⱼ` are those of `Fⱼ`. -/
theorem memberDatumSheaf_obj (j : I)
    (V : (smallEtaleRingedSite B S hS (Yi j).1 (Yi j).2).C) :
    (memberSheafOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSheaf_memberDatumAbFunctor B S hS Yi f hf D)).val.obj
        (Opposite.op (memberPair B S hS Yi f hf j V)) = (D.F j).val.obj (Opposite.op V) :=
  rfl

/-- The morphism given by `memberDatumSheaf_obj` is the identity. -/
theorem eqToHom_memberDatumSheaf_obj (j : I)
    (V : (smallEtaleRingedSite B S hS (Yi j).1 (Yi j).2).C) :
    eqToHom (memberDatumSheaf_obj B S hS Yi f hf D j V) = 𝟙 _ :=
  rfl

/-- `memberDatumAbFunctor_map_memberDiagHom` for charts as objects of the small étale ringed site.
-/
theorem memberDatumAbFunctor_map_memberDiagHom_site (j : I)
    (W V : (smallEtaleRingedSite B S hS (Yi j).1 (Yi j).2).C) (a : W ⟶ V)
    (m : ↥((memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).obj
      (Opposite.op (memberPair B S hS Yi f hf j V)))) :
    @Eq ↥((memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).obj
        (Opposite.op (memberPair B S hS Yi f hf j W)))
      ((memberFunctorOfLaws B S hS Yi f hf
          (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).map
        (memberDiagHom B S hS Yi f hf (i := j) (W := W) (V := V) a).op m)
      (ModuleCat.Hom.hom ((D.F j).val.map a.op) m) :=
  memberDatumAbFunctor_map_memberDiagHom B S hS Yi f hf D
    (i := j) (W := W) (V := V) a m

/-- The restriction map of the sheaf of a descent datum along a morphism of charts of `Yⱼ` is that
of `Fⱼ`. -/
theorem memberDatumSheaf_map (j : I)
    (W V : (smallEtaleRingedSite B S hS (Yi j).1 (Yi j).2).C) (a : W ⟶ V)
    (y : ↥((memberSheafOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSheaf_memberDatumAbFunctor B S hS Yi f hf D)).val.obj
      (Opposite.op (memberPair B S hS Yi f hf j V)))) :
    ModuleCat.Hom.hom (eqToHom (memberDatumSheaf_obj B S hS Yi f hf D j W))
        ((memberSheafOfLaws B S hS Yi f hf
            (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
            (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
            (isSheaf_memberDatumAbFunctor B S hS Yi f hf D)).val.map
          (memberDiagHom B S hS Yi f hf (i := j) (W := W) (V := V) a).op y) =
      (D.F j).val.map a.op
        (ModuleCat.Hom.hom
          (eqToHom (memberDatumSheaf_obj B S hS Yi f hf D j V)) y) :=
  memberDatumAbFunctor_map_memberDiagHom_site B S hS Yi f hf D j W V a y

variable (M : Modules.{u, u} B S hS X.1 X.2)
  (β : (memberRestriction B S hS Yi f hf).obj M ≅
    memberSheafOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSheaf_memberDatumAbFunctor B S hS Yi f hf D))

include β in
/-- The value of `memberRestrictionIso` for the sheaf of a descent datum. -/
theorem memberRestrictionIso_memberDatumSheaf_hom_val_app (i : I)
    (V : SmallEtale B S hS (Yi i).1) :
    (memberRestrictionIso B S hS Yi f hf D (memberSheafOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSheaf_memberDatumAbFunctor B S hS Yi f hf D))
          (memberDatumSheaf_obj B S hS Yi f hf D) M β
          (memberDatumSheaf_map B S hS Yi f hf D) i).hom.val.app (Opposite.op V) =
      β.hom.val.app (Opposite.op (memberPair B S hS Yi f hf i V)) :=
  (memberRestrictionIso_hom_val_app B S hS Yi f hf D
        (memberSheafOfLaws B S hS Yi f hf
            (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
            (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
            (isSheaf_memberDatumAbFunctor B S hS Yi f hf D))
        (memberDatumSheaf_obj B S hS Yi f hf D) M β
        (memberDatumSheaf_map B S hS Yi f hf D) i V).trans
    ((congrArg (fun t ↦ β.hom.val.app (Opposite.op (memberPair B S hS Yi f hf i V)) ≫ t)
          (eqToHom_memberDatumSheaf_obj B S hS Yi f hf D i V)).trans
      (Category.comp_id _))

include β in
/-- If the restriction of `M` to the site is isomorphic to the sheaf of a descent datum by `β`,
then the restrictions of `M` to the `Yᵢ` are isomorphic to the `Fᵢ`, with the values of `β`. -/
theorem exists_memberRestrictionIso :
    ∃ τ : ∀ i, (etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M ≅ D.F i,
      ∀ (i : I) (V : SmallEtale B S hS (Yi i).1),
        (τ i).hom.val.app (Opposite.op V) =
          β.hom.val.app (Opposite.op (memberPair B S hS Yi f hf i V)) :=
  ⟨fun i ↦ memberRestrictionIso B S hS Yi f hf D
      (memberSheafOfLaws B S hS Yi f hf
          (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
          (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
          (isSheaf_memberDatumAbFunctor B S hS Yi f hf D))
      (memberDatumSheaf_obj B S hS Yi f hf D) M β
      (memberDatumSheaf_map B S hS Yi f hf D) i,
    memberRestrictionIso_memberDatumSheaf_hom_val_app B S hS Yi f hf D M β⟩

include β in
/-- A module on `X` whose restriction to the site is isomorphic to the sheaf of a descent datum is
quasi-coherent. -/
theorem isQuasicoherentOnSite_of_memberDatumSheaf_iso : M.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_iso_memberRestriction B S hS Yi f hf D
    (memberSheafOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSemilinearFunctorial_memberDatumAb B S hS Yi f hf D)
        (isSheaf_memberDatumAbFunctor B S hS Yi f hf D))
    (memberDatumSheaf_obj B S hS Yi f hf D) M β
    (memberDatumSheaf_map B S hS Yi f hf D)

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
