/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/AffineSpaceFibresSpreadOut.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesFibreProduct
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.SheavesOfModules.EvaluationZero
public import SchemeTheory.LimitsOfSchemes.StalkAffineNhdsLimit.Basic
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic

/-!
# The spectrum of a residue field as a limit of open neighbourhoods

Let `T` be a scheme in the big fppf site of `S` and `t` a point of `T` whose local ring is a field.
The spectrum of the residue field of `t` is the limit of the affine open neighbourhoods of `t`.

## Main definitions

* `AlgebraicGeometry.Space.affineNhdsSystem`: the affine open neighbourhoods of `t` in the site.
* `AlgebraicGeometry.Space.residueCone`: the cone of the spectrum of the residue field over them.
* `AlgebraicGeometry.Space.isLimitToSchemeResidueCone`: it is a limit cone in schemes if the local
  ring at `t` is a field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (T : BigFppfOver B S hS)
    (t : (BigFppfOver.toScheme B S hS).obj T)

/-- The morphism of schemes that underlies the inclusion of two opens of a scheme of the site is the
inclusion of open subschemes. -/
theorem toScheme_map_opensObjectHomOfLE
    {V V' : ((BigFppfOver.toScheme B S hS).obj T).Opens} (h : V ≤ V') :
    (BigFppfOver.toScheme B S hS).map (GradedAlgebraRestriction.opensObjectHomOfLE T h) =
      ((BigFppfOver.toScheme B S hS).obj T).homOfLE h :=
  rfl

/-- The affine open neighbourhoods of a point `t` of a scheme `T` of the site, as a system of
objects of the site. -/
def affineNhdsSystem : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t ⥤
    BigFppfOver B S hS where
  obj W := openSiteObject B S hS T W.obj.1
  map f := GradedAlgebraRestriction.opensObjectHomOfLE T (leOfHom ((affineOpenNhds _ t).ι.map f))
  map_id W := BigFppfOver.map_toScheme_injective B S hS (by
    simp only [CategoryTheory.Functor.map_id, toScheme_map_opensObjectHomOfLE, Scheme.homOfLE_rfl]
    rfl)
  map_comp f g := BigFppfOver.map_toScheme_injective B S hS (by
    simp only [Functor.map_comp, toScheme_map_opensObjectHomOfLE]
    exact (Scheme.homOfLE_homOfLE _ _ _).symm)

/-- The morphism `Spec κ(t) ⟶ W` to an affine open neighbourhood `W` of `t`. -/
def residueFieldToOpen (W : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t) :
    Spec (((BigFppfOver.toScheme B S hS).obj T).residueField t) ⟶
      Scheme.Opens.toScheme (X := (BigFppfOver.toScheme B S hS).obj T) W.obj.1 :=
  AlgebraicGeometry.IsOpenImmersion.lift
    (Scheme.Opens.ι (X := (BigFppfOver.toScheme B S hS).obj T) W.obj.1)
    (((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField t) (by
      rintro _ hz
      rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hz
      exact ⟨⟨t, W.obj.2⟩, hz.symm⟩)

/-- The morphism `Spec κ(t) ⟶ W` followed by the inclusion of `W` is `Spec κ(t) ⟶ T`. -/
theorem residueFieldToOpen_ι (W : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t) :
    residueFieldToOpen B S hS T t W ≫
        Scheme.Opens.ι (X := (BigFppfOver.toScheme B S hS).obj T) W.obj.1 =
      ((BigFppfOver.toScheme B S hS).obj T).fromSpecResidueField t :=
  AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _

/-- The morphism `Spec κ(t) ⟶ W` to an affine open neighbourhood `W` of `t`, in the site. -/
def residueToAffineNhds (W : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t) :
    (schemePointRepresentative B S hS T t).siteObject B S hS (yoneda.obj T) ⟶
      (affineNhdsSystem B S hS T t).obj W :=
  Over.homMk (ObjectProperty.homMk (residueFieldToOpen B S hS T t W)) (by
    apply ObjectProperty.hom_ext
    have h := congrArg (fun k ↦ (B.inclusion.map k)) (Over.w
      (schemePointRepresentative B S hS T t).siteHom)
    simp only [Functor.map_comp] at h
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ B.inclusion.map T.hom) (residueFieldToOpen_ι B S hS T t W)).trans ?_
    rw [← toScheme_map_siteHom_schemePointRepresentative]
    exact h)

/-- The morphisms from `Spec κ(t)` to the affine open neighbourhoods of `t` are compatible with the
inclusions. -/
theorem residueToAffineNhds_comp_map
    {W W' : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t} (e : W ⟶ W') :
    residueToAffineNhds B S hS T t W ≫ (affineNhdsSystem B S hS T t).map e =
      residueToAffineNhds B S hS T t W' := by
  refine BigFppfOver.map_toScheme_injective B S hS ?_
  refine ((BigFppfOver.toScheme B S hS).map_comp _ _).trans ?_
  refine (cancel_mono (Scheme.Opens.ι (X := (BigFppfOver.toScheme B S hS).obj T) W'.obj.1)).1 ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ (Scheme.homOfLE_ι _
    (leOfHom ((affineOpenNhds _ t).ι.map e)))).trans
    ((residueFieldToOpen_ι B S hS T t W).trans (residueFieldToOpen_ι B S hS T t W').symm))

/-- The cone of `Spec κ(t)` over the affine open neighbourhoods of `t`. -/
def residueCone : Cone (affineNhdsSystem B S hS T t) where
  pt := (schemePointRepresentative B S hS T t).siteObject B S hS (yoneda.obj T)
  π :=
    { app := residueToAffineNhds B S hS T t
      naturality := fun _ _ e ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
        exact (residueToAffineNhds_comp_map B S hS T t e).symm }

/-- If the local ring of a scheme at `x` is a field, the morphism `Spec κ(x) ⟶ Spec 𝒪_{X, x}` is an
isomorphism. -/
theorem _root_.AlgebraicGeometry.Scheme.isIso_SpecMap_residue_of_isField {X : Scheme.{u}} (x : X)
    (hx : IsField (X.presheaf.stalk x)) : IsIso (Spec.map (X.residue x)) := by
  have hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.1 hx
  have hbij : Function.Bijective (IsLocalRing.residue (X.presheaf.stalk x)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, IsLocalRing.residue_surjective⟩
    rwa [IsLocalRing.residue_eq_zero_iff, hmax] at ha
  have : IsIso (X.residue x) := (ConcreteCategory.isIso_iff_bijective _).2 hbij
  infer_instance

/-- If the local ring of `T` at `t` is a field, `Spec κ(t)` is the limit in schemes of the affine
open neighbourhoods of `t`. -/
def isLimitToSchemeResidueCone
    (ht : IsField (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk t)) :
    IsLimit ((BigFppfOver.toScheme B S hS).mapCone (residueCone B S hS T t)) := by
  have := Scheme.isIso_SpecMap_residue_of_isField t ht
  refine (isLimitSpecStalkCone ((BigFppfOver.toScheme B S hS).obj T) t).ofIsoLimit
    (Cone.ext (asIso (Spec.map (((BigFppfOver.toScheme B S hS).obj T).residue t))).symm
      fun W ↦ ?_)
  exact (Iso.eq_inv_comp (asIso (Spec.map (((BigFppfOver.toScheme B S hS).obj T).residue t)))).2
    ((cancel_mono (Scheme.Opens.ι
    (X := (BigFppfOver.toScheme B S hS).obj T) W.obj.1)).1 (((Category.assoc _ _ _).trans
      (congrArg (Spec.map (((BigFppfOver.toScheme B S hS).obj T).residue t) ≫ ·)
        (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _))).trans
      (residueFieldToOpen_ι B S hS T t W).symm))

end AlgebraicGeometry.Space

end
