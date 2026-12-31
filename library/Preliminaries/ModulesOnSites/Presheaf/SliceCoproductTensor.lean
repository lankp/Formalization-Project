/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SliceCoproductTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.ObjectwiseFlat
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits

/-!
# The extension by zero of a presheaf of modules commutes with tensor products

Let `O` be a presheaf of commutative rings on a category, `U` an object, `M` a presheaf of modules
on the slice over `U` and `F` a presheaf of `O`-modules.

## Main definitions

* `DCAG.Sites.OverModules.extensionTensorIso`: the isomorphism `j_{U!}M ⊗ F ≅ j_{U!}(M ⊗ F|_U)`,
  natural in `M`.

## References

* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe v u w a t t'

namespace AlgebraicGeometry.SheafOfModules.PresheafOfModules

open DCAG.SheafOfModules.TensorColimits (moduleTensorLeft moduleTensorAdjunction)

variable {R : Type w} [CommRing R]

/-- Tensoring modules on the right by `N` agrees with tensoring on the left by `N`, by the
symmetry of the tensor product of modules. -/
noncomputable def sectionTensorRightIsoLeft (N : ModuleCat.{a} R) :
    sectionTensorRight R N ≅ moduleTensorLeft N :=
  NatIso.ofComponents (fun M => (TensorProduct.comm R M N).toModuleIso)
    fun _ => ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl

/-- Tensoring modules on the right by a fixed module preserves every colimit. -/
instance preservesColimit_sectionTensorRight {J : Type t} [Category.{t'} J]
    (K : J ⥤ ModuleCat.{a} R) (N : ModuleCat.{a} R) :
    PreservesColimit K (sectionTensorRight R N) :=
  letI : PreservesColimitsOfSize.{t', t} (moduleTensorLeft N) :=
    (moduleTensorAdjunction N).leftAdjoint_preservesColimits
  preservesColimit_of_natIso K (sectionTensorRightIsoLeft N).symm

/-- The functor `- ⊗ N` on modules commutes with coproducts. -/
noncomputable def sectionTensorRightSigmaIso {ι : Type t} [UnivLE.{t, a}]
    (fam : ι → ModuleCat.{a} R) (N : ModuleCat.{a} R) :
    (sectionTensorRight R N).obj (∐ fam) ≅ ∐ fun i => (sectionTensorRight R N).obj (fam i) :=
  preservesColimitIso (sectionTensorRight R N) (Discrete.functor fam) ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _)

/-- The comparison of `sectionTensorRightSigmaIso` carries the image of a summand inclusion to
the corresponding summand inclusion. -/
@[reassoc]
lemma map_ι_comp_sectionTensorRightSigmaIso_hom {ι : Type t} [UnivLE.{t, a}]
    (fam : ι → ModuleCat.{a} R) (N : ModuleCat.{a} R) (i : ι) :
    (sectionTensorRight R N).map (Sigma.ι fam i) ≫ (sectionTensorRightSigmaIso fam N).hom =
      Sigma.ι (fun j => (sectionTensorRight R N).obj (fam j)) i := by
  simp [sectionTensorRightSigmaIso]

/-- The inverse form of `map_ι_comp_sectionTensorRightSigmaIso_hom`. -/
@[reassoc]
lemma ι_comp_sectionTensorRightSigmaIso_inv {ι : Type t} [UnivLE.{t, a}]
    (fam : ι → ModuleCat.{a} R) (N : ModuleCat.{a} R) (i : ι) :
    Sigma.ι (fun j => (sectionTensorRight R N).obj (fam j)) i ≫
        (sectionTensorRightSigmaIso fam N).inv =
      (sectionTensorRight R N).map (Sigma.ι fam i) :=
  (Iso.comp_inv_eq _).2 (map_ι_comp_sectionTensorRightSigmaIso_hom fam N i).symm

end AlgebraicGeometry.SheafOfModules.PresheafOfModules

namespace DCAG.Sites.OverModules

open AlgebraicGeometry.SheafOfModules.PresheafOfModules (sectionTensorRight
  sectionTensorRightSigmaIso map_ι_comp_sectionTensorRightSigmaIso_hom
  ι_comp_sectionTensorRightSigmaIso_inv tensorRight)

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C) [UnivLE.{v, a}]
  (F : PresheafOfModules.{a, v, u, w} (ringPresheaf O))

section Fixed

variable (M : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf (ringPresheaf O) U))

/-- The presheaf of modules `M ⊗ j_U^* F` on the slice over `U`, whose extension the tensor
product with `F` of the extension of `M` is compared to. -/
noncomputable abbrev extensionTensorPullback :
    PresheafOfModules.{a, v, max u v, w} (overRingPresheaf (ringPresheaf O) U) :=
  (tensorRight (O := (Over.forget U).op ⋙ O)
    ((restrictionFunctor (ringPresheaf O) U).obj F)).obj M

/-- The inclusion of the summand of `p : X ⟶ U` into the sections of `j_{U!}M ⊗ F` over `X`. -/
noncomputable def extensionTensorι (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
        (extensionSummands (ringPresheaf O) U M X p) ⟶
      (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
        (∐ extensionSummands (ringPresheaf O) U M X) :=
  (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).map
    (Sigma.ι (extensionSummands (ringPresheaf O) U M X) p)

/-- The restriction map of `j_{U!}M ⊗ F`. -/
noncomputable def extensionTensorRestriction {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
        (∐ extensionSummands (ringPresheaf O) U M X) ⟶
      (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).obj
        ((sectionTensorRight ((ringPresheaf O).obj Y) (F.obj Y)).obj
          (∐ extensionSummands (ringPresheaf O) U M Y)) :=
  ((tensorRight (O := O) F).obj ((extensionFunctor (ringPresheaf O) U).obj M)).map f

/-- The sections of `j_{U!}M ⊗ F` over `X` are the coproduct of the modules `M(p) ⊗ F(X)`. -/
noncomputable def extensionTensorFiberIso (X : Cᵒᵖ) :
    (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
        (∐ extensionSummands (ringPresheaf O) U M X) ≅
      ∐ extensionSummands (ringPresheaf O) U (extensionTensorPullback O U F M) X :=
  sectionTensorRightSigmaIso (extensionSummands (ringPresheaf O) U M X) (F.obj X)

/-- The comparison on sections over `X`, precomposed with the inclusion of the summand indexed
by `p`, is the inclusion of the corresponding summand of the target. -/
@[reassoc]
lemma extensionTensorι_comp_extensionTensorFiberIso_hom (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    extensionTensorι O U F M X p ≫ (extensionTensorFiberIso O U F M X).hom =
      Sigma.ι (extensionSummands (ringPresheaf O) U (extensionTensorPullback O U F M) X) p :=
  map_ι_comp_sectionTensorRightSigmaIso_hom
    (extensionSummands (ringPresheaf O) U M X) (F.obj X) p

/-- The inverse form of `extensionTensorι_comp_extensionTensorFiberIso_hom`. -/
@[reassoc]
lemma ι_comp_extensionTensorFiberIso_inv (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    Sigma.ι (extensionSummands (ringPresheaf O) U (extensionTensorPullback O U F M) X) p ≫
        (extensionTensorFiberIso O U F M X).inv =
      extensionTensorι O U F M X p :=
  ι_comp_sectionTensorRightSigmaIso_inv
    (extensionSummands (ringPresheaf O) U M X) (F.obj X) p

/-- A morphism out of the sections of `j_{U!}M ⊗ F` over `X` is determined by its restrictions to
the summands. -/
lemma extensionTensor_hom_ext {X : Cᵒᵖ} {Z : ModuleCat.{a, w} ((ringPresheaf O).obj X)}
    (g₁ g₂ : (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
      (∐ extensionSummands (ringPresheaf O) U M X) ⟶ Z)
    (h : ∀ p : X.unop ⟶ U,
      extensionTensorι O U F M X p ≫ g₁ = extensionTensorι O U F M X p ≫ g₂) :
    g₁ = g₂ := by
  rw [← cancel_epi (extensionTensorFiberIso O U F M X).inv]
  refine Sigma.hom_ext _ _ fun p => ?_
  rw [ι_comp_extensionTensorFiberIso_inv_assoc, ι_comp_extensionTensorFiberIso_inv_assoc]
  exact h p

/-- The comparison on sections over `X`, on a pure tensor of an element of one summand. -/
lemma extensionTensorFiberIso_hom_tmul (X : Cᵒᵖ) (p : X.unop ⟶ U)
    (x : extensionSummands (ringPresheaf O) U M X p) (y : F.obj X) :
    (extensionTensorFiberIso O U F M X).hom
        (Sigma.ι (extensionSummands (ringPresheaf O) U M X) p x
          ⊗ₜ[(ringPresheaf O).obj X] y) =
      Sigma.ι (extensionSummands (ringPresheaf O) U (extensionTensorPullback O U F M) X) p
        (x ⊗ₜ[(ringPresheaf O).obj X] y) := by
  have h := congrArg (fun k : ModuleCat.Hom _ _ => k.hom (x ⊗ₜ[(ringPresheaf O).obj X] y))
    (extensionTensorι_comp_extensionTensorFiberIso_hom O U F M X p)
  exact h

/-- The isomorphism `j_{U!}M ⊗ F ≅ j_{U!}(M ⊗ F|_U)`. -/
noncomputable def extensionTensorObjIso :
    (tensorRight (O := O) F).obj ((extensionFunctor (ringPresheaf O) U).obj M) ≅
      (extensionFunctor (ringPresheaf O) U).obj (extensionTensorPullback O U F M) :=
  PresheafOfModules.isoMk (extensionTensorFiberIso O U F M) (by
    intro X Y f
    change extensionTensorRestriction O U F M f ≫
        (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).map
          (extensionTensorFiberIso O U F M Y).hom =
      (extensionTensorFiberIso O U F M X).hom ≫
        extensionRestriction (ringPresheaf O) U (extensionTensorPullback O U F M) f
    refine extensionTensor_hom_ext O U F M _ _ fun p => ?_
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (extensionTensorFiberIso O U F M Y).hom
        (extensionRestriction (ringPresheaf O) U M f
            (Sigma.ι (extensionSummands (ringPresheaf O) U M X) p x)
          ⊗ₜ[(ringPresheaf O).obj Y] F.restrictₛₗ f y) =
      extensionRestriction (ringPresheaf O) U (extensionTensorPullback O U F M) f
        ((extensionTensorFiberIso O U F M X).hom
          (Sigma.ι (extensionSummands (ringPresheaf O) U M X) p x
            ⊗ₜ[(ringPresheaf O).obj X] y))
    refine (congrArg (fun z ↦ (extensionTensorFiberIso O U F M Y).hom
      (z ⊗ₜ[(ringPresheaf O).obj Y] F.restrictₛₗ f y))
        (extensionRestriction_ι_apply (ringPresheaf O) U M f p (f.unop ≫ p) rfl x)).trans
          ((extensionTensorFiberIso_hom_tmul ..).trans ?_)
    exact ((congrArg (extensionRestriction (ringPresheaf O) U (extensionTensorPullback O U F M) f)
      (extensionTensorFiberIso_hom_tmul ..)).trans
        (extensionRestriction_ι_apply (ringPresheaf O) U (extensionTensorPullback O U F M) f p
          (f.unop ≫ p) rfl (x ⊗ₜ[(ringPresheaf O).obj X] y))).symm)

end Fixed

section Variable

variable {M N : PresheafOfModules.{a, v, max u v, w} (overRingPresheaf (ringPresheaf O) U)}
  (α : M ⟶ N)

/-- The value of `j_{U!}α` on the sections over `X`. -/
noncomputable def extensionMapApp (X : Cᵒᵖ) :
    (∐ extensionSummands (ringPresheaf O) U M X) ⟶
      (∐ extensionSummands (ringPresheaf O) U N X) :=
  ((extensionFunctor (ringPresheaf O) U).map α).app X

/-- `extensionMapApp` on the summand indexed by `p` is the component of `α` there, followed by
the inclusion of that summand. -/
@[reassoc]
lemma ι_comp_extensionMapApp (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    Sigma.ι (extensionSummands (ringPresheaf O) U M X) p ≫ extensionMapApp O U α X =
      α.app (op (Over.mk p)) ≫ Sigma.ι (extensionSummands (ringPresheaf O) U N X) p :=
  ι_comp_extensionFunctor_map_app (ringPresheaf O) U α X p

/-- The map from the sections of `j_{U!}M ⊗ F` to those of `j_{U!}N ⊗ F` of a morphism `α`. -/
noncomputable def extensionTensorMap (X : Cᵒᵖ) :
    (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
        (∐ extensionSummands (ringPresheaf O) U M X) ⟶
      (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
        (∐ extensionSummands (ringPresheaf O) U N X) :=
  (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).map (extensionMapApp O U α X)

/-- The value of `α ⊗ F|_U` on the summand of `p`. -/
noncomputable def extensionTensorPullbackMap (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
        (extensionSummands (ringPresheaf O) U M X p) ⟶
      (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).obj
        (extensionSummands (ringPresheaf O) U N X p) :=
  ((tensorRight (O := (Over.forget U).op ⋙ O)
    ((restrictionFunctor (ringPresheaf O) U).obj F)).map α).app (op (Over.mk p))

/-- The map `j_{U!}(M ⊗ j_U^*F) ⟶ j_{U!}(N ⊗ j_U^*F)` induced by `α`, on sections over `X`. -/
noncomputable def extensionTensorExtensionMap (X : Cᵒᵖ) :
    (∐ extensionSummands (ringPresheaf O) U (extensionTensorPullback O U F M) X) ⟶
      (∐ extensionSummands (ringPresheaf O) U (extensionTensorPullback O U F N) X) :=
  ((extensionFunctor (ringPresheaf O) U).map
    ((tensorRight (O := (Over.forget U).op ⋙ O)
      ((restrictionFunctor (ringPresheaf O) U).obj F)).map α)).app X

/-- `extensionTensorMap` on the summand indexed by `p` is `extensionTensorPullbackMap`, followed
by the inclusion of that summand. -/
@[reassoc]
lemma extensionTensorι_comp_extensionTensorMap (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    extensionTensorι O U F M X p ≫ extensionTensorMap O U F α X =
      extensionTensorPullbackMap O U F α X p ≫ extensionTensorι O U F N X p := by
  have h : (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).map
        (Sigma.ι (extensionSummands (ringPresheaf O) U M X) p) ≫
      (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).map (extensionMapApp O U α X) =
      (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).map
          (α.app (op (Over.mk p))) ≫
        (sectionTensorRight ((ringPresheaf O).obj X) (F.obj X)).map
          (Sigma.ι (extensionSummands (ringPresheaf O) U N X) p) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ι_comp_extensionMapApp]
  exact h

/-- `extensionTensorExtensionMap` on the summand indexed by `p` is
`extensionTensorPullbackMap`, followed by the inclusion of that summand. -/
@[reassoc]
lemma ι_comp_extensionTensorExtensionMap (X : Cᵒᵖ) (p : X.unop ⟶ U) :
    Sigma.ι (extensionSummands (ringPresheaf O) U (extensionTensorPullback O U F M) X) p ≫
        extensionTensorExtensionMap O U F α X =
      extensionTensorPullbackMap O U F α X p ≫
        Sigma.ι (extensionSummands (ringPresheaf O) U
          (extensionTensorPullback O U F N) X) p :=
  ι_comp_extensionFunctor_map_app (ringPresheaf O) U _ X p

end Variable

/-- The isomorphism `j_{U!}M ⊗ F ≅ j_{U!}(M ⊗ F|_U)`, natural in `M`. -/
noncomputable def extensionTensorIso :
    extensionFunctor (ringPresheaf O) U ⋙ tensorRight.{v, u, w, a, a} (O := O) F ≅
      tensorRight.{v, max u v, w, a, a} (O := (Over.forget U).op ⋙ O)
          ((restrictionFunctor (ringPresheaf O) U).obj F) ⋙
        extensionFunctor (ringPresheaf O) U := by
  refine NatIso.ofComponents (fun M => extensionTensorObjIso O U F M) fun {M N} α => ?_
  refine PresheafOfModules.hom_ext fun X => ?_
  change extensionTensorMap O U F α X ≫ (extensionTensorFiberIso O U F N X).hom =
    (extensionTensorFiberIso O U F M X).hom ≫ extensionTensorExtensionMap O U F α X
  refine extensionTensor_hom_ext O U F M _ _ fun p => ?_
  rw [extensionTensorι_comp_extensionTensorMap_assoc,
    extensionTensorι_comp_extensionTensorFiberIso_hom,
    extensionTensorι_comp_extensionTensorFiberIso_hom_assoc]
  exact (ι_comp_extensionTensorExtensionMap O U F α X p).symm

end DCAG.Sites.OverModules

end
