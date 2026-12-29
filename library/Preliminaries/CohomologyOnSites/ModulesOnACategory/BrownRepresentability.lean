/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/BrownRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Preliminaries.Injectives.DerivedCategory.Existence
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Algebra.Order.Star.Int
import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-coherent objects of `D(O)` for a category with a final object

Let `C` be a category with the chaotic topology and `O : Cᵒᵖ ⥤ RingCat` a presheaf of rings, so
that `Mod(O)` is `PresheafOfModules O` and `D(O)` is its derived category. For `U : Cᵒᵖ` the
derived sections `RΓ(U, -) : D(O) ⥤ D(O(U))` are induced by the exact evaluation functor at `U`.
A morphism `U → V` of `C` is written as `a : V ⟶ U` in `Cᵒᵖ`, with restriction ring map
`O.map a : O(V) → O(U)`.

Derived base change `- ⊗^L_{O(V)} O(U)` is supplied by a `BaseChangeData O`: a left adjoint of
the derived restriction of scalars along each `O.map a`, with its functoriality isomorphism. The
comparison map `RΓ(V, K) ⊗^L_{O(V)} O(U) ⟶ RΓ(U, K)` is the adjoint transpose of the derived
restriction map, and `QC(O) ⊆ D(O)` is the full subcategory of the `K` all of whose comparison
maps are isomorphisms ([Stacks, Tag 0GYV]).

For a final object `X` of `C` and `R = O(X)`, a `MorphismOfSites` consists of a derived pullback
`Lf^* : D(R) ⥤ D(O)`, left adjoint to `Rf_* = RΓ(X, -)`, with the isomorphisms
`RΓ(U, Lf^*P) ≅ P ⊗^L_R O(U)` of [Stacks, Tag 0GZ1] compatible with the restriction maps. Then
`Lf^*` and `Rf_*` are quasi-inverse equivalences between `D(R)` and `QC(O)`
([Stacks, Tag 0H0R]).

## Main definitions

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.BaseChangeData`: derived base change along
  the restriction maps of `O`.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.comparison`: the comparison map
  `RΓ(V, K) ⊗^L_{O(V)} O(U) ⟶ RΓ(U, K)`.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.QC`: the full subcategory `QC(O)` of `D(O)`.

## References

* [Stacks Project, Tag 0H0R](https://stacks.math.columbia.edu/tag/0H0R)
* [Stacks Project, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
* [Stacks Project, Tag 0GZ1](https://stacks.math.columbia.edu/tag/0GZ1)
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits CategoryTheory.Functor

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

noncomputable section

universe w u v r

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})

-- The derived categories `D(O(U))` use the standard localization model; `D(O)` uses the
-- small-Hom model `derivedPresheafCategory`.
attribute [local instance] HasDerivedCategory.standard

/-- Restriction of scalars along `O.map a` preserves finite limits. -/
instance rsPreservesFiniteLimits {U V : Cᵒᵖ} (a : V ⟶ U) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{max u v r w} (O.map a).hom) := by
  constructor; intro J _ _; constructor; intro F; infer_instance

/-- Restriction of scalars along `O.map a` preserves finite colimits. -/
instance rsPreservesFiniteColimits {U V : Cᵒᵖ} (a : V ⟶ U) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{max u v r w} (O.map a).hom) := by
  constructor; intro J _ _; constructor; intro F; infer_instance

/-- Evaluation at `U` followed by restriction of scalars along `O.map a` is additive. -/
instance evalRsAdditive {U V : Cᵒᵖ} (a : V ⟶ U) :
    (PresheafOfModules.evaluation.{max u v r w} O U ⋙
      ModuleCat.restrictScalars.{max u v r w} (O.map a).hom).Additive := by
  apply Functor.instAdditiveComp

/-- Evaluation at `U` followed by restriction of scalars along `O.map a` preserves finite
limits. -/
instance evalRsPreservesFiniteLimits {U V : Cᵒᵖ} (a : V ⟶ U) :
    PreservesFiniteLimits
      (PresheafOfModules.evaluation.{max u v r w} O U ⋙
        ModuleCat.restrictScalars.{max u v r w} (O.map a).hom) := by
  constructor; intro J _ _; constructor; intro F; infer_instance

/-- Evaluation at `U` followed by restriction of scalars along `O.map a` preserves finite
colimits. -/
instance evalRsPreservesFiniteColimits {U V : Cᵒᵖ} (a : V ⟶ U) :
    PreservesFiniteColimits
      (PresheafOfModules.evaluation.{max u v r w} O U ⋙
        ModuleCat.restrictScalars.{max u v r w} (O.map a).hom) := by
  constructor; intro J _ _; constructor; intro F; infer_instance

/-- The derived category of presheaves of `O`-modules, with morphisms in the module universe; it
exists because presheaves of modules form a Grothendieck abelian category (Tag 079Q). -/
noncomputable instance derivedPresheafCategory :
    HasDerivedCategory.{max u v r w} (PresheafOfModules.{max u v r w} O) :=
  letI : IsGrothendieckAbelian.{max u v r w} (PresheafOfModules.{max u v r w} O) :=
    DCAG.SheafOfModules.presheafModulesGrothendieck.{u, v, r, w} O
  DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian _

/-- `D(O)`, the derived category of `O`-modules, which for the chaotic topology are the presheaves
of `O`-modules. -/
abbrev DMod : Type _ :=
  DerivedCategory.{max u v r w} (PresheafOfModules.{max u v r w} O)

/-- `RΓ(U, -) : D(O) ⥤ D(O(U))`, derived sections over `U`: the functor induced on derived
categories by the exact functor `PresheafOfModules.evaluation O U`. -/
abbrev RGamma (U : Cᵒᵖ) : DMod.{w} O ⥤ DerivedCategory (ModuleCat.{max u v r w} (O.obj U)) :=
  (PresheafOfModules.evaluation.{max u v r w} O U).mapDerivedCategory

/-- The derived restriction of scalars `D(O(U)) ⥤ D(O(V))` along `O.map a : O(V) → O(U)` for
`a : V ⟶ U` in `Cᵒᵖ`. -/
abbrev DRestrict {U V : Cᵒᵖ} (a : V ⟶ U) :
    DerivedCategory (ModuleCat.{max u v r w} (O.obj U)) ⥤
      DerivedCategory (ModuleCat.{max u v r w} (O.obj V)) :=
  (ModuleCat.restrictScalars.{max u v r w} (O.map a).hom).mapDerivedCategory

/-- Derived sections over `U` regarded `O(V)`-linearly: the functor induced on derived categories
by the exact composite `evaluation U ⋙ restrictScalars (O.map a)`. -/
abbrev RGammaRestrict {U V : Cᵒᵖ} (a : V ⟶ U) :
    DMod.{w} O ⥤ DerivedCategory (ModuleCat.{max u v r w} (O.obj V)) :=
  (PresheafOfModules.evaluation.{max u v r w} O U ⋙
    ModuleCat.restrictScalars.{max u v r w} (O.map a).hom).mapDerivedCategory

/-- `RGammaRestrict O a` lifts `evaluation U ⋙ restrictScalars (O.map a)`, applied to complexes,
through the localization functor `DerivedCategory.Q`. -/
instance liftRGammaRestrict {U V : Cᵒᵖ} (a : V ⟶ U) :
    Localization.Lifting (DerivedCategory.Q)
      (HomologicalComplex.quasiIso (PresheafOfModules O) (ComplexShape.up ℤ))
      ((PresheafOfModules.evaluation.{max u v r w} O U ⋙
        ModuleCat.restrictScalars.{max u v r w} (O.map
          a).hom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (RGammaRestrict.{w} O a) :=
  ⟨(PresheafOfModules.evaluation.{max u v r w} O U ⋙ ModuleCat.restrictScalars.{max u v r w} (O.map
      a).hom).mapDerivedCategoryFactors⟩

/-- The derived restriction natural transformation `RΓ(V, -) ⟶ restrictScalars RΓ(U, -)`, induced
through the localization by the restriction maps
`PresheafOfModules.restriction O a : evaluation V ⟶ evaluation U ⋙ restrictScalars (O.map a)`. -/
def restrictionD {U V : Cᵒᵖ} (a : V ⟶ U) : RGamma.{w} O V ⟶ RGammaRestrict.{w} O a :=
  Localization.liftNatTrans (DerivedCategory.Q)
    (HomologicalComplex.quasiIso (PresheafOfModules O) (ComplexShape.up ℤ))
    ((PresheafOfModules.evaluation.{max u v r w} O V).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    ((PresheafOfModules.evaluation.{max u v r w} O U ⋙
      ModuleCat.restrictScalars.{max u v r w} (O.map
        a).hom).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (RGamma.{w} O V) (RGammaRestrict.{w} O a)
    (whiskerRight (NatTrans.mapHomologicalComplex (PresheafOfModules.restriction O a)
      (ComplexShape.up ℤ)) DerivedCategory.Q)

/-- `RΓ(U, -) ⋙ DRestrict a` lifts `evaluation U ⋙ restrictScalars (O.map a)`, applied to
complexes, through the localization functor `DerivedCategory.Q`. -/
instance liftComp {U V : Cᵒᵖ} (a : V ⟶ U) :
    Localization.Lifting (DerivedCategory.Q)
      (HomologicalComplex.quasiIso (PresheafOfModules O) (ComplexShape.up ℤ))
      ((PresheafOfModules.evaluation.{max u v r w} O U ⋙
        ModuleCat.restrictScalars.{max u v r w} (O.map
          a).hom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
      (RGamma.{w} O U ⋙ DRestrict.{w} O a) :=
  ⟨(Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (PresheafOfModules.evaluation.{max u v r w} O U).mapDerivedCategoryFactors
      (DRestrict.{w} O a) ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _
      (ModuleCat.restrictScalars.{max u v r w} (O.map a).hom).mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm⟩

/-- The isomorphism `RGammaRestrict a ≅ RΓ(U, -) ⋙ DRestrict a` induced by the identity of
complexes. -/
def RGammaRestrictIso {U V : Cᵒᵖ} (a : V ⟶ U) :
    RGammaRestrict.{w} O a ≅ RGamma.{w} O U ⋙ DRestrict.{w} O a :=
  Localization.liftNatIso (DerivedCategory.Q)
    (HomologicalComplex.quasiIso (PresheafOfModules O) (ComplexShape.up ℤ))
    ((PresheafOfModules.evaluation.{max u v r w} O U ⋙
      ModuleCat.restrictScalars.{max u v r w} (O.map
        a).hom).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((PresheafOfModules.evaluation.{max u v r w} O U ⋙
      ModuleCat.restrictScalars.{max u v r w} (O.map
        a).hom).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (RGammaRestrict.{w} O a) (RGamma.{w} O U ⋙ DRestrict.{w} O a)
    (Iso.refl _)

/-- The derived restriction map `RΓ(V, K) ⟶ DRestrict a (RΓ(U, K))` in `D(O(V))`. -/
def restrictionMap {U V : Cᵒᵖ} (a : V ⟶ U) (K : DMod.{w} O) :
    (RGamma.{w} O V).obj K ⟶ (DRestrict.{w} O a).obj ((RGamma.{w} O U).obj K) :=
  (restrictionD.{w} O a).app K ≫ (RGammaRestrictIso.{w} O a).hom.app K

/-- The canonical derived restriction map on an object of the form `Q(P)` for a complex `P` of
`O`-modules: it is the image under `Q` of the restriction map of complexes, up to the canonical
factorizations of the derived functors of evaluation and of restriction of scalars. -/
lemma restrictionMap_Q {U V : Cᵒᵖ} (a : V ⟶ U)
    (P : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) :
    restrictionMap.{w} O a (DerivedCategory.Q.obj P) =
      (PresheafOfModules.evaluation.{max u v r w} O V).mapDerivedCategoryFactors.hom.app P ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (PresheafOfModules.restriction O a) (ComplexShape.up ℤ)).app P) ≫
      (ModuleCat.restrictScalars.{max u v r w} (O.map a).hom).mapDerivedCategoryFactors.inv.app
        (((PresheafOfModules.evaluation.{max u v r w} O U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
      (DRestrict.{w} O a).map
        ((PresheafOfModules.evaluation.{max u v r w} O U).mapDerivedCategoryFactors.inv.app P) := by
  simp only [restrictionMap, restrictionD, Localization.liftNatTrans_app, comp_obj,
    Localization.Lifting.iso, whiskerRight_app, RGammaRestrictIso, Localization.liftNatIso,
    liftComp, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Iso.trans_inv, Iso.symm_inv,
    isoWhiskerLeft_inv, Category.assoc, isoWhiskerRight_inv, NatTrans.comp_app,
    associator_hom_app, whiskerLeft_app, associator_inv_app, Category.comp_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc, NatIso.cancel_natIso_hom_left]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

/-- The canonical derived restriction maps along `a : V ⟶ U` in `Cᵒᵖ`, assembled into a natural
transformation `RΓ(V, -) ⟶ DRestrict a (RΓ(U, -))`. -/
def restrictionNatTrans {U V : Cᵒᵖ} (a : V ⟶ U) :
    RGamma.{w} O V ⟶ RGamma.{w} O U ⋙ DRestrict.{w} O a :=
  restrictionD.{w} O a ≫ (RGammaRestrictIso.{w} O a).hom

/-- Derived base change on `O`: for every `a : V ⟶ U` in `Cᵒᵖ`, a derived base change
`- ⊗^L_{O(V)} O(U)`, given as a left adjoint of the derived restriction of scalars `DRestrict a`
(so determined up to unique isomorphism), together with the functoriality of base change
(tag 0FNG). -/
structure BaseChangeData where
  /-- Derived base change `- ⊗^L_{O(V)} O(U)` along `a : V ⟶ U` in `Cᵒᵖ`. -/
  baseChange : ∀ {U V : Cᵒᵖ} (_ : V ⟶ U),
    DerivedCategory (ModuleCat.{max u v r w} (O.obj V)) ⥤
      DerivedCategory (ModuleCat.{max u v r w} (O.obj U))
  /-- The base change is left adjoint to the derived restriction of scalars. -/
  baseChangeAdj : ∀ {U V : Cᵒᵖ} (a : V ⟶ U), baseChange a ⊣ DRestrict.{w} O a
  /-- Base change of a composite is the composite of base changes (functoriality, tag 0FNG):
  for `a : W ⟶ V`, `b : V ⟶ U` in `Cᵒᵖ`, `baseChange (a ≫ b) ≅ baseChange a ⋙ baseChange b`. -/
  baseChangeComp : ∀ {U V W : Cᵒᵖ} (a : W ⟶ V) (b : V ⟶ U),
    baseChange (a ≫ b) ≅ baseChange a ⋙ baseChange b

variable {O}

/-- The comparison map `c_{a,K} : RΓ(V, K) ⊗^L_{O(V)} O(U) ⟶ RΓ(U, K)` in `D(O(U))` of tag 0GYV:
the adjoint transpose, under `baseChange a ⊣ DRestrict a`, of the derived restriction map
`restrictionMap a K`. -/
def comparison (bc : BaseChangeData.{w} O) {U V : Cᵒᵖ} (a : V ⟶ U) (K : DMod.{w} O) :
    (bc.baseChange a).obj ((RGamma.{w} O V).obj K) ⟶ (RGamma.{w} O U).obj K :=
  ((bc.baseChangeAdj a).homEquiv _ _).symm (restrictionMap.{w} O a K)

/-- `K ∈ QC(O)` (tag 0GYV): for every morphism `U → V` in `C` (`a : V ⟶ U` in `Cᵒᵖ`) the
comparison map `RΓ(V, K) ⊗^L_{O(V)} O(U) ⟶ RΓ(U, K)` is an isomorphism. -/
def IsQC (bc : BaseChangeData.{w} O) (K : DMod.{w} O) : Prop :=
  ∀ {U V : Cᵒᵖ} (a : V ⟶ U), IsIso (comparison.{w} bc a K)

/-- The full subcategory `QC(O) ⊆ D(O)` of tag 0GYV, of the `K ∈ D(O)` with `IsQC bc K`. -/
abbrev QC (bc : BaseChangeData.{w} O) : Type _ :=
  ObjectProperty.FullSubcategory (fun K => IsQC.{w} bc K)

/-- The canonical inclusion functor `QC(O) ⥤ D(O)`. -/
abbrev QCι (bc : BaseChangeData.{w} O) : QC.{w} bc ⥤ DMod.{w} O :=
  ObjectProperty.ι _

variable {X : C} {hX : IsTerminal X}

/-- The comparison maps are natural in `K`: for `g : K ⟶ K'` in `D(O)`,
`(baseChange a).map (RΓ(V, g)) ≫ comparison bc a K' = comparison bc a K ≫ RΓ(U, g)`. -/
theorem comparison_naturality (bc : BaseChangeData.{w} O) {U V : Cᵒᵖ} (a : V ⟶ U)
    {K K' : DMod.{w} O} (g : K ⟶ K') :
    (bc.baseChange a).map ((RGamma.{w} O V).map g) ≫ comparison.{w} bc a K' =
      comparison.{w} bc a K ≫ (RGamma.{w} O U).map g := by
  change (bc.baseChange a).map ((RGamma.{w} O V).map g) ≫
        ((bc.baseChangeAdj a).homEquiv _ _).symm ((restrictionNatTrans.{w} O a).app K') =
      ((bc.baseChangeAdj a).homEquiv _ _).symm ((restrictionNatTrans.{w} O a).app K) ≫
        (RGamma.{w} O U).map g
  rw [← (bc.baseChangeAdj a).homEquiv_naturality_left_symm,
    ← (bc.baseChangeAdj a).homEquiv_naturality_right_symm]
  exact congrArg _ ((restrictionNatTrans.{w} O a).naturality g)

/-- The canonical comparison maps of `bc` along a fixed `a : V ⟶ U`, assembled into a natural
transformation `RΓ(V, -) ⋙ (- ⊗^L_{O(V)} O(U)) ⟶ RΓ(U, -)`. -/
noncomputable abbrev comparisonNatTrans (bc : BaseChangeData.{w} O) {U V : Cᵒᵖ} (a : V ⟶ U) :
    (RGamma.{w} O V ⋙ bc.baseChange a) ⟶ RGamma.{w} O U where
  app K := comparison.{w} bc a K
  naturality _ _ g := comparison_naturality.{w} bc a g

end

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence
