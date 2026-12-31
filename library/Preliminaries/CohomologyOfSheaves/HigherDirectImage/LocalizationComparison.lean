/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/LocalizationComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero

/-!
# Localization of higher direct images: the comparison before deriving

Let `f : X ⟶ Y` be a morphism of ringed spaces, `V ⊆ Y` open and `U = f⁻¹(V)`. This file defines
the open subspaces, the restriction of sheaves of modules to them and the restricted morphism
`f|_U : U ⟶ V`, and identifies `(f|_U)_* (ℱ|_U)` with `(f_* ℱ)|_V`.

## Main definitions

* `restrictToOpen`: the open subspace `(U, 𝒪_X|_U)` of a ringed space.
* `moduleRestriction`: restriction of sheaves of modules to an open subspace.
* `restrictedMorphism`: the restriction `f⁻¹(V) ⟶ V` of a morphism of ringed spaces.
* `modulePushforwardRestrictIso`: `(f|_U)_* (ℱ|_U) ≅ (f_* ℱ)|_V`, naturally in `ℱ`.
* `rightDerivedPushforwardRestrictIso`: the restriction of `R^p f_*` to `V` is the `p`-th right
  derived functor of `ℱ ↦ (f|_U)_* (ℱ|_U)`.

## Main results

* `restrictedMorphism_comp_openSubspaceInclusion`: `j_U ≫ f = f|_U ≫ j_V`.
* `moduleRestriction_isRightAdjoint`, `moduleRestriction_isLeftAdjoint`,
  `moduleRestriction_preservesHomology`: restriction to an open subspace has both adjoints and is
  exact.

## References

* [The Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Cohomology.HigherDirectImage

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

/-- The open subspace `(U, 𝒪_X|_U)` of a ringed space `X`. It is reducible: the instances for
sheaves on it need the topology of the carrier. -/
@[reducible] noncomputable def restrictToOpen (X : RingedSpace.{u, u}) (U : Opens X) :
    RingedSpace.{u, u} :=
  SheafedSpace.mk
    (PresheafedSpace.mk ((Opens.toTopCat (X : TopCat)).obj U)
      (U.isOpenEmbedding.functor.op ⋙ X.presheaf))
    (openSubspace X U).IsSheaf

/-- The inverse image of an open subset under the underlying continuous map of a morphism of
ringed spaces. -/
noncomputable abbrev preimageOpen {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y) :
    Opens X :=
  (Opens.map f.hom.base).obj V

/-- The canonical open immersion from an open subspace into the ambient ringed space. -/
noncomputable abbrev openSubspaceInclusion (X : RingedSpace.{u, u}) (U : Opens X) :
    restrictToOpen X U ⟶ X :=
  X.ofRestrict U.isOpenEmbedding

/-- A ringed space with its structure sheaf regarded as a sheaf of not necessarily commutative
rings. It is reducible for the same reason as `restrictToOpen`. -/
@[reducible] noncomputable def asRingSheafedSpace (X : RingedSpace.{u, u}) :
    SheafedSpace RingCat.{u} :=
  SheafedSpace.mk (PresheafedSpace.mk X.carrier (structureSheafRing X).obj)
    (structureSheafRing X).property

/-- Restriction of sheaves of modules to an open subspace: the sections of `ℱ|_U` over `W ⊆ U` are
those of `ℱ` over `W`. -/
noncomputable def moduleRestriction (X : RingedSpace.{u, u}) (U : Opens X) :
    SheafOfModules.{u} (structureSheafRing X) ⥤
      SheafOfModules.{u} (structureSheafRing (restrictToOpen X U)) :=
  restMod (asRingSheafedSpace X) U

section Restricted

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y)

/-- The continuous map `f⁻¹(V) ⟶ V` underlying the restriction of a morphism of ringed spaces. -/
noncomputable def restrictedMorphismBase :
    (Opens.toTopCat (X : TopCat)).obj (preimageOpen f V) ⟶
      (Opens.toTopCat (Y : TopCat)).obj V :=
  TopCat.ofHom ⟨fun x ↦ ⟨f.hom.base x.1, x.2⟩,
    Continuous.subtype_mk (f.hom.base.hom.continuous.comp continuous_subtype_val) _⟩

/-- For an open `W ⊆ V`, the inverse image of `W` under the restricted morphism is, as an open of
`X`, the inverse image of `W` under `f`. -/
theorem isOpenEmbeddingFunctor_obj_map_restrictedMorphismBase
    (W : Opens ((Opens.toTopCat (Y : TopCat)).obj V)) :
    (preimageOpen f V).isOpenEmbedding.functor.obj
        ((Opens.map (restrictedMorphismBase f V)).obj W) =
      (Opens.map f.hom.base).obj (V.isOpenEmbedding.functor.obj W) := by
  have hmap : (Opens.map (Opens.inclusion' (preimageOpen f V))).obj
      ((Opens.map f.hom.base).obj (V.isOpenEmbedding.functor.obj W)) =
        (Opens.map (restrictedMorphismBase f V)).obj W :=
    congrArg (Opens.map (restrictedMorphismBase f V)).obj (Opens.map_functor_eq W)
  rw [← hmap, Opens.functor_map_eq_inf, inf_eq_left]
  exact fun z hz ↦ ExtensionByZeroModules.imF_le V W hz

/-- The map of structure sheaves of the restriction `f⁻¹(V) ⟶ V`: over `W ⊆ V` it is the component
`𝒪_Y(W) ⟶ 𝒪_X(f⁻¹(W))` of `f`. -/
noncomputable def restrictedMorphismSheafHom :
    (V.isOpenEmbedding.functor.op ⋙ Y.presheaf) ⟶
      (Opens.map (restrictedMorphismBase f V)).op ⋙
        ((preimageOpen f V).isOpenEmbedding.functor.op ⋙ X.presheaf) where
  app W := f.hom.c.app (op (V.isOpenEmbedding.functor.obj W.unop)) ≫
    X.presheaf.map
      (eqToHom (isOpenEmbeddingFunctor_obj_map_restrictedMorphismBase f V W.unop)).op
  naturality W₁ W₂ i := by
    dsimp
    rw [← Category.assoc, f.hom.c.naturality, Category.assoc, Category.assoc]
    congr 1
    exact (X.presheaf.map_comp _ _).symm.trans
      ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _))

/-- The components of `restrictedMorphismSheafHom`. -/
theorem restrictedMorphismSheafHom_app
    (W : (Opens ((Opens.toTopCat (Y : TopCat)).obj V))ᵒᵖ) :
    (restrictedMorphismSheafHom f V).app W =
      f.hom.c.app (op (V.isOpenEmbedding.functor.obj W.unop)) ≫
        X.presheaf.map
          (eqToHom (isOpenEmbeddingFunctor_obj_map_restrictedMorphismBase f V W.unop)).op :=
  rfl

/-- The restriction `f⁻¹(V) ⟶ V` of a morphism of ringed spaces over an open subspace of its
target. -/
noncomputable def restrictedMorphism :
    restrictToOpen X (preimageOpen f V) ⟶ restrictToOpen Y V :=
  InducedCategory.homMk
    { base := restrictedMorphismBase f V
      c := restrictedMorphismSheafHom f V }

/-- The restricted morphism followed by the inclusion of `V` is the inclusion of `f⁻¹(V)` followed
by `f`. -/
theorem restrictedMorphism_comp_openSubspaceInclusion :
    openSubspaceInclusion X (preimageOpen f V) ≫ f =
      restrictedMorphism f V ≫ openSubspaceInclusion Y V := by
  apply InducedCategory.hom_ext
  change (openSubspaceInclusion X (preimageOpen f V)).hom ≫ f.hom =
    (restrictedMorphism f V).hom ≫ (openSubspaceInclusion Y V).hom
  refine PresheafedSpace.hext _ _ rfl (heq_of_eq (NatTrans.ext (funext fun W₀ ↦ ?_)))
  change f.hom.c.app W₀ ≫ X.presheaf.map
        ((preimageOpen f V).isOpenEmbedding.isOpenMap.adjunction.counit.app
          ((Opens.map f.hom.base).obj W₀.unop)).op =
      Y.presheaf.map (V.isOpenEmbedding.isOpenMap.adjunction.counit.app W₀.unop).op ≫
        f.hom.c.app (op (V.isOpenEmbedding.functor.obj
            ((Opens.map (Opens.inclusion' V)).obj W₀.unop))) ≫
          X.presheaf.map (eqToHom
            (isOpenEmbeddingFunctor_obj_map_restrictedMorphismBase f V _)).op
  refine Eq.trans ?_ (f.hom.c.naturality_assoc _ _).symm
  congr 1
  exact ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_comp _ _))

end Restricted

attribute [instance] modulePushforward_isRightAdjoint

section RestrictionInstances

variable (X : RingedSpace.{u, u}) (U : Opens X)

/-- Restriction to an open subspace is the right adjoint of extension by zero. -/
noncomputable instance moduleRestriction_isRightAdjoint :
    (moduleRestriction X U).IsRightAdjoint :=
  (jShriekAdjunction (asRingSheafedSpace X) U).isRightAdjoint

/-- Restriction to an open subspace is additive. -/
noncomputable instance moduleRestriction_additive : (moduleRestriction X U).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _

/-- Restriction to an open subspace is the left adjoint of the direct image along the inclusion. -/
theorem moduleRestriction_isLeftAdjoint : (moduleRestriction X U).IsLeftAdjoint := by
  have h1 : (jFun (asRingSheafedSpace X) U).IsCocontinuous
      (Opens.grothendieckTopology _) (Opens.grothendieckTopology _) :=
    (IsOpenMap.adjunction U.isOpenEmbedding.isOpenMap).isCocontinuous_iff_coverPreserving _ _
      |>.mpr (coverPreserving_opens_map _)
  have h2 : (jFun (asRingSheafedSpace X) U).IsLeftAdjoint :=
    (IsOpenMap.adjunction U.isOpenEmbedding.isOpenMap).isLeftAdjoint
  have h3 : IsIso (phiSh (asRingSheafedSpace X) U) := by
    rw [show phiSh (asRingSheafedSpace X) U = 𝟙 _ from rfl]; exact IsIso.id _
  exact SheafOfModules.isLeftAdjoint_pushforward_of_isIso (phiSh (asRingSheafedSpace X) U)

/-- Restriction to an open subspace is exact. -/
instance moduleRestriction_preservesHomology : (moduleRestriction X U).PreservesHomology :=
  have := moduleRestriction_isLeftAdjoint X U
  have : PreservesFiniteColimits (moduleRestriction X U) := inferInstance
  Functor.preservesHomologyOfExact _

end RestrictionInstances

section Comparison

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (V : Opens Y)

/-- An open `W ⊆ V` gives the same open of `X` by inverse image under the restricted morphism and by
inverse image under `f`. -/
noncomputable def restrictOpensIso :
    jFun (asRingSheafedSpace Y) V ⋙ opensMap f ≅
      opensMap (restrictedMorphism f V) ⋙ jFun (asRingSheafedSpace X) (preimageOpen f V) :=
  NatIso.ofComponents
    (fun W ↦
      eqToIso (isOpenEmbeddingFunctor_obj_map_restrictedMorphismBase f V W).symm)
    (fun _ ↦ Subsingleton.elim _ _)

/-- The two composites of maps of structure sheaves agree along `restrictOpensIso`: over `W ⊆ V`
both are the component `𝒪_Y(W) ⟶ 𝒪_X(f⁻¹(W))` of `f`. -/
theorem structureSheafHom_restrictedMorphism_compatible :
    (structureSheafHom (restrictedMorphism f V) ≫
        ((opensMap (restrictedMorphism f V)).sheafPushforwardContinuous RingCat.{u}
          (Opens.grothendieckTopology _) (Opens.grothendieckTopology _)).map
          (phiSh (asRingSheafedSpace X) (preimageOpen f V))) ≫
      (Functor.sheafPushforwardContinuousNatTrans (restrictOpensIso f V).hom RingCat.{u}
        (Opens.grothendieckTopology _) (Opens.grothendieckTopology _)).app (structureSheafRing X) =
    phiSh (asRingSheafedSpace Y) V ≫
      ((jFun (asRingSheafedSpace Y) V).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology _) (Opens.grothendieckTopology _)).map
        (structureSheafHom f) := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W ↦ ?_))
  have key : (restrictedMorphismSheafHom f V).app W ≫
      X.presheaf.map ((restrictOpensIso f V).hom.app W.unop).op =
      f.hom.c.app (op (V.isOpenEmbedding.functor.obj W.unop)) := by
    have h2 : X.presheaf.map
          (eqToHom (isOpenEmbeddingFunctor_obj_map_restrictedMorphismBase f V W.unop)).op ≫
        X.presheaf.map ((restrictOpensIso f V).hom.app W.unop).op = 𝟙 _ :=
      (X.presheaf.map_comp _ _).symm.trans (X.presheaf.map_id _)
    rw [restrictedMorphismSheafHom_app, Category.assoc, h2]
    exact Category.comp_id _
  change ((forget₂ CommRingCat.{u} RingCat.{u}).map ((restrictedMorphismSheafHom f V).app W) ≫
        𝟙 _) ≫
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        (X.presheaf.map ((restrictOpensIso f V).hom.app W.unop).op) =
    𝟙 _ ≫ (forget₂ CommRingCat.{u} RingCat.{u}).map
      (f.hom.c.app (op (V.isOpenEmbedding.functor.obj W.unop)))
  rw [Category.comp_id, Category.id_comp]
  exact (Functor.map_comp _ _ _).symm.trans (congrArg _ key)

/-- **Direct image commutes with restriction**: `(f|_U)_* (ℱ|_U) ≅ (f_* ℱ)|_V` for `U = f⁻¹(V)`,
naturally in `ℱ`. It is the identity on sections. -/
noncomputable def modulePushforwardRestrictIso :
    moduleRestriction X (preimageOpen f V) ⋙ modulePushforward (restrictedMorphism f V) ≅
      modulePushforward f ⋙ moduleRestriction Y V :=
  SheafOfModules.pushforwardComp (structureSheafHom (restrictedMorphism f V))
      (phiSh (asRingSheafedSpace X) (preimageOpen f V)) ≪≫
    SheafOfModules.pushforwardCongr₂ _ (restrictOpensIso f V)
      (structureSheafHom_restrictedMorphism_compatible f V) ≪≫
    (SheafOfModules.pushforwardComp (phiSh (asRingSheafedSpace Y) V)
      (structureSheafHom f)).symm

/-- Pushforward along the restricted morphism is a right adjoint. -/
noncomputable instance modulePushforwardRestrictedMorphism_isRightAdjoint :
    (modulePushforward (restrictedMorphism f V)).IsRightAdjoint :=
  modulePushforward_isRightAdjoint _

/-- Pushforward along the restricted morphism is additive. -/
noncomputable instance modulePushforwardRestrictedMorphism_additive :
    (modulePushforward (restrictedMorphism f V)).Additive :=
  modulePushforward_additive _

/-- The `p`-th right derived functor of `f_*` followed by restriction to `V` is the `p`-th right
derived functor of `ℱ ↦ (f|_U)_* (ℱ|_U)`, where `U = f⁻¹(V)`. -/
noncomputable def rightDerivedPushforwardRestrictIso (p : ℕ) :
    (modulePushforward f).rightDerived p ⋙ moduleRestriction Y V ≅
      (moduleRestriction X (preimageOpen f V) ⋙
        modulePushforward (restrictedMorphism f V)).rightDerived p :=
  DCAG.Cohomology.ModuleComparison.rightDerivedCompIso _ _ _
    (modulePushforwardRestrictIso f V).symm p

end Comparison

end DCAG.Cohomology.HigherDirectImage

end
