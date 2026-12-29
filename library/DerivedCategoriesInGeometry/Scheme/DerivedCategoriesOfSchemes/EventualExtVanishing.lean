/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/EventualExtVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingQuasicoherentComplex
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeEquivalence
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Restriction
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.SpecTarget
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import Preliminaries.CommutativeAlgebra.FiniteLocallyFree.Module
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.CommutativeAlgebra.Module.DirectLimit.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence
public import Preliminaries.CohomologyOfSheaves.GlobalSectionsOverRingCatSheaf
import Preliminaries.Tags.StacksAttribute

/-!
# Eventual vanishing of Ext from a finite locally free module

Let `X` be a quasi-compact and quasi-separated scheme and let `E` be an object of
`D^b_{QCoh}(𝒪_X)`, that is, a cohomologically bounded object of `D(𝒪_X)` all of whose cohomology
sheaves are quasi-coherent. Then `Ext^n_{D(𝒪_X)}(ℰ, E) = 0` for every finite locally free
`𝒪_X`-module `ℰ` and every sufficiently large `n`, with a bound that does not depend on `ℰ`.
This is [Stacks, Tag 08EF].

The Ext group is read as the group of morphisms `ℰ ⟶ E⟦n⟧` in `D(𝒪_X)`, with `ℰ` placed in
cohomological degree zero by `DerivedCategory.singleFunctor`, and its vanishing as
subsingletonness of that group. Being bounded with quasi-coherent cohomology is
`DerivedCategoryB.derivedCategoryBBounded (SheafOfModules.isQuasicoherent X.ringCatSheaf)`.

## Main results

* `DCAG.DerivedQCoh.subsingleton_hom_of_cover` is the Mayer--Vietoris step: a morphism group
  in degree `n + 1` over a scheme covered by two opens vanishes once the corresponding groups
  vanish in degree `n + 1` over each of the two opens and in degree `n` over their
  intersection.
* `DCAG.DerivedQCoh.mapDerivedCategoryCongr`, `...Comp` and `...Id`: the functor induced on
  unbounded derived categories by an exact functor is compatible with isomorphisms,
  composition and the identity.

## Implementation notes

**The proof.** Mayer--Vietoris for morphisms in the derived category ([Stacks, Tag 08BW]) says
that if `Y = U ∪ V` and the conclusion holds over `U`, over `V` and over `U ∩ V` with bound
`n₀`, then it holds over `Y` with bound `n₀ + 1`. The induction principle for quasi-compact
opens of a quasi-separated scheme ([Stacks, Tag 08DR]) therefore reduces the tag to the affine
case. On `Spec R` the derived sheafification–sections adjunction of [Stacks, Tag 06Z0]
identifies `Hom_{D(𝒪_X)}(ℰ, E⟦n⟧)` with `Hom_{D(R)}(P, RΓ(X, E)⟦n⟧)`, where `ℰ = P̃` for a
finite projective `R`-module `P`; that group vanishes for `n` beyond the upper bound of
`RΓ(X, E)`, because `P` is projective and sits in degree zero.

**The upper bound on `RΓ`.** That `RΓ(Spec R, -)` does not raise the upper bound of a complex
with quasi-coherent cohomology is [Stacks, Tag 08D4] at `N = 1`, whose hypothesis is affine
Serre vanishing; it is *not* read off the degreewise comparison
`Hⁿ(RΓ(X, E)) ≅ Γ(X, Hⁿ(E))` of [Stacks, Tag 06Z0], which is stated at the locally small
derived category of `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` while
[Stacks, Tag 08BW] is stated at `CategoryTheory.HasDerivedCategory.standard`, and
`HasDerivedCategory` carries the localized category as data. Everything here is at the standard
model, installed with a raised priority because the import closure carries the locally small
instances as global ones and at equal priority instance search picks those for the sheaf
categories while picking `standard` for `ModuleCat`.

**Two spellings of restriction to an open.** [Stacks, Tag 08BW] is stated for the restriction
functor `ExtensionByZeroModules.jStar` of a sheaf of rings on a topological space, while the
induction needs restriction along the inclusion of an open subscheme,
`AlgebraicGeometry.Scheme.Modules.restrictFunctor`. The two are *equal*, not merely isomorphic
— both are the pushforward along the image functor on opens, along the identity morphism of the
restricted sheaf of rings — which is `DCAG.DerivedQCoh.jStar_eq_restrictFunctor`. The
exactness hypotheses of `DCAG.DerivedQCoh.mapDerivedCategory_congr` are explicit arguments
rather than instances, so that the equality can be lifted to the derived categories without
putting a statement about `jStar` into the instance cache, where it would be tried, by
unfolding, against every statement about `restrictFunctor`.

## References

* [Stacks Project, Tag 08EF](https://stacks.math.columbia.edu/tag/08EF)
* [Stacks Project, Tag 08BW](https://stacks.math.columbia.edu/tag/08BW)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ExtensionByZeroModules
open DCAG.Duality.OpenImmersion (derivedRestrict)

universe u u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃

namespace DCAG.DerivedQCoh

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-! ### `mapDerivedCategory` of an isomorphism, a composite and the identity -/

section MapDerivedCategory

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- Isomorphic exact functors induce isomorphic functors on the unbounded derived
categories. -/
def mapDerivedCategoryCongr (F G : C₁ ⥤ C₂)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) : F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    F.mapDerivedCategory G.mapDerivedCategory
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ))
      DerivedCategory.Q)

/-- A composite of exact functors induces the composite of the functors it induces on the
unbounded derived categories. -/
def mapDerivedCategoryComp (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      G.mapDerivedCategory)
    (F ⋙ G).mapDerivedCategory (F.mapDerivedCategory ⋙ G.mapDerivedCategory)
    (Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.up ℤ)).symm DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm)

/-- Equal exact functors induce the same functor on the unbounded derived categories. The
exactness hypotheses are explicit arguments: the two functors are equal but not syntactically
so, and keeping them out of the instance cache is what lets the two sides be compared. -/
theorem mapDerivedCategory_congr {F G : C₁ ⥤ C₂} (h : F = G)
    (hF : F.Additive) (hF₁ : PreservesFiniteLimits F) (hF₂ : PreservesFiniteColimits F)
    (hG : G.Additive) (hG₁ : PreservesFiniteLimits G) (hG₂ : PreservesFiniteColimits G) :
    @Functor.mapDerivedCategory _ _ _ _ _ _ _ _ F hF hF₁ hF₂ =
      @Functor.mapDerivedCategory _ _ _ _ _ _ _ _ G hG hG₁ hG₂ := by
  subst h
  rfl

end MapDerivedCategory

/-! ### Restriction of the unbounded derived category along an open immersion -/

/-- Alias of `DCAG.AffineTilde.preservesFiniteLimits_restrictFunctor`. -/
alias preservesFiniteLimits_restrictFunctor :=
    DCAG.AffineTilde.preservesFiniteLimits_restrictFunctor

attribute [local instance] preservesFiniteLimits_restrictFunctor

/-- Restriction of modules along an open immersion is right exact, being a left adjoint. -/
theorem preservesFiniteColimits_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesFiniteColimits (Scheme.Modules.restrictFunctor f) :=
  inferInstance

/-- Restriction of modules along an open immersion is additive. -/
theorem additive_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (Scheme.Modules.restrictFunctor f).Additive :=
  inferInstance

section Restriction

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- The restriction of a finite locally free sheaf of modules along an open immersion is
finite locally free. -/
theorem isFiniteLocallyFree_restrict (F : Y.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.restrictFunctor f).obj F) :=
  (DCAG.Modules.isFiniteLocallyFree_iff_localGenerators _).1
    (((DCAG.Modules.isFiniteLocallyFree_iff_localGenerators F).2 hF).restrict f)

end Restriction

/-! ### The uniform bound as a property of a scheme and a complex -/

/-- Subsingletonness of a morphism group only depends on the isomorphism classes of its two
arguments. -/
theorem subsingleton_hom_of_iso {C : Type*} [Category* C] {A B A' B' : C}
    (e : A ≅ A') (e' : B ≅ B') (h : Subsingleton (A' ⟶ B')) : Subsingleton (A ⟶ B) :=
  ⟨fun _f _g => (e.homCongr e').injective (h.elim _ _)⟩

/-! ### Transport along an isomorphism of schemes -/

section Transport

variable {A B : Scheme.{u}} (e : A ≅ B)

/-- Restricting along an isomorphism of schemes and then along its inverse is the identity on
the unbounded derived category. -/
def derivedRestrictCompIso :
    derivedRestrict e.inv ⋙ derivedRestrict e.hom ≅ 𝟭 (DerivedCategory A.Modules) :=
  (mapDerivedCategoryComp (Scheme.Modules.restrictFunctor e.inv)
      (Scheme.Modules.restrictFunctor e.hom)).symm ≪≫
    mapDerivedCategoryCongr _ _
      ((Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
        Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫
        Scheme.Modules.restrictFunctorId) ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso (C₁ := A.Modules)

/-- Restriction along an isomorphism of schemes is faithful on the unbounded derived
category. -/
theorem derivedRestrict_faithful : (derivedRestrict e.inv).Faithful := by
  refine ⟨fun {M N a b} hab => ?_⟩
  set α := derivedRestrictCompIso e with hα
  have h : (derivedRestrict e.inv ⋙ derivedRestrict e.hom).map a =
      (derivedRestrict e.inv ⋙ derivedRestrict e.hom).map b :=
    congrArg (derivedRestrict e.hom).map hab
  let : IsIso (α.hom.app M) := (α.app M).isIso_hom
  refine (cancel_epi (α.hom.app M)).mp ?_
  exact (α.hom.naturality a).symm.trans
    ((congrArg (fun t => t ≫ α.hom.app N) h).trans (α.hom.naturality b))

end Transport

/-! ### Mayer--Vietoris -/

section MayerVietoris

/-- The comparison `Γ(Y, U.ι(W)) ≅ Γ(U, W)` attached to the inclusion of an open subscheme is
the identity: the structure sheaf of the open subscheme is by definition the image presheaf. -/
theorem appIso_ι_inv {Y : Scheme.{u}} (U : Y.Opens) (W : U.toScheme.Opens) :
    (U.ι.appIso W).inv = 𝟙 _ := by
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  rfl

/-- The restriction functor on modules used by the Mayer--Vietoris sequence of Stacks 08BW is
restriction along the inclusion of the open subscheme: both are the pushforward along the
image functor on opens, along the identity morphism of the restricted sheaf of rings. -/
theorem jStar_eq_restrictFunctor {Y : Scheme.{u}} (U : Y.Opens) :
    (ExtensionByZeroModules.jStar U Y.ringCatSheaf : Y.Modules ⥤ U.toScheme.Modules) =
      Scheme.Modules.restrictFunctor U.ι := by
  delta ExtensionByZeroModules.jStar Scheme.Modules.restrictFunctor
  congr 1
  ext W : 3
  simp only [appIso_ι_inv]
  rfl

/-- Restriction of modules to an open subspace is left exact. -/
theorem preservesFiniteLimits_jStar {Y : Scheme.{u}} (U : Y.Opens) :
    PreservesFiniteLimits (ExtensionByZeroModules.jStar U Y.ringCatSheaf) :=
  (jStar_eq_restrictFunctor U).symm ▸ preservesFiniteLimits_restrictFunctor U.ι

/-- Restriction of modules to an open subspace is right exact. -/
theorem preservesFiniteColimits_jStar {Y : Scheme.{u}} (U : Y.Opens) :
    PreservesFiniteColimits (ExtensionByZeroModules.jStar U Y.ringCatSheaf) :=
  (jStar_eq_restrictFunctor U).symm ▸ preservesFiniteColimits_restrictFunctor U.ι

/-- Restriction of modules to an open subspace is additive. -/
theorem additive_jStar {Y : Scheme.{u}} (U : Y.Opens) :
    (ExtensionByZeroModules.jStar U Y.ringCatSheaf).Additive :=
  (jStar_eq_restrictFunctor U).symm ▸ additive_restrictFunctor U.ι

/-- The restriction of unbounded derived modules of Stacks 08BW is the functor induced by
restriction along the inclusion of the open subscheme. -/
theorem derivedRestriction_eq {Y : Scheme.{u}} (U : Y.Opens) :
    DCAG.ExtensionByZero.derivedRestriction Y.ringCatSheaf U = derivedRestrict U.ι :=
  mapDerivedCategory_congr (jStar_eq_restrictFunctor U) (additive_jStar U)
    (preservesFiniteLimits_jStar U) (preservesFiniteColimits_jStar U)
    (additive_restrictFunctor U.ι) (preservesFiniteLimits_restrictFunctor U.ι)
    (preservesFiniteColimits_restrictFunctor U.ι)

/-- The restriction of unbounded derived modules of Stacks 08BW agrees with restriction along
the inclusion of the open subscheme. -/
def derivedRestrictionIso {Y : Scheme.{u}} (U : Y.Opens) :
    DCAG.ExtensionByZero.derivedRestriction Y.ringCatSheaf U ≅ derivedRestrict U.ι :=
  eqToIso (derivedRestriction_eq U)

/-- **Mayer--Vietoris for vanishing of a morphism group.** If `Y` is covered by two opens `U`
and `V` and the groups `Hom_U(A|_U, E|_U⟦n + 1⟧)`, `Hom_V(A|_V, E|_V⟦n + 1⟧)` and
`Hom_{U ∩ V}(A|_{U ∩ V}, E|_{U ∩ V}⟦n⟧)` all vanish, then `Hom_Y(A, E⟦n + 1⟧)` vanishes. -/
theorem subsingleton_hom_of_cover {Y : Scheme.{u}} (U V : Y.Opens) (hUV : U ⊔ V = ⊤)
    (A E : DerivedCategory Y.Modules) (n : ℤ)
    (hU : Subsingleton ((derivedRestrict U.ι).obj A ⟶ ((derivedRestrict U.ι).obj E)⟦n + 1⟧))
    (hV : Subsingleton ((derivedRestrict V.ι).obj A ⟶ ((derivedRestrict V.ι).obj E)⟦n + 1⟧))
    (hW : Subsingleton ((derivedRestrict (U ⊓ V).ι).obj A ⟶
      ((derivedRestrict (U ⊓ V).ι).obj E)⟦n⟧)) :
    Subsingleton (A ⟶ E⟦n + 1⟧) := by
  have key : ∀ (W : Y.Opens) (m : ℤ),
      Subsingleton ((derivedRestrict W.ι).obj A ⟶ ((derivedRestrict W.ι).obj E)⟦m⟧) →
      Subsingleton ((DCAG.ExtensionByZero.derivedRestriction Y.ringCatSheaf W).obj A ⟶
        ((DCAG.ExtensionByZero.derivedRestriction Y.ringCatSheaf W).obj E)⟦m⟧) :=
    fun W m => subsingleton_hom_of_iso ((derivedRestrictionIso W).app A)
      ((shiftFunctor _ m).mapIso ((derivedRestrictionIso W).app E))
  have hU' := key U _ hU
  have hV' := key V _ hV
  have hW' := key (U ⊓ V) _ hW
  obtain ⟨r, d, δ, hex⟩ :=
    DCAG.ExtensionByZero.exists_mayerVietoris_ext_longExactSequence Y.ringCatSheaf U V hUV A E
  refine ⟨fun f g => ?_⟩
  obtain ⟨y, hy⟩ := ((hex n).2.2 f).mp (Prod.ext (hU'.elim _ _) (hV'.elim _ _))
  obtain ⟨z, hz⟩ := ((hex n).2.2 g).mp (Prod.ext (hU'.elim _ _) (hV'.elim _ _))
  rw [← hy, ← hz, hW'.elim y z]

end MayerVietoris

/-! ### The affine case -/

section Affine

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- **Derived global sections on an affine scheme does not raise the upper bound of a complex
with quasi-coherent cohomology.** This is Stacks 08D4 at `N = 1`, the hypothesis being affine
Serre vanishing. -/
theorem isLE_derivedGlobalSectionsOver_obj [IsAffine X]
    (E : DerivedCategory X.Modules) (b : ℤ) (hE : E.IsLE b)
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) :
    ((derivedGlobalSectionsOver f).obj E).IsLE b := by
  have key := AlgebraicGeometry.isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus
    X (AlgebraicGeometry.secsOver f) (AlgebraicGeometry.derSecs f)
    (AlgebraicGeometry.derSecsUnit f) 1
    (fun M hM p hp =>
      AlgebraicGeometry.isZero_rightDerivedPlus_gam f M hM p (by exact_mod_cast hp))
    E hcoh b hE
  rwa [show b + ((1 : ℕ) : ℤ) - 1 = b by ring] at key

/-- A finite locally free sheaf of modules is quasi-coherent: its local generators, having
invertible evaluation maps, present it locally with no relations at all. -/
theorem isQuasicoherent_of_isFiniteLocallyFree {Y : Scheme.{u}} (F : Y.Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) :
    F.IsQuasicoherent := by
  obtain ⟨q, hq, hfin⟩ := hF.exists_isFiniteLocallyFreeData
  exact q.quasiCoherentData.isQuasicoherent

/-- On the spectrum of a ring, a finite locally free sheaf of modules is the sheaf associated
with a projective module. -/
theorem exists_projective_tilde_iso (R : CommRingCat.{u}) (F : (Spec R).Modules)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) :
    ∃ P : ModuleCat.{u} R, Module.Projective R P ∧
      Nonempty (AlgebraicGeometry.tilde P ≅ F) := by
  have hIso : IsIso F.fromTildeΓ :=
    (isQuasicoherent_iff_isIso_fromTildeΓ F).mp (isQuasicoherent_of_isFiniteLocallyFree F hF)
  let eΓ : AlgebraicGeometry.tilde (AlgebraicGeometry.moduleSpecΓFunctor.obj F) ≅ F :=
    @asIso _ _ _ _ F.fromTildeΓ hIso
  refine ⟨AlgebraicGeometry.moduleSpecΓFunctor.obj F, ?_, ⟨eΓ⟩⟩
  have h₁ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (AlgebraicGeometry.tilde (AlgebraicGeometry.moduleSpecΓFunctor.obj F)) :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso eΓ.symm
  exact ((Module.isFiniteLocallyFree_iff_finite_projective (R : Type u)
    (AlgebraicGeometry.moduleSpecΓFunctor.obj F)).mp
      ((tilde_isFiniteLocallyFree_iff (R : Type u)
        (AlgebraicGeometry.moduleSpecΓFunctor.obj F)).mp
        ((Scheme.Modules.isFiniteLocallyFree_iff _).mpr h₁))).2

/-- Morphisms from a projective module placed in degree zero into the `n`-th shift of a complex
concentrated in degrees `≤ b` vanish as soon as `b < n`. -/
theorem subsingleton_hom_single_shift_of_projective {B : Type u} [CommRing B]
    (P : ModuleCat.{u} B) [CategoryTheory.Projective P]
    (M : DerivedCategory (ModuleCat.{u} B)) (b n : ℤ) [M.IsLE b] (hbn : b < n) :
    Subsingleton ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj P ⟶ M⟦n⟧) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := M.exists_iso_Q_obj_of_isLE b
  have hK' :
      ((shiftFunctor (CochainComplex (ModuleCat.{u} B) ℤ) n).obj K).IsStrictlyLE (b - n) :=
    K.isStrictlyLE_shift b n (b - n) (by omega)
  let e₁ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj P ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj P) :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} B) 0).app P
  let e₂ : M⟦n⟧ ≅
      DerivedCategory.Q.obj ((shiftFunctor (CochainComplex (ModuleCat.{u} B) ℤ) n).obj K) :=
    (shiftFunctor (DerivedCategory (ModuleCat.{u} B)) n).mapIso e ≪≫
      ((DerivedCategory.Q.commShiftIso n).app K).symm
  have key : ∀ g : (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj P ⟶ M⟦n⟧,
      e₁.inv ≫ g ≫ e₂.hom = 0 := fun g =>
    DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective (e₁.inv ≫ g ≫ e₂.hom)
      (b - n) (by omega)
  refine ⟨fun g h => (cancel_mono e₂.hom).1 ((cancel_epi e₁.inv).1 ?_)⟩
  rw [key g, key h]

end Affine

/-! ### The induction on quasi-compact opens -/

section Induction

attribute [local instance] preservesFiniteLimits_restrictFunctor

/-- An open of an open subscheme is isomorphic, as a scheme, to its image in the ambient
scheme. -/
def imageOpensIso {X : Scheme.{u}} (W : X.Opens) (U : W.toScheme.Opens) :
    U.toScheme ≅ (W.ι ''ᵁ U).toScheme :=
  (IsOpenImmersion.isoOfRangeEq (W.ι ''ᵁ U).ι (U.ι ≫ W.ι) (by simp [Set.range_comp])).symm

end Induction

end DCAG.DerivedQCoh

end
