/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DerivedStalkModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunction
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DimensionFunctionScheme
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.UniversallyCatenary
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionAtLocalization
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# The stalks of a dualizing complex and its dimension function

Let `K` be a dualizing complex on a locally Noetherian scheme `X`.  Then `X` is universally
catenary, and the function `δ` for which `K_x⟦-δ(x)⟧` is a normalized dualizing complex over
`𝒪_{X,x}` is a dimension function.

On an affine open `U` that contains `x`, the complex `K` is the complex of sheaves of a dualizing
complex `ω` over `Γ(X, U)`, and `K_x` is the localization of `ω` at the prime of `x`.  This reduces
the statement to rings.

## Main definitions

* `DCAG.Duality.restrictStalkModuleNatIso`: the stalks of a restriction along an open immersion.
* `DCAG.Duality.tildeSchemeStalkIso`: the stalk of the sheaf of an `R`-module `M` at `y` is
  `𝒪_{Spec R,y} ⊗ M`.
* `DCAG.Duality.affineGermRingHom`: the localization map `Γ(X, U) → 𝒪_{X,x}`.

## Main results

* `DCAG.Duality.nonempty_derivedStalkOfComplex_iso_extendScalars`: `K_x` is the localization of
  `ω`.
* `DCAG.Duality.associatedShiftFunction_eq_dualizingDimension`: the dimension function of `K` is
  that of `ω`.
* `DCAG.Duality.isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction`: the
  theorem, [Stacks, Tag 0AWF].

## References

* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u w

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Duality

/-! ### Exactness of the stalk module functor -/

/-- The stalk functor preserves finite limits. -/
instance schemeStalkModuleFunctor_preservesFiniteLimits {Z : Scheme.{u}} (z : Z) :
    PreservesFiniteLimits (schemeStalkModuleFunctor z) :=
  have := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits Z.ringCatSheaf z
  let G : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) Z.ringCatSheaf.obj z) ⥤ _ :=
    ModuleCat.restrictScalars.{u} (SemilinearStalk.commStalkIso Z.presheaf z).inv.hom
  have : PreservesLimits G :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (SemilinearStalk.commStalkRingEquiv Z.presheaf z).symm).symm.toAdjunction
        |>.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits G := PreservesLimits.preservesFiniteLimits G
  comp_preservesFiniteLimits (AlgebraicGeometry.SheafOfModules.stalkFunctor Z.ringCatSheaf z) G

/-- The stalk functor preserves finite colimits. -/
instance schemeStalkModuleFunctor_preservesFiniteColimits {Z : Scheme.{u}} (z : Z) :
    PreservesFiniteColimits (schemeStalkModuleFunctor z) :=
  have := AlgebraicGeometry.SheafOfModules.instPreservesFiniteColimitsStalkFunctor Z.ringCatSheaf z
  let G : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) Z.ringCatSheaf.obj z) ⥤ _ :=
    ModuleCat.restrictScalars.{u} (SemilinearStalk.commStalkIso Z.presheaf z).inv.hom
  have : PreservesColimits G :=
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (SemilinearStalk.commStalkRingEquiv Z.presheaf z).symm).toAdjunction
        |>.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits G := PreservesColimits.preservesFiniteColimits G
  comp_preservesFiniteColimits (AlgebraicGeometry.SheafOfModules.stalkFunctor Z.ringCatSheaf z) G

/-- The stalk functor `DCAG.Duality.schemeStalkModuleFunctor`, with source `Z.Modules`. -/
def modulesStalkFunctor {Z : Scheme.{u}} (z : Z) :
    Z.Modules ⥤ ModuleCat.{u} (Z.presheaf.stalk z) :=
  schemeStalkModuleFunctor z

/-- The stalk functor is additive. -/
instance modulesStalkFunctor_additive {Z : Scheme.{u}} (z : Z) :
    (modulesStalkFunctor z).Additive :=
  inferInstanceAs (schemeStalkModuleFunctor z).Additive

/-- The stalk functor preserves finite limits. -/
instance modulesStalkFunctor_preservesFiniteLimits {Z : Scheme.{u}} (z : Z) :
    PreservesFiniteLimits (modulesStalkFunctor z) :=
  inferInstanceAs (PreservesFiniteLimits (schemeStalkModuleFunctor z))

/-- The stalk functor preserves finite colimits. -/
instance modulesStalkFunctor_preservesFiniteColimits {Z : Scheme.{u}} (z : Z) :
    PreservesFiniteColimits (modulesStalkFunctor z) :=
  inferInstanceAs (PreservesFiniteColimits (schemeStalkModuleFunctor z))

section OpenImmersion

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (x : X)

/-- The stalk map of an open immersion `j` takes the germ of a section over `j(W)` to the germ of
the corresponding section over `W`. -/
theorem stalkMap_germ_appIso_inv (W : X.Opens) (hx : x ∈ W) (b : Γ(X, W)) :
    j.stalkMap x (Y.presheaf.germ (j ''ᵁ W) (j x) (by simpa using hx) ((j.appIso W).inv b)) =
      X.presheaf.germ W x hx b := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appIso_inv_app_apply]
  exact X.presheaf.germ_res_apply _ _ _ _

/-- The germ of `a • n` is the product of the germs of `a` and `n`. -/
theorem schemeStalkModuleFunctor_germ_smul {Z : Scheme.{u}} (z : Z) (M : Z.Modules)
    (V : Z.Opens) (hz : z ∈ V) (a : Γ(Z, V)) (n : Γ(M, V)) :
    (show (schemeStalkModuleFunctor z).obj M from
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.val.presheaf V z hz).hom (a • n)) =
      Z.presheaf.germ V z hz a •
        (show (schemeStalkModuleFunctor z).obj M from
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) M.val.presheaf V z hz).hom n) := by
  have h : (SemilinearStalk.commStalkIso Z.presheaf z).inv.hom (Z.presheaf.germ V z hz a) =
      TopCat.Presheaf.germ (C := RingCat.{u}) Z.ringCatSheaf.obj V z hz a := by
    rw [← SemilinearStalk.commStalkRingEquiv_germ Z.presheaf z V hz a]
    exact ConcreteCategory.congr_hom (SemilinearStalk.commStalkIso Z.presheaf z).hom_inv_id _
  refine (PresheafOfModules.germ_ringCat_smul M.val z V hz a n).trans ?_
  exact h ▸ rfl

/-- The stalk at `x` of the restriction of `G` along the open immersion `j` is the stalk of `G` at
`j(x)`, as groups. -/
def restrictStalkAddEquiv (G : Y.Modules) :
    (schemeStalkModuleFunctor x).obj ((Scheme.Modules.restrictFunctor j).obj G) ≃+
      (schemeStalkModuleFunctor (j x)).obj G :=
  ((Scheme.Modules.restrictStalkNatIso j x).app G).addCommGroupIsoToAddEquiv

/-- `restrictStalkAddEquiv` takes the germ of a section over `W` to the germ of the same section
over `j(W)`. -/
theorem restrictStalkAddEquiv_germ (G : Y.Modules) (W : X.Opens) (hx : x ∈ W)
    (t : Γ((Scheme.Modules.restrictFunctor j).obj G, W)) :
    restrictStalkAddEquiv j x G
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          ((Scheme.Modules.restrictFunctor j).obj G).val.presheaf W x hx).hom t) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) G.val.presheaf (j ''ᵁ W) (j x)
        (by simpa using hx)).hom t :=
  ConcreteCategory.congr_hom (Scheme.Modules.germ_restrictStalkNatIso_hom_app j x G hx) t

/-- `restrictStalkAddEquiv` is linear over `𝒪_{Y,j(x)}`. -/
theorem restrictStalkAddEquiv_smul (G : Y.Modules) (s : Y.presheaf.stalk (j x))
    (m : (schemeStalkModuleFunctor x).obj ((Scheme.Modules.restrictFunctor j).obj G)) :
    restrictStalkAddEquiv j x G (j.stalkMap x s • m) = s • restrictStalkAddEquiv j x G m := by
  obtain ⟨W₁, hx₁, b, hb⟩ := X.presheaf.exists_germ_eq (j.stalkMap x s)
  obtain ⟨W₂, hx₂, t, ht⟩ := TopCat.Presheaf.exists_germ_eq
    ((Scheme.Modules.restrictFunctor j).obj G).val.presheaf m
  let W := W₁ ⊓ W₂
  have hx : x ∈ W := ⟨hx₁, hx₂⟩
  let b' : Γ(X, W) := X.presheaf.map (homOfLE inf_le_left : W ⟶ W₁).op b
  let t' : Γ((Scheme.Modules.restrictFunctor j).obj G, W) :=
    ((Scheme.Modules.restrictFunctor j).obj G).val.presheaf.map
      (homOfLE inf_le_right : W ⟶ W₂).op t
  have hb' : X.presheaf.germ W x hx b' = j.stalkMap x s := by
    rw [← hb]
    exact X.presheaf.germ_res_apply _ _ _ _
  have ht' : (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
      ((Scheme.Modules.restrictFunctor j).obj G).val.presheaf W x hx).hom t' = m := by
    rw [← ht]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hs : Y.presheaf.germ (j ''ᵁ W) (j x) (by simpa using hx)
      ((j.appIso W).inv b') = s := by
    apply (ConcreteCategory.bijective_of_isIso (j.stalkMap x)).1
    rw [stalkMap_germ_appIso_inv j x W hx b', hb']
  rw [← hb', ← ht']
  refine (congrArg (restrictStalkAddEquiv j x G)
    (schemeStalkModuleFunctor_germ_smul x _ W hx b' t').symm).trans ?_
  refine (restrictStalkAddEquiv_germ j x G W hx _).trans ?_
  refine Eq.trans ?_ (congrArg (fun r ↦ r • restrictStalkAddEquiv j x G _) hs)
  refine Eq.trans ?_
    (congrArg (fun n ↦ _ • n) (restrictStalkAddEquiv_germ j x G W hx t').symm)
  exact schemeStalkModuleFunctor_germ_smul (j x) G (j ''ᵁ W) _ ((j.appIso W).inv b') t'

/-- The stalk at `x` of the restriction of `G` along the open immersion `j` is the stalk of `G` at
`j(x)`, as modules over `𝒪_{Y,j(x)}`. -/
def restrictStalkModuleIso (G : Y.Modules) :
    (ModuleCat.restrictScalars (j.stalkMap x).hom).obj
      ((schemeStalkModuleFunctor x).obj ((Scheme.Modules.restrictFunctor j).obj G)) ≅
      (schemeStalkModuleFunctor (j x)).obj G :=
  LinearEquiv.toModuleIso (show
    ((ModuleCat.restrictScalars (j.stalkMap x).hom).obj
      ((schemeStalkModuleFunctor x).obj ((Scheme.Modules.restrictFunctor j).obj G))) ≃ₗ[
        Y.presheaf.stalk (j x)] ((schemeStalkModuleFunctor (j x)).obj G) from
    { toAddEquiv := restrictStalkAddEquiv j x G
      map_smul' := restrictStalkAddEquiv_smul j x G })

/-- The isomorphism `restrictStalkModuleIso` is natural in the module. -/
def restrictStalkModuleNatIso :
    Scheme.Modules.restrictFunctor j ⋙ modulesStalkFunctor x ⋙
        ModuleCat.restrictScalars (j.stalkMap x).hom ≅
      modulesStalkFunctor (j x) :=
  NatIso.ofComponents (restrictStalkModuleIso j x) fun {G G'} f ↦ by
    ext m
    exact ConcreteCategory.congr_hom
      ((Scheme.Modules.restrictStalkNatIso j x).hom.naturality f) m

end OpenImmersion

/-! ### Extension of scalars followed by restriction along a ring isomorphism -/

section RingEquiv

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Extension of scalars along the inverse of an isomorphism `e` is restriction of scalars along
`e`. -/
def extendScalarsSymmIsoRestrictScalars (e : S ≃+* T) :
    ModuleCat.extendScalars.{u, u, u} e.symm.toRingHom ≅
      ModuleCat.restrictScalars.{u} e.toRingHom :=
  (ModuleCat.extendRestrictScalarsAdj e.symm.toRingHom).leftAdjointUniq
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).toAdjunction

/-- Extension of scalars along `g` followed by restriction along an isomorphism `e` is extension of
scalars along `e⁻¹ ∘ g`. -/
def extendScalarsCompRestrictScalarsIso (g : R →+* T) (e : S ≃+* T) :
    ModuleCat.extendScalars.{u, u, u} g ⋙ ModuleCat.restrictScalars.{u} e.toRingHom ≅
      ModuleCat.extendScalars.{u, u, u} (e.symm.toRingHom.comp g) :=
  Functor.isoWhiskerLeft _ (extendScalarsSymmIsoRestrictScalars e).symm ≪≫
    (ModuleCat.extendScalarsComp g e.symm.toRingHom).symm

end RingEquiv

/-! ### The stalk of an associated sheaf on an affine scheme -/

section TildeStalk

variable (R : CommRingCat.{u}) (y : Spec R)

/-- The germ map `R → 𝒪_{Spec R,y}`. -/
def specGermRingHom : R →+* (Spec R).presheaf.stalk y :=
  letI := DCAG.RingedSpace.structureStalkCommRing (Spec R).toRingedSpace y
  (SemilinearStalk.commStalkRingEquiv (Spec R).presheaf y).toRingHom.comp
    (DCAG.TildeStalk.specStalkRingHom R y)

/-- The stalk at `y` of the sheaf of an `R`-module `M` is `𝒪_{Spec R,y} ⊗_R M`, naturally in `M`.
-/
def tildeSchemeStalkIso :
    tilde.functor R ⋙ modulesStalkFunctor y ≅
      ModuleCat.extendScalars.{u, u, u} (specGermRingHom R y) :=
  letI := DCAG.RingedSpace.structureStalkCommRing (Spec R).toRingedSpace y
  Functor.isoWhiskerRight (DCAG.TildeStalk.tildeStalkFunctorIso R y)
      (ModuleCat.restrictScalars.{u}
        (SemilinearStalk.commStalkRingEquiv (Spec R).presheaf y).symm.toRingHom) ≪≫
    extendScalarsCompRestrictScalarsIso (DCAG.TildeStalk.specStalkRingHom R y)
      (SemilinearStalk.commStalkRingEquiv (Spec R).presheaf y).symm

/-- `specGermRingHom` is the structure map of the `R`-algebra `𝒪_{Spec R,y}`. -/
theorem specGermRingHom_eq :
    letI : Algebra R ((Spec R).presheaf.stalk y) := StructureSheaf.stalkAlgebra R y
    specGermRingHom R y = algebraMap R ((Spec R).presheaf.stalk y) := by
  ext r
  exact SemilinearStalk.commStalkRingEquiv_germ (Spec R).presheaf y ⊤ trivial _

end TildeStalk

/-! ### The stalk of the sheaf associated to a module over an affine open -/

section AffineOpen

/-- The stalk map of an open immersion, as an isomorphism. -/
def stalkIsoOfIsOpenImmersion {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f] (y : Y) :
    Z.presheaf.stalk (f y) ≅ Y.presheaf.stalk y :=
  asIso (f.stalkMap y)

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)

/-- The stalk map `𝒪_{X,x} → 𝒪_{U,x}` of the inclusion of `U`. -/
def affineStalkMap : X.presheaf.stalk x ⟶ U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme) :=
  U.ι.stalkMap (⟨x, hx⟩ : U.toScheme)

/-- The stalk at `x` of the restriction of a module to `U` is its stalk at `x`, over `𝒪_{X,x}`. -/
def affineRestrictStalkNatIso :
    Scheme.Modules.restrictFunctor U.ι ⋙ modulesStalkFunctor (⟨x, hx⟩ : U.toScheme) ⋙
        ModuleCat.restrictScalars.{u} (affineStalkMap x hx).hom ≅
      modulesStalkFunctor x :=
  restrictStalkModuleNatIso U.ι (⟨x, hx⟩ : U.toScheme)

/-- The local ring of `X` at a point `x` of the affine open `U` is that of `Spec Γ(X, U)` at the
prime of `x`. -/
def affineStalkRingEquiv :
    X.presheaf.stalk x ≃+* (Spec Γ(X, U)).presheaf.stalk (hU.primeIdealOf (⟨x, hx⟩ : U)) :=
  (stalkIsoOfIsOpenImmersion U.ι (⟨x, hx⟩ : U) ≪≫
    (stalkIsoOfIsOpenImmersion hU.isoSpec.hom (⟨x, hx⟩ : U)).symm).commRingCatIsoToRingEquiv

/-- The stalk map of the inclusion of `U` at `x` is `affineStalkRingEquiv` followed by the stalk
map of `U ≅ Spec Γ(X, U)`. -/
theorem stalkMap_isoSpec_comp_affineStalkRingEquiv :
    (U.ι.stalkMap (⟨x, hx⟩ : U)).hom =
      (hU.isoSpec.hom.stalkMap (⟨x, hx⟩ : U)).hom.comp
        (affineStalkRingEquiv hU x hx).toRingHom := by
  ext b
  exact (ConcreteCategory.congr_hom (stalkIsoOfIsOpenImmersion hU.isoSpec.hom
    (⟨x, hx⟩ : U)).inv_hom_id (U.ι.stalkMap (⟨x, hx⟩ : U) b)).symm

/-- The localization map `Γ(X, U) → 𝒪_{X,x}` for a point `x` of the affine open `U`. -/
def affineGermRingHom : Γ(X, U) →+* X.presheaf.stalk x :=
  (affineStalkRingEquiv hU x hx).symm.toRingHom.comp
    (specGermRingHom Γ(X, U) (hU.primeIdealOf (⟨x, hx⟩ : U)))

/-- `𝒪_{X,x}` is the localization of `Γ(X, U)` at the prime of `x`. -/
theorem isLocalization_affineGermRingHom :
    letI := (affineGermRingHom hU x hx).toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf (⟨x, hx⟩ : U)).asIdeal := by
  let := (affineGermRingHom hU x hx).toAlgebra
  let y := hU.primeIdealOf (⟨x, hx⟩ : U)
  let : Algebra Γ(X, U) ((Spec Γ(X, U)).presheaf.stalk y) := StructureSheaf.stalkAlgebra _ y
  have : IsLocalization.AtPrime ((Spec Γ(X, U)).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ y
  let e : (Spec Γ(X, U)).presheaf.stalk y ≃ₐ[Γ(X, U)] X.presheaf.stalk x :=
    { (affineStalkRingEquiv hU x hx).symm with
      commutes' := fun a ↦ by
        change (affineStalkRingEquiv hU x hx).symm (algebraMap _ _ a) =
          (affineStalkRingEquiv hU x hx).symm (specGermRingHom Γ(X, U) y a)
        exact congrArg _ (DFunLike.congr_fun (specGermRingHom_eq Γ(X, U) y) a).symm }
  exact IsLocalization.isLocalization_of_algEquiv y.asIdeal.primeCompl e

/-- The stalk at `x` of the sheaf on the affine open `U` of a `Γ(X, U)`-module `M` is `𝒪_{X,x} ⊗
M`, naturally in `M`. -/
def affineStalkNatIso :
    tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom ⋙
        modulesStalkFunctor (⟨x, hx⟩ : U.toScheme) ⋙
          ModuleCat.restrictScalars.{u} (affineStalkMap x hx).hom ≅
      ModuleCat.extendScalars.{u, u, u} (affineGermRingHom hU x hx) := by
  let xU : U.toScheme := ⟨x, hx⟩
  let θ := affineStalkRingEquiv hU x hx
  change (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom ⋙
      modulesStalkFunctor xU) ⋙ ModuleCat.restrictScalars.{u} (U.ι.stalkMap xU).hom ≅ _
  refine Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsComp' θ.toRingHom
    (hU.isoSpec.hom.stalkMap xU).hom (U.ι.stalkMap xU).hom
    (stalkMap_isoSpec_comp_affineStalkRingEquiv hU x hx)) ≪≫ ?_
  change (tilde.functor Γ(X, U) ⋙ (Scheme.Modules.restrictFunctor hU.isoSpec.hom ⋙
      modulesStalkFunctor xU ⋙ ModuleCat.restrictScalars.{u}
        (hU.isoSpec.hom.stalkMap xU).hom)) ⋙ ModuleCat.restrictScalars.{u} θ.toRingHom ≅ _
  refine Functor.isoWhiskerRight (Functor.isoWhiskerLeft (tilde.functor Γ(X, U))
    (restrictStalkModuleNatIso hU.isoSpec.hom xU)) _ ≪≫ ?_
  refine Functor.isoWhiskerRight (tildeSchemeStalkIso Γ(X, U) (hU.primeIdealOf ⟨x, hx⟩)) _ ≪≫ ?_
  exact extendScalarsCompRestrictScalarsIso (specGermRingHom Γ(X, U) (hU.primeIdealOf ⟨x, hx⟩)) θ

/-- Extension of scalars along `affineGermRingHom` preserves finite limits. -/
private theorem preservesFiniteLimits_extendScalars_affineGermRingHom {X : Scheme.{u}}
    {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    letI := (affineGermRingHom hU x hx).toAlgebra
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (affineGermRingHom hU x hx)) := by
  let := (affineGermRingHom hU x hx).toAlgebra
  have := isLocalization_affineGermRingHom hU x hx
  exact ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl))

end AffineOpen

/-! ### The stalks of a dualizing complex -/

section DerivedStalk

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

open DCAG.DerivedCategoryComparisons in
/-- Let `E` represent `K`, and let `ω` over `Γ(X, U)` give `K` on the affine open `U`.  The stalk
of `E` at `x` in `U` is `𝒪_{X,x} ⊗ ω`. -/
theorem nonempty_derivedStalkOfComplex_iso_extendScalars {K : DerivedCategory X.Modules}
    (E : CochainComplex X.Modules ℤ) (hE : Nonempty (DerivedCategory.Q.obj E ≅ K))
    {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (ω : DerivedCategory (ModuleCat.{u} Γ(X, U)))
    (hω : Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)) :
    letI := (affineGermRingHom hU x hx).toAlgebra
    letI : PreservesFiniteLimits
        (ModuleCat.extendScalars.{u, u, u} (affineGermRingHom hU x hx)) :=
      haveI := isLocalization_affineGermRingHom hU x hx
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat
        (RingHom.flat_algebraMap_iff.mpr
          (IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl))
    Nonempty (derivedStalkOfComplex x E ≅
      (ModuleCat.extendScalars.{u, u, u}
        (affineGermRingHom hU x hx)).mapDerivedCategory.obj ω) := by
  let := (affineGermRingHom hU x hx).toAlgebra
  have := preservesFiniteLimits_extendScalars_affineGermRingHom hU x hx
  let xU : U.toScheme := ⟨x, hx⟩
  have hG := mapDerivedCategoryCompIso (Scheme.Modules.restrictFunctor U.ι)
    (modulesStalkFunctor xU ⋙ ModuleCat.restrictScalars.{u} (affineStalkMap x hx).hom)
  have hT := mapDerivedCategoryCompIso
    (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom)
    (modulesStalkFunctor xU ⋙ ModuleCat.restrictScalars.{u} (affineStalkMap x hx).hom)
  have hN := mapDerivedCategoryIsoOfNatIso
    ((tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) ⋙
      (modulesStalkFunctor xU ⋙ ModuleCat.restrictScalars.{u} (affineStalkMap x hx).hom))
    (ModuleCat.extendScalars.{u, u, u} (affineGermRingHom hU x hx))
    (affineStalkNatIso hU x hx)
  have hS := mapDerivedCategoryIsoOfNatIso
    (Scheme.Modules.restrictFunctor U.ι ⋙
      (modulesStalkFunctor xU ⋙ ModuleCat.restrictScalars.{u} (affineStalkMap x hx).hom))
    (modulesStalkFunctor x) (affineRestrictStalkNatIso x hx)
  exact ⟨((modulesStalkFunctor x).mapDerivedCategoryFactors.app E).symm ≪≫
    (modulesStalkFunctor x).mapDerivedCategory.mapIso hE.some ≪≫ hS.symm.app K ≪≫ hG.app K ≪≫
    (modulesStalkFunctor xU ⋙
      ModuleCat.restrictScalars.{u} (affineStalkMap x hx).hom).mapDerivedCategory.mapIso hω.some ≪≫
    (hT.app ω).symm ≪≫ hN.app ω⟩

/-- Let `E` represent `K`, and let the dualizing complex `ω` over `Γ(X, U)` give `K` on the affine
open `U`.  For `x` in `U`, the shift `E_x⟦-n⟧` is a normalized dualizing complex if and only if `n`
is the value of the dimension function of `ω` at the prime of `x`. -/
theorem isNormalizedDualizingComplex_derivedStalkOfComplex_shift_iff [IsLocallyNoetherian X]
    {K : DerivedCategory X.Modules}
    (E : CochainComplex X.Modules ℤ) (hE : Nonempty (DerivedCategory.Q.obj E ≅ K))
    {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (ω : DerivedCategory (ModuleCat.{u} Γ(X, U))) (hω : IsDualizingModelOn K hU ω) (n : ℤ) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    Dualizing.IsNormalizedDualizingComplex.{u, u} (A := X.presheaf.stalk x)
        ((derivedStalkOfComplex x E)⟦-n⟧) ↔
      n = Dualizing.dualizingDimension.{u, u} ω (hU.primeIdealOf ⟨x, hx⟩) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := (affineGermRingHom hU x hx).toAlgebra
  have := isLocalization_affineGermRingHom hU x hx
  have := preservesFiniteLimits_extendScalars_affineGermRingHom hU x hx
  obtain ⟨e⟩ := nonempty_derivedStalkOfComplex_iso_extendScalars E hE hU x hx ω hω.2
  rw [Dualizing.isNormalizedDualizingComplex_congr.{u, u}
    ((shiftFunctor (DerivedCategory (ModuleCat.{u} (X.presheaf.stalk x))) (-n)).mapIso e)]
  exact Dualizing.isNormalizedDualizingComplex_extendScalars_iff_eq_dualizingDimension ω hω.1
    (hU.primeIdealOf ⟨x, hx⟩) (X.presheaf.stalk x) n

/-- Let the dualizing complex `ω` over `Γ(X, U)` give `K` on the affine open `U`.  The dimension
function of `K` at `x` in `U` is that of `ω` at the prime of `x`. -/
theorem associatedShiftFunction_eq_dualizingDimension [IsLocallyNoetherian X]
    {K : DerivedCategory X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (ω : DerivedCategory (ModuleCat.{u} Γ(X, U))) (hω : IsDualizingModelOn K hU ω)
    (x : X) (hx : x ∈ U) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    associatedShiftFunction K x =
      Dualizing.dualizingDimension.{u, u} ω (hU.primeIdealOf ⟨x, hx⟩) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hset : {n : ℤ | ∃ E : CochainComplex X.Modules ℤ,
      Nonempty (DerivedCategory.Q.obj E ≅ K) ∧
        Dualizing.IsNormalizedDualizingComplex (A := X.presheaf.stalk x)
          ((derivedStalkOfComplex x E)⟦-n⟧)} =
      {Dualizing.dualizingDimension.{u, u} ω (hU.primeIdealOf ⟨x, hx⟩)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨E, hE, hn⟩ ↦
      (isNormalizedDualizingComplex_derivedStalkOfComplex_shift_iff E hE hU x hx ω hω n).mp hn,
      fun hn ↦ ⟨DerivedCategory.Q.objPreimage K, ⟨DerivedCategory.Q.objObjPreimageIso K⟩,
        (isNormalizedDualizingComplex_derivedStalkOfComplex_shift_iff _
          ⟨DerivedCategory.Q.objObjPreimageIso K⟩ hU x hx ω hω n).mpr hn⟩⟩
  change sInf _ = _
  rw [hset, csInf_singleton]

/-- Every point has an affine neighbourhood `U` on which a dualizing complex over `Γ(X, U)` gives
`K`. -/
private theorem exists_isDualizingModelOn_of_mem [IsLocallyNoetherian X]
    {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K) (x : X) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), IsDualizingModelOn K hU ω := by
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨ω, hω, he⟩ := hK U hU
  exact ⟨U, hU, hxU, ω, hω, he⟩

/-- The dimension function of a dualizing complex `K` is on affine opens that of dualizing
complexes over the rings of sections. -/
theorem isDualizingDimensionFunction_associatedShiftFunction [IsLocallyNoetherian X]
    {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K) :
    IsDualizingDimensionFunction K (associatedShiftFunction K) := by
  intro x
  obtain ⟨U, hU, hxU, ω, hω⟩ := exists_isDualizingModelOn_of_mem hK x
  exact ⟨U, hU, hxU, ω, hω, fun y ↦ associatedShiftFunction_eq_dualizingDimension hU ω hω y.1 y.2⟩

/-- **Stacks Project, Tag 0AWF.** Let `K` be a dualizing complex on a locally Noetherian scheme
`X`.  Then `X` is universally catenary, and the function `δ` for which `K_x⟦-δ(x)⟧` is a normalized
dualizing complex over `𝒪_{X,x}` is a dimension function.  Here `K_x` is the stalk at `x` of any
complex `E` that represents `K`. -/
@[stacks 0AWF]
theorem isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction
    [IsLocallyNoetherian X] {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K) :
    AlgebraicGeometry.Scheme.IsUniversallyCatenary X ∧
      (∀ (x : X) (E : CochainComplex X.Modules ℤ), Nonempty (DerivedCategory.Q.obj E ≅ K) →
        ∀ n : ℤ, Dualizing.IsNormalizedDualizingComplex.{u, u} (A := X.presheaf.stalk x)
            ((derivedStalkOfComplex x E)⟦-n⟧) ↔ n = associatedShiftFunction K x) ∧
      ∃ d : TopologicalSpace.DimensionFunction X, ∀ x : X, d x = associatedShiftFunction K x := by
  refine ⟨isUniversallyCatenary_of_isDualizingComplex hK, fun x E hE n ↦ ?_,
    exists_dimensionFunction_of_isDualizingDimensionFunction K _
      (isDualizingDimensionFunction_associatedShiftFunction hK)⟩
  obtain ⟨U, hU, hxU, ω, hω⟩ := exists_isDualizingModelOn_of_mem hK x
  rw [associatedShiftFunction_eq_dualizingDimension hU ω hω x hxU]
  exact isNormalizedDualizingComplex_derivedStalkOfComplex_shift_iff E hE hU x hxU ω hω n

end DerivedStalk

end DCAG.Duality
