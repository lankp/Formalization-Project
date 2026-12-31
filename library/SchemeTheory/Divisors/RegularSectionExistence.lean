/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Meromorphic/RegularSectionExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.GenericPointSheaf.Sections
public import SchemeTheory.Divisors.NoEmbeddedPoints
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Globalization

/-!
# Existence of regular meromorphic sections

Let `X` be a scheme and `L` an invertible sheaf of `𝒪_X`-modules. A meromorphic section of `L` is a
global section of `K_X(L)`, and it is *regular* when multiplication by it is a monomorphism
`K_X ⟶ K_X(L)`. If the weakly associated points of `X` are generic points of irreducible components
and every quasi-compact open has finitely many irreducible components, then `L` has a regular
meromorphic section. This applies to a locally Noetherian scheme without embedded points
([Stacks, Tag 02OZ]).

## Main results

* `AlgebraicGeometry.exists_isRegularMeromorphicSection`
* `AlgebraicGeometry.exists_isRegularMeromorphicSection_of_hasNoEmbeddedPoints`: an invertible sheaf
  of modules on a locally Noetherian scheme without embedded points has a regular meromorphic
  section
* `AlgebraicGeometry.nonempty_unit_iso_meromorphicSectionSheaf`
* `AlgebraicGeometry.isIso_genericPointComparisonKPi`
* `AlgebraicGeometry.unitIsoMeromorphicSectionSheafUnit`: extension of scalars along `𝒪_X ⟶ K_X`
  takes the structure sheaf to the structure sheaf: `K_X(𝒪_X) ≅ K_X` as sheaves of `K_X`-modules
* `AlgebraicGeometry.nonempty_pullback_fromSpecStalk_iso_unit_of_isInvertible`: an invertible sheaf
  of modules pulls back to a trivial one on the spectrum of a local ring of the scheme

## References

* [Stacks Project, Tag 02OZ](https://stacks.math.columbia.edu/tag/02OZ)
* [Stacks Project, Tag 0EMI](https://stacks.math.columbia.edu/tag/0EMI)
* [Stacks Project, Tag 0EMF](https://stacks.math.columbia.edu/tag/0EMF)
* [Stacks Project, Tag 0EMH](https://stacks.math.columbia.edu/tag/0EMH)
* [Stacks Project, Tag 02OX](https://stacks.math.columbia.edu/tag/02OX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe v₁ v₂ u₁ u₂ w u

noncomputable section

namespace CategoryTheory.Limits

/-- Let `G` be a functor for which the comparison of the image of a product with the product of the
images is an isomorphism. Then `G` sends a morphism into the product to an isomorphism if the
morphism into the product of the images, with components identified by `e`, is one. -/
theorem isIso_map_piLift_of_isIso_piLift {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (G : C ⥤ D) {J : Type w} {A : C} {f : J → C} (g : ∀ j, A ⟶ f j)
    [HasProduct f] [HasProductsOfShape J D]
    {h : J → D} (e : ∀ j, G.obj (f j) ≅ h j) (q : ∀ j, G.obj A ⟶ h j)
    (hq : ∀ j, q j = G.map (g j) ≫ (e j).hom)
    (hpc : IsIso (piComparison G f)) (hql : IsIso (Pi.lift q)) :
    IsIso (G.map (Pi.lift g)) := by
  have := hpc
  have := hql
  have key : G.map (Pi.lift g) ≫ (piComparison G f ≫ (Pi.mapIso e).hom) = Pi.lift q := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Category.assoc, Category.assoc, Pi.mapIso_hom_π,
      ← Category.assoc (piComparison G f), piComparison_comp_π, ← Category.assoc,
      ← G.map_comp, Pi.lift_comp_π, Pi.lift_comp_π, hq]
  have h2 : IsIso (G.map (Pi.lift g) ≫ (piComparison G f ≫ (Pi.mapIso e).hom)) := by
    rw [key]; infer_instance
  exact IsIso.of_isIso_comp_right (G.map (Pi.lift g)) (piComparison G f ≫ (Pi.mapIso e).hom)

end CategoryTheory.Limits

namespace AlgebraicGeometry

/-- The structure sheaf of `X`, as a sheaf of rings. -/
local notation "𝓡" X:max =>
  DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X) (Scheme.sheaf X)

/-- The sheaf `K_X` of meromorphic functions on `X`, as a sheaf of rings. -/
local notation "𝓚" X:max =>
  DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
    (Scheme.totalQuotientSheaf X)

/-! ### Restriction of scalars along `𝒪_X ⟶ K_X` reflects isomorphisms -/

/-- Restriction of scalars along `𝒪_X ⟶ K_X` reflects isomorphisms. -/
theorem isIso_of_isIso_restrictScalars_toTotalQuotientRingSheaf {X : Scheme.{u}}
    {M N : SheafOfModules.{u} (𝓚 X)} (f : M ⟶ N)
    (h : IsIso ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map f)) :
    IsIso f :=
  have h' : IsIso ((SheafOfModules.toSheaf (𝓚 X)).map f) :=
    show IsIso ((SheafOfModules.toSheaf (𝓡 X)).map
        ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map f)) from inferInstance
  (isIso_iff_of_reflects_iso f (SheafOfModules.toSheaf _)).mp h'

/-! ### The generic-point decomposition, `K_X`-linearly -/

variable {X : Scheme.{u}}

/-- The product of the generic-point contributions exists. -/
instance hasProduct_genericPointStalkKModule (F : X.Modules) :
    HasProduct fun η : genericPoints X ↦ genericPointStalkKModule F η :=
  (SheafOfModules.hasLimitsOfShape _ _).has_limit _

/-- The comparison from `K_X(F)` to the product of the generic-point contributions, as a
morphism of sheaves of `K_X`-modules. -/
def genericPointComparisonKPi (F : X.Modules) :
    meromorphicSectionSheaf X.sheaf F ⟶
      ∏ᶜ fun η : genericPoints X ↦ genericPointStalkKModule F η :=
  Pi.lift fun η ↦ genericPointComparisonKSheaf F η

/-- Let the weakly associated points of `X` be generic and let every quasi-compact open have
finitely many irreducible components. The comparison of the sheaf of meromorphic sections of a
quasi-coherent module with the product over the generic points is an isomorphism of `K_X`-modules
([Stacks, Tag 0EMF (2)]). -/
theorem isIso_genericPointComparisonKPi
    (hass : DCAG.Divisors.schemeWeaklyAssociatedPoints X ⊆ genericPoints X)
    (hfinite : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    (F : X.Modules) [F.IsQuasicoherent] : IsIso (genericPointComparisonKPi F) := by
  have hpres : PreservesLimitsOfShape (Discrete (genericPoints X))
      (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)) :=
    ((totalQuotientChangeOfRingsAdjunction X).rightAdjoint_preservesLimits).preservesLimitsOfShape
  have hlift : IsIso (Pi.lift fun η : genericPoints X ↦ genericPointComparison F η) :=
    isIso_genericPointComparisonPi hass hfinite F
  exact isIso_of_isIso_restrictScalars_toTotalQuotientRingSheaf _
    (isIso_map_piLift_of_isIso_piLift
      (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X))
      (fun η : genericPoints X ↦ genericPointComparisonKSheaf F η)
      (fun η ↦ eqToIso (restrictScalars_genericPointStalkKModule F η))
      (fun η ↦ genericPointComparison F η) (fun η ↦ rfl) inferInstance hlift)

/-! ### Extension of scalars takes the structure sheaf to the structure sheaf -/

variable (X) in
/-- The section `1` of `K_X`, read as a section of `K_X` as a sheaf of modules over itself. -/
def kOne : (SheafOfModules.unit (𝓚 X)).sections :=
  (SheafOfModules.unit (𝓚 X)).unitHomEquiv (𝟙 _)

variable (X) in
/-- The canonical `𝒪_X`-linear map `𝒪_X ⟶ K_X`, as a morphism of sheaves of modules. -/
def toKUnit : SheafOfModules.unit X.ringCatSheaf ⟶
    (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj (SheafOfModules.unit (𝓚 X)) :=
  ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
    (SheafOfModules.unit (𝓚 X))).unitHomEquiv.symm (kOne X)

variable (X) in
/-- The comparison `K_X(𝒪_X) ⟶ K_X`: the transpose, along extension of scalars, of the
canonical map `𝒪_X ⟶ K_X`. -/
def meromorphicUnitToUnit :
    meromorphicSectionSheaf X.sheaf (SheafOfModules.unit X.ringCatSheaf) ⟶
      SheafOfModules.unit (𝓚 X) :=
  ((totalQuotientChangeOfRingsAdjunction X).homEquiv (SheafOfModules.unit X.ringCatSheaf) _).symm
    (toKUnit X)

variable (X) in
/-- The section of `K_X(𝒪_X)` given by the unit of extension of scalars at the structure
sheaf. -/
def meromorphicUnitSection :
    (meromorphicSectionSheaf X.sheaf (SheafOfModules.unit X.ringCatSheaf)).sections :=
  ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
    (meromorphicSectionSheaf X.sheaf (SheafOfModules.unit X.ringCatSheaf))).unitHomEquiv
      ((totalQuotientChangeOfRingsAdjunction X).unit.app (SheafOfModules.unit X.ringCatSheaf))

variable (X) in
/-- The comparison `K_X ⟶ K_X(𝒪_X)`: multiplication by the canonical section. -/
def unitToMeromorphicUnit :
    SheafOfModules.unit (𝓚 X) ⟶
      meromorphicSectionSheaf X.sheaf (SheafOfModules.unit X.ringCatSheaf) :=
  (meromorphicSectionSheaf X.sheaf (SheafOfModules.unit X.ringCatSheaf)).unitHomEquiv.symm
    (meromorphicUnitSection X)

variable (X) in
/-- The unit of extension of scalars, composed with the transpose of the canonical map
`𝒪_X ⟶ K_X`, is the canonical map. -/
theorem unit_comp_meromorphicUnitToUnit :
    (totalQuotientChangeOfRingsAdjunction X).unit.app (SheafOfModules.unit X.ringCatSheaf) ≫
        (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map
          (meromorphicUnitToUnit X) = toKUnit X :=
  (Adjunction.homEquiv_unit (adj := totalQuotientChangeOfRingsAdjunction X)
    (f := meromorphicUnitToUnit X)).symm.trans (Equiv.apply_symm_apply _ (toKUnit X))

variable (X) in
/-- The comparison `K_X ⟶ K_X(𝒪_X)` followed by `K_X(𝒪_X) ⟶ K_X` is the identity of `K_X`. -/
theorem unitToMeromorphicUnit_comp_meromorphicUnitToUnit :
    unitToMeromorphicUnit X ≫ meromorphicUnitToUnit X = 𝟙 _ := by
  refine (SheafOfModules.unit (𝓚 X)).unitHomEquiv.injective ?_
  rw [SheafOfModules.unitHomEquiv_comp_apply, unitToMeromorphicUnit, Equiv.apply_symm_apply,
    meromorphicUnitSection]
  change ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
      (SheafOfModules.unit (𝓚 X))).unitHomEquiv
        ((totalQuotientChangeOfRingsAdjunction X).unit.app (SheafOfModules.unit X.ringCatSheaf) ≫
          (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map
            (meromorphicUnitToUnit X)) = _
  exact (congrArg (fun t ↦ ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
      (SheafOfModules.unit (𝓚 X))).unitHomEquiv t)
    (unit_comp_meromorphicUnitToUnit X)).trans (Equiv.apply_symm_apply _ (kOne X))

variable (X) in
/-- The canonical map `𝒪_X ⟶ K_X` followed by `K_X ⟶ K_X(𝒪_X)` is the unit of extension of
scalars. -/
theorem toKUnit_comp_unitToMeromorphicUnit :
    toKUnit X ≫ (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map
        (unitToMeromorphicUnit X) =
      (totalQuotientChangeOfRingsAdjunction X).unit.app (SheafOfModules.unit X.ringCatSheaf) := by
  have h2 : SheafOfModules.sectionsMap
        ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map
          (unitToMeromorphicUnit X)) (kOne X) = meromorphicUnitSection X :=
    (SheafOfModules.unitHomEquiv_comp_apply (𝟙 _) (unitToMeromorphicUnit X)).symm.trans
      ((congrArg (fun t ↦ (meromorphicSectionSheaf X.sheaf
          (SheafOfModules.unit X.ringCatSheaf)).unitHomEquiv t)
        (Category.id_comp (unitToMeromorphicUnit X))).trans
          (Equiv.apply_symm_apply _ (meromorphicUnitSection X)))
  exact (SheafOfModules.unitHomEquiv_symm_comp
      (M := (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
        (SheafOfModules.unit (𝓚 X))) (kOne X)
      ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map
        (unitToMeromorphicUnit X))).trans
      ((congrArg (fun t ↦ ((SheafOfModules.restrictScalars
          (toTotalQuotientRingSheaf X)).obj (meromorphicSectionSheaf X.sheaf
            (SheafOfModules.unit X.ringCatSheaf))).unitHomEquiv.symm t) h2).trans
        (Equiv.symm_apply_apply _ _))

variable (X) in
/-- The comparison `K_X(𝒪_X) ⟶ K_X` followed by `K_X ⟶ K_X(𝒪_X)` is the identity of
`K_X(𝒪_X)`. -/
theorem meromorphicUnitToUnit_comp_unitToMeromorphicUnit :
    meromorphicUnitToUnit X ≫ unitToMeromorphicUnit X = 𝟙 _ := by
  refine ((totalQuotientChangeOfRingsAdjunction X).homEquiv
    (SheafOfModules.unit X.ringCatSheaf)
    (meromorphicSectionSheaf X.sheaf (SheafOfModules.unit X.ringCatSheaf))).injective ?_
  refine (Adjunction.homEquiv_unit (adj := totalQuotientChangeOfRingsAdjunction X)
    (f := meromorphicUnitToUnit X ≫ unitToMeromorphicUnit X)).trans ?_
  refine Eq.trans ?_ (Adjunction.homEquiv_unit
    (adj := totalQuotientChangeOfRingsAdjunction X)
    (f := 𝟙 (meromorphicSectionSheaf X.sheaf (SheafOfModules.unit X.ringCatSheaf)))).symm
  refine (congrArg (fun t ↦ (totalQuotientChangeOfRingsAdjunction X).unit.app
      (SheafOfModules.unit X.ringCatSheaf) ≫ t)
    ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map_comp
      (meromorphicUnitToUnit X) (unitToMeromorphicUnit X))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((congrArg (fun t ↦ t ≫ (SheafOfModules.restrictScalars
      (toTotalQuotientRingSheaf X)).map (unitToMeromorphicUnit X))
    (unit_comp_meromorphicUnitToUnit X)).trans
      (toKUnit_comp_unitToMeromorphicUnit X)).trans ?_
  exact (Category.comp_id _).symm.trans (congrArg (fun t ↦
    (totalQuotientChangeOfRingsAdjunction X).unit.app
      (SheafOfModules.unit X.ringCatSheaf) ≫ t)
    ((SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map_id _).symm)

variable (X) in
/-- Extension of scalars along `𝒪_X ⟶ K_X` takes the structure sheaf to the structure sheaf:
`K_X(𝒪_X) ≅ K_X` as sheaves of `K_X`-modules. -/
def unitIsoMeromorphicSectionSheafUnit :
    SheafOfModules.unit (𝓚 X) ≅
      meromorphicSectionSheaf X.sheaf (SheafOfModules.unit X.ringCatSheaf) where
  hom := unitToMeromorphicUnit X
  inv := meromorphicUnitToUnit X
  hom_inv_id := unitToMeromorphicUnit_comp_meromorphicUnitToUnit X
  inv_hom_id := meromorphicUnitToUnit_comp_unitToMeromorphicUnit X

/-! ### Trivialising an invertible module at a generic point -/

/-- An invertible sheaf of modules on the spectrum of a local ring is trivial. -/
@[sga "1 XI 6.5" "local-ring example"]
theorem nonempty_iso_unit_of_isInvertible_spec_isLocalRing (R : Type u) [CommRing R]
    [IsLocalRing R] (M : (Spec (CommRingCat.of R)).Modules)
    [DCAG.SheafOfModules.IsInvertible (Spec (CommRingCat.of R)).presheaf
      (Spec (CommRingCat.of R)).ringCatSheaf.2 M] :
    Nonempty (M ≅ SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf) :=
  have : DCAG.SheafOfModules.IsInvertible (Spec (CommRingCat.of R)).presheaf
      (Spec (CommRingCat.of R)).ringCatSheaf.2 M := ‹_›
  DCAG.PicardUFD.isTrivial_of_isInvertible_spec R M

/-- An invertible sheaf of modules pulls back to a trivial one on the spectrum of a local ring of
the scheme. -/
theorem nonempty_pullback_fromSpecStalk_iso_unit_of_isInvertible (X : Scheme.{u})
    (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : X) :
    Nonempty ((Scheme.Modules.pullback (X.fromSpecStalk x)).obj L ≅
      SheafOfModules.unit (Spec (X.presheaf.stalk x)).ringCatSheaf) :=
  have : DCAG.SheafOfModules.IsInvertible
      (Spec (X.presheaf.stalk x)).presheaf (Spec (X.presheaf.stalk x)).ringCatSheaf.2
      ((Scheme.Modules.pullback (X.fromSpecStalk x)).obj L) :=
    DCAG.RingedSpace.algebraicGeometryIsInvertible_modulePullback
      (X.fromSpecStalk x).toLRSHom.toShHom L
  nonempty_iso_unit_of_isInvertible_spec_isLocalRing (ToType (X.presheaf.stalk x)) _

/-- The generic-point contribution of an invertible sheaf of modules is the generic-point
contribution of the structure sheaf. -/
theorem nonempty_genericPointStalkKModule_iso_unit (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (η : genericPoints X) :
    Nonempty (genericPointStalkKModule (SheafOfModules.unit X.ringCatSheaf) η ≅
      genericPointStalkKModule L η) :=
  ⟨(SheafOfModules.pushforward (toStalkSpecPushforwardRingCatSheafHom η)).mapIso
    ((Scheme.Modules.pullbackUnitIso (X.fromSpecStalk η.1)) ≪≫
      (nonempty_pullback_fromSpecStalk_iso_unit_of_isInvertible X L η.1).some.symm)⟩

/-! ### Existence of a regular meromorphic section -/

/-- A meromorphic section whose induced map from the sheaf of meromorphic functions is an
isomorphism is regular. -/
theorem isRegularMeromorphicSection_of_isIso {T : TopCat.{u}}
    (O : TopCat.Sheaf CommRingCat.{u} T)
    (L : SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf (C := Opens T)
      (J := Opens.grothendieckTopology T) O))
    (s : MeromorphicSection O L)
    (h : IsIso ((meromorphicSectionSheaf O L).unitHomEquiv.symm s)) :
    IsRegularMeromorphicSection O L s :=
  @IsIso.mono_of_iso _ _ _ _ _ h

/-- An isomorphism `K_X ≅ K_X(L)` of sheaves of `K_X`-modules produces a regular meromorphic section
of `L`: the section it corresponds to under `SheafOfModules.unitHomEquiv` induces that isomorphism,
and an isomorphism is a monomorphism. -/
theorem exists_isRegularMeromorphicSection_of_nonempty_iso {T : TopCat.{u}}
    (O : TopCat.Sheaf CommRingCat.{u} T)
    (L : SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf (C := Opens T)
      (J := Opens.grothendieckTopology T) O))
    (h : Nonempty (SheafOfModules.unit (DCAG.Sheaves.Differentials.ringSheaf (C := Opens T)
        (J := Opens.grothendieckTopology T) (totalQuotientSheaf (X := T) O)) ≅
      meromorphicSectionSheaf O L)) :
    ∃ s : MeromorphicSection O L, IsRegularMeromorphicSection O L s := by
  obtain ⟨e⟩ := h
  refine ⟨(meromorphicSectionSheaf O L).unitHomEquiv e.hom,
    isRegularMeromorphicSection_of_isIso O L _ ?_⟩
  exact Eq.mpr (congrArg IsIso
    (Equiv.symm_apply_apply (meromorphicSectionSheaf O L).unitHomEquiv e.hom))
      (inferInstanceAs (IsIso e.hom))

/-- The sheaf of meromorphic sections of an invertible sheaf of modules is the sheaf of meromorphic
functions, as sheaves of `K_X`-modules, for a scheme whose weakly associated points are generic
points of irreducible components and whose quasi-compact opens have finitely many irreducible
components. -/
@[ega "IV 20.1.8" "special case"]
theorem nonempty_unit_iso_meromorphicSectionSheaf (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hass : DCAG.Divisors.schemeWeaklyAssociatedPoints X ⊆ genericPoints X)
    (hfinite : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite) :
    Nonempty (SheafOfModules.unit (𝓚 X) ≅ meromorphicSectionSheaf X.sheaf L) := by
  have hqc : L.IsQuasicoherent :=
    have : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := ‹_›
    DCAG.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible _ L
  have e (F : X.Modules) [F.IsQuasicoherent] :=
    haveI := isIso_genericPointComparisonKPi hass hfinite F
    asIso (genericPointComparisonKPi F)
  exact ⟨unitIsoMeromorphicSectionSheafUnit X ≪≫ e _ ≪≫
    Pi.mapIso (fun η : genericPoints X ↦
      (nonempty_genericPointStalkKModule_iso_unit X L η).some) ≪≫ (e L).symm⟩

/-- An invertible sheaf of modules has a regular meromorphic section on a scheme whose weakly
associated points are generic points of irreducible components and whose quasi-compact opens have
finitely many irreducible components. -/
theorem exists_isRegularMeromorphicSection (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hass : DCAG.Divisors.schemeWeaklyAssociatedPoints X ⊆ genericPoints X)
    (hfinite : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite) :
    ∃ s : MeromorphicSection X.sheaf L, IsRegularMeromorphicSection X.sheaf L s :=
  exists_isRegularMeromorphicSection_of_nonempty_iso X.sheaf L
    (nonempty_unit_iso_meromorphicSectionSheaf X L hass hfinite)

/-! ### Schemes without embedded points -/

/-- On an irreducible space every open subspace has at most one irreducible component. -/
theorem finite_irreducibleComponents_of_irreducibleSpace (X : Scheme.{u})
    [IrreducibleSpace (X : Type u)] (V : X.Opens) :
    (irreducibleComponents (V : Set X)).Finite := by
  rcases Set.eq_empty_or_nonempty (V : Set X) with hV | hV
  · have : IsEmpty ((V : Set X) : Type u) := Set.isEmpty_coe_sort.mpr hV
    exact Set.toFinite _
  · have hpre : IsPreirreducible (V : Set X) := by
      intro A B hA hB ⟨a, ha, haA⟩ ⟨b, hb, hbB⟩
      obtain ⟨z, hzA, hzB⟩ := nonempty_preirreducible_inter (V.2.inter hA) (V.2.inter hB)
        ⟨a, ha, haA⟩ ⟨b, hb, hbB⟩
      exact ⟨z, ⟨hzA.1, hzA.2, hzB.2⟩⟩
    have : IrreducibleSpace ((V : Set X) : Type u) := Subtype.irreducibleSpace ⟨hV, hpre⟩
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _

/-- An invertible sheaf of modules on a locally Noetherian scheme without embedded points has a
regular meromorphic section ([Stacks, Tag 0EMI (3)]). -/
@[stacks 02OZ "case (3), X locally Noetherian without embedded points", stacks 0EMI]
theorem exists_isRegularMeromorphicSection_of_hasNoEmbeddedPoints (X : Scheme.{u})
    [IsLocallyNoetherian X] (hX : HasNoEmbeddedPoints X) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    ∃ s : MeromorphicSection X.sheaf L, IsRegularMeromorphicSection X.sheaf L s :=
  exists_isRegularMeromorphicSection X L
    (schemeWeaklyAssociatedPoints_eq_genericPoints_of_hasNoEmbeddedPoints X hX).le
    (finite_irreducibleComponents_of_isCompact X)

end AlgebraicGeometry

end

end
