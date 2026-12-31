/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/MayerVietorisTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, names of modules;
docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.AffineSchemeTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.ProperDirectImage
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.RestrictedPushforwardComposite
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.IdealTimesModule
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FlatBaseChange
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.TorDimensionOpenBase
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor
import Preliminaries.Tags.StacksAttribute

/-!
# The derived direct image of a perfect complex along a perfect proper morphism is perfect

Let `f : X ⟶ S` be a perfect proper morphism to a Noetherian scheme and `E` a perfect object of
`D(𝒪_X)`.  Then `Rf_*E` is perfect ([Stacks, Tag 0B6G]).  For its Tor dimension, let `g : Y ⟶ W` be
a perfect morphism from a quasi-compact quasi-separated scheme to an affine scheme and `A` an object
of `D(𝒪_Y)` with quasi-coherent cohomology and finite Tor dimension.  By the relative Mayer–Vietoris
triangle ([Stacks, Tag 08HZ]) and induction on an affine cover of `Y`, `Rg_*A` has finite Tor
dimension.

## Main definitions

* `AlgebraicGeometry.restrictedDerivedPushforwardIso` and
  `AlgebraicGeometry.restrictedDerivedPushforwardRestrictFunctorIso`: the vertices of the relative
  Mayer–Vietoris triangle as derived direct images of restrictions.

## Main results

* `AlgebraicGeometry.hasFiniteTorDimension_restrictFunctor`: finiteness of the Tor dimension passes
  to open subschemes.
* `AlgebraicGeometry.hasFiniteTorDimension_schemeDerivedPushforward_of_forall_isAffine`: finiteness
  of the Tor dimension of `Rg_*A` follows from the case of affine open subschemes of `Y`.
* `AlgebraicGeometry.hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine_target`: `Rg_*A` has
  finite Tor dimension.
* `DCAG.AlgebraicGeometry.PerfectProperDirectImage.isPerfect_derivedPushforward_of_isPerfect`:
  `Rf_*E` is perfect.

## References

* [Stacks Project, Tag 0B6G](https://stacks.math.columbia.edu/tag/0B6G)
* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
* [Stacks Project, Tag 08HZ](https://stacks.math.columbia.edu/tag/08HZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open DCAG.SchemeCohomology (hom)
open DCAG.Cohomology.TorAmplitude
open DCAG.Cohomology.RelativeMayerVietoris
open DCAG.AlgebraicGeometry.InductionPrinciple (induction_isOpenImmersion)
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### The vertices of the relative Mayer–Vietoris triangle -/

/-- **A vertex of the relative Mayer–Vietoris triangle.**  For a morphism `G : X ⟶ W` and an open
immersion `i : Z ⟶ X`, the right derived functor of `(i ≫ G)_* ∘ i^*` is `R(i ≫ G)_* ∘ i^*`. -/
def restrictedDerivedPushforwardIso {Z X W : Scheme.{u}} (G : X ⟶ W) (i : Z ⟶ X)
    [IsOpenImmersion i] :
    canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom i)) ≅
      (Scheme.Modules.pullback i).mapDerivedCategory ⋙ schemeDerivedPushforward (i ≫ G) :=
  have hiR : (Scheme.Modules.pullback i).mapDerivedCategory.IsRightDerivedFunctor
      (Scheme.Modules.pullback i).mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ _
      (Scheme.Modules.pullback i).mapDerivedCategoryFactorsh
  have hgR : (schemeDerivedPushforward (i ≫ G)).IsRightDerivedFunctor
      (schemeDerivedPushforwardUnit (i ≫ G))
      (HomotopyCategory.quasiIso Z.Modules (ComplexShape.up ℤ)) := inferInstance
  @canonicalRestrictedPushforwardIso _ _ _ (hom G) (hom i) _
    (Scheme.Modules.pullback i).mapDerivedCategory (schemeDerivedPushforward (i ≫ G))
    (Scheme.Modules.pullback i).mapDerivedCategoryFactorsh.inv
    (schemeDerivedPushforwardUnit (i ≫ G)) hiR hgR

/-- The isomorphism `restrictedDerivedPushforwardIso` with restriction to `Z` in place of pullback
along `i : Z ⟶ X`. -/
def restrictedDerivedPushforwardRestrictFunctorIso {Z X W : Scheme.{u}} (G : X ⟶ W) (i : Z ⟶ X)
    [IsOpenImmersion i] :
    canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom i)) ≅
      (Scheme.Modules.restrictFunctor i).mapDerivedCategory ⋙
        schemeDerivedPushforward (i ≫ G) :=
  restrictedDerivedPushforwardIso G i ≪≫
    Functor.isoWhiskerRight
      (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
        (Scheme.Modules.restrictFunctorIsoPullback i)).symm
      (schemeDerivedPushforward (i ≫ G))

/-! ### Covers by two opens -/

/-- The image of the inclusion of an open subscheme is the open. -/
theorem range_hom_opensι {Z : Scheme.{u}} (U : Z.Opens) :
    Set.range (hom U.ι).hom.base = (U : Set Z) := U.range_ι

/-- The images of the inclusions of two opens covering a scheme cover its space. -/
theorem range_hom_opensι_union {Z : Scheme.{u}} (U V : Z.Opens) (hUV : U ⊔ V = ⊤) :
    Set.range (hom U.ι).hom.base ∪ Set.range (hom V.ι).hom.base = Set.univ := by
  rw [range_hom_opensι U, range_hom_opensι V, ← TopologicalSpace.Opens.coe_sup, hUV,
    TopologicalSpace.Opens.coe_top]

/-- The image of the inclusion of the intersection of two opens is the intersection of the
images. -/
theorem range_hom_opensι_inter {Z : Scheme.{u}} (U V : Z.Opens) :
    Set.range (hom (U ⊓ V).ι).hom.base =
      Set.range (hom U.ι).hom.base ∩ Set.range (hom V.ι).hom.base := by
  rw [range_hom_opensι U, range_hom_opensι V, range_hom_opensι (U ⊓ V),
    TopologicalSpace.Opens.coe_inf]

/-! ### Finite Tor dimension restricts to an open subscheme -/

/-- **Finiteness of the Tor dimension passes to open subschemes.** -/
theorem hasFiniteTorDimension_restrictFunctor {Z : Scheme.{u}} (O : Z.Opens)
    (B : DerivedCategory Z.Modules) (hB : HasFiniteTorDimension Z.toRingedSpace B) :
    HasFiniteTorDimension (O.toScheme).toRingedSpace
      ((Scheme.Modules.restrictFunctor O.ι).mapDerivedCategory.obj B) := by
  obtain ⟨a, b, hab⟩ := hB
  open DCAG.AlgebraicGeometry.PerfectProperDirectImage in
  exact ⟨a, b, (hasTorAmplitude_restrictModules_iff_restrictFunctor Z O B a b).1
    (hasTorAmplitude_restrictModules.{u, u + 1} (X := Z.toRingedSpace) O B a b hab)⟩

/-! ### Induction on an affine cover of the source -/

/-- Let `U` and `V` be opens covering `Z` and `G : Z ⟶ W` a morphism.  If the derived direct
images of the restrictions of `B` to `U`, `V` and `U ⊓ V` have finite Tor dimension on `W`, so
does `RG_*B`. -/
private theorem hasFiniteTorDimension_schemeDerivedPushforward_of_sup_eq_top {Z W : Scheme.{u}}
    (G : Z ⟶ W) (U V : Z.Opens) (hUV : U ⊔ V = ⊤) (B : DerivedCategory Z.Modules)
    (hU : HasFiniteTorDimension W.toRingedSpace
      ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom U.ι))).obj B))
    (hV : HasFiniteTorDimension W.toRingedSpace
      ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom V.ι))).obj B))
    (hI : HasFiniteTorDimension W.toRingedSpace
      ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom (U ⊓ V).ι))).obj B)) :
    HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward G).obj B) := by
  obtain ⟨a₂, b₂, h₂⟩ := hasFiniteTorDimension_biprod.{u, u + 1} (X := W.toRingedSpace)
    ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom U.ι))).obj B)
    ((canonicalRightDerived (restrictedPushforwardAlong (hom G) (hom V.ι))).obj B) hU hV
  obtain ⟨a₃, b₃, h₃⟩ := hI
  have hT := canonicalPushforwardTriangle_distinguished (hom G) (hom U.ι) (hom V.ι)
    (hom (U ⊓ V).ι) (range_hom_opensι_union U V hUV) (range_hom_opensι_inter U V) B
  have hobj₁ := canonicalPushforwardTriangle_obj₁ (hom G) (hom U.ι) (hom V.ι)
    (hom (U ⊓ V).ι) (range_hom_opensι_union U V hUV) (range_hom_opensι_inter U V) B
  have hobj₂ := canonicalPushforwardTriangle_obj₂ (hom G) (hom U.ι) (hom V.ι)
    (hom (U ⊓ V).ι) (range_hom_opensι_union U V hUV) (range_hom_opensι_inter U V) B
  have hobj₃ := canonicalPushforwardTriangle_obj₃ (hom G) (hom U.ι) (hom V.ι)
    (hom (U ⊓ V).ι) (range_hom_opensι_union U V hUV) (range_hom_opensι_inter U V) B
  refine ⟨min (a₂ - 1) a₃ + 1, max (b₂ - 1) b₃ + 1, ?_⟩
  have hmain := hasTorAmplitude_obj₁.{u, u + 1} (X := W.toRingedSpace) _ hT
    (min (a₂ - 1) a₃) (max (b₂ - 1) b₃)
    (by
      rw [hobj₂]
      exact HasTorAmplitude.mono.{u, u + 1} h₂
        (by linarith [min_le_left (a₂ - 1) a₃]) (by linarith [le_max_left (b₂ - 1) b₃]))
    (by
      rw [hobj₃]
      exact HasTorAmplitude.mono.{u, u + 1} h₃ (min_le_right _ _)
        (le_max_right _ _))
  rwa [hobj₁] at hmain

/-- **Finite Tor dimension of a derived direct image, by reduction to affine opens** (by
[Stacks, Tag 08DR]).  Let `g : Y ⟶ W` be a morphism with `Y` quasi-compact and quasi-separated, and
let `H` be a property of the objects of `D(𝒪_Z)`, for `Z ⟶ Y` an open immersion, that passes to open
subschemes of `Z`.  If the derived direct image of `B` on `W` has finite Tor dimension for all `Z`
affine and all `B` with `H`, then `Rg_*A` has finite Tor dimension for all `A` with `H` on `Y`. -/
theorem hasFiniteTorDimension_schemeDerivedPushforward_of_forall_isAffine
    {Y W : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] (g : Y ⟶ W)
    (H : ∀ {Z : Scheme.{u}}, (Z ⟶ Y) → DerivedCategory Z.Modules → Prop)
    (hres : ∀ {Z : Scheme.{u}} (jZ : Z ⟶ Y) [IsOpenImmersion jZ] (O : Z.Opens)
      (B : DerivedCategory Z.Modules), H jZ B →
        H (O.ι ≫ jZ) ((Scheme.Modules.restrictFunctor O.ι).mapDerivedCategory.obj B))
    (hbase : ∀ {Z : Scheme.{u}} [IsAffine Z] (jZ : Z ⟶ Y) [IsOpenImmersion jZ]
      (B : DerivedCategory Z.Modules), H jZ B →
        HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward (jZ ≫ g)).obj B))
    (A : DerivedCategory Y.Modules) (hA : H (𝟙 Y) A) :
    HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward g).obj A) := by
  set P : ∀ Z : Scheme.{u}, (Z ⟶ Y) → Prop := fun Z jZ ↦
    IsOpenImmersion jZ → ∀ B : DerivedCategory Z.Modules, H jZ B →
      HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward (jZ ≫ g)).obj B)
  have hP : P Y (𝟙 Y) := by
    refine induction_isOpenImmersion P ?_ ?_
    · intro Z _ _ _ jZ _ _ B hB
      exact hbase jZ B hB
    · intro Z _ _ jZ _ U V hUV hPU hPV hPUV _ B hB
      have key : ∀ O : Z.Opens, P O.toScheme (O.ι ≫ jZ) →
          HasFiniteTorDimension W.toRingedSpace
            ((canonicalRightDerived
              (restrictedPushforwardAlong (hom (jZ ≫ g)) (hom O.ι))).obj B) := by
        intro O hO
        obtain ⟨a, b, hab⟩ := hO inferInstance _ (hres jZ O B hB)
        rw [Category.assoc] at hab
        exact ⟨a, b, HasTorAmplitude.of_iso (X := W.toRingedSpace) hab
          ((restrictedDerivedPushforwardRestrictFunctorIso (jZ ≫ g) O.ι).app B)⟩
      exact hasFiniteTorDimension_schemeDerivedPushforward_of_sup_eq_top (jZ ≫ g) U V hUV B
        (key U hPU) (key V hPV) (key (U ⊓ V) hPUV)
  have hfin := hP inferInstance A hA
  rwa [Category.id_comp] at hfin

/-! ### Perfect morphisms to an affine scheme -/

/-- **Finite Tor dimension of `Rg_*A`** for a perfect morphism `g : Y ⟶ W` with `W` affine and `Y`
quasi-compact and quasi-separated, and an object `A` of `D(𝒪_Y)` with quasi-coherent cohomology and
finite Tor dimension.  See also [Stacks, Tag 08EV] and [SGA 5, III, 6.3]. -/
theorem hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine_target
    {Y W : Scheme.{u}} [IsAffine W] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (g : Y ⟶ W) [Perfect g] (A : DerivedCategory Y.Modules)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor Y.Modules i).obj A).IsQuasicoherent)
    (hTor : HasFiniteTorDimension Y.toRingedSpace A) :
    HasFiniteTorDimension W.toRingedSpace ((schemeDerivedPushforward g).obj A) :=
  hasFiniteTorDimension_schemeDerivedPushforward_of_forall_isAffine g
    (fun {Z} _ B ↦
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor Z.Modules i).obj B).IsQuasicoherent) ∧
        HasFiniteTorDimension Z.toRingedSpace B)
    (fun _ _ O B hB ↦ ⟨isQuasicoherent_homology_restrictFunctor_mapDerivedCategory O.ι hB.1,
      hasFiniteTorDimension_restrictFunctor O B hB.2⟩)
    (fun jZ _ B hB ↦ by
      have : Perfect jZ := inferInstance
      exact hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine (jZ ≫ g) B hB.1 hB.2)
    A ⟨hqc, hTor⟩

end AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.PerfectProperDirectImage

open _root_.AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Perfect proper morphisms -/

/-- Let `f : X ⟶ S` be a perfect proper morphism to a Noetherian scheme, `E` a perfect object of
`D(𝒪_X)` and `V ⊆ S` an affine open.  The derived direct image of `E|_{f⁻¹V}` on `V` has finite Tor
dimension. -/
theorem hasFiniteTorDimension_derivedPushforward_affineOpen
    {X S : Scheme.{u}} (f : X ⟶ S) [IsNoetherian S] [Perfect f] [IsProper f]
    (E : DerivedCategory X.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E)
    (V : S.affineOpens) :
    DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension
      (S.toRingedSpace.restrict (V : S.Opens).isOpenEmbedding)
      ((schemeDerivedPushforward (f ∣_ (V : S.Opens))).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).mapDerivedCategory.obj E)) := by
  have hX : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  have : IsAffine (V : S.Opens).toScheme := V.2
  have : Perfect (f ∣_ (V : S.Opens)) :=
    IsZariskiLocalAtTarget.restrict (P := @Perfect) inferInstance _
  have : CompactSpace (f ⁻¹ᵁ (V : S.Opens)).toScheme :=
    isCompact_iff_compactSpace.mp
      (QuasiCompact.isCompact_preimage (f := f) _ (V : S.Opens).isOpen V.2.isCompact)
  have : QuasiSeparatedSpace (f ⁻¹ᵁ (V : S.Opens)).toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (f ⁻¹ᵁ (V : S.Opens)).ι
  have hqcE : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent := by
    intro i
    have := (isCoherent_homology_and_bounds_of_isPerfect f E hE).1 i
    exact SheafOfModules.isQuasicoherent_of_isCoherent _
  have hTorE : DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension X.toRingedSpace E :=
    (AffineRelativeTorAmplitude.locallyHasFiniteTorDimension_iff_hasFiniteTorDimension
      (X := X.toRingedSpace) E).1
      (DCAG.Cohomology.TorAmplitude.locallyHasFiniteTorDimension_of_isPerfect
        (X := X.toRingedSpace) E hE)
  exact hasFiniteTorDimension_schemeDerivedPushforward_of_isAffine_target
    (f ∣_ (V : S.Opens)) _
    (isQuasicoherent_homology_restrictFunctor_mapDerivedCategory (f ⁻¹ᵁ (V : S.Opens)).ι hqcE)
    (hasFiniteTorDimension_restrictFunctor (f ⁻¹ᵁ (V : S.Opens)) E hTorE)

/-- **`Rf_*` preserves perfect objects** ([Stacks, Tag 0B6G]): for a perfect proper morphism
`f : X ⟶ S` to a Noetherian scheme and a perfect object `E` of `D(𝒪_X)`, the object `Rf_*E` of
`D(𝒪_S)` is perfect.  See also [SGA 6, 0, 3.1], [SGA 6, III, 4.8.1], [SGA 6, IV, 2.12 and 3.3.2] and
[SGA 6, XIV, 2.2]. -/
@[stacks 0B6G, sga "6 0 4.1"]
theorem isPerfect_derivedPushforward_of_isPerfect {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [Perfect f] [IsProper f] (E : DerivedCategory X.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj E) :=
  DCAG.Cohomology.TorAmplitude.isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension
    (X := S.toRingedSpace) ((derivedPushforwardModules f).obj E)
    (isPseudoCoherent_derivedPushforward_of_isPerfect f E hE)
    (locallyHasFiniteTorDimension_derivedPushforward_of_forall_affineOpen f E
      fun V ↦ hasFiniteTorDimension_derivedPushforward_affineOpen f E hE V)

end DCAG.AlgebraicGeometry.PerfectProperDirectImage

end
