/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectLocalOnSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardOfSupportedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Perfect.LocalModelsGeneral
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceStrictlyPerfect
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import Preliminaries.Topology.Noetherian.Defs
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFpqcDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# Perfectness is local on the small étale site of an algebraic space

Let `X` be an algebraic space over a scheme `S` and let `{f_i : Y_i ⟶ X}` be a family of étale
morphisms of algebraic spaces which is jointly surjective on points. An object `K` of `D(𝒪_X)` whose
restrictions `f_i^*K` are all perfect is perfect. This applies to the two morphisms `U ⟶ X ⟵ V` of
an elementary distinguished square (used in Stacks 08HK).

## Main results

* `AlgebraicGeometry.Space.SmallEtale.mem_topology_of_forall_postcomp`: a sieve on an étale chart of
  `X` covers it as soon as its pullback to every composite chart `Y_i ⟶ X` it receives covers that
  composite chart.
* `AlgebraicGeometry.Space.exists_quasiIso_restrictComplex_postcomp`: a strictly perfect local model
  of `f^*L` over a chart `Z` of `Y` gives one of `L` over the composite chart of `X`.
* `AlgebraicGeometry.Space.isPerfect_of_isPerfect_etaleModulePullback`: perfectness descends along a
  jointly surjective family of étale morphisms.

## References

* [Stacks Project, Tag 08HK](https://stacks.math.columbia.edu/tag/08HK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The composite charts of a jointly surjective étale family cover -/

/-- **A point of a chart lies under a composite chart of a member of an étale family through
whose image its point of `|X|` passes.**  If the image in `|X|` of a point `x` of the scheme of
an étale chart `A` of `X` lies in the image of `|Y| ⟶ |X|` for an étale `f : Y ⟶ X`, then some
étale chart `Z` of `Y`, postcomposed with `f`, maps to `A` with `x` in the image of the
underlying scheme morphism. -/
theorem SmallEtale.exists_postcomp_hom_mem_range {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (A : SmallEtale B S hS X.1)
    (a : points B S hS (yoneda.obj A.obj.left))
    (ha : pointsMap B S hS _ A.obj.hom a ∈ Set.range (pointsMap B S hS Y.1 f.hom)) :
    ∃ (Z : SmallEtale B S hS Y.1) (g : (smallEtalePostcomp B S hS f hf).obj Z ⟶ A),
      pointsToScheme B S hS _ a ∈ Set.range ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map g)) := by
  obtain ⟨y, hy⟩ := ha
  obtain ⟨Z₀, z, hz⟩ := exists_chart_point B S hS Y.1 Y.2 y
  set C := (smallEtalePostcomp B S hS f hf).obj Z₀
  have hC : pointsMap B S hS _ A.obj.hom a = pointsMap B S hS _ C.obj.hom z := by
    change _ = pointsMap B S hS _ (Z₀.obj.hom ≫ f.hom) z
    rw [pointsMap_comp_apply, hz, hy]
  obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS
    (A.property.rep.isPullback' C.obj.hom) a z hC
  let Z : SmallEtale B S hS Y.1 :=
    ⟨CostructuredArrow.mk (yoneda.map (A.property.rep.snd C.obj.hom) ≫ Z₀.obj.hom),
      etale_comp_of_scheme B S hS _ Z₀.obj.hom (A.property.property_snd C.obj.hom)
        Z₀.property⟩
  refine ⟨Z, ObjectProperty.homMk (CostructuredArrow.homMk (A.property.rep.fst' C.obj.hom)
    (A.property.rep.isPullback' C.obj.hom).w), pointsToScheme B S hS _ w, ?_⟩
  exact (pointsToScheme_pointsMap_yoneda B S hS _ w).symm.trans
    (congrArg (pointsToScheme B S hS _) hw)

/-- **The composite charts of a jointly surjective étale family cover.**  Let `{f_i : Y_i ⟶ X}`
be étale morphisms of algebraic spaces whose images cover `|X|`, and let `R` be a sieve on an
étale chart `A` of `X`.  If for every étale chart `Z` of some `Y_i` and every morphism
`g : f_i(Z) ⟶ A` the pullback of `R` along `g` covers `f_i(Z)`, then `R` covers `A`. -/
theorem SmallEtale.mem_topology_of_forall_postcomp {X : AlgebraicSpaces B S hS} {ι : Type*}
    {Y : ι → AlgebraicSpaces B S hS} (f : ∀ i, Y i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)
    (hsurj : ∀ x : points B S hS X.1, ∃ i, x ∈ Set.range (pointsMap B S hS (Y i).1 (f i).hom))
    (A : SmallEtale B S hS X.1) (R : Sieve A)
    (hR : ∀ (i : ι) (Z : SmallEtale B S hS (Y i).1)
      (g : (smallEtalePostcomp B S hS (f i) (hf i)).obj Z ⟶ A),
      R.pullback g ∈
        SmallEtale.topology B S hS X.1 ((smallEtalePostcomp B S hS (f i) (hf i)).obj Z)) :
    R ∈ SmallEtale.topology B S hS X.1 A := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro x
  obtain ⟨a, rfl⟩ := surjective_pointsToScheme B S hS _ x
  obtain ⟨i, hi⟩ := hsurj (pointsMap B S hS _ A.obj.hom a)
  obtain ⟨Z, g, z, hz⟩ := exists_postcomp_hom_mem_range B S hS (f i) (hf i) A a hi
  obtain ⟨V, h, hh, z', hz'⟩ :=
    (SmallEtale.mem_topology_iff_exists_mem_range B S hS _ _).1 (hR i Z g) z
  refine ⟨V, h ≫ g, hh, z', ?_⟩
  let k := (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map h)
  let l := (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map g)
  have hc : (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map (h ≫ g)) =
      k ≫ l := by rw [Functor.map_comp, Functor.map_comp]
  rw [hc, Scheme.Hom.comp_apply]
  exact (congrArg l hz').trans hz

/-! ### Local models along an étale morphism -/

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- **A strictly perfect local model of an étale restriction is one of the complex itself.** Let
`f : Y ⟶ X` be étale and `L` a complex of `𝒪_X`-modules. If over an étale chart `Z` of `Y` a
strictly perfect complex maps quasi-isomorphically to the restriction of `f^*L`, then over the
composite chart `f(Z)` of `X` a strictly perfect complex maps quasi-isomorphically to the
restriction of `L`. -/
theorem exists_quasiIso_restrictComplex_postcomp {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (L : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (Z : (smallEtaleRingedSite B S hS Y.1 Y.2).C)
    (h : ∃ P : CochainComplex (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O).over Z)) ℤ,
      IsStrictlyPerfect
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS Y.1 Y.2).O).over Z) P ∧
        ∃ q : P ⟶ (smallEtaleRingedSite B S hS Y.1 Y.2).restrictComplex
          (((etaleModulePullback.{u, u} B S hS f hf).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L) Z, QuasiIso q) :
    ∃ P : CochainComplex (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
          ((smallEtaleRingedSitePostcomp B S hS f hf).obj Z))) ℤ,
      IsStrictlyPerfect
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
          ((smallEtaleRingedSitePostcomp B S hS f hf).obj Z)) P ∧
        ∃ q : P ⟶ (smallEtaleRingedSite B S hS X.1 X.2).restrictComplex L
          ((smallEtaleRingedSitePostcomp B S hS f hf).obj Z), QuasiIso q := by
  obtain ⟨P, hP, q, hq⟩ := h
  have : (DCAG.SheafOfModules.reindexEquivalence.{u, u}
      (J' := (smallEtaleRingedSite B S hS Y.1 Y.2).J.over Z)
      (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf Z)
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj Z))).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  let c : (smallEtaleRingedSite B S hS Y.1 Y.2).restrictComplex
        (((etaleModulePullback.{u, u} B S hS f hf).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) Z ≅
      (((DCAG.SheafOfModules.reindexEquivalence.{u, u}
        (J' := (smallEtaleRingedSite B S hS Y.1 Y.2).J.over Z)
        (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf Z)
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
          ((smallEtaleRingedSitePostcomp B S hS f hf).obj Z))).functor.mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
        ((smallEtaleRingedSite B S hS X.1 X.2).restrictComplex L
          ((smallEtaleRingedSitePostcomp B S hS f hf).obj Z))) :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ rfl)
  have := hq
  have : IsIso c.hom := c.isIso_hom
  have : QuasiIso c.hom := quasiIso_of_isIso c.hom
  have : QuasiIso (q ≫ c.hom) := quasiIso_comp q c.hom
  exact DCAG.SheafOfModules.exists_quasiIso_of_reindex
    (J' := (smallEtaleRingedSite B S hS Y.1 Y.2).J.over Z)
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf Z)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj Z))
    ((smallEtaleRingedSite B S hS X.1 X.2).restrictComplex L
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj Z)) hP (q ≫ c.hom) this

/-! ### Perfectness descends along a jointly surjective étale family -/

/-- **Perfectness is local on the small étale site.** Let `{f_i : Y_i ⟶ X}` be étale morphisms of
algebraic spaces whose images cover `|X|`, and let `K` be an object of `D(𝒪_X)`. If every
restriction `f_i^*K` is a perfect object of `D(𝒪_{Y_i})`, then `K` is a perfect object of `D(𝒪_X)`.
-/
theorem isPerfect_of_isPerfect_etaleModulePullback {X : AlgebraicSpaces B S hS} {ι : Type*}
    {Y : ι → AlgebraicSpaces B S hS} (f : ∀ i, Y i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)
    (hsurj : ∀ x : points B S hS X.1, ∃ i, x ∈ Set.range (pointsMap B S hS (Y i).1 (f i).hom))
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hK : ∀ i, (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).IsPerfect
      ((etaleModulePullback.{u, u} B S hS (f i) (hf i)).mapDerivedCategory.obj K)) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect K := by
  classical
  obtain ⟨L, eL⟩ : Σ' L : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ,
      DerivedCategory.Q.obj L ≅ K :=
    ⟨DerivedCategory.Q.objPreimage K, DerivedCategory.Q.objObjPreimageIso K⟩
  -- Every restriction of `L` is a perfect complex.
  have hN : ∀ i, (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).IsPerfectComplex
      (((etaleModulePullback.{u, u} B S hS (f i) (hf i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj L) := fun i ↦
    RingedSite.isPerfectComplex_of_isPerfect _ (hK i) _
      (((etaleModulePullback.{u, u} B S hS (f i) (hf i)).mapDerivedCategoryFactors.app L).symm ≪≫
        (etaleModulePullback.{u, u} B S hS (f i) (hf i)).mapDerivedCategory.mapIso eL)
  refine ⟨L, fun A ↦ ?_, ⟨eL⟩⟩
  refine ⟨fun {A'} _ ↦ ∃ P : CochainComplex (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over A'))
      ℤ, IsStrictlyPerfect
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over A')
        P ∧ ∃ q : P ⟶ (smallEtaleRingedSite B S hS X.1 X.2).restrictComplex L A', QuasiIso q,
    ?_, fun _ _ hg ↦ hg⟩
  refine SmallEtale.mem_topology_of_forall_postcomp B S hS f hf hsurj A _ fun i Z g ↦ ?_
  obtain ⟨S₀, hS₀, hmodels⟩ := hN i Z
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    ((SmallEtale.coverPreserving_smallEtalePostcomp B S hS (f i) (hf i)).cover_preserve hS₀)
  rintro A'' h ⟨Z', b, k, hb, rfl⟩
  obtain ⟨Z'', b₁, s, hs, rfl⟩ := hb
  -- The local model over `Z'`, restricted from the one over the source of `s`.
  have hZ' := RingedSite.exists_localModel_restrictComplex_of_hom _ _ b₁ (hmodels s hs)
  have hfZ' := exists_quasiIso_restrictComplex_postcomp B S hS (f i) (hf i) L Z' hZ'
  exact ⟨_, 𝟙 _, k ≫ (smallEtalePostcomp B S hS (f i) (hf i)).map (b₁ ≫ s) ≫ g,
    RingedSite.exists_localModel_restrictComplex_of_hom _ L k hfZ', Category.id_comp _⟩

end AlgebraicGeometry.Space

end
