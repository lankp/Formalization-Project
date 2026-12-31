/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleAffineRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CommutativeAlgebra.Descent.FaithfullyFlatModules
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.BigSiteColimits.AffineQuasiCompact
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.SiteRefinement
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite affine refinements of étale coverings of charts

## Main results

* `AlgebraicGeometry.Scheme.etalePrecoverage_hasIsos`: Isomorphisms of schemes are étale coverings.
* `AlgebraicGeometry.Scheme.etalePrecoverage_isStableUnderComposition`: Étale coverings of schemes
  are stable under composition.
* `AlgebraicGeometry.BigFppfSite.etalePrecoverage_eq_comap`: the étale coverings of a big fppf site
  are those of the schemes.
* `AlgebraicGeometry.BigFppfSite.hasIsos_etalePrecoverage`: Isomorphisms are étale coverings of a
  big fppf site.
* `AlgebraicGeometry.BigFppfSite.isStableUnderComposition_etalePrecoverage`: the étale coverings of
  a big fppf site are stable under composition.
* `AlgebraicGeometry.Scheme.exists_finset_ofArrows_mem_etalePrecoverage`: an étale covering of a
  quasi-compact scheme by open maps has a finite subcovering.
* `AlgebraicGeometry.Scheme.mem_etalePrecoverage_of_equiv`: the property of being an étale covering
  does not depend on the indexing.
* `AlgebraicGeometry.Space.SmallEtale.hasIsos_precoverage`: Isomorphisms of charts are coverings of
  the small étale site.
* `AlgebraicGeometry.Space.SmallEtale.isStableUnderComposition_precoverage`: the coverings of the
  small étale site are stable under composition.
* `AlgebraicGeometry.Space.SmallEtale.mem_topology_iff`: a sieve of the small étale site is a
  covering sieve if and only if it contains a covering.
* `AlgebraicGeometry.Space.SmallEtale.ofArrows_mem_topology`: a family of charts whose morphisms of
  schemes are an étale covering generates a covering sieve.
* `AlgebraicGeometry.Space.SmallEtale.etalePrecoverage_openChartInclusion`: the affine opens of a
  chart are an étale covering of it.
* `AlgebraicGeometry.Space.SmallEtale.exists_affine_etale_ofArrows`: every chart has a covering by
  affine charts.
* `AlgebraicGeometry.Space.SmallEtale.exists_affine_ofArrows_over`: every object of a localization
  of the small étale site has a covering by affine charts.
* `AlgebraicGeometry.Space.SmallEtale.exists_finite_affine_etale_ofArrows_le`: every covering sieve
  of an affine chart contains a finite covering by affine charts.
* `AlgebraicGeometry.Space.SmallEtale.exists_finite_affine_etale_ofArrows_le_over`: every covering
  sieve of an affine object of a localization contains a finite covering by affine charts.
* `AlgebraicGeometry.Space.SmallEtale.hasFiniteSubcovering`: every covering of an affine chart has a
  finite subcovering.
* `AlgebraicGeometry.Space.SmallEtale.hasFiniteSubcovering_over`: every covering of an affine object
  of a localization has a finite subcovering.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Isomorphisms of schemes are étale coverings. -/
theorem Scheme.etalePrecoverage_hasIsos : Scheme.etalePrecoverage.{u}.HasIsos :=
  ⟨fun {_ T} f _ ↦ by
    change Presieve.singleton f ∈ Scheme.etalePretopology T
    exact Scheme.etalePretopology.has_isos f⟩

/-- Étale coverings of schemes are stable under composition. -/
theorem Scheme.etalePrecoverage_isStableUnderComposition :
    Scheme.etalePrecoverage.{u}.IsStableUnderComposition := by
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    (inferInstance : MorphismProperty.IsMultiplicative
      (@Etale : MorphismProperty Scheme.{u})).toIsStableUnderComposition
  exact schemePrecoverage_stableUnderComposition _

/-- The étale coverings of a big fppf site are those of the schemes. -/
theorem BigFppfSite.etalePrecoverage_eq_comap (B : BigFppfSite.{u}) :
    B.etalePrecoverage = Scheme.etalePrecoverage.comap B.inclusion := by
  ext X R
  rw [BigFppfSite.mem_chosenPrecoverage_iff, Precoverage.mem_comap_iff]
  constructor
  · rintro ⟨E, rfl, hE⟩
    simpa only [IsEtaleCovering, PreZeroHypercover.presieve₀_map] using hE.2
  · intro hR
    obtain ⟨E, rfl⟩ := R.exists_eq_preZeroHypercover
    exact B.presieve₀_mem_etalePrecoverage E
      (by rwa [IsEtaleCovering, PreZeroHypercover.presieve₀_map])

/-- Isomorphisms are étale coverings of a big fppf site. -/
theorem BigFppfSite.hasIsos_etalePrecoverage (B : BigFppfSite.{u}) :
    B.etalePrecoverage.HasIsos :=
  have := Scheme.etalePrecoverage_hasIsos.{u}
  B.etalePrecoverage_eq_comap ▸ inferInstance

/-- The étale coverings of a big fppf site are stable under composition. -/
theorem BigFppfSite.isStableUnderComposition_etalePrecoverage (B : BigFppfSite.{u}) :
    B.etalePrecoverage.IsStableUnderComposition :=
  have := Scheme.etalePrecoverage_isStableUnderComposition.{u}
  B.etalePrecoverage_eq_comap ▸ inferInstance

namespace Scheme

/-- An étale covering of a quasi-compact scheme by open maps has a finite subcovering. -/
theorem exists_finset_ofArrows_mem_etalePrecoverage {T : Scheme.{u}} [CompactSpace T]
    {I : Type*} {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ T}
    (hf : Presieve.ofArrows X f ∈ Scheme.etalePrecoverage T) :
    ∃ s : Finset I, Presieve.ofArrows (fun i : {i // i ∈ s} ↦ X i.1) (fun i ↦ f i.1) ∈
      Scheme.etalePrecoverage T := by
  classical
  obtain ⟨hsurj, hprop⟩ := (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).1 hf
  have hopen : ∀ i, IsOpen (Set.range (f i)) := fun i ↦ by
    have hfi : Etale (f i) := hprop i
    have hpr := (Etale.iff_flat_and_formallyUnramified).mp hfi
    have : Flat (f i) := hpr.1
    have : LocallyOfFinitePresentation (f i) := hpr.2.2
    exact (f i).isOpenMap.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ Set.range (f i)) hopen
    (fun x _ ↦ by obtain ⟨i, hi⟩ := hsurj x; exact Set.mem_iUnion.2 ⟨i, hi⟩)
  refine ⟨s, (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).2
    ⟨fun x ↦ ?_, fun i ↦ hprop i.1⟩⟩
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  exact ⟨⟨i, hi⟩, hx⟩

/-- The property of being an étale covering does not depend on the indexing. -/
theorem mem_etalePrecoverage_of_equiv {T : Scheme.{u}} {I J : Type*} (e : J ≃ I)
    {X : I → Scheme.{u}} {g : ∀ i, X i ⟶ T}
    (hg : Presieve.ofArrows X g ∈ Scheme.etalePrecoverage T) :
    Presieve.ofArrows (fun j ↦ X (e j)) (fun j ↦ g (e j)) ∈ Scheme.etalePrecoverage T := by
  have hg' := (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).1 hg
  refine (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).2
    ⟨fun z ↦ ?_, fun j ↦ hg'.2 (e j)⟩
  obtain ⟨i, hi⟩ := hg'.1 z
  exact ⟨e.symm i, by rwa [e.apply_symm_apply]⟩

end Scheme

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace SmallEtale

/-- Isomorphisms of charts are coverings of the small étale site. -/
theorem hasIsos_precoverage : (SmallEtale.precoverage B S hS F).HasIsos :=
  have := B.hasIsos_etalePrecoverage
  SmallEtale.precoverage_eq_comap B S hS F ▸ inferInstance

/-- The coverings of the small étale site are stable under composition. -/
theorem isStableUnderComposition_precoverage :
    (SmallEtale.precoverage B S hS F).IsStableUnderComposition :=
  have := B.isStableUnderComposition_etalePrecoverage
  SmallEtale.precoverage_eq_comap B S hS F ▸ inferInstance

/-- A sieve of the small étale site is a covering sieve if and only if it contains a covering. -/
@[sga "4 II 1.4" "special case"]
theorem mem_topology_iff {X : SmallEtale B S hS F} {T : Sieve X} :
    T ∈ SmallEtale.topology B S hS F X ↔
      ∃ R ∈ SmallEtale.precoverage B S hS F X, R ≤ T.arrows :=
  have := hasIsos_precoverage B S hS F
  have := isStableUnderComposition_precoverage B S hS F
  Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition

/-- A family of charts whose morphisms of schemes are an étale covering generates a covering sieve.
-/
theorem ofArrows_mem_topology {W : SmallEtale B S hS F} {ι : Type*}
    (Y : ι → SmallEtale B S hS F) (a : ∀ j, Y j ⟶ W)
    (h : Presieve.ofArrows
        (fun j ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (Y j)))
        (fun j ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (a j))) ∈
      Scheme.etalePrecoverage
        ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W))) :
    Sieve.ofArrows Y a ∈ SmallEtale.topology B S hS F W := by
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [SmallEtale.precoverage_eq_comap, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    B.etalePrecoverage_eq_comap, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  exact h

/-- The affine opens of a chart are an étale covering of it. -/
theorem etalePrecoverage_openChartInclusion (W : SmallEtale B S hS F) :
    Presieve.ofArrows
        (fun O : ((BigFppfOver.toScheme B S hS).obj
            ((SmallEtale.toOver B S hS F).obj W)).affineOpens ↦
          (BigFppfOver.toScheme B S hS).obj
            ((SmallEtale.toOver B S hS F).obj (openChart B S hS F W O.1)))
        (fun O ↦ (BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS F).map (openChartInclusion B S hS F W O.1))) ∈
      Scheme.etalePrecoverage
        ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W)) := by
  refine (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).2
    ⟨fun x ↦ ?_, fun O ↦ etale_toScheme_toOver_map B S hS F
    (openChartInclusion B S hS F W O.1)⟩
  have hx : x ∈ (⊤ : ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W)).Opens) := trivial
  rw [← iSup_affineOpens_eq_top] at hx
  obtain ⟨O, hO⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨O, ?_⟩
  obtain ⟨y, hy⟩ := (Scheme.Opens.range_ι (X := (BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS F).obj W)) (O : _)).ge hO
  refine ⟨y, ?_⟩
  rw [toScheme_map_toOver_map_openChartInclusion B S hS F W (O : _)]
  exact hy

/-- Every chart has a covering by affine charts. -/
theorem exists_affine_etale_ofArrows (W : SmallEtale B S hS F) :
    ∃ (I : Type (u + 1)) (Y : I → SmallEtale B S hS F) (a : ∀ j, Y j ⟶ W),
      (∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS F).obj (Y j)))) ∧
        Sieve.ofArrows Y a ∈ SmallEtale.topology B S hS F W ∧
        Presieve.ofArrows
            (fun j ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (Y j)))
            (fun j ↦ (BigFppfOver.toScheme B S hS).map
              ((SmallEtale.toOver B S hS F).map (a j))) ∈
          Scheme.etalePrecoverage
            ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W)) := by
  have hpre := Scheme.mem_etalePrecoverage_of_equiv
    (Equiv.ulift.{u + 1} (α := ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W)).affineOpens))
    (etalePrecoverage_openChartInclusion B S hS F W)
  refine ⟨ULift.{u + 1} ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W)).affineOpens,
    fun O ↦ openChart B S hS F W O.down.1,
    fun O ↦ openChartInclusion B S hS F W O.down.1, fun O ↦ ?_,
    ofArrows_mem_topology B S hS F _ _ hpre, hpre⟩
  exact inferInstanceAs (IsAffine (O.down : _))

/-- Every object of a localization of the small étale site has a covering by affine charts. -/
theorem exists_affine_ofArrows_over (V : SmallEtale B S hS F) (W : Over V) :
    ∃ (I : Type (u + 1)) (Y : I → Over V) (a : ∀ j, Y j ⟶ W),
      (∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS F).obj (Y j).left))) ∧
        Sieve.ofArrows Y a ∈ ((SmallEtale.topology B S hS F).over V) W := by
  obtain ⟨I, y, φ, hyaff, hcov, -⟩ := exists_affine_etale_ofArrows B S hS F W.left
  refine ⟨I, fun j ↦ Over.mk (φ j ≫ W.hom), fun j ↦ Over.homMk (φ j), hyaff, ?_⟩
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact hcov

/-- Every covering sieve contains an étale covering family. -/
private theorem exists_etale_preZeroHypercover_le {x : SmallEtale B S hS F} {Sv : Sieve x}
    (hSv : Sv ∈ SmallEtale.topology B S hS F x) :
    ∃ E : PreZeroHypercover.{u + 1} x, (∀ i, Sv (E.f i)) ∧
      Presieve.ofArrows
          (fun i ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (E.X i)))
          (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (E.f i))) ∈
        Scheme.etalePrecoverage
          ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj x)) := by
  obtain ⟨R, hR, hRS⟩ := (mem_topology_iff B S hS F).1 hSv
  obtain ⟨E, rfl, hE⟩ := (SmallEtale.mem_precoverage_iff B S hS F).1 hR
  refine ⟨E, fun i ↦ hRS _ _ (Presieve.ofArrows.mk i), ?_⟩
  have h := hE.2
  rwa [IsEtaleCovering, PreZeroHypercover.presieve₀_map, PreZeroHypercover.presieve₀,
    Presieve.map_ofArrows] at h

/-- Every covering sieve of an affine chart contains a finite covering by affine charts. -/
theorem exists_finite_affine_etale_ofArrows_le {x : SmallEtale B S hS F}
    (hx : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj x)))
    {Sv : Sieve x} (hSv : Sv ∈ SmallEtale.topology B S hS F x) :
    ∃ (n : ℕ) (z : Fin n → SmallEtale B S hS F) (φ : ∀ i, z i ⟶ x),
      (∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS F).obj (z i)))) ∧ (∀ i, Sv (φ i)) ∧
        Sieve.ofArrows z φ ∈ SmallEtale.topology B S hS F x ∧
        Presieve.ofArrows
            (fun i ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (z i)))
            (fun i ↦ (BigFppfOver.toScheme B S hS).map
              ((SmallEtale.toOver B S hS F).map (φ i))) ∈
          Scheme.etalePrecoverage
            ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj x)) := by
  obtain ⟨E, hES, hEet⟩ := exists_etale_preZeroHypercover_le B S hS F hSv
  choose Ji yi ψi haffi
    hcovi hetalei using fun i ↦ exists_affine_etale_ofArrows B S hS F (E.X i)
  have hcomp : Presieve.ofArrows
      (fun k : Σ i, Ji i ↦ (BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS F).obj (yi k.1 k.2)))
      (fun k : Σ i, Ji i ↦ (BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map (ψi k.1 k.2 ≫ E.f k.1))) ∈
      Scheme.etalePrecoverage
        ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj x)) := by
    have := Scheme.etalePrecoverage_isStableUnderComposition.{u}
    have h := Precoverage.comp_mem_coverings
      (J := Scheme.etalePrecoverage)
      (fun i ↦ (BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map (E.f i))) hEet
      (fun i j ↦ (BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map (ψi i j))) hetalei
    simpa only [Functor.map_comp] using h
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj x)) := have := hx; inferInstance
  obtain ⟨s, hs⟩ := Scheme.exists_finset_ofArrows_mem_etalePrecoverage hcomp
  have hfin := Scheme.mem_etalePrecoverage_of_equiv s.equivFin.symm hs
  simp only [Functor.map_comp] at hfin
  exact ⟨s.card, fun i ↦ yi (s.equivFin.symm i).1.1 (s.equivFin.symm i).1.2,
    fun i ↦ ψi (s.equivFin.symm i).1.1 (s.equivFin.symm i).1.2 ≫ E.f (s.equivFin.symm i).1.1,
    fun i ↦ haffi _ _, fun i ↦ Sv.downward_closed (hES _) _,
    ofArrows_mem_topology B S hS F _ _ hfin, hfin⟩

/-- Every covering sieve of an affine object of a localization contains a finite covering by affine
charts. -/
theorem exists_finite_affine_etale_ofArrows_le_over {x y : SmallEtale B S hS F} (f : y ⟶ x)
    (hy : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj y)))
    (S' : Sieve (Over.mk f))
    (hS' : S' ∈ ((SmallEtale.topology B S hS F).over x) (Over.mk f)) :
    ∃ (n : ℕ) (Y : Fin n → Over x) (a : ∀ i, Y i ⟶ Over.mk f),
      (∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS F).obj (Y i).left))) ∧ (∀ i, S' (a i)) ∧
        Sieve.ofArrows Y a ∈ ((SmallEtale.topology B S hS F).over x) (Over.mk f) ∧
        Presieve.ofArrows
            (fun i ↦ (BigFppfOver.toScheme B S hS).obj
              ((SmallEtale.toOver B S hS F).obj (Y i).left))
            (fun i ↦ (BigFppfOver.toScheme B S hS).map
              ((SmallEtale.toOver B S hS F).map (a i).left)) ∈
          Scheme.fppfPrecoverage
            ((BigFppfOver.toScheme B S hS).obj
              ((SmallEtale.toOver B S hS F).obj (Over.mk f).left)) := by
  rw [GrothendieckTopology.mem_over_iff] at hS'
  obtain ⟨n, z, φ, haff, hmem, hcov, hetale⟩ :=
    exists_finite_affine_etale_ofArrows_le B S hS F hy hS'
  refine ⟨n, fun i ↦ Over.mk (φ i ≫ f), fun i ↦ Over.homMk (φ i), haff,
    fun i ↦ (Sieve.overEquiv_iff S' (φ i)).1 (hmem i), ?_, ?_⟩
  · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact hcov
  · exact Scheme.etalePrecoverage_le_fppfPrecoverage _ hetale

/-- Every covering of an affine chart has a finite subcovering. -/
theorem hasFiniteSubcovering (x : SmallEtale B S hS F)
    (hx : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj x))) :
    (SmallEtale.topology B S hS F).HasFiniteSubcovering x := by
  intro Sv hSv
  obtain ⟨n, z, φ, -, hmem, hcov, -⟩ :=
    exists_finite_affine_etale_ofArrows_le B S hS F hx hSv
  exact ⟨n, z, φ, hmem, hcov⟩

/-- Every covering of an affine object of a localization has a finite subcovering. -/
theorem hasFiniteSubcovering_over {x : SmallEtale B S hS F} (W : Over x)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W.left))) :
    ((SmallEtale.topology B S hS F).over x).HasFiniteSubcovering W :=
  (SmallEtale.topology B S hS F).hasFiniteSubcovering_over W
    (hasFiniteSubcovering B S hS F W.left hW)

end SmallEtale

end Space

end AlgebraicGeometry

end
