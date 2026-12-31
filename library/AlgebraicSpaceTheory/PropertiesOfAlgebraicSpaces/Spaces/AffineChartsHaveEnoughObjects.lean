/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartsHaveEnoughObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Coverings of étale charts by affine charts

## Main definitions

* `AlgebraicGeometry.Space.chartFamily`: a family of étale morphisms to the scheme of a chart, as a
  family of charts.

## Main results

* `AlgebraicGeometry.Space.hasEnoughObjects_isAffineChart`: every étale chart has a covering by
  affine charts.

## References

* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
* [Stacks Project, Tag 090L](https://stacks.math.columbia.edu/tag/090L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The composite of an étale morphism of schemes with a chart, as a chart. -/
noncomputable def chartComp {X : SmallEtale B S hS F} {Y : B.Schemes}
    (f : Y ⟶ (SmallEtale.toSchemes B S hS F).obj X)
    (hf : AlgebraicGeometry.Etale (B.inclusion.map f)) : SmallEtale B S hS F :=
  ⟨CostructuredArrow.mk
      (yoneda.map (Over.homMk f (by rfl) :
          (Over.mk (f ≫ X.1.left.hom) : BigFppfOver B S hS) ⟶ X.1.left) ≫ X.1.hom),
    etale_comp_of_scheme B S hS _ X.1.hom hf X.property⟩

/-- The morphism from `chartComp` to the chart. -/
noncomputable def chartCompHom {X : SmallEtale B S hS F} {Y : B.Schemes}
    (f : Y ⟶ (SmallEtale.toSchemes B S hS F).obj X)
    (hf : AlgebraicGeometry.Etale (B.inclusion.map f)) :
    chartComp B S hS F f hf ⟶ X :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (Over.homMk f (by rfl) :
      (Over.mk (f ≫ X.1.left.hom) : BigFppfOver B S hS) ⟶ X.1.left) (by rfl))

/-- A family of étale morphisms to the scheme of a chart `X`, as a family of charts over `X`. -/
noncomputable def chartFamily {X : SmallEtale B S hS F} {I : Type w} (Y : I → B.Schemes)
    (f : ∀ i, Y i ⟶ (SmallEtale.toSchemes B S hS F).obj X)
    (hf : ∀ i, AlgebraicGeometry.Etale (B.inclusion.map (f i))) :
    PreZeroHypercover.{w} X where
  I₀ := I
  X i := chartComp B S hS F (f i) (hf i)
  f i := chartCompHom B S hS F (f i) (hf i)

/-- A morphism of schemes `Y i ⟶ Y' j` over the scheme of `X` gives a morphism over `X` between the
members of the two families of charts. -/
theorem chartFamily_factor {X : SmallEtale B S hS F} {I : Type w} {I' : Type w'}
    (Y : I → B.Schemes) (f : ∀ i, Y i ⟶ (SmallEtale.toSchemes B S hS F).obj X)
    (hf : ∀ i, AlgebraicGeometry.Etale (B.inclusion.map (f i)))
    (Y' : I' → B.Schemes) (f' : ∀ j, Y' j ⟶ (SmallEtale.toSchemes B S hS F).obj X)
    (hf' : ∀ j, AlgebraicGeometry.Etale (B.inclusion.map (f' j)))
    (i : I) (j : I') (g : Y i ⟶ Y' j) (hg : g ≫ f' j = f i) :
    ∃ φ : (chartFamily B S hS F Y f hf).X i ⟶ (chartFamily B S hS F Y' f' hf').X j,
      φ ≫ (chartFamily B S hS F Y' f' hf').f j = (chartFamily B S hS F Y f hf).f i := by
  have hcomm : g ≫ (Over.mk (f' j ≫ X.1.left.hom) : BigFppfOver B S hS).hom =
      (Over.mk (f i ≫ X.1.left.hom) : BigFppfOver B S hS).hom := by
    change g ≫ f' j ≫ X.1.left.hom = f i ≫ X.1.left.hom
    rw [← Category.assoc, hg]
  let ψ : (Over.mk (f i ≫ X.1.left.hom) : BigFppfOver B S hS) ⟶
      Over.mk (f' j ≫ X.1.left.hom) := Over.homMk g hcomm
  have key : ψ ≫ (Over.homMk (f' j) (by rfl) :
      (Over.mk (f' j ≫ X.1.left.hom) : BigFppfOver B S hS) ⟶ X.1.left) =
      (Over.homMk (f i) (by rfl) :
        (Over.mk (f i ≫ X.1.left.hom) : BigFppfOver B S hS) ⟶ X.1.left) :=
    Over.OverMorphism.ext (by simpa [ψ] using hg)
  refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk ψ ?_), ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (fun m ↦ yoneda.map m ≫ X.1.hom) key)
  · exact ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ key)

/-- Every étale chart of `F` has a covering by affine charts, indexed in the universe of the site.
-/
theorem hasEnoughObjects_isAffineChart :
    (SmallEtale.topology B S hS F).HasEnoughObjects (IsAffineChart B S hS F) := by
  intro X
  let T : B.Schemes := (SmallEtale.toSchemes B S hS F).obj X
  let A := (B.inclusion.obj T).affineOpenCover
  have hA (j : A.I₀) : AlgebraicGeometry.IsOpenImmersion (A.openCover.f j) :=
    A.openCover.map_prop j
  let Y (j : A.I₀) : B.Schemes := B.obj (Scheme.size_lt_of_isOpenImmersion (A.openCover.f j)
    T.property : B.Contains (A.openCover.X j))
  let f (j : A.I₀) : Y j ⟶ T := ObjectProperty.homMk (A.openCover.f j)
  have hf (j : A.I₀) : AlgebraicGeometry.Etale (B.inclusion.map (f j)) :=
    inferInstanceAs (AlgebraicGeometry.Etale (A.openCover.f j))
  let E := chartFamily B S hS F Y f hf
  refine ⟨A.I₀, E.X, E.f, ?_, fun j ↦ Scheme.isAffine_affineOpenCover _ A j⟩
  refine (SmallEtale.mem_topology_iff_exists_mem_range B S hS F _).2 fun x ↦ ?_
  obtain ⟨j, y, hy⟩ := A.openCover.exists_eq x
  exact ⟨E.X j, E.f j, Sieve.le_generate _ _ _ ⟨j⟩, y, hy⟩

end AlgebraicGeometry.Space
