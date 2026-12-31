/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/GeometryCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumEffective
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# Charts through an étale morphism, and the points of an elementary square

## Main results

* `AlgebraicGeometry.Space.exists_hom_smallEtalePostcomp_of_mem_range`: let `g : Z ⟶ W` be étale and
  `x` a point of a chart of `W` over the image of `g`; then a chart through `x` factors through a
  chart of `Z`.
* `AlgebraicGeometry.Space.mem_range_or_mem_range_of_isElementaryDistinguishedSquare`: the two
  members of an elementary distinguished square cover the points of the space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `g : Z ⟶ W` be an étale morphism of algebraic spaces, `T` an étale chart of `W` and `x` a
point of `T` over the image of `g`. Then there is a morphism of charts `T' ⟶ T` with `x` in its
image and a morphism from `T'` to a chart of `Z`, seen as a chart of `W`. -/
theorem exists_hom_smallEtalePostcomp_of_mem_range {W Z : AlgebraicSpaces B S hS} (g : Z ⟶ W)
    (hg : IsEtale B S hS g.hom) (T : SmallEtale B S hS W.1)
    (x : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS W.1).obj T))
    (hx : pointsMap B S hS _ T.1.hom ((pointsEquivScheme B S hS T.1.left).symm x) ∈
      Set.range (pointsMap B S hS Z.1 g.hom)) :
    ∃ (T' : SmallEtale B S hS W.1) (k : T' ⟶ T) (T'' : SmallEtale B S hS Z.1),
      Nonempty (T' ⟶ (smallEtalePostcomp B S hS g hg).obj T'') ∧
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS W.1).map k)) := by
  set c := sumAtlasChart B S hS Z
  have hc : IsSurjective B S hS c.1.hom := sumAtlasChart_isSurjective B S hS Z
  set P := (smallEtalePostcomp B S hS g hg).obj c
  have hrep : yoneda.relativelyRepresentable P.1.hom := P.property.rep
  set q : hrep.pullback T.1.hom ⟶ T.1.left := hrep.snd T.1.hom
  set p : hrep.pullback T.1.hom ⟶ P.1.left := hrep.fst' T.1.hom with hp
  have hw : yoneda.map p ≫ P.1.hom = yoneda.map q ≫ T.1.hom := by
    rw [hp, Functor.relativelyRepresentable.map_fst']
    exact hrep.w T.1.hom
  have hqEtale : Etale ((BigFppfOver.toScheme B S hS).map q) :=
    P.property.property T.1.hom (hrep.fst T.1.hom) (hrep.snd T.1.hom) (hrep.isPullback T.1.hom)
  let Vc : SmallEtale B S hS W.1 :=
    ⟨CostructuredArrow.mk (yoneda.map q ≫ T.1.hom),
      etale_comp_of_scheme B S hS q T.1.hom hqEtale T.property⟩
  refine ⟨Vc, ObjectProperty.homMk (CostructuredArrow.homMk q rfl), c,
    ⟨ObjectProperty.homMk (CostructuredArrow.homMk p hw)⟩, ?_⟩
  set t := (pointsEquivScheme B S hS T.1.left).symm x
  obtain ⟨z, hz⟩ := hx
  obtain ⟨a, ha⟩ := hc z
  have hat : pointsMap B S hS _ P.1.hom a = pointsMap B S hS _ T.1.hom t := by
    change pointsMap B S hS _ (c.1.hom ≫ g.hom) a = _
    rw [pointsMap_comp_apply, ha, hz]
  obtain ⟨w, -, hw2⟩ := exists_points_of_isPullback B S hS (hrep.isPullback T.1.hom) a t hat
  refine ⟨pointsToScheme B S hS _ w, ?_⟩
  have h1 := pointsToScheme_pointsMap_yoneda B S hS q w
  rw [hw2] at h1
  change (BigFppfOver.toScheme B S hS).map q (pointsToScheme B S hS _ w) = x
  rw [← h1]
  exact (pointsEquivScheme B S hS T.1.left).apply_symm_apply x

/-- Every point of the ambient space of an elementary distinguished square lies in the open subspace
or in the image of the étale morphism. -/
theorem mem_range_or_mem_range_of_isElementaryDistinguishedSquare
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) (x : points B S hS W) :
    x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) ∨
      x ∈ Set.range (pointsMap B S hS V f) := by
  classical
  by_cases hx : x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι)
  · exact Or.inl hx
  · right
    set D := reducedClosedSubspace B S hS W hW
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ h.isClosedComplement
    have hxD : x ∈ Set.range (pointsMap B S hS D.toFunctor D.ι) := by
      rwa [range_pointsMap_ι_reducedClosedSubspace]
    obtain ⟨z, rfl⟩ := hxD
    have : IsIso (D.fromPreimage f) := h.isIsoOverComplement
    obtain ⟨p, hp⟩ := pointsMap_surjective_of_isIso B S hS (D.fromPreimage f) z
    refine ⟨pointsMap B S hS (D.preimage f).toFunctor (D.preimage f).ι p, ?_⟩
    rw [← pointsMap_comp_apply, ← Subfunctor.fromPreimage_ι, pointsMap_comp_apply, hp]

end AlgebraicGeometry.Space
