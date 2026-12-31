/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertPointAddition.lean
StacksFrontier/AlgebraicGeometry/Picard/PointIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; parts of two files in one; names,
texts, proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Basic
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.IdealSheaf

/-!
# The graph of a relative point

Let $X$ and $T$ be schemes over $S$ and $x : T \to X$ a morphism over $S$. The graph
$\Gamma_x : T \to X \times_S T$ is a section of the projection to $T$. If it is a closed immersion,
then its image is a closed subscheme of $X \times_S T$ that is finite locally free of degree one
over $T$, and is compatible with base change.

## Main definitions

* `DCAG.Hilbert.pointGraph`: the graph of $x$.
* `DCAG.Hilbert.pointIdeal`: its ideal sheaf.

## Main results

* `DCAG.Hilbert.pointIdeal_comap_familyBaseChangeMap`: the ideal sheaf is compatible with base
  change.
* `DCAG.Hilbert.isFiniteLocallyFreeOfRank_pointIdeal`: the closed subscheme is finite locally free
  of degree one.
* `DCAG.Hilbert.isClosedImmersion_pointGraph_of_isSeparated`,
  `DCAG.Hilbert.isClosedImmersion_pointGraph_of_le`: the graph is closed if $X$ is separated over
  $S$ or if the graph lies in a Hilbert family.

## References

* [Stacks Project, Tag 0B9G](https://stacks.math.columbia.edu/tag/0B9G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}} (X T : Over S)

/-- The graph `T ⟶ X ×_S T` of a morphism `x : T ⟶ X` over `S`. -/
def pointGraph (x : T ⟶ X) : T.left ⟶ ((Over.pullback T.hom).obj X).left :=
  pullback.lift x.left (𝟙 T.left) (by simp)

/-- The first component of the graph of `x` is `x`. -/
@[reassoc (attr := simp)]
theorem pointGraph_comp_fst (x : T ⟶ X) : pointGraph X T x ≫ pullback.fst X.hom T.hom = x.left :=
  pullback.lift_fst _ _ _

/-- The graph of `x` is a section of `X ×_S T ⟶ T`. -/
@[reassoc (attr := simp)]
theorem pointGraph_comp_snd (x : T ⟶ X) :
    pointGraph X T x ≫ pullback.snd X.hom T.hom = 𝟙 T.left :=
  pullback.lift_snd _ _ _

/-- The graph of `x` is a section of the structure morphism of `X ×_S T` over `T`. -/
@[reassoc]
theorem pointGraph_comp_hom (x : T ⟶ X) :
    pointGraph X T x ≫ ((Over.pullback T.hom).obj X).hom = 𝟙 T.left :=
  pointGraph_comp_snd X T x

/-- **The ideal sheaf on `X ×_S T` of the graph of `x : T ⟶ X`.** -/
def pointIdeal (x : T ⟶ X) : ((Over.pullback T.hom).obj X).left.IdealSheafData :=
  (pointGraph X T x).ker

variable {T}

/-- The graph is compatible with base change. -/
theorem pointGraph_comp_familyBaseChangeMap {T' : Over S} (g : T' ⟶ T) (x : T ⟶ X) :
    pointGraph X T' (g ≫ x) ≫ familyBaseChangeMap X g = g.left ≫ pointGraph X T x := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, familyBaseChangeMap_fst, pointGraph_comp_fst, Category.assoc,
      pointGraph_comp_fst, Over.comp_left]
  · rw [Category.assoc, familyBaseChangeMap_snd, pointGraph_comp_snd_assoc, Category.assoc,
      pointGraph_comp_snd, Category.comp_id]

/-- The graph of `g ≫ x` is the base change of the graph of `x` along `X ×_S T' ⟶ X ×_S T`. -/
theorem isPullback_pointGraph {T' : Over S} (g : T' ⟶ T) (x : T ⟶ X) :
    IsPullback (pointGraph X T' (g ≫ x)) g.left (familyBaseChangeMap X g) (pointGraph X T x) := by
  refine (IsPullback.of_bot (h₁₁ := g.left) (h₃₁ := g.left) ?_
    (pointGraph_comp_familyBaseChangeMap X g x).symm (isPullback_familyBaseChangeMap X g)).flip
  rw [pointGraph_comp_hom, pointGraph_comp_hom]
  exact IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩

/-- **The ideal sheaf of the graph is compatible with base change**, if the graph is closed. -/
theorem pointIdeal_comap_familyBaseChangeMap {T' : Over S} (g : T' ⟶ T) (x : T ⟶ X)
    [IsClosedImmersion (pointGraph X T x)] :
    (pointIdeal X T x).comap (familyBaseChangeMap X g) = pointIdeal X T' (g ≫ x) :=
  IsClosedImmersion.ker_comap_of_isPullback (isPullback_pointGraph X g x)

variable (T)

/-- The closed subscheme of the graph is isomorphic to `T`, if the graph is closed. -/
theorem isIso_subschemeι_pointIdeal_comp (x : T ⟶ X) [IsClosedImmersion (pointGraph X T x)] :
    IsIso ((pointIdeal X T x).subschemeι ≫ ((Over.pullback T.hom).obj X).hom) := by
  have : IsIso ((pointGraph X T x).toImage ≫ (pointGraph X T x).imageι ≫
      ((Over.pullback T.hom).obj X).hom) := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, pointGraph_comp_hom]
    infer_instance
  exact IsIso.of_isIso_comp_left (pointGraph X T x).toImage
    ((pointGraph X T x).imageι ≫ ((Over.pullback T.hom).obj X).hom)

/-- **The closed subscheme of the graph is finite locally free of degree one over `T`**, if the
graph is closed. -/
theorem isFiniteLocallyFreeOfRank_pointIdeal (x : T ⟶ X)
    [IsClosedImmersion (pointGraph X T x)] :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank
      ((pointIdeal X T x).subschemeι ≫ ((Over.pullback T.hom).obj X).hom) 1 :=
  have := isIso_subschemeι_pointIdeal_comp X T x
  DCAG.Morphisms.isFiniteLocallyFreeOfRank_one_of_isIso _

/-- The graph of a morphism to a separated scheme is closed. -/
theorem isClosedImmersion_pointGraph_of_isSeparated [IsSeparated X.hom] (x : T ⟶ X) :
    IsClosedImmersion (pointGraph X T x) :=
  have : IsSeparated ((Over.pullback T.hom).obj X).hom :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom T.hom))
  DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section _ _
    (pointGraph_comp_hom X T x)

variable {X T}

/-- **The graph of `x` is closed if it lies in a Hilbert family.** -/
theorem isClosedImmersion_pointGraph_of_le {n : ℕ} (D : HilbertFamily X T n) (x : T ⟶ X)
    (h : D.ideal ≤ pointIdeal X T x) : IsClosedImmersion (pointGraph X T x) := by
  obtain ⟨a, ha⟩ := (IsClosedImmersion.exists_comp_eq_iff_ker_le D.ideal.subschemeι
    (pointGraph X T x)).mpr (D.ideal.ker_subschemeι.trans_le h)
  have := D.isFiniteLocallyFreeOfRank.toIsAffineHom
  have := IsSeparated.of_isAffineHom (D.ideal.subschemeι ≫ ((Over.pullback T.hom).obj X).hom)
  have := DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section
    (D.ideal.subschemeι ≫ ((Over.pullback T.hom).obj X).hom) a
    (by rw [← Category.assoc, ha, pointGraph_comp_hom])
  rw [← ha]
  infer_instance

end DCAG.Hilbert

end
