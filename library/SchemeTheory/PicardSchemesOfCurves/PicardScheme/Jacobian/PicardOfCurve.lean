/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardOfCurve.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatDerivedPushforward
public import Mathlib.FieldTheory.IsSepClosed
public import Preliminaries.SheavesOfModules.PicardGroup.PullbackHom
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.GroupoidSchemes.Subgroups.Defs
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.AbelBirational
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardSchemeStructure
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.ConstructionsOfSchemes.F6Rank128.FiberResidueField
import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Representable
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CurveBridges
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardRepresentable
import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed
import SchemeTheory.Varieties.SmoothOverField.DenseSeparableClosedPoints

/-!
# The Picard scheme of a smooth projective curve over a separably closed field

Let $k$ be a separably closed field and $X$ a smooth projective curve of genus $g$ over $k$. Then
$X$ is geometrically irreducible and has a rational point $\sigma$. The rigidified Picard functor of
$X$ is represented by a group scheme $P$. It is the disjoint union of the components $P^d$ of degree
$d$, which are smooth proper varieties of dimension $g$. The component $P^0$ is an open subgroup
scheme. The Abel morphisms $\gamma_d$ from the Hilbert schemes to $P^d$ are surjective for
$d \ge g$, and $\gamma_g$ is birational.

## Main results

* `DCAG.RigidifiedPicard.exists_section_of_smooth_of_isSepClosed`: the rational point.
* `DCAG.RigidifiedPicard.exists_picardScheme`: the Picard scheme.

## References

* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

/-- A nonempty smooth scheme over a separably closed field $k$ has a rational point: it has a closed
point whose residue field is a finite separable extension of $k$. -/
@[sga "6 X 7.18.2" "(a), special case"]
theorem exists_section_of_smooth_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] [Nonempty X] :
    ∃ σ : Spec (.of k) ⟶ X, σ ≫ f = 𝟙 _ := by
  obtain ⟨x, -, hfin, hsep⟩ :=
    (dense_closedPoints_with_finite_separable_residueField_of_smooth f).nonempty
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have : IsIso (CommRingCat.ofHom (algebraMap k (X.residueField x))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (IsSepClosed.algebraMap_bijective k (X.residueField x))
  refine ⟨Spec.map (inv (CommRingCat.ofHom (algebraMap k (X.residueField x)))) ≫
    X.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← SpecMap_algebraMap_residueField f x, ← Spec.map_comp, IsIso.hom_inv_id,
    Spec.map_id]

/-- A curve over a separably closed field is geometrically irreducible. -/
@[ega "IV 4.4.4" "special case"]
theorem geometricallyIrreducible_of_isCurve_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsCurve k f] : GeometricallyIrreducible f :=
  geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f

/-- The fibres of a curve over a field have dimension at most one. -/
theorem topologicalKrullDim_fiber_le_one_of_isCurve (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsCurve k f] (s : Spec (.of k)) :
    topologicalKrullDim ↥(f.fiber s) ≤ 1 :=
  (topologicalKrullDim_fiber_spec f s).trans_le
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le

/-- Let $k$ be separably closed and let $X$ be a smooth projective curve of genus $g$ over $k$.
There are a rational point $\sigma$ of $X$ and a group scheme $P$ over $k$ that represents the
rigidified Picard functor $\operatorname{Pic}_{X/k,\sigma} \cong \operatorname{Pic}_{X/k}$ such
that:

1. $P$ is the disjoint union of the open and closed subschemes $P^d$, and each $P^d$ is a proper
   variety that is smooth of relative dimension $g$ over $k$ and has dimension $g$;
2. the rational points of $P^d$ are the Picard classes of $X$ of degree $d$;
3. $P^0$ is an open subgroup scheme of $P$;
4. if $H_d$ represents the Hilbert functor of degree $d$, then the Abel morphism
   $\gamma_d : H_d \to P^d$ sends a divisor $D$ to the rigidified class of $\mathcal{O}(D)$;
5. $\gamma_d$ is surjective for $d \ge g$;
6. $\gamma_g$ is birational.

This is [Stacks, Tag 0BA0]; of its part (5) only the surjectivity is stated. -/
theorem exists_picardScheme (k : Type u) [Field k] [IsSepClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsCurve k f] [Smooth f] (hproj : IsProjectiveMorphism f) :
    haveI : IsProper f := isProper_of_isProjectiveMorphism f hproj
    haveI : GeometricallyIrreducible f := geometricallyIrreducible_of_isCurve_of_isSepClosed k f
    haveI : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_one_of_isCurve k f
    ∃ (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (P : Grp (Over (Spec (.of k))))
      (e : yonedaGrp.obj P ≅ functor f σ hσ),
      -- (1)
      (∀ d d' : ℤ, d ≠ d' → Disjoint
        (degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d : Set P.X.left)
        (degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d')) ∧
      (⨆ d, degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d = ⊤) ∧
      (∀ d : ℤ,
        IsClopen (degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d :
          Set P.X.left) ∧
        IsProperVariety k
          ((degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d).ι ≫
            P.X.hom) ∧
        SmoothOfRelativeDimension (genus f)
          ((degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d).ι ≫
            P.X.hom) ∧
        topologicalKrullDim
          (degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d) =
            (genus f : WithBot ℕ∞)) ∧
      -- (2)
      (∀ d : ℤ, Set.BijOn (pointClassOf f σ hσ P e)
        {r | Set.range r.left ⊆
          (degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d :
            Set P.X.left)}
        {c | invertibleCurveDegreeHom k f (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le
          c = d}) ∧
      -- (3)
      (∃ K : OpenSubgroupScheme P, ∃ i : degreeLocusOver f
          (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e 0 ≅ K.carrier.X,
        degreeLocusι f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e 0 =
          i.hom ≫ K.ι.hom.hom) ∧
      ∀ (H : ℕ → Over (Spec (.of k)))
        (hH : ∀ d, DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) (H d) d),
        -- (4)
        (∀ d : ℕ,
          abelMorphismDegree f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e
              (hH d) ≫
            (degreeLocus f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e d).ι =
              (abelMorphismFull f σ hσ (hH d) P e).left ∧
          ∀ {T : Over (Spec (.of k))} (m : T ⟶ H d),
            (e.hom.app (op T)).hom (m ≫ abelMorphismFull f σ hσ (hH d) P e) =
              abelElementFull f σ hσ (hH d) m) ∧
        -- (5), surjectivity
        (∀ d : ℕ, genus f ≤ d → Surjective
          (abelMorphismDegree f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ P e
            (hH d))) ∧
        -- (6)
        IsBirational (abelMorphismDegree f (topologicalKrullDim_fiber_le_one_of_isCurve k f) σ hσ
          P e (hH (genus f))) := by
  have : IsProper f := isProper_of_isProjectiveMorphism f hproj
  have : GeometricallyIrreducible f := geometricallyIrreducible_of_isCurve_of_isSepClosed k f
  have : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_one_of_isCurve k f
  have hdim := topologicalKrullDim_fiber_le_one_of_isCurve k f
  obtain ⟨σ, hσ⟩ := exists_section_of_smooth_of_isSepClosed k f
  obtain ⟨P, ⟨e⟩, hP⟩ := exists_smooth_grp_iso_functor f σ hσ
  have : Smooth P.X.hom := SmoothOfRelativeDimension.smooth (genus f) P.X.hom
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension (genus f)) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  exact ⟨σ, hσ, P, e, fun _ _ ↦ degreeLocus_disjoint f hdim σ hσ P e,
    iSup_degreeLocus f hdim σ hσ P e, fun d ↦ ⟨isClopen_degreeLocus f hdim σ hσ P e d,
      isProperVariety_degreeLocus f hdim σ hσ P e d, IsZariskiLocalAtSource.comp hP _,
      topologicalKrullDim_degreeLocus_eq f hdim σ hσ P e d⟩,
    bijOn_pointClassOf f hdim σ hσ P e _,
    exists_openSubgroupScheme_degreeLocus_zero f hdim σ hσ P e, fun H hH ↦
      ⟨fun d ↦ ⟨abelMorphismDegree_ι f hdim σ hσ P e (hH d),
        homElt_comp_abelMorphismFull f σ hσ (hH d) P e⟩,
      fun d ↦ surjective_abelMorphismDegree f hdim σ hσ P e (hH d),
      isBirational_abelMorphismDegree f hdim σ hσ P e H hH⟩⟩

end DCAG.RigidifiedPicard

end
