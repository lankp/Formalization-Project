/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.Limits
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The affine objects of a big fppf site

A sheaf on the big fppf site over a scheme `S` is determined by its restriction to the affine
schemes over `S`.

## Main results

* `AlgebraicGeometry.exists_standardFppf_refinement`: every covering sieve of an affine scheme
  contains a standard fppf covering.
* `AlgebraicGeometry.bigAffineFppfInclusion_isCocontinuous`,
  `AlgebraicGeometry.bigAffineFppfInclusion_isDenseSubsite`: the inclusion of the big affine fppf
  site is cocontinuous and a dense subsite, so the categories of sheaves are equivalent.

## References

* [Stacks Project, Tag 021P](https://stacks.math.columbia.edu/tag/021P)
* [Stacks Project, Tag 021V](https://stacks.math.columbia.edu/tag/021V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry

/-- A finite family is a standard fppf covering if it has, up to isomorphism, the same members as a
standard fppf covering. -/
private theorem IsStandardFppfCovering.of_iso {T : Scheme.{u}} {I J : Type*} [Finite J]
    {X : I → Scheme.{u}} {f : ∀ i, X i ⟶ T} {Y : J → Scheme.{u}} {g : ∀ j, Y j ⟶ T}
    (h : IsStandardFppfCovering X f)
    (hJ : ∀ j, ∃ i, ∃ e : X i ≅ Y j, e.hom ≫ g j = f i)
    (hI : ∀ i, ∃ j, ∃ e : X i ≅ Y j, e.hom ≫ g j = f i) :
    IsStandardFppfCovering Y g where
  finite_index := inferInstance
  affine_target := h.affine_target
  affine_source j := by
    obtain ⟨i, e, -⟩ := hJ j
    have := h.affine_source i
    exact IsAffine.of_isIso e.inv
  flat j := by
    obtain ⟨i, e, he⟩ := hJ j
    have := h.flat i
    rw [(Iso.eq_inv_comp e).2 he]
    infer_instance
  finite_presentation j := by
    obtain ⟨i, e, he⟩ := hJ j
    obtain ⟨_, _, _⟩ := h.finite_presentation i
    rw [(Iso.eq_inv_comp e).2 he]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  jointly_surjective := by
    refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (h.jointly_surjective.ge (Set.mem_univ x))
    obtain ⟨j, e, he⟩ := hI i
    exact Set.mem_iUnion.2 ⟨j, e.hom y, by rwa [← Scheme.Hom.comp_apply, he]⟩

/-- Every fppf covering of an affine scheme has a refinement by a standard fppf covering. -/
private theorem exists_standardFppf_hom {T : Scheme.{u}} [IsAffine T]
    (U : T.Cover.{w} Scheme.fppfPrecoverage) :
    ∃ P : PreZeroHypercover.{w} T, P.presieve₀ ∈ Scheme.fppfPrecoverage T ∧
      IsStandardFppfCovering P.X P.f ∧ Nonempty (P.Hom U.toPreZeroHypercover) := by
  have hU := (Scheme.presieve₀_mem_precoverage_iff U.toPreZeroHypercover).1 U.mem₀
  have : MorphismProperty.RespectsLeft (@Flat ⊓ @LocallyOfFinitePresentation) @IsOpenImmersion :=
    ⟨fun i hi f hf ↦ have : IsOpenImmersion i := hi
      ⟨MorphismProperty.comp_mem @Flat i f inferInstance hf.1,
        MorphismProperty.comp_mem @LocallyOfFinitePresentation i f inferInstance hf.2⟩⟩
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage :=
    inferInstanceAs (Scheme.JointlySurjective (Scheme.precoverage _))
  have : QuasiCompactCover U.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap fun i ↦ by
      obtain ⟨_, _⟩ := hU.2 i
      exact (U.f i).isOpenMap
  obtain ⟨V, φ, hV, -⟩ := QuasiCompactCover.exists_hom U
  refine ⟨V.cover.toPreZeroHypercover, V.cover.mem₀,
    ⟨hV, inferInstance, fun i ↦ isAffine_Spec (V.X i), fun i ↦ (V.map_prop i).1, fun i ↦ ?_,
      Set.eq_univ_iff_forall.2 fun x ↦ Set.mem_iUnion.2 ?_⟩, ⟨φ⟩⟩
  · have : IsAffine (V.cover.X i) := isAffine_Spec (V.X i)
    exact ⟨(V.map_prop i).2, inferInstance, inferInstance⟩
  · exact ((Scheme.presieve₀_mem_precoverage_iff V.cover.toPreZeroHypercover).1 V.cover.mem₀).1 x

/-- Every covering sieve of an affine object of a big fppf site contains the members of a covering
of the site that is a standard fppf covering. -/
theorem exists_standardFppf_refinement (B : BigFppfSite.{u})
    {T : B.Schemes} [IsAffine (B.inclusion.obj T)] {R : Sieve T} (hR : R ∈ B.topology T) :
    ∃ Q : PreZeroHypercover T, B.IsCovering ⟨T, Q⟩ ∧
      IsStandardFppfCovering
        (fun i ↦ B.inclusion.obj (Q.X i)) (fun i ↦ B.inclusion.map (Q.f i)) ∧
      Q.presieve₀ ≤ R := by
  obtain ⟨E, hE, hER⟩ := Space.exists_covering_refining_sieve B hR
  obtain ⟨P, hP, hPs, ⟨φ⟩⟩ := exists_standardFppf_hom
    (⟨E.map B.inclusion, (E.presieve₀_map (F := B.inclusion)).symm ▸
      Precoverage.mem_comap_iff.1 (B.isFppfCovering_of_isCovering hE)⟩ :
      (B.inclusion.obj T).Cover Scheme.fppfPrecoverage)
  obtain ⟨W, hW, ⟨α, hα⟩, -⟩ :=
    exists_isCovering_tautologicallyEquivalent_standardFppfCovering B T P hP hPs
  have := hPs.finite_index
  let Q : PreZeroHypercover T := ⟨Set.range α, fun i ↦ W.X i.1, fun i ↦ W.f i.1⟩
  have hQ (j : Q.I₀) : ∃ i, ∃ e : P.X i ≅ B.inclusion.obj (Q.X j),
      e.hom ≫ B.inclusion.map (Q.f j) = P.f i := by
    obtain ⟨_, i, rfl⟩ := j
    exact ⟨i, hα i⟩
  have : Finite Q.I₀ := inferInstanceAs (Finite (Set.range α))
  have hQs := hPs.of_iso hQ fun i ↦ ⟨⟨α i, i, rfl⟩, hα i⟩
  refine ⟨Q, ⟨?_, (Cardinal.mk_le_of_injective Subtype.val_injective).trans hW.2⟩, hQs, ?_⟩
  · refine Precoverage.mem_comap_iff.2 ?_
    rw [← PreZeroHypercover.presieve₀_map]
    exact (Scheme.presieve₀_mem_precoverage_iff (Q.map B.inclusion)).2
      ⟨fun x ↦ Set.mem_iUnion.1 (hQs.jointly_surjective.ge (Set.mem_univ x)),
        fun i ↦ ⟨hQs.flat i, (hQs.finite_presentation i).1⟩⟩
  · rw [Presieve.ofArrows_le_iff]
    intro j
    obtain ⟨i, e, he⟩ := hQ j
    obtain ⟨q, hq⟩ : ∃ q : P.X i ⟶ B.inclusion.obj (E.X (φ.s₀ i)),
        q ≫ B.inclusion.map (E.f (φ.s₀ i)) = P.f i := ⟨φ.h₀ i, φ.w₀ i⟩
    have h : B.inclusion.preimage (e.inv ≫ q) ≫ E.f (φ.s₀ i) = Q.f j :=
      B.inclusion.map_injective <| by
        rw [Functor.map_comp, Functor.map_preimage, Category.assoc, hq, Iso.inv_comp_eq, he]
    exact h ▸ R.downward_closed (hER _ _ ⟨φ.s₀ i⟩) _

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Every object of the big fppf site over `S` has a covering by affine schemes. -/
private theorem bigAffineFppfInclusion_isCoverDense :
    (BigAffineFppf.inclusion B S hS).IsCoverDense (BigFppfOver.topology B S hS) where
  is_cover X := by
    let U := (B.inclusion.obj X.left).affineOpenCover.openCover
    obtain ⟨W, hW, -, β, hβ⟩ := exists_isCovering_tautologicallyEquivalent_openCover B X.left U
    rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff]
    refine B.topology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck ⟨W, rfl, hW⟩)
    rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro j
    have hj : IsAffine (B.inclusion.obj (W.X j)) := by
      obtain ⟨e, -⟩ := hβ j
      have : IsAffine (U.X (β j)) := isAffine_Spec _
      exact @IsAffine.of_isIso _ _ e.hom e.isIso_hom this
    let V : BigAffineFppf B S hS := ⟨Over.mk (W.f j ≫ X.hom), hj⟩
    exact (Sieve.overEquiv_iff _ _).2 (Presieve.in_coverByImage (BigAffineFppf.inclusion B S hS)
      (Over.homMk (W.f j) : (BigAffineFppf.inclusion B S hS).obj V ⟶ X))

/-- The inclusion of the big affine fppf site over `S` into the big fppf site is cocontinuous. -/
@[stacks 021V "cocontinuity"]
instance bigAffineFppfInclusion_isCocontinuous :
    (BigAffineFppf.inclusion B S hS).IsCocontinuous
      (BigAffineFppf.topology B S hS) (BigFppfOver.topology B S hS) where
  cover_lift := by
    intro X R hR
    have : IsAffine (B.inclusion.obj ((BigAffineFppf.inclusion B S hS).obj X).left) := X.property
    obtain ⟨Q, hQ, hQs, hQR⟩ :=
      exists_standardFppf_refinement B ((GrothendieckTopology.mem_over_iff _ _).1 hR)
    let V : PreZeroHypercover X :=
      ⟨Q.I₀, fun i ↦ ⟨Over.mk (Q.f i ≫ X.obj.hom), hQs.affine_source i⟩,
        fun i ↦ ObjectProperty.homMk (Over.homMk (Q.f i) rfl)⟩
    refine (BigAffineFppf.topology B S hS).superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck ⟨V, rfl, hQ, hQs⟩)
    rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i ↦ (Sieve.overEquiv_iff R (Q.f i)).1 (hQR _ _ ⟨i⟩)

/-- The inclusion of the big affine fppf site over `S` preserves fibre products. -/
private theorem preservesPullbacks_bigAffineFppfInclusion :
    PreservesLimitsOfShape WalkingCospan (BigAffineFppf.inclusion B S hS) := by
  have : ReflectsLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_reflectsLimitsOfShape _ _
  have : PreservesLimitsOfShape WalkingCospan
      (BigAffineFppf.inclusion B S hS ⋙ BigFppfOver.toScheme B S hS) :=
    preservesPullbacks_bigAffineFppfToScheme B S hS
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (BigFppfOver.toScheme B S hS)

/-- The inclusion of the big affine fppf site over `S` maps coverings to coverings. -/
private theorem bigAffineFppfInclusion_coverPreserving :
    CoverPreserving (BigAffineFppf.topology B S hS) (BigFppfOver.topology B S hS)
      (BigAffineFppf.inclusion B S hS) := by
  have := preservesPullbacks_bigAffineFppfInclusion B S hS
  refine coverPreserving_of_generators _ (BigAffineFppf.precoverage B S hS) _ fun {X R} hR ↦ ?_
  obtain ⟨E, rfl, hE⟩ := hR
  rw [← Sieve.generate_map_eq_functorPushforward, ← PreZeroHypercover.presieve₀_map,
    GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate]
  refine B.topology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
    ⟨(E.map (BigAffineFppf.inclusion B S hS)).map (BigFppfOver.forget B S hS), rfl, hE.1⟩)
  rw [Sieve.generate_le_iff, PreZeroHypercover.presieve₀_map]
  exact (Presieve.map_le_functorPushforward (F := BigFppfOver.forget B S hS) _).trans
    (Sieve.le_generate _)

/-- The big affine fppf site over `S` is a dense subsite of the big fppf site, so the categories of
sheaves are equivalent. -/
@[stacks 021V "equivalence of topoi"]
instance bigAffineFppfInclusion_isDenseSubsite :
    (BigAffineFppf.inclusion B S hS).IsDenseSubsite
      (BigAffineFppf.topology B S hS) (BigFppfOver.topology B S hS) := by
  have := bigAffineFppfInclusion_isCoverDense B S hS
  refine Functor.isDenseSubsite_of_isCocontinuous _ _ _
    (bigAffineFppfInclusion_coverPreserving B S hS) (fun U' U a b hab ↦ ?_) fun U' U c ↦ ?_
  · obtain rfl := (BigAffineFppf.inclusion B S hS).map_injective hab
    simp
  · rw [← (BigAffineFppf.inclusion B S hS).map_preimage c, Functor.imageSieve_map]
    exact GrothendieckTopology.top_mem _ U'

end AlgebraicGeometry
