/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiCoveringPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.SheafFromSubsheaves
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# Zariski coverings and coverings of the space of points

## Main results

* `AlgebraicGeometry.Space.isZariskiCover_iff_iUnion_points`: a family of open subspaces of an
  algebraic space over `S` is a Zariski covering exactly when their sets of points cover its space
  of points.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A section of a coproduct of subfunctors comes from one of them. -/
private theorem exists_sigma_component
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (I : Type u) (U : I → Subfunctor F)
    (T : BigFppfOver B S hS)
    (x : (∐ fun i ↦ (U i).toFunctor).obj (Opposite.op T)) :
    ∃ i s, (Sigma.ι (fun i ↦ (U i).toFunctor) i).app (Opposite.op T) s = x := by
  obtain ⟨⟨i⟩, s, hs⟩ := Types.jointly_surjective _ (isColimitOfPreserves
    ((evaluation _ _).obj (Opposite.op T))
    (colimit.isColimit (Discrete.functor fun i ↦ (U i).toFunctor))) x
  exact ⟨i, s, hs⟩

/-- A family of morphisms of the site of schemes which is an fppf covering generates a covering
sieve. -/
private theorem generated_scheme_fppf_family_mem_topology
    (B : BigFppfSite.{u}) {X : B.Schemes} {I : Type (u + 1)}
    (V : I → B.Schemes) (f : ∀ i, V i ⟶ X)
    (hP : Presieve.ofArrows (fun i ↦ B.inclusion.obj (V i))
      (fun i ↦ B.inclusion.map (f i)) ∈
      Scheme.fppfPrecoverage (B.inclusion.obj X)) :
    Sieve.generate (Presieve.ofArrows V f) ∈ B.topology X := by
  refine B.generate_mem_topology (⟨I, V, f⟩ : PreZeroHypercover.{u + 1} X) ?_
  change (⟨I, V, f⟩ : PreZeroHypercover.{u + 1} X).presieve₀.map B.inclusion ∈
    Scheme.fppfPrecoverage (B.inclusion.obj X)
  simpa [PreZeroHypercover.map] using hP

/-- A family of morphisms of the big fppf site over `S` whose morphisms of schemes form an fppf
covering generates a covering sieve. -/
theorem generated_over_fppf_family_mem_topology
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : BigFppfOver B S hS} {I : Type (u + 1)}
    (W : I → BigFppfOver B S hS) (q : ∀ i, W i ⟶ X)
    (hP : Presieve.ofArrows (fun i ↦ B.inclusion.obj (W i).left)
      (fun i ↦ B.inclusion.map (q i).left) ∈
      Scheme.fppfPrecoverage (B.inclusion.obj X.left)) :
    Sieve.generate (Presieve.ofArrows W q) ∈
      BigFppfOver.topology B S hS X := by
  rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate,
    ← Sieve.overEquiv_generate, Sieve.overEquiv_ofArrows]
  exact generated_scheme_fppf_family_mem_topology B
    (fun i ↦ (W i).left) (fun i ↦ (q i).left) hP

/-- A family of morphisms of the big fppf site over `S` whose morphisms of schemes are open
immersions and jointly surjective generates a covering sieve. -/
private theorem generate_ofArrows_mem_topology_of_isOpenImmersion
    {T : BigFppfOver B S hS} {I : Type u} (W : I → BigFppfOver B S hS) (q : ∀ i, W i ⟶ T)
    (hopen : ∀ i, AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (q i)))
    (hcover : ∀ y, ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (q i))) :
    Sieve.generate (Presieve.ofArrows W q) ∈ BigFppfOver.topology B S hS T := by
  have hz : Presieve.ofArrows
      (fun i : ULift.{u + 1} I ↦ (BigFppfOver.toScheme B S hS).obj (W i.down))
      (fun i ↦ (BigFppfOver.toScheme B S hS).map (q i.down)) ∈
      Scheme.zariskiPrecoverage ((BigFppfOver.toScheme B S hS).obj T) := by
    rw [Scheme.ofArrows_mem_precoverage_iff (P := @AlgebraicGeometry.IsOpenImmersion)]
    exact ⟨fun y ↦ (hcover y).elim fun i hi ↦ ⟨ULift.up i, hi⟩, fun j ↦ hopen j.down⟩
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (generated_over_fppf_family_mem_topology B S hS (fun i : ULift.{u + 1} I ↦ W i.down)
      (fun i ↦ q i.down) (Scheme.zariskiPrecoverage_le_fppfPrecoverage _ hz))
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact fun j ↦ Sieve.le_generate _ _ _ (Presieve.ofArrows.mk j.down)

/-- If the points of the open subspaces `U i` cover those of `F`, then the base changes of the `U i`
along a morphism from a scheme `T` cover `T`. -/
private theorem exists_mem_range_snd_of_points_cover
    {I : Type u} {U : I → Subfunctor F} (hU : ∀ i, IsOpenSubspace B S hS (U i))
    (hcover : (⋃ i, Set.range
      (pointsMap B S hS (U i).toFunctor (U i).ι)) = Set.univ)
    {T : BigFppfOver B S hS} (f : yoneda.obj T ⟶ F) (y : (BigFppfOver.toScheme B S hS).obj T) :
    ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map ((hU i).2.1.snd f)) := by
  obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS T y
  obtain ⟨i, r, hr⟩ := Set.mem_iUnion.mp (hcover.ge (Set.mem_univ (pointsMap B S hS _ f p)))
  obtain ⟨v, -, rfl⟩ := exists_points_of_isPullback B S hS ((hU i).2.1.isPullback f) r p hr
  exact ⟨i, pointsToScheme B S hS _ v, (pointsToScheme_pointsMap_yoneda B S hS _ v).symm⟩

/-- If the points of the open subspaces `U i` cover those of `F`, then their coproduct maps locally
surjectively to `F`. -/
private theorem isLocallySurjective_sigma_desc_of_points_cover
    (I : Type u) (U : I → Subfunctor F)
    (hU : ∀ i, IsOpenSubspace B S hS (U i))
    (hcover : (⋃ i, Set.range
      (pointsMap B S hS (U i).toFunctor (U i).ι)) = Set.univ) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ (U i).ι) := by
  refine ⟨fun {T} x ↦ ?_⟩
  let f : yoneda.obj T ⟶ F := yonedaEquiv.symm x
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (generate_ofArrows_mem_topology_of_isOpenImmersion B S hS _ (fun i ↦ (hU i).2.1.snd f)
      (fun i ↦ (hU i).2.2 f _ _ ((hU i).2.1.isPullback f))
      (exists_mem_range_snd_of_points_cover B S hS F hU hcover f))
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  refine ⟨(Sigma.ι (fun k ↦ (U k).toFunctor) i).app _ (yonedaEquiv ((hU i).2.1.fst f)), ?_⟩
  change (Sigma.ι (fun k ↦ (U k).toFunctor) i ≫ Sigma.desc fun k ↦ (U k).ι).app _ _ = _
  rw [Sigma.ι_comp_desc, ← yonedaEquiv_comp, (hU i).2.1.w f, ← yonedaEquiv_naturality,
    Equiv.apply_symm_apply]

/-- If the coproduct of a family of subfunctors maps locally surjectively to `F`, then their points
cover those of `F`. -/
theorem points_cover_of_isLocallySurjective_sigma_desc
    (I : Type u) (U : I → Subfunctor F)
    (hls : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ (U i).ι)) :
    (⋃ i, Set.range (pointsMap B S hS (U i).toFunctor (U i).ι)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  let a := (FieldValuedPoint.tautological B S hS p).class B S hS _
  obtain ⟨T, h, ⟨s, hs⟩, hmem⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS
    (Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) (Sigma.desc fun i ↦ (U i).ι) p.value)
    (pointsToScheme B S hS _ a)
  obtain ⟨b, hb⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS h a hmem
  obtain ⟨i, t, rfl⟩ := exists_sigma_component B S hS I U T s
  have ht : (U i).ι.app (Opposite.op T) t = F.map h.op p.value := by
    refine Eq.trans ?_ hs
    change _ = (Sigma.ι (fun k ↦ (U k).toFunctor) i ≫ Sigma.desc fun k ↦ (U k).ι).app _ t
    rw [Sigma.ι_comp_desc]
  have hcomp : yonedaEquiv.symm t ≫ (U i).ι = yoneda.map h ≫ yonedaEquiv.symm p.value := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yonedaEquiv_naturality,
      Equiv.apply_symm_apply]
    exact ht
  refine Set.mem_iUnion.mpr ⟨i, pointsMap B S hS _ (yonedaEquiv.symm t) b, ?_⟩
  rw [pointsMap_apply_comm B S hS hcomp, hb]
  exact FieldValuedPoint.pointsMap_class_tautological B S hS p

/-- A family of open subspaces of an algebraic space over `S` is a Zariski covering exactly when the
images of their points cover its space of points. -/
@[stacks 03BZ "zariski_coverings"]
theorem isZariskiCover_iff_iUnion_points
    (_hF : IsAlgebraicSpace B S hS F) (I : Type u)
    (U : I → Subfunctor F)
    (hU : ∀ i, IsOpenSubspace B S hS (U i)) :
    IsZariskiCover B S hS I U ↔
      (⋃ i, Set.range (pointsMap B S hS (U i).toFunctor (U i).ι)) =
        Set.univ :=
  ⟨fun hcov ↦ points_cover_of_isLocallySurjective_sigma_desc B S hS F I U hcov.2,
    fun hpoints ↦ ⟨hU, isLocallySurjective_sigma_desc_of_points_cover B S hS F I U hU hpoints⟩⟩

end AlgebraicGeometry.Space

end
