/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReducedFactorThroughClosedSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.Descent.SchemeProperty.ReducedSmoothLocal

/-!
# Morphisms from a reduced algebraic space to a closed subspace

## Main results

* `AlgebraicGeometry.Space.factorThroughSubfunctor_of_locallySurjective`: a morphism to a sheaf
  factors through a subsheaf if it does so after a locally surjective morphism.
* `AlgebraicGeometry.Space.exists_lift_closedSubspace_iff_pointsMap_range_subset`: a morphism from a
  reduced algebraic space factors through a closed subspace if and only if its image on points lies
  in it.

## References

* [Stacks Project, Tag 03JJ](https://stacks.math.columbia.edu/tag/03JJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A morphism to a sheaf factors through a subsheaf if it does so after a locally surjective
morphism. -/
theorem factorThroughSubfunctor_of_locallySurjective {C : Type*} [Category C]
    {J : GrothendieckTopology C} {F G H : Cᵒᵖ ⥤ Type u} (Z : Subfunctor F) (f : G ⟶ F)
    (p : H ⟶ G) (hp : Presheaf.IsLocallySurjective J p) (hF : Presieve.IsSheaf J F)
    (hZ : Presieve.IsSheaf J Z.toFunctor) (g : H ⟶ Z.toFunctor) (hg : g ≫ Z.ι = p ≫ f) :
    ∃ g' : G ⟶ Z.toFunctor, g' ≫ Z.ι = f := by
  have hmem (U : Cᵒᵖ) (x : G.obj U) : f.app U x ∈ Z.obj U := by
    have hc : Z.sieveOfSection (f.app U x) ∈ J U.unop := by
      apply J.superset_covering _ (hp.imageSieve_mem x)
      rintro V a ⟨y, hy⟩
      change F.map a.op (f.app U x) ∈ Z.obj (Opposite.op V)
      have hcomp : Z.ι.app (Opposite.op V) (g.app (Opposite.op V) y) =
          f.app (Opposite.op V) (p.app (Opposite.op V) y) := by
        simpa using congrArg (fun k : H ⟶ F ↦ k.app (Opposite.op V) y) hg
      rw [← NatTrans.naturality_apply f a.op x, ← hy, ← hcomp]
      exact (g.app (Opposite.op V) y).property
    exact (Z.isSheaf_iff hF).1 hZ U (f.app U x) hc
  let g' : G ⟶ Z.toFunctor :=
    { app U := ↾fun x ↦ ⟨f.app U x, hmem U x⟩
      naturality U V a := by
        ext x
        apply Subtype.ext
        exact NatTrans.naturality_apply f a x }
  refine ⟨g', ?_⟩
  ext U x
  rfl

/-- If the image of `q : T ⟶ X` on points lies in the closed subspace `Z`, then the base change of
`Z` to `T` is surjective on points. -/
private theorem surjective_pointsMap_of_isPullback_ι (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {Z : Subfunctor X} (hZ : IsAlgebraicSpace B S hS Z.toFunctor) {P T : BigFppfOver B S hS}
    {i : yoneda.obj P ⟶ Z.toFunctor} {j : P ⟶ T} {q : yoneda.obj T ⟶ X}
    (hij : IsPullback i (yoneda.map j) Z.ι q)
    (h : Set.range (pointsMap B S hS (yoneda.obj T) q) ⊆
      Set.range (pointsMap B S hS Z.toFunctor Z.ι)) :
    Function.Surjective (pointsMap B S hS (yoneda.obj P) (yoneda.map j)) := by
  intro x
  obtain ⟨z, hz⟩ := h ⟨x, rfl⟩
  let X' : AlgebraicSpaces B S hS := ⟨X, hX⟩
  let Z' : AlgebraicSpaces B S hS := ⟨Z.toFunctor, hZ⟩
  let T' : AlgebraicSpaces B S hS := ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩
  let P' : AlgebraicSpaces B S hS := ⟨yoneda.obj P, isAlgebraicSpace_yoneda B S hS P⟩
  let zi : Z' ⟶ X' := ObjectProperty.homMk Z.ι
  let qt : T' ⟶ X' := ObjectProperty.homMk q
  let pi : P' ⟶ Z' := ObjectProperty.homMk i
  let pj : P' ⟶ T' := ObjectProperty.homMk (yoneda.map j)
  have hsq : IsPullback pi pj zi qt := IsPullback.of_map_of_faithful
    (F := ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦
      IsAlgebraicSpace B S hS F)) hij
  obtain ⟨w, -, hw⟩ := exists_point_of_isPullback B S hS hsq z x (by simpa [zi, qt] using hz)
  exact ⟨w, by simpa [pj] using hw⟩

/-- A morphism from a reduced algebraic space factors through a closed subspace if and only if its
image on points lies in it. -/
@[stacks 03JJ]
theorem exists_lift_closedSubspace_iff_pointsMap_range_subset (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (Z : Subfunctor X) (hZ : IsClosedSubspace B S hS Z)
    (hred : HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} ↦ IsReduced T))
    (f : Y ⟶ X) :
    (∃ g : Y ⟶ Z.toFunctor, g ≫ Z.ι = f) ↔
      Set.range (pointsMap B S hS Y f) ⊆ Set.range (pointsMap B S hS Z.toFunctor Z.ι) := by
  constructor
  · rintro ⟨g, hg⟩ _ ⟨y, rfl⟩
    exact ⟨pointsMap B S hS Y g y, (congrFun (pointsMap_comp B S hS Y g Z.ι) y).symm.trans
      (congrArg (fun k : Y ⟶ X ↦ pointsMap B S hS Y k y) hg)⟩
  · intro h
    obtain ⟨V, a, haSurj, haEtale⟩ := hX.exists_atlas
    obtain ⟨T, p, α, hpα, hpSurj, hpEtale⟩ :=
      exists_surjective_etale_presentation_lift B S hS hY hX f V a haSurj haEtale
    have : IsReduced ((BigFppfOver.toScheme B S hS).obj T) :=
      (exists_atlas_iff_forall_etale B S hS Y (fun T : Scheme.{u} ↦ IsReduced T) hY).1 hred T p
        hpEtale
    obtain ⟨P, j, i, hij⟩ := hZ.2.1 (yoneda.map α ≫ a)
    have hj := (presheafSurjective_iff_isSurjective_yoneda B S hS (yoneda.obj T)
      (isAlgebraicSpace_yoneda B S hS T) P (yoneda.map j)).2
        (surjective_pointsMap_of_isPullback_ι B S hS hX hZ.1 hij (by
          rintro _ ⟨x, rfl⟩
          rw [← hpα]
          exact (congrFun (pointsMap_comp B S hS (yoneda.obj T) p f) x) ▸ h ⟨_, rfl⟩))
    have : Surjective ((BigFppfOver.toScheme B S hS).map j) :=
      hj.property (𝟙 (yoneda.obj T)) (𝟙 (yoneda.obj P)) j IsPullback.of_id_fst
    have : _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j) :=
      hZ.2.2 (yoneda.map α ≫ a) i j hij
    have : IsIso j := (isIso_iff_of_reflects_iso j (BigFppfOver.toScheme B S hS)).mp
      (isIso_of_isClosedImmersion_of_surjective _)
    exact factorThroughSubfunctor_of_locallySurjective Z f p
      (isLocallySurjective_of_surjective_etale B S hS p hpSurj hpEtale)
      ((isSheaf_iff_isSheaf_of_type _ X).1 hX.isSheaf)
      ((isSheaf_iff_isSheaf_of_type _ Z.toFunctor).1 hZ.1.isSheaf)
      (yoneda.map (inv j) ≫ i) (by rw [Category.assoc, hij.w, hpα]; simp)

end AlgebraicGeometry.Space

end
