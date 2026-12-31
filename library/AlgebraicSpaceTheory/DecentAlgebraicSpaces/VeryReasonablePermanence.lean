/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/VeryReasonablePermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FinitenessConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms

/-!
# Very reasonable algebraic spaces and representable morphisms

The source of a representable morphism to a very reasonable algebraic space is very reasonable.

## Main results

* `CategoryTheory.IsPullback.pullbackFst`, `CategoryTheory.IsPullback.pullbackSnd`: for a cartesian
  square `T = V ×_Y X`, the projections of `T ×_X T` are base changes of the projections of
  `V ×_Y V`
* `AlgebraicGeometry.Space.isLocallySurjective_sigmaDesc_of_isPullback`: jointly locally surjective
  families of charts are stable under base change
* `AlgebraicGeometry.Space.isVeryReasonableSpace_of_relativelyRepresentable`: the source of a
  representable morphism

## References

* [Stacks Project, Tag 03KF](https://stacks.math.columbia.edu/tag/03KF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category C] [HasPullbacks C] {T V X Y : C} {inc : T ⟶ V} {p : T ⟶ X}
    {ψ : V ⟶ Y} {f : X ⟶ Y}

/-- Let `T = V ×_Y X` be a cartesian square. The first projection of `T ×_X T` is the base change of
the first projection of `V ×_Y V` along `T ⟶ V`. -/
theorem pullbackFst (h : IsPullback inc p ψ f) :
    IsPullback (pullback.map p p ψ ψ inc inc f h.w.symm h.w.symm) (pullback.fst p p)
      (pullback.fst ψ ψ) inc := by
  have hsnd : pullback.map p p ψ ψ inc inc f h.w.symm h.w.symm ≫ pullback.snd ψ ψ =
    pullback.snd p p ≫ inc := pullback.lift_snd _ _ _
  have hs := ((of_hasPullback p p).flip).paste_horiz h
  rw [← h.w, ← hsnd] at hs
  exact of_right hs (pullback.lift_fst _ _ _) (of_hasPullback ψ ψ).flip

/-- Let `T = V ×_Y X` be a cartesian square. The second projection of `T ×_X T` is the base change
of the second projection of `V ×_Y V` along `T ⟶ V`. -/
theorem pullbackSnd (h : IsPullback inc p ψ f) :
    IsPullback (pullback.map p p ψ ψ inc inc f h.w.symm h.w.symm) (pullback.snd p p)
      (pullback.snd ψ ψ) inc := by
  have hfst : pullback.map p p ψ ψ inc inc f h.w.symm h.w.symm ≫ pullback.fst ψ ψ =
    pullback.fst p p ≫ inc := pullback.lift_fst _ _ _
  have hs := (of_hasPullback p p).paste_horiz h
  rw [← h.w, ← hfst] at hs
  exact of_right hs (pullback.lift_snd _ _ _) (of_hasPullback ψ ψ)

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The base change of a jointly locally surjective family of charts is jointly locally surjective.
-/
theorem isLocallySurjective_sigmaDesc_of_isPullback {I : Type u}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {U V : I → BigFppfOver B S hS}
    {ψ : ∀ i, yoneda.obj (V i) ⟶ Y} {inc : ∀ i, yoneda.obj (U i) ⟶ yoneda.obj (V i)}
    {p : ∀ i, yoneda.obj (U i) ⟶ X} (hp : ∀ i, IsPullback (inc i) (p i) (ψ i) f)
    (hcover : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc ψ)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc p) := by
  refine ⟨fun {T} x ↦ (BigFppfOver.topology B S hS).superset_covering ?_
    (hcover.imageSieve_mem (f.app (op T) x))⟩
  intro T' g hg
  obtain ⟨i, u, hu⟩ := (CategoryTheory.Presheaf.imageSieve_sigmaDesc_apply_iff ψ _ g).1 hg
  have hcomm : yonedaEquiv.symm u ≫ ψ i = yonedaEquiv.symm (X.map g.op x) ≫ f := by
    rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, hu,
      NatTrans.naturality_apply]
  refine (CategoryTheory.Presheaf.imageSieve_sigmaDesc_apply_iff p x g).2
    ⟨i, yonedaEquiv ((hp i).lift _ _ hcomm), ?_⟩
  rw [← yonedaEquiv_comp, (hp i).lift_snd, Equiv.apply_symm_apply]

/-- The source of a representable morphism to a very reasonable presheaf is very reasonable. -/
@[stacks 03KF "property_epsilon"]
theorem isVeryReasonableSpace_of_relativelyRepresentable
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f) (hY : IsVeryReasonableSpace B S hS Y) :
    IsVeryReasonableSpace B S hS X := by
  obtain ⟨I, V, ψ, hcover, hψ⟩ := hY
  have hp (i : I) := (hf.isPullback (ψ i)).flip
  have h := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS))
  refine ⟨I, fun i ↦ hf.pullback (ψ i), fun i ↦ hf.fst (ψ i),
    isLocallySurjective_sigmaDesc_of_isPullback B S hS hp hcover, fun i ↦
      ⟨(isEtale_iff_presheaf_of_yoneda B S hS _).2 (h.of_isPullback (hp i)
        ((isEtale_iff_presheaf_of_yoneda B S hS (ψ i)).1 (hψ i).1)),
      isQuasiCompact_of_isPullback B S hS (hp i).pullbackFst (hψ i).2.1,
      isQuasiCompact_of_isPullback B S hS (hp i).pullbackSnd (hψ i).2.2⟩⟩

end AlgebraicGeometry.Space

end
