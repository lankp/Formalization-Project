/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/LargeFieldFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldLift
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable

/-!
# Points of a fibre over a large algebraically closed field

Let `X` be an algebraic space over `S`, let `s` be a point of `S`, and let $X_s$ be the fibre.  A
`k`-point of `X` over a geometric point at `s` is a point of $X_s$.

## Main definitions

* `AlgebraicGeometry.Space.baseSiteObject`, `AlgebraicGeometry.Space.residueSiteObject`: the base
  `S` and the spectrum of the residue field of a point, as objects of the site.
* `AlgebraicGeometry.Space.fibrePointOfFieldPoint`: the map from the `k`-points of `X` to the points
  of $X_s$.

## Main results

* `AlgebraicGeometry.Space.surjective_fibrePointOfFieldPoint`: the map is surjective if `k` is a
  large algebraically closed field.

## References

* [Stacks Project, Tag 0488](https://stacks.math.columbia.edu/tag/0488)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The base and the residue field spectrum as objects of the site -/

/-- The base scheme `S`, as an object of the site. -/
abbrev baseSiteObject : BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))

/-- The morphism from an object of the site to the base scheme. -/
def toBaseSiteObject (W : BigFppfOver B S hS) : W ⟶ baseSiteObject B S hS :=
  Over.homMk W.hom (by simp)

/-- The presheaf of the base scheme is terminal. -/
noncomputable def isTerminalYonedaBaseSiteObject :
    IsTerminal (yoneda.obj (baseSiteObject B S hS) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  (Over.mkIdTerminal (X := B.obj hS)).isTerminalObj yoneda (baseSiteObject B S hS)

/-- The morphism from a presheaf to the presheaf of the base scheme. -/
noncomputable def toBaseSiteMap (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    F ⟶ yoneda.obj (baseSiteObject B S hS) :=
  (isTerminalYonedaBaseSiteObject B S hS).from F

/-- The spectrum of the residue field of a point of `S`, as an object of the site. -/
noncomputable def residueSiteObject (s : S) : BigFppfOver B S hS :=
  siteObject B S hS (B.residueField_spec_contains hS s) (S.fromSpecResidueField s)

/-- The morphism from the spectrum of a residue field to `S` is a monomorphism. -/
theorem mono_toBaseSiteObject_residueSiteObject (s : S) :
    Mono (toBaseSiteObject B S hS (residueSiteObject B S hS s)) := by
  have hmono : Mono (S.fromSpecResidueField s) := inferInstance
  exact (BigFppfOver.toScheme B S hS).mono_of_mono_map hmono

/-- A morphism from the spectrum of a field to `S` with image `s` factors through the spectrum of
the residue field of `s`. -/
noncomputable def residueFactor {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (b : Spec (.of k) ⟶ S) (s : S) (hs : ∀ y, b y = s) :
    (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)) ⟶ residueSiteObject B S hS s :=
  BigFppfOver.homMk B S hS (B.residueField_spec_contains hS s) (S.fromSpecResidueField s)
    (Spec.map (exists_residueFieldHom_comp_fromSpecResidueField b s hs).choose)
    (exists_residueFieldHom_comp_fromSpecResidueField b s hs).choose_spec

/-- The spectrum of a residue field has at most one point. -/
theorem subsingleton_points_yoneda_residueSiteObject (s : S) :
    Subsingleton (points B S hS (yoneda.obj (residueSiteObject B S hS s))) := by
  have hsub : Subsingleton (Spec (S.residueField s)) := inferInstance
  exact @Equiv.subsingleton _ _
    (pointsEquivScheme B S hS (residueSiteObject B S hS s)) hsub

/-! ### The points of the fibre -/

/-- The point of the fibre $X_s$ that a `k`-point of `X` over a geometric point at `s` gives. -/
noncomputable def fibrePointOfFieldPoint
    {X Xs : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (b : Spec (.of k) ⟶ S)
    (s : S) (hs : ∀ y, b y = s)
    (pr : Xs ⟶ X) (pr' : Xs ⟶ yoneda.obj (residueSiteObject B S hS s))
    (hpb : IsPullback pr pr' (toBaseSiteMap B S hS X)
      (yoneda.map (toBaseSiteObject B S hS (residueSiteObject B S hS s))))
    (z : X.obj (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)))) :
    points B S hS Xs :=
  (⟨k, hk, b, yonedaEquiv (hpb.lift (yonedaEquiv.symm z)
      (yoneda.map (residueFactor B S hS hk b s hs))
      ((isTerminalYonedaBaseSiteObject B S hS).hom_ext _ _))⟩ :
    FieldValuedPoint B S hS Xs).class B S hS Xs

/-- The point of the fibre that a `k`-point gives has the point of the `k`-point as its image in
`X`. -/
theorem pointsMap_fibrePointOfFieldPoint
    {X Xs : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (b : Spec (.of k) ⟶ S)
    (s : S) (hs : ∀ y, b y = s)
    (pr : Xs ⟶ X) (pr' : Xs ⟶ yoneda.obj (residueSiteObject B S hS s))
    (hpb : IsPullback pr pr' (toBaseSiteMap B S hS X)
      (yoneda.map (toBaseSiteObject B S hS (residueSiteObject B S hS s))))
    (z : X.obj (Opposite.op (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS)))) :
    pointsMap B S hS Xs pr
        (fibrePointOfFieldPoint B S hS hk b s hs pr pr' hpb z) =
      (⟨k, hk, b, z⟩ : FieldValuedPoint B S hS X).class B S hS X := by
  rw [fibrePointOfFieldPoint, pointsMap_class]
  congr 1
  refine congrArg (fun w ↦ (⟨k, hk, b, w⟩ : FieldValuedPoint B S hS X)) ?_
  change pr.app _ (yonedaEquiv (hpb.lift _ _ _)) = z
  rw [← yonedaEquiv_comp, hpb.lift_fst, Equiv.apply_symm_apply]

/-- Let `X` be an algebraic space with étale atlas `U`. The map from the `k`-points of `X` over a
geometric point at `s` to the points of the fibre $X_s$ is surjective if `k` is algebraically closed
of cardinality greater than $\lambda(U)$ [Stacks Project, Tag 0488]. -/
theorem surjective_fibrePointOfFieldPoint
    {X Xs : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (U : BigFppfOver B S hS) (p : yoneda.obj U ⟶ X)
    (hp_surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) p)
    (hp_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) p)
    (k : Type u) [Field k] [IsAlgClosed k] (hk : B.Contains (Spec (.of k)))
    (b : Spec (.of k) ⟶ S)
    (hlarge : ((BigFppfOver.toScheme B S hS).obj U).lambdaCard < Cardinal.mk k)
    (s : S) (hs : ∀ y, b y = s)
    (pr : Xs ⟶ X) (pr' : Xs ⟶ yoneda.obj (residueSiteObject B S hS s))
    (hpb : IsPullback pr pr' (toBaseSiteMap B S hS X)
      (yoneda.map (toBaseSiteObject B S hS (residueSiteObject B S hS s)))) :
    Function.Surjective (fibrePointOfFieldPoint B S hS hk b s hs pr pr' hpb) := by
  intro ξ
  have hsub := subsingleton_points_yoneda_residueSiteObject B S hS s
  have hmonoY : Mono (yoneda.map (toBaseSiteObject B S hS (residueSiteObject B S hS s))) :=
    have := mono_toBaseSiteObject_residueSiteObject B S hS s
    inferInstance
  have hmonoPr : Mono pr :=
    PullbackCone.mono_fst_of_is_pullback_of_mono hpb.isLimit
  have hpr' : pointsMap B S hS Xs pr' ξ =
      (⟨k, hk, b, residueFactor B S hS hk b s hs⟩ :
          FieldValuedPoint B S hS (yoneda.obj (residueSiteObject B S hS s))).class B S hS _ :=
    Subsingleton.elim _ _
  have hxy : pointsMap B S hS X (toBaseSiteMap B S hS X) (pointsMap B S hS Xs pr ξ) =
      (⟨k, hk, b, toBaseSiteObject B S hS (Over.mk (⟨b⟩ : B.obj hk ⟶ B.obj hS))⟩ :
          FieldValuedPoint B S hS (yoneda.obj (baseSiteObject B S hS))).class B S hS _ := by
    rw [← pointsMap_comp_apply, hpb.w, pointsMap_comp_apply, hpr', pointsMap_class]
    refine congrArg (fun w ↦ FieldValuedPoint.class B S hS _
      (⟨k, hk, b, w⟩ : FieldValuedPoint B S hS (yoneda.obj (baseSiteObject B S hS)))) ?_
    exact Over.mkIdTerminal.hom_ext _ _
  obtain ⟨z, -, hz_class⟩ :=
    exists_lift_of_large_field B S hS hX
      (isAlgebraicSpace_yoneda B S hS (baseSiteObject B S hS)) (toBaseSiteMap B S hS X)
      U p hp_surjective hp_etale k hk b hlarge (pointsMap B S hS Xs pr ξ) _ hxy
  refine ⟨z, pointsMap_injective_of_mono B S hS pr ?_⟩
  rw [pointsMap_fibrePointOfFieldPoint, hz_class]

end AlgebraicGeometry.Space

end
