/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/PointsOfFibresFiniteDecent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresSchemes
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange

/-!
# Finiteness of the points of a fibre product above a monomorphic point

Let `W = X ×_Y Z` be a cartesian square of algebraic spaces, and let `x` and `z` be points of `X`
and `Z` with the same image `y` in `Y`. If `y` is represented by a monomorphism from the spectrum of
a field and `Z ⟶ Y` is quasi-finite at `z`, then only finitely many points of `W` lie above `x` and
`z`.

## Main definitions

* `AlgebraicGeometry.Space.PointsFibresDiagram.flip`: the square with `X` and `Z` exchanged

## Main results

* `AlgebraicGeometry.Space.finite_fibrePoints_of_mono_of_isQuasiFiniteAt`: the finiteness
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_of_isEtale'`: étale morphisms are locally
  quasi-finite

## References

* [Stacks Project, Tag 0AC7](https://stacks.math.columbia.edu/tag/0AC7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An étale morphism of presheaves on the big fppf site of `S` is locally quasi-finite. -/
theorem isLocallyQuasiFinite_of_isEtale' {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsEtale B S hS f) :
    IsLocallyQuasiFinite B S hS f := by
  intro U V a b h ha hb hcomm
  have : Etale ((BigFppfOver.toScheme B S hS).map h) :=
    etale_of_comp_etale_chart B S hS (hf U a ha) hb hcomm
  exact locallyQuasiFinite_of_etale _

variable {B S hS}

namespace PointsFibresDiagram

/-- The cartesian square with the upper right and the lower left corner exchanged. -/
def flip (D : PointsFibresDiagram B S hS) : PointsFibresDiagram B S hS where
  W := D.W
  Z := D.X
  X := D.Z
  Y := D.Y
  W_isAlgebraicSpace := D.W_isAlgebraicSpace
  Z_isAlgebraicSpace := D.X_isAlgebraicSpace
  X_isAlgebraicSpace := D.Z_isAlgebraicSpace
  Y_isAlgebraicSpace := D.Y_isAlgebraicSpace
  q := D.p
  p := D.q
  f := D.g
  g := D.f
  isPullback := D.isPullback.flip

end PointsFibresDiagram

/-- The set of the points above `x` and `z` does not change when the two corners are exchanged. -/
theorem fibrePoints_flip (D : PointsFibresDiagram B S hS) (x : points B S hS D.X)
    (z : points B S hS D.Z)
    (h : pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z) :
    fibrePoints D.flip z x h.symm = fibrePoints D x z h :=
  Set.ext fun _ ↦ and_comm

/-- Let `T ⟶ Y` be a monomorphism and `W = X ×_Y Z` a cartesian square of algebraic spaces. Let
`U ⟶ X` and `V ⟶ Z` be morphisms whose composites to `Y` factor through `T`. There is a morphism
`U ×_T V ⟶ W` such that a point of `W` with the same images in `X` and `Z` as points `u` of `U` and
`v` of `V` is the image of a point of `U ×_T V` above `u` and `v`. -/
private theorem exists_pullback_hom_points (D : PointsFibresDiagram B S hS)
    {T U V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : T ⟶ D.Y} [Mono m] {a : U ⟶ D.X} {b : V ⟶ D.Z}
    {f : U ⟶ T} {g : V ⟶ T}
    (hf : f ≫ m = a ≫ D.f) (hg : g ≫ m = b ≫ D.g) :
    ∃ ρ : pullback f g ⟶ D.W, ∀ (w : points B S hS D.W) (u : points B S hS U) (v : points B S hS V),
      pointsMap B S hS D.W D.p w = pointsMap B S hS U a u → pointsMap B S hS D.W D.q w =
      pointsMap B S hS V b v →
        ∃ y : points B S hS (pullback f g), pointsMap B S hS _ (pullback.fst f g) y = u ∧
          pointsMap B S hS _ (pullback.snd f g) y = v ∧ pointsMap B S hS _ ρ y = w := by
  refine ⟨D.isPullback.lift (pullback.fst f g ≫ a) (pullback.snd f g ≫ b)
    (by simp only [Category.assoc, ← hf, ← hg, pullback.condition_assoc]), fun w u v hu hv ↦ ?_⟩
  obtain ⟨w₁, rfl, rfl⟩ := exists_points_of_isPullback B S hS (IsPullback.of_hasPullback D.p a) w u
    hu
  obtain ⟨w₂, rfl, rfl⟩ := exists_points_of_isPullback B S hS
    (IsPullback.of_hasPullback (pullback.fst D.p a ≫ D.q) b) w₁ v
      ((pointsMap_comp_apply B S hS _ _ w₁).trans hv)
  have hcomm : (pullback.fst (pullback.fst D.p a ≫ D.q) b ≫ pullback.snd D.p a) ≫ f =
      pullback.snd (pullback.fst D.p a ≫ D.q) b ≫ g := by
    rw [← cancel_mono m, Category.assoc, Category.assoc, Category.assoc, hf, hg,
      ← pullback.condition_assoc,
      ← pullback.condition_assoc, D.isPullback.w, Category.assoc]
  refine ⟨pointsMap B S hS _ (pullback.lift _ _ hcomm) w₂, ?_, ?_, ?_⟩
  · rw [← pointsMap_comp_apply, pullback.lift_fst, pointsMap_comp_apply]
  · rw [← pointsMap_comp_apply, pullback.lift_snd]
  · rw [← pointsMap_comp_apply, ← pointsMap_comp_apply]
    refine congrArg (pointsMap B S hS _ · w₂) (D.isPullback.hom_ext ?_ ?_)
    · rw [Category.assoc, D.isPullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
        Category.assoc,
        pullback.condition]
    · rw [Category.assoc, D.isPullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
        pullback.condition]

/-- Let `f : U ⟶ T` and `g : V ⟶ T` be morphisms of schemes with `g` locally quasi-finite. Only
finitely many points of `U ×_T V` lie above a point of `U` and a point of `V`. -/
private theorem finite_setOf_pullback_yoneda {T U V : BigFppfOver B S hS}
    (f : yoneda.obj U ⟶ yoneda.obj T)
    (g : yoneda.obj V ⟶ yoneda.obj T) (hg : IsLocallyQuasiFinite B S hS g)
    (u : points B S hS (yoneda.obj U))
    (v : points B S hS (yoneda.obj V)) (h : pointsMap B S hS _ f u = pointsMap B S hS _ g v) :
    {y : points B S hS (pullback f g) | pointsMap B S hS _ (pullback.fst f g) y = u ∧
      pointsMap B S hS _ (pullback.snd f g) y = v}.Finite := by
  have hT := isAlgebraicSpace_yoneda B S hS T
  have hU := isAlgebraicSpace_yoneda B S hS U
  have hV := isAlgebraicSpace_yoneda B S hS V
  let D : PointsFibresDiagram B S hS :=
    ⟨_, _, _, _, isAlgebraicSpace_pullback B S hS f g hU hV hT, hV, hU, hT, _, _, f, g,
      IsPullback.of_hasPullback f g⟩
  let R : D.SchemeRepresentation :=
    { X := U, Y := T, Z := V, f := yoneda.preimage f, g := yoneda.preimage g, iX :=
      Iso.refl _, iY := Iso.refl _
      iZ := Iso.refl _, f_compat := by simp [D], g_compat := by simp [D] }
  exact finite_fibrePoints_of_quasiFiniteAt R u v h ((forall_quasiFiniteAt_iff _).2
    (hg V T (𝟙 _) (𝟙 _) _ (presheaf_etale_of_iso B S hS (Iso.refl _))
      (presheaf_etale_of_iso B S hS (Iso.refl _))
      (by simp [R])) _)

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces, `x` a point of `X` and `Spec k ⟶ Y` a
field-valued point with image `f(x)`. There are a scheme `U`, morphisms `t : U ⟶ X` and
`f' : U ⟶ Spec k` over `Y` and a point of `U` above `x` such that `f'` is locally quasi-finite if
`f` is. -/
private theorem exists_etaleChart_fieldFibre {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (p : FieldValuedPoint B S hS Y) (x : points B S hS X)
    (hx : p.class B S hS Y = pointsMap B S hS X f x) :
    ∃ (U : BigFppfOver B S hS) (t : yoneda.obj U ⟶ X) (f' : yoneda.obj U ⟶ yoneda.obj p.siteObject)
      (u : points B S hS (yoneda.obj U)),
      pointsMap B S hS (yoneda.obj U) t u = x ∧ f' ≫ fieldMorphism B S hS Y p = t ≫ f ∧
        (IsLocallyQuasiFinite B S hS f → IsLocallyQuasiFinite B S hS f') := by
  have sq := IsPullback.of_hasPullback (fieldMorphism B S hS Y p) f
  obtain ⟨w, -, rfl⟩ := exists_points_of_isPullback B S hS sq
    ((p.tautological B S hS).class B S hS _) x
    ((FieldValuedPoint.pointsMap_class_tautological B S hS p).trans hx)
  obtain ⟨U, a, ha, hae⟩ := (isAlgebraicSpace_pullback B S hS (fieldMorphism B S hS Y p) f
    (isAlgebraicSpace_yoneda B S hS _) hX hY).exists_atlas
  obtain ⟨u, rfl⟩ := isSurjective_of_presheafSurjective B S hS a ha w
  refine ⟨U, a ≫ pullback.snd _ _, a ≫ pullback.fst _ _, u, pointsMap_comp_apply B S hS _ _ u,
    by simp only [Category.assoc, pullback.condition], fun hf V T c d h hc hd hcomm ↦ ?_⟩
  exact IsLocallyQuasiFinite.of_isPullback B S hS sq hX hY hf V T (c ≫ a) d h
    ((isMultiplicative_presheaf_etale B S hS).comp_mem _ _ hc hae) hd
      (by simpa only [Category.assoc] using hcomm)

/-- Let `W = X ×_Y Z` be a cartesian square of algebraic spaces, and let `x` and `z` be points of
`X` and `Z` with the same image `y` in `Y`. If `y` is represented by a monomorphism from the
spectrum of a field and `Z ⟶ Y` is quasi-finite at `z`, then only finitely many points of `W` lie
above `x` and `z`. -/
@[stacks 0AC7 "finite fibre over a monomorphic point"]
theorem finite_fibrePoints_of_mono_of_isQuasiFiniteAt (D : PointsFibresDiagram B S hS)
    (x : points B S hS D.X) (z : points B S hS D.Z)
    (h : pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z)
    (hy : HasMonomorphicFieldRepresentative B S hS D.Y (pointsMap B S hS D.X D.f x))
    (hqf : IsQuasiFiniteAt B S hS D.g z) :
    (fibrePoints D x z h).Finite := by
  obtain ⟨p, hp, hm⟩ := hy
  obtain ⟨Z₀, hZ₀, z, rfl, hqf⟩ := hqf
  have : Subsingleton (points B S hS (yoneda.obj p.siteObject)) :=
    have := subsingleton_toScheme_siteObject B S hS D.Y p
    (pointsEquivScheme B S hS p.siteObject).subsingleton
  obtain ⟨U, a, f', u, rfl, hf', -⟩ := exists_etaleChart_fieldFibre D.X_isAlgebraicSpace
    D.Y_isAlgebraicSpace D.f p x hp
  obtain ⟨V, b, g', v, rfl, hg', hb⟩ := exists_etaleChart_fieldFibre hZ₀.1 D.Y_isAlgebraicSpace
    (Z₀.ι ≫ D.g) p z
    (hp.trans (h.trans (pointsMap_comp_apply B S hS _ _ z).symm))
  obtain ⟨ρ, hρ⟩ := exists_pullback_hom_points D (b := b ≫ Z₀.ι) hf'
    (hg'.trans (Category.assoc _ _ _).symm)
  refine ((finite_setOf_pullback_yoneda f' g' (hb hqf) u v (Subsingleton.elim _ _)).image
    (pointsMap B S hS _ ρ)).subset fun w ⟨hu, hv⟩ ↦ ?_
  obtain ⟨y, hyu, hyv, hy⟩ := hρ w u v hu (hv.trans (pointsMap_comp_apply B S hS _ _ v).symm)
  exact ⟨y, ⟨hyu, hyv⟩, hy⟩

end AlgebraicGeometry.Space

end
