/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/PointsOfFibresSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibres
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented

/-!
# Points of a fibre product of schemes

Let `W = X ×_Y Z` be a fibre product of algebraic spaces such that `X`, `Y` and `Z` are schemes, and
let `x` and `z` be points of `X` and `Z` with the same image `y` in `Y`. The points of `W` above `x`
and `z` correspond to the points of the spectrum of `κ(x) ⊗_{κ(y)} κ(z)`. If `κ(z)` is finite over
`κ(y)`, there are only finitely many.

## Main definitions

* `AlgebraicGeometry.Space.PointsFibresDiagram.SchemeRepresentation`: schemes that represent `X`,
  `Y` and `Z`
* `AlgebraicGeometry.Space.PointsFibresDiagram.SchemePointsPresentation`: bijections of the points
  of `W`, `X`, `Y` and `Z` with the points of a cartesian square of schemes
* `AlgebraicGeometry.Space.pullbackFibreEquivSpecTensor`: the bijection for a fibre product of
  schemes
* `AlgebraicGeometry.Space.fibreSpectrumEquiv`: the bijection for a fibre product of algebraic
  spaces

## Main results

* `AlgebraicGeometry.Space.finite_fibrePoints_of_finite_residueField_right`: finiteness if `κ(z)` is
  finite over `κ(y)`
* `AlgebraicGeometry.Space.finite_fibrePoints_of_quasiFiniteAt`: finiteness if `Z ⟶ Y` is
  quasi-finite at `z`

## References

* [Stacks Project, Tag 01JT](https://stacks.math.columbia.edu/tag/01JT)
* [Stacks Project, Tag 01TG](https://stacks.math.columbia.edu/tag/01TG)
* [Stacks Project, Tag 0AC1](https://stacks.math.columbia.edu/tag/0AC1)
* [Stacks Project, Tag 0AC2](https://stacks.math.columbia.edu/tag/0AC2)
* [Stacks Project, Tag 0AC3](https://stacks.math.columbia.edu/tag/0AC3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Naturality of the points of a scheme -/

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The bijection between the points of `h_U` and the points of the scheme `U` is natural in `U`. -/
theorem pointsEquivScheme_pointsMap_yoneda {U V : BigFppfOver B S hS} (α : U ⟶ V)
    (w : points B S hS (yoneda.obj U)) :
    pointsEquivScheme B S hS V (pointsMap B S hS (yoneda.obj U) (yoneda.map α) w) =
      (BigFppfOver.toScheme B S hS).map α (pointsEquivScheme B S hS U w) :=
  pointsToScheme_pointsMap_yoneda B S hS α w

/-- If `F ⟶ G` is represented by a morphism of schemes `α : U ⟶ V`, then `|F| ⟶ |G|` is the map `α`
on points. -/
theorem map_pointsEquivScheme_eq {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U V : BigFppfOver B S hS} {a : F ⟶ G} {α : U ⟶ V} {e : F ⟶ yoneda.obj U}
    {e' : G ⟶ yoneda.obj V} (h : a ≫ e' = e ≫ yoneda.map α) (w : points B S hS F) :
    (BigFppfOver.toScheme B S hS).map α (pointsEquivScheme B S hS U (pointsMap B S hS F e w)) =
      pointsEquivScheme B S hS V (pointsMap B S hS G e' (pointsMap B S hS F a w)) := by
  rw [← pointsEquivScheme_pointsMap_yoneda, ← pointsMap_comp_apply, ← h, pointsMap_comp_apply]

namespace PointsFibresDiagram

/-! ### Fibre products over schemes -/

variable {B S hS}

/-- Schemes over `S` that represent the corners `X`, `Y` and `Z` of a cartesian square of algebraic
spaces, and morphisms that represent `X ⟶ Y` and `Z ⟶ Y`. -/
structure SchemeRepresentation (D : PointsFibresDiagram B S hS) where
  /-- The site object representing the upper-right corner. -/
  X : BigFppfOver B S hS
  /-- The site object representing the lower-right corner. -/
  Y : BigFppfOver B S hS
  /-- The site object representing the lower-left corner. -/
  Z : BigFppfOver B S hS
  /-- The morphism of the site representing the right vertical morphism. -/
  f : X ⟶ Y
  /-- The morphism of the site representing the lower horizontal morphism. -/
  g : Z ⟶ Y
  /-- The representation of the upper-right corner. -/
  iX : D.X ≅ yoneda.obj X
  /-- The representation of the lower-right corner. -/
  iY : D.Y ≅ yoneda.obj Y
  /-- The representation of the lower-left corner. -/
  iZ : D.Z ≅ yoneda.obj Z
  /-- The right vertical morphism is represented by `f`. -/
  f_compat : D.f ≫ iY.hom = iX.hom ≫ yoneda.map f
  /-- The lower horizontal morphism is represented by `g`. -/
  g_compat : D.g ≫ iY.hom = iZ.hom ≫ yoneda.map g

namespace SchemeRepresentation

variable {D : PointsFibresDiagram B S hS}

/-- The scheme that represents the upper-right corner. -/
abbrev schemeX (R : SchemeRepresentation D) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj R.X

/-- The scheme that represents the lower-right corner. -/
abbrev schemeY (R : SchemeRepresentation D) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj R.Y

/-- The scheme that represents the lower-left corner. -/
abbrev schemeZ (R : SchemeRepresentation D) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj R.Z

/-- The morphism of schemes that represents the right vertical morphism. -/
abbrev schemeF (R : SchemeRepresentation D) : R.schemeX ⟶ R.schemeY :=
  (BigFppfOver.toScheme B S hS).map R.f

/-- The morphism of schemes that represents the lower horizontal morphism. -/
abbrev schemeG (R : SchemeRepresentation D) : R.schemeZ ⟶ R.schemeY :=
  (BigFppfOver.toScheme B S hS).map R.g

end SchemeRepresentation

/-- Bijections of the points of the corners of a cartesian square of algebraic spaces with the
points of the corners of a cartesian square of schemes, compatible with the four morphisms. -/
structure SchemePointsPresentation (D : PointsFibresDiagram B S hS) {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Z ⟶ Y) where
  /-- The points of the upper-left corner are the points of the fibre product. -/
  eW : points B S hS D.W ≃ (pullback f g : Scheme.{u})
  /-- The points of the upper-right corner are the points of `X`. -/
  eX : points B S hS D.X ≃ X
  /-- The points of the lower-right corner are the points of `Y`. -/
  eY : points B S hS D.Y ≃ Y
  /-- The points of the lower-left corner are the points of `Z`. -/
  eZ : points B S hS D.Z ≃ Z
  /-- Compatibility with the upper horizontal morphism. -/
  p_compat : ∀ w, pullback.fst f g (eW w) = eX (pointsMap B S hS D.W D.p w)
  /-- Compatibility with the left vertical morphism. -/
  q_compat : ∀ w, pullback.snd f g (eW w) = eZ (pointsMap B S hS D.W D.q w)
  /-- Compatibility with the right vertical morphism. -/
  f_compat : ∀ x, f (eX x) = eY (pointsMap B S hS D.X D.f x)
  /-- Compatibility with the lower horizontal morphism. -/
  g_compat : ∀ z, g (eZ z) = eY (pointsMap B S hS D.Z D.g z)

variable {D : PointsFibresDiagram B S hS}

/-- The bijections on points for a cartesian square whose corners `X`, `Y` and `Z` are represented
by schemes. -/
noncomputable def schemePointsPresentation (R : SchemeRepresentation D) :
    SchemePointsPresentation D R.schemeF R.schemeG := by
  have hsq : IsPullback (D.p ≫ R.iX.hom) (D.q ≫ R.iZ.hom)
      (yoneda.map R.f) (yoneda.map R.g) :=
    D.isPullback.of_iso (Iso.refl D.W) R.iX R.iZ R.iY (by simp) (by simp)
      R.f_compat R.g_compat
  let eObj : D.W ≅ yoneda.obj (pullback R.f R.g) :=
    hsq.isoPullback ≪≫ (PreservesPullback.iso yoneda R.f R.g).symm
  have hfst : eObj.hom ≫ yoneda.map (pullback.fst R.f R.g) = D.p ≫ R.iX.hom := by
    dsimp only [eObj, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, PreservesPullback.iso_inv_fst, hsq.isoPullback_hom_fst]
  have hsnd : eObj.hom ≫ yoneda.map (pullback.snd R.f R.g) = D.q ≫ R.iZ.hom := by
    dsimp only [eObj, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, PreservesPullback.iso_inv_snd, hsq.isoPullback_hom_snd]
  let eScheme := PreservesPullback.iso (BigFppfOver.toScheme B S hS) R.f R.g
  refine
    { eW := ((pointsHomeomorphOfIso B S hS eObj).toEquiv.trans
        (pointsEquivScheme B S hS (pullback R.f R.g))).trans
          (Scheme.homeoOfIso eScheme).toEquiv
      eX := (pointsHomeomorphOfIso B S hS R.iX).toEquiv.trans (pointsEquivScheme B S hS R.X)
      eY := (pointsHomeomorphOfIso B S hS R.iY).toEquiv.trans (pointsEquivScheme B S hS R.Y)
      eZ := (pointsHomeomorphOfIso B S hS R.iZ).toEquiv.trans (pointsEquivScheme B S hS R.Z)
      p_compat := fun w ↦ (congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
        (PreservesPullback.iso_hom_fst (BigFppfOver.toScheme B S hS) R.f R.g)) _).trans
          (map_pointsEquivScheme_eq B S hS hfst.symm w)
      q_compat := fun w ↦ (congrFun (congrArg (fun k : _ ⟶ _ ↦ (k : _ → _))
        (PreservesPullback.iso_hom_snd (BigFppfOver.toScheme B S hS) R.f R.g)) _).trans
          (map_pointsEquivScheme_eq B S hS hsnd.symm w)
      f_compat := map_pointsEquivScheme_eq B S hS R.f_compat
      g_compat := map_pointsEquivScheme_eq B S hS R.g_compat }

end PointsFibresDiagram

/-! ### The points above two points -/

/-- Let `a` and `b` be points of `X` and `Z` with the same image `y` in `Y`. The points of the
scheme `X ×_Y Z` above `a` and `b` correspond to the points of the spectrum of `κ(a) ⊗_{κ(y)} κ(b)`.
-/
@[ega "I 3.4.9"]
noncomputable def pullbackFibreEquivSpecTensor {X Z Y : Scheme.{u}} (φ : X ⟶ Y) (ψ : Z ⟶ Y)
    (a : X) (b : Z) (hab : φ a = ψ b) :
    {t : ↑(pullback φ ψ) | pullback.fst φ ψ t = a ∧ pullback.snd φ ψ t = b} ≃
      Spec (Scheme.Pullback.Triplet.mk' a b hab).tensor :=
  (Scheme.Pullback.carrierEquiv.subtypeEquiv fun t ↦ by
    change (pullback.fst φ ψ t = a ∧ pullback.snd φ ψ t = b) ↔
      (Scheme.Pullback.carrierEquiv t).1 = Scheme.Pullback.Triplet.mk' a b hab
    refine ⟨fun ht ↦ Scheme.Pullback.Triplet.ext ht.1 ht.2, fun ht ↦ ⟨?_, ?_⟩⟩
    · simpa [Scheme.Pullback.carrierEquiv, Scheme.Pullback.Triplet.ofPoint] using
        congrArg Scheme.Pullback.Triplet.x ht
    · simpa [Scheme.Pullback.carrierEquiv, Scheme.Pullback.Triplet.ofPoint] using
        congrArg Scheme.Pullback.Triplet.y ht).trans
      (Equiv.sigmaSubtype (β := fun T ↦ Spec T.tensor) (Scheme.Pullback.Triplet.mk' a b hab))

/-! ### Finiteness -/

/-- The spectrum of a pushout `K ⊗_k L` is finite if `K` is Artinian and `L` is finite over `k`. -/
private theorem finite_spec_pushout {k K L : CommRingCat.{u}} (a : k ⟶ K) (b : k ⟶ L)
    [IsArtinianRing K]
    (hb : b.hom.Finite) : Finite (Spec (pushout a b)) := by
  let : Algebra K ↑(pushout a b) := (pushout.inl a b).hom.toAlgebra
  have : Module.Finite K ↑(pushout a b) := RingHom.finite_algebraMap.1
    (RingHom.finite_isStableUnderBaseChange.pushout_inl RingHom.finite_respectsIso a b hb)
  have : IsArtinianRing ↑(pushout a b) := IsArtinianRing.of_finite K _
  exact inferInstanceAs (Finite (PrimeSpectrum ↑(pushout a b)))

/-- A quasi-finite local homomorphism of local rings induces a finite extension of residue fields.
-/
private theorem finite_residueField_of_quasiFinite {A C : Type u} [CommRing A] [CommRing C]
    [IsLocalRing A] [IsLocalRing C] (φ : A →+* C) [IsLocalHom φ] (hφ : φ.QuasiFinite) :
    letI : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) :=
      (IsLocalRing.ResidueField.map φ).toAlgebra
    Module.Finite (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) := by
  let : Algebra A (IsLocalRing.ResidueField A) := (IsLocalRing.residue A).toAlgebra
  let : Algebra C (IsLocalRing.ResidueField C) := (IsLocalRing.residue C).toAlgebra
  let : Algebra A (IsLocalRing.ResidueField C) :=
    ((IsLocalRing.residue C).comp φ).toAlgebra
  let : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) :=
    (IsLocalRing.ResidueField.map φ).toAlgebra
  let : IsScalarTower A (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) :=
    .of_algebraMap_eq' (IsLocalRing.ResidueField.map_comp_residue φ)
  have hfiniteC : Module.Finite C (IsLocalRing.ResidueField C) :=
    Module.Finite.of_surjective (Algebra.linearMap C (IsLocalRing.ResidueField C))
      IsLocalRing.residue_surjective
  have : Algebra.QuasiFinite A (IsLocalRing.ResidueField C) :=
    RingHom.quasiFinite_algebraMap.mp
      (RingHom.QuasiFinite.comp
        (RingHom.QuasiFinite.of_finite (RingHom.finite_algebraMap.mpr hfiniteC)) hφ)
  have : Algebra.QuasiFinite (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) :=
    Algebra.QuasiFinite.of_restrictScalars A _ _
  exact Module.Finite.of_quasiFinite

/-! ### The points of a fibre product above two points -/

variable {B S hS} {D : PointsFibresDiagram B S hS} (R : D.SchemeRepresentation)
  (x : points B S hS D.X) (z : points B S hS D.Z)

/-- If points of `X` and `Z` have the same image in `Y`, then so do the corresponding points of the
schemes that represent `X` and `Z`. -/
theorem schemeF_eq_schemeG_of_pointsMap_eq
    (h : pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z) :
    R.schemeF ((D.schemePointsPresentation R).eX x) =
      R.schemeG ((D.schemePointsPresentation R).eZ z) := by
  rw [(D.schemePointsPresentation R).f_compat, (D.schemePointsPresentation R).g_compat, h]

/-- Let `W = X ×_Y Z` be a fibre product of algebraic spaces with `X`, `Y` and `Z` represented by
schemes, and let `x` and `z` be points with the same image `y`. The points of `W` above `x` and `z`
correspond to the points of the spectrum of `κ(x) ⊗_{κ(y)} κ(z)`. -/
@[stacks 0AC3 "spectrum of the fibre"]
noncomputable def fibreSpectrumEquiv
    (h : pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z) :
    (fibrePoints D x z h) ≃
      Spec (Scheme.Pullback.Triplet.mk' ((D.schemePointsPresentation R).eX x)
        ((D.schemePointsPresentation R).eZ z)
        (schemeF_eq_schemeG_of_pointsMap_eq R x z h)).tensor :=
  ((D.schemePointsPresentation R).eW.subtypeEquiv fun w ↦ and_congr
    (by rw [(D.schemePointsPresentation R).p_compat, Equiv.apply_eq_iff_eq])
    (by rw [(D.schemePointsPresentation R).q_compat, Equiv.apply_eq_iff_eq])).trans
      (pullbackFibreEquivSpecTensor R.schemeF R.schemeG _ _
        (schemeF_eq_schemeG_of_pointsMap_eq R x z h))

/-- Only finitely many points of `W = X ×_Y Z` lie above `x` and `z` if the residue field `κ(z)` is
finite over `κ(y)`, where `y` is the image of `z`. -/
@[stacks 0AC3 "finite right residue extension"]
theorem finite_fibrePoints_of_finite_residueField_right
    (h : pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z)
    (hfin : letI := (R.schemeG.residueFieldMap ((D.schemePointsPresentation R).eZ z)).hom.toAlgebra
      Module.Finite
        (R.schemeY.residueField (R.schemeG ((D.schemePointsPresentation R).eZ z)))
        (R.schemeZ.residueField ((D.schemePointsPresentation R).eZ z))) :
    (fibrePoints D x z h).Finite := by
  have : Finite (Spec (Scheme.Pullback.Triplet.mk' _ _
      (schemeF_eq_schemeG_of_pointsMap_eq R x z h)).tensor) :=
    finite_spec_pushout _ ((R.schemeY.residueFieldCongr rfl).inv ≫ R.schemeG.residueFieldMap _)
      hfin
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ (fibreSpectrumEquiv R x z h).symm)

/-- Only finitely many points of `W = X ×_Y Z` lie above `x` and `z` if `Z ⟶ Y` is quasi-finite at
`z`. -/
@[stacks 0AC3 "quasi-finite case"]
theorem finite_fibrePoints_of_quasiFiniteAt
    (h : pointsMap B S hS D.X D.f x = pointsMap B S hS D.Z D.g z)
    (hg : quasiFiniteAt R.schemeG ((D.schemePointsPresentation R).eZ z)) :
    (fibrePoints D x z h).Finite := by
  set b := (D.schemePointsPresentation R).eZ z
  let : Algebra (R.schemeY.residueField (R.schemeG b)) (R.schemeZ.residueField b) :=
    (R.schemeG.residueFieldMap b).hom.toAlgebra
  exact finite_fibrePoints_of_finite_residueField_right R x z h
    (finite_residueField_of_quasiFinite (R.schemeG.stalkMap b).hom hg.2)

end AlgebraicGeometry.Space

end
