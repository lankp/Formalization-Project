/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/UniversallyBoundedFibresDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresSchemes
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresComposition
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcLocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedFlatDescent
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct

/-!
# Descent of universally bounded fibres

Let `X` be an algebraic space over a scheme `S`. Universally bounded fibres descend along a flat
surjective morphism of the source and along a base change whose image contains the image of the
source.

## Main results

* `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_of_comp_of_surjective_flat`: let `U ⟶ V` be a
  flat and surjective morphism of schemes; if the fibres of `U ⟶ V ⟶ X` are universally bounded,
  then so are the fibres of `V ⟶ X`
* `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_of_baseChange_of_range_subset`: let `U ⟶ X`
  be a morphism from a scheme whose image is contained in the image of `Y ⟶ X`; if the fibres of its
  base change to `Y` are universally bounded, then so are the fibres of `U ⟶ X`
* `AlgebraicGeometry.Space.isFiniteLocallyFreeOfRank_of_isPullback_of_isoFieldSpec`: a morphism to
  the spectrum of a field is finite locally free of rank `r` if its base change to a field extension
  is

## References

* [Stacks Project, Tag 02VO](https://stacks.math.columbia.edu/tag/02VO)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03JO](https://stacks.math.columbia.edu/tag/03JO)
* [Stacks Project, Tag 03JP](https://stacks.math.columbia.edu/tag/03JP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms

universe u

namespace AlgebraicGeometry

namespace Space

/-! ### Fibres of a composite -/

/-- Let `F` be a presheaf and `P` the fibre product of `V ⟶ F` and `A ⟶ F`. The fibre product `W` of
`U ⟶ V ⟶ F` and `A ⟶ F` is the fibre product of `U ⟶ V` and `P ⟶ V`. -/
private theorem exists_isPullback_of_comp {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V A W P : BigFppfOver B S hS} {φ : U ⟶ V}
    {h : yoneda.obj V ⟶ F} {ξ : yoneda.obj A ⟶ F} {i : W ⟶ U} {p : W ⟶ A} {a : P ⟶ V} {b : P ⟶ A}
    (hW : IsPullback (yoneda.map i) (yoneda.map p) (yoneda.map φ ≫ h) ξ)
    (hP : IsPullback (yoneda.map a) (yoneda.map b) h ξ) :
    ∃ c : W ⟶ P, c ≫ b = p ∧ IsPullback i c φ a := by
  have hw : yoneda.map (i ≫ φ) ≫ h = yoneda.map p ≫ ξ := by
    rw [Functor.map_comp, Category.assoc, hW.w]
  obtain ⟨c, hc⟩ := yoneda.map_surjective (hP.lift _ _ hw)
  have ha : c ≫ a = i ≫ φ := yoneda.map_injective (by rw [Functor.map_comp, hc, hP.lift_fst])
  have hb : c ≫ b = p := yoneda.map_injective (by rw [Functor.map_comp, hc, hP.lift_snd])
  refine ⟨c, hb, IsPullback.of_map_of_faithful yoneda (IsPullback.of_bot ?_ ?_ hP)⟩
  · rwa [← Functor.map_comp, hb]
  · rw [← Functor.map_comp, ← Functor.map_comp, ha]

/-! ### Descent along a flat surjection -/

/-- Let `U ⟶ V` be a flat and surjective morphism of schemes over `S` and `V ⟶ X` a morphism to an
algebraic space. If the fibres of `U ⟶ X` are universally bounded, then so are the fibres of
`V ⟶ X`. -/
@[stacks 03JP]
theorem hasUniversallyBoundedFibers_of_comp_of_surjective_flat
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U V : BigFppfOver B S hS} (φ : U ⟶ V) (h : yoneda.obj V ⟶ X)
    [AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map φ)]
    [AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map φ)]
    (hU : HasUniversallyBoundedFibers B S hS U (yoneda.map φ ≫ h)) :
    HasUniversallyBoundedFibers B S hS V h := by
  have : HasBinaryProducts (BigFppfOver B S hS) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hrep : yoneda.relativelyRepresentable h :=
    Functor.relativelyRepresentable.diag_iff.1 hX.diagonal_representable h
  obtain ⟨n, hn⟩ := hU
  refine ⟨n, fun k _ A hA ξ ↦ ?_⟩
  obtain ⟨W, p, i, r, hr, hrank, hW⟩ := hn k A hA ξ
  obtain ⟨i, rfl⟩ := yoneda.map_surjective i
  obtain ⟨c, rfl, hc⟩ := exists_isPullback_of_comp hW (hrep.isPullback' ξ)
  have hsq := hc.map (BigFppfOver.toScheme B S hS)
  have : AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map c) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hsq inferInstance
  have : AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map c) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) hsq inferInstance
  have hcomp := boundsFiberDegrees_of_isFiniteLocallyFreeOfRank
    ((BigFppfOver.toScheme B S hS).map (c ≫ hrep.snd ξ)) r
  rw [Functor.map_comp] at hcomp
  obtain ⟨r', hr', hrank'⟩ := exists_rank_le_of_boundsFiberDegrees_of_iso _ hA
    (boundsFiberDegrees_of_comp_of_surjective_flat _ _ (r : ℤ) hcomp)
  exact ⟨hrep.pullback ξ, hrep.snd ξ, _, r', hr'.trans hr, hrank', hrep.isPullback' ξ⟩

/-! ### Descent along a base change -/

/-- Let `D ⟶ A` be a morphism between spectra of fields. A morphism `P ⟶ A` is finite locally free
of rank `r` if its base change `W ⟶ D` is. -/
theorem isFiniteLocallyFreeOfRank_of_isPullback_of_isoFieldSpec
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {k L : Type u} [Field k] [Field L] {A D W P : BigFppfOver B S hS}
    (hA : (BigFppfOver.toScheme B S hS).obj A ≅ Spec (CommRingCat.of k))
    (hD : (BigFppfOver.toScheme B S hS).obj D ≅ Spec (CommRingCat.of L))
    {j : W ⟶ P} {pW : W ⟶ D} {pA : P ⟶ A} {τ : D ⟶ A} (hsq : IsPullback j pW pA τ) (r : ℕ)
    (hrank : IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map pW) r) :
    IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map pA) r := by
  have hscheme := hsq.map (BigFppfOver.toScheme B S hS)
  have hpb : IsFiniteLocallyFreeOfRank.property r
      (pullback.snd ((BigFppfOver.toScheme B S hS).map pA)
        ((BigFppfOver.toScheme B S hS).map τ)) :=
    ((IsFiniteLocallyFreeOfRank.property r).cancel_left_of_respectsIso
      hscheme.isoPullback.hom _).mp (by rwa [hscheme.isoPullback_hom_snd])
  have hfactor : (BigFppfOver.toScheme B S hS).map τ =
      hD.hom ≫ (hD.inv ≫ (BigFppfOver.toScheme B S hS).map τ ≫ hA.hom) ≫ hA.inv := by simp
  have : AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map τ) ∧
      AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map τ) ∧
      AlgebraicGeometry.QuasiCompact ((BigFppfOver.toScheme B S hS).map τ) := by
    rw [hfactor]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨_, _, _⟩ := this
  refine (IsFiniteLocallyFreeOfRank.property_iff _ r).mp
    (MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (P := IsFiniteLocallyFreeOfRank.property.{u} r)
      ((BigFppfOver.toScheme B S hS).map τ).singleton_mem_fpqcPrecoverage ?_)
  rintro _ _ _ ⟨⟩
  exact hpb

/-- Let `h_V = h_U ×_X Y` and `h_P = h_U ×_X h_A`, and suppose that the image of `h_U ⟶ X` is
contained in the image of `Y ⟶ X`. If `P` is not empty, there is a morphism from the spectrum of a
field `L` to `A` such that `Spec L ⟶ A ⟶ X` factors through `Y`. -/
private theorem exists_isoFieldSpec_factorisation_of_range_subset
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (g : Y ⟶ X) {U V : BigFppfOver B S hS} {f : yoneda.obj U ⟶ X} {iV : V ⟶ U}
    {p : yoneda.obj V ⟶ Y}
    (hcart : IsPullback (yoneda.map iV) p f g)
    (himage : Set.range (pointsMap B S hS (yoneda.obj U) f) ⊆
      Set.range (pointsMap B S hS Y g))
    {A P : BigFppfOver B S hS} {ξ : yoneda.obj A ⟶ X} {pU : P ⟶ U} {pA : P ⟶ A}
    (hP : IsPullback (yoneda.map pU) (yoneda.map pA) f ξ)
    (xP : (BigFppfOver.toScheme B S hS).obj P) :
    ∃ (L : Type u) (_ : Field L) (D : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj D ≅ Spec (CommRingCat.of L))
      (τ : D ⟶ A) (β : yoneda.obj D ⟶ Y), β ≫ g = yoneda.map τ ≫ ξ := by
  classical
  obtain ⟨y, hy⟩ := himage (Set.mem_range_self (pointsMap B S hS (yoneda.obj P) (yoneda.map pU)
    ((pointsEquivScheme B S hS P).symm xP)))
  obtain ⟨w, -, hwi⟩ := exists_points_of_isPullback B S hS hcart.flip y _ hy
  have hpt : ((BigFppfOver.toScheme B S hS).map iV).base (pointsEquivScheme B S hS V w) =
      ((BigFppfOver.toScheme B S hS).map pU).base xP := by
    have h₁ := pointsEquivScheme_pointsMap_yoneda B S hS iV w
    have h₂ := pointsEquivScheme_pointsMap_yoneda B S hS pU
      ((pointsEquivScheme B S hS P).symm xP)
    rw [Equiv.apply_symm_apply] at h₂
    rw [← h₁, ← h₂, hwi]
  obtain ⟨zQ, -, -⟩ := Scheme.exists_preimage_of_isPullback
    ((IsPullback.of_hasPullback iV pU).map (BigFppfOver.toScheme B S hS)) _ _ hpt
  obtain ⟨c, -⟩ := Quot.exists_rep
    ((pointsEquivScheme B S hS (Limits.pullback iV pU)).symm zQ)
  refine ⟨c.carrier, c.field, c.siteObject B S hS (yoneda.obj (Limits.pullback iV pU)),
    Iso.refl _, c.value ≫ Limits.pullback.snd iV pU ≫ pA,
    yoneda.map (c.value ≫ Limits.pullback.fst iV pU) ≫ p, ?_⟩
  calc (yoneda.map (c.value ≫ Limits.pullback.fst iV pU) ≫ p) ≫ g
      = yoneda.map ((c.value ≫ Limits.pullback.fst iV pU) ≫ iV) ≫ f := by
        rw [Category.assoc, ← hcart.w, Functor.map_comp, Category.assoc]
        simp [Functor.map_comp]
    _ = yoneda.map ((c.value ≫ Limits.pullback.snd iV pU) ≫ pU) ≫ f := by
        rw [Category.assoc, Category.assoc, Limits.pullback.condition]
    _ = yoneda.map (c.value ≫ Limits.pullback.snd iV pU ≫ pA) ≫ ξ := by
        rw [Functor.map_comp, Category.assoc, hP.w]
        simp [Functor.map_comp]

/-- Let `f : h_U ⟶ X` be a morphism from a scheme to an algebraic space, and `h_V ⟶ Y` its base
change along `g : Y ⟶ X`. If the image of `f` on points is contained in the image of `g` and the
fibres of `h_V ⟶ Y` are universally bounded, then so are the fibres of `f`. -/
@[stacks 03JO]
theorem hasUniversallyBoundedFibers_of_baseChange_of_range_subset
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (g : Y ⟶ X)
    {U : BigFppfOver B S hS} (f : yoneda.obj U ⟶ X)
    (himage : Set.range (pointsMap B S hS (yoneda.obj U) f) ⊆
      Set.range (pointsMap B S hS Y g))
    {V : BigFppfOver B S hS} {i : yoneda.obj V ⟶ yoneda.obj U} {p : yoneda.obj V ⟶ Y}
    (hcart : IsPullback i p f g) (hp : HasUniversallyBoundedFibers B S hS V p) :
    HasUniversallyBoundedFibers B S hS U f := by
  obtain ⟨iV, rfl⟩ := yoneda.map_surjective i
  obtain ⟨n, hbound⟩ := hp
  have : HasBinaryProducts (BigFppfOver B S hS) := hasBinaryProducts_of_hasTerminal_and_pullbacks _
  refine ⟨max n 0, fun k _ A hA ξ ↦ ?_⟩
  obtain ⟨P, pA, pU, hP⟩ :=
    Functor.relativelyRepresentable.diag_iff.1 hX.diagonal_representable f ξ
  obtain ⟨pU, rfl⟩ := yoneda.map_surjective pU
  rcases isEmpty_or_nonempty ((BigFppfOver.toScheme B S hS).obj P) with hPe | ⟨⟨z⟩⟩
  · have : IsAffine ((BigFppfOver.toScheme B S hS).obj A) := IsAffine.of_isIso hA.hom
    exact ⟨P, pA, yoneda.map pU, 0, by simp,
      isFiniteLocallyFreeOfRank_zero_of_isEmpty ((BigFppfOver.toScheme B S hS).map pA), hP⟩
  obtain ⟨L, _, D, hD, τ, β, hβ⟩ := exists_isoFieldSpec_factorisation_of_range_subset
    B S hS g hcart himage hP z
  obtain ⟨W, pW, iW, r, hr, hrankW, hW⟩ := hbound L D hD β
  obtain ⟨iW, rfl⟩ := yoneda.map_surjective iW
  have houter := hW.paste_horiz hcart
  rw [hβ, ← Functor.map_comp] at houter
  obtain ⟨c, -, hc⟩ := exists_isPullback_of_comp houter.flip hP.flip
  exact ⟨P, pA, yoneda.map pU, r, le_trans hr (le_max_left n 0),
    isFiniteLocallyFreeOfRank_of_isPullback_of_isoFieldSpec B S hS hA hD hc.flip r hrankW, hP⟩

end Space

end AlgebraicGeometry

end
