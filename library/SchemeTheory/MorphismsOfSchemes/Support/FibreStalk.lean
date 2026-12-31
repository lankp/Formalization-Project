/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/RelativeAssassinValuationRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# The local rings of a fibre

Let `f : X ⟶ Y` be a morphism of schemes. The local ring at `x` of the fibre through `x` is `𝒪_{X,x}
⧸ 𝔪_{f x} 𝒪_{X,x}`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.stalkFibreIdeal`: the ideal `𝔪_{f x} 𝒪_{X,x}`.
* `AlgebraicGeometry.Scheme.Hom.fibreStalk`: the ring `𝒪_{X,x} ⧸ 𝔪_{f x} 𝒪_{X,x}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ker_stalkMap_fiberι`: the kernel of `𝒪_{X,x} ⟶ 𝒪_{X_y,x}` is `𝔪_{f
  x} 𝒪_{X,x}`.

## References

* [Stacks Project, Tag 0GSI](https://stacks.math.columbia.edu/tag/0GSI)
* [Stacks Project, Tag 05AT](https://stacks.math.columbia.edu/tag/05AT)
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The ideal `𝔪_{f x} 𝒪_{X,x}` of `𝒪_{X,x}`. -/
noncomputable def Scheme.Hom.stalkFibreIdeal (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.map (f.stalkMap x).hom (maximalIdeal (Y.presheaf.stalk (f x)))

/-- A local homomorphism takes the maximal ideal into the maximal ideal. -/
private theorem map_mem_maximalIdeal {R S : CommRingCat.{u}} [IsLocalRing R] [IsLocalRing S]
    (φ : R ⟶ S) [IsLocalHom φ.hom] {a : R} (ha : a ∈ maximalIdeal R) :
    φ.hom a ∈ maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun h ↦ (IsLocalRing.mem_maximalIdeal a).mp ha (isUnit_of_map_unit _ a h)

/-- The ideal `𝔪_{f x} 𝒪_{X,x}` is contained in the maximal ideal. -/
theorem Scheme.Hom.stalkFibreIdeal_le_maximalIdeal (x : X) :
    f.stalkFibreIdeal x ≤ maximalIdeal (X.presheaf.stalk x) := by
  rw [Scheme.Hom.stalkFibreIdeal, Ideal.map_le_iff_le_comap]
  exact fun a ha ↦ map_mem_maximalIdeal (f.stalkMap x) ha

/-- The ideal `𝔪_{f x} 𝒪_{X,x}` is proper. -/
theorem Scheme.Hom.stalkFibreIdeal_ne_top (x : X) : f.stalkFibreIdeal x ≠ ⊤ :=
  fun h ↦ (IsLocalRing.maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top
    (top_le_iff.mp (h ▸ f.stalkFibreIdeal_le_maximalIdeal x))

/-- The ring `𝒪_{X,x} ⧸ 𝔪_{f x} 𝒪_{X,x}` is nonzero. -/
instance Scheme.Hom.nontrivial_quotient_stalkFibreIdeal (x : X) :
    Nontrivial ((X.presheaf.stalk x) ⧸ f.stalkFibreIdeal x) :=
  Ideal.Quotient.nontrivial_iff.mpr (f.stalkFibreIdeal_ne_top x)

/-- The ring `𝒪_{X,x} ⧸ 𝔪_{f x} 𝒪_{X,x}`. -/
noncomputable def Scheme.Hom.fibreStalk (x : X) : CommRingCat.{u} :=
  CommRingCat.of ((X.presheaf.stalk x) ⧸ f.stalkFibreIdeal x)

/-- The projection `𝒪_{X,x} ⟶ 𝒪_{X,x} ⧸ 𝔪_{f x} 𝒪_{X,x}`. -/
noncomputable def Scheme.Hom.toFibreStalk (x : X) : X.presheaf.stalk x ⟶ f.fibreStalk x :=
  CommRingCat.ofHom (Ideal.Quotient.mk (f.stalkFibreIdeal x))

/-- The ring `𝒪_{X,x}/𝔪_{f x}𝒪_{X,x}` is nonzero. -/
instance (x : X) : Nontrivial (f.fibreStalk x) :=
  f.nontrivial_quotient_stalkFibreIdeal x

/-- The ring `𝒪_{X,x}/𝔪_{f x}𝒪_{X,x}` is local. -/
instance (x : X) : IsLocalRing (f.fibreStalk x) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk (f.stalkFibreIdeal x))
    Ideal.Quotient.mk_surjective

/-- The projection `𝒪_{X,x} ⟶ 𝒪_{X,x}/𝔪_{f x}𝒪_{X,x}` is a local homomorphism. -/
instance (x : X) : IsLocalHom (f.toFibreStalk x).hom :=
  IsLocalHom.of_surjective (Ideal.Quotient.mk (f.stalkFibreIdeal x))
    Ideal.Quotient.mk_surjective

/-- The maximal ideal of the local ring of `Spec κ(y)` is zero. -/
theorem maximalIdeal_stalk_fiberToSpecResidueField_eq_bot (y : Y) (p : f.fiber y) :
    maximalIdeal ((Spec (Y.residueField y)).presheaf.stalk
      (f.fiberToSpecResidueField y p)) = ⊥ := by
  rw [← IsLocalRing.isField_iff_maximalIdeal_eq]
  refine ((Spec (Y.residueField y)).presheaf.stalkCongr
    (Inseparable.of_eq (f.fiberToSpecResidueField_apply y p))).commRingCatIsoToRingEquiv.isField ?_
  exact (stalkClosedPointIso (Y.residueField y)).commRingCatIsoToRingEquiv.isField
    (Field.toIsField _)

/-- The map `𝒪_{X,x} ⟶ 𝒪_{X_y,x}` vanishes on `𝔪_{f x} 𝒪_{X,x}`. -/
theorem Scheme.Hom.stalkFibreIdeal_le_ker_stalkMap_fiberι (y : Y) (p : f.fiber y) :
    f.stalkFibreIdeal (f.fiberι y p) ≤ RingHom.ker ((f.fiberι y).stalkMap p).hom := by
  have hpt : f (f.fiberι y p)
      = Y.fromSpecResidueField y (f.fiberToSpecResidueField y p) := by
    rw [← Scheme.Hom.comp_apply, f.fiber_fac y, Scheme.Hom.comp_apply]
  have e1 : (f.fiberι y ≫ f).stalkMap p
      = f.stalkMap (f.fiberι y p) ≫ (f.fiberι y).stalkMap p :=
    Scheme.Hom.stalkMap_comp _ _ _
  have e2 := Scheme.Hom.stalkMap_congr_hom (f.fiberι y ≫ f)
    (f.fiberToSpecResidueField y ≫ Y.fromSpecResidueField y) (f.fiber_fac y) p
  have e3 := Scheme.Hom.stalkMap_comp (f.fiberToSpecResidueField y)
    (Y.fromSpecResidueField y) p
  have e4 : f.stalkMap (f.fiberι y p) ≫ (f.fiberι y).stalkMap p
      = (Y.presheaf.stalkCongr (Inseparable.of_eq hpt)).hom
        ≫ ((Y.fromSpecResidueField y).stalkMap (f.fiberToSpecResidueField y p)
          ≫ (f.fiberToSpecResidueField y).stalkMap p) := by
    rw [← e1, e2, e3]
    try rfl
  rw [Scheme.Hom.stalkFibreIdeal, Ideal.map_le_iff_le_comap]
  intro a ha
  have h1 := map_mem_maximalIdeal
    ((Y.fromSpecResidueField y).stalkMap (f.fiberToSpecResidueField y p))
    (map_mem_maximalIdeal (Y.presheaf.stalkCongr (Inseparable.of_eq hpt)).hom ha)
  rw [maximalIdeal_stalk_fiberToSpecResidueField_eq_bot, Ideal.mem_bot] at h1
  rw [Ideal.mem_comap, RingHom.mem_ker]
  refine (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp e4) a).trans ?_
  change ((f.fiberToSpecResidueField y).stalkMap p).hom
      (((Y.fromSpecResidueField y).stalkMap (f.fiberToSpecResidueField y p)).hom
        ((Y.presheaf.stalkCongr (Inseparable.of_eq hpt)).hom.hom a)) = 0
  rw [h1, map_zero]

/-- Let `ι : Z ⟶ X` and `p` a point of `Z`. If a local homomorphism `q : 𝒪_{X,ι p} ⟶ R` comes from a
morphism `Spec R ⟶ Z` with closed point `p`, then it vanishes on the kernel of `𝒪_{X,ι p} ⟶
𝒪_{Z,p}`. -/
private theorem ker_stalkMap_le_ker_of_lift
    {Z : Scheme.{u}} (ι : Z ⟶ X) (p : Z) {R : CommRingCat.{u}} [IsLocalRing R]
    (q : X.presheaf.stalk (ι p) ⟶ R) [IsLocalHom q.hom] (w : Spec R ⟶ Z)
    (hw : w ≫ ι = Spec.map q ≫ X.fromSpecStalk (ι p))
    (hpw : w (closedPoint R) = p) :
    RingHom.ker (ι.stalkMap p).hom ≤ RingHom.ker q.hom := by
  subst hpw
  have h1 : SpecToEquivOfLocalRing X R (w ≫ ι)
      = ⟨ι (w (closedPoint R)), q, inferInstance⟩ := (Equiv.eq_symm_apply _).mp hw
  obtain ⟨h2, h3⟩ := SpecToEquivOfLocalRing_eq_iff.mp h1
  have h4 : ι.stalkMap (w (closedPoint R)) ≫ Scheme.stalkClosedPointTo w
      = (X.presheaf.stalkCongr (Inseparable.of_eq h2)).hom ≫ q :=
    (Scheme.stalkClosedPointTo_comp w ι).symm.trans h3
  have hid : (X.presheaf.stalkCongr (Inseparable.of_eq h2)).hom = 𝟙 _ :=
    TopCat.Presheaf.stalkSpecializes_refl _ _
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  have h5 := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp h4) a
  have h6 : (Scheme.stalkClosedPointTo w).hom
      ((ι.stalkMap (w (closedPoint R))).hom a) = 0 := by rw [ha, map_zero]
  have h7 : q.hom ((X.presheaf.stalkCongr (Inseparable.of_eq h2)).hom.hom a) = 0 :=
    h5.symm.trans h6
  have h8 : (X.presheaf.stalkCongr (Inseparable.of_eq h2)).hom.hom a = a :=
    DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hid) a
  exact h8 ▸ h7

/-- For a local homomorphism `𝒪_{X,x} ⟶ R` the morphism `Spec R ⟶ X` takes the closed point to
`x`. -/
private theorem fromSpecStalk_comp_apply_closedPoint {R : CommRingCat.{u}} [IsLocalRing R]
    (x : X) (φ : X.presheaf.stalk x ⟶ R) [IsLocalHom φ.hom] :
    (Spec.map φ ≫ X.fromSpecStalk x) (closedPoint R) = x :=
  (Scheme.Hom.comp_apply _ _ _).trans
    ((congrArg (fun z ↦ X.fromSpecStalk x z) (Spec_closedPoint (f := φ))).trans
      Scheme.fromSpecStalk_closedPoint)

/-- The map `𝒪_{Y,f x} ⟶ 𝒪_{X,x} ⧸ 𝔪_{f x} 𝒪_{X,x}` factors through the residue field. -/
private theorem exists_residue_comp_eq_stalkMap_toFibreStalk (x : X) :
    ∃ ψ : Y.residueField (f x) ⟶ f.fibreStalk x,
      Y.residue (f x) ≫ ψ = f.stalkMap x ≫ f.toFibreStalk x :=
  ⟨CommRingCat.ofHom (Ideal.Quotient.lift _ (f.stalkMap x ≫ f.toFibreStalk x).hom fun _ ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)), by ext a; rfl⟩

/-- Let `p` be a point of the fibre of `f` over `y`, with image `x` in `X`. The kernel of `𝒪_{X,x} ⟶
𝒪_{X_y,p}` is `𝔪_y 𝒪_{X,x}`. -/
theorem Scheme.Hom.ker_stalkMap_fiberι (y : Y) (p : f.fiber y) :
    RingHom.ker ((f.fiberι y).stalkMap p).hom = f.stalkFibreIdeal (f.fiberι y p) := by
  refine le_antisymm ?_ (f.stalkFibreIdeal_le_ker_stalkMap_fiberι y p)
  rw [← show RingHom.ker (f.toFibreStalk (f.fiberι y p)).hom = f.stalkFibreIdeal (f.fiberι y p)
    from Ideal.mk_ker]
  have hfx : f (f.fiberι y p) = y :=
    (f.range_fiberι y ▸ Set.mem_range_self p : f.fiberι y p ∈ f ⁻¹' {y})
  obtain ⟨ψ₀, hres⟩ := exists_residue_comp_eq_stalkMap_toFibreStalk f (f.fiberι y p)
  have hfr : Y.fromSpecResidueField (f (f.fiberι y p))
      = Spec.map (Y.residue (f (f.fiberι y p)))
        ≫ Y.fromSpecStalk (f (f.fiberι y p)) := rfl
  have hsq : (Spec.map (f.toFibreStalk (f.fiberι y p)) ≫ X.fromSpecStalk (f.fiberι y p)) ≫ f
      = Spec.map ((Y.residueFieldCongr hfx).inv ≫ ψ₀) ≫ Y.fromSpecResidueField y := by
    rw [Spec.map_comp, Scheme.residueFieldCongr_inv]
    simp only [Category.assoc]
    rw [Scheme.residueFieldCongr_fromSpecResidueField, hfr, ← Spec.map_comp_assoc, hres,
      Spec.map_comp_assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hu := fromSpecStalk_comp_apply_closedPoint (f.fiberι y p)
    (f.toFibreStalk (f.fiberι y p))
  have key : Limits.pullback.lift _ _ hsq ≫ f.fiberι y
      = Spec.map (f.toFibreStalk (f.fiberι y p)) ≫ X.fromSpecStalk (f.fiberι y p) :=
    Limits.pullback.lift_fst _ _ hsq
  refine ker_stalkMap_le_ker_of_lift (f.fiberι y) p (f.toFibreStalk (f.fiberι y p))
    (Limits.pullback.lift _ _ hsq) key ?_
  exact (f.fiberι y).isEmbedding.injective
    ((Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun m : Spec (f.fibreStalk (f.fiberι y p)) ⟶ X ↦
        m (closedPoint (f.fibreStalk (f.fiberι y p)))) key).trans hu))

/-- If `𝒪_{Y,f x}` is a field, then `𝔪_{f x} 𝒪_{X,x} = 0`. -/
theorem Scheme.Hom.stalkFibreIdeal_eq_bot (x : X)
    (h : maximalIdeal (Y.presheaf.stalk (f x)) = ⊥) : f.stalkFibreIdeal x = ⊥ := by
  rw [Scheme.Hom.stalkFibreIdeal, h, Ideal.map_bot]

end AlgebraicGeometry
