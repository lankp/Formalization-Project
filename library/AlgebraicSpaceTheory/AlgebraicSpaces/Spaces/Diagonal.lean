/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Diagonal.lean and
StacksFrontier/AlgebraicGeometry/Spaces/DiagonalProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.AlgebraicSpaces.Topologies.Fppf.QuasiCompactLocal
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# The absolute diagonal of an algebraic space

The absolute diagonal `Δ : F ⟶ F ⨯ F` of an algebraic space `F` over a scheme `S` is representable
by definition.  Every represented base change of it is locally of finite type, a monomorphism,
separated and locally quasi-finite.

## Main definitions

* `AlgebraicGeometry.Space.atlasProd`: the chart of `F ⨯ F` attached to a chart `q : h_U ⟶ F`.
* `AlgebraicGeometry.Space.kernelPairToProd`: the morphism `R ⟶ U ⨯ U` of the site given by the
  kernel pair `R` of `q`.
* `AlgebraicGeometry.AtlasKernelPair`: the kernel pair of a chart together with its cartesian
  squares.

## Main results

* `AlgebraicGeometry.Space.isPullback_prodLift_atlasProd`: `R ⟶ U ⨯ U` is the base change of `Δ`
  along the chart of `F ⨯ F`.
* `AlgebraicGeometry.Space.presheaf_diag_of_kernelPair`: a property of morphisms of schemes that is
  stable under base change and fppf local on the target holds for `Δ` if it holds for `R ⟶ U ⨯ U`.
* `AlgebraicGeometry.presheaf_locallyOfFiniteType_diag`,
  `AlgebraicGeometry.presheaf_monomorphisms_diag`, `AlgebraicGeometry.presheaf_isSeparated_diag`,
  `AlgebraicGeometry.presheaf_locallyQuasiFinite_diag`: the four properties of `Δ`.

## References

* [Stacks Project, Tag 02X4](https://stacks.math.columbia.edu/tag/02X4)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Limits

/-- If `a, b : R ⟶ A` is a kernel pair of `q : A ⟶ F`, then `R` is the fibre product of the absolute
diagonal of `F` and `q ⨯ q : A ⨯ A ⟶ F ⨯ F`.  See also [EGA, I 5.3.5]. -/
theorem isPullback_diag_prodLift {R A F : C} {a b : R ⟶ A} {q : A ⟶ F}
    (h : IsPullback a b q q) [HasBinaryProduct A A] [HasBinaryProduct F F] :
    IsPullback (a ≫ q) (prod.lift a b) (diag F) (prod.map q q) := by
  have hdf : diag F ≫ prod.fst = 𝟙 F := prod.lift_fst _ _
  have hds : diag F ≫ prod.snd = 𝟙 F := prod.lift_snd _ _
  have hw : (a ≫ q) ≫ diag F = prod.lift a b ≫ prod.map q q := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, hdf, Category.comp_id, Category.assoc, prod.map_fst,
        ← Category.assoc, prod.lift_fst]
    · rw [Category.assoc, hds, Category.comp_id, Category.assoc, prod.map_snd,
        ← Category.assoc, prod.lift_snd, h.w]
  have key : ∀ c : PullbackCone (diag F) (prod.map q q),
      (c.snd ≫ prod.fst) ≫ q = c.fst ∧ (c.snd ≫ prod.snd) ≫ q = c.fst := fun c ↦
    ⟨by rw [Category.assoc, ← prod.map_fst q q, ← Category.assoc, ← c.condition,
        Category.assoc, hdf, Category.comp_id],
     by rw [Category.assoc, ← prod.map_snd q q, ← Category.assoc, ← c.condition,
        Category.assoc, hds, Category.comp_id]⟩
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun c ↦ h.lift (c.snd ≫ prod.fst) (c.snd ≫ prod.snd) ((key c).1.trans (key c).2.symm))
      ?_ ?_ ?_⟩⟩
  · intro c
    rw [← Category.assoc, h.lift_fst]
    exact (key c).1
  · intro c
    refine prod.hom_ext ?_ ?_ <;> simp
  · intro c m hm₁ hm₂
    refine h.hom_ext ?_ ?_ <;> simp [← hm₂]

end Limits

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Every represented base change of the diagonal of a presheaf on the big fppf site of `S` is a
monomorphism of schemes. -/
theorem mono_toScheme_map_of_isPullback_diag {a b : BigFppfOver B S hS}
    (g : yoneda.obj a ⟶ F ⨯ F) (fst : yoneda.obj b ⟶ F) (snd : b ⟶ a)
    (sq : IsPullback fst (yoneda.map snd) (diag F) g) :
    Mono ((BigFppfOver.toScheme B S hS).map snd) := by
  have hdiag : (MorphismProperty.monomorphisms ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u)) (diag F) :=
    inferInstanceAs (Mono (diag F))
  have : Mono (yoneda.map snd) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hdiag
  have : Mono snd := yoneda.mono_of_mono_map ‹Mono (yoneda.map snd)›
  exact preserves_mono_of_preservesLimit _ snd

/-- If the diagonal of a presheaf on the big fppf site of `S` is representable, then each of its
represented base changes is a monomorphism of schemes. -/
theorem monomorphisms_diag_of_representable
    (hdiag : yoneda.relativelyRepresentable (diag F)) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (MorphismProperty.monomorphisms Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (diag F) :=
  ⟨hdiag, fun _ _ g fst snd sq ↦ mono_toScheme_map_of_isPullback_diag B S hS g fst snd sq⟩

/-! ### The chart `U ⨯ U ⟶ F ⨯ F` attached to a chart of `F` -/

/-- The chart of `F ⨯ F` attached to a chart `q : yoneda.obj U ⟶ F` of `F`. -/
def atlasProd {U : BigFppfOver B S hS} (q : yoneda.obj U ⟶ F) : yoneda.obj (U ⨯ U) ⟶ F ⨯ F :=
  prod.lift (yoneda.map prod.fst ≫ q) (yoneda.map prod.snd ≫ q)

/-- The chart `atlasProd q` is `q ⨯ q`, after the comparison of `h_{U ⨯ U}` with `h_U ⨯ h_U`. -/
theorem atlasProd_eq_prodComparison_comp {U : BigFppfOver B S hS} (q : yoneda.obj U ⟶ F) :
    atlasProd B S hS q = prodComparison yoneda U U ≫ prod.map q q := by
  refine prod.hom_ext ?_ ?_ <;> simp [atlasProd]

/-- If every represented base change of a chart `q` of `F` has a property that is stable under
composition, then so has every represented base change of the chart `atlasProd q` of `F ⨯ F`. -/
theorem presheaf_atlasProd (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderComposition] {U : BigFppfOver B S hS} (q : yoneda.obj U ⟶ F)
    (hq : (MorphismProperty.presheaf
      (Q.inverseImage (BigFppfOver.toScheme B S hS))) q) :
    (MorphismProperty.presheaf (Q.inverseImage (BigFppfOver.toScheme B S hS)))
      (atlasProd B S hS q) := by
  let P : MorphismProperty (BigFppfOver B S hS) :=
    Q.inverseImage (BigFppfOver.toScheme B S hS)
  have : P.IsStableUnderComposition := MorphismProperty.IsStableUnderComposition.inverseImage _
  have hbc := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) P
  have h₁ : P.presheaf (prod.map q (𝟙 (yoneda.obj U))) :=
    hbc.of_isPullback (IsPullback.of_prod_fst_with_id q (yoneda.obj U)) hq
  have h₂' : P.presheaf (prod.map q (𝟙 F)) :=
    hbc.of_isPullback (IsPullback.of_prod_fst_with_id q F) hq
  have h₂ : P.presheaf (prod.map (𝟙 F) q) := by
    have heq : prod.map (𝟙 F) q =
        ((prod.braiding F (yoneda.obj U)).hom ≫ prod.map q (𝟙 F)) ≫
          (prod.braiding F F).hom := by
      refine prod.hom_ext ?_ ?_ <;> simp
    rw [heq]
    exact MorphismProperty.RespectsIso.postcomp P.presheaf _ _
      (MorphismProperty.RespectsIso.precomp P.presheaf _ _ h₂')
  have hprod : P.presheaf (prod.map q q) := by
    have heq : prod.map q q = prod.map q (𝟙 (yoneda.obj U)) ≫ prod.map (𝟙 F) q := by
      refine prod.hom_ext ?_ ?_ <;> simp
    rw [heq]
    exact MorphismProperty.comp_mem _ _ _ h₁ h₂
  rw [atlasProd_eq_prodComparison_comp]
  exact MorphismProperty.RespectsIso.precomp P.presheaf _ _ hprod

/-! ### The kernel pair of a chart -/

/-- The morphism `R ⟶ U ⨯ U` of the site given by the kernel pair `R` of a chart `q : h_U ⟶ F`. -/
def kernelPairToProd {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    (hq : yoneda.relativelyRepresentable q) : hq.pullback q ⟶ U ⨯ U :=
  prod.lift (hq.fst' q) (hq.snd q)

/-- If `s, t : R ⟶ U` is a kernel pair of a chart `q : h_U ⟶ F`, then `(s, t) : R ⟶ U ⨯ U` is the
base change of the diagonal of `F` along the chart of `F ⨯ F`. -/
theorem isPullback_prodLift_atlasProd {U R : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    {s t : R ⟶ U} (h : IsPullback (yoneda.map s) (yoneda.map t) q q) :
    IsPullback (yoneda.map s ≫ q) (yoneda.map (prod.lift s t)) (diag F) (atlasProd B S hS q) := by
  refine (isPullback_diag_prodLift h).of_iso (Iso.refl _) (Iso.refl _)
    (PreservesLimitPair.iso yoneda U U).symm (Iso.refl _) (by simp) ?_ (by simp) ?_
  · rw [Iso.symm_hom, Iso.comp_inv_eq]
    refine prod.hom_ext ?_ ?_ <;> simp [← Functor.map_comp]
  · rw [atlasProd_eq_prodComparison_comp, ← PreservesLimitPair.iso_hom, Iso.symm_hom,
      Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id]

/-- The kernel pair of a chart of `F` is the fibre product of the diagonal of `F` and the chart of
`F ⨯ F`. -/
theorem isPullback_kernelPairToProd {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    (hq : yoneda.relativelyRepresentable q) :
    IsPullback (yoneda.map (hq.fst' q) ≫ q) (yoneda.map (kernelPairToProd B S hS hq))
      (diag F) (atlasProd B S hS q) :=
  isPullback_prodLift_atlasProd B S hS (hq.isPullback' q)

/-- The morphism `R ⟶ U ⨯ U` given by the kernel pair of a chart is a monomorphism. -/
theorem mono_kernelPairToProd {U : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F}
    (hq : yoneda.relativelyRepresentable q) : Mono (kernelPairToProd B S hS hq) where
  right_cancellation x y hxy := by
    refine hq.hom_ext' ?_ ?_
    · simpa [kernelPairToProd] using congrArg (fun k ↦ k ≫ prod.fst) hxy
    · simpa [kernelPairToProd] using congrArg (fun k ↦ k ≫ prod.snd) hxy

/-- For an étale chart, the morphism of schemes underlying `R ⟶ U ⨯ U` is locally of finite type and
a monomorphism. -/
theorem locallyOfFiniteType_and_mono_toScheme_kernelPairToProd {U : BigFppfOver B S hS}
    (q : yoneda.obj U ⟶ F)
    (hqEtale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q) :
    LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map
        (kernelPairToProd B S hS hqEtale.rep)) ∧
      Mono ((BigFppfOver.toScheme B S hS).map (kernelPairToProd B S hS hqEtale.rep)) := by
  set T := BigFppfOver.toScheme B S hS with hT
  set j := kernelPairToProd B S hS hqEtale.rep with hj
  have hfst : j ≫ prod.fst = hqEtale.rep.fst' q := prod.lift_fst _ _
  have : Etale (T.map (hqEtale.rep.fst' q)) :=
    hqEtale.property q (yoneda.map (hqEtale.rep.snd q)) (hqEtale.rep.fst' q)
      (hqEtale.rep.isPullback' q).flip
  have hcomp : LocallyOfFiniteType (T.map j ≫ T.map (prod.fst (X := U) (Y := U))) := by
    rw [← T.map_comp, hfst]
    infer_instance
  have : Mono j := mono_kernelPairToProd B S hS hqEtale.rep
  exact ⟨locallyOfFiniteType_of_comp (T.map j) (T.map prod.fst),
    preserves_mono_of_preservesLimit _ j⟩

/-! ### Properties of the diagonal -/

/-- Let `F` be a presheaf with representable diagonal and a surjective étale chart `q : h_U ⟶ F`
with kernel pair `s, t : R ⟶ U`.  A property of morphisms of schemes that is stable under base
change and fppf local on the target holds for every represented base change of the diagonal of `F`
if it holds for `R ⟶ U ⨯ U`. -/
theorem presheaf_diag_of_kernelPair (Q : MorphismProperty Scheme.{u})
    [Q.IsStableUnderBaseChange] [MorphismProperty.IsLocalAtTarget Q Scheme.fppfPrecoverage]
    (hdiag : yoneda.relativelyRepresentable (diag F))
    {U R : BigFppfOver B S hS} {q : yoneda.obj U ⟶ F} {s t : R ⟶ U}
    (hst : IsPullback (yoneda.map s) (yoneda.map t) q q)
    (hqSurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q)
    (hqEtale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) q)
    (hQ : Q ((BigFppfOver.toScheme B S hS).map (prod.lift s t))) :
    (MorphismProperty.presheaf (Q.inverseImage (BigFppfOver.toScheme B S hS))) (diag F) :=
  (presheaf_inverseImage_iff_atlas_snd B S hS Q (diag F) hdiag (U ⨯ U) (atlasProd B S hS q)
    (presheaf_atlasProd B S hS _ q hqSurj) (presheaf_atlasProd B S hS _ q hqEtale)).2
      (property_of_isPullback_of_isPullback B S hS (hdiag.isPullback _)
        (isPullback_prodLift_atlasProd B S hS hst) hQ)

/-- The implication from the represented base changes to the étale charts, for a property `P` of
morphisms of schemes: if every represented base change of a morphism of presheaves has `P`, then the
morphism has `P` on every étale chart.  See condition (1) of [Stacks Project, Tag 03MJ]. -/
abbrev PresheafImpliesHoldsOnEveryEtaleChart (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ {G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (φ : G ⟶ H),
    (MorphismProperty.presheaf (P.inverseImage (BigFppfOver.toScheme B S hS))) φ →
    HoldsOnEveryEtaleChart B S hS P φ

end AlgebraicGeometry.Space

namespace AlgebraicGeometry

open Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The kernel pair `R = U ×_F U` of a chart `q : h_U ⟶ F`, with the identification of `R ⟶ U ⨯ U`
as the base change of the diagonal of `F`. -/
structure AtlasKernelPair {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}
    (q : yoneda.obj U ⟶ F) where
  /-- The kernel pair, an object of the site. -/
  R : BigFppfOver B S hS
  /-- The first projection. -/
  s : R ⟶ U
  /-- The second projection. -/
  t : R ⟶ U
  /-- The structure morphism to `F`. -/
  toSpace : yoneda.obj R ⟶ F
  /-- `s` and `t` form a kernel pair of `q`. -/
  kernelPair : IsPullback (yoneda.map s) (yoneda.map t) q q
  /-- The diagonal of `F` pulls back along the chart of `F ⨯ F` to `(s, t)`. -/
  diagonalPullback :
    IsPullback toSpace (yoneda.map (prod.lift s t)) (diag F) (atlasProd B S hS q)

/-- The kernel pair of a chart of a presheaf with representable diagonal. -/
noncomputable def atlasKernelPair {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}
    (q : yoneda.obj U ⟶ F) (hdiag : yoneda.relativelyRepresentable (diag F)) :
    AtlasKernelPair B S hS q where
  R := (hdiag.of_diag q).pullback q
  s := (hdiag.of_diag q).fst' q
  t := (hdiag.of_diag q).snd q
  toSpace := (hdiag.of_diag q).fst q ≫ q
  kernelPair := (hdiag.of_diag q).isPullback' q
  diagonalPullback := by
    simpa using isPullback_prodLift_atlasProd B S hS ((hdiag.of_diag q).isPullback' q)

/-- **Stacks 02X4, part (1).** Every represented base change of the diagonal of an algebraic space
over `S` is locally of finite type. -/
@[stacks 02X4 "part (1)"]
theorem presheaf_locallyOfFiniteType_diag (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (diag F) := by
  obtain ⟨U, q, hqSurj, hqEtale⟩ := hF.exists_atlas
  exact presheaf_diag_of_kernelPair B S hS _ hF.diagonal_representable (hqEtale.rep.isPullback' q)
    hqSurj hqEtale (locallyOfFiniteType_and_mono_toScheme_kernelPairToProd B S hS q hqEtale).1

/-- **Stacks 02X4, part (2).** Every represented base change of the diagonal of an algebraic space
over `S` is a monomorphism of schemes. -/
@[stacks 02X4 "part (2)"]
theorem presheaf_monomorphisms_diag (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (MorphismProperty.monomorphisms Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (diag F) :=
  monomorphisms_diag_of_representable B S hS hF.diagonal_representable

/-- **Stacks 02X4, part (3).** Every represented base change of the diagonal of an algebraic space
over `S` is separated. -/
@[stacks 02X4 "part (3)"]
theorem presheaf_isSeparated_diag (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@IsSeparated.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (diag F) := by
  refine MorphismProperty.relative_monotone (F := yoneda)
    (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS) ?_) _
    (presheaf_monomorphisms_diag B S hS F hF)
  exact fun _ _ f (_ : Mono f) ↦ IsSeparated.isSeparated_of_mono f

/-- **Stacks 02X4, part (4).** Every represented base change of the diagonal of an algebraic space
over `S` is locally of finite type and locally quasi-finite. -/
@[stacks 02X4 "part (4)"]
theorem presheaf_locallyQuasiFinite_diag (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u}))
      (BigFppfOver.toScheme B S hS))) (diag F) := by
  refine ⟨hF.diagonal_representable, fun _ _ g fst snd sq ↦ ?_⟩
  have hft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map snd) :=
    (presheaf_locallyOfFiniteType_diag B S hS F hF).property g fst snd sq
  have : Mono ((BigFppfOver.toScheme B S hS).map snd) :=
    mono_toScheme_map_of_isPullback_diag B S hS g fst snd sq
  exact ⟨hft, inferInstance⟩

end AlgebraicGeometry
