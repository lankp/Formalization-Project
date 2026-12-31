/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/ContainmentConstructible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Constructible.Homeomorph
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.FibrewiseContainment
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.GenericFibrePoints
public import SchemeTheory.MorphismsOfSchemes.AssociatedPointsPullback
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme

/-!
# The locus of fibrewise containment of associated points

Let `f : X ⟶ Y` be a morphism, `F` an `𝒪_X`-module and `U` an open of `X`.  The subject is
the locus of the `y` in `Y` such that the associated points of `F` in the fibre over `y` are in `U`.

## Main definitions

* `DCAG.RelativeAssassin.fibrewiseContainment`: the locus.

## Main results

* `DCAG.RelativeAssassin.isConstructible_fibrewiseContainment`: the locus is constructible for `f`
  and `F` of finite type and `Y` a Noetherian space.
* `DCAG.RelativeAssassin.isLocallyConstructible_fibrewiseContainment`: the locus is locally
  constructible for `f` and `F` of finite presentation and `U` quasi-compact over `Y`.

## References

* [Stacks Project, Tag 053Z](053Z)
* [Stacks Project, Tag 05KQ](05KQ)
* [Stacks Project, Tag 05KR](05KR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace DCAG.RelativeAssassin

variable {X Y : Scheme.{u}}

/-- The locus of the `y` in `Y` such that the associated points of `F` in the fibre over `y` are in
`U`. -/
def fibrewiseContainment (f : X ⟶ Y) (F : X.Modules) (U : X.Opens) : Set Y :=
  {y : Y | DCAG.Divisors.associatedPoints ((Scheme.Modules.pullback (f.fiberι y)).obj F) ⊆
    f.fiberι y ⁻¹' (U : Set X)}

/-- A point `y` is in the locus if and only if the associated points of `F` in the fibre over `y`
are in `U`. -/
theorem mem_fibrewiseContainment (f : X ⟶ Y) (F : X.Modules) (U : X.Opens) (y : Y) :
    y ∈ fibrewiseContainment f F U ↔
      DCAG.Divisors.associatedPoints ((Scheme.Modules.pullback (f.fiberι y)).obj F) ⊆
        f.fiberι y ⁻¹' (U : Set X) :=
  Iff.rfl

/-- The locus is compatible with base change.  See also [Stacks, Tag 05KQ]. -/
theorem fibrewiseContainment_baseChange {Y' : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent] (U : X.Opens) (g : Y' ⟶ Y) :
    fibrewiseContainment (pullback.snd f g)
          ((Scheme.Modules.pullback (pullback.fst f g)).obj F) (pullback.fst f g ⁻¹ᵁ U) =
      g ⁻¹' fibrewiseContainment f F U := by
  ext z
  exact (associatedPoints_fiber_subset_preimage_iff_baseChange f F U g z).symm

/-- The locus of the inverse image of `F` and `U` along an isomorphism `X' ≅ X` is that of `F` and
`U`. -/
theorem fibrewiseContainment_comp_iso {X' : Scheme.{u}} (f : X ⟶ Y) (e : X' ≅ X) (F : X.Modules)
    (U : X.Opens) :
    fibrewiseContainment (e.hom ≫ f) ((Scheme.Modules.pullback e.hom).obj F) (e.hom ⁻¹ᵁ U) =
      fibrewiseContainment f F U := by
  ext y
  have h₁ : (e.hom ≫ f) ≫ 𝟙 Y = e.hom ≫ f := by simp
  have h₂ : Y.fromSpecResidueField y ≫ 𝟙 Y =
      𝟙 (Spec (Y.residueField y)) ≫ Y.fromSpecResidueField y := by simp
  let k : (e.hom ≫ f).fiber y ⟶ f.fiber y :=
    pullback.map (e.hom ≫ f) (Y.fromSpecResidueField y) f (Y.fromSpecResidueField y) e.hom
      (𝟙 (Spec (Y.residueField y))) (𝟙 Y) h₁ h₂
  have hk : IsIso k :=
    pullback.map_isIso (e.hom ≫ f) (Y.fromSpecResidueField y) f (Y.fromSpecResidueField y) e.hom
      (𝟙 (Spec (Y.residueField y))) (𝟙 Y) h₁ h₂
  have hw : k ≫ f.fiberι y = (e.hom ≫ f).fiberι y ≫ e.hom := pullback.lift_fst _ _ _
  have hwpt (x : (e.hom ≫ f).fiber y) : f.fiberι y (k x) = e.hom ((e.hom ≫ f).fiberι y x) := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun h : (e.hom ≫ f).fiber y ⟶ X ↦ h x) hw
  have hass : DCAG.Divisors.associatedPoints
        ((Scheme.Modules.pullback ((e.hom ≫ f).fiberι y)).obj
          ((Scheme.Modules.pullback e.hom).obj F)) =
      k ⁻¹' DCAG.Divisors.associatedPoints
        ((Scheme.Modules.pullback (f.fiberι y)).obj F) := by
    rw [DCAG.Divisors.associatedPoints_pullback_comp, ← hw,
      ← DCAG.Divisors.associatedPoints_pullback_comp]
    exact DCAG.Divisors.associatedPoints_pullback_of_iso (asIso k) _
  have hopen : (e.hom ≫ f).fiberι y ⁻¹' ((e.hom ⁻¹ᵁ U : X'.Opens) : Set X') =
      k ⁻¹' (f.fiberι y ⁻¹' (U : Set X)) := by
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.coe_preimage, hwpt x]
  rw [mem_fibrewiseContainment, mem_fibrewiseContainment, hass, hopen]
  exact (Scheme.homeoOfIso (asIso k)).surjective.preimage_subset_preimage_iff

/-- Data `(X', F', U')` and `(X, F, U)` that are isomorphic over `Y` have the same locus. -/
theorem fibrewiseContainment_eq_of_iso {X' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y) (e : X' ≅ X)
    (he : e.hom ≫ f = f') (F : X.Modules) (F' : X'.Modules)
    (eF : F' ≅ (Scheme.Modules.pullback e.hom).obj F) (U : X.Opens) (U' : X'.Opens)
    (hU : U' = e.hom ⁻¹ᵁ U) :
    fibrewiseContainment f' F' U' = fibrewiseContainment f F U := by
  subst he
  subst hU
  rw [← fibrewiseContainment_comp_iso f e F U]
  ext y
  rw [mem_fibrewiseContainment, mem_fibrewiseContainment,
    DCAG.Divisors.associatedPoints_congr
      ((Scheme.Modules.pullback ((e.hom ≫ f).fiberι y)).mapIso eF)]

/-- Let `i` be an embedding and `V` a nonempty open of its source.  Then there is an open `O` of the
target that meets the image of `i`, and meets it in the image of `V`. -/
private theorem exists_isOpen_inter_range_subset {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] {i : T → S} (hi : IsEmbedding i) {V : Set T} (hV : IsOpen V)
    (hne : V.Nonempty) :
    ∃ O, IsOpen O ∧ (O ∩ Set.range i).Nonempty ∧ O ∩ Set.range i ⊆ i '' V := by
  obtain ⟨O, hO, rfl⟩ := hi.isInducing.isOpen_iff.mp hV
  obtain ⟨z, hz⟩ := hne
  refine ⟨O, hO, ⟨i z, hz, z, rfl⟩, ?_⟩
  rintro _ ⟨hy, z, rfl⟩
  exact ⟨z, hy, rfl⟩

/-- For an irreducible closed subset `Z` of the base, the locus contains a nonempty open of `Z` or
is disjoint from one. -/
theorem exists_open_inter_dichotomy (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (U : X.Opens) (Z : Set Y)
    (hZirr : IsIrreducible Z) (hZcl : IsClosed Z) :
    (∃ V : Set Y, IsOpen V ∧ (V ∩ Z).Nonempty ∧ V ∩ Z ⊆ fibrewiseContainment f F U) ∨
      (∃ V : Set Y, IsOpen V ∧ (V ∩ Z).Nonempty ∧
        Disjoint (V ∩ Z) (fibrewiseContainment f F U)) := by
  let J : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hZcl⟩ : Closeds Y)
  have hrange : Set.range J.subschemeι = Z :=
    J.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  have : IrreducibleSpace J.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme Y _ (hrange ▸ hZirr)
  have hη := genericPoint_spec J.subscheme
  have hlocus := fibrewiseContainment_baseChange f F U J.subschemeι
  by_cases h : genericPoint J.subscheme ∈ fibrewiseContainment (pullback.snd f J.subschemeι)
      ((Scheme.Modules.pullback (pullback.fst f J.subschemeι)).obj F)
      (pullback.fst f J.subschemeι ⁻¹ᵁ U)
  · obtain ⟨V, hne, hV⟩ :=
      DCAG.Divisors.exists_open_associatedPoints_fiber_subset _ _ _ _ hη h
    obtain ⟨O, hO, hOne, hOV⟩ :=
      exists_isOpen_inter_range_subset J.subschemeι.isEmbedding V.isOpen hne
    rw [hrange] at hOne hOV
    refine .inl ⟨O, hO, hOne, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := hOV hy
    exact hlocus.le (hV z hz)
  · obtain ⟨V, hne, hV⟩ := exists_open_forall_not_associatedPoints_fibre_subset _ _ _ _ hη h
    obtain ⟨O, hO, hOne, hOV⟩ :=
      exists_isOpen_inter_range_subset J.subschemeι.isEmbedding V.isOpen hne
    rw [hrange] at hOne hOV
    refine .inr ⟨O, hO, hOne, Set.disjoint_left.mpr fun y hy hyE ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := hOV hy
    exact hV z hz (hlocus.ge hyE)

/-- For `f` and `F` of finite type and `Y` a Noetherian space, the locus is constructible. -/
theorem isConstructible_fibrewiseContainment [NoetherianSpace Y] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] (U : X.Opens) :
    IsConstructible (fibrewiseContainment f F U) :=
  Topology.isConstructible_of_open_dichotomy fun Z hZirr hZcl ↦
    exists_open_inter_dichotomy f F U Z hZirr hZcl

/-- For `β ≫ δ = g`, the base change along `β` of the first projection of `T ×_B P` is the first
projection of `S ×_B P`. -/
private theorem exists_pullback_stage_iso {C : Type*} [Category C] [HasPullbacks C]
    {B S T P : C} (δ : T ⟶ B) (p : P ⟶ B) (β : S ⟶ T) (g : S ⟶ B) (h : β ≫ δ = g) :
    ∃ ee : pullback (pullback.fst δ p) β ≅ pullback g p,
      ee.hom ≫ pullback.fst g p = pullback.snd (pullback.fst δ p) β ∧
        ee.hom ≫ pullback.snd g p =
          pullback.fst (pullback.fst δ p) β ≫ pullback.snd δ p := by
  let ee := pullbackSymmetry (pullback.fst δ p) β ≪≫
    pullbackRightPullbackFstIso δ p β ≪≫ pullback.congrHom h rfl
  have hfst : (pullback.congrHom h rfl).hom ≫ pullback.fst g p = pullback.fst (β ≫ δ) p := by
    simp only [pullback.congrHom_hom, pullback.map, Category.comp_id, pullback.lift_fst]
  have hsnd : (pullback.congrHom h rfl).hom ≫ pullback.snd g p = pullback.snd (β ≫ δ) p := by
    simp only [pullback.congrHom_hom, pullback.map, Category.comp_id, pullback.lift_snd]
  refine ⟨ee, ?_, ?_⟩
  · simp only [ee, Iso.trans_hom, Category.assoc, hfst,
      pullbackRightPullbackFstIso_hom_fst, pullbackSymmetry_hom_comp_fst]
  · simp only [ee, Iso.trans_hom, Category.assoc, hsnd,
      pullbackRightPullbackFstIso_hom_snd]
    rw [← Category.assoc, pullbackSymmetry_hom_comp_snd]

/-- For a compact open `V` of the base and `U` quasi-compact over it, the inverse image of `U` in
the base change to `V` is compact. -/
private theorem isCompact_preimage_pullback_fst (f : X ⟶ Y) (U : X.Opens)
    [QuasiCompact (U.ι ≫ f)] (V : Y.Opens) (hV : IsCompact (V : Set Y)) :
    IsCompact ((pullback.fst f V.ι ⁻¹ᵁ U : (pullback f V.ι : Scheme.{u}).Opens) :
      Set (pullback f V.ι : Scheme.{u})) := by
  have hrange : Set.range (pullback.fst f V.ι).base = ((f ⁻¹ᵁ V : X.Opens) : Set X) := by
    have hs : Function.Surjective (pullbackRestrictIsoRestrict f V).inv.base :=
      (Scheme.homeoOfIso (pullbackRestrictIsoRestrict f V).symm).surjective
    rw [← (f ⁻¹ᵁ V).range_ι, ← pullbackRestrictIsoRestrict_inv_fst f V]
    exact (hs.range_comp _).symm
  have hUV : IsCompact ((U : Set X) ∩ ((f ⁻¹ᵁ V : X.Opens) : Set X)) := by
    have h1 : IsCompact ((((U.ι ≫ f) ⁻¹ᵁ V : U.toScheme.Opens)) : Set U.toScheme) :=
      (U.ι ≫ f).isCompact_preimage hV
    have h2 := h1.image U.ι.continuous
    rw [Scheme.Hom.comp_preimage] at h2
    rw [show (U.ι.base '' ((U.ι ⁻¹ᵁ (f ⁻¹ᵁ V) : U.toScheme.Opens) : Set U.toScheme)) =
        U.ι.base '' (U.ι.base ⁻¹' ((f ⁻¹ᵁ V : X.Opens) : Set X)) from rfl,
      Set.image_preimage_eq_inter_range, U.range_ι, Set.inter_comm] at h2
    exact h2
  rw [(pullback.fst f V.ι).isEmbedding.isCompact_iff,
    show ((pullback.fst f V.ι ⁻¹ᵁ U : (pullback f V.ι : Scheme.{u}).Opens) :
        Set (pullback f V.ι : Scheme.{u})) = (pullback.fst f V.ι).base ⁻¹' (U : Set X) from rfl,
    Set.image_preimage_eq_inter_range, hrange]
  exact hUV

/-- The spectrum of a subring generated by a finite set is a Noetherian space. -/
private theorem noetherianSpace_spec_adjoin_finset (R : CommRingCat.{u}) (s : Finset R) :
    NoetherianSpace (Spec (CommRingCat.of (Algebra.adjoin ℤ (s : Set R)))) := by
  have : Algebra.FiniteType ℤ (Algebra.adjoin ℤ (s : Set R)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  have := Algebra.FiniteType.isNoetherianRing ℤ (Algebra.adjoin ℤ (s : Set R))
  infer_instance

/-- Let `β ≫ δ = g`, and let `π : S ×_B P ⟶ T ×_B P` lie over `β`.  If `(f, F, U)` is isomorphic to
the inverse image along `π` of `(Fn, Un)` on `T ×_B P`, then its locus is the inverse image under
`β` of that of `(Fn, Un)`. -/
private theorem fibrewiseContainment_eq_preimage_of_stage {S T B P : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (U : X.Opens) (δ : T ⟶ B) (p : P ⟶ B) (β : S ⟶ T) (g : S ⟶ B)
    (hβδ : β ≫ δ = g) (π : (pullback g p : Scheme.{u}) ⟶ (pullback δ p : Scheme.{u}))
    (hπfst : π ≫ pullback.fst δ p = pullback.fst g p ≫ β)
    (hπsnd : π ≫ pullback.snd δ p = pullback.snd g p)
    (eT : X ≅ (pullback g p : Scheme.{u})) (heTf : eT.hom ≫ pullback.fst g p = f)
    [LocallyOfFiniteType (pullback.fst δ p)] (Fn : (pullback δ p : Scheme.{u}).Modules)
    [Fn.IsQuasicoherent]
    (eFn : (Scheme.Modules.pullback eT.inv).obj F ≅ (Scheme.Modules.pullback π).obj Fn)
    (Un : (pullback δ p : Scheme.{u}).Opens) (hUn : π ⁻¹ᵁ Un = eT.inv ⁻¹ᵁ U) :
    fibrewiseContainment f F U = β ⁻¹' fibrewiseContainment (pullback.fst δ p) Fn Un := by
  obtain ⟨eQ, hQ1, hQ2⟩ := exists_pullback_stage_iso δ p β g hβδ
  have hMap : eQ.hom ≫ π = pullback.fst (pullback.fst δ p) β := by
    refine pullback.hom_ext (f := δ) (g := p) ?_ ?_
    · rw [Category.assoc, hπfst, ← Category.assoc, hQ1]
      exact (pullback.condition (f := pullback.fst δ p) (g := β)).symm
    · rw [Category.assoc, hπsnd]
      exact hQ2
  let eXQ : X ≅ (pullback (pullback.fst δ p) β : Scheme.{u}) := eT ≪≫ eQ.symm
  have heXQf : eXQ.hom ≫ pullback.snd (pullback.fst δ p) β = f := by
    simpa only [eXQ, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hQ1, Iso.inv_hom_id_assoc]
      using heTf
  have heXQπ : eXQ.hom ≫ pullback.fst (pullback.fst δ p) β = eT.hom ≫ π := by
    simp only [eXQ, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hMap, Iso.inv_hom_id_assoc]
  let eFX : (Scheme.Modules.pullback eXQ.hom).obj
        ((Scheme.Modules.pullback (pullback.fst (pullback.fst δ p) β)).obj Fn) ≅ F :=
    (Scheme.Modules.pullbackComp eXQ.hom (pullback.fst (pullback.fst δ p) β)).app Fn ≪≫
      (Scheme.Modules.pullbackCongr heXQπ).app Fn ≪≫
      ((Scheme.Modules.pullbackComp eT.hom π).app Fn).symm ≪≫
      (Scheme.Modules.pullback eT.hom).mapIso eFn.symm ≪≫
      (Scheme.Modules.pullbackComp eT.hom eT.inv).app F ≪≫
      (Scheme.Modules.pullbackCongr eT.hom_inv_id).app F ≪≫
      (Scheme.Modules.pullbackId X).app F
  have hUX : U = eXQ.hom ⁻¹ᵁ (pullback.fst (pullback.fst δ p) β ⁻¹ᵁ Un) := by
    rw [← Scheme.Hom.comp_preimage, heXQπ, Scheme.Hom.comp_preimage, hUn,
      ← Scheme.Hom.comp_preimage, eT.hom_inv_id]
    simp
  rw [fibrewiseContainment_eq_of_iso (pullback.snd (pullback.fst δ p) β) f eXQ heXQf
    ((Scheme.Modules.pullback (pullback.fst (pullback.fst δ p) β)).obj Fn) F eFX.symm
    (pullback.fst (pullback.fst δ p) β ⁻¹ᵁ Un) U hUX]
  exact fibrewiseContainment_baseChange (pullback.fst δ p) Fn Un β

/-- Over a cofiltered limit of quasi-compact quasi-separated schemes with affine transition maps, a
module of finite presentation and a quasi-compact open come from a common stage. -/
private theorem exists_stage_pullback_iso_and_preimage_eq {I : Type u} [Category.{u} I]
    [IsCofiltered I] (D : I ⥤ Scheme.{u}) [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] (c : Cone D)
    (hc : IsLimit c) (F : c.pt.Modules) [F.IsFinitePresentation] (U : c.pt.Opens)
    (hU : IsCompact (U : Set c.pt)) :
    ∃ (n : I) (Fn : (D.obj n).Modules), Fn.IsFinitePresentation ∧
      Nonempty (F ≅ (Scheme.Modules.pullback (c.π.app n)).obj Fn) ∧
      ∃ Un : (D.obj n).Opens, c.π.app n ⁻¹ᵁ Un = U := by
  obtain ⟨k₀, Fk₀, hFk₀, ⟨eF₀⟩⟩ :=
    DCAG.AlgebraicGeometry.ModuleLimits.exists_isFinitePresentation_pullback_iso_of_qcqs D c hc F
  obtain ⟨k₁, Uk₁, -, hUk₁⟩ := AlgebraicGeometry.exists_preimage_eq D c hc U hU
  let m₀ : IsCofiltered.min k₀ k₁ ⟶ k₀ := IsCofiltered.minToLeft k₀ k₁
  let m₁ : IsCofiltered.min k₀ k₁ ⟶ k₁ := IsCofiltered.minToRight k₀ k₁
  refine ⟨IsCofiltered.min k₀ k₁, (Scheme.Modules.pullback (D.map m₀)).obj Fk₀,
    DCAG.Modules.isFinitePresentation_pullback (D.map m₀) Fk₀ hFk₀,
    ⟨eF₀ ≪≫ (Scheme.Modules.pullbackCongr (c.w m₀)).symm.app Fk₀ ≪≫
      ((Scheme.Modules.pullbackComp (c.π.app _) (D.map m₀)).app Fk₀).symm⟩,
    D.map m₁ ⁻¹ᵁ Uk₁, ?_⟩
  rw [show c.π.app _ ⁻¹ᵁ (D.map m₁ ⁻¹ᵁ Uk₁) = (c.π.app _ ≫ D.map m₁) ⁻¹ᵁ Uk₁ from
    (Scheme.Hom.comp_preimage _ _ _).symm, c.w m₁]
  exact hUk₁

/-- Let the base be a cofiltered limit of quasi-compact quasi-separated Noetherian spaces with
affine transition maps, and let `f` come from a stage.  Then the locus is locally constructible. -/
private theorem isLocallyConstructible_fibrewiseContainment_of_model {I : Type u} [Category.{u} I]
    [IsCofiltered I] (D : I ⥤ Scheme.{u}) [∀ {j k : I} (e : j ⟶ k), IsAffineHom (D.map e)]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ j, NoetherianSpace (D.obj j)] (c : Cone D) (hc : IsLimit c) {X : Scheme.{u}}
    (f : X ⟶ c.pt) (F : X.Modules) [F.IsFinitePresentation] (U : X.Opens)
    (hU : IsCompact (U : Set X)) (i : I) (Xi : Over (D.obj i)) [LocallyOfFiniteType Xi.hom]
    [QuasiCompact Xi.hom] [QuasiSeparated Xi.hom]
    (eT : X ≅ (pullback (c.π.app i) Xi.hom : Scheme.{u}))
    (heTf : eT.hom ≫ pullback.fst (c.π.app i) Xi.hom = f) :
    IsLocallyConstructible (fibrewiseContainment f F U) := by
  let dg : Over i ⥤ Scheme.{u} := baseChangeDiagram D i Xi
  let cc : Cone dg := baseChangeCone D c i Xi
  have hcc : IsLimit cc := baseChangeConeIsLimit D hc i Xi
  have hdgah : ∀ {j k : Over i} (ee : j ⟶ k), IsAffineHom (dg.map ee) := fun ee ↦
    isAffineHom_baseChangeDiagram_map D i Xi ee
  have hdgcpt (j : Over i) : CompactSpace (dg.obj j) :=
    have : QuasiCompact (pullback.fst (D.map j.hom) Xi.hom) := inferInstance
    (QuasiCompact.compactSpace_of_compactSpace (pullback.fst (D.map j.hom) Xi.hom) :)
  have hdgqs (j : Over i) : QuasiSeparatedSpace (dg.obj j) :=
    have : QuasiSeparated (pullback.fst (D.map j.hom) Xi.hom) := inferInstance
    (quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D.map j.hom) Xi.hom) :)
  let FT : cc.pt.Modules := (Scheme.Modules.pullback eT.inv).obj F
  have hFT : FT.IsFinitePresentation :=
    DCAG.Modules.isFinitePresentation_pullback eT.inv F inferInstance
  obtain ⟨n, Fn₀, hFn₀, ⟨eFn⟩, Un, hUneq⟩ :=
    exists_stage_pullback_iso_and_preimage_eq dg cc hcc FT (eT.inv ⁻¹ᵁ U)
      (eT.inv.isCompact_preimage hU)
  let δ : D.obj n.left ⟶ D.obj i := D.map n.hom
  let π : (pullback (c.π.app i) Xi.hom : Scheme.{u}) ⟶ (pullback δ Xi.hom : Scheme.{u}) :=
    cc.π.app n
  let Fn : (pullback δ Xi.hom : Scheme.{u}).Modules := Fn₀
  have hFnfp : Fn.IsFinitePresentation := hFn₀
  have hFnqc : Fn.IsQuasicoherent := DCAG.Modules.isQuasicoherent_of_isFinitePresentation Fn
  have hFnft : Fn.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation Fn
  rw [fibrewiseContainment_eq_preimage_of_stage f F U δ Xi.hom (c.π.app n.left) (c.π.app i)
    (c.w n.hom) π (baseChangeTransition_fst _ _ _ (c.w n.hom) Xi)
    (baseChangeTransition_snd _ _ _ (c.w n.hom) Xi) eT heTf Fn eFn Un hUneq]
  exact AlgebraicGeometry.isLocallyConstructible_preimage (c.π.app n.left)
    (isConstructible_fibrewiseContainment (pullback.fst δ Xi.hom) Fn Un).isLocallyConstructible

/-- The set `fibrewiseContainment f F U` is locally constructible: the case of the spectrum of a
ring as base ([Stacks, Tag 05KR]). -/
private theorem isLocallyConstructible_fibrewiseContainment_spec {X : Scheme.{u}}
    (R : CommRingCat.{u}) (f : X ⟶ Spec R) (hf : AlgebraicGeometry.FinitePresentation f)
    (F : X.Modules) [F.IsFinitePresentation] (U : X.Opens)
    (hU : IsCompact (U : Set X)) :
    IsLocallyConstructible (fibrewiseContainment f F U) := by
  let D : (Finset R)ᵒᵖ ⥤ Scheme.{u} := R.finiteSubalgebras.op ⋙ Scheme.Spec
  let cBase : Cone D := Scheme.Spec.mapCone R.finiteSubalgebrasCocone.op
  let c : Cone D := { pt := Spec R, π := cBase.π }
  have hc : IsLimit c := by
    change IsLimit cBase
    exact isLimitOfPreserves _ R.finiteSubalgebrasIsColimit.op
  have hDaff : ∀ j, IsAffine (D.obj j) := fun j ↦ inferInstanceAs (IsAffine (Spec _))
  have hDah : ∀ {j k : (Finset R)ᵒᵖ} (ee : j ⟶ k), IsAffineHom (D.map ee) := fun _ ↦ inferInstance
  have hDcpt : ∀ j, CompactSpace (D.obj j) := fun j ↦ inferInstance
  have hDqs : ∀ j, QuasiSeparatedSpace (D.obj j) := fun j ↦ inferInstance
  obtain ⟨i, Xi, hXi, ⟨e⟩⟩ :=
    AlgebraicGeometry.LimitFPObjectDescent.exists_model_of_finitePresentation D c hc
      (Over.mk f) hf
  have hXilfp : LocallyOfFinitePresentation Xi.hom := hXi.1
  have hXiqc : QuasiCompact Xi.hom := hXi.2.1
  have hXiqs : QuasiSeparated Xi.hom := hXi.2.2
  let g : Spec R ⟶ D.obj i := c.π.app i
  let eX : X ≅ (pullback Xi.hom g : Scheme.{u}) := (Over.forget (Spec R)).mapIso e
  have heXf : eX.hom ≫ pullback.snd Xi.hom g = f := Over.w e.hom
  let eT : X ≅ (pullback g Xi.hom : Scheme.{u}) := eX ≪≫ pullbackSymmetry Xi.hom g
  have heTf : eT.hom ≫ pullback.fst g Xi.hom = f := by
    simpa only [eT, Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst] using heXf
  have hDnoeth : ∀ j, NoetherianSpace (D.obj j) := fun j ↦
    noetherianSpace_spec_adjoin_finset R j.unop
  exact isLocallyConstructible_fibrewiseContainment_of_model D c hc f F U hU i Xi eT heTf

/-- The set `fibrewiseContainment f F U` is locally constructible: the case of an affine base
([Stacks, Tag 05KR]). -/
private theorem isLocallyConstructible_fibrewiseContainment_of_isAffine [IsAffine Y]
    (f : X ⟶ Y) (hf : AlgebraicGeometry.FinitePresentation f) (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFinitePresentation] (U : X.Opens) (hU : IsCompact (U : Set X)) :
    IsLocallyConstructible (fibrewiseContainment f F U) := by
  obtain ⟨_, _, _⟩ := hf
  have hft : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  let h : Y ≅ Spec Γ(Y, ⊤) := Y.isoSpec
  refine (Homeomorph.isLocallyConstructible_preimage_iff (Scheme.homeoOfIso h).symm
    (fibrewiseContainment f F U)).mp ?_
  rw [show (⇑(Scheme.homeoOfIso h).symm ⁻¹' fibrewiseContainment f F U) =
    h.inv.base ⁻¹' fibrewiseContainment f F U from rfl,
    ← fibrewiseContainment_baseChange f F U h.inv]
  exact isLocallyConstructible_fibrewiseContainment_spec Γ(Y, ⊤) (pullback.snd f h.inv)
    ⟨inferInstance, inferInstance, inferInstance⟩
    ((Scheme.Modules.pullback (pullback.fst f h.inv)).obj F) (pullback.fst f h.inv ⁻¹ᵁ U)
    ((pullback.fst f h.inv).isCompact_preimage hU)

/-- For `f` and `F` of finite presentation and `U` quasi-compact over `Y`, the locus is locally
constructible. -/
@[stacks 05KR]
theorem isLocallyConstructible_fibrewiseContainment (f : X ⟶ Y)
    (hf : AlgebraicGeometry.FinitePresentation f) (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFinitePresentation] (U : X.Opens) [QuasiCompact (U.ι ≫ f)] :
    IsLocallyConstructible (fibrewiseContainment f F U) := by
  obtain ⟨_, _, _⟩ := hf
  have hft : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  rw [Topology.IsLocallyConstructible.iff_of_isOpenCover
    (U := fun V : Y.affineOpens ↦ V.1) (iSup_affineOpens_eq_top Y)]
  intro V
  have hbase : fibrewiseContainment (pullback.snd f V.1.ι)
        ((Scheme.Modules.pullback (pullback.fst f V.1.ι)).obj F)
        (pullback.fst f V.1.ι ⁻¹ᵁ U) = V.1.ι.base ⁻¹' fibrewiseContainment f F U :=
    fibrewiseContainment_baseChange f F U V.1.ι
  have hfp' : AlgebraicGeometry.FinitePresentation (pullback.snd f V.1.ι) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hVaff : IsAffine V.1.toScheme := V.2
  have hres := isLocallyConstructible_fibrewiseContainment_of_isAffine (pullback.snd f V.1.ι)
    hfp' ((Scheme.Modules.pullback (pullback.fst f V.1.ι)).obj F)
    (pullback.fst f V.1.ι ⁻¹ᵁ U) (isCompact_preimage_pullback_fst f U V.1 V.2.isCompact)
  rw [hbase] at hres
  exact hres

end DCAG.RelativeAssassin
