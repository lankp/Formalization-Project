/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/AffinePointwiseChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineBaseInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseSpec

/-!
# The base change composition over a pushout square of rings

Let `R → A → A'`, `R → R' → A'` be a pushout square of rings, `E ∈ D(𝒪_{Spec A})` and
`E' ∈ D(𝒪_{Spec A'})` with quasi-coherent cohomology, and `ψ : L(Spec c)^*E ⟶ E'`. If the maps on
the cohomology of stalks that `ψ` induces (`AlgebraicGeometry.baseChangeCohomologyMap`, [Stacks, Tag
0DJ7]) are invertible for the square of spectra, so is the composition
`L(Spec b)^*R(Spec a)_*E ⟶ R(Spec d)_*L(Spec c)^*E ⟶ R(Spec d)_*E'` ([Stacks, Tag 0DJ9]).

## Main results

* `DCAG.Cohomology.DerivedBaseChange.isIso_comp_specMap_of_isQuasicoherent`: this statement.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.DerivedBaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {R A R' A' : CommRingCat.{u}} {a : R ⟶ A} {b : R ⟶ R'} {c : A ⟶ A'} {d : R' ⟶ A'}

/-- If `t = 𝟙`, `q ≫ qθ = h ≫ q'` and `q' ≫ q'inv = 𝟙`, then
`a ≫ b ≫ h = ((a ≫ b ≫ t ≫ q) ≫ qθ) ≫ q'inv`. -/
private theorem datum_chase {C : Type*} [Category C] {P₀ P₁ P₂ P₃ P₄ P₅ : C} (a : P₀ ⟶ P₁)
    (b : P₁ ⟶ P₂) (t : P₂ ⟶ P₂) (h : P₂ ⟶ P₃) (q : P₂ ⟶ P₄) (qθ : P₄ ⟶ P₅) (q' : P₃ ⟶ P₅)
    (q'inv : P₅ ⟶ P₃) (ht : t = 𝟙 _) (hn : q ≫ qθ = h ≫ q') (hinv : q' ≫ q'inv = 𝟙 _) :
    a ≫ b ≫ h = ((a ≫ b ≫ t ≫ q) ≫ qθ) ≫ q'inv := by
  subst ht
  simp only [Category.assoc, Category.id_comp, reassoc_of% hn, hinv, Category.comp_id]

/-- If `qq = t ≫ gg`, `gg ≫ si = ti ≫ pinv ≫ φ ≫ vi`, and `t ≫ ti`, `p ≫ pinv` and `vi ≫ vh`
are identities, then `(p ≫ qq) ≫ si ≫ vh = φ`. -/
private theorem model_chase {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ : C} (p : X₀ ⟶ X₁)
    (t : X₁ ⟶ X₂) (gg : X₂ ⟶ X₃) (si : X₃ ⟶ X₄) (vh : X₄ ⟶ X₅) (qq : X₁ ⟶ X₃) (ti : X₂ ⟶ X₁)
    (pinv : X₁ ⟶ X₀) (φ : X₀ ⟶ X₅) (vi : X₅ ⟶ X₄) (hqq : qq = t ≫ gg)
    (hk : gg ≫ si = ti ≫ pinv ≫ φ ≫ vi) (h1 : t ≫ ti = 𝟙 _) (h2 : p ≫ pinv = 𝟙 _)
    (h3 : vi ≫ vh = 𝟙 _) : (p ≫ qq) ≫ si ≫ vh = φ := by
  subst hqq
  simp only [Category.assoc]
  rw [reassoc_of% hk, reassoc_of% h1, reassoc_of% h2, h3, Category.comp_id]

/-- If `Lu = lh ≫ uh`, `li ≫ spd = D ≫ qci`, `D ≫ vh = uh ≫ χ`, and `lh ≫ li` and `qci ≫ qch`
are identities, then `Lu ≫ χ = spd ≫ qch ≫ vh`. -/
private theorem transport_chase {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ : C} (lh : X₀ ⟶ X₁)
    (li : X₁ ⟶ X₀) (uh : X₁ ⟶ X₂) (χ : X₂ ⟶ X₃) (spd : X₀ ⟶ X₄) (D : X₁ ⟶ X₅) (qci : X₅ ⟶ X₄)
    (qch : X₄ ⟶ X₅) (vh : X₅ ⟶ X₃) (Lu : X₀ ⟶ X₂) (hLu : Lu = lh ≫ uh)
    (hs : li ≫ spd = D ≫ qci) (h1 : lh ≫ li = 𝟙 _) (h2 : qci ≫ qch = 𝟙 _)
    (hk : D ≫ vh = uh ≫ χ) : Lu ≫ χ = spd ≫ qch ≫ vh := by
  subst hLu
  rw [show spd = lh ≫ D ≫ qci by rw [← hs, reassoc_of% h1]]
  simp only [Category.assoc]
  rw [reassoc_of% h2, hk]

/-- The morphism `specPullbackDatum` of a map of complexes `ψ₀ : A' ⊗_A M ⟶ N`, written through the
localization functor on complexes. -/
theorem specPullbackDatum_eq (M : CochainComplex (ModuleCat.{u} A) ℤ)
    (N : CochainComplex (ModuleCat.{u} A') ℤ)
    (ψ₀ : ((ModuleCat.extendScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ N) :
    (derivedPullback (Spec.map c).toLRSHom.toShHom).map
        ((DerivedCategory.quotientCompQhIso (Spec A).Modules).inv.app
          (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ≫
      specPullbackDatum c M N ψ₀ =
    (pullbackComparisonOnComplex (Spec.map c)
        (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
      DerivedCategory.Q.map ((AlgebraicGeometry.tildePullbackComplexIso A A' c).hom.app
        M ≫ ((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₀)) ≫
      (DerivedCategory.quotientCompQhIso (Spec A').Modules).inv.app
        (((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).obj N) := by
  unfold pullbackComparisonOnComplex specPullbackDatum
  exact datum_chase _ _ (DerivedCategory.Qh.map
      (((modulePullback (Spec.map c).toLRSHom.toShHom).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).hom.app (((tilde.functor A).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M))) _ _ _ _ _
    ((congrArg DerivedCategory.Qh.map (Quotient.lift.isLift_hom _ _ _ _)).trans
      (CategoryTheory.Functor.map_id _ _))
    ((DerivedCategory.quotientCompQhIso (Spec A').Modules).hom.naturality
      ((AlgebraicGeometry.tildePullbackComplexIso A A' c).hom.app M ≫
        ((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).map ψ₀)).symm
    (Iso.hom_inv_id_app _ _)

/-- Every morphism `P~ ⟶ N₁~` in `D(𝒪_{Spec R})` is `s~⁻¹ g~` for maps of complexes of modules
`g : P ⟶ N` and `s : N₁ ⟶ N`, with `s~` a quasi-isomorphism. -/
private theorem exists_tilde_roof {R : CommRingCat.{u}} {P N₁ : CochainComplex (ModuleCat.{u} R) ℤ}
    (φ : DerivedCategory.Q.obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⟶
      DerivedCategory.Q.obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj N₁)) :
    ∃ (N : CochainComplex (ModuleCat.{u} R) ℤ) (g : P ⟶ N) (s : N₁ ⟶ N),
      IsIso (DerivedCategory.Q.map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map s)) ∧
      DerivedCategory.Q.map
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map g) =
        φ ≫ DerivedCategory.Q.map
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map s) := by
  let F := (tilde.functor R).mapDerivedCategory
  let fac := (tilde.functor R).mapDerivedCategoryFactors
  let β := (AlgebraicGeometry.tildeMapDerivedCategoryFullyFaithful R).preimage
    (fac.hom.app P ≫ φ ≫ fac.inv.app N₁)
  have hβ : F.map β = fac.hom.app P ≫ φ ≫ fac.inv.app N₁ :=
    (AlgebraicGeometry.tildeMapDerivedCategoryFullyFaithful R).map_preimage _
  obtain ⟨N, g, s, hs, hf⟩ := DerivedCategory.left_fac β
  have hn := (tilde.functor R).mapDerivedCategoryFactors_hom_naturality s
  have hg : DerivedCategory.Q.map g = β ≫ DerivedCategory.Q.map s := by
    rw [hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨N, g, s, ?_, ?_⟩
  · have : IsIso (fac.hom.app N₁ ≫ DerivedCategory.Q.map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map s)) := by
      rw [← hn]
      infer_instance
    exact IsIso.of_isIso_comp_left (fac.hom.app N₁) _
  · rw [← cancel_epi (fac.hom.app P), ← (tilde.functor R).mapDerivedCategoryFactors_hom_naturality,
      hg, CategoryTheory.Functor.map_comp, Category.assoc, hn, hβ]
    simp only [Category.assoc]
    exact congrArg (fun z ↦ fac.hom.app P ≫ φ ≫ z) (fac.inv_hom_id_app_assoc N₁ _)

/-- Every object of `D_QCoh(𝒪_{Spec A})` is `M~` for a K-flat complex `M` of `A`-modules. -/
private theorem exists_kFlat_tilde_iso
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing (Spec A).toSheafedSpace)))
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing (Spec A).toSheafedSpace)) n).obj E).IsQuasicoherent) :
    ∃ M : CochainComplex (ModuleCat.{u} A) ℤ, CochainComplex.KFlat.{u, u} M ∧
      Nonempty (DerivedCategory.Q.obj
        (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≅ E) := by
  obtain ⟨M₀, ⟨e⟩⟩ := AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory A E hE
  obtain ⟨M, π, hM, -, hπ, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u}
    (DerivedCategory.Q.objPreimage M₀)
  exact ⟨M, hM, ⟨((tilde.functor A).mapDerivedCategoryFactors.app M).symm ≪≫
    (tilde.functor A).mapDerivedCategory.mapIso
      (asIso (DerivedCategory.Q.map π) ≪≫ DerivedCategory.Q.objObjPreimageIso M₀) ≪≫ e⟩⟩

/-- Let `M` be a K-flat complex of `A`-modules and `E' ∈ D_QCoh(𝒪_{Spec A'})`. Every morphism
`L(Spec c)^*M~ ⟶ E'` is `L(Spec c)^*M~ ≅ (A' ⊗_A M)~ ⟶ N~ ≅ E'` for a map of complexes
`A' ⊗_A M ⟶ N`. -/
private theorem exists_tilde_map_eq (c : A ⟶ A') {M : CochainComplex (ModuleCat.{u} A) ℤ}
    (hM : CochainComplex.KFlat.{u, u} M)
    (E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing (Spec A').toSheafedSpace)))
    (hE' : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing (Spec A').toSheafedSpace)) n).obj E').IsQuasicoherent)
    (φ : (derivedPullback (Spec.map c).toLRSHom.toShHom).obj (DerivedCategory.Q.obj
      (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ⟶ E') :
    ∃ (N : CochainComplex (ModuleCat.{u} A') ℤ)
      (g : ((ModuleCat.extendScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ N)
      (v : DerivedCategory.Q.obj
        (((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≅ E'),
      (pullbackComparisonOnComplex (Spec.map c)
          (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        DerivedCategory.Q.map ((AlgebraicGeometry.tildePullbackComplexIso A A' c).hom.app M ≫
          ((tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)).map g)) ≫ v.hom = φ := by
  obtain ⟨N₁, -, ⟨v₀⟩⟩ := exists_kFlat_tilde_iso E' hE'
  let T' := (tilde.functor A').mapHomologicalComplex (ComplexShape.up ℤ)
  let P := pullbackComparisonOnComplex (Spec.map c)
    (((tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
  have : IsIso P := isIso_pullbackComparisonOnComplex_of_kFlat _ _
    (DCAG.TildeStalk.kFlatComplex_tilde A M hM)
  let θ₀ := (AlgebraicGeometry.tildePullbackComplexIso A A' c).hom.app M
  let φ₃ : DerivedCategory.Q.obj (T'.obj
      (((ModuleCat.extendScalars c.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) ⟶
      DerivedCategory.Q.obj (T'.obj N₁) :=
    inv (DerivedCategory.Q.map θ₀) ≫ (asIso P).inv ≫ φ ≫ v₀.inv
  obtain ⟨N, g, s, hs, hg⟩ := exists_tilde_roof φ₃
  have hkey : DerivedCategory.Q.map (T'.map g) ≫ inv (DerivedCategory.Q.map (T'.map s)) = φ₃ := by
    rw [hg, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact ⟨N, g, (asIso (DerivedCategory.Q.map (T'.map s))).symm ≪≫ v₀,
    model_chase _ _ _ _ _ _ _ _ _ _ (DerivedCategory.Q.map_comp _ _) hkey
      (IsIso.hom_inv_id (DerivedCategory.Q.map θ₀)) (asIso P).hom_inv_id v₀.inv_hom_id⟩

/-- Let `E ∈ D_QCoh(𝒪_{Spec A})`, `E' ∈ D_QCoh(𝒪_{Spec A'})` and `χ : L(Spec c)^*E ⟶ E'`. If the
maps `AlgebraicGeometry.baseChangeCohomologyMap` at `χ` are invertible at every point and in every
degree, then the composition `L(Spec b)^*R(Spec a)_*E ⟶ R(Spec d)_*L(Spec c)^*E ⟶ R(Spec d)_*E'` is
an isomorphism.
-/
theorem isIso_comp_specMap_of_isQuasicoherent (h : IsPushout a b c d)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing (Spec A).toSheafedSpace)))
    (E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing (Spec A').toSheafedSpace)))
    (χ : (derivedPullback (Spec.map c).toLRSHom.toShHom).obj E ⟶ E')
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing (Spec A).toSheafedSpace)) n).obj E).IsQuasicoherent)
    (hE' : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing (Spec A').toSheafedSpace)) n).obj E').IsQuasicoherent)
    (hp : ∀ (x' : Spec A') (n : ℤ), IsIso (baseChangeCohomologyMap (Spec.map a) (Spec.map b)
      (Spec.map d) (Spec.map c) (isPullback_specMap h).w E E' χ x' n)) :
    IsIso (derivedBaseChangeMap (Spec.map c).toLRSHom.toShHom (Spec.map d).toLRSHom.toShHom
        (Spec.map a).toLRSHom.toShHom (Spec.map b).toLRSHom.toShHom
        (comp_toShHom_of_comm (isPullback_specMap h).w) E ≫
      (derivedPushforward (Spec.map d).toLRSHom.toShHom).map χ) := by
  obtain ⟨M, hM, ⟨u₀⟩⟩ := exists_kFlat_tilde_iso E hE
  let L := derivedPullback (Spec.map c).toLRSHom.toShHom
  obtain ⟨N, g, v', key2⟩ := exists_tilde_map_eq c hM E' hE' (L.map u₀.hom ≫ χ)
  have hw := (isPullback_specMap h).w
  let uu := (DerivedCategory.quotientCompQhIso (Spec A).Modules).app _ ≪≫ u₀
  let vv := (DerivedCategory.quotientCompQhIso (Spec A').Modules).app _ ≪≫ v'
  refine (@DCAG.Cohomology.BaseChangeCover.isIso_bc_iff_of_iso _ _ _ _ _ _ _ _ _ _ _ _ _
    (specPullbackDatum c M N g) χ uu.hom vv.hom (Iso.isIso_hom uu) (Iso.isIso_hom vv)
    (transport_chase _ _ _ χ _ _ _ _ v'.hom _ (L.map_comp _ _) (specPullbackDatum_eq M N g)
      ((L.map_comp _ _).symm.trans ((congrArg L.map (Iso.hom_inv_id_app _ _)).trans (L.map_id _)))
      (Iso.inv_hom_id_app _ _) key2)).1
    (isIso_comp_specMap_of_pointwise h M N g fun x' n ↦ ?_)
  exact (isIso_baseChangeCohomologyMap_iff_of_isIso_target _ _ _ _ hw _ _ E' _ v'.hom
      (Iso.isIso_hom v') x' n).1 ((congrArg (fun t ↦ IsIso (baseChangeCohomologyMap (Spec.map a)
        (Spec.map b) (Spec.map d) (Spec.map c) hw _ E' t x' n)) key2).mpr
        ((isIso_baseChangeCohomologyMap_iff_of_isIso_source _ _ _ _ hw _ E E' u₀.hom
          (Iso.isIso_hom u₀) χ x' n).2 (hp x' n)))

end DCAG.Cohomology.DerivedBaseChange
